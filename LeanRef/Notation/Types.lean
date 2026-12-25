import LeanRef.Notation.Syntax
import Lean.Meta

open Lean Meta

namespace LeanRef.Notation

def Entry.fullName (e : Entry) := e.source.name.toName

def Entry.surface (e : Entry) := e.slots.map fun i => e.types[i]!

def Entry.fixedArgs (e : Entry) : Array Expr :=
  e.fixed.toArray.map fun n => mkConst n.toName

private partial def skeleton (t : Tree) : Tree :=
  if t.head.startsWith "#" then .node "#" []
  else .node t.head (t.children.map skeleton)

private def isVar (s : String) := s.startsWith "?"

/-- A conservative disjointness test. Unknown type variables may coincide.
    Set is a predicate, so an arrow cannot be ruled out by its spelling. -/
private partial def overlaps (a b : Tree) : Bool :=
  if isVar a.head || isVar b.head then true
  else if (a.head == "Set" && b.head == "->") || (b.head == "Set" && a.head == "->") then true
  else a.head == b.head && (a.children.zip b.children).all fun (x,y) => overlaps x y

def Entry.conflicts (e f : Entry) : Bool :=
  skeleton e.pattern == skeleton f.pattern &&
    (e.surface.zip f.surface).all fun (a,b) => overlaps a b

def Entry.same (e f : Entry) : Bool :=
  e.pattern == f.pattern && e.types == f.types && e.fixed == f.fixed && e.fullName == f.fullName

/-- Read explicit argument positions from a compiled signature without reducing
    the application. Include typeclass arguments in the type check, not the syntax. -/
def explicitArgs (x : Expr) : MetaM (Array Expr) := do
  let mut ty ← inferType x.getAppFn
  let mut args := #[]
  for arg in x.getAppArgs do
    let .forallE _ _ b bi := ty.consumeMData | throwError "Unsupported dependent application."
    if bi.isExplicit then args := args.push arg
    ty := b.instantiate1 arg
  return args

private partial def validType (t : Tree) : MetaM Unit := do
  if isVar t.head then return
  if t.head == "->" then
    unless t.children.length == 2 do throwError "Invalid arrow."
  else
    let info ← getConstInfo t.head.toName
    -- A named type has a rigid head. Arbitrary abbreviations are not a way
    -- to register two supposedly distinct types for the same domain.
    unless info.name == `Set || info matches .inductInfo _ do
      throwError "Unsupported or non-rigid type name '{t.head}'. Use the underlying type."
    forallTelescope info.type fun args result => do
      unless result.isSort do throwError "'{t.head}' is not a type."
      let mut count := 0
      for a in args do
        if (← a.fvarId!.getDecl).binderInfo.isExplicit then
          unless (← inferType a).isSort do throwError "Unsupported value index in '{t.head}'."
          count := count + 1
      if t.children.length != count then throwError "Wrong type arity for '{t.head}'."
  t.children.forM validType

/-- Type variables in a Lean signature may be specialized by a registration.
    The converse is forbidden: a fixed Nat parameter cannot be annotated ?V. -/
private partial def specialize (t : Tree) (dom : Expr) (subst : List (FVarId × Tree)) :
    MetaM (List (FVarId × Tree)) := do
  let dom := dom.consumeMData
  if dom.isFVar && (← inferType dom).isSort then
    let key := dom.fvarId!
    if let some old := subst.lookup key then
      unless old == t do throwError "Inconsistent specialization of one Lean type parameter."
    return (key,t) :: subst
  if t.head == "->" then
    let .forallE _ a b _ := dom | throwError "Expected a function input."
    if b.hasLooseBVars then throwError "Dependent function inputs are not supported."
    return ← specialize t.children[1]! b (← specialize t.children[0]! a subst)
  unless dom.getAppFn.isConstOf t.head.toName do
    throwError "Declared input '{render t}' disagrees with the Lean domain {dom}."
  let args ← explicitArgs dom
  unless args.size == t.children.length do throwError "Wrong number of type parameters."
  let mut next := subst
  for c in t.children, a in args do next ← specialize c a next
  return next

def validate (e : Entry) : MetaM Unit := do
  let info ← getConstInfo e.fullName
  if info.isUnsafe || info.isPartial then throwError "Unsupported binding target."
  unless info matches .defnInfo _ | .ctorInfo _ | .opaqueInfo _ | .axiomInfo _ do
    throwError "Expected a definition, projection, constructor or constant."
  if ← isProp info.type then throwError "Cannot bind a proof as a data operation."
  for t in e.types do validType t
  let mut ty ← inferType (← mkConstWithFreshMVarLevels e.fullName)
  if let some fixed := e.fixed then
    let c ← getConstInfo fixed.toName
    unless c.levelParams.isEmpty && !c.isUnsafe && !c.isPartial do
      throwError "Use a closed, safe constant for fixed."
    let .forallE _ d b .default := ty.consumeMData
      | throwError "The first parameter must be explicit for fixed."
    if ← isProp d then throwError "A proof cannot be fixed."
    unless ← isDefEq d c.type do throwError "Wrong type for fixed parameter '{fixed}'."
    ty := b.instantiate1 (mkConst c.name)
  forallTelescope ty fun xs _ => do
    let mut sub := []
    let mut i := 0
    for x in xs do
      unless (← x.fvarId!.getDecl).binderInfo.isExplicit do continue
      let some t := e.types[i]? | do
        -- A higher-order operation can itself return a function.
        if i > 0 then break
        throwError "Too few slots for '{e.source.name}'."
      let d ← inferType x
      if ← isProp d then throwError "Explicit proof arguments are unsupported."
      sub ← specialize t d sub
      i := i+1
    unless i == e.types.size do throwError "Too many slots for '{e.source.name}'."
    if let some x := xs.back? then
      unless (← x.fvarId!.getDecl).binderInfo.isExplicit do
        throwError "Trailing implicit parameters need a named adapter."

abbrev Subst := List (String × Expr)

/-- At a use site the registration is fixed and the actual types are known. -/
partial def matchInput (t : Tree) (d : Expr) (s : Subst := []) : MetaM Subst := do
  let d := d.consumeMData
  if isVar t.head then
    if let some prev := s.lookup t.head then
      unless ← isDefEq prev d do throwError "Expected the same type for {t.head}."
    return (t.head,d) :: s
  if t.head == "->" then
    let .forallE _ a b _ := d | throwError "Expected a function."
    if b.hasLooseBVars then throwError "Dependent function input."
    return ← matchInput t.children[1]! b (← matchInput t.children[0]! a s)
  unless d.getAppFn.isConstOf t.head.toName do throwError "Expected {render t}, got {d}."
  let args ← explicitArgs d
  unless args.size == t.children.length do throwError "Unexpected type arguments."
  let mut next := s
  for child in t.children, arg in args do next ← matchInput child arg next
  return next

partial def concrete (t : Tree) (s : Subst) : MetaM Expr := do
  if isVar t.head then
    let some d := s.lookup t.head | throwError "Insufficient input information for {t.head}."
    return d
  let xs ← t.children.toArray.mapM fun a => concrete a s
  if t.head == "->" then return ← mkArrow xs[0]! xs[1]!
  return ← mkAppM t.head.toName xs

end LeanRef.Notation
