import LeanRef.Notation.Types

open Lean Meta

namespace LeanRef.Notation

structure Use where
  path : String
  binding : Binding
  declared : Array String
  inputs : Array String
  fixed : Option String
  sectionScope : String
  deriving ToJson, Inhabited

private structure Value where
  term : Expr
  uses : Array Use := #[]
  sectioned : Bool := false
  deriving Inhabited

def display (e : Expr) : MetaM String := do
  return (← ppExpr e).pretty

private def loc (path : String) (i : Nat) := path ++ ".arg" ++ toString (i + 1)

private def resolved (x : Expr) : MetaM Expr := do
  let x ← instantiateMVars x
  if x.hasMVar then throwError "Undetermined types or instances."
  check x
  return x

private def builtin (s : String) : Option Name :=
  match s with
  | "+" => some ``HAdd.hAdd
  | "-" => some ``HSub.hSub
  | "*" => some ``HMul.hMul
  | "^" => some ``HPow.hPow
  | "=" => some ``Eq
  | "<" => some ``LT.lt
  | "\\le" => some ``LE.le
  | "and" => some ``And
  | _ => none

private def applyOp (e : Option Entry) (fn : Expr) (args : Array Expr)
    (path scope : String) (uses : Array Use) : MetaM Value := do
  if let some b := e then
    let mut sub := []
    let mut inputs := #[]
    for a in args, t in b.types do
      let d ← inferType a
      sub ← matchInput t d sub
      inputs := inputs.push (← display d)
    let term ← resolved (← mkAppM b.fullName (b.fixedArgs ++ args))
    let use : Use := {
      path, binding := b.source, declared := b.types.map render, inputs, fixed := b.fixed
      sectionScope := scope}
    return {term, uses := uses.push use}
  return {term := ← resolved (← mkAppM' fn args), uses}

private def withDot (e : Option Entry) (fn : Expr) (args : Array Expr) (idx : Nat)
    (body : Option Expr) (path : String) (uses : Array Use) : MetaM Value := do
  let dom ← if let some lam := body then pure lam.bindingDomain!
    else if let some b := e then do
      let mut sub := []
      for i in [:args.size] do
        if i != idx then sub ← matchInput b.types[i]! (← inferType args[i]!) sub
      concrete b.types[idx]! sub
    else do
      let ty ← inferType (← mkAppM' fn (args.extract 0 idx))
      let .forallE _ dom _ .default := ty.consumeMData
        | throwError "Expected a function with an explicit input."
      pure dom
  withLocalDeclD `x dom fun x => do
    let a := if let some lam := body then lam.bindingBody!.instantiate1 x else x
    let scope := (if body.isSome then "lift" else "slot") ++ s!" {idx+1} over {← display dom}"
    let v ← applyOp e fn (args.set! idx a) path scope uses
    return {v with term := ← mkLambdaFVars #[x] v.term, sectioned := true}

private partial def numeric (t : Tree) : Bool :=
  t.head.toNat?.isSome || (["+","-","*","^"].contains t.head && t.children.all numeric)

/-- Read a numeric subtree only once the paper gives it a domain. -/
private partial def numeral (t : Tree) (dom : Expr) : MetaM Value := do
  if let some n := t.head.toNat? then
    if dom.isConstOf ``Nat then return {term := mkNatLit n}
    let a ← mkAppOptM ``OfNat.ofNat #[some dom, some (mkRawNatLit n), none]
    return {term := ← resolved a}
  let some op := builtin t.head | throwError "Expected a numeric expression."
  let a ← numeral t.children[0]! dom
  let b ← numeral t.children[1]! (if t.head == "^" then mkConst ``Nat else dom)
  return {term := ← resolved (← mkAppM op #[a.term, b.term])}

private def readings (e : Option Entry) (fn : Expr) (xs : Array Tree)
    (vs : Array Value) (path : String) : MetaM (Array Value) := do
  let dots := (Array.range xs.size).filter fun i => xs[i]!.head == "hole" || vs[i]!.sectioned
  if dots.size > 1 then throwError "Only one open slot per call is supported."
  let mut args := vs.map (·.term)
  let uses := vs.flatMap (·.uses)
  -- A literal in a declared concrete domain may have that type. Try each
  -- registration independently. No conversion is inserted for variables.
  for i in [:xs.size] do
    if numeric xs[i]! then
      let dom ← if let some b := e then do
        let mut sub := []
        for j in [:xs.size] do
          if !numeric xs[j]! && xs[j]!.head != "hole" then
            sub ← matchInput b.types[j]! (← inferType args[j]!) sub
        concrete b.types[i]! sub
      else do
        if (xs.extract 0 i).any (·.head == "hole") then throwError "Unknown literal domain."
        let ty ← inferType (← mkAppM' fn (args.extract 0 i))
        let .forallE _ d _ .default := ty.consumeMData | throwError "Expected a function."
        pure d
      args := args.set! i (← numeral xs[i]! dom).term
  let some idx := dots[0]? | return #[← applyOp e fn args path "none" uses]
  if xs[idx]!.head == "hole" then
    return #[← withDot e fn args idx none path uses]
  let mut options := #[]
  try
    options := options.push (← applyOp e fn args path "function argument" uses)
  catch ex => if ex matches .internal .. then throw ex
  try
    options := options.push (← withDot e fn args idx (some args[idx]!) path uses)
  catch ex =>
    if options.isEmpty || ex matches .internal .. then throw ex
  return options

private def localName (s : String) : String :=
  if s.startsWith "call:" then (s.drop 5).toString else s

/-- The conclusion is deliberately unavailable to this reader. -/
private partial def readTree (entries : Array Entry) (locals : Array Expr) (tree : Tree)
    (path : String) : MetaM Value := do
  checkSystem "LeanRef.notation"
  let h := tree.head
  if numeric tree then throwError "{path}: number domain unknown."
  if h == "hole" then throwError "{path}: a dot must fill an argument."
  if let some op := builtin h then
    let x := tree.children[0]!
    let y := tree.children[1]!
    let (a,b) ← if numeric x then do
      let b ← readTree entries locals y (loc path 1)
      pure (← numeral x (← inferType b.term), b)
    else do
      let a ← readTree entries locals x (loc path 0)
      let dom ← if h == "^" then pure (mkConst ``Nat) else inferType a.term
      let b ← if numeric y then numeral y dom
        else readTree entries locals y (loc path 1)
      pure (a,b)
    let term ← resolved (← mkAppM op #[a.term, b.term])
    return {term, uses := a.uses ++ b.uses}
  let mut candidates : Array (Option Entry × Expr × Array Tree) := #[]
  let mut found := 0
  for x in locals do
    if (← x.fvarId!.getUserName).toString == localName h then
      found := found + 1
      unless ← isProp (← inferType x) do
        candidates := candidates.push (none,x,tree.children.toArray)
  for b in entries do
    if let some args := capture b.pattern tree then
      let ordered := if b.slots == [1,0] then args.reverse else args
      candidates := candidates.push (some b,default,ordered.toArray)
  if found > 1 || (found > 0 && candidates.any (·.1.isSome)) then
    throwError "Ambiguous local name or binding at {path}: {localName h}."
  if candidates.isEmpty then throwError "{path}: no active interpretation for '{h}'."
  if candidates.size > 32 then throwError "Candidate limit exceeded at {path}."
  let mut choices := #[]
  let mut failures := #[]
  -- Overloads with the same slots share a single read of their children.
  -- In particular, nested overloaded accents do not branch at every level.
  for args in (candidates.toList.map (·.2.2)).eraseDups do
    let mut vs := #[]
    try
      for i in [:args.size] do
        let a := args[i]!
        if a.head == "hole" || numeric a then vs := vs.push default
        else vs := vs.push (← readTree entries locals a (loc path i))
    catch ex =>
      if ex matches .internal .. then throw ex
      let msg ← ex.toMessageData.toString
      if msg.startsWith "Ambiguous" || msg.startsWith "Candidate limit" then throw ex
      failures := failures.push msg
      continue
    for (e,fn,other) in candidates do
      if args != other then continue
      try
        choices := choices ++ (← readings e fn args vs path)
      catch ex =>
        if ex matches .internal .. then throw ex
        let msg ← ex.toMessageData.toString
        let label := e.map (fun b => b.source.name ++ " " ++ b.source.options) |>.getD h
        failures := failures.push (label ++ " (" ++ msg ++ ")")
  if choices.isEmpty then
    let detail := (String.intercalate "; " failures.toList).take 1600
    throwError "{path}: no matching input for {h}. {detail.toString}"
  if choices.size > 1 then
    let alternatives := choices.toList.map fun v =>
      if let some u := v.uses.back? then s!"{u.binding.name} ({u.sectionScope})" else h
    throwError "Ambiguous binding or dot scope at {path} for '{h}': {String.intercalate ", " alternatives}."
  return choices[0]!

structure Difference where
  path : String
  paper : String
  target : String
  deriving ToJson, Inhabited

/-- Preserve visible syntax even if the head ignores an argument or two
    different terms compute to the same value. Compare implicit arguments too. -/
private partial def compareTree (a b : Expr) (path : String) : MetaM (Option Difference) := do
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b then return none
  if a.isLambda && b.isLambda then
    if ← isDefEq a.bindingDomain! b.bindingDomain! then
      return ← withLocalDeclD `x a.bindingDomain! fun x =>
        compareTree (a.bindingBody!.instantiate1 x) (b.bindingBody!.instantiate1 x) (path ++ ".body")
  if a.isApp && b.isApp && a.getAppFn.consumeMData == b.getAppFn.consumeMData &&
      a.getAppNumArgs == b.getAppNumArgs then
    let mut ty ← inferType a.getAppFn
    let mut idx := 0
    let mut compatible := true
    for u in a.getAppArgs, v in b.getAppArgs do
      let .forallE _ _ rest bi := ty.consumeMData | compatible := false; break
      if bi.isExplicit then
        if let some diff ← compareTree u v (loc path idx) then return some diff
        idx := idx+1
      else if !(← isDefEq u v) then compatible := false
      ty := rest.instantiate1 u
    if compatible && (← isDefEq a b) then return none
  return some {path, paper := ← display a, target := ← display b}

structure Result where
  status : String
  message : String := ""
  borrowed : Array String := #[]
  uses : Array Use := #[]
  expression : Option String := none
  conclusion : Option String := none
  difference : Option Difference := none
  deriving ToJson, Inhabited

def verify (entries : Array Entry) (name : Name) (tree : Tree) : MetaM Result := do
  let .thmInfo info ← getConstInfo name | throwError "Expected a theorem target."
  forallTelescope info.type fun locals conclusion => do
    let borrowed ← locals.mapM fun x => do
      let d ← x.fvarId!.getDecl
      let label := if d.binderInfo.isInstImplicit then "[instance]" else d.userName.toString
      return s!"{label} : {← display d.type}"
    let v ← try
      let v ← readTree entries locals tree "root"
      unless ← isProp v.term do throwError "Expected a complete proposition."
      pure v
    catch ex =>
      if ex matches .internal .. then throw ex
      let msg ← ex.toMessageData.toString
      let status := if msg.startsWith "Ambiguous" then "ambiguous"
        else if msg.startsWith "Candidate limit" then "incomplete" else "input_error"
      return {status, message := msg, borrowed}
    let difference ← compareTree v.term conclusion "root"
    let mut r := Result.mk "matched" "" borrowed v.uses
      (some (← display v.term)) (some (← display conclusion)) difference
    if let some d := difference then
      r := {r with
        status := "different"
        message := s!"{d.path}: read '{d.paper}', target has '{d.target}'."}
    return r

end LeanRef.Notation
