import Lean.Declaration
import Lean.Data.Json
import Std.Data.HashMap

open Lean

namespace LeanRef

structure Part where
  index : Nat
  total : Nat
  deriving Inhabited

instance : ToString Part := ⟨fun p => s!"{p.index}/{p.total}"⟩
instance : ToJson Part := ⟨fun p => toJson (toString p)⟩

/-- None means "unspecified", distinct from an explicit empty binder list. -/
structure Expectations where
  part : Option Part := none
  binders : Option (Array String) := none
  head : Option String := none
  occurs : Option (NameMap Nat) := none
  deriving Inhabited, ToJson

def Expectations.complete (e : Expectations) : Bool :=
  e.part.isSome && e.binders.isSome && e.head.isSome

/-- TeX has already tokenized the optional argument. A comma inside a group
    belongs to a list, never to the outer key/value sequence. -/
def optionFields (raw : String) : Except String (Array (String × String)) := do
  if raw.trimAscii.isEmpty then return #[]
  let mut groups := #[]
  let mut current := ""
  let mut depth := 0
  for ch in raw.toList do
    if ch == ',' && depth == 0 then
      groups := groups.push current
      current := ""
    else
      if ch == '{' then depth := depth + 1
      if ch == '}' then
        if depth == 0 then throw "Unmatched closing brace."
        depth := depth - 1
      current := current.push ch
  unless depth == 0 do throw "Unclosed option group."
  let mut result := #[]
  let mut seen : Std.HashSet String := {}
  for group in groups.push current do
    let [key, value] := group.splitOn "=" | throw s!"Expected key=value, got '{group.trimAscii}'."
    let key := key.trimAscii.copy
    let value := value.trimAscii.copy
    if key.isEmpty || value.isEmpty then throw s!"Empty key or value in '{group.trimAscii}'."
    if seen.contains key then throw s!"Repeated option '{key}'."
    seen := seen.insert key
    let v := if value.startsWith "{" && value.endsWith "}" then
        ((value.drop 1).dropEnd 1).trimAscii.copy
      else value
    if v.contains '{' || v.contains '}' then throw s!"Invalid group for '{key}'."
    if v.isEmpty && key != "binders" then throw s!"Empty value for '{key}'."
    result := result.push (key, v)
  return result

def parseRegistration (raw : String) : Except String (Option String) := do
  let mut kind := none
  for (key, value) in ← optionFields raw do
    unless key == "kind" do throw s!"Unknown registration option '{key}'."
    unless ["theorem", "definition", "inductive"].contains value do
      throw s!"Unsupported declaration kind '{value}'."
    kind := some value
  return kind

private def positive (s : String) : Except String Nat := do
  let some n := s.trimAscii.toNat? | throw s!"Expected a positive integer, got '{s}'."
  if n == 0 then throw "Expected a positive integer, got zero."
  return n

def constantName (s : String) : Except String Name := do
  let value := s.trimAscii.copy
  let n := value.toName
  if n.isAnonymous || value.startsWith "@" || value.toList.any (fun c =>
      c.isWhitespace || [':', ',', '\\', '/', '[', ']'].contains c) then
    throw s!"Invalid constant name '{s}'."
  return n

private def parseHead (s : String) : Except String String := do
  let value := s.trimAscii.copy
  if ["@sort", "@var", "@other"].contains value then return value
  return (← constantName value).toString

private def parseBinder (s : String) : Except String String := do
  match s.splitOn ":" with
  | [name] => parseHead name
  | [tag, name] =>
    let tag := tag.trimAscii.copy
    unless ["implicit", "strictImplicit", "inst"].contains tag do
      throw s!"Unknown binder mode '{tag}'."
    return tag ++ ":" ++ (← parseHead name)
  | _ => throw s!"Invalid binder '{s}'."

def parseExpectations (raw : String) : Except String Expectations := do
  let mut e : Expectations := {}
  for (key, value) in ← optionFields raw do
    match key with
    | "part" =>
      let [i, n] := value.splitOn "/" | throw "Expected part=i/n."
      let index ← positive i
      let total ← positive n
      if index > total then throw s!"Part {index} is outside 1..{total}."
      e := {e with part := some {index, total}}
    | "binders" =>
      let xs := if value.isEmpty then [] else value.splitOn ","
      e := {e with binders := some (← xs.toArray.mapM parseBinder)}
    | "head" => e := {e with head := some (← parseHead value)}
    | "occurs" =>
      let mut counts : NameMap Nat := {}
      for pair in value.splitOn "," do
        let [name, count] := pair.splitOn ":" | throw "Expected occurs={Name:count,...}."
        let n ← constantName name
        if counts.contains n then throw s!"Repeated occurrence constraint for '{n}'."
        counts := counts.insert n (← positive count)
      e := {e with occurs := some counts}
    | _ => throw s!"Unknown reference option '{key}'."
  return e

structure Shape where
  kind : String
  binders : Array String
  head : String
  occurs : NameMap Nat
  deriving Inhabited, ToJson

private def kindOf (c : ConstantInfo) : String :=
  if c.isUnsafe then "unsafe"
  else if c.isPartial then "partial"
  else match c with
    | .thmInfo _ => "theorem"
    | .defnInfo _ => "definition"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
    | .opaqueInfo _ => "opaque"
    | .axiomInfo _ => "axiom"
    | .quotInfo _ => "quotient"

private def typeHead : Expr → String
  | .app f _ | .mdata _ f => typeHead f
  | .const n _ => n.toString
  | .sort _ => "@sort"
  | .bvar _ | .fvar _ => "@var"
  | _ => "@other"

private def binderTag : BinderInfo → String
  | .default => ""
  | .implicit => "implicit:"
  | .strictImplicit => "strictImplicit:"
  | .instImplicit => "inst:"

private def splitType (e : Expr) (acc : Array String := #[]) : Array String × Expr :=
  match e with
  | .mdata _ body => splitType body acc
  | .forallE _ dom body bi => splitType body (acc.push (binderTag bi ++ typeHead dom))
  | _ => (acc, e)

private def plusCounts (a b : NameMap Nat) : NameMap Nat := Id.run do
  let mut counts := a
  for (n, k) in b do counts := counts.insert n ((counts.find? n).getD 0 + k)
  return counts

/-- Cache subtree counts, adding them at *each* use of a shared subterm.
    A visited set would undercount even a simple reflexive equality. -/
private def countExpr (names : NameSet) (e : Expr) :
    StateM (Std.HashMap Expr (NameMap Nat)) (NameMap Nat) := do
  if let some counts := (← get)[e]? then return counts
  let counts ← match e with
    | .const n _ => pure (if names.contains n then (mkNameMap Nat).insert n 1 else {})
    | .app a b | .forallE _ a b _ | .lam _ a b _ =>
      pure (plusCounts (← countExpr names a) (← countExpr names b))
    | .letE _ t v b _ =>
      pure (plusCounts (← countExpr names t) (plusCounts (← countExpr names v) (← countExpr names b)))
    | .mdata _ b | .proj _ _ b => countExpr names b
    | _ => pure {}
  modify (·.insert e counts)
  return counts

def inspectShape (c : ConstantInfo) (names : NameSet := {}) : Shape := Id.run do
  let (binders, result) := splitType c.type
  let mut occurs : NameMap Nat := {}
  if !names.isEmpty then
    let found := (countExpr names result).run' {}
    for n in names do occurs := occurs.insert n ((found.find? n).getD 0)
  return {kind := kindOf c, binders, head := typeHead result, occurs}

end LeanRef
