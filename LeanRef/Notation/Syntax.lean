import LeanRef.Document

/- A small grammar over the unexpanded TeX token spellings in the trace.
   No paper text is passed to the Lean parser or evaluator. -/
namespace LeanRef.Notation

inductive Tree where
  | node (op : String) (args : List Tree)
  deriving Repr, BEq, Inhabited

def Tree.head : Tree → String | .node op _ => op
def Tree.children : Tree → List Tree | .node _ xs => xs

private def control (s : String) : Bool :=
  s.startsWith "\\" && s.length > 1 && (s.drop 1).toString.toList.all Char.isAlpha

private def nameToken (s : String) : Bool :=
  control s || (s.length == 1 && s.toList.all Char.isAlpha)

private partial def lex (cs : List Char) (types : Bool) (out : List String := []) :
    Except String (List String) := do
  match cs with
  | [] => return out.reverse
  | c :: tail =>
    if c.isWhitespace then return ← lex tail types out
    if !types && c == '\\' then
      let d :: _ := tail | throw "Incomplete control sequence."
      let word := if d.isAlpha then tail.takeWhile Char.isAlpha else [d]
      return ← lex (tail.drop word.length) types (String.ofList (c :: word) :: out)
    if types && (c.isAlpha || c == '?') then
      let word := tail.takeWhile fun x => x.isAlphanum || x == '.' || x == '_' || x == '\''
      return ← lex (tail.drop word.length) types (String.ofList (c :: word) :: out)
    if types && c == '-' && tail.head? == some '>' then
      return ← lex (tail.drop 1) types ("->" :: out)
    if c == '#' && !types then
      let some d := tail.head? | throw "Incomplete slot."
      unless d == '1' || d == '2' do throw "Expected #1 or #2."
      return ← lex (tail.drop 1) types (String.ofList [c,d] :: out)
    if c.isDigit && !types then
      let digits := cs.takeWhile Char.isDigit
      if digits.length > 64 || (digits.length > 1 && c == '0') then
        throw "Use a decimal integer of at most 64 digits without leading zeros."
      return ← lex (cs.drop digits.length) types (String.ofList digits :: out)
    return ← lex tail types (String.singleton c :: out)

private def closeOf (s : String) : Option String :=
  match s with
  | "(" => some ")"
  | "\\langle" => some "\\rangle"
  | "{" => some "}"
  | _ => none

private def sizePairs : List (String × String) :=
  [("\\left", "\\right"), ("\\bigl", "\\bigr"), ("\\Bigl", "\\Bigr"),
   ("\\biggl", "\\biggr"), ("\\Biggl", "\\Biggr"),
   ("\\big", "\\big"), ("\\Big", "\\Big"), ("\\bigg", "\\bigg"), ("\\Bigg", "\\Bigg")]

/-- Consume a sizing prefix only together with its delimiter. Keep the delimiter
    and track the expected closing prefix across nested ordinary groups. -/
private def delimiters (tokens : List String) : Except String (List String) := do
  let mut stack : List (String × String) := []
  let mut pending := ""
  let mut out := #[]
  let mut spaced := false
  for t in tokens do
    if ["\\,", "\\!", "\\:", "\\;"].contains t then
      if !pending.isEmpty || out.back?.any (fun p =>
          ["^","_","\\bar","\\overline"].contains p) then
        throw "Spacing command in a structural position."
      spaced := true
      continue
    if sizePairs.any (fun (a,b) => a == t || b == t) then
      unless pending.isEmpty do throw "Repeated size command."
      pending := t
      continue
    if let some close := closeOf t then
      if stack.length ≥ 40 then throw "Delimiter depth limit exceeded."
      let mut right := ""
      if !pending.isEmpty then
        let some pair := sizePairs.find? (·.1 == pending) | throw "Expected an opening size command."
        if t == "{" then throw "Cannot resize a TeX group."
        right := pair.2
      stack := (close,right) :: stack
    else if [")","\\rangle","}"].contains t then
      unless stack.head? == some (t,pending) do throw s!"Mismatched delimiter or size at '{t}'."
      stack := stack.drop 1
    else if !pending.isEmpty then throw s!"Unsupported delimiter after {pending}."
    if spaced then
      if out.back?.any (·.toNat?.isSome) && t.toNat?.isSome then
        throw "Spacing between digits is ambiguous."
      if t == "{" && out.back?.any control then
        throw "Spacing before a braced macro argument changes its scope."
    spaced := false
    pending := ""
    out := out.push t
  unless stack.isEmpty && pending.isEmpty do throw "Unclosed delimiter."
  return out.toList

private abbrev Parser := StateT (List String) (Except String)

private def peek : Parser String := do return (← get).headD ""
private def takeToken : Parser String := do
  let x :: xs ← get | throw "Unexpected end of input."
  set xs
  return x
private def eat (s : String) : Parser Bool := do
  if (← peek) != s then return false
  let _ ← takeToken
  return true
private def need (s : String) : Parser Unit := do
  unless ← eat s do throw s!"Expected '{s}', found '{← peek}'."

private def slot (s : String) := s == "#1" || s == "#2"

private partial def math (priority : Nat := 0) : Parser Tree := do
  let t ← takeToken
  let mut x := Tree.node t []
  if t == "(" then
    x ← math 0
    need ")"
  else if t == "\\langle" then
    let a ← math 0
    need ","
    let b ← math 0
    need "\\rangle"
    x := .node "angles" [a,b]
  else if t == "\\cdot" then x := .node "hole" []
  else if t.toNat?.isSome || slot t then pure ()
  else if nameToken t && !["\\le","\\leq","\\right","\\rangle","\\frac","\\dfrac",
      "\\text","\\phantom","\\hphantom","\\vphantom","\\smash","\\kern","\\hspace",
      "\\quad","\\qquad","\\displaystyle","\\textstyle","\\scriptstyle","\\scriptscriptstyle",
      "\\middle","\\limits","\\nolimits","\\label","\\tag"].contains t then
    if ← eat "(" then
      let a ← math 0
      let mut args := [a]
      if ← eat "," then args := [a, ← math 0]
      need ")"
      x := .node ("call:" ++ t) args
    else if ← eat "_" then
      let a ← if ← eat "{" then do
          let e ← math 0
          need "}"
          pure e
        else do
          let s ← takeToken
          unless slot s || nameToken s || (s.length == 1 && s.toNat?.isSome) do
            throw "Group a multi-token subscript in braces."
          pure (Tree.node s [])
      x := .node ("index:" ++ t) [a]
    else if control t && (← peek) == "{" then
      need "{"
      let a ← math 0
      need "}"
      x := .node ("brace:" ++ t) [a]
    else if ["\\bar","\\overline"].contains t then
      let a ← takeToken
      unless nameToken a || slot a || (a.length == 1 && a.toNat?.isSome) do
        throw "Expected a single accent argument."
      x := .node ("brace:" ++ t) [.node a []]
  else throw s!"Unsupported token '{t}'."
  if ← eat "^" then
    let grouped ← eat "{"
    let n ← takeToken
    unless n.toNat?.isSome && (grouped || n.length == 1) do
      throw "Use a natural exponent with braces for multiple digits."
    if grouped then need "}"
    x := .node "^" [x, .node n []]
  repeat
    let op ← peek
    let prec := if op == "+" || op == "-" then 1 else if op == "*" || op == "\\cdot" then 2 else 0
    if prec ≤ priority then break
    let _ ← takeToken
    let y ← math prec
    x := .node (if prec == 2 then "*" else op) [x,y]
  return x

private def statement : Parser Tree := do
  let a ← math
  let t ← peek
  unless ["=", "<", "\\le", "\\leq"].contains t do return a
  let _ ← takeToken
  let b ← math
  let first := Tree.node (if t == "\\leq" then "\\le" else t) [a,b]
  if t == "=" && (← eat "=") then return .node "and" [first, .node "=" [b, ← math]]
  return first

private partial def typeParser : Parser Tree := do
  let mut args := []
  repeat
    if ← eat "(" then
      args := (← typeParser) :: args
      need ")"
    else
      let t ← peek
      if t == "" || t == ")" || t == "->" then break
      unless t.toList.head?.any Char.isAlpha ||
          (t.startsWith "?" && (t.drop 1).toString.toList.head?.any Char.isAlpha) do
        throw s!"Invalid type token '{t}'."
      args := (Tree.node (← takeToken) []) :: args
  let h :: xs := args.reverse | throw "Expected a type."
  if !xs.isEmpty && (!h.children.isEmpty || h.head.startsWith "?") then
    throw "Expected a named type constructor."
  let x := if xs.isEmpty then h else Tree.node h.head xs
  if ← eat "->" then return .node "->" [x, ← typeParser]
  return x

private def parse (s : String) (p : Parser Tree) (types stripPunctuation : Bool) :
    Except String Tree := do
  if s.length > 2048 then throw "Input length limit exceeded."
  let ts ← lex s.toList types
  if ts.length > (if types then 32 else 256) then throw "Token limit exceeded."
  let ts ← if types then pure ts else delimiters ts
  let ts := if stripPunctuation && ts.getLast?.any (fun t => t == "." || t == ",") then ts.dropLast else ts
  let (x, rest) ← p.run ts
  unless rest.isEmpty do throw s!"Unconsumed token '{rest.headD ""}'."
  return x

def formula (s : String) := parse s statement false true

structure Entry where
  source : Binding
  pattern : Tree
  types : Array Tree
  fixed : Option String
  slots : List Nat
  deriving Inhabited

def callable (s : String) :=
  s == "angles" || s.startsWith "call:" || s.startsWith "index:" || s.startsWith "brace:"

private partial def slotsOf (p : Tree) : Except String (List Nat) := do
  if slot p.head then return [if p.head == "#1" then 0 else 1]
  unless callable p.head do throw "Use only names, delimiters and slots in a compound pattern."
  return (← p.children.mapM slotsOf).flatten

def entry (b : Binding) : Except String Entry := do
  let pattern ← parse b.pattern (math 0) false false
  if slot pattern.head then throw "A bare slot is not a notation."
  let slots ← if nameToken pattern.head then pure [] else slotsOf pattern
  unless [[], [0], [0,1], [1,0]].contains slots do
    throw "Use each slot exactly once, starting with #1."
  let mut types := #[]
  let mut fixed := none
  for (k,v) in ← optionFields b.options do
    match k with
    | "args" => types ← (v.splitOn ",").toArray.mapM fun t => parse t typeParser true false
    | "fixed" => fixed := some (← constantName v).toString
    | _ => throw s!"Unknown binding option '{k}'."
  unless types.size == slots.length do throw s!"Expected {slots.length} input types in args."
  let _ ← constantName b.name
  return {source := b, pattern, types, fixed, slots}

partial def capture (p x : Tree) : Option (List Tree) := do
  if slot p.head then return [x]
  guard (p.head == x.head && p.children.length == x.children.length)
  return (← (p.children.zip x.children).mapM fun (a,b) => capture a b).flatten

partial def render (x : Tree) : String :=
  if x.children.isEmpty then x.head
  else x.head ++ "(" ++ String.intercalate ", " (x.children.map render) ++ ")"

end LeanRef.Notation
