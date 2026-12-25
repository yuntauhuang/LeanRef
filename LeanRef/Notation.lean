import LeanRef.Notation.Elab
import LeanRef.Project

open Lean Meta

namespace LeanRef.Notation

def requested (doc : Document) (requireAll : Bool) : Bool :=
  requireAll || !doc.bindings.isEmpty || !doc.formulas.isEmpty

def names (doc : Document) : Array Name := doc.bindings.flatMap fun b =>
  match entry b with
  | .ok e => #[e.fullName] ++ e.fixed.toArray.map String.toName
  | .error _ => #[]

structure Item where
  formula : Formula
  reference : Option Reference
  check : Result
  deriving ToJson

structure Audit where
  required : Bool
  observed : Nat := 0
  marked : Nat := 0
  unmarked : Array Instance := #[]
  bindings : Array Binding := #[]
  formulas : Array Item := #[]
  diagnostics : Array Diagnostic := #[]
  constraints : Array (Nat × Array String) := #[]
  deriving Inhabited

def limits := "Only marked source formulas vs final conclusions. Lean supplies the context. \
  Prose, hypotheses, definition bodies, macro expansion, PDF output and unmarked math are unchecked."

def Audit.fields (a : Audit) : List (String × Json) := [("notation", Json.mkObj [
  ("required", toJson a.required), ("observed", toJson a.observed), ("marked", toJson a.marked),
  ("unmarked", toJson a.unmarked), ("bindings", toJson a.bindings), ("formulas", toJson a.formulas),
  ("instanceParametersByBindingEvent", toJson a.constraints),
  ("unmarkedFormulaCount", .null), ("limits", toJson limits)])]

def Audit.print (a : Audit) : IO Unit := do
  IO.println s!"Notation | marked results {a.marked}/{a.observed} | formulas {a.formulas.size} | \
    bindings {a.bindings.size} | unmarked formula count unknown"
  for i in a.unmarked do IO.println s!"  {i.file}:{i.line}  unmarked {i.environment} #{i.id}"
  for row in a.formulas do
    let r := row.check
    let target := (row.reference.map (·.name)).getD "(no unique target)"
    IO.println s!"  {row.formula.file}:{row.formula.line}  {r.status}  {row.formula.body} -> {target}"
    unless r.borrowed.isEmpty do IO.println s!"    From Lean: {String.intercalate ", " r.borrowed.toList}"
    for u in r.uses do
      IO.println s!"    {u.path}  {u.binding.pattern} -> {u.binding.name} {u.inputs} \
        ({u.binding.file}:{u.binding.line}, {u.binding.options}, scope {u.sectionScope})"
  IO.println limits

private def run (insp : Inspection) (n : Name) (job : MetaM α) : IO α := do
  let some env := insp.environments.find? (fun env => env.contains n)
    | throw <| IO.userError s!"Cannot find '{n}' in the compiled environment."
  job.run'.toIO' {fileName := "LeanRef", fileMap := default, maxHeartbeats := 5000000} {env}

private def checkTable (insp : Inspection) (bs : Array Binding) (strict : Bool) (initial : Audit) :
    IO (Array Entry × Audit) := do
  let mut es : Array Entry := #[]
  let mut a := initial
  for b in bs do
    let issue := fun (message : String) => ({
      code := "LR020", message, file := b.file, line := b.line, name := b.name, field := "binding"} : Diagnostic)
    let e ← match entry b with
      | .ok e => pure e
      | .error msg =>
        a := {a with diagnostics := a.diagnostics.push (issue msg)}
        continue
    try
      let instances ← run insp e.fullName do
        validate e
        forallTelescope (← getConstInfo e.fullName).type fun xs _ => do
          let mut ds := #[]
          for x in xs do
            if (← x.fvarId!.getDecl).binderInfo.isInstImplicit then
              ds := ds.push (← display (← inferType x))
          return ds
      a := {a with constraints := a.constraints.push (b.event,instances)}
    catch ex =>
      a := {a with diagnostics := a.diagnostics.push (issue ex.toString)}
      continue
    for n in #[b.name] ++ e.fixed.toArray do
      let some target := insp.declarations.find? n.toName | do
        a := {a with diagnostics := a.diagnostics.push (issue s!"Missing source for '{n}'.")}
        continue
      if target.axioms.contains "sorryAx" then
        let d := issue s!"'{n}' depends on sorryAx."
        a := {a with diagnostics := a.diagnostics.push {d with code := "LR006"}}
      let extra := target.axioms.filter fun x =>
        !["propext","Classical.choice","Quot.sound","sorryAx"].contains x
      unless extra.isEmpty do
        let d := issue s!"'{n}' relies on {String.intercalate ", " extra.toList}."
        let severity := if strict then "error" else "warning"
        a := {a with diagnostics := a.diagnostics.push {d with code := "LR015", severity}}
    if let some prev := es.find? (·.conflicts e) then
      let pos := s!"{prev.source.file}:{prev.source.line}"
      let msg := if prev.same e then s!"Duplicate binding of '{b.pattern}' from {pos}."
        else s!"Cannot separate '{b.pattern}' {b.options} from '{prev.source.pattern}' \
          {prev.source.options} at {pos} by input type."
      let severity := if prev.same e then "warning" else "error"
      a := {a with diagnostics := a.diagnostics.push {(issue msg) with severity}}
      continue
    es := es.push e
  return (es,a)

private def code (status : String) : String :=
  match status with
  | "unsupported" => "LR021"
  | "input_error" => "LR022"
  | "ambiguous" => "LR023"
  | "different" => "LR024"
  | "unpaired" => "LR019"
  | _ => "LR025"

private def partner (rs : Array Reference) (i k : Nat) : Option Reference := do
  guard (rs.size == k)
  if k == 1 && rs[0]!.expected.part.isNone then return rs[0]!
  let [r] := rs.toList.filter fun r => r.expected.part.any fun p => p.index == i+1 && p.total == k
    | none
  return r

def audit (doc : Document) (insp : Inspection) (requireAll strict : Bool) : IO Audit := do
  let (es, initial) ← checkTable insp doc.bindings strict {required := requireAll, bindings := doc.bindings}
  let invalid := initial.diagnostics.any (·.severity == "error")
  let mut a := initial
  if !doc.currentTrace || doc.partialRun then
    let d := {code := "LR019", message := "Notation requires a complete LeanRef/0.4 trace." : Diagnostic}
    a := {a with diagnostics := a.diagnostics.push d}
  for item in doc.items do
    let fs := doc.formulas.filter (·.owner == item.id)
    let result := item.kind == some "theorem"
    if result then
      a := {a with observed := a.observed + 1}
      if fs.isEmpty then a := {a with unmarked := a.unmarked.push item}
      else a := {a with marked := a.marked + 1}
    if requireAll && fs.isEmpty && (result || item.kind.isNone) then
      let d : Diagnostic := {
        code := "LR019", file := item.file, line := item.line, environment := item.environment
        message := "Declare a kind and mark one formula per theorem reference."}
      a := {a with diagnostics := a.diagnostics.push d}
    for f in fs, i in [:fs.size] do
      let ref := if result then partner item.references i fs.size else none
      let r ← show IO Result from do
        let some target := ref | return {
          status := "unpaired"
          message := "Use one marked formula per theorem reference and number multiple parts."}
        if invalid then return {status := "incomplete", message := "Invalid binding table."}
        let tree ← match formula f.body with
          | .ok tree => pure tree
          | .error msg => return {status := "unsupported", message := msg}
        let n := target.name.toName
        try
          run insp n (verify (es.filter (·.source.event < f.event)) n tree)
        catch ex => return {status := "incomplete", message := ex.toString}
      a := {a with formulas := a.formulas.push {formula := f, reference := ref, check := r}}
      if r.status != "matched" then
        let d : Diagnostic := {
          code := code r.status, file := f.file, line := f.line, environment := item.environment
          message := r.message, name := ref.map (·.name), part := ref.bind (·.expected.part)
          field := "formula"}
        a := {a with diagnostics := a.diagnostics.push d}
  if requireAll && a.marked == 0 then
    let d := {code := "LR019", message := "No marked result in scope." : Diagnostic}
    a := {a with diagnostics := a.diagnostics.push d}
  return a

end LeanRef.Notation
