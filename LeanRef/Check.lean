import LeanRef.Document
import LeanRef.Project

open Lean

namespace LeanRef

/-- Each declaration is inspected once for the union of all requested constants. -/
def occurrenceRequests (refs : Array Reference) : NameMap NameSet := Id.run do
  let mut requests : NameMap NameSet := {}
  for r in refs do
    if let some counts := r.expected.occurs then
      let mut names := (requests.find? r.name.toName).getD {}
      for (n, _) in counts do names := names.insert n
      requests := requests.insert r.name.toName names
  return requests

private def atInstance (i : Instance) (code message : String) : Diagnostic :=
  {code, message, file := some i.file, line := some i.line, environment := some i.environment}

/-- Keep confirmed coverage failures even if the build later fails. -/
def coverageIssues (doc : Document) : Array Diagnostic := Id.run do
  if doc.results.isEmpty then return #[]
  let mut ds := #[]
  if doc.partialRun then
    ds := ds.push ({
      code := "LR017", field := some "scope",
      message := "Partial TeX run. Remove \\includeonly before checking result coverage."} : Diagnostic)
  else if !doc.items.any (fun i => doc.results.contains i.environment) then
    ds := ds.push {
      code := "LR018", field := some "scope",
      message := "No result instances were executed. Check the main file and result names."}
  for i in doc.items do
    if i.references.isEmpty then
      ds := ds.push (atInstance i "LR001" s!"'{i.environment}' #{i.id} has no direct Lean reference.")
  return ds

private def atRef (i : Instance) (r : Reference) (code message : String) : Diagnostic :=
  {code, message, file := some r.file, line := some r.line, name := some r.name,
   part := r.expected.part, environment := some i.environment}

private abbrev Findings := Array (Nat × Diagnostic)

/-- A denominator is untrusted. Bound the search for a missing index by the
    number of references even if the author wrote part=1/1000000000000. -/
private def checkParts (i : Instance) : Findings := Id.run do
  let some first := i.references.findSome? (·.expected.part) | return #[]
  let mut found : Std.HashSet Nat := {}
  let mut names : NameSet := {}
  let mut issues := #[]
  for r in i.references do
    let problem := fun msg => (r.event, {atRef i r "LR009" msg with field := some "part"})
    let some p := r.expected.part
      | issues := issues.push (problem "Every reference in this group needs a part number.")
        continue
    if p.total != first.total then
      issues := issues.push (problem s!"Conflicting total in part {p}. Expected {first.total} parts.")
    if found.contains p.index then
      issues := issues.push (problem s!"Duplicate part {p}.")
    if names.contains r.name.toName then
      issues := issues.push (problem s!"'{r.name}' fills more than one part in this instance.")
    found := found.insert p.index
    names := names.insert r.name.toName
  if issues.isEmpty && found.size < first.total then
    let mut missing := 1
    while found.contains missing do missing := missing + 1
    let d := atInstance i "LR009" s!"Missing part {missing}/{first.total} in '{i.environment}'."
    issues := issues.push (i.event, {d with
      field := some "part"
      expected := toJson first.total
      actual := toJson found.size})
  return issues

private def checkRef (strict : Bool) (i : Instance) (r : Reference) (target : Target) :
    Reference × Array Diagnostic := Id.run do
  let mut ds := #[]
  let mut checked := #["axioms"]
  let e := r.expected
  let shape := target.shape
  let problem := atRef i r
  let mismatch := fun (code field label : String) (expected actual : Json) =>
    {problem code s!"{label} mismatch for '{r.name}'." with field := some field, expected, actual}
  if e.part.isSome then checked := checked.push "part"
  if strict && !e.complete then
    let missing := [("part", e.part.isNone), ("binders", e.binders.isNone), ("head", e.head.isNone)]
      |>.filterMap fun (k, b) => if b then some k else none
    let d := problem "LR014" s!"'{r.name}' needs {String.intercalate ", " missing} in strict mode."
    ds := ds.push {d with field := some "required", expected := toJson missing}
  if target.axioms.contains "sorryAx" then
    ds := ds.push (problem "LR006" s!"'{r.name}' depends on sorryAx.")
  let extra := target.axioms.filter fun a =>
    !["propext", "Classical.choice", "Quot.sound", "sorryAx"].contains a
  unless extra.isEmpty do
    let d := problem "LR015" s!"'{r.name}' relies on {String.intercalate ", " extra.toList}."
    ds := ds.push {d with
      severity := if strict then "error" else "warning"
      field := some "axioms"
      expected := toJson ([] : List String)
      actual := toJson extra}
  if let some kind := i.kind then
    checked := checked.push "kind"
    if kind != shape.kind then
      ds := ds.push (mismatch "LR010" "kind" "Declaration kind" (toJson kind) (toJson shape.kind))
      return ({r with checked}, ds)
  if let some binders := e.binders then
    checked := checked.push "binders"
    if binders != shape.binders then
      ds := ds.push (mismatch "LR011" "binders" "Binder list" (toJson binders) (toJson shape.binders))
  if let some head := e.head then
    checked := checked.push "head"
    if head != shape.head then
      ds := ds.push (mismatch "LR012" "head" "Result type head" (toJson head) (toJson shape.head))
  if let some expected := e.occurs then
    if shape.kind != "theorem" then
      ds := ds.push (problem "LR008" "The 'occurs' option only applies to theorems.")
    else
      checked := checked.push "occurs"
      for (n, count) in expected do
        let actual := (shape.occurs.find? n).getD 0
        if count != actual then
          ds := ds.push (mismatch "LR013" s!"occurs.{n}" s!"Count of '{n}' in the conclusion"
            (toJson count) (toJson actual))
  return ({r with checked}, ds)

structure Report where
  environments : Array Instance
  diagnostics : Array Diagnostic

def checkReferences (items : Array Instance) (inspection : Inspection) (strict : Bool)
    (hasScope := false) : Report := Id.run do
  let mut findings : Findings := #[]
  if items.isEmpty && !hasScope then
    findings := findings.push (0, {
      code := "LR014"
      severity := if strict then "error" else "warning"
      message := "No registered environment instances were typeset."})
  for msg in inspection.unfinished do
    findings := findings.push (0, {code := "LR006", message := msg})
  let mut environments := #[]
  for i in items do
    if strict && i.kind.isNone then
      let d := atInstance i "LR014" s!"Register '{i.environment}' with a kind in strict mode."
      findings := findings.push (i.event, {d with field := some "kind"})
    findings := findings ++ checkParts i
    let mut references := #[]
    for r in i.references do
      let some target := inspection.declarations.find? r.name.toName
        | let d := atRef i r "LR005" s!"Unknown Lean declaration '{r.name}'."
          findings := findings.push (r.event, d)
          references := references.push r
          continue
      let (ref, ds) := checkRef strict i r target
      references := references.push ref
      for d in ds do findings := findings.push (r.event, d)
    environments := environments.push {i with references}
  -- Nested references can precede their parent's last reference.
  let sorted := findings.toList.mergeSort fun a b => a.1 ≤ b.1
  return {environments, diagnostics := sorted.toArray.map (·.2)}

end LeanRef
