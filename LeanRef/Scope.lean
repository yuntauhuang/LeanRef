import LeanRef.Check

open Lean

namespace LeanRef

/-- These counts concern reference placement and declaration kind only.
    Annotation, build and axiom failures are independent diagnostics. -/
structure ResultItem where
  id : Nat
  source : String
  references : Nat
  theoremReferences : Option Nat
  status : String
  deriving ToJson

structure Outside where
  environment : String
  count : Nat
  file : String
  line : Nat
  deriving ToJson

structure ScopeReport where
  name : String := "results"
  requested : Array String
  active : Option (Array String) := none
  complete : Bool := false
  registrations : Array Registration := #[]
  watched : Array String := #[]
  outside : Array Outside := #[]
  instances : Array ResultItem := #[]
  deriving ToJson

def scopeReport (doc : Document) (inspection : Option Inspection) : ScopeReport := Id.run do
  let registered := doc.registrations.map (·.environment)
  let watched := watchNames doc.results
  let mut outside := #[]
  for env in watched do
    if registered.contains env then continue
    let seen := doc.observations.filter (·.environment == env)
    if let some first := seen[0]? then
      outside := outside.push ({
        environment := env, file := first.file, line := first.line,
        count := seen.size} : Outside)
  let mut instances := #[]
  for i in doc.items do
    unless doc.results.contains i.environment do continue
    let source := if registered.contains i.environment then "both" else "scope"
    let targets := i.references.filterMap fun r =>
      inspection.bind fun p => p.declarations.find? r.name.toName
    let count := (targets.filter (·.shape.kind == "theorem")).size
    let status := if i.references.isEmpty then "missing"
      else if inspection.isNone then "unchecked"
      else if targets.size != i.references.size then "unresolved"
      else if count != targets.size then "wrong_kind"
      else "theorems"
    instances := instances.push ({
      id := i.id, source, references := i.references.size,
      theoremReferences := inspection.map fun _ => count, status} : ResultItem)
  return {requested := doc.results, active := some doc.results, complete := !doc.partialRun,
          registrations := doc.registrations, watched, outside, instances}

def ScopeReport.print (s : ScopeReport) : IO Unit := do
  IO.println s!"Result scope requested: {String.intercalate ", " s.requested.toList}"
  if let some active := s.active then
    let covered := s.instances.filter (·.references > 0)
    let typed := s.instances.filter (·.status == "theorems")
    IO.println s!"Active: {String.intercalate ", " active.toList}"
    IO.println s!"Result instances {s.instances.size} | with direct references {covered.size} | \
      all targets confirmed as theorems {typed.size}"
    for other in s.outside do
      IO.println s!"Outside checks: {other.environment} × {other.count} (first at {other.file}:{other.line})"
    IO.println s!"Additional names watched: {String.intercalate ", " s.watched.toList}"
  else
    IO.println "Active result scope unconfirmed."
  unless s.complete do IO.println "Result inventory incomplete."

end LeanRef
