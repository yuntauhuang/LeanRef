import LeanRef

open LeanRef Lean System

private def usage := "LeanRef 0.4.0 — check a LaTeX paper against a Lean 4 project

Usage: leanref check PAPER.tex [--project DIR] [--engine ENGINE] [--strict-refs] [--json]
                     [--notation]
                     [--scope results [--result-env NAME]...]
       leanref --version | --help

  --project DIR    Lake project directory (default: current directory)
  --engine ENGINE  pdflatex (default), xelatex or lualatex
  --scope results  Require theorems for theorem, lemma, proposition and corollary
  --result-env NAME  Also require this literal environment with --scope results (repeatable)
  --strict-refs    Require kind, part, binders and head. Reject extra axioms and empty coverage.
  --notation       Require a marked conclusion for every theorem reference
  --json           Write a machine-readable report to stdout

Only run checks on trusted papers and projects. The check compiles both."

private structure Config where
  paper : Option FilePath := none
  project : FilePath := "."
  engine : String := "pdflatex"
  json : Bool := false
  strict : Bool := false
  requireNotation : Bool := false
  results : Bool := false
  extra : Array String := #[]

private def Config.names (cfg : Config) : Array String :=
  if cfg.results then standardResults ++ cfg.extra else #[]

private def parseArgs (args : List String) (cfg : Config := {}) : Except String Config :=
  match args with
  | [] =>
    if cfg.paper.isNone then .error "Missing PAPER.tex."
    else if !cfg.results && !cfg.extra.isEmpty then .error "--result-env requires --scope results."
    else .ok cfg
  | "--scope" :: "results" :: rest =>
    if cfg.results then .error "Use --scope only once."
    else parseArgs rest {cfg with results := true}
  | "--scope" :: _ => .error "Expected --scope results."
  | "--result-env" :: name :: rest =>
    if !validResultName name then .error s!"Invalid result environment name '{name}'."
    else if standardResults.contains name || cfg.extra.contains name then parseArgs rest cfg
    else parseArgs rest {cfg with extra := cfg.extra.push name}
  | "--project" :: dir :: rest => parseArgs rest {cfg with project := dir}
  | "--engine" :: engine :: rest =>
    if ["pdflatex", "xelatex", "lualatex"].contains engine then
      parseArgs rest {cfg with engine}
    else .error s!"Unsupported TeX engine '{engine}'."
  | "--strict-refs" :: rest => parseArgs rest {cfg with strict := true}
  | "--notation" :: rest => parseArgs rest {cfg with requireNotation := true}
  | "--json" :: rest => parseArgs rest {cfg with json := true}
  | arg :: rest =>
    if arg.startsWith "-" || cfg.paper.isSome then .error s!"Unexpected argument '{arg}'."
    else parseArgs rest {cfg with paper := some arg}

private def targetLocation (target : Target) : String := Id.run do
  let file := target.file.getD target.module
  let line := target.line.map (fun n => s!":{n}") |>.getD ""
  let col := target.column.map (fun n => s!":{n}") |>.getD ""
  return file ++ line ++ col

private def mode (strict : Bool) := if strict then "strict-refs" else "default"

private def fields (strict : Bool) (diagnostics : Array Diagnostic) : List (String × Json) :=
  let errors := (diagnostics.filter (·.severity == "error")).map toString
  let warnings := (diagnostics.filter (·.severity == "warning")).map toString
  [("ok", toJson errors.isEmpty), ("mode", toJson (mode strict)),
   ("semanticEquivalence", toJson "not_checked"), ("diagnostics", toJson diagnostics),
   ("warnings", toJson warnings), ("errors", toJson errors)]

private def scopeFields (scope : Option ScopeReport) : List (String × Json) :=
  scope.toList.map fun s => ("scope", toJson s)

private def reportFailure (json strict : Bool) (d : Diagnostic) (status : UInt32 := 1)
    (requested : Array String := #[]) : IO UInt32 := do
  let scope : Option ScopeReport := if requested.isEmpty then none else some {requested}
  if json then IO.println (Json.mkObj (fields strict #[d] ++ scopeFields scope)).compress
  else
    IO.eprintln (toString d)
    if let some s := scope then s.print
  return status

private unsafe def check (cfg : Config) : IO UInt32 := do
  let paper := cfg.paper.getD ""
  let trace ← readTrace paper cfg.engine cfg.names
  let doc ← match parseDocument trace cfg.names with
    | .error d => return ← reportFailure cfg.json cfg.strict d 1 cfg.names
    | .ok xs => pure xs
  let items := doc.items
  let coverage := coverageIssues doc
  let refs := items.flatMap (·.references)
  let active := Notation.requested doc cfg.requireNotation
  -- As in the Lean frontend, initialize extensions only at the serialized
  -- import boundary. Keep the environments alive for the whole CLI run.
  let prepare : Option (IO Unit) := if active then some (do enableInitializersExecution) else none
  let inspection ← try
    inspectProject cfg.project (refs.map (·.name.toName) ++ Notation.names doc)
      (occurrenceRequests refs) prepare
  catch e =>
    let failure : Diagnostic := {
      code := "LR007"
      message := s!"Cannot verify project '{cfg.project}': {e}"}
    unless cfg.results do return ← reportFailure cfg.json cfg.strict failure
    let scope := scopeReport doc none
    if cfg.json then
      IO.println <| Json.compress <| Json.mkObj <| fields cfg.strict (coverage.push failure) ++
        [("scope", toJson scope), ("environments", toJson items)]
    else
      for d in coverage.push failure do IO.eprintln (toString d)
      scope.print
    return 1
  let report := checkReferences items inspection cfg.strict cfg.results
  let extra ← if active then some <$> Notation.audit doc inspection cfg.requireNotation cfg.strict
    else pure none
  let diagnostics := coverage ++ report.diagnostics ++ (extra.map (·.diagnostics)).getD #[]
  let scope := if cfg.results then some (scopeReport doc (some inspection)) else none
  let ok := !diagnostics.any (·.severity == "error")
  if cfg.json then
    IO.println <| Json.compress <| Json.mkObj <| fields cfg.strict diagnostics ++ scopeFields scope ++ [
      ("paper", toJson paper.toString), ("project", toJson cfg.project.toString),
      ("modules", toJson inspection.modules), ("environments", toJson report.environments),
      ("declarations", toJson inspection.declarations)] ++ (extra.map (·.fields)).getD []
  else
    let mut complete := 0
    let mut counted := 0
    for item in report.environments do
      IO.println s!"{item.file}:{item.line}  {item.environment} #{item.id}"
      for r in item.references do
        if item.kind.isSome && r.expected.complete then complete := complete + 1
        if r.checked.contains "occurs" then counted := counted + 1
        if let some target := inspection.declarations.find? r.name.toName then
          IO.println s!"  {r.file}:{r.line}  {r.name} -> {targetLocation target}"
    if let some s := scope then s.print
    if let some a := extra then a.print
    for d in diagnostics do IO.eprintln s!"{d.severity}: {d}"
    let status := if ok then "PASS" else "FAIL"
    IO.println s!"{status}  {mode cfg.strict} | environments {items.size} | references {refs.size} | \
      declarations {inspection.declarations.size} | project modules {inspection.modules.size}"
    IO.println s!"Complete annotations {complete}/{refs.size} | occurrence checks {counted}/{refs.size} | \
      semantic equivalence not checked"
  return if ok then 0 else 1

private def texFailure (message : String) : Diagnostic := Id.run do
  for code in ["LR001", "LR002", "LR003", "LR004", "LR019"] do
    if let [pos, reason] := message.splitOn (code ++ ":") then
      let loc := (pos.trimAscii.dropSuffix ":").copy.splitOn ":"
      let line := loc.getLast?.bind String.toNat?
      let file := if line.isSome then some (String.intercalate ":" loc.dropLast) else none
      return {code, message := reason.trimAscii.copy, file, line}
  return {code := "TeX", message}

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] => IO.println "LeanRef 0.4.0"; return 0
  | ["--help"] | ["-h"] | ["check", "--help"] => IO.println usage; return 0
  | "check" :: rest =>
    match parseArgs rest with
    | .error e =>
      reportFailure (rest.contains "--json") (rest.contains "--strict-refs")
        {code := "Usage", message := e ++ "\n\n" ++ usage} 2
    | .ok cfg =>
      try check cfg catch e => reportFailure cfg.json cfg.strict (texFailure e.toString) 1 cfg.names
  | _ =>
    reportFailure (args.contains "--json") (args.contains "--strict-refs")
      {code := "Usage", message := usage} 2
