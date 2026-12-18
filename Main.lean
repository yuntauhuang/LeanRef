import LeanRef

open LeanRef Lean System

private def usage := "LeanRef 0.1.0 — check a LaTeX paper against a Lean 4 project

Usage: leanref check PAPER.tex [--project DIR] [--engine ENGINE] [--json]
       leanref --version | --help

  --project DIR    Lake project directory (default: current directory)
  --engine ENGINE  pdflatex (default), xelatex or lualatex
  --json           Write a machine-readable report to stdout

Only run checks on trusted papers and projects. The check compiles both."

private structure Config where
  paper : Option FilePath := none
  project : FilePath := "."
  engine : String := "pdflatex"
  json : Bool := false

private def parseArgs (args : List String) (cfg : Config := {}) : Except String Config :=
  match args with
  | [] => if cfg.paper.isSome then .ok cfg else .error "Missing PAPER.tex."
  | "--project" :: dir :: rest => parseArgs rest {cfg with project := dir}
  | "--engine" :: engine :: rest =>
    if ["pdflatex", "xelatex", "lualatex"].contains engine then
      parseArgs rest {cfg with engine}
    else .error s!"Unsupported TeX engine '{engine}'."
  | "--json" :: rest => parseArgs rest {cfg with json := true}
  | arg :: rest =>
    if arg.startsWith "-" || cfg.paper.isSome then .error s!"Unexpected argument '{arg}'."
    else parseArgs rest {cfg with paper := some arg}

private def targetLocation (target : Target) : String := Id.run do
  let file := target.file.getD target.module
  let line := target.line.map (fun n => s!":{n}") |>.getD ""
  let col := target.column.map (fun n => s!":{n}") |>.getD ""
  return file ++ line ++ col

private def check (cfg : Config) : IO UInt32 := do
  let paper := cfg.paper.getD ""
  let items ← readDocument paper cfg.engine
  let refs := items.flatMap (·.references)
  let inspection ← try
    inspectProject cfg.project (refs.map (·.name.toName))
  catch e =>
    throw <| IO.userError s!"LR007: Cannot verify project '{cfg.project}': {e}"
  let mut errors := inspection.unfinished.map (s!"LR006: {·}")
  let mut warnings := #[]
  if items.isEmpty then
    warnings := warnings.push "No registered environment instances were typeset. Nothing was linked."
  for r in refs do
    let some target := inspection.declarations.find? r.name.toName
      | errors := errors.push s!"{r.file}:{r.line}: LR005: Unknown Lean declaration '{r.name}'."
        continue
    if target.axioms.contains "sorryAx" then
      errors := errors.push s!"{r.file}:{r.line}: LR006: '{r.name}' depends on sorryAx."
    let extra := target.axioms.filter fun a =>
      !["propext", "Classical.choice", "Quot.sound", "sorryAx"].contains a
    unless extra.isEmpty do
      warnings := warnings.push s!"{r.file}:{r.line}: '{r.name}' relies on {String.intercalate ", " extra.toList}."
  let ok := errors.isEmpty
  if cfg.json then
    let decls := refs.toList.filterMap fun r =>
      (inspection.declarations.find? r.name.toName).map fun target => (r.name, toJson target)
    IO.println <| Json.compress <| Json.mkObj [
      ("ok", toJson ok), ("paper", toJson paper.toString), ("project", toJson cfg.project.toString),
      ("modules", toJson inspection.modules), ("environments", toJson items),
      ("declarations", Json.mkObj decls), ("warnings", toJson warnings), ("errors", toJson errors)]
  else
    for item in items do
      IO.println s!"{item.file}:{item.line}  {item.environment} #{item.id}"
      for r in item.references do
        if let some target := inspection.declarations.find? r.name.toName then
          IO.println s!"  {r.file}:{r.line}  {r.name} -> {targetLocation target}"
    for w in warnings do IO.eprintln s!"Warning: {w}"
    for e in errors do IO.eprintln e
    let status := if ok then "PASS" else "FAIL"
    IO.println s!"{status}  environments {items.size} | references {refs.size} | \
      declarations {inspection.declarations.size} | project modules {inspection.modules.size}"
  return if ok then 0 else 1

private def failure (json : Bool) (message : String) (code : UInt32) : IO UInt32 := do
  if json then
    IO.println <| Json.compress <| Json.mkObj [("ok", toJson false), ("errors", toJson #[message])]
  else
    IO.eprintln message
  return code

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] => IO.println "LeanRef 0.1.0"; return 0
  | ["--help"] | ["-h"] | ["check", "--help"] => IO.println usage; return 0
  | "check" :: rest =>
    match parseArgs rest with
    | .error e => failure (rest.contains "--json") (e ++ "\n" ++ usage) 2
    | .ok cfg =>
      try check cfg catch e => failure cfg.json e.toString 1
  | _ => failure (args.contains "--json") usage 2
