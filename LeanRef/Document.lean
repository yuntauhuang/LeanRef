import LeanRef.Expectations

open Lean System

namespace LeanRef

structure Diagnostic where
  code : String
  message : String
  severity : String := "error"
  file : Option String := none
  line : Option Nat := none
  environment : Option String := none
  name : Option String := none
  part : Option Part := none
  field : Option String := none
  expected : Json := .null
  actual : Json := .null
  deriving ToJson, Inhabited

instance : ToString Diagnostic where
  toString d := Id.run do
    let pos := (d.file.map fun f => f ++ (d.line.map (s!":{·}")).getD "" ++ ": ").getD ""
    let values := if d.actual == .null || d.field == some "axioms" then "" else
      s!" Expected {d.expected.compress}, got {d.actual.compress}."
    return s!"{pos}{d.code}: {d.message}{values}"

structure Reference where
  name : String
  file : String
  line : Nat
  event : Nat
  expected : Expectations := {}
  checked : Array String := #[]
  deriving ToJson, Inhabited

structure Instance where
  id : Nat
  environment : String
  file : String
  line : Nat
  event : Nat
  kind : Option String := none
  references : Array Reference := #[]
  deriving ToJson, Inhabited

private def decode (s : String) : Except Diagnostic String := do
  if !s.contains '!' then return s
  let mut out := ""
  let mut escaped := false
  for ch in s.toList do
    if escaped then
      unless ch == '!' || ch == 'p' do
        throw {code := "LR004", message := "Invalid trace escape."}
      out := out.push (if ch == '!' then '!' else '|')
      escaped := false
    else if ch == '!' then escaped := true
    else out := out.push ch
  if escaped then throw {code := "LR004", message := "Incomplete trace escape."}
  return out

/-- Only consume a complete, balanced trace produced by the current TeX run.
    Each nested instance owns its own references, even for same-name nesting. -/
def parseTrace (lines : Array String) : Except Diagnostic (Array Instance) := do
  unless lines[0]? == some "LeanRef/0.2" && lines.back? == some "END" do
    throw {code := "LR004", message := "Incomplete or unsupported LeanRef trace."}
  let mut registrations : Std.HashMap String (Option String) := {}
  let mut result : Array Instance := #[]
  let mut stack : List Nat := []
  for event in [1:lines.size - 1] do
    let raw := lines[event]!
    let malformed : Diagnostic := {code := "LR004", message := s!"Invalid LeanRef record: {raw}"}
    match ← (raw.splitOn "|").mapM decode with
    | ["D", line, file, environment, options] =>
      let some line := line.toNat? | throw malformed
      unless result.isEmpty && !environment.isEmpty do throw malformed
      let problem : String → Diagnostic := fun message =>
        {code := "LR008", message, file := some (file.replace "\"" ""), line := some line,
         environment := some environment, field := some "kind"}
      let kind ← (parseRegistration options).mapError problem
      if let some old := registrations[environment]? then
        if old != kind then throw (problem s!"Conflicting registrations for '{environment}'.")
      registrations := registrations.insert environment kind
    | ["B", serial, line, file, environment] =>
      let some id := serial.toNat? | throw malformed
      let some line := line.toNat? | throw malformed
      let some kind := registrations[environment]? | throw malformed
      unless id == result.size + 1 do throw malformed
      stack := id :: stack
      result := result.push {id, environment, kind, file := file.replace "\"" "", line, event}
    | ["R", serial, line, file, name, options] =>
      let some id := serial.toNat? | throw malformed
      let some line := line.toNat? | throw malformed
      unless stack.head? == some id do throw malformed
      let file := file.replace "\"" ""
      let item := result[id - 1]!
      let problem : String → Diagnostic := fun message =>
        {code := "LR008", message, file := some file, line := some line,
         environment := some item.environment, name := some name}
      if name.toName.isAnonymous then
        throw {problem s!"Invalid Lean name '{name}'." with code := "LR003"}
      let expected ← (parseExpectations options).mapError problem
      if expected.occurs.isSome && item.kind.any (· != "theorem") then
        throw (problem "The 'occurs' option only applies to theorems.")
      result := result.modify (id - 1) fun inst =>
        {inst with references := inst.references.push {name, file, line, expected, event}}
    | ["E", serial] =>
      let some id := serial.toNat? | throw malformed
      unless stack.head? == some id do throw malformed
      let item := result[id - 1]!
      if item.references.isEmpty then
        throw {code := "LR001", message := s!"'{item.environment}' has no Lean reference.",
               file := some item.file, line := some item.line, environment := some item.environment}
      stack := stack.drop 1
    | _ => throw malformed
  unless stack.isEmpty do throw {code := "LR004", message := "Unclosed LeanRef instance."}
  return result

/-- Bundle the exact matching style, so the executable can be used from other projects. -/
private def style : String := include_str "../tex/leanref.sty"

private def texPath (p : FilePath) := p.toString.replace "\\" "/"

def readTrace (paper : FilePath) (engine : String) : IO (Array String) := do
  unless paper.extension == some "tex" && (← paper.pathExists) do
    throw <| IO.userError s!"Expected an existing .tex file: {paper}"
  let paper ← IO.FS.realPath paper
  let some filename := paper.fileName | throw <| IO.userError s!"Invalid file: {paper}"
  IO.FS.withTempDir fun tmp => do
    -- Suppress auxiliary files for \include{chapters/...} in the empty
    -- output directory. The independent LeanRef trace stays enabled.
    IO.FS.writeFile (tmp / "leanref.sty") ("\\nofiles\n" ++ style)
    let inputs := (← IO.getEnv "TEXINPUTS").getD ""
    let path := s!"{texPath tmp}{System.SearchPath.separator}{inputs}"
    let output ← IO.Process.output {
      cmd := engine
      cwd := paper.parent
      env := #[("TEXINPUTS", some path), ("max_print_line", some "4096")]
      args := #["-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
                "-file-line-error", s!"-output-directory={texPath tmp}", s!"./{filename}"]
    }
    unless output.exitCode == 0 do
      let log := ((output.stdout ++ "\n" ++ output.stderr).replace "\r" "").trimAscii.copy.splitOn "\n"
      if let some msg := log.find? (fun s => (s.splitOn "Package leanref Error:").length > 1) then
        throw <| IO.userError (msg.replace "Package leanref Error: " "")
      let tail := String.intercalate "\n" (log.drop (log.length - 18))
      throw <| IO.userError s!"{engine} failed for {paper}:\n{tail}"
    let trace := tmp / (FilePath.mk filename).withExtension "leanref"
    unless ← trace.pathExists do
      throw <| IO.userError "LR004: No LeanRef trace. Add \\usepackage{leanref} to the preamble."
    IO.FS.lines trace

def readDocument (paper : FilePath) (engine : String) : IO (Array Instance) := do
  IO.ofExcept <| (parseTrace (← readTrace paper engine)).mapError toString

end LeanRef
