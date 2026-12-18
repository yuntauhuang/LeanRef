import Lean.Data.Json

open Lean System

namespace LeanRef

structure Reference where
  name : String
  file : String
  line : Nat
  deriving ToJson, Inhabited

structure Instance where
  id : Nat
  environment : String
  file : String
  line : Nat
  references : Array Reference := #[]
  deriving ToJson, Inhabited

/-- Only consume a complete, balanced trace produced by the current TeX run.
    Each nested instance owns its own references, even for same-name nesting. -/
def parseTrace (lines : Array String) : Except String (Array Instance) := do
  unless lines[0]? == some "LeanRef/0.1" && lines.back? == some "END" do
    throw "LR004: Incomplete or unsupported LeanRef trace."
  let mut result : Array Instance := #[]
  let mut stack : List Nat := []
  for raw in lines.extract 1 (lines.size - 1) do
    let malformed := s!"LR004: Invalid LeanRef record: {raw}"
    match raw.splitOn "|" with
    | ["B", serial, line, file, environment] =>
      let some id := serial.toNat? | throw malformed
      let some line := line.toNat? | throw malformed
      unless id == result.size + 1 && !environment.isEmpty do throw malformed
      stack := id :: stack
      result := result.push {id, environment, file := file.replace "\"" "", line}
    | "R" :: serial :: line :: file :: parts =>
      let some id := serial.toNat? | throw malformed
      let some line := line.toNat? | throw malformed
      unless stack.head? == some id do throw malformed
      let name := String.intercalate "|" parts
      if name.toName.isAnonymous then
        throw s!"{file}:{line}: LR003: Invalid Lean name '{name}'."
      result := result.modify (id - 1) fun item =>
        {item with references := item.references.push {name, file := file.replace "\"" "", line}}
    | ["E", serial] =>
      let some id := serial.toNat? | throw malformed
      unless stack.head? == some id do throw malformed
      let item := result[id - 1]!
      if item.references.isEmpty then
        throw s!"{item.file}:{item.line}: LR001: '{item.environment}' has no Lean reference."
      stack := stack.drop 1
    | _ => throw malformed
  unless stack.isEmpty do throw "LR004: Unclosed LeanRef instance."
  return result

/-- Bundle the exact matching style, so the executable can be used from other projects. -/
private def style : String := include_str "../tex/leanref.sty"

private def texPath (p : FilePath) := p.toString.replace "\\" "/"

def readDocument (paper : FilePath) (engine : String) : IO (Array Instance) := do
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
      let log := ((output.stdout ++ "\n" ++ output.stderr).replace "\r" "").trim.splitOn "\n"
      if let some msg := log.find? (fun s => (s.splitOn "Package leanref Error:").length > 1) then
        throw <| IO.userError (msg.replace "Package leanref Error: " "")
      let tail := String.intercalate "\n" (log.drop (log.length - 18))
      throw <| IO.userError s!"{engine} failed for {paper}:\n{tail}"
    let trace := tmp / (FilePath.mk filename).withExtension "leanref"
    unless ← trace.pathExists do
      throw <| IO.userError "LR004: No LeanRef trace. Add \\usepackage{leanref} to the preamble."
    IO.ofExcept <| parseTrace (← IO.FS.lines trace)

end LeanRef
