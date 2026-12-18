import LeanRef.Document

open Lean LeanRef System

private def expect (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw <| IO.userError message
  IO.println s!"ok  {message}"

private def containsText (text part : String) : Bool := (text.splitOn part).length > 1

private def article (body : String) : String :=
  r"\documentclass{article}
\usepackage[hidden]{leanref}
\newtheorem{claim}{Claim}
\newtheorem{note}{Note}
\LeanRefDeclareEnvironment{claim}
\LeanRefDeclareEnvironment{claim}
\begin{document}
" ++ body ++ "\n\\end{document}\n"

private def testTeX (dir : FilePath) : IO Unit := do
  let paper := dir / "paper with spaces.tex"
  let checkError := fun (label body code : String) => do
    IO.FS.writeFile paper (article body)
    let result ← (readDocument paper "pdflatex").toBaseIO
    match result with
    | .error e => expect (containsText e.toString code) s!"{label} ({code})"
    | .ok _ => throw <| IO.userError s!"Unexpected success: {label}"
  checkError "each instance needs its own reference"
    r"\begin{claim}A\leanref{A.one}\end{claim}
      \begin{claim}B % \leanref{A.two}
      \end{claim}" "LR001"
  checkError "nested claims cannot discharge the outer claim"
    r"\begin{claim}A\begin{claim}B\leanref{A.one}\end{claim}\end{claim}" "LR001"
  checkError "ordinary text" r"Text \leanref{A.one}" "LR002"
  checkError "unregistered environment" r"\begin{note}\leanref{A.one}\end{note}" "LR002"
  checkError "unregistered inner environment"
    r"\begin{claim}A\begin{note}\leanref{A.one}\end{note}\end{claim}" "LR002"
  checkError "empty name" r"\begin{claim}A\leanref{  }\end{claim}" "LR003"
  checkError "malformed name" r"\begin{claim}A\leanref{A..one}\end{claim}" "LR003"
  IO.FS.writeFile paper (article r"\begin{note}Plain note.\end{note}
\verb|\leanref{not.a.ref}|
\iffalse\begin{claim}Unused\end{claim}\fi
\begin{claim}Outer.
  \begin{claim}Inner.\leanref{Test.α}\end{claim}
  {\leanref{Test.outer_a}}\leanref{Test.outer_b}
\end{claim}")
  let items ← readDocument paper "pdflatex"
  expect (items.size == 2 && items[0]!.references.map (·.name) == #["Test.outer_a", "Test.outer_b"]
    && items[1]!.references.map (·.name) == #["Test.α"]
    && items[0]!.file == "paper with spaces.tex")
    "nesting, grouping, UTF-8, duplicate registration and ignored text"
  IO.FS.createDirAll (dir / "chapters")
  IO.FS.writeFile (dir / "chapters" / "one.tex") r"\begin{claim}A\leanref{A.one}\end{claim}"
  IO.FS.writeFile paper (article r"\include{chapters/one}")
  let included ← readDocument paper "pdflatex"
  expect (included.size == 1 && included[0]!.file == "chapters/one.tex")
    "subdirectory includes retain their source path"
  IO.FS.writeFile paper r"\documentclass{article}\begin{document}No style.\end{document}"
  IO.FS.writeFile (paper.withExtension "leanref") "LeanRef/0.1\nEND\n"
  let err ← (readDocument paper "pdflatex").toBaseIO
  expect (err matches .error _) "missing package cannot reuse a stale trace"
  expect (!(← (paper.withExtension "pdf").pathExists)) "checks leave no PDF in the source directory"
  IO.FS.writeFile paper (article r"\begin{note}No formal claim here.\end{note}")
  expect (← readDocument paper "pdflatex").isEmpty
    "unregistered environments need no references"

private def runCLI (dir : FilePath) (args : Array String) (code : UInt32) : IO Json := do
  let exe := ((← IO.appDir) / "leanref").addExtension FilePath.exeExtension
  let out ← IO.Process.output {cmd := exe.toString, cwd := some dir, args := args.push "--json"}
  let msg := s!"exit {out.exitCode}\n{out.stderr}\n{out.stdout}"
  unless out.exitCode == code do throw <| IO.userError msg
  let .ok report := Json.parse out.stdout | throw <| IO.userError msg
  unless report.getObjValD "ok" == toJson (code == 0) do throw <| IO.userError msg
  return report

private def testProject (dir : FilePath) : IO Unit := do
  IO.FS.writeFile (dir / "lakefile.lean") r"import Lake
open Lake DSL
package proof
@[default_target]
lean_lib Proof
lean_lib Extra
lean_exe first where
  root := `First
lean_exe second where
  root := `Second
"
  IO.FS.writeFile (dir / "lean-toolchain") "leanprover/lean4:v4.23.0\n"
  IO.FS.writeFile (dir / "Proof.lean") r"namespace Proof
def zero : Nat := 0
theorem zero_eq : zero = 0 := rfl
axiom premise : True
theorem conditional : True := premise
end Proof
-- theorem ghost : True := by trivial
"
  IO.FS.writeFile (dir / "Extra.lean") "theorem extra : True := True.intro\n"
  for exe in ["First", "Second"] do
    IO.FS.writeFile (dir / s!"{exe}.lean") s!"def {exe}.value : Nat := 1\ndef main : IO Unit := pure ()\n"
  IO.FS.createDirAll (dir / "Proof")
  let sub := dir / "Proof" / "Detached.lean"
  IO.FS.writeFile sub "def Proof.unlinked : Nat := 2\n"
  let paper := dir / "paper.tex"
  let args := #["check", "paper.tex"]
  let valid := article r"\begin{claim}A\leanref{Proof.zero}\leanref{Proof.zero_eq}\end{claim}
\begin{claim}B\leanref{Proof.zero_eq}\leanref{extra}\leanref{Proof.conditional}
\leanref{First.value}\leanref{Second.value}\leanref{Nat.add_comm}\end{claim}"
  IO.FS.writeFile paper valid
  let report ← runCLI dir args 0
  let decls := report.getObjValD "declarations"
  let origin := decls.getObjValD "Proof.zero_eq"
  expect (origin.getObjValD "line" == toJson 3 && origin.getObjValD "file" == toJson "Proof.lean")
    "compiled declaration locations"
  expect ((report.getObjValD "modules").getArr?.toOption.map (·.size) == some 5
    && (report.getObjValD "environments").getArr?.toOption.map (·.size) == some 2)
    "all libraries, detached submodules, multiple references and reuse"
  expect (decls.getObjValD "First.value" != Json.null && decls.getObjValD "Second.value" != Json.null)
    "independent executables may each define main"
  expect (decls.getObjValD "Nat.add_comm" != Json.null &&
    containsText (report.getObjValD "warnings").compress "Proof.premise")
    "imported declarations and transitive axiom disclosure"
  IO.FS.writeFile paper (article r"\begin{claim}A\leanref{Proof.ghost}\leanref{No.such}\end{claim}")
  let missing ← runCLI dir args 1
  let errors := (missing.getObjValD "errors").compress
  expect (containsText errors "LR005" && containsText errors "No.such" && containsText errors "Proof.ghost")
    "unknown names, including declarations mentioned only in comments"
  IO.FS.writeFile paper valid
  IO.FS.writeFile sub "private theorem unfinished : False := by sorry\n"
  let hidden ← runCLI dir args 1
  expect (containsText (hidden.getObjValD "errors").compress "LR006")
    "reject private unfinished proofs outside the import graph"
  IO.FS.writeFile sub "theorem unfinished : False := by admit\n"
  let incomplete ← runCLI dir args 1
  expect (containsText (incomplete.getObjValD "errors").compress "LR006")
    "reject admit in a module absent from the default import graph"
  IO.FS.writeFile sub "theorem broken : False := True.intro\n"
  let broken ← runCLI dir args 1
  expect (containsText (broken.getObjValD "errors").compress "LR007")
    "a project build error fails the check even when all references exist"
  IO.FS.writeFile (dir / "lean-toolchain") "leanprover/lean4:v4.0.0\n"
  let mismatch ← runCLI dir args 1
  expect (containsText mismatch.compress "v4.0.0") "reject conflicting toolchain pins"
  let usage ← runCLI dir #["check", "paper.tex", "--engine", "unsupported"] 2
  expect (containsText usage.compress "Unsupported") "invalid CLI options have exit code 2"

def main : IO Unit := do
  expect ((parseTrace #["LeanRef/0.1", "B|1|1|paper.tex|a", "END"]).toOption.isNone)
    "partial records fail closed"
  expect ((parseTrace #["LeanRef/0.1", "B|1|1|paper.tex|a", "B|2|2|paper.tex|b",
    "R|1|3|paper.tex|Foo.bar", "E|2", "E|1", "END"]).toOption.isNone)
    "a trace cannot assign an inner reference to its parent"
  IO.FS.withTempDir fun tmp => do
    let dir := tmp / "trusted project"
    IO.FS.createDirAll dir
    testTeX dir
    testProject dir
  IO.println "All LeanRef tests passed."
