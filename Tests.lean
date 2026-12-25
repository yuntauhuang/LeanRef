import LeanRef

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
lean_exe «second-app» where
  root := `Second
"
  IO.FS.writeFile (dir / "lean-toolchain") s!"{Lean.toolchain}\n"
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
  -- Elan accepts release pins both with and without the leading 'v'.
  IO.FS.writeFile (dir / "lean-toolchain") s!"leanprover/lean4:{Lean.versionString}\n"
  IO.FS.writeFile sub r"module
namespace Proof
private axiom localAssumption : True
public theorem fromPrivate : True := localAssumption
end Proof
"
  IO.FS.writeFile paper (article r"\begin{claim}A\leanref{Proof.fromPrivate}\end{claim}")
  let modular ← runCLI dir args 0
  let fromPrivate := (modular.getObjValD "declarations").getObjValD "Proof.fromPrivate"
  expect (fromPrivate.getObjValD "module" == toJson "Proof.Detached" &&
    containsText (fromPrivate.getObjValD "axioms").compress "localAssumption")
    "unprefixed release pin and private axiom in an imported module"
  IO.FS.writeFile paper (article r"\begin{claim}A\leanref{Proof.ghost}\leanref{No.such}\end{claim}")
  let missing ← runCLI dir args 1
  let errors := (missing.getObjValD "errors").compress
  expect (containsText errors "LR005" && containsText errors "No.such" && containsText errors "Proof.ghost")
    "unknown names, including declarations mentioned only in comments"
  IO.FS.writeFile paper valid
  IO.FS.writeFile sub "module\nprivate theorem unfinished : False := by sorry\n"
  let hidden ← runCLI dir args 1
  expect (containsText (hidden.getObjValD "errors").compress "LR006")
    "reject private unfinished proofs in detached modules"
  IO.FS.writeFile sub "private theorem unfinished : False := by sorry\n"
  let legacy ← runCLI dir args 1
  expect (containsText (legacy.getObjValD "errors").compress "LR006")
    "reject private unfinished proofs in legacy files"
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

private def testOptions : IO Unit := do
  let some e := (parseExpectations
      "part = 1/2, binders={implicit:@sort, strictImplicit:Nat, inst:Mul, @var, Eq}, head=Eq, occurs={P.d:3, Q.f:1}").toOption
    | throw <| IO.userError "Valid reference rejected."
  expect (e.complete && e.part.map toString == some "1/2" &&
    e.binders == some #["implicit:@sort", "strictImplicit:Nat", "inst:Mul", "@var", "Eq"] &&
    (e.occurs.bind fun m => m.find? `P.d) == some 3 && (e.occurs.bind fun m => m.find? `Q.f) == some 1)
    "parse literal keys, nested lists and multiple constants"
  let empty := (parseExpectations "binders={}").toOption.bind (·.binders)
  let omitted := (parseExpectations "").toOption.bind (·.binders)
  expect (empty == some #[] && omitted.isNone) "zero binders differ from an omitted constraint"
  for bad in ["binder={}", "kind=theorem", "head=Eq,head=Eq", "head=", "head={}", "binders=",
              "binders={Nat,}", "binders={Nat", "binders={wrong:Nat}", "binders={@any}",
              "part=1/0", "part=0/1", "part=1/2/3", "part=2/1", "part=-1/2", "occurs={X:0}",
              "occurs={X:2,X:3}", "occurs={}", "occurs={A..B:1}", "head=Eq,"] do
    if (parseExpectations bad).toOption.isSome then throw <| IO.userError s!"Invalid option passed: {bad}"
  expect (["kind=axiom", "kind=", "kind=theorem,kind=theorem", "part=1/1"].all
     fun bad => (parseRegistration bad).toOption.isNone) "invalid registration and reference options fail"
  let trace := #["LeanRef/0.2", "D|1|t.tex|a|kind=theorem", "B|1|1|t.tex|a"]
  let ref := "R|1|2|t.tex|Test.x|head=Eq"
  let finish := #["E|1", "END"]
  expect ((parseTrace #["LeanRef/0.1", "END"]).toOption.isNone &&
    (parseTrace (trace ++ #[ref, "E|1"])).toOption.isNone &&
    (parseTrace (trace ++ #["R|1|2|t.tex|Test.x"] ++ finish)).toOption.isNone)
    "obsolete, incomplete and truncated traces fail closed"
  expect ((parseTrace (trace ++ #["B|2|2|t.tex|a", ref, "E|2"] ++ finish)).toOption.isNone)
    "a trace cannot assign an inner reference to its parent"
  expect ((parseTrace (trace ++ #["R|1|2|bad!x.tex|Test.x|"] ++ finish)).toOption.isNone)
    "reject malformed escapes"
  let some doc := (parseTrace (trace ++ #["R|1|2|a!pb!!p.tex|Test.α|binders={}"] ++ finish)).toOption
    | throw <| IO.userError "Invalid decoded trace."
  expect (doc[0]!.references[0]!.file == "a|b!p.tex") "trace escaping is reversible"

private def diagnostic (j : Json) (code : String) (name : String := "") : IO Json := do
  for d in ((j.getObjValD "diagnostics").getArr?.toOption.getD #[]) do
    if d.getObjValD "code" == toJson code && (name == "" || d.getObjValD "name" == toJson name) then
      return d
  throw <| IO.userError s!"Missing {code} {name} in {j.compress}"

private def strictArticle (body : String) : String :=
  (article body).replace r"\LeanRefDeclareEnvironment{claim}" r"\LeanRefDeclareEnvironment[kind=theorem]{claim}"

private def claim (options name : String) : String :=
  "\\begin{claim}Test.\\leanref[" ++ options ++ "]{" ++ name ++ "}\\end{claim}\n"


private def testStrict (dir : FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let sample := (← IO.currentDir) / "examples" / "basic"
  for f in ["lakefile.toml", "lean-toolchain", "paper.tex", "addition.tex", "strict.tex", "strict-addition.tex"] do
    IO.FS.writeFile (dir / f) (← IO.FS.readFile (sample / f))
  let more := r"
namespace Paper
theorem restricted (m n : Nat) (_h : m = 0) : double (m+n) = double m + double n := double_add m n
theorem reflexive (m n : Nat) : double (m+n) = double (m+n) := rfl
theorem collision (m n : Nat) : double (m+n) = double (m+n) + double 0 := rfl
theorem helperOnly (m n : Nat) : m+n = n+m := by
  have aux := double_add m n
  exact Nat.add_comm _ _
theorem reverse_comm {α : Type} [Mul α] (x y : α) (h : y*x = x*y) : x*y = y*x := h.symm
theorem renamed {β : Type} [Mul β] (a b : β) (p : b*a = a*b) : a*b = b*a := p.symm
theorem explicit (α : Type) [Mul α] (x y : α) (h : y*x = x*y) : x*y = y*x := h.symm
axiom premise : True
theorem assumed : True := premise
theorem transitive : True := assumed
opaque data : Nat := 0
end Paper
"
  IO.FS.writeFile (dir / "Paper.lean") ((← IO.FS.readFile (sample / "Paper.lean")) ++ more)
  let basic := #["check", "paper.tex"]
  let strict := #["check", "strict.tex", "--strict-refs"]
  let original ← runCLI dir basic 0
  let oldShape := (original.getObjValD "declarations").getObjValD "Paper.double_add"
  expect (oldShape.getObjValD "binders" == toJson #["Nat", "Nat"] &&
          oldShape.getObjValD "head" == toJson "Eq") "legacy documents expose the compiled shape"
  let old ← runCLI dir (basic.push "--strict-refs") 1
  let _ ← diagnostic old "LR014" "Paper.double"
  let good ← runCLI dir strict 0
  let decls := good.getObjValD "declarations"
  let count := fun n => ((decls.getObjValD n).getObjValD "occurs").getObjValD "Paper.double"
  expect (good.getObjValD "mode" == toJson "strict-refs" && count "Paper.double_zero" == toJson 1 &&
    count "Paper.double_add" == toJson 3 && good.getObjValD "semanticEquivalence" == toJson "not_checked")
    "legacy and strict papers, reused declarations and conclusion counts"
  let chapter := dir / "strict-addition.tex"
  let addition ← IO.FS.readFile chapter
  let change := fun (name code field : String) (actual : Json) => do
    IO.FS.writeFile chapter (addition.replace "Paper.double_add" name)
    let j ← runCLI dir strict 1
    let d ← diagnostic j code name
    expect (d.getObjValD "field" == toJson field && d.getObjValD "actual" == actual &&
            d.getObjValD "file" == toJson "strict-addition.tex" && d.getObjValD "line" == toJson 7 &&
            d.getObjValD "part" == toJson "2/2") s!"{code} {name} with exact field, location and actual value"
    return d
  let _ ← change "Paper.double" "LR010" "kind" (toJson "definition")
  let _ ← change "Nat.add_comm" "LR013" "occurs.Paper.double" (toJson 0)
  let _ ← change "Paper.reflexive" "LR013" "occurs.Paper.double" (toJson 2)
  let _ ← change "Paper.helperOnly" "LR013" "occurs.Paper.double" (toJson 0)
  let d ← change "Paper.restricted" "LR011" "binders" (toJson #["Nat", "Nat", "Eq"])
  expect (d.getObjValD "expected" == toJson #["Nat","Nat"]) "extra hypothesis in the Lean type"
  let line := r"\leanref[part=2/2,binders={Nat,Nat},head=Eq,occurs={Paper.double:3}]{Paper.double_add}"
  IO.FS.writeFile chapter (addition.replace line "")
  let missing ← diagnostic (← runCLI dir strict 1) "LR009"
  expect (missing.getObjValD "line" == toJson 1 &&
    containsText (missing.getObjValD "message").compress "2/2") "missing part points to the environment opening"
  for variant in [addition.replace "d(m)+d(n)." "d(m)+d(n)+1.",
                  addition.replace "Paper.double_add" "Paper.collision"] do
    IO.FS.writeFile chapter variant
    let j ← runCLI dir strict 0
    expect (j.getObjValD "semanticEquivalence" == toJson "not_checked")
      "a changed TeX formula or matching shape never certifies semantic equivalence"
  IO.FS.writeFile chapter addition
  let run := fun (doc : String) (enforce : Bool) (status : UInt32) => do
    IO.FS.writeFile (dir / "paper.tex") doc
    runCLI dir (if enforce then basic.push "--strict-refs" else basic) status
  let poly := "part=1/1,binders={implicit:@sort,inst:Mul,@var,@var,Eq},head=Eq"
  let theoremRef := "part=1/1,binders={},head=Eq,occurs={Paper.double:1}"
  let both := strictArticle <| claim poly "Paper.reverse_comm" ++ claim poly "Paper.renamed" ++
    r"\begin{claim}Outer.
      \begin{claim}Inner.\leanref[part=1/1, binders={}, head=Eq,
        occurs={Paper.double:1, Eq:1}]{Paper.double_zero}\end{claim}
      \leanref[part=2/2,binders={Nat,Nat},head=Eq]{Paper.double_add}
      \leanref[part=1/2,binders={},head=Eq,occurs={Paper.double:1}]{Paper.double_zero}
    \end{claim}"
  let nested ← run both true 0
  let shared := (nested.getObjValD "declarations").getObjValD "Paper.double_zero"
  expect ((shared.getObjValD "occurs").getObjValD "Eq" == toJson 1 &&
    (shared.getObjValD "occurs").getObjValD "Paper.double" == toJson 1)
    "hidden, nested, multiline references, out-of-order parts, renamed variables and merged requests"
  let wrong := strictArticle <|
    claim poly "Paper.explicit" ++ claim (poly.replace ",Eq}" "}") "Paper.reverse_comm" ++
    claim "part=1/1,binders={},head=Iff" "Paper.double_zero" ++
    claim "part=1/1,binders={},head=Nat" "Paper.data"
  let mismatches ← run wrong false 1
  let _ ← diagnostic mismatches "LR011" "Paper.explicit"
  let _ ← diagnostic mismatches "LR011" "Paper.reverse_comm"
  let _ ← diagnostic mismatches "LR010" "Paper.data"
  let head ← diagnostic mismatches "LR012" "Paper.double_zero"
  expect (head.getObjValD "expected" == toJson "Iff" && head.getObjValD "actual" == toJson "Eq")
    "default mode checks every supplied constraint and collects independent failures"
  let _ ← run ((strictArticle (claim "part=1/1,binders={},head=@sort" "Nat")).replace
    "kind=theorem" "kind=inductive") true 0
  let missingField := strictArticle (claim "part=1/1,head=Eq" "Paper.double_zero")
  let _ ← run missingField false 0
  let _ ← diagnostic (← run missingField true 1) "LR014" "Paper.double_zero"
  let ax := strictArticle (claim "part=1/1,binders={},head=True" "Paper.transitive")
  let warning ← diagnostic (← run ax false 0) "LR015"
  let fatal ← diagnostic (← run ax true 1) "LR015"
  expect (warning.getObjValD "severity" == toJson "warning" && fatal.getObjValD "severity" == toJson "error")
    "additional transitive axioms are fatal in strict mode"
  let _ ← diagnostic (← run (article "Plain text.") false 0) "LR014"
  let _ ← diagnostic (← run (article "Plain text.") true 1) "LR014"
  let _ ← diagnostic (← run (strictArticle (claim theoremRef "No.such")) true 1) "LR005"
  let typo := strictArticle (claim "part=1/1,binder={},head=Eq" "Paper.double_zero")
  for enforce in [false, true] do
    let _ ← diagnostic (← run typo enforce 1) "LR008"
  let conflict := (article "Test").replace r"\begin{document}"
    r"\LeanRefDeclareEnvironment[kind=definition]{claim}\begin{document}"
  let _ ← diagnostic (← run conflict false 1) "LR008"
  let _ ← diagnostic (← run (strictArticle r"\begin{claim}A\end{claim}") true 1) "LR001"
  let _ ← diagnostic (← run (strictArticle r"\begin{note}\leanref{Paper.double}\end{note}") true 1) "LR002"
  expect true "empty coverage, missing fields, invalid keys, conflicting registration and TeX failures"
  let badParts := article r"
    \begin{claim}\leanref[part=1/2]{Paper.double_zero}\leanref[part=1/2]{Paper.double_add}\end{claim}
    \begin{claim}\leanref[part=1/2]{Paper.double_zero}\leanref[part=2/3]{Paper.double_add}\end{claim}
    \begin{claim}\leanref[part=1/2]{Paper.double_zero}\leanref{Paper.double_add}\end{claim}
    \begin{claim}\leanref[part=1/2]{Paper.double_zero}\leanref[part=2/2]{Paper.double_zero}\end{claim}
    \begin{claim}\leanref[part=1/99999999999999999]{Paper.double_zero}\end{claim}"
  let parts ← run badParts false 1
  let ds := (parts.getObjValD "diagnostics").getArr?.toOption.getD #[]
  expect (ds.size == 5 && ds.all (fun d => d.getObjValD "code" == toJson "LR009"))
    "duplicate parts, conflicting totals, mixed groups, repeated names and huge denominators"

private def testScopeTrace : IO Unit := do
  let names := standardResults
  let start := #["LeanRef/0.3"] ++ names.map (fun n => s!"S|{n}|theorem") ++
    (watchNames names).map (fun n => s!"S|{n}|observe")
  let finish := #["F|0|0", "END"]
  let valid := start ++ finish
  let bad := #[#["LeanRef/0.2", "END"], #["LeanRef/0.3", "END"],
    valid.set! 1 "S|lemma|theorem", valid.set! 1 "S|theorem|observe",
    start ++ #["DISABLED"] ++ finish, start ++ #["END"], start ++ #["F|1|0", "END"],
    start ++ #["O|1|t.tex|claim"] ++ finish, start ++ #["F|0|0"],
    start ++ #["B|1|1|t.tex|lemma", "F|1|0", "END"]]
  expect ((parseDocument valid names).isOk && (parseDocument valid).isOk == false &&
    bad.all (fun lines => !(parseDocument lines names).isOk))
    "result scope rejects stale, disabled, incomplete, inconsistent or unrequested policy records"
  expect (["a", "Lemma3*", "main-result"].all validResultName &&
    ["", "1", "*", "x**", "a,b", "x y", "a|b", "document", "a/b", "x%", "x}", "\\foo",
     "a#2", "☃"].all (fun n => !validResultName n))
    "literal result names cannot insert TeX or extra names"

private def testResultScope (dir : FilePath) : IO Unit := do
  let args := #["check", "results.tex", "--scope", "results"]
  let write := fun (preamble body : String) => IO.FS.writeFile (dir / "results.tex") <|
    r"\documentclass{article}
\usepackage{amsthm}
\usepackage[hidden]{leanref}
\newtheorem{theorem}{Theorem}
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}{Proposition}
\newtheorem{corollary}{Corollary}
\newtheorem*{claim}{Claim}
\newtheorem*{satz*}{Satz}
\newtheorem{definition}{Definition}
" ++ preamble ++ "\n\\begin{document}\n" ++ body ++ "\n\\end{document}\n"
  let zero := r"\leanref[part=1/1,binders={},head=Eq]{Paper.double_zero}"
  let good := "\\begin{theorem}[Title]\\label{t:a}\\label{t:b}Test." ++ zero ++ "\\end{theorem}"
  let scope := fun (j : Json) => j.getObjValD "scope"
  let array := fun (j : Json) (name : String) => (j.getObjValD name).getArr?.toOption.getD #[]
  for switches in [#["--result-env", "claim"], #["--scope", "other"],
    #["--scope", "results", "--result-env", "foo,bar"], #["--scope", "results", "--scope", "results"]] do
    let _ ← diagnostic (← runCLI dir (#["check", "results.tex"] ++ switches) 2) "Usage"
  expect true "invalid scope and extension arguments are usage errors"
  write r"\LeanRefDeclareEnvironment{theorem}
\LeanRefDeclareEnvironment[kind=theorem]{theorem}"
    (good ++ r"\begin{lemma}A" ++ zero ++ r"\end{lemma}
\begin{claim}First.\end{claim}\begin{claim}Second.\end{claim}
\begin{definition}Outside.\end{definition}
\iffalse\begin{lemma}Skipped.\end{lemma}\fi")
  let passed ← runCLI dir (args.push "--strict-refs") 0
  let s := scope passed
  let items := array s "instances"
  let outside := array s "outside"
  expect (s.getObjValD "complete" == toJson true && s.getObjValD "active" == toJson standardResults &&
    (array s "registrations").size == 2 && items.size == 2 &&
    items[0]!.getObjValD "source" == toJson "both" && items[1]!.getObjValD "source" == toJson "scope" &&
    outside.size == 2 && outside[1]!.getObjValD "count" == toJson 2 &&
    items.all (fun i => i.getObjValD "status" == toJson "theorems"))
    "strict result scope supplies kinds, merges registrations and separates watched names"
  let extra := args ++ #["--result-env", "satz*", "--result-env", "satz*", "--result-env", "theorem"]
  write r"\newcommand{\repeated}{\begin{satz*}A\leanref{Paper.double_zero}\end{satz*}}"
    r"\repeated\repeated\begin{proposition}\leanref{Paper.double_add}\end{proposition}
\begin{corollary}\leanref{Paper.double_zero}\end{corollary}"
  let more := scope (← runCLI dir extra 0)
  expect ((array more "instances").size == 4 &&
    more.getObjValD "active" == toJson (standardResults.push "satz*"))
    "aliases extend the scope once and repeated macro expansions count separately"
  IO.FS.writeFile (dir / "omitted.tex") r"\begin{lemma}No registration or label.\end{lemma}"
  write r"\LeanRefDeclareEnvironment[kind=theorem]{theorem}"
    (good ++ "\n" ++ r"\input{omitted}
\begin{lemma}\begin{lemma}Inner.\leanref{Paper.double_zero}\end{lemma}\end{lemma}")
  let omissions ← runCLI dir args 1
  let missing := array omissions "diagnostics"
  expect (missing.size == 2 && missing.all (fun d => d.getObjValD "code" == toJson "LR001") &&
    missing[0]!.getObjValD "file" == toJson "omitted.tex" && missing[0]!.getObjValD "line" == toJson 1 &&
    (array (scope omissions) "instances").size == 4 && (scope omissions).getObjValD "complete" == toJson true)
    "collect omissions across files and nested instances even without registration or labels"
  write r"\LeanRefDeclareEnvironment[kind=definition]{lemma}" good
  let conflict ← runCLI dir args 1
  let d ← diagnostic conflict "LR016"
  expect (d.getObjValD "expected" == toJson "theorem" && d.getObjValD "actual" == toJson "definition" &&
    (scope conflict).getObjValD "complete" == toJson false)
    "even unused registrations cannot contradict the requested role"
  write "" r"\begin{lemma}\leanref{Paper.double_zero}\leanref{Paper.double}\end{lemma}
\begin{proposition}\leanref{No.such}\end{proposition}"
  let wrong ← runCLI dir args 1
  let _ ← diagnostic wrong "LR010" "Paper.double"
  let _ ← diagnostic wrong "LR005" "No.such"
  let statuses := (array (scope wrong) "instances").map (·.getObjValD "status")
  expect (statuses == #[toJson "wrong_kind", toJson "unresolved"])
    "a true theorem does not excuse a definition in the same result"
  write r"\LeanRefDeclareEnvironment[kind=definition]{definition}"
    r"\begin{definition}\leanref{Paper.double}\end{definition}"
  let empty ← runCLI dir args 1
  let _ ← diagnostic empty "LR018"
  expect ((array (scope empty) "outside").isEmpty && (array empty "environments").size == 1)
    "an independently registered definition cannot satisfy result coverage"
  write r"\includeonly{other}" (good ++ "\n\\include{omitted}")
  let partialDoc ← runCLI dir args 1
  let _ ← diagnostic partialDoc "LR017"
  expect ((scope partialDoc).getObjValD "complete" == toJson false)
    "includeonly cannot earn a complete result report"
  write r"\RemoveFromHook{env/lemma/begin}[leanref]" good
  let _ ← diagnostic (← runCLI dir args 1) "LR017"
  expect true "a removed required hook invalidates the run"
  write "" (good ++ "\n\\input{omitted}")
  let broken ← runCLI dir (args ++ #["--project", "absent"]) 1
  let _ ← diagnostic broken "LR001"
  let _ ← diagnostic broken "LR007"
  expect ((array (scope broken) "instances")[0]!.getObjValD "status" == toJson "unchecked")
    "a failed project preserves known coverage errors and never confirms target kinds"
  let single := r"\begin{theorem}Two printed conclusions.
\leanref[part=1/1,binders={},head=Eq]{Paper.double_zero}\end{theorem}"
  write "" single
  let remaining ← runCLI dir (args.push "--strict-refs") 0
  expect (remaining.getObjValD "semanticEquivalence" == toJson "not_checked")
    "result scope cannot infer omitted parts from the printed statement"
  write r"\LeanRefDeclareEnvironment[kind=theorem]{theorem}" (good ++ "\n\\input{omitted}")
  let old ← runCLI dir #["check", "results.tex", "--strict-refs"] 0
  let _ ← diagnostic (← runCLI dir (args.push "--strict-refs") 1) "LR001"
  expect (old.getObjValD "scope" == Json.null)
    "only the independent scope brings an unregistered omitted lemma into the strict check"


private def testGrammar : IO Unit := do
  let read := Notation.formula
  let good := read r"\langle f(\cdot),y\rangle"
  for s in [r"\left\langle f\left(\cdot\right),\,y\right\rangle",
            r"\bigl\langle f\big(\cdot\big),\! y\bigr\rangle",
            r"\Biggl\langle f(\cdot),\:y\Biggr\rangle"] do
    expect (good.toOption.isSome && good.toOption == (read s).toOption) s!"paired delimiters {s}"
  for s in [r"C_12", r"\bar f_s", r"\left(x\right]", r"\left.x\right|",
            r"\left(x{\right)}", r"d(m)???", r"d(\left m\right)", r"\bigl(x)",
            r"1\,2", r"1 2", r"x^\!2", r"x^12", r"x^{2+1}", r"x=y=z=w",
            r"\bar\,z", r"\hat\,{z}", r"\phantom{x}", r"{x+y}*z",
            r"f(\cdot,\cdot,3)", r"\big(x\Big)", r"\foo\quad x"] do
    if (read s).toOption.isSome then throw <| IO.userError s!"Unexpected reading: {s}"
  expect true "preserve script scope and reject unsupported layout or trailing input"
  expect ((read r"d\left(x\right)^{12}").toOption == (read "d(x)^{12}").toOption &&
    (read r"\bar z").toOption == (read r"\bar{z}").toOption &&
    (read "C_m").toOption == (read "C_{m}").toOption) "equivalent single-token arguments and sizing"
  let bind := fun (p opts : String) =>
    Notation.entry {file := "test", line := 1, event := 1, pattern := p, options := opts, name := "A"}
  for (p,opts) in [("d(#1)",""), ("a","args={Nat}"), ("d(#2)","args={Nat}"),
      ("#1","args={Nat}"), ("d(#1+#2)","args={Nat,Nat}"), ("d(#1,#1)","args={Nat,Nat}"),
      ("d(#1)","args={_}"), ("d(#1)","args={Nat,}"), ("d(#1)","args={Nat},args={Nat}"),
      ("a=b",""), ("d(1)",""), ("1","")] do
    if (bind p opts).toOption.isSome then throw <| IO.userError s!"Bad binding passed: {p} {opts}"
  expect true "typed slot counts, no repeated slots, literal special cases or built-in rewrites"
  let some ab := (bind "d(#1,#2)" "args={Nat,Bool}").toOption | throw <| IO.userError "bad ab"
  let some ba := (bind "d(#2,#1)" "args={Bool,Nat}").toOption | throw <| IO.userError "bad ba"
  expect (ab.conflicts ba) "compare input domains in paper order"
  let base := #["LeanRef/0.4", "D|1|t|claim|kind=theorem", "B|1|2|t|claim"]
  let block := "M|1|3|t|inline|x!py"
  let close := #["R|1|3|t|A|","E|1","N|0|1","END"]
  let some doc := (parseDocument (base ++ #[block] ++ close)).toOption | throw <| IO.userError "trace"
  expect (doc.formulas[0]!.body == "x|y" &&
    [base ++ close, base ++ #[block,"E|1","END"], base ++ #["M|2|3|t|inline|x"] ++ close,
     base ++ #[block,"X"] ++ close, base ++ #[block,"E|1","N|0|1"]].all
       (fun lines => (parseDocument lines).toOption.isNone)) "formula owners, escapes, totals and termination"

private def testNotation (dir : FilePath) : IO Unit := do
  let more := r"
namespace Paper
def zero : Nat := 0
def first (m : Nat) (_n : Nat) := m
def ignore (_n : Nat) := 0
def post (n : Nat) := n+1
def before (f : Nat → Nat) : Nat → Nat := fun n => f (n+1)
def eval (f : Nat → Nat) := f 3
theorem shape (m n : Nat) : first m n = m := rfl
theorem keep (m n : Nat) : ignore m = ignore n := rfl
theorem chain : zero = zero ∧ zero = zero := ⟨rfl,rfl⟩
theorem nested (f g h : Nat → Nat) :
    (fun t => h (g (f t))) = (fun t => h (g (f t))) := rfl
theorem call (f : Nat → Nat) : eval f = f 3 := rfl
theorem seven : eval (fun t => post (double t)) = 7 := rfl
theorem eight : eval (before (fun t => double t)) = 8 := rfl
theorem point (f g : Nat → Nat) (t : Nat) : g (f t) = g (f t) := rfl
end Paper
"
  let lean := dir / "Paper.lean"
  IO.FS.writeFile lean ((← IO.FS.readFile lean) ++ more)
  let args := #["check","marked.tex"]
  let write := fun binds text => IO.FS.writeFile (dir / "marked.tex") <|
    (strictArticle text).replace r"\begin{document}" (binds ++ "\n\\begin{document}")
  let mark := fun (s n : String) =>
    "\\begin{claim}\\LRmath{" ++ s ++ "}\\leanref{Paper." ++ n ++ "}\\end{claim}\n"
  let d := r"\LRbind[args={Nat}]{d\left(#1\right)}{Paper.double}"
  let E := r"\LRbind[args={Nat -> Nat}]{E(#1)}{Paper.eval}"
  let G := r"\LRbind[args={Nat}]{G(#1)}{Paper.post}
\LRbind[args={Nat -> Nat}]{G(#1)}{Paper.before}"
  let rows := fun (r : Json) => (r.getObjValD "notation").getObjValD "formulas" |>.getArr?.toOption.getD #[]
  IO.FS.writeFile (dir / "part.tex") (mark "d(m+n)=d(m)+d(n)" "double_add")
  write (d ++ E ++ r"\LRbind{Z}{Paper.zero}\LRbind[args={Nat,Nat}]{P(#2,#1)}{Paper.first}") <|
    r"\input{part}" ++ mark "P(n,m)=m" "shape" ++ mark "Z=Z=Z" "chain" ++
    mark r"h(g(f(\cdot)))=h(g(f(\cdot)))" "nested" ++ mark "E(f)=f(3)" "call" ++
    mark "g(f(t))=g(f(t))" "point" ++ r"\begin{claim}
\LRmath{d(0)=0}\LRmath*{d(m+n)=d(m)+d(n)}
\leanref[part=2/2]{Paper.double_add}\leanref[part=1/2]{Paper.double_zero}\end{claim}"
  let passed ← runCLI dir (args.push "--notation") 0
  expect ((rows passed).size == 8 &&
    ((rows passed)[0]!.getObjValD "formula").getObjValD "file" == toJson "part.tex")
    "hidden markers, input files, reordered parts, zero slots, nested calls and function inputs"
  write (d ++ E ++ G ++ r"\LRbind[args={Nat}]{I(#1)}{Paper.ignore}") <|
    mark "d(m+n)=d(m)+d(m)" "double_add" ++ mark "d(m+n)=d(m)+d(n)+1" "double_add" ++
    mark "d(m+n)=d(n)+d(m)" "double_add" ++ mark "I(m)=I(m)" "keep" ++
    mark r"E(G(d(\cdot)))=7" "seven" ++ mark r"E(G(d(\cdot)))=8" "eight" ++
    mark "d(f)=f(3)" "call" ++ mark "d(0)=0+1!" "double_zero" ++
    mark r"P(\cdot,\cdot)=m" "shape" ++ mark "0=0" "double_zero"
  let bad ← runCLI dir args 1
  let statuses := (rows bad).map fun r => (r.getObjValD "check").getObjValD "status"
  expect (statuses == #["different","different","different","different","ambiguous","ambiguous",
    "input_error","unsupported","input_error","input_error"].map toJson)
    "visible arguments survive reduction and neither 7 nor 8 can select the dot scope"
  let _ ← diagnostic bad "LR024"
  let _ ← diagnostic bad "LR023"
  let _ ← diagnostic bad "LR022"
  let _ ← diagnostic bad "LR021"
  write (d ++ r"\LRbind[args={Nat}]{d(#1)}{Paper.post}
\LRbind[args={?V}]{b(#1)}{Paper.double}
\LRbind[args={Bool}]{c(#1)}{Paper.double}
\LRbind{a(#1)}{Paper.double}") (claim "" "Paper.double_zero")
  let invalid ← runCLI dir args 1
  let ds := (invalid.getObjValD "diagnostics").getArr?.toOption.getD #[]
  expect ((ds.filter (·.getObjValD "code" == toJson "LR020")).size == 4)
    "unused conflicting bindings and incorrect declared domains fail at registration"
  write d (mark "d(0)=0" "double_zero" ++ claim "" "Paper.double_zero")
  let explicitOnly ← runCLI dir args 0
  let _ ← diagnostic (← runCLI dir (args.push "--notation") 1) "LR019"
  expect ((explicitOnly.getObjValD "notation").getObjValD "marked" == toJson 1)
    "unmarked results are visible and required only by the independent coverage option"
  write "" (mark "d(0)=0" "double_zero" ++ d)
  let _ ← diagnostic (← runCLI dir args 1) "LR022"
  write d r"\begin{claim}\LRmath{d(0)=0}\leanref{Paper.double_zero}\leanref{Paper.double_add}\end{claim}"
  let _ ← diagnostic (← runCLI dir args 1) "LR019"
  expect true "no forward bindings or missing parts"
  write (d ++ r"\LRbind[args={Nat}]{d(#1)}{Paper.double}")
    ("For integers." ++ mark "d(m+n)=d(m)+d(n)" "double_add")
  let repeatDoc ← runCLI dir args 0
  let warning ← diagnostic repeatDoc "LR020"
  expect (warning.getObjValD "severity" == toJson "warning" &&
    repeatDoc.getObjValD "semanticEquivalence" == toJson "not_checked")
    "normalized duplicates warn and a wrong domain in prose stays unchecked"
  IO.FS.writeFile lean ((← IO.FS.readFile lean) ++
    "\ntheorem Paper.hole : Paper.double 0 = 0 := by sorry\n")
  write d (mark "d(0)=0" "hole")
  let sorryDoc ← runCLI dir args 1
  let _ ← diagnostic sorryDoc "LR006"
  expect (((rows sorryDoc)[0]!.getObjValD "check").getObjValD "status" == toJson "matched")
    "a matching conclusion cannot override an unfinished proof"

def main : IO Unit := do
  testGrammar
  testOptions
  testScopeTrace
  IO.FS.withTempDir fun tmp => do
    let dir := tmp / "trusted project"
    IO.FS.createDirAll dir
    testTeX dir
    testProject dir
    testStrict (tmp / "strict paper")
    testResultScope (tmp / "strict paper")
    testNotation (tmp / "strict paper")
  IO.println "All LeanRef tests passed."
