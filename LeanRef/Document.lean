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

def standardResults := #["theorem", "lemma", "proposition", "corollary"]

/-- This is a small, explicit watch list, never a search for all claims. -/
def watchNames (results : Array String) : Array String :=
  if results.isEmpty then #[] else
    #["definition", "claim", "satz", "thm", "lem", "prop", "cor",
      "theorem*", "lemma*", "proposition*", "corollary*"].filter (!results.contains ·)

/-- Only these literal names may enter the checker's private TeX preamble. -/
def validResultName (name : String) : Bool :=
  let stem := name.dropSuffix "*"
  name != "document" && stem.toString.toList.head?.any Char.isAlpha &&
    stem.toString.toList.all fun c => c.isAlphanum || c == '-'

structure Registration where
  environment : String
  file : String
  line : Nat
  kind : Option String
  deriving ToJson, Inhabited

structure Observation where
  environment : String
  file : String
  line : Nat
  deriving Inhabited

structure Binding where
  file : String
  line : Nat
  event : Nat
  pattern : String
  options : String
  name : String
  deriving Inhabited, ToJson

structure Formula where
  file : String
  line : Nat
  event : Nat
  owner : Nat
  mode : String
  body : String
  deriving Inhabited, ToJson

structure Document where
  items : Array Instance
  results : Array String
  registrations : Array Registration
  observations : Array Observation
  partialRun : Bool
  bindings : Array Binding := #[]
  formulas : Array Formula := #[]
  currentTrace : Bool := false
  deriving Inhabited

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
def parseDocument (lines : Array String) (requested : Array String := #[]) :
    Except Diagnostic Document := do
  let hasScope := !requested.isEmpty
  let currentTrace := lines[0]? == some "LeanRef/0.4"
  let recent := currentTrace || lines[0]? == some "LeanRef/0.3"
  let unavailable : Diagnostic := {
    code := "LR017", field := some "scope",
    message := "Cannot confirm the requested result hooks and a complete run. Use the matching package."}
  let watch := watchNames requested
  let policy := requested.map (fun n => s!"S|{n}|theorem") ++ watch.map (fun n => s!"S|{n}|observe")
  if hasScope then
    unless recent && lines.extract 1 (policy.size + 1) == policy do
      throw unavailable
  unless (recent || lines[0]? == some "LeanRef/0.2") &&
      lines.back? == some "END" do
    throw {code := "LR004", message := "Incomplete or unsupported LeanRef trace."}
  let mut registrations : Std.HashMap String (Option String) := {}
  let mut sources := #[]
  let mut observations : Array Observation := #[]
  let mut result : Array Instance := #[]
  let mut stack : List Nat := []
  let mut partialRun := false
  let mut finished := false
  let mut bindings : Array Binding := #[]
  let mut formulas : Array Formula := #[]
  let mut counted := false
  for event in [policy.size + 1:lines.size - 1] do
    let raw := lines[event]!
    let malformed : Diagnostic := {code := "LR004", message := s!"Invalid LeanRef record: {raw}"}
    match ← (raw.splitOn "|").mapM decode with
    | ["DISABLED"] => throw unavailable
    | ["PARTIAL"] =>
      unless (currentTrace || hasScope) && result.isEmpty && !partialRun do throw malformed
      partialRun := true
    | ["N", entries, blocks] =>
      unless currentTrace && event + (if hasScope then 3 else 2) == lines.size &&
          entries.toNat? == some bindings.size && blocks.toNat? == some formulas.size do throw malformed
      counted := true
    | ["T", line, file, pattern, options, name] =>
      let some line := line.toNat? | throw malformed
      unless currentTrace do throw malformed
      bindings := bindings.push {
        file := file.replace "\"" "", line, event, pattern, options, name := name.trimAscii.copy}
    | ["M", serial, line, file, mode, body] =>
      let some owner := serial.toNat? | throw malformed
      let some line := line.toNat? | throw malformed
      unless currentTrace && stack.head? == some owner && ["inline","display"].contains mode do
        throw malformed
      formulas := formulas.push {file := file.replace "\"" "", line, event, owner, mode, body}
    | ["F", count, seen] =>
      unless hasScope && event == lines.size - 2 && count.toNat? == some result.size &&
          seen.toNat? == some observations.size do throw unavailable
      finished := true
    | ["O", line, file, environment] =>
      let some line := line.toNat? | throw malformed
      unless watch.contains environment do throw malformed
      observations := observations.push {environment, file := file.replace "\"" "", line}
    | ["D", line, file, environment, options] =>
      let some line := line.toNat? | throw malformed
      unless result.isEmpty && observations.isEmpty && !environment.isEmpty do throw malformed
      let problem : String → Diagnostic := fun message =>
        {code := "LR008", message, file := some (file.replace "\"" ""), line := some line,
         environment := some environment, field := some "kind"}
      let declared ← (parseRegistration options).mapError problem
      let fixed := requested.contains environment
      if fixed && declared.any (· != "theorem") then
        throw {problem s!"Result scope requires '{environment}' to cite theorems." with
          code := "LR016", expected := toJson "theorem", actual := toJson declared}
      sources := sources.push ({environment, file := file.replace "\"" "", line, kind := declared} : Registration)
      let kind := if fixed then some "theorem" else declared
      if let some old := registrations[environment]? then
        if old != kind then throw (problem s!"Conflicting registrations for '{environment}'.")
      registrations := registrations.insert environment kind
    | ["B", serial, line, file, environment] =>
      let some id := serial.toNat? | throw malformed
      let some line := line.toNat? | throw malformed
      let some kind := (if requested.contains environment then some (some "theorem")
                        else registrations[environment]?) | throw malformed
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
      if item.references.isEmpty && !hasScope then
        throw {code := "LR001", message := s!"'{item.environment}' has no Lean reference.",
               file := some item.file, line := some item.line, environment := some item.environment}
      stack := stack.drop 1
    | _ => throw malformed
  unless stack.isEmpty do throw {code := "LR004", message := "Unclosed LeanRef instance."}
  if hasScope && !finished then throw unavailable
  if currentTrace && !counted then
    throw {code := "LR004", message := "Missing notation event totals."}
  return {
    items := result, results := requested, registrations := sources, observations, partialRun,
    bindings, formulas, currentTrace}

def parseTrace (lines : Array String) : Except Diagnostic (Array Instance) :=
  (parseDocument lines).map (·.items)

/-- Bundle the exact matching style, so the executable can be used from other projects. -/
private def style : String := include_str "../tex/leanref.sty"

private def texPath (p : FilePath) := p.toString.replace "\\" "/"

def readTrace (paper : FilePath) (engine : String) (results : Array String := #[]) : IO (Array String) := do
  unless results.all validResultName do throw <| IO.userError "Invalid result environment name."
  unless paper.extension == some "tex" && (← paper.pathExists) do
    throw <| IO.userError s!"Expected an existing .tex file: {paper}"
  let paper ← IO.FS.realPath paper
  let some filename := paper.fileName | throw <| IO.userError s!"Invalid file: {paper}"
  IO.FS.withTempDir fun tmp => do
    -- Suppress auxiliary files for \include{chapters/...} in the empty
    -- output directory. The independent LeanRef trace stays enabled.
    let define := fun (key : String) (names : Array String) =>
      "\\def\\LeanRefCheck" ++ key ++ "{" ++ String.intercalate "," names.toList ++ "}\n"
    let config := if results.isEmpty then "" else
      define "Results" results ++ define "Watch" (watchNames results)
    IO.FS.writeFile (tmp / "leanref.sty") ("\\nofiles\n" ++ config ++ style)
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
