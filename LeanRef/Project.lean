import Lake
import LeanRef.Expectations
import Lake.Load.Workspace
import Lake.CLI.Build
import Lean.DeclarationRange
import Lean.Util.CollectAxioms
import Lean.Util.Sorry

open Lean System

namespace LeanRef

/-- Location in the compiled project. The source and ranges may be unavailable
    for generated declarations or binary-only dependencies. -/
structure Target where
  module : String
  file : Option String
  line : Option Nat
  column : Option Nat
  axioms : Array String
  shape : Shape

instance : ToJson Target where
  toJson t := Json.mkObj [
    ("module", toJson t.module), ("file", toJson t.file), ("line", toJson t.line),
    ("column", toJson t.column), ("axioms", toJson t.axioms), ("kind", toJson t.shape.kind),
    ("binders", toJson t.shape.binders), ("head", toJson t.shape.head), ("occurs", toJson t.shape.occurs)]

structure Inspection where
  modules : Array String
  declarations : NameMap Target := {}
  unfinished : Array String := #[]
  environments : Array Environment := #[]

private def loadProject : IO Lake.Workspace := do
  let pin : FilePath := "lean-toolchain"
  if ← pin.pathExists then
    let requested := (← IO.FS.readFile pin).trimAscii
    if let some suffix := requested.dropPrefix? "leanprover/lean4:" then
      let version := (suffix.dropPrefix "v").copy
      if version.startsWith "4." && version != Lean.versionString then
        throw <| IO.userError s!"Project requires {requested}, but LeanRef was built with {Lean.toolchain}."
  let lean ← Lake.LeanInstall.get (← findSysroot)
  unless lean.githash == Lean.githash do
    throw <| IO.userError s!"LeanRef requires Lean {Lean.versionString}. Check the project's lean-toolchain."
  let lakeEnv ← (Lake.Env.compute (.ofLean lean) lean (← Lake.findElanInstall?)).toIO IO.userError
  -- A 'lake exe leanref' invocation inherits the verifier's own build
  -- directory. Do not let it satisfy undeclared imports in the paper.
  let lakeEnv := {lakeEnv with initLeanPath := [], initLeanSrcPath := []}
  let some ws ← (Lake.loadWorkspace {
    lakeEnv, wsDir := ← IO.currentDir, updateToolchain := false
  }).toBaseIO
    | throw <| IO.userError "Cannot load the Lake project. See Lake diagnostics above."
  return ws

/-- Include buildable submodules even when the library root forgot to import them.
    Use Lake's configured source directories and globs, never a walk of .lake. -/
private def projectModules (pkg : Lake.Package) : IO (Array Lake.Module) := do
  let mut mods := #[]
  for lib in pkg.leanLibs do
    mods := mods ++ (← lib.getModuleArray)
    for root in lib.roots do
      let dir := Lean.modToFilePath lib.srcDir root ""
      if ← dir.isDir then
        let extra ← IO.mkRef #[]
        Lean.forEachModuleInDir dir fun suffix => do
          if let some m := lib.findModule? (root ++ suffix) then
            extra.modify (·.push m)
        mods := mods ++ (← extra.get)
  mods := mods ++ pkg.leanExes.map (·.root)
  let mut seen : NameSet := {}
  let mut result := #[]
  for m in mods do
    unless seen.contains m.name do
      seen := seen.insert m.name
      result := result.push m
  if result.isEmpty then
    throw <| IO.userError "No Lean modules found. Declare a lean_lib or lean_exe in the project's lakefile."
  return result.qsort fun a b => a.name.toString < b.name.toString

private def buildProject (ws : Lake.Workspace) (mods : Array Lake.Module) : IO Unit := do
  -- Keep custom defaults and non-default Lean targets, including executable links.
  -- An empty Lake target list resolves the package defaults. Use typed build
  -- info for additional targets so their names never pass through CLI parsing.
  let defaults ← (Lake.parseTargetSpecs ws []).toIO (IO.userError ∘ toString)
  let targets := ws.root.leanLibs.map (·.default) ++ ws.root.leanExes.map (·.exe) ++
    mods.map (·.irArts)
  let specs := defaults ++ targets.map fun info => ({info} : Lake.BuildSpec)
  ws.runBuild (Lake.buildSpecs specs) {out := .stderr, verbosity := .quiet, trustHash := false}

private def position? (env : Environment) (name : Name) : Option Position := do
  let ranges ← declRangeExt.find? (level := .exported) env name <|>
               declRangeExt.find? (level := .server) env name
  return ranges.selectionRange.pos

private def locate (ws : Lake.Workspace) (env : Environment) (name mod : Name)
    (shape : Shape) : IO Target := do
  let path ← match ws.findTargetModule? mod with
    | some m => pure (some m.leanFile)
    | none => Lean.SearchPath.findModuleWithExt (ws.augmentedLeanSrcPath ++ [ws.lakeEnv.lean.srcDir]) "lean" mod
  let pos := position? env name
  let axioms ← Core.CoreM.toIO' (Lean.collectAxioms name)
    {fileName := mod.toString, fileMap := default} {env}
  return {
    module := mod.toString
    shape
    file := path.map fun p => (Lake.relPathFrom ws.root.dir p).toString
    line := pos.map (·.line)
    column := pos.map (·.column + 1)
    axioms := (axioms.map toString).qsort (· < ·)
  }

private def inspectGroup (ws : Lake.Workspace) (mods : Array Lake.Module)
    (names : Array Name) (requests : NameMap NameSet) (initial : Inspection)
    (prepare : Option (IO Unit)) : IO Inspection := do
  if mods.isEmpty then return initial
  if let some init := prepare then init
  let env ← importModules (mods.map fun m => {module := m.name}) {}
    (loadExts := prepare.isSome)
  let mut report := initial
  if prepare.isSome then report := {report with environments := report.environments.push env}
  -- A successful build allows 'sorry'. Inspect the bodies and types of
  -- all local declarations, including private and unreferenced ones.
  for m in mods do
    let some idx := env.getModuleIdx? m.name
      | throw <| IO.userError s!"Missing compiled module {m.name}"
    for c in env.header.moduleData[idx]!.constants do
      if c.type.hasSorry || (c.value? (allowOpaque := true)).any (·.hasSorry) then
        let pos := (position? env c.name).map (fun p => s!":{p.line}") |>.getD ""
        let message := s!"{m.relLeanFile}{pos}: {c.name} uses sorryAx"
        report := {report with unfinished := report.unfinished.push message}
  for name in names do
    let some decl := env.find? name | continue
    let some idx := env.getModuleIdxFor? name | continue
    let some entry := env.header.modules[idx]? | continue
    if let some prev := report.declarations.find? name then
      if prev.module != entry.module.toString then
        throw <| IO.userError s!"Ambiguous declaration '{name}' in {prev.module} and {entry.module}."
      continue
    let shape := inspectShape decl ((requests.find? name).getD {})
    let target ← locate ws env name entry.module shape
    report := {report with declarations := report.declarations.insert name target}
  return report

/-- Import the built project, never interpolating the paper's strings into Lean source. -/
def inspectProject (project : FilePath) (names : Array Name)
    (requests : NameMap NameSet := {}) (prepare : Option (IO Unit) := none) : IO Inspection := do
  let oldDir ← IO.currentDir
  let oldPath ← searchPathRef.get
  try
    IO.Process.setCurrentDir project
    let ws ← loadProject
    let mods ← projectModules ws.root
    buildProject ws mods
    searchPathRef.set ws.augmentedLeanPath
    -- Executables commonly define independent 'main' declarations.
    let exeRoots := ws.root.leanExes.map (·.root.name)
    let (exes, libs) := mods.partition (fun m => exeRoots.contains m.name)
    let mut report ← inspectGroup ws libs names requests {modules := mods.map (·.name.toString)} prepare
    for exe in exes do
      report ← inspectGroup ws #[exe] names requests report prepare
    return report
  finally
    searchPathRef.set oldPath
    IO.Process.setCurrentDir oldDir

end LeanRef
