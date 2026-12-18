# Checking a paper

```text
lake exe leanref check PAPER.tex [--project DIR] [--engine ENGINE] [--json]
```

Run the command from the LeanRef checkout. You can also run `lake -d /path/to/LeanRef exe leanref check paper.tex` from your project. Paths are relative to the directory where you start the command. Use `lake exe leanref --help` for a quick summary.

| Option | What to supply |
| --- | --- |
| `PAPER.tex` | The main LaTeX file, including its `.tex` extension |
| `--project DIR` | The Lake project root containing `lakefile.toml` or `lakefile.lean`. Defaults to the current directory |
| `--engine ENGINE` | `pdflatex` (default), `xelatex`, or `lualatex` |
| `--json` | Send a single JSON report to standard output. Lake can still write diagnostics to standard error |

## What a passing check establishes

### 1. The paper has complete references for the environments you selected

LeanRef runs TeX once from the main file's directory, with a temporary output directory, shell escape disabled, and ordinary auxiliary writes suppressed. It supplies the matching package and reads a fresh `.leanref` trace. The check leaves the published PDF alone.

The trace follows TeX execution. A claim in an included chapter counts. A commented line, a verbatim example, or a branch skipped by TeX does not. Remove `\includeonly` restrictions when checking the full manuscript. For commands inside macros, the reported line is the input line at execution time.

Each registered instance must have a reference of its own. A nested environment owns its references independently. A reference inside an unregistered environment is an error, even if an outer environment is registered. If the document produces no registered instances, the report contains a warning. Check environment spellings and the document entry point.

### 2. The project's Lean targets build

LeanRef uses Lake to build the root package's default targets, all its Lean libraries and executables, and buildable submodules beneath the library roots. This includes modules that the root file does not import. Lake handles configured dependencies and writes normal build artifacts. Unconfigured scripts and separate test or lint commands are outside this check.

The checker reads compiled Lean data, which is specific to the toolchain. Version 0.1.0 targets Lean 4.23.0. It rejects conflicting official release pins. Use a compatible checkout of the paper project instead of changing the project's toolchain just to pass a check.

### 3. The names resolve and the proofs pass the axiom checks

Each reference is parsed as a Lean name and looked up in a compiled environment. Imported declarations are eligible. A declaration's namespace need not match its file name. For example, opening a namespace in one Lean file does not make its unqualified names available to the checker. Libraries load together. Executables load separately so they can have independent `main` definitions.

LeanRef inspects declaration types and bodies in the root package's checked modules, including private and uncited declarations. A direct use of `sorryAx`, including one introduced by `sorry` or `admit`, fails the check. For every cited declaration it also follows transitive axiom dependencies into imports. A dependence on `sorryAx` fails even if the unfinished proof is in a dependency.

The report lists all axioms found for each reference. Axioms other than `propext`, `Classical.choice`, and `Quot.sound` trigger a warning or, for `sorryAx`, an error. Inspect additional assumptions before relying on a result.

### What still needs review

Read the Lean statement beside the paper. A proof about natural numbers could be cited in a theorem about all integers. A successful name lookup cannot detect that discrepancy. The checker also cannot tell whether the author registered every environment that matters.

This is a build tool. Only check documents, build configurations, and dependencies you trust. Disabling TeX shell escape does not isolate the build from your system.

## Diagnose a failure

| Code | Meaning | Next step |
| --- | --- | --- |
| `LR001` | A registered instance has no reference | Find the opening line in the error and add a direct `\leanref` before the matching end |
| `LR002` | A reference is outside a registered environment | Move it into the intended statement, outside any nested unregistered environment |
| `LR003` | An empty environment name or invalid declaration name | Use a literal, fully qualified Lean name with unescaped underscores |
| `LR004` | No usable trace | Load `leanref` and let TeX reach the end of the document |
| `LR005` | Unknown declaration | Check spelling, namespace, and which modules the project builds or imports |
| `LR006` | An unfinished proof | Inspect the reported declaration and its dependencies for `sorry` or `admit` |
| `LR007` | The project could not be verified | Check the toolchain, Lake output, and possible declaration conflicts |

For a TeX error, start with the engine's diagnostic. To reproduce a Lean build failure, run `lake build` in the paper's project. If the failed module is outside the default build, use `lake build +Module.Name`.

## Read the JSON report

```sh
lake exe leanref check examples/basic/paper.tex --project examples/basic --json > report.json
```

An exit status of `0` means success, `1` means a failed check or runtime error, and `2` means invalid arguments. Read `ok` and `errors` first. A failure before the build completes may provide only those fields.

In a [complete report](../examples/basic/report.json), follow each `environments[].references[].name` into the `declarations` object. For example, the second reference in the theorem has the name `Paper.double_add`. Its entry is shown below.

```json
{
  "module": "Paper",
  "file": "Paper.lean",
  "line": 7,
  "column": 9,
  "axioms": []
}
```

TeX files are relative to the main document's directory. Lean files in the root package are relative to the project. Dependency paths may be absolute. Lines and columns start at one. Generated declarations and binary dependencies can have `null` locations. The `modules` array lists the root package modules checked. Review `warnings` even on success.
