# Checking a paper

```text
lake exe leanref check PAPER.tex [--project DIR] [--engine ENGINE] [--strict-refs] [--json]
```

Run the command from the LeanRef checkout. You can also run `lake -d /path/to/LeanRef exe leanref check paper.tex` from your project. Paths are relative to the directory where you start the command. Use `lake exe leanref --help` for a quick summary.

| Option | What to supply |
| --- | --- |
| `PAPER.tex` | The main LaTeX file, including its `.tex` extension |
| `--project DIR` | The Lake project root containing `lakefile.toml` or `lakefile.lean`. Defaults to the current directory |
| `--engine ENGINE` | `pdflatex` (default), `xelatex`, or `lualatex` |
| `--strict-refs` | Require full structural annotations, nonempty coverage, and only the allowed axioms |
| `--json` | Send a single JSON report to standard output. Lake can still write diagnostics to standard error |

## What a passing check establishes

### 1. The paper has complete references for the environments you selected

LeanRef runs TeX once from the main file's directory, with a temporary output directory, shell escape disabled, and ordinary auxiliary writes suppressed. It supplies the matching package and reads a fresh `.leanref` trace. The check leaves the published PDF alone.

The trace follows TeX execution. A claim in an included chapter counts. A commented line, a verbatim example, or a branch skipped by TeX does not. Remove `\includeonly` restrictions when checking the full manuscript. For commands inside macros, the reported line is the input line at execution time.

Each registered instance must have a reference of its own. A nested environment owns its references independently. A reference inside an unregistered environment is an error, even if an outer environment is registered. If the document produces no registered instances, the checker warns by default and fails in strict mode. Check environment spellings and the document entry point.

### 2. The project's Lean targets build

LeanRef uses Lake to build the root package's default targets, all its Lean libraries and executables, and buildable submodules beneath the library roots. This includes modules that the root file does not import. Lake handles configured dependencies and writes normal build artifacts. Unconfigured scripts and separate test or lint commands are outside this check.

This checkout targets Lean 4.37.1. Compiled Lean data is specific to the toolchain. The checker accepts official release pins with or without the `v` prefix and rejects conflicting releases. Keep the paper's toolchain fixed and use a matching checker. For Lean 4.23.0, use [LeanRef v0.2.0](https://github.com/yuntauhuang/LeanRef/tree/v0.2.0).

### 3. The names resolve and the proofs pass the axiom checks

Each reference is parsed as a Lean name and looked up in a compiled environment. Imported declarations are eligible. A declaration's namespace need not match its file name. For example, opening a namespace in one Lean file does not make its unqualified names available to the checker. Libraries load together. Executables load separately so they can have independent `main` definitions.

LeanRef inspects declaration types and bodies in the root package's checked modules, including private and uncited declarations. A direct use of `sorryAx`, including one introduced by `sorry` or `admit`, fails the check. For every cited declaration it also follows transitive axiom dependencies into imports. A dependence on `sorryAx` fails even if the unfinished proof is in a dependency.

The report lists all axioms found for each reference. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. Other axioms trigger `LR015`, a warning by default and an error with `--strict-refs`. The `sorryAx` rule always takes priority over this allowlist.

### 4. Each annotation matches the compiled declaration

Start with the [original paper](../examples/basic/paper.tex). Running with `--json` shows the resolved declaration types in compact form even for bare references. To migrate, label the registrations, split each statement into the declarations it needs, and add the expected structure. Compare the [strict paper](../examples/basic/strict.tex) and [strict chapter](../examples/basic/strict-addition.tex) with their originals. Both versions use the same class, TeX formulas, and Lean proofs.

```latex
\LeanRefDeclareEnvironment[kind=theorem]{lemma}
\LeanRefDeclareEnvironment[kind=definition]{definition}
\LeanRefDeclareEnvironment[kind=inductive]{structuredef}
```

Choose the category from the role of the environment. LeanRef does not infer it from a name such as `lemma`. Repeating a registration with the same options is harmless. Conflicting registrations fail, even if that environment never occurs.

| Category | Lean declaration |
| --- | --- |
| `theorem` | A theorem or lemma recorded as `thmInfo` |
| `definition` | A safe, total `defnInfo` declaration |
| `inductive` | A safe `inductInfo` declaration, including a structure type |

Other declaration kinds can still resolve through legacy references. They cannot satisfy any of these three categories. A constructor, for example, is distinct from the inductive type itself.

```latex
\leanref[part=2/2,binders={Nat,Nat},head=Eq,occurs={Paper.double:3}]{Paper.double_add}
```

| Key | Rule |
| --- | --- |
| `part=i/n` | Use each index from 1 through n once, in any order, with a distinct Lean name for each part. Use `1/1` for a single reference. |
| `binders={...}` | Give the ordered list of outer parameters and hypotheses. Write `binders={}` for none. |
| `head` | Give the head of the conclusion or return type, such as `Eq`, `Iff`, `And`, or `Nat`. |
| `occurs={Name:count,...}` | For theorems only. Count each specified constant exactly in the conclusion. Each count must be a positive integer. |

In default mode all keys are optional, but every supplied constraint is checked. If any reference in an instance has a part number, all references in that instance must form one complete group. Different instances may share declarations. A single Lean theorem proving a conjunction can have `part=1/1,head=And`. The number of parts comes from the annotations.

Strict mode requires `kind` for every executed registered environment and `part`, `binders`, and `head` for every reference. `occurs` is optional in both modes. Unknown keys, repeated keys, malformed groups, and empty values fail. An explicit empty binder list is valid.

#### Reading a Lean type

The checker reads the compiled type directly, strips metadata, and consumes its outer `forallE` binders. This includes a leading implication `P → Q`, which contributes a binder with domain `P`. The remaining expression supplies `head`. An equality hypothesis contributes `Eq`, so adding `(_h : m = 0)` to `Paper.double_add` changes the list from `{Nat,Nat}` to `{Nat,Nat,Eq}`.

```lean
theorem reverse_comm {α : Type} [Mul α] (x y : α) (h : y * x = x * y) :
    x * y = y * x := h.symm
```

The expected list is `binders={implicit:@sort,inst:Mul,@var,@var,Eq}` with `head=Eq`. Explicit binders have no prefix. The other prefixes are `implicit:`, `strictImplicit:`, and `inst:`. A sort, a variable, and any other nonconstant head use `@sort`, `@var`, and `@other` respectively. These markers match categories and never act as wildcards.

Names are literal and fully qualified. The checker ignores binder names and universe levels. It neither unfolds definitions nor compares arguments of the type head. For example, `List Nat` and `List Int` both give `List`. Changing a definition's implementation while retaining its type can leave these checks unchanged.

Occurrence counts follow the elaborated expression tree, including implicit arguments and repeated uses of shared subterms. The checker excludes outer parameter types, the proof body, and the bodies of dependencies. A symbol used only to prove the theorem contributes zero. Lean's notation elaboration may introduce constants that do not appear explicitly in the source.

### What still needs review

The checker compares your annotations with Lean. It cannot determine whether the annotations describe the printed statement, whether you registered all claims, or whether the informal proof follows the formal one. For instance, `double (m+n) = double (m+n) + double 0` also has two natural number parameters, an equality, and three uses of `double`. It passes the same structural checks as the addition law.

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
| `LR008` | Invalid option, duplicate key, or conflicting registration | Check spelling, group lists in braces, and use `occurs` only on theorems |
| `LR009` | Invalid group of parts | Check missing indices, denominators, repeated targets, and references without a part number |
| `LR010` | Wrong declaration kind | Check the environment registration and the cited Lean declaration |
| `LR011` | Binder mismatch | Compare implicit parameters, instances, parameter order, and assumptions |
| `LR012` | Conclusion or return type mismatch | Inspect the head after all outer parameters have been removed |
| `LR013` | Wrong constant count | Compare the cited conclusion with the intended one, including implicit arguments |
| `LR014` | Missing strict annotations or empty coverage | Check registration and required fields, then check which file TeX actually executed |
| `LR015` | Additional axiom in the dependency chain | Inspect the declaration's axioms and the proofs that introduce them |

For a TeX error, start with the engine's diagnostic. To reproduce a Lean build failure, run `lake build` in the paper's project. If the failed module is outside the default build, use `lake build +Module.Name`.

## Read the JSON report

```sh
lake exe leanref check examples/basic/paper.tex --project examples/basic --json > report.json
```

An exit status of `0` means success, `1` means a failed check or runtime error, and `2` means invalid arguments. Read `ok` and `errors` first. An early failure can omit the environment and declaration data. Syntax errors and failures to produce a trace can stop the check before the build.

Compare the [default report](../examples/basic/report.json) and [strict report](../examples/basic/strict-report.json). The top-level `mode` is `default` or `strict-refs`. The value of `semanticEquivalence` is always `not_checked`. The `errors` and `warnings` arrays hold text for people. For automation, use `diagnostics`. A mismatch caused by an extra hypothesis includes these fields.

```json
{
  "code": "LR011",
  "severity": "error",
  "file": "strict-addition.tex",
  "line": 7,
  "environment": "theorem",
  "part": "2/2",
  "name": "Paper.double_add",
  "field": "binders",
  "expected": ["Nat", "Nat"],
  "actual": ["Nat", "Nat", "Eq"]
}
```

In a complete report, follow each `environments[].references[].name` into `declarations`. The declaration records its location, axioms, kind, binder list, head, and counts for the union of constants requested across all its references. Each reference retains its own `expected` fields and `checked` list. A null expectation is omitted by the author, while an empty binder array asserts zero binders. The `event` number tracks execution order within one trace. A failed kind check skips subsequent type comparisons for that reference. Other independent errors can still appear in the same report.

TeX files are relative to the main document's directory. Lean files in the root package are relative to the project. Dependency paths may be absolute. Lines and columns start at one. Generated declarations and binary dependencies can have `null` locations. The `modules` array lists the root package modules checked. Review `warnings` even on success.
