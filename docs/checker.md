# Checking a paper

```text
lake exe leanref check PAPER.tex [--project DIR] [--engine ENGINE] [--strict-refs] [--notation] [--json]
                       [--scope results [--result-env NAME]...]
```

Run the command from the LeanRef checkout. You can also run `lake -d /path/to/LeanRef exe leanref check paper.tex` from your project. Paths are relative to the directory where you start the command. Use `lake exe leanref --help` for a quick summary.

| Option | What to supply |
| --- | --- |
| `PAPER.tex` | The main LaTeX file, including its `.tex` extension |
| `--project DIR` | The Lake project root containing `lakefile.toml` or `lakefile.lean`. Defaults to the current directory |
| `--engine ENGINE` | `pdflatex` (default), `xelatex`, or `lualatex` |
| `--scope results` | Check four standard result names independently of document registrations |
| `--result-env NAME` | Extend the result scope with a literal name. Repeat for multiple names |
| `--strict-refs` | Require full structural annotations, nonempty coverage, and only the allowed axioms |
| `--notation` | Require marked conclusions in all selected results, in addition to automatically checking explicit markers |
| `--json` | Send a single JSON report to standard output. Lake can still write diagnostics to standard error |

## Choose the scope independently

An appendix may contain a lemma with neither a registration nor a reference. Even a strict check of the author's registrations can miss it. Run the following command to include the four standard result names and a custom environment named `satz`.

```sh
lake exe leanref check main.tex --project proofs --scope results --result-env satz
```

| Command options | Instances checked | Required annotations |
| --- | --- | --- |
| None | Author registrations | A direct reference in each instance |
| `--strict-refs` | Author registrations | A category for each executed instance and complete references |
| `--scope results` | Author registrations plus selected result names | Direct references in each instance. Every target in a selected result must be a theorem |
| Both | Same combined set | The scope supplies the theorem category for results. All other instances need categories. All references must be complete |

Complete references specify `part`, `binders` and `head`. All modes check supplied constraints. The scope always includes `theorem`, `lemma`, `proposition` and `corollary`. Each additional name must start with an ASCII letter, followed by ASCII letters, digits or hyphens and optionally one trailing `*`. The name `document` is reserved. Use `--result-env 'lemma*'` for a literal starred name. An unnumbered `\newtheorem*{lemma}{Lemma}` still uses `lemma`. Selection is case sensitive. Duplicates do not create extra instances.

Keep registrations in the manuscript for ordinary typesetting. The checker installs the additional rules only in its temporary copy of the package. A selected name needs no author registration for that run. A registration with no category or the same category merges with the rule. A conflicting category fails even if the name never occurs. Every direct reference in a result must target a theorem, including the second reference in a group. Register definitions and inductive types separately. They cannot supply the required nonempty set of results.

The checker also watches `definition`, `claim`, `satz`, `thm`, `lem`, `prop`, `cor`, `theorem*`, `lemma*`, `proposition*` and `corollary*`. It reports counts and first locations for observed names outside both the scope and author registrations. An observation alone imposes no obligation. Add an appropriate registration or result name to check it. Other names are invisible unless explicitly selected or registered.

## What a passing check establishes

### 1. The paper has complete references for the environments you selected

LeanRef runs TeX once from the main file's directory, with a temporary output directory, shell escape disabled, and ordinary auxiliary writes suppressed. It supplies the matching package and reads a fresh `.leanref` trace. The check leaves the published PDF alone.

The trace follows TeX execution. A claim in an included chapter counts. A commented line, a verbatim example, or a branch skipped by TeX does not. Remove `\includeonly` restrictions when checking the full manuscript. For commands inside macros, the reported line is the input line at execution time.

Each selected or registered instance must have a reference of its own. A nested environment owns its references independently. A reference inside an unchecked environment is an error, even if an outer environment is registered. Without a scope, zero registered instances cause a warning by default and an error in strict mode. A requested result scope must always contain at least one executed result.

The result scope checks the ordered name and role records, checks for empty required hooks at the boundaries of the run, and reconciles final event counts with a balanced `LeanRef/0.4` trace (or `LeanRef/0.3` for coverage alone). It rejects `\includeonly`, even if the list names every chapter. Old `LeanRef/0.2` traces cannot establish result coverage. A complete trace describes observed execution. Conditional text, repeated measurements, discarded boxes and direct use of low-level macros can differ from the final PDF. A document can modify its own hooks or output. This is a check for mistakes in trusted inputs.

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

Choose the category from the role of the environment. Outside a requested result scope, LeanRef does not infer it from a name such as `lemma`. Repeating a registration with the same options is harmless. Conflicting registrations fail, even if that environment never occurs.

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

Strict mode requires `kind` for every executed instance outside the result scope and `part`, `binders`, and `head` for every reference. `occurs` is optional in both modes. Unknown keys, repeated keys, malformed groups, and empty values fail. An explicit empty binder list is valid.

#### Reading a Lean type

The checker reads the compiled type directly, strips metadata, and consumes its outer `forallE` binders. This includes a leading implication `P → Q`, which contributes a binder with domain `P`. The remaining expression supplies `head`. An equality hypothesis contributes `Eq`, so adding `(_h : m = 0)` to `Paper.double_add` changes the list from `{Nat,Nat}` to `{Nat,Nat,Eq}`.

```lean
theorem reverse_comm {α : Type} [Mul α] (x y : α) (h : y * x = x * y) :
    x * y = y * x := h.symm
```

The expected list is `binders={implicit:@sort,inst:Mul,@var,@var,Eq}` with `head=Eq`. Explicit binders have no prefix. The other prefixes are `implicit:`, `strictImplicit:`, and `inst:`. A sort, a variable, and any other nonconstant head use `@sort`, `@var`, and `@other` respectively. These markers match categories and never act as wildcards.

Names are literal and fully qualified. The checker ignores binder names and universe levels. It neither unfolds definitions nor compares arguments of the type head. For example, `List Nat` and `List Int` both give `List`. Changing a definition's implementation while retaining its type can leave these checks unchanged.

Occurrence counts follow the elaborated expression tree, including implicit arguments and repeated uses of shared subterms. The checker excludes outer parameter types, the proof body, and the bodies of dependencies. A symbol used only to prove the theorem contributes zero. Lean's notation elaboration may introduce constants that do not appear explicitly in the source.

### 5. Marked formulas agree with the final conclusions (experimental)

Each `\LRbind` and `\LRmath` activates the [notation check](notation.md). Use `--notation` to require marked formulas for every theorem in the selected scope, including at least one marked result. It works independently of `--strict-refs` and `--scope results`. The complete `LeanRef/0.4` trace includes binding and formula counts. Older traces cannot satisfy this check.

The JSON `notation` object lists the number of observed and marked results, locations of unmarked results, declarations of notation, instance parameters and a row for each marked formula. Each row includes its direct reference and `check`. Inspect `borrowed`, `uses`, `expression`, `conclusion` and `difference` when available. The declarations table also contains binding targets and fixed constants. The number of unmarked formulas is unknown. Check top-level `ok` even when all selected formulas matched. Unfinished proofs and missing references fail independently.

### What still needs review

The checker cannot determine whether you registered all claims or whether the informal proof follows the formal one. For instance, `double (m+n) = double (m+n) + double 0` also has two natural number parameters, an equality, and three uses of `double`. It passes the same binder, head and occurrence checks as the addition law. Marking the complete identity allows the notation check to detect the different arguments. An incorrect binding or a change to the surrounding prose can still escape detection.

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
| `LR016` | Registration contradicts the requested theorem role | Check the registered name and declared kind |
| `LR017` | Incomplete result run or unconfirmed scope | Remove `\includeonly`, use the matching package and check for disabled hooks |
| `LR018` | No result instances | Check the entry file and extend the scope for custom result names |
| `LR019` | Mark placement or coverage | Use one complete formula per direct result reference and number multiple parts |
| `LR020` | Bad, conflicting or repeated binding | Check the input types, domain overlap and cited source. Exact repeats warn |
| `LR021` | Unsupported syntax | Inspect the entire marked expression, including grouping and scripts |
| `LR022` | No typed reading | Check variable names, prior bindings, literal domains and Lean instances |
| `LR023` | Multiple readings | Separate the symbols or make the function argument explicit |
| `LR024` | Different conclusion structure | Follow the reported argument path from the root |
| `LR025` | Comparison incomplete | Fix earlier errors and inspect the target and resource limits |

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

### Read a result inventory

The [scoped example](../examples/basic/scope-report.json) adds a `scope` object. The original `mode` still records the annotation policy. Without `--scope results` the new object is absent.

| Field under `scope` | Interpretation |
| --- | --- |
| `requested`, `active` | Names chosen by the reviewer and confirmed by the trace. An early failure can leave `active` null |
| `complete` | The result inventory reached the end of a validated trace without an identified partial run. This flag can be true even when references are missing or the Lean build failed |
| `registrations` | Original author registrations including their locations and any declared category |
| `watched`, `outside` | Additional names observed, then counts and first locations for occurrences outside both sets of checks |
| `instances` | One entry per result. Join `id` to `environments[].id` for the opening line and individual references. The source is `scope` or `both` for results also registered by the author |

The status of each result concerns direct references and theorem kinds only. `missing` means no direct reference. `unchecked` means the project could not be inspected. `unresolved` means at least one name was missing. `wrong_kind` means every name resolved but at least one was not a theorem. `theorems` means every target resolved to a theorem. `references` and `theoremReferences` count citations, including reuse across instances. The second count is null when the build failed.

Check `ok` and the diagnostics before accepting a report. An annotation mismatch or an extra axiom can fail strict mode even when every result has status `theorems`. The counts give no percentage of mathematical claims proved.
