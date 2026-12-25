# LeanRef

**Check the Lean 4 references in a LaTeX paper.** LeanRef can catch a lemma missing from the author's registrations, a missing numbered part, or a citation that points to a definition where you expected a theorem.

Keep your document class, formulas, and proofs. Add references to the statements you want to check. Readers see the Lean names in the PDF, and the command-line report connects each citation to its source location.

## Try it

This checkout uses Lean 4.37.1 via elan. Use a recent TeX distribution with pdfLaTeX, the AMS packages, and `geometry`. For a paper pinned to Lean 4.23.0, use [LeanRef v0.2.0](https://github.com/yuntauhuang/LeanRef/tree/v0.2.0). From a checkout of LeanRef, run the [strict example](examples/basic/strict.tex).

```sh
git clone https://github.com/yuntauhuang/LeanRef.git
cd LeanRef
lake exe leanref check examples/basic/strict.tex --project examples/basic --scope results --strict-refs
```

The first run builds the checker, which supplies its own copy of the LaTeX package. The last two lines summarize the result.

```text
PASS  strict-refs | environments 3 | references 4 | declarations 3 | project modules 1
Complete annotations 4/4 | occurrence checks 3/4 | semantic equivalence not checked
```

The example's lemma and theorem both cite `Paper.double_zero`. Four references lead to three distinct declarations. The [scope report](examples/basic/scope-report.json) counts two results. The separately registered definition is the third checked environment.

## Check a marked formula (experimental)

Two formulas can mention the same function three times and differ only in the last argument. With LeanRef 0.4.0, you can check that argument directly. In a theorem registered with `kind=theorem`, use the same math that goes to the page.

```latex
\LRbind[args={Nat}]{d(#1)}{Paper.double}
\begin{theorem}
  For natural numbers $m,n$,
  \LRmath*{d\left(m+n\right)=d(m)+d(n).}
  \leanref{Paper.double_add}
\end{theorem}
```

Run the [two-part example](examples/basic/notation.tex) with all three checks enabled.

```sh
lake exe leanref check examples/basic/notation.tex --project examples/basic --notation --scope results --strict-refs
```

Replace the last `d(n)` with `d(m)`. The counts still agree. The formula check reports `LR024` with the path of the changed argument. Markers trigger checking even without `--notation`. That flag also requires coverage of every selected result.

The [notation guide](docs/notation.md) explains typed overloads, function arguments, single dots and supported TeX. The checker borrows the Lean variables and checks the final conclusion under your bindings. A change from “natural numbers” to “integers” in the sentence above can still go undetected.

## Catch an omitted lemma

Suppose an appendix adds a lemma with no Lean reference. If the author also forgot to register `lemma`, checking only the registered environments misses it. A reviewer can choose the scope independently.

```sh
lake exe leanref check ../article/main.tex --project ../proofs --scope results --result-env claim
```

This checks every executed `theorem`, `lemma`, `proposition`, `corollary` and, here, `claim`. Each needs its own direct reference and every cited declaration in it must be a theorem. Labels are optional. Repeat `--result-env` for other names. Keep the registrations in the paper for ordinary typesetting.

Use `--scope results` on its own for coverage and declaration kinds. Add `--strict-refs` when the paper has full structural annotations. Without a scope, both default and strict checks keep their original registration rules.

## Check a statement

Suppose your paper claims that doubling preserves zero and addition. The [Lean project](examples/basic/Paper.lean) proves these identities separately. Register the theorem environment in the preamble after loading your usual theorem package.

```latex
\usepackage{leanref}
\newtheorem{theorem}{Theorem}
\LeanRefDeclareEnvironment[kind=theorem]{theorem}
```

If your class already defines `theorem`, omit the `\newtheorem` line. Write the two references directly inside the theorem.

```latex
\begin{theorem}
  For all natural numbers $m,n$,
  \[
    d(0)=0,\qquad d(m+n)=d(m)+d(n).
  \]
  \leanref[part=1/2,binders={},head=Eq,occurs={Paper.double:1}]{Paper.double_zero}
  \leanref[part=2/2,binders={Nat,Nat},head=Eq,occurs={Paper.double:3}]{Paper.double_add}
\end{theorem}
```

The second identity has two natural number parameters, an equality as its conclusion, and three uses of `Paper.double`. Replacing the citation with `Nat.add_comm` keeps the parameters and equality but loses all three uses. LeanRef reports `LR013` at the reference. Deleting that reference leaves part 2 missing and triggers `LR009`.

Choose the expected structure from the paper first. If a check fails, compare the paper, the reference, and the Lean type before changing any annotation.

## Use it in your project

Run the checker from the LeanRef checkout. Paths are relative to the directory where you start the command.

```sh
lake exe leanref check ../article/main.tex --project ../proofs --strict-refs --json
```

- **Default mode** accepts existing `\LeanRefDeclareEnvironment{theorem}` and `\leanref{Paper.double_add}` syntax. It checks every constraint you supply. Try it on the [original example](examples/basic/paper.tex) with `lake exe leanref check examples/basic/paper.tex --project examples/basic`.
- **Strict mode** requires a category for each checked instance and `part`, `binders`, and `head` on each reference. The result scope supplies `kind=theorem` for its names. Use `part=1/1` for a single declaration. `occurs` is optional for theorems. Empty coverage and extra axioms fail the check.
- **Automation** can read the [JSON report](examples/basic/strict-report.json). Each diagnostic has a code and severity. A mismatch also includes its location and expected and actual values. Exit codes are 0 for success, 1 for check or runtime failures, and 2 for invalid arguments.
- **Typesetting** uses [leanref.sty](tex/leanref.sty) beside the main TeX file or on the TeX search path. The PDF shows only the Lean names. Use `\usepackage[hidden]{leanref}` to hide them. Annotations stay active in either layout. For the checker, select `--engine xelatex` or `--engine lualatex` if needed.

## What a pass means

LeanRef checks the environments selected by registration or scope in this TeX run, builds the Lake project, resolves the names, checks for unfinished proofs, and compares annotations against compiled declaration types. It also reports the axioms used by each cited declaration. A result scope must be nonempty and rejects `\includeonly`. Custom environments outside the selected names and claims written in prose can still go unseen.

**Review the mathematical correspondence separately.** A pass leaves prose, assumptions, definitions, unmarked equations and the rendered PDF unchecked. Different Lean statements can share the same annotations. Only use trusted documents and projects. The checker runs TeX and project build code, and notation checking also loads Lean environment extensions and runs initializers.

- [LaTeX manual](tex/leanref.pdf) covers registration, placement, and examples.
- [Checker reference](docs/checker.md) explains matching rules, diagnostics, and report fields.
- [Mathlib example](CONTRIBUTING.md#check-a-mathlib-project) checks statements about finite sets, including a theorem imported from Mathlib.
- [Contributing](CONTRIBUTING.md) describes the build, tests, and packaging.

## License

[MIT](LICENSE) © 2026 yuntauhuang.
