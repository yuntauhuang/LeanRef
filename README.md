# LeanRef

**Link a statement in a LaTeX paper to the Lean 4 declarations that formalize it.** LeanRef prints the declaration names in the PDF and checks that each one exists in the compiled project. Its report takes a reviewer from a line in the paper to a line in the Lean source.

For example, a theorem about doubling natural numbers makes two claims. Each has its own proof.

```latex
\begin{theorem}
  Doubling preserves zero and addition.
  \leanref{Paper.double_zero}
  \leanref{Paper.double_add}
\end{theorem}
```

In the [sample paper](examples/basic/paper.pdf), the checker resolves both references.

```text
addition.tex:1  theorem #3
  addition.tex:6  Paper.double_zero -> Paper.lean:5:9
  addition.tex:7  Paper.double_add -> Paper.lean:7:9
```

Compare the [theorem](examples/basic/addition.tex) with the [Lean proofs](examples/basic/Paper.lean#L5-L9). LeanRef verifies the links and builds the project. A reviewer still needs to compare the hypotheses, quantifiers, and conclusions.

## Try it

Install [Lean 4 via elan](https://lean-lang.org/install/) and a recent TeX distribution with pdfLaTeX. This release targets **Lean 4.23.0**. Lake reads the pinned version from `lean-toolchain`. The example uses the standard AMS and `geometry` packages.

```sh
git clone https://github.com/yuntauhuang/LeanRef.git
cd LeanRef
lake exe leanref check examples/basic/paper.tex --project examples/basic
```

The first run builds the checker. It supplies its own copy of the LaTeX package, so the example needs no TeX configuration. Expect this last line.

```text
PASS  environments 3 | references 4 | declarations 3 | project modules 1
```

The lemma and theorem both cite `Paper.double_zero`. That is why four references resolve to three distinct declarations.

## Use it in your paper

**1. Choose the environments to check.** Keep your document class and theorem definitions. Load `leanref` in the preamble and register each environment by its LaTeX name.

```latex
\usepackage{leanref}
\LeanRefDeclareEnvironment{theorem}
\LeanRefDeclareEnvironment{lemma}
```

**2. Add references.** Put at least one `\leanref{...}` directly inside each registered instance, as in the example above. Copy names exactly from Lean, including namespaces and literal underscores. You can cite a declaration more than once. An unregistered environment such as `remark` needs no reference.

**3. Check the main document against the Lake project.** Run this from the LeanRef checkout, replacing the two paths with yours.

```sh
lake exe leanref check ../article/main.tex --project ../proofs
```

Use `--engine xelatex` or `--engine lualatex` to match your paper. On Windows, `.\leanref.cmd check` accepts the same arguments. Only run checks on trusted inputs. The check runs TeX and project build code.

**4. Typeset your PDF.** For ordinary LaTeX builds, put [leanref.sty](tex/leanref.sty) beside the main `.tex` file or on your TeX search path. Use `\usepackage[hidden]{leanref}` to omit names from the PDF while keeping the checks. Typesetting alone checks placement and coverage. The command-line checker also verifies the Lean declarations.

## Review the result

The checker fails on missing or misplaced references, unknown declarations, project build errors, and unfinished proofs in project modules. It also rejects a referenced declaration that depends on `sorryAx` and warns about extra axioms. Only environments executed in the current TeX run contribute to coverage. Check the full paper before release.

For automation, use `--json` and check the exit status. The [sample report](examples/basic/report.json) records the source locations and axiom dependencies of each declaration.

```sh
lake exe leanref check examples/basic/paper.tex --project examples/basic --json
```

- [LaTeX manual](tex/leanref.pdf) covers registration, nesting, and display options.
- [Checker reference](docs/checker.md) explains verification scope, diagnostics, JSON, and exit codes.
- [Contributing](CONTRIBUTING.md) describes the build, test suite, and package checks.

## License

[MIT](LICENSE) © 2026 yuntauhuang.
