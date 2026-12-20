# leanref

**Version 0.3.0 · 2026-12-20**

Link a LaTeX theorem, lemma, or definition to one or more Lean 4 declarations. The package prints the names, checks where they occur, and writes a `.leanref` file. It works with your existing document class and theorem definitions.

## Installation

Place `leanref.sty` next to the main document or install it on the TeX search path. The package requires a LaTeX format dated 2021-11-15 or later. No extraction, special fonts, or Lean installation is needed to typeset the document.

## Example

```latex
\documentclass{article}
\usepackage{leanref}
\newtheorem{lemma}{Lemma}
\LeanRefDeclareEnvironment[kind=theorem]{lemma}

\begin{document}
\begin{lemma}
  For every natural number $n$, we have $n + 0 = n$.
  \leanref[part=1/1,binders={Nat},head=Eq]{Nat.add_zero}
\end{lemma}
\end{document}
```

Every registered instance needs a reference. Use `\usepackage[hidden]{leanref}` to suppress printed names while retaining the checks. See `leanref.pdf` for nesting, multi-file papers, and diagnostics. Build the manual by running `pdflatex leanref.tex` twice.

## Check a reference

Run `lake exe leanref check paper.tex --project ../proofs --scope results` from the checker checkout to catch an omitted registration. This requires direct theorem references in each executed `theorem`, `lemma`, `proposition` and `corollary`. Use `--result-env NAME` to extend the list. Keep registrations for ordinary LaTeX runs. The checker applies its extra rules only during its own run.

The LaTeX package checks placement and coverage. The separate [LeanRef checker](https://github.com/yuntauhuang/LeanRef) builds the Lean project and checks the supplied annotations. In this example the lemma requires a theorem with one explicit natural number parameter and an equality as its conclusion. Annotations never appear in the PDF.

The original `\LeanRefDeclareEnvironment{lemma}` and `\leanref{Nat.add_zero}` syntax still works. With `--strict-refs`, the checker requires `kind` on the environment and `part`, `binders`, and `head` on each reference. An optional `occurs` list checks how often named constants occur in a theorem's conclusion. Compare the mathematical content separately. These checks cannot establish equivalence between the paper and the Lean statements.

## Maintainer and license

Maintained by [yuntauhuang](https://github.com/yuntauhuang). Please report problems on the [issue tracker](https://github.com/yuntauhuang/LeanRef/issues).

Copyright © 2026 yuntauhuang. This package and its documentation are distributed under the MIT License. See `LICENSE` for the full text.
