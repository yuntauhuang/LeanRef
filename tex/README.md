# leanref

**Version 0.1.0 · 2026-12-18**

Link a LaTeX theorem, lemma, or definition to one or more Lean 4 declarations. The package prints the names, checks where they occur, and writes a `.leanref` file. It works with your existing document class and theorem definitions.

## Installation

Place `leanref.sty` next to the main document or install it on the TeX search path. The package requires a LaTeX format dated 2021-11-15 or later. No extraction, special fonts, or Lean installation is needed to typeset the document.

## Example

```latex
\documentclass{article}
\usepackage{leanref}
\newtheorem{lemma}{Lemma}
\LeanRefDeclareEnvironment{lemma}

\begin{document}
\begin{lemma}
  For every natural number $n$, we have $n + 0 = n$.
  \leanref{Nat.add_zero}
\end{lemma}
\end{document}
```

Every registered instance needs a reference. Use `\usepackage[hidden]{leanref}` to suppress printed names while retaining the checks. See `leanref.pdf` for nesting, multi-file papers, and diagnostics. Build the manual by running `pdflatex leanref.tex` twice.

The separate [LeanRef checker](https://github.com/yuntauhuang/LeanRef) verifies the names in a compiled Lean project. The LaTeX package alone checks the placement and presence of references.

## Maintainer and license

Maintained by [yuntauhuang](https://github.com/yuntauhuang). Please report problems on the [issue tracker](https://github.com/yuntauhuang/LeanRef/issues).

Copyright © 2026 yuntauhuang. This package and its documentation are distributed under the MIT License. See `LICENSE` for the full text.
