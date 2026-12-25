# Contributing to LeanRef

For a bug report, include the smallest failing LaTeX document, the relevant Lean declarations, the command you ran, and the output you expected. Include the output of `lean --version` and the name of your TeX engine. Remove private material from examples and logs before posting them.

## Local checks

Use Lean 4.37.1 with Lake and a TeX distribution providing pdfLaTeX. Run the following commands in the repository root.

```sh
lake build
lake test
lake exe leanref check examples/basic/paper.tex --project examples/basic
lake exe leanref check examples/basic/strict.tex --project examples/basic --strict-refs
lake exe leanref check examples/basic/strict.tex --project examples/basic --scope results --strict-refs
lake exe leanref check examples/basic/notation.tex --project examples/basic --scope results --strict-refs --notation
```

The test suite compiles temporary TeX documents and Lake projects. Add a regression test in [Tests.lean](Tests.lean) for any change to validation rules. Include a failing case as well as a passing one. Use `--json` on the three unmarked examples above to regenerate [report.json](examples/basic/report.json), [strict-report.json](examples/basic/strict-report.json) and [scope-report.json](examples/basic/scope-report.json) after changing report fields. Both papers share the same Lean declarations and should have identical output when typeset with the same display option. CI checks both strict reports with pdfLaTeX, XeLaTeX, and LuaLaTeX.

## Check a Mathlib project

The optional [finite sets example](examples/mathlib/paper.tex) checks local declarations and an imported Mathlib theorem. It has its own Lake project so the main build and test suite do not download Mathlib. Run these commands from the repository root when changing the toolchain or declaration lookup.

```sh
cd examples/mathlib
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Analysis.InnerProductSpace.Basic Mathlib.Analysis.Complex.Basic Mathlib.Topology.ContinuousMap.Star Mathlib.Combinatorics.SimpleGraph.CycleGraph
cd ../..
lake exe leanref check examples/mathlib/paper.tex --project examples/mathlib --scope results --strict-refs --json
lake exe leanref check examples/mathlib/notation.tex --project examples/mathlib --scope results --notation --json
```

The finite sets paper has three environments, four references and four distinct declarations. The entry for `Finset.card_union_add_card_inter` should resolve to `Mathlib.Data.Finset.Card` and count four occurrences of `Finset.card`. In a temporary copy of the paper, changing that count to three should trigger `LR013`.

The [notation example](examples/mathlib/notation.tex) has seven marked results and twelve matched formulas. In a copy, swap `x,z` in the last term of the scalar identity. Expect `LR024` even though a real inner product is symmetric. Add a second binding of the angle brackets with the same input types and `fixed=Complex`. Expect `LR020`. To test a complex scalar identity on its own, change the original fixed parameter to `Complex` and cite `Samples.complexScalar` for the scalar identity in an otherwise empty document.

## Where to make changes

| Area | Source |
| --- | --- |
| Environment hooks and reference display | [tex/leanref.sty](tex/leanref.sty) |
| TeX invocation and trace parsing | [LeanRef/Document.lean](LeanRef/Document.lean) |
| Lake build and Lean declaration lookup | [LeanRef/Project.lean](LeanRef/Project.lean) |
| Option grammar and Lean type structure | [LeanRef/Expectations.lean](LeanRef/Expectations.lean) |
| Group checks and mismatch diagnostics | [LeanRef/Check.lean](LeanRef/Check.lean) |
| CLI and reports | [Main.lean](Main.lean) |

The checker embeds the style at build time. The Lake input target tracks changes to the style. Keep the trace version and the parser in sync.

## Build the LaTeX distribution

Run `python3 scripts/package.py` from the repository root with Python 3.9 or newer and pdfLaTeX available. The script builds [the manual](tex/leanref.tex) twice in a clean directory and packages the handwritten style, manual, manual source, package README, and license under `leanref/` in `dist/leanref.zip`. It never uploads files. Review the PDF before distributing it.

Python is only used to prepare a release. Running LeanRef requires Lean and TeX.
