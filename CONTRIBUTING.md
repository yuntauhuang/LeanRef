# Contributing to LeanRef

For a bug report, include the smallest failing LaTeX document, the relevant Lean declarations, the command you ran, and the output you expected. Include the output of `lean --version` and the name of your TeX engine. Remove private material from examples and logs before posting them.

## Local checks

Use Lean 4.23.0 with Lake and a TeX distribution providing pdfLaTeX. Run the following commands in the repository root.

```sh
lake build
lake test
lake exe leanref check examples/basic/paper.tex --project examples/basic
lake exe leanref check examples/basic/strict.tex --project examples/basic --strict-refs
```

The test suite compiles temporary TeX documents and Lake projects. Add a regression test in [Tests.lean](Tests.lean) for any change to validation rules. Include a failing case as well as a passing one. Use `--json` to regenerate [report.json](examples/basic/report.json) and [strict-report.json](examples/basic/strict-report.json) after changing report fields. Both examples share the same Lean declarations and should have identical output when typeset with the same display option. CI checks the strict report with pdfLaTeX, XeLaTeX, and LuaLaTeX.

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
