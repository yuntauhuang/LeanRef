# Checking a marked conclusion

LeanRef 0.4.0 introduces an experimental check for authors who have both a LaTeX manuscript and compiled Lean theorems. A match says that **under the declared readings and the Lean context, the entire marked expression has the structure of the cited theorem's final conclusion**. It says nothing about whether those readings reflect the intended definitions or whether the paper states the right hypotheses.

## Try a change that preserves the counts

Run this from the repository root with the pinned Lean 4.37.1 toolchain.

```sh
lake exe leanref check examples/basic/notation.tex --project examples/basic --notation --strict-refs --scope results
```

The [paper](../examples/basic/notation.tex) cites two [proofs](../examples/basic/Paper.lean). Here is the same result without the optional binder and occurrence checks. Keep the environment registration in the preamble.

```latex
\LRbind[args={Nat}]{d(#1)}{Paper.double}
\begin{theorem}
  For natural numbers $m,n$, \LRmath{d(0)=0} and
  \LRmath*{d\left(m+n\right)=d(m)+d(n).}
  \leanref[part=1/2]{Paper.double_zero}
  \leanref[part=2/2]{Paper.double_add}
\end{theorem}
```

Try changing just the final `d(n)` to `d(m)`. The formula still calls `Paper.double` three times. The comparison finds the wrong variable under the second summand on the right. Restoring the formula and changing “natural numbers” to “integers” still produces a match. The words were never checked.

## Select the scope

- Write `\LRmath{...}` in place of `$...$` or `\LRmath*{...}` in place of `\[...\]`. Both take the original math tokens. Use the command directly in the result's text, outside math mode. A single marker covers one entire conclusion. Do not wrap a fragment of a larger equation.
- Within a marked result, give each direct theorem reference exactly one marked formula. A single pair needs no `part` unless strict mode is on. For several pairs, the first formula goes with `part=1/k`, the second with `part=2/k` and so on, even when the references appear in a different order. A conjunction in one Lean conclusion cannot be split across markers.
- Register a result with `kind=theorem` or include its environment in `--scope results`. Keep ordinary direct references in definitions. A binding never satisfies a citation requirement.
- Every explicit binding and marker is checked automatically. Add `--notation` to require at least one marked result and coverage of all selected theorem instances. Give untyped registrations an explicit kind in this mode. Declared definitions and inductive types do not require markers. Use a complete run without `\includeonly`.
- `--strict-refs` checks structural annotations independently. `--scope results` adds independent environment coverage. Neither option by itself requires formulas. Documents without markers retain the existing checks.

## Assign meanings to notation

Declare a binding once in the preamble or in earlier text, for example inside a definition. It applies to all subsequent markers, across groups and input files. Use literal names and slots. The checker never evaluates binding arguments as Lean source.

```latex
\LRbind{\Lclass}{Paper.L}
\LRbind[args={Complex}]{\bar{#1}}{Star.star}
\LRbind[args={Set Complex}]{\bar{#1}}{closure}
\LRbind[args={Nat -> Nat}]{E(#1)}{Paper.evaluate}
\LRbind[args={?V,?V},fixed=Real]{\langle#1,#2\rangle}{Inner.inner}
```

Provide your own typesetting definitions for custom commands such as `\Lclass`. The Lean project must provide the named declarations. These lines illustrate separate conventions. See the [complete Mathlib example](../examples/mathlib/notation.tex) and [build instructions](../CONTRIBUTING.md#check-a-mathlib-project).

| Field | Rule |
| --- | --- |
| Pattern | Use a single letter or control word for a constant, a call with one or two arguments, a subscript, a command with one braced argument, or paired angle brackets. Each slot occurs once. A compound pattern may contain these shapes around its slots. Bare slots, arithmetic and numerical special cases cannot be registered. |
| `args` | Required for one or two slots. List the input types in Lean order. `#2` can appear before `#1` in the paper. Omit the option for a constant. |
| Types | Use named inductive types such as `Nat` or `Complex`, constructors with explicit type parameters such as `Set ?X` or `ContinuousMap ?X Complex`, or a nondependent arrow such as `Nat -> Nat`. Use parentheses for grouped types. Abbreviations and value indices generally require a named adapter. |
| `?V` | A type variable local to one binding, instantiated afresh at each use. Repeated occurrences require the same type. The declared domain may specialize a generic Lean input. A fixed Lean domain such as `Nat` cannot be widened to `?V`. |
| `fixed` | Optionally supply a closed constant without universe parameters for the first explicit parameter. For example, `Real` supplies the scalar field of `Inner.inner`. |
| Target | Use a qualified name for a data operation, constructor, constant or predicate. Slots supply consecutive explicit inputs after the fixed parameter. The result may itself be a function. Lean supplies implicit arguments and class instances at use sites. Explicit proof arguments are unsupported. |

With the two bar bindings, `\bar z` can denote conjugation of a complex number, while `\bar{S}` denotes closure of a set of complex numbers. Reusing that second input type for the pointwise conjugate of a set would make the meaning ambiguous. Choose a different symbol. The checker compares input domains in paper order and rejects overlaps even for unused entries. It conservatively rejects some domains whose disjointness it cannot establish. Exact duplicates after normalization warn. Result types and the cited conclusion never select a binding.

### A dot can change the result type

For `f : A → V` and `y : V`, the real inner product binding gives the following readings.

| TeX | Reading |
| --- | --- |
| `\langle f(t),y\rangle` | `inner ℝ (f t) y` |
| `\langle\cdot,y\rangle` | `fun x => inner ℝ x y` |
| `\langle f(\cdot),y\rangle` | `fun t => inner ℝ (f t) y` |

A dot must fill a slot. A single open slot may extend through enclosing calls. In `G(f(\cdot))`, the outer call might act on each output of `f` or take the entire function. If both work, the reader stops with `LR023`. Use a separate symbol or pass `f` explicitly to a function consumer. A bare function never gains a dot. Binary arithmetic ends the search for an enclosing call.

### Compound patterns limit what was checked

```latex
\LRbind[args={Nat}]{C_{#1}}{SimpleGraph.cycleGraph}
\LRbind[args={Nat}]{K_{#1}}{Samples.clique}
\LRbind[args={SimpleGraph ?V,SimpleGraph ?V}]{P(#1,#2)}{Samples.sameGraph}
\LRbind[args={Nat,Nat}]{Q(C_{#1},K_{#2})}{Samples.sameSizeAndShape}
```

For `P(C_3,K_3)` the report records two graph constructions and the predicate. For `Q(C_3,K_3)` it records only the predicate applied to two numbers. The letters and subscripts are fixed parts of its spelling. They provide no independent check of the graph definitions. If two different pattern shapes both read the same expression successfully, neither wins by length.

## Supported input and comparison

The reader consumes the whole marked body, allowing one final period or comma. It handles single-letter variables, registered names, parentheses, the calls above, decimal natural literals, `+`, `-`, `*` or infix `\cdot`, and natural powers such as `x^{12}`. A proposition may be a predicate, an equality, `<`, `\le`, `\leq` or a chain `a=b=c` read as `a=b ∧ b=c`. A literal needs a domain from the marked expression or a declared input. Exponents are natural numbers. There is no general coercion search.

- Ordinary, `\left...\right`, paired `\bigl...\bigr` through `\Biggl...\Biggr` and matching symmetric sizes are supported for round and angle delimiters. Sizing must attach to the delimiter. Small spaces `\,`, `\!`, `\:` and `\;` are accepted in ordinary positions.
- Use `C_{12}` for a multi-token subscript. `C_12` is rejected. Use `\bar{f_s}` to put an accent over a subscripted expression. Use visible parentheses for grouping arithmetic. Implicit multiplication, vertical bars, arbitrary macros, aligned equations, fractions, quantified English and general TeX expansion are outside the grammar.
- Inputs are bounded to 2,048 characters, 256 math tokens or 32 type tokens per parsed expression, 40 nested delimiters, 64 decimal digits per number and 32 candidate readings per node. Unsupported or unfinished checks fail.

LeanRef opens the outer binders of the compiled theorem and borrows variables by unique name, together with their types, instances and hypotheses. It constructs the marked proposition before comparing it with the remaining conclusion. The comparison preserves explicit argument order, repetition, constants, literal values and binding scope. Hidden arguments must be compatible. A symmetric identity written in reverse can fail, as can a different definition with the same values. The checker does not search for a proof of equivalence.

## Audit a result

Read the [diagnostic table](checker.md#diagnose-a-failure) and use `--json` for details. Each formula has a source, direct reference, status, borrowed context and, when available, the selected binding at each use, inferred input types, expressions and first differing argument path. Argument paths follow Lean order starting at one. A displayed term may abbreviate structure. The comparison operates on compiled expressions.

A matched formula can coexist with a failed build audit, for example if a theorem depends on `sorryAx`. Check the top-level `ok`. The report retains `semanticEquivalence: "not_checked"`. The count of ordinary unmarked formulas is unknown. TeX records unexpanded argument tokens. A redefined command can print something different, and contradictory text outside a marker can escape detection.

Use only trusted manuscripts, build files and dependencies. This mode loads the project's Lean environment extensions and executes module initializers. Use the same Lean version as the project and rebuild after changing dependencies.
