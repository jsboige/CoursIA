# Mathlib Examples

Basic Mathlib usage examples for the SymbolicAI/Lean series.

## Status

- **Toolchain**: v4.33.0
- **Sorry count**: 0
- **Build**: `lake build MathLibExamples` -- SUCCESS
- **Dependencies**: Mathlib4

## Modules

| File | sorry | Description |
|------|-------|-------------|
| `MathLibExamples/Basic.lean` | 0 | Basic Mathlib usage patterns and examples |

## Key Results

- Demonstrates common Mathlib tactics and proof patterns
- Serves as reference for students learning Lean 4 with Mathlib

## Notes

- **Assumed role: smoke test, validation environment, and — since Lean-44 — a
  consumed module**: this lake checks that the toolchain and Mathlib resolve the
  four everyday automators; `Lean-26-Munkres-Tribute-Lean.ipynb` uses it as the
  **execution environment** for the `lean4-wsl` kernel (Mathlib olean
  resolution), without consuming its content;
  `Lean-44-Trace-Frobenius-1728-Lean.ipynb` is the **first notebook to import one
  of its modules** (`import MathLibExamples.CartierMillerTrace`). The notebook
  lives in the series folder `SymbolicAI/Lean/`, one level above the lake: the
  lakes doctrine (R1 — the site follows the consumer) places the lake in the
  folder of the series whose notebooks import it, never the other way round.
- Part of the SymbolicAI/Lean pedagogical series

## Conclusion

A thin **reference module** of basic Mathlib usage patterns
(`MathLibExamples/Basic.lean`, 0 `sorry`, `lake build MathLibExamples` SUCCESS):
a **smoke test** of the Mathlib installation — and the Mathlib execution
environment of the `lean4-wsl` kernel for Lean-26. Since Lean-44 it also carries
a consumed layer: the Frobenius trace of the `j = 1728` curve is exposed by
`Lean-44-Trace-Frobenius-1728-Lean.ipynb`, the first notebook to import one of
the lake's modules. It remains intentionally minimal — a starting point for
students, not a survey.

### Where to go next

- **Mathlib hands-on in notebook form**: `Lean-06-Mathlib-Essentials-Lean.ipynb`
  (tactics exercised on directly imported Mathlib) and
  `Lean-26-Munkres-Tribute-Lean.ipynb` (Munkres' course 18.901, executed on this lake).
- **The Cartier–Miller layer exposed**: `Lean-44-Trace-Frobenius-1728-Lean.ipynb`
  imports `MathLibExamples.CartierMillerTrace` and walks it end to end — point
  counting, the identity `a_p = -∑ x, χ (x³ + x)`, the supersingular case, the
  manuscript's `p = 97` example.
- **Fuller Lean projects**: [`calibration_lean/`](../calibration_lean/),
  [`conway_lean/`](../../../SciencesCalcul/Informatique/Automata/conway_lean/), [`sensitivity_lean/`](../sensitivity_lean/)
  — production Lean built on Mathlib.
