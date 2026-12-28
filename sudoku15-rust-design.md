# Sudoku-15 Infer Rust — design/specification (scratch)

## Goal
Create an executed Rust/evcxr counterpart for the probabilistic AllDiff Sudoku v4 in the Python and C# source notebooks, not a shallow Dirichlet/SVI rewrite. Preserve the distinguishing capability: exact max-product messages for arity-9 AllDiff factors, followed by probabilistic decimation without deterministic propagation or backtracking.

## Algorithm
- Grid: 81 flat cells, values 1..=9 and 0 for unknowns; build the 27 row/column/box units.
- Evidence: clue cells are near-delta distributions; unknowns start uniform.
- Messages: normalized cell-to-factor and factor-to-cell distributions; use log-space for extrinsic cell messages and damping 0.5.
- For each free cell and each candidate, compute the 8x8 minor of its unit's incoming messages and solve maximum-weight injective assignment with Hungarian/Kuhn-Munkres on negative log weights. Normalize the resulting nine log scores.
- Decimation: select a free cell with maximum top-1/top-2 margin; randomly break ties; sample from belief if margin < 0.25, otherwise choose argmax; freeze evidence and re-sweep.
- Restart with log-uniform perturbation after the first attempt; accept only a complete grid validated across all 27 units and preserving original clues. No deterministic propagation/backtracking.
- Seed per puzzle for reproducibility; report solution rate, time, restarts/contradictions. Keep the benchmark bounded and compare against source baseline claims without claiming cross-language timings are equal.

## Seed/proof before notebook port
Run a compact evcxr seed that validates (a) the 8x8 Hungarian implementation against brute-force permutations for a small matrix and (b) the exact Hall witness: two cells restricted to {3,7}, a spectator restricted to {3,7,9}, and six fixed values; max-product AllDiff must force spectator=9. Only after both assertions pass, use the same primitive in the notebook.

## Planned notebook scope
French pedagogical intro/derivation, dependency setup, grid/unit + validator utilities, Hungarian unit test, Hall witness, solver implementation, small smoke test, bounded benchmark on Easy51 and hardest corpus (optionally top95 if runtime is acceptable), interpretations, exercises, and parity/conformance metadata. No hand-edited outputs; all code cells execute through the Rust kernel.
