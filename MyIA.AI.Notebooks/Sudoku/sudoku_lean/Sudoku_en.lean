import Sudoku.Basic
import Sudoku.Propagation
import Sudoku.ExactCover
import Sudoku.Certificate_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Uniqueness_en
import Sudoku.Singles_en
import Sudoku.NakedSets_en
import Sudoku.HiddenSets_en
import Sudoku.LockedCandidates_en
import Sudoku.Wings_en
import Sudoku.Fish_en
import Sudoku.FinnedFish_en
import Sudoku.Chains_en
import Sudoku.CaseBounded_en
import Sudoku.TraceCheck_en
import Sudoku.Stalled_en
import Sudoku.StalledUnique_en

/-!
# Sudoku — soundness of propagation + exact-cover reduction (Lean 4)

Formalization of the **soundness of the propagation rules** of a Sudoku (naked
single, hidden single) and of the **Sudoku ⇔ exact cover reduction** (Knuth), the
formal foundation of the solvers taught in the `Sudoku` series (backtracking,
OR-Tools, .NET). See issue #4055 (Lean roadmap #4038).

## Contents
- `Sudoku.Basic`: abstract constraint structure — `Scopes` (all-distinct scopes),
  `Solution`, `IsSolution`, `AllDistinctOn`, `IsPeer`, `PresentIn`. The
  abstraction captures any "all-distinct-scopes" CSP (the 9×9 is an instance, not
  a special case).
- `Sudoku.Propagation`: the **keystone** `peer_excludes_value` (an assigned cell
  excludes its value from its peers) and the two soundness theorems
  `naked_single_sound` + `hidden_single_sound`, 0 `sorry`.
- `Sudoku.ExactCover`: the Sudoku ⇔ exact cover reduction (Knuth, 4-family encoding
  → 2 in the abstract framework). The capstone theorem `sudoku_iff_exact_cover`
  proves the **complete equivalence**: `solution_imp_exact_cover` (forward
  direction, via `toSelection` and the full-house lemma `full_house_present`) +
  `exact_cover_imp_solution` (reverse direction, via the inverse construction
  `fromSelection`), 0 `sorry`.
- `Sudoku.Certificate`: **concrete DLX certificates** verified by the native lake
  (issue #22375) — `sudokuScopes` (the 27 concrete scopes of the 9×9), a staged
  computable checker `checkCertificate` (raw duplicate, cell conflict, completeness,
  exact cover, clue respect), and the soundness bridge `checkOk_isExactCover`:
  checker acceptance entails `ExactCover.IsExactCover`, then `checkOk_givesSolution`
  extracts a real `Solution`, 0 `sorry`.
- `Sudoku.State`: **partial states** — `State` (a value or `none` per cell),
  `Compatible` and `CompatibleSolutions` (the solutions that respect the fixed
  values), `HasUniqueSolution` (the uniqueness statement `∃! σ`), `Candidate` (a
  possible value in a free cell) and `Extends` (an extension that removes no fixed
  value), 0 `sorry`. These definitions carry the statement of part 4 of #29197.
- `Sudoku.Step`: **justified inference steps** — `Board` (state + candidates), `Effect`
  (placement or elimination) and its `apply`, `Justified` (a **forced** placement on an
  empty cell, an **excluded** elimination) and the theorem of part 4:
  `justified_preserves` — a justified step **preserves exactly** the set of compatible
  solutions (an equality, not an inclusion) — then `traceJustified_preserves` by
  induction over a trace, 0 `sorry`. Two witnesses bound the premise: it is satisfiable
  (`witness_place_fin_one`) and not free (`witness_place_fin_two_not_justified`).
- `Sudoku.Uniqueness`: **uniqueness** — `UniqueSolution` and `UniqueExactCover`, and
  the transfer lemma `unique_solution_iff_unique_exact_cover` under the "full house"
  hypothesis (both directions readable separately), with a non-vacuity witness and a
  negative witness; the hypothesis is bracketed there — necessary for existence
  (`card_le_of_isExactCover`, `not_exists_exactCover_of_card_lt`) and not droppable
  (`uniqueSolution_not_imp_uniqueExactCover`), 0 `sorry`. The study of a refutation-tree checker concludes with a
  motivated abandonment, dependency T7 named (tranche T8 of #29197).
- `Sudoku.Singles`: the **two singles linked to the state** — the candidate set
  computed by the Python code (`candidateBoard`), the **missing hypothesis**
  `CandidatesComplete` (the candidate set loses no solution) and its proof
  `candidateBoard_complete`, the bridge `compatible_candidateBoard_iff`, then the two
  instances `naked_single_justified` and `hidden_single_justified` and their
  preservation corollaries, 0 `sorry`. On the 9×9, `sudokuScopes_full_house`
  establishes the full-house hypothesis and `hidden_single_justified_nine` deduces
  from it the instance for the 27 scopes of the standard Sudoku. Two negative
  witnesses show that the premises are not free
  (`witness_naked_single_not_justified`, `witness_hidden_single_not_justified`).
- `Sudoku.NakedSets`: the **naked sets** (T5a of #29197) — the premise `NakedCombo`
  (`n` free cells of a scope whose union of candidates has `n` values), the pigeonhole
  principle `NakedCombo.values_eq_image`, the statement of the rule
  `naked_combo_elim_justified` and its corollary `naked_combo_preserves`, then the
  three instances frozen in `RULE_ORDER`: `naked_pair_elim_justified` (with the
  premise of the code, `NakedPair`), `naked_triple_elim_justified` and
  `naked_quad_elim_justified`, 0 `sorry`. Three witnesses bound the statement: the
  naked pair removes a value that is still a candidate (`witness_naked_pair_fires`),
  the variant without the equality of the cardinalities is false
  (`counterexample_naked_combo_unbalanced`), and without any constraint nothing is
  justified (`witness_naked_combo_not_justified`).
- `Sudoku.HiddenSets`: the **hidden sets** (T5b of #29197), the dual rule of the naked
  sets — the premise `HiddenCombo` (`n` values of a scope whose candidate positions are
  confined to `n` free cells), the **presence** premise the rule requires in addition
  (`hidden_present_of_full_house`), the heart `HiddenCombo.values_eq_image`, the
  statement `hidden_combo_elim_justified` and its corollary `hidden_combo_preserves`,
  then the three instances `n = 2`, `3`, `4` (`hidden_pair_elim_justified`,
  `hidden_triple_elim_justified`, `hidden_quad_elim_justified`) and the 9×9 instance
  `hidden_combo_elim_justified_nine`, 0 `sorry`. Four witnesses bound the statement: the
  hidden pair removes a value that is still a candidate
  (`witness_hidden_pair_fires`), it says nothing about cells outside the combo
  (`witness_hidden_pair_outside_not_justified`) nor about which cell of the combo
  carries each value (`witness_hidden_pair_inside_not_justified`), and without the full
  house a genuine `HiddenCombo` justifies a false elimination
  (`counterexample_hidden_combo_without_presence`).
- `Sudoku.LockedCandidates`: the **locked candidates** (T5c of #29197) — the premise
  `Locked` (the candidate positions of a value in a scope all lie confined in a second
  scope, and there is at least one), the **presence** premise inherited from the hidden
  set (`hidden_present_of_full_house`), the heart `Locked.cell_of`, the statement
  `locked_elim_justified` and its corollary `locked_preserves`, then the two instances
  frozen in `RULE_ORDER` (`pointing_elim_justified`, `claiming_elim_justified`) — one
  single proof, read in both directions — and the 9×9 instance
  `locked_elim_justified_nine`, 0 `sorry`. Witnesses bound the statement: pointing and
  claiming each remove a value that is still a candidate (`witness_pointing_fires`,
  `witness_claiming_fires`), the rule says nothing about a position
  (`witness_pointing_spot_not_justified`), and three variants are false — without
  presence (`counterexample_locked_without_presence`), without confinement
  (`counterexample_locked_without_confined`), without a position
  (`counterexample_locked_without_spot`).
- `Sudoku.Wings`: the **wing rules** (T5e of #29197) — the `XYWing` pattern (a pivot
  with two values `{x, y}`, two wings that are peers of the pivot with two values
  `{x, z}` and `{y, z}`) and the `XYZWing` pattern (a pivot with **three** values
  `{x, y, z}`), the statements `xy_wing_elim_justified` / `xyz_wing_elim_justified` and
  their preservation corollaries, the value premises being stated **at the solution
  level** (the Lean `candidateBoard` is the *initial* board, it cannot express the
  solver's working grid — the statements are therefore weaker than the Python rule,
  which suffices for soundness), 0 `sorry`. Witnesses bound the statement: the XY
  pattern does fire the elimination (`witness_xy_wing_fires`), so does the XYZ pattern
  (`witness_xyz_wing_fires`), and the target's geometry is essential — without the
  second wing (`counterexample_xy_wing_target_blind_to_wing₂`) nor the pivot
  (`counterexample_xyz_wing_target_blind_to_pivot`) the elimination is no longer
  justified.
- `Sudoku.FinnedFish`: the **finned fish** (T5i of #31021) — the `FinnedFish`
  premise (disjoint bases, as many covers as bases, candidate positions and fins
  confined to a single block), the heart `finned_elim_justified` (two cases: a fin
  carries the value, or the pigeonhole principle fills the covers), the instances
  `finned_x_wing_elim_justified` and `finned_swordfish_elim_justified`, the 9×9
  instance `finned_elim_justified_nine`, 0 `sorry`. Witnesses bound the statement:
  the finned X-Wing does remove a value that is still a candidate
  (`witness_finned_x_wing_fires`), and five variants are false — without `fins_mem`
  (`counterexample_finned_without_fins_mem`), without equality of the cardinalities
  (`counterexample_finned_without_equal_card`), and with the target a fin
  (`counterexample_finned_target_is_fin`), a position
  (`counterexample_finned_target_is_spot`) or outside the block
  (`counterexample_finned_target_outside_block`).
- `Sudoku.Chains`: the **chain rules** (T5f of #29197) — the **strong link** (two
  cells of a scope, the only candidates of a value that must appear there: one or the
  other carries it, never together), the alternating chain `ChainS` (strong link /
  pair) and its endpoint lemma `chainS_endpoint`, then the five rules of the
  "chain" family of the Python solver: `xchain_elim`, `skyscraper_elim`,
  `twostringkite_elim` (three-link chains, proved by dichotomy), `remote_pairs`
  (bivalue chain, parity induction) and `simple_coloring` (strong-link path,
  alternation), each with its `Justified` version, 0 `sorry`. Witnesses bound the
  statement: each rule applies on a small board (`witness_x_chain_fires`,
  `witness_skyscraper_fires`, `witness_two_string_kite_fires`,
  `witness_remote_pairs_fires`), and five counterexamples show the structural
  hypotheses are not free (`witness_x_chain_not_justified`,
  `witness_skyscraper_not_justified`, `witness_two_string_kite_not_justified`,
  `witness_remote_pairs_not_justified`, `witness_coloring_not_justified`).
- `Sudoku.CaseBounded`: the **bounded-case rules** (T5g of #31021) — `xy_chain_elim`
  (XY-chain by induction on the derivation, closed on `z`), `w_wing_elim_justified`
  and `empty_rectangle_elim_justified` (solution-level premises, dichotomy), each
  with its exact-preservation version, 0 `sorry`. Witnesses bound the statement:
  each rule does fire its elimination (`witness_xy_chain_fires`,
  `witness_w_wing_fires`, `witness_empty_rectangle_fires`), and three
  counterexamples show the target's geometry is essential
  (`counterexample_xy_chain_target_blind_to_last`,
  `counterexample_w_wing_target_blind_to_wing₂`,
  `counterexample_empty_rectangle_pivot_blind_to_row`).
- `Sudoku.TraceCheck`: the **computable checker of the premises of a step and the
  replay of a trace** (T6 of #29197) — the geometry of the 9×9 as indexed scopes
  (`Scope9`), the pair and the candidate derived from the state (`isPeer9`, `candB`)
  proved equal to the abstract predicates, the certificate `StepCert` of the fifteen
  rules proved in the lake and its predicate `checkStep` (its acceptance proves
  `Justified`), the replay `checkTrace` (an accepted trace is `TraceJustified` and
  preserves exactly the compatible solutions), 0 `sorry`. Four witnesses are decided by
  the kernel: the real 52-step trace of an Easy51 grid is accepted
  (`trace_corpus_acceptee`), its replayed grid is complete (`trace_corpus_complete`),
  and two false traces are rejected (`trace_faussee_valeur`, `trace_faussee_portee`).
- `Sudoku.Stalled`: the **witness of a state where the rules stop** (T7 of #29197) —
  a single scope of two cells, the empty state: two distinct compatible solutions
  (`stalled_two_solutions`), no `Justified` effect, neither placement nor elimination
  (`stalled_system_stops`, `stalled_no_place`, `stalled_no_elim`), eight
  `stalled_no_*` wrappers refuting the premises of the fifteen rules counted by
  `rule_class_coverage.py`, and `stalled_not_unique`. Acknowledged limit: the witness
  has two solutions; the question of a stop on a state with a unique solution remains
  open.
- `Sudoku.StalledUnique`: the **non-degenerate instance** of T7 step 2 — a real 9×9
  state (23 free cells, 48 candidates) whose witness solution is verified compatible,
  and whose naked-single and hidden-single premises the kernel **refuses**
  (`stalledUnique_no_naked_single`, `stalledUnique_no_hidden_single`,
  `stalledUnique_singles_stop`); the uniqueness of the solution is certified by the
  organ `scripts/stalled_unique_witness.py`, not proved in Lean.

## Status
- Proved without `sorry`: (1) the soundness of the naked/hidden single rules
  (keystone `peer_excludes_value`, propagation removes no valid solution); (2) the
  **complete equivalence** Sudoku ⇔ exact cover — `(∃ σ, IsSolution scopes σ) ↔
  (∃ sel, IsExactCover sel scopes)` under the "full house" hypothesis (satisfied by
  the 9×9 where each scope has 9 cells for 9 values), in two steps: forward
  `solution_imp_exact_cover` + reverse `exact_cover_imp_solution`; (3) the
  **uniqueness transfer** `unique_solution_iff_unique_exact_cover` — solution
  uniqueness and exact-cover uniqueness are the same property, still under "full
  house"; (4) a **stopping witness** — a state that keeps compatible solutions while
  no effect is justified there (`stalled_system_stops`).
- Axioms: the standard Lean 4 kernel trio (`propext`, `Classical.choice`,
  `Quot.sound`) — `Classical.choice` is used for the non-constructive construction
  `fromSelection` (extracting a witness per cell from the `∃!` of cover). No ad-hoc
  axioms.
- Out of scope: the "17 minimum clues" result (massive computation, not
  formalizable).

## Cross-reference
- `Sudoku` series (C#/.NET + Python): the backtracking/OR-Tools/Infer.NET solvers
  whose propagation step this lake formally grounds.
- #2978 (Sudoku as a symbolic regex): the Lean angle there = `finiteness-derivatives`
  (recognizer termination), **no overlap** with the propagation/exact-cover
  formalized here (coordination verified).
-/

/-!
English mirror of `Sudoku.lean` (FR-first canonical), EPIC #4980 (i18n Lean).
Convention ratified 2026-07-04 (issue #4980): distinct FR + EN sibling files in the
same lake; this is a pure landing doc module (imports + module docstring, no
declarations) so no namespace suffix is needed (mirrors the FR root structure
exactly). Submodule EN siblings live under `Sudoku/*_en.lean` (#5538).
-/
