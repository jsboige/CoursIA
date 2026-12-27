/-
  Stable Marriage - Gale-Shapley Algorithm and Theorems
  ======================================================

  English mirror of `StableMarriage/GaleShapley.lean` (FR-first canonical).
  Lean i18n convention ratified by ai-01 (2026-07-04, #4980 comment-4881909354):
  distinct `.lean` FR + EN sibling files in the same lake; both compile.
  Drift-CI detectable: non-docstring content byte-identical between siblings.
  Sibling namespace: `StableMarriage_en` (the FR canonical stays `StableMarriage`).
  Not a destructive translation: the historical EN source file is preserved here
  verbatim from `b80d2c7ba` (post-merge #5321 GSState i18n); only the `namespace`
  line differs, to avoid a declaration collision.

  See #4980. Part of #4208 (axe E).

  The Gale-Shapley deferred acceptance algorithm produces a stable matching.

  Status of the main results:
  - `gale_shapley_stable` is **constructively proved** via the deferred-acceptance
    state machine (`gsRunSteps` / `gsFinalMatching` / `gsNoBlockingPairs`).
  - `gale_shapley_man_optimal` is proved via `exists_isManOptimal` in
    `Lattice.lean` (minimal-weight argument on the join semilattice of stable
    matchings), seeded by `gale_shapley_stable`.
  - `gale_shapley_woman_pessimal` is proved from man-optimality.

  Algorithm sketch (man-proposing version):
  1. Each free man proposes to his most-preferred woman he hasn't proposed to yet
  2. Each woman tentatively accepts her best proposal, rejecting others
  3. Rejected men become free again
  4. Repeat until no free men remain

  Key properties:
  - The algorithm terminates (at most n^2 proposals)
  - The result is a stable matching
  - A man-optimal matching exists (best possible for all men among stable
    matchings); the existence statement does not say that it is the matching
    produced by the algorithm.
  - Dually, every man-optimal matching is woman-pessimal (worst possible for
    all women among stable matchings).

  Reference: Gale & Shapley (1962), "College Admissions and the Stability of Marriage"
  Reference port: https://github.com/mmaaz-git/stable-marriage-lean
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Common
import StableMarriage.Definitions_en
import StableMarriage.Lemmas_en
import StableMarriage.Lattice_en

namespace StableMarriage_en

open Function Finset Classical
open StableMarriage_en

variable {n : Nat} [NeZero n]

/--
The Gale-Shapley algorithm terminates.
At most n^2 proposals can occur (each man proposes to each woman at most once).
The state machine `gsRunSteps`, run up to the bound `gsProposalBound n`, reaches
a terminated state (`gsTerminated`); termination is proved by
`gsTerminated_runSteps_bound`.
-/
theorem gale_shapley_terminates (prof : PrefProfile n) :
    gsTerminated prof (gsRunSteps prof (gsProposalBound n)) := by
  exact gsTerminated_runSteps_bound prof

/--
The Gale-Shapley algorithm produces a state in which every man is matched:
at the bound `gsProposalBound n`, each man `m` has a partner
(`menMatch m ≠ none`). This completeness is the condition that lets us extract a
`Matching n` (bijection) via `gsFinalMatching` — it is the intermediate link
between termination (`gale_shapley_terminates`) and stability
(`gale_shapley_stable`), proved via `gsTerminated_allMenMatched`.
-/
theorem gale_shapley_produces_matching (prof : PrefProfile n) :
    ∀ m : Fin n, (gsRunSteps prof (gsProposalBound n)).matching.menMatch m ≠ none := by
  intro m
  exact gsTerminated_allMenMatched prof
    (gsTerminated_runSteps_bound prof)
    (womenProposedImpliesMatched.runSteps prof (gsProposalBound n))
    (GSConsistent.runSteps prof (gsProposalBound n)) m

/--
The Gale-Shapley algorithm produces a stable matching.
No blocking pair exists in the output matching.

This is the main correctness theorem. It is **constructively proved**: the
deferred-acceptance step machine (`gsRunSteps prof (gsProposalBound n)`) is run
to termination, and `gsFinalMatching` / `gsNoBlockingPairs` (ported and adapted
from `mmaaz-git/stable-marriage-lean`, ~1000 lines of supporting lemmas) discharge
stability. This declaration is complete: no placeholder tactic and no axiom are used.

Discovery path (prover traces): this goal was first diagnosed
`INTRACTABLE_UNTIL_GS_IMPL` — attempts stalled reproducibly (138 s here,
83 s on man-optimality), and the diagnosis named the single unblocking
condition: the full GS algorithm port, delivered by #997.
-/
theorem gale_shapley_stable (prof : PrefProfile n) :
    ∃ μ : Matching n, IsStable prof μ := by
  let σ := gsRunSteps prof (gsProposalBound n)
  have hterm : gsTerminated prof σ :=
    gsTerminated_runSteps_bound prof
  have hcon : GSConsistent σ.matching :=
    GSConsistent.runSteps prof (gsProposalBound n)
  have hwp : womenProposedImpliesMatched prof σ :=
    womenProposedImpliesMatched.runSteps prof (gsProposalBound n)
  have hdown : menProposedDownward prof σ :=
    menProposedDownward.runSteps prof (gsProposalBound n)
  have hmp : menMatchedProposed prof σ :=
    menMatchedProposed.runSteps prof (gsProposalBound n)
  have hbest : womenBestState prof σ :=
    womenBestState.runSteps prof (gsProposalBound n)
  have hall : ∀ m, σ.matching.menMatch m ≠ none :=
    fun m => gsTerminated_allMenMatched prof hterm hwp hcon m
  exact ⟨gsFinalMatching prof σ hall hcon,
    fun m w => gsNoBlockingPairs prof hterm hcon hwp hdown hmp hbest m w⟩

/--
A man-optimal matching exists: every man obtains there the best
partner he could obtain in any stable matching.

The statement establishes the existence of such a matching, from a stable
matching; it does not say that it is the matching produced by the
Gale-Shapley algorithm.
-/
theorem gale_shapley_man_optimal (prof : PrefProfile n) :
    ∃ μ : Matching n, IsManOptimal prof μ :=
  exists_isManOptimal prof (gale_shapley_stable prof)

/--
Existence of a stable matching (corollary of Gale-Shapley).
-/
theorem stable_matching_exists (prof : PrefProfile n) :
    ∃ μ : Matching n, IsStable prof μ := by
  exact gale_shapley_stable prof

/--
Woman-pessimality of a man-optimal matching: for every stable matching μ',
each woman gets in μ a partner at least as bad as in μ'. The hypothesis
`h_opt : IsManOptimal prof μ` is essential; the statement does not
characterize the matching produced by the algorithm.

Dual of man-optimality.
-/
theorem gale_shapley_woman_pessimal (prof : PrefProfile n)
    (μ : Matching n) (h_opt : IsManOptimal prof μ)
    (μ' : Matching n) (h_stable : IsStable prof μ')
    (w : Fin n) :
    prof.womenPref w (μ'.inverse w) ≤ prof.womenPref w (μ.inverse w) := by
  by_contra hgt
  push Not at hgt
  set m := μ.inverse w with hmdef
  set m' := μ'.inverse w with hm'def
  have hmw : μ.spouse m = w := spouse_inverse μ w
  have hm'w : μ'.spouse m' = w := spouse_inverse μ' w
  -- From man-optimality: m weakly prefers w = μ.sp m over μ'.sp m
  have hmopt : prof.menPref m (μ.spouse m) ≤ prof.menPref m (μ'.spouse m) :=
    h_opt.2 μ' h_stable m
  rw [hmw] at hmopt
  by_cases hstrict : (prof.menPref m w : Nat) < prof.menPref m (μ'.spouse m)
  · -- m strictly prefers w over μ'.sp m
    -- w prefers m over m' (from hgt)
    have hwpref : prof.WomanPrefers w m m' := by
      unfold PrefProfile.WomanPrefers
      have : (prof.womenPref w m : Nat) < prof.womenPref w m' := by
        change (prof.womenPref w (μ.inverse w) : Nat) < prof.womenPref w (μ'.inverse w)
        exact mod_cast hgt
      exact mod_cast this
    -- (m, w) blocks μ': m prefers w to μ'.sp(m), w prefers m to m' = μ'.inv(w)
    have hblock : IsBlockingPair prof μ' m w := by
      refine ⟨mod_cast hstrict, ?_⟩
      change prof.WomanPrefers w m (μ'.inverse w)
      rw [← hm'def]
      exact hwpref
    exact h_stable m w hblock
  · -- Equality: menPref m w = menPref m (μ'.sp m)
    push Not at hstrict
    have heq : (prof.menPref m w : Nat) = prof.menPref m (μ'.spouse m) :=
      Nat.le_antisymm (mod_cast hmopt) hstrict
    have hsp_eq : w = μ'.spouse m :=
      (prof.menPref_bijective m).injective (Fin.ext heq)
    -- μ'.sp m = w, so μ'.inv w = m
    have hinv_eq : μ'.inverse w = m :=
      inverse_eq_of_spouse_eq μ' m w hsp_eq.symm
    -- But m' = μ'.inv w = m, so hgt says womenPref w m < womenPref w m — contradiction
    rw [hm'def, hinv_eq] at hgt
    exact Nat.lt_irrefl _ (mod_cast hgt)

end StableMarriage_en
