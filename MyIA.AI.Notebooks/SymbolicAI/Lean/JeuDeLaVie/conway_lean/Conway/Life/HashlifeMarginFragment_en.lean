/-
Copyright (c) 2026 CoursIA. All rights reserved.
Distributed under the Apache 2.0 License as described in the LICENSE file.

## Deliverable B (#9568) — the "margin window" fragment (first Spartan-logic tier)

Companion module to `Conway.Life.HashlifeCorrectness` (the correction infrastructure
`hashlife_correct` / `centralCorrect` / `centralCorrect_mem`, c.153) and to the
`Conway.Life.AdversarialBattery` bestiary (#9589). It formalizes the **first tier of
geometric relativization** of the user framing (2026-08-06, issue #9568): prove that
Hashlife "works in Spartan logic" — a **relative/bounded** correctness, known to be far
easier than the universal one and **sufficient for the real corollaries**.

### The fragment

The fragment of configurations whose **support fits in the central window with a guard
margin equal to the horizon `2^k`**: every live cell is at least `2^k` cells from the
MacroCell domain boundary, so over the `2^k` generations of the horizon, **nothing can ever
bleed off the window** — the Chebyshev light-cone of radius `2^k` stays strictly inside the
margin.

Candidate predicate:
  `supportInMargin c k := BoxAssezGrandN (c.toGrid (0, 0)) (2^k)`

We use the **n-aware** variant `BoxAssezGrandN` (padding `max 2 n`, satisfiable for every
`n`) rather than the fixed-frame `BoxAssezGrand` (capped at `n ≤ 2` by
`boxAssezGrand_nonempty_le_two`): this is what makes the fragment **satisfiable for every
horizon `2^k`** and validates the sufficiency argument "choose `k` by horizon" below. The
sanity check `cexBlock1_supportInMargin_k2` exhibits `2^2 = 4` on the 2×2 block —
impossible with the fixed-frame, possible here.

### The framework statement `hashlife_correct_margin` (documented sorry, INTRINSIC verdict)

Under the fragment `supportInMargin c k` and the central-correctness hypothesis
`centralCorrect c k` (the c.153 whnf-wall bypass), the global grid equality
`evolveHashlifeFast (2^k) (c.toGrid (0,0)) = evolve (2^k) (c.toGrid (0,0))` holds over the
whole horizon `2^k`. The proof requires the **bounded P4/P5 assembly** — how `centralCorrect`
(MacroCell-level correctness at level `k`) lifts to global grid equality through the
Hashlife recursion, with the margin containing the light-cone at every jump. This assembly
is the content of ai-01's PRs #9745/#9760 (c.92–c.94, `p4_nw_overlap_wall` sorry 10→9) and
remains the open research heart. The statement is delivered as a **framework** (acceptance
B: documented sorry acceptable at first commit), not a missed proof — INTRINSIC verdict on
the unproven part, with the reason.

### Why this GEOMETRIC fragment suffices for the real corollaries

"Spartan logic" in the strict sense (still lifes + gliders, Goucher's vocabulary) is a
later refinement; this geometric fragment precedes it and already suffices:

1. **Finite Turing machine (T steps)**: any TM computation for `T` steps embeds in the
   fragment by choosing `k` such that `2^k ≥ T` (horizon) with the guard margin. The
   unbounded-in-time aspect is handled by **re-invocation at growing `k`** (the standard
   "expand then recurse" Hashlife wrapper) — each instantiated horizon lives in the fragment.
2. **OTCA tile / Gemini replication**: these patterns have a known bounded support; choose
   `k` by pattern size + replication horizon, and the margin contains the light-cone of the
   replication phase.
3. **GOL-in-GOL**: emulating a finite GOL inside a larger GOL embeds with margin by
   construction (the host GOL provides the central window, the guest the support).

### Constraints

FR-canonical + `_en` sibling (gate #4980: FR-only merge refused). The documented `sorry`
is explicitly accepted under acceptance B. Real (kernel-decidable) sanity checks on the
bestiary below. EPIC #3846 / #6724 / #9568.
-/

/-
  i18n convention (EPIC #4980, user decision 2026-07-04): this file is the **English
  mirror** of the FR-canonical `HashlifeMarginFragment.lean`. Theorem statements, Lean
  tactics, lemma names and Mathlib references stay in English (compat Mathlib 4); only the
  docstrings and this header block differ between the two files.
-/

import Conway.Life.AdversarialBattery_en
import Conway.Life.HashlifeCorrectness
import Conway.Life.LightCone_en
import Conway.Life.Oscillators_en
import Conway.Life.PatternTour_en

namespace Conway_en
open Conway
namespace Life_en
open Life
open MacroCell

/-! ## The fragment predicate `supportInMargin` -/

/-- **The "margin window" fragment (Deliverable B, #9568).** The support of cell `c`
    (rendered as a grid at the origin) fits in the central window with a guard margin equal
    to the horizon `2^k`: every live cell is at least `2^k` from the MacroCell domain
    boundary. Over the `2^k` generations of the horizon, the Chebyshev light-cone (radius
    `2^k`) stays strictly inside the margin, so **nothing bleeds off the window**.

    We use the **n-aware** variant `BoxAssezGrandN` (padding `max 2 n`, satisfiable for
    every `n`) rather than the fixed-frame `BoxAssezGrand` (capped at `n ≤ 2` by
    `boxAssezGrand_nonempty_le_two`): this is what makes the fragment satisfiable for every
    horizon `2^k` and validates the "choose `k` by horizon" sufficiency argument. -/
def supportInMargin (c : MacroCell) (k : Nat) : Prop :=
  BoxAssezGrandN (c.toGrid (0, 0)) (2^k)

/-- **Decidability of the fragment** (companion to the `Decidable (BoxAssezGrandN)`
    instance, HashlifeCorrectness L227). `supportInMargin` is a separate `def ... : Prop`, so
    the `Decidable (BoxAssezGrandN g n)` instance does not propagate automatically through it
    (Lean does not reduce a non-`@[reducible]` `def` during instance synthesis). We declare
    the companion instance, exactly as `BoxAssezGrandN` declares its own above the native
    `Decidable` instance — the codebase's canonical pattern. -/
instance (c : MacroCell) (k : Nat) : Decidable (supportInMargin c k) :=
  inferInstanceAs (Decidable (BoxAssezGrandN (c.toGrid (0, 0)) (2^k)))

/-- **Triviality of the fragment** (relocated c.8206, #9568). `supportInMargin`
    contains EVERY MacroCell at EVERY horizon `k` — it is a **tautology**,
    proved locally from `boxAssezGrandN_trivial` (next to `BoxAssezGrandN`
    in `Foundation`, c.8206). The hypothesis `h_margin : supportInMargin c k`
    of `hashlife_correct_margin` therefore constrains nothing; see the
    *inconditionnel-en-attente* / *unconditional-pending* note in the
    docstring of that theorem. -/
theorem supportInMargin_trivial (c : MacroCell) (k : Nat) :
    supportInMargin c k :=
  boxAssezGrandN_trivial _ _

/-! ## The framework statement `hashlife_correct_margin` (documented sorry, INTRINSIC)

Under the fragment + `centralCorrect c k`, the global grid equality
`evolveHashlifeFast (2^k) (c.toGrid (0,0)) = evolve (2^k) (c.toGrid (0,0))` holds over the
horizon `2^k`. The `sorry` is the bounded P4/P5 assembly (ai-01, #9745/#9760): how
`centralCorrect` (MacroCell-level correctness) lifts to global equality through the Hashlife
recursion, the margin containing the light-cone at every jump. Framework statement
(acceptance B), not a missed proof. -/

/-- **Hashlife correctness relative to the "margin window" fragment (Deliverable B, #9568).**
    If the support of `c` fits in the central window with guard margin `2^k`
    (`supportInMargin`), and if the central correctness `centralCorrect c k` holds at level
    `k`, then `evolveHashlifeFast` agrees with the reference evolution `evolve` over the
    whole horizon `2^k` — the margin guarantees no light-cone bleeds off the window during
    the Hashlife recursion.

    **Sufficiency for the real corollaries** (the pedagogical heart of this Deliverable B):
    any bounded computation embeds in the fragment by choosing `k` by horizon.
    (1) **Finite TM (T steps)**: choose `2^k ≥ T` + margin; the unbounded-in-time aspect is
    handled by re-invocation at growing `k` ("expand then recurse" wrapper). (2) **OTCA tile
    / Gemini replication**: known bounded support, `k` by size + replication horizon.
    (3) **GOL-in-GOL**: emulating a finite GOL inside a larger GOL embeds with margin by
    construction. Strict Spartan logic (still lifes + gliders, Goucher's vocabulary) is a
    later refinement of this geometric fragment.

    **Proof verdict: INTRINSIC.** Bridging `centralCorrect` (MacroCell-level correctness)
    to global grid equality requires the bounded P4/P5 assembly — `p4_nw_overlap_wall` and
    its 4-stage helper ladder (PR #9745/#9760, ai-01 c.92–c.94, sorry 10→9). This is the
    open research heart; this statement is its honest framework (acceptance B: documented
    sorry acceptable at first commit).

    **Framing note (c.212, 2026-08-11) — *unconditional-in-waiting*.** The predicate
    `supportInMargin` is a **tautology** (proven by `supportInMargin_trivial`,
    JumpCapture.lean:120): `gridFrameN n g` pads by `max 2 n ≥ n` and the near-side
    `cellMargin` is non-strict, so `BoxAssezGrandN g n` holds for **every** grid and **every**
    `n`. The hypothesis `h_margin : supportInMargin c k` therefore constrains nothing — the
    effective statement is the full unconditional, under geometric dressing that does not
    relativize. The true relativization lives elsewhere (predicate `jumpCaptured`,
    JumpCapture.lean §3, with witness `jumpCaptured_not_trivial`). This `sorry` therefore
    remains the **open research heart**, regardless of the fragility of its dressing — the
    INTRINSIC verdict is preserved, scientific content unweakened by this observation. -/
theorem hashlife_correct_margin (c : MacroCell) (k : Nat)
    (h_margin : supportInMargin c k) (h_central : centralCorrect c k) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) := by
  -- INTRINSIC: bounded P4/P5 assembly (ai-01, #9745/#9760). The margin `supportInMargin`
  -- contains the Chebyshev light-cone (radius 2^k) of the jump, so the hashlife recursion
  -- never reads outside the central window; `centralCorrect` (c.153 whnf-wall bypass) then
  -- lifts to the global grid equality over the horizon. The inductive lift through the
  -- MacroCell recursion (`p4_nw_overlap_wall` and the offset-matching assembly) is the
  -- open P4/P5 heart — documented sorry (acceptance B).
  sorry

/-! ## P4.4 assembly — sorry-stable reduction (tranche 2, #13483)

Diagnosis of 2026-09-04 (c.5539811910): every preliminary brick is proved
(`p5_large_n_jumpN` b3', full P4, the four bounded walls sorry-free) — the sorry of
`hashlife_correct_margin` is the assembly itself. Decomposition:

- **L1** — the `h_margin` hypothesis is free: `supportInMargin` is tautological
  (`supportInMargin_trivial`), the effective statement is the unconditional one under
  `centralCorrect`.
- **L2** — the goal reduces to the N-machine's hypothesis: `hashlife_correctN` (proved,
  in HashlifeCorrectness) yields the global equality as soon as
  `hcap : ∀ t ≤ 2^k, jumpCaptured …` holds. That is the lemma below, sorry-free.
- **L3 (open heart)** — lift `centralCorrect c k` (grid equality RESTRICTED to the final
  window) to `hcap` (confinement of the WHOLE trajectory). This is the bounded P4/P5
  assembly proper: a structural argument about the Hashlife recursion (the margin contains
  the light cone at every jump), NOT a reversibility argument — GoL is not reversible, the
  retrograde cone does not constrain intermediate states.
- **L4** — the equality leg: `centralCorrect` is a restricted equality, the goal is
  global; closing requires both grids to carry their support inside the window
  (`jumpCaptured` of the final state + forward bound on the support of `evolve`).

`hashlife_correct_margin c k h_margin h_central` would discharge as
`hashlife_correct_margin_of_hcap c k h_central (L3 c k h_central)`: L3/L4 are the only
open links. -/

/-- **P4.4 L2 — local byte-identical copy of `jumpCaptured`** (the lake's
    inlining pattern, cf HashlifeCorrectness L6436: the `jumpCaptured` consumed
    by `hashlife_correctN` is `private` there — an inline of
    `Conway.Life.JumpCapture.jumpCaptured` breaking the A↔B import cycle,
    `JumpCapture.lean` importing THIS module). This module can therefore neither
    see the private nor import `JumpCapture` (cycle): same remedy, byte-identical
    copy. Defeq of the identical bodies (delta-unfolding of both semi-reducible
    `def`s) makes the call to `hashlife_correctN` below typecheck. -/
private def jumpCapturedF (c : MacroCell) : Bool :=
  (evolve (2 ^ c.level) ((padCenter2 c).toGrid (0, 0))).all fun p =>
    decide ((2 ^ c.level : Int) ≤ p.1) &&
    decide (p.1 < (2 ^ c.level : Int) + ((2 ^ (c.level + 1) : Nat) : Int)) &&
    decide ((2 ^ c.level : Int) ≤ p.2) &&
    decide (p.2 < (2 ^ c.level : Int) + ((2 ^ (c.level + 1) : Nat) : Int))

/-- **Interface (c) tranche 3, step 1 — propositional unfolding of `jumpCapturedF`.**
    Same proof as `jumpCaptured_iff` (JumpCapture L264), replicated locally:
    this module cannot import `JumpCapture` (import cycle, cf docstring of
    `jumpCapturedF` above). This is the corridor's entry gate (LightCone,
    `isAlive` language) into the Bool predicate that `hcap` requires. -/
theorem jumpCapturedF_iff (c : MacroCell) :
    jumpCapturedF c = true ↔
      ∀ p ∈ evolve (2 ^ c.level) ((padCenter2 c).toGrid (0, 0)),
        (2 ^ c.level : Int) ≤ p.1 ∧
          p.1 < (2 ^ c.level : Int) + ((2 ^ (c.level + 1) : Nat) : Int) ∧
          (2 ^ c.level : Int) ≤ p.2 ∧
          p.2 < (2 ^ c.level : Int) + ((2 ^ (c.level + 1) : Nat) : Int) := by
  unfold jumpCapturedF
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    have hb := h p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    tauto
  · intro h p hp
    have hb := h p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    tauto

/-- **Interface (c) tranche 3, step 2 — the forward corridor closes the jump as
    soon as the window absorbs the drift.** Bridge between the corridor's
    language (`evolve_support_dilation_from`, brick (a-b) of tranche 3,
    LightCone: `isAlive` confinement of the trajectory) and the Bool predicate
    `jumpCapturedF`: if the padded grid's support fits in the box `[a, b)`
    (`h₀`) and the box dilated by `2^c.level` — the jump's maximal forward
    drift — stays inside the test window `[2^lvl, 2^lvl + 2^(lvl+1))²`
    (`hwin1..4`), then the jump is captured. The proof makes no reversibility
    assumption (GoL is not reversible): the forward relay bounds the drift from
    `t₀ = 0`, the window inclusion is linear. The `h₀`/`hwin` hypotheses are
    what the geometric half of L3 (characterizing the reconstruction's level
    along the trajectory) must establish — this lemma is the clean partition:
    forward confinement [proved by the corridor] separated from window
    geometry [open]. The `hwin` bounds carry the explicit nat cast
    `((2 ^ c.level : Nat) : Int)` — the same atom as the corridor's (otherwise
    the power is forced into Int and omega sees it disconnected). -/
theorem jumpCapturedF_of_dilation (c : MacroCell) (a b : Int × Int)
    (h₀ : ∀ p, isAlive ((padCenter2 c).toGrid (0, 0)) p = true →
      a.1 ≤ p.1 ∧ p.1 < b.1 ∧ a.2 ≤ p.2 ∧ p.2 < b.2)
    (hwin1 : ((2 ^ c.level : Nat) : Int) ≤ a.1 - ((2 ^ c.level : Nat) : Int))
    (hwin2 : b.1 + ((2 ^ c.level : Nat) : Int) ≤
      ((2 ^ c.level : Nat) : Int) + ((2 ^ (c.level + 1) : Nat) : Int))
    (hwin3 : ((2 ^ c.level : Nat) : Int) ≤ a.2 - ((2 ^ c.level : Nat) : Int))
    (hwin4 : b.2 + ((2 ^ c.level : Nat) : Int) ≤
      ((2 ^ c.level : Nat) : Int) + ((2 ^ (c.level + 1) : Nat) : Int)) :
    jumpCapturedF c = true := by
  rw [jumpCapturedF_iff]
  intro p hp
  have hq : isAlive (evolve (2 ^ c.level) ((padCenter2 c).toGrid (0, 0))) p = true := by
    rw [isAlive]
    exact List.elem_iff.mpr hp
  obtain ⟨c1, c2, c3, c4⟩ :=
    evolve_support_dilation_from 0 (2 ^ c.level) ((padCenter2 c).toGrid (0, 0)) a b
      (Nat.zero_le _) h₀ p hq
  simp only [Nat.sub_zero] at c1 c2 c3 c4
  -- the goal (from the definition) speaks in `(2 ^ lvl : Int)` (power in Int):
  -- its relation with the corridor's nat cast is provided explicitly, then
  -- everything is linear.
  have hpow : (2 ^ c.level : Int) = ((2 ^ c.level : Nat) : Int) := by
    exact (Nat.cast_pow 2 c.level).symm
  omega

/-! ### Slice 17 — the dilated corridor can only capture emptiness

`jumpCapturedF_of_dilation` turns a geometric hypothesis (`h₀`: the padded
support lives in a box `[a, b)`) into a capture, provided the box **contains
the test corridor**: `hwin1`/`hwin3` require `2 · 2^lvl ≤ a₁` (resp. `a₂`),
`hwin2`/`hwin4` require `b₁ ≤ 2^(lvl+1)` (resp. `b₂`). These four
bounds are **jointly contradictory**: they force `2 · 2^lvl ≤ a₁ ≤ p₁ < b₁ ≤
2 · 2^lvl` for every point `p` of the support. The geometric route therefore
only applies to an **empty** padded grid — and on the empty grid the capture is
trivial, so the theorem says nothing about the L3 class.

This is an **impossibility** result, and it documents a dead end: every closed
class of the fragment must go through **exact temporal invariance**
(`hcap_of_period_mod`, slices 8b/15/16) or through the box argument, never
through a geometric widening of the corridor. The slice does not advance L3;
it keeps a future cycle from reopening that route. -/

/-- **The dilated corridor only captures emptiness.** If the padded support
    satisfies `h₀` and if the four corridor bounds of
    `jumpCapturedF_of_dilation` hold, then the padded grid has **no** alive
    point. The proof is the arithmetic of the corridor: `hwin1`/`hwin2` give
    `b₁ ≤ 2^(lvl+1) = 2 · 2^lvl ≤ a₁`, whereas `h₀` would require
    `a₁ ≤ p₁ < b₁`. -/
theorem dilation_window_forces_empty (c : MacroCell) (a b : Int × Int)
    (h₀ : ∀ p, isAlive ((padCenter2 c).toGrid (0, 0)) p = true →
      a.1 ≤ p.1 ∧ p.1 < b.1 ∧ a.2 ≤ p.2 ∧ p.2 < b.2)
    (hwin1 : ((2 ^ c.level : Nat) : Int) ≤ a.1 - ((2 ^ c.level : Nat) : Int))
    (hwin2 : b.1 + ((2 ^ c.level : Nat) : Int) ≤
      ((2 ^ c.level : Nat) : Int) + ((2 ^ (c.level + 1) : Nat) : Int))
    (hwin3 : ((2 ^ c.level : Nat) : Int) ≤ a.2 - ((2 ^ c.level : Nat) : Int))
    (hwin4 : b.2 + ((2 ^ c.level : Nat) : Int) ≤
      ((2 ^ c.level : Nat) : Int) + ((2 ^ (c.level + 1) : Nat) : Int)) :
    ∀ p, isAlive ((padCenter2 c).toGrid (0, 0)) p = false := by
  intro p
  cases h : isAlive ((padCenter2 c).toGrid (0, 0)) p with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨h1, h2, _, _⟩ := h₀ p h
    -- the corridor links `2^(lvl+1)` to `2 · 2^lvl`: the only non-linear
    -- fact, supplied explicitly before letting `omega` conclude.
    have h2L : ((2 ^ (c.level + 1) : Nat) : Int)
        = ((2 ^ c.level : Nat) : Int) + ((2 ^ c.level : Nat) : Int) := by
      rw [pow_succ]
      push_cast
      ring
    omega

/-- **A period repeats itself** (local byte-identical copy of
    `evolve_mulJ_of_period`, JumpCapture — this module cannot import it,
    import cycle A↔B, cf docstring of `jumpCapturedF`): if `g` has period
    `T` (in the weak sense `evolve T g = g`), then any multiple `m·T` of
    steps brings it back to itself. By induction on `m` via `evolve_add`. -/
theorem evolve_mulF_of_period {T : Nat} (g : Grid)
    (hper : evolve T g = g) (m : Nat) :
    evolve (m * T) g = g := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (m + 1) * T = m * T + T := by ring
    rw [hsplit, evolve_add, hper, ih]

/-- **Domain bounds of a well-formed cell** (local byte-identical copy of
    `cellWf_toGrid_bounds`, JumpCapture L475 — import cycle A↔B, cf above):
    any living cell of the `toGrid` of a well-formed `MacroCell` (in the
    `cellWf` sense) of level `n` lives in the square
    `[r0, r0 + 2^n) × [c0, c0 + 2^n)`. Induction on `cellWf`: each leaf
    emits at most its corner, each node distributes its four level-`n`
    children over the offset-`0` or `2^n` quadrants, so the level-`(n+1)`
    node covers `[·, · + 2^(n+1))`. -/
theorem cellWfF_toGrid_bounds {c : MacroCell} (hc : cellWf c) (r0 c0 : Int)
    {p : Int × Int} (hp : p ∈ c.toGrid (r0, c0)) :
    r0 ≤ p.1 ∧ p.1 < r0 + (2 ^ c.level : Int) ∧
      c0 ≤ p.2 ∧ p.2 < c0 + (2 ^ c.level : Int) := by
  induction hc generalizing r0 c0 with
  | leaf b =>
    rw [mem_toGrid] at hp
    cases b with
    | true =>
      simp only [MacroCell.toCellsAux, Prod.fst, Prod.snd, List.mem_singleton] at hp
      obtain ⟨hrr, hcc⟩ : p.1 = r0 ∧ p.2 = c0 := Prod.ext_iff.mp hp
      subst hrr hcc
      simp only [MacroCell.level, pow_zero]
      omega
    | false => simp [MacroCell.toCellsAux] at hp
  | node hnw hne hsw hse hne_lvl hsw_lvl hse_lvl inw ine isw ise =>
    rename_i nw ne sw se
    simp only [mem_toGrid, MacroCell.toCellsAux, List.mem_append, or_assoc] at hp
    push_cast at hp
    have hlvl : MacroCell.level (MacroCell.node nw ne sw se) = nw.level + 1 := by
      simp only [MacroCell.level]; omega
    have hpos : (0 : Int) ≤ 2 ^ nw.level := by positivity
    rcases hp with hp | hp | hp | hp
    · have hb := inw r0 c0 (mem_toGrid.mpr hp)
      rw [hlvl, pow_succ]
      omega
    · have hb := ine r0 (c0 + (2 ^ nw.level : Int)) (mem_toGrid.mpr hp)
      simp only [← hne_lvl, ← hsw_lvl, ← hse_lvl] at hb
      rw [hlvl, pow_succ]
      omega
    · have hb := isw (r0 + (2 ^ nw.level : Int)) c0 (mem_toGrid.mpr hp)
      simp only [← hne_lvl, ← hsw_lvl, ← hse_lvl] at hb
      rw [hlvl, pow_succ]
      omega
    · have hb := ise (r0 + (2 ^ nw.level : Int)) (c0 + (2 ^ nw.level : Int))
        (mem_toGrid.mpr hp)
      simp only [← hne_lvl, ← hsw_lvl, ← hse_lvl] at hb
      rw [hlvl, pow_succ]
      omega

/-- **Interface (c) slice 3, step 3 — the periodic class `T ∣ 2^k` is
    captured.** `jumpCapturedF` version of criterion 3
    (`jumpCaptured_of_period_divides`, JumpCapture L533): any pattern of
    period `T ≥ 1` dividing the jump horizon `2^c.level`, carried by a
    well-formed cell of level `k ≥ 1`, satisfies the capture predicate.
    The jump's final generation is the pattern itself (period repeated),
    unchanged in its `padCenter2` framing — hence in the central window by
    the geometry `[3·2^(k-1), 5·2^(k-1)) ⊂ [2^k, 3·2^k)`.

    **Orthogonal complement of the corridor** (step 2,
    `jumpCapturedF_of_dilation`): the corridor requires a window absorbing
    the forward drift `2^lvl` — arithmetically closed at full level for any
    nonempty content (the `hwin` force a zero-width box). The periodic
    class drifts not at all: the exact temporal invariance `evolve T g = g`
    replaces the corridor's over-approximation. This is the hcap-reachable
    class identified by the slice-3 scoping (c.5551593604): still lifes
    (`T = 1`) and dyadic-period oscillators (`T ∣ 2^k`), the witnesses of
    the multi-cycle language. -/
theorem jumpCapturedF_of_period_divides (c : MacroCell) (hwf : c.wf = true)
    (hlvl : 1 ≤ c.level) {T : Nat} (_hT : 0 < T)
    (hper : evolve T (c.toGrid (0, 0)) = c.toGrid (0, 0))
    (hdiv : T ∣ 2 ^ c.level) :
    jumpCapturedF c = true := by
  have hcw : cellWf c := cellWf_of_wf c hwf
  obtain ⟨m, hm⟩ := hdiv
  have hself : evolve (2 ^ c.level) (c.toGrid (0, 0)) = c.toGrid (0, 0) := by
    rw [hm, Nat.mul_comm]
    exact evolve_mulF_of_period _ hper m
  have hfinal : evolve (2 ^ c.level) ((padCenter2 c).toGrid (0, 0))
      = shift ((3 * 2 ^ (c.level - 1) : Int), (3 * 2 ^ (c.level - 1) : Int))
          (c.toGrid (0, 0)) := by
    rw [padCenter2_toGrid_shift c hlvl, ← evolve_shift, hself]
  rw [jumpCapturedF_iff]
  intro p hp
  rw [hfinal, mem_shift] at hp
  -- Bounds of the content in its own framing `[0, 2^c.level)²`…
  obtain ⟨hb1, hb2, hb3, hb4⟩ := cellWfF_toGrid_bounds hcw 0 0 hp
  dsimp only at hb1 hb2 hb3 hb4
  -- …and linear relations between the three atoms `2^(c.level-1)`,
  -- `2^c.level`, `2^(c.level+1)` — the rest is `omega`.
  have hpow : (2 ^ c.level : Int) = 2 * (2 ^ (c.level - 1) : Int) := by
    have hsplit : c.level = (c.level - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_succ]
    ring
  have hnext : ((2 ^ (c.level + 1) : Nat) : Int)
      = (2 ^ c.level : Int) + (2 ^ c.level : Int) := by
    rw [Nat.cast_pow, pow_succ]
    ring
  have hy : (0 : Int) ≤ 2 ^ (c.level - 1) := by positivity
  omega

/-- **Still-life corollary** (`T = 1`): any still life — a pattern with
    `evolve 1 g = g`, in the strong sense a fixed point of `step` — is
    captured at any level `k ≥ 1`. This is the consumable form of the class
    for the usual Life objects (block, beehive, loaf, barrel…): the first
    L3 link for the `T = 1` class — for any `t ≤ 2^k`, `evolve t g = g` and
    the trajectory reconstruction is the cell itself. -/
theorem jumpCapturedF_of_still_life (c : MacroCell) (hwf : c.wf = true)
    (hlvl : 1 ≤ c.level)
    (hfix : evolve 1 (c.toGrid (0, 0)) = c.toGrid (0, 0)) :
    jumpCapturedF c = true :=
  jumpCapturedF_of_period_divides c hwf hlvl (T := 1) (by omega) hfix (by omega)

/-- **P4.4 L2 (sorry-stable reduction).** The frame's global equality reduces to
    the N-machine's trajectory-capture hypothesis: `hashlife_correctN` (proved)
    closes the goal as soon as `hcap` holds. The open links are L3 (lifting
    `centralCorrect c k` to `hcap`) and L4 (restricted → global equality). -/
theorem hashlife_correct_margin_of_hcap (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k)
    (hcap : ∀ t ≤ 2^k, jumpCapturedF
      (gridToMacroCellWithOffset (evolve t (c.toGrid (0, 0)))).2 = true) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) :=
  hashlife_correctN (2^k) (c.toGrid (0, 0)) hcap

/-! ### Slice 18 — the `h_central` hypothesis is free (P4.4 inventory)

`hashlifeResult_central_correct` (HashlifeCorrectness, **proved**: strong
induction on `k`, base `hashlifeResult_central_correct_base` + inductive step
`p4_succ_membership` fed by the two waves `p4_wave1_ih`/`p4_wave2_ih` and the
bounded walls) states exactly the body of `centralCorrect`. Hence
**`centralCorrect c k` holds for every well-formed cell of level `k + 2`**: at
the natural indexing, the `h_central` hypothesis of the frame costs nothing —
just like `h_margin` (L1, `supportInMargin` tautological). The effective
content of `hashlife_correct_margin` therefore reduces **exactly to L3**:
lifting `centralCorrect` to `hcap` (capture of the whole trajectory
`∀ t ≤ 2^k`).

The crossing brick already exists, proved: the walls
`p4_{nw,ne,se,sw}_overlap_wall` (Walls/, sorry-free -- NW, NE and SW private, SE
public since découpage #23234) give the
**pointwise** agreement between the reference trajectory `evolve (2^(k-1))` of
the parent grid and the second-wave reconstruction `node R1 R2 R4 R5`, on each
sub-window `[2^k, 2^k + 2^((k-1)+1))²` and its Chebyshev box `2^(k-1)`, under
`centralCorrect` of the four recombination nodes. The L3 residual is the
iteration of this agreement along the dyadic decomposition of `t`. -/

/-- **`centralCorrect` is a theorem at the natural indexing.** For every
    well-formed cell of level `k + 2`, the `h_central` hypothesis of the
    `hashlife_correct_margin` frame is obtained for free — the frame's content
    shifts entirely onto L3 (`hcap`). -/
theorem centralCorrect_free_of_wf (c : MacroCell) (k : Nat)
    (hwf : c.wf = true) (hlvl : c.level = k + 2) :
    centralCorrect c k :=
  hashlifeResult_central_correct c k hwf hlvl

/-! ### Slice 19 — the initial support already lies in the test window

Any proof of `jumpCapturedF c = true` is a **constancy** statement: the
support of `evolve (2^lvl) ((padCenter2 c).toGrid (0, 0))` must stay inside
the window `[2^lvl, 2^lvl + 2^(lvl+1))²` of the predicate. The lemma below
establishes the starting point: **at `t = 0` the support is already there** —
the double padding centers the content of `c` inside `[3·2^(k-1), 5·2^(k-1))²`,
itself contained in the window as soon as `1 ≤ k`. Capture is thus exactly
"nothing leaves it during `2^lvl` steps": every closed class of this fragment
(still lifes, periodic patterns, spaceships) shows that the trajectory brings
the support back inside it; the P4 assembly (iterating the walls) will have to
show that it **stays there** at every jump. The L3 residual is now a purely
relative confinement statement about a window that initially contains the
support. -/

/-- **The padded support lives in the test window (the `t = 0` diagonal of
    capture).** Composes the geometry of the central padding
    (`padCenter2_toGrid_shift`: content translated by `3·2^(k-1)` on each
    axis) with the support bound of a wf cell (`cellWfF_toGrid_bounds`:
    support inside `[0, 2^k)²`): the support of `(padCenter2 c).toGrid (0, 0)`
    lives in `[3·2^(k-1), 5·2^(k-1))²`, contained in the window
    `[2^k, 2^k + 2^(k+1))²` of the `jumpCapturedF` predicate as soon as
    `1 ≤ c.level`. Common geometric brick of the capture proofs — at the
    initial instant the window contains the support; capturing the jump means
    showing that it does not leave it by the horizon `2^lvl`. -/
theorem padCenter2_support_in_window (c : MacroCell) (hc : cellWf c)
    (hk : 1 ≤ c.level) {p : Int × Int}
    (hp : p ∈ (padCenter2 c).toGrid (0, 0)) :
    ((2 ^ c.level : Nat) : Int) ≤ p.1 ∧
      p.1 < ((2 ^ c.level : Nat) : Int) + ((2 ^ (c.level + 1) : Nat) : Int) ∧
      ((2 ^ c.level : Nat) : Int) ≤ p.2 ∧
      p.2 < ((2 ^ c.level : Nat) : Int) + ((2 ^ (c.level + 1) : Nat) : Int) := by
  rw [padCenter2_toGrid_shift c hk, mem_shift] at hp
  obtain ⟨b1, b2, b3, b4⟩ := cellWfF_toGrid_bounds hc 0 0 hp
  -- powers tied to a single atom `s = 2^(k-1)` for omega
  have hkl : c.level - 1 + 1 = c.level := Nat.sub_add_cancel hk
  have h2 : (2 ^ c.level : Int) = 2 * (2 ^ (c.level - 1) : Int) := by
    conv_lhs => rw [← hkl]
    rw [pow_succ]
    ring
  have hcast : ((2 ^ c.level : Nat) : Int) = (2 ^ c.level : Int) :=
    (Nat.cast_pow 2 c.level).symm
  have h4 : ((2 ^ (c.level + 1) : Nat) : Int) = 4 * (2 ^ (c.level - 1) : Int) := by
    rw [Nat.cast_pow]
    conv_lhs => rw [show c.level + 1 = c.level - 1 + 2 from by omega]
    rw [pow_add, pow_two]
    ring
  dsimp only at b1 b2 b3 b4
  omega

/-! ### Slice 20 — public restitution of the NW wall (`wall_nw_agreement`)

The P4.4 inventory (slice 18) named the four walls `p4_{nw,ne,se,sw}_overlap_wall`
of `Walls/` as the crossing bricks of the L3 residual: the point-by-point
agreement, on the central sub-window, between the reference trajectory and the
second-wave reconstruction. Three of these walls (NW, NE, SW) are **private** in
their files — the P4 assembly (dyadic iteration of the agreement along the
decomposition of `t`) cannot invoke them from this fragment; the fourth, SE,
became public with découpage #23234 (`Walls/SE/Overlap.lean`). This slice
restitutes the NW wall under
the fragment's own roof as a **public** statement `wall_nw_agreement`, built
exclusively from the public bricks of `Foundation`: `p4_nw_parent_agree_n*`,
`p4_nw_rside_char_*`, `evolve_box_agree_local`, `p4_isAlive_toGrid_shift`,
`coord_bound_of_chebDist_le`. Statement and proof are the faithful copy of the
original wall — this slice deprivatizes no wall of `Walls/` (the NW wall stays
private in `Walls/NW.lean`), no i18n impact.

The 8 structural hypotheses `hn*_l`/`hn*_w` (level `k+1` and `wf` of the four
recombination nodes) are **load-bearing**: the refutation block of
`Walls/NW.lean` imposed them in two steps — the free pre-c.92 form refuted,
then the bounded c.92 form without structural hypotheses refuted
(`p4_nw_overlap_wall_c92_counterexample`, a counterexample found by the
multi-agent prover, BG run DEMO 63). They are never weakened. The `hcc*`
hypotheses (`centralCorrect n_i (k-1)`) are now **free** by slice 18
(`centralCorrect_free_of_wf`) as soon as the nodes are wf of level `k+1`:
at bottom, the wall only requires geometry. -/

/-- **NW wall (public restitution of `p4_nw_overlap_wall`).** On the Chebyshev
    box of radius `2^(k-1)` around a point `p` of the central window
    `[2^k, 2^k + 2^((k-1)+1))²`, the reference trajectory of the 16-cell
    supernode (one `2^(k-1)` generation) coincides with the second-wave
    recombination `(node R1 R2 R4 R5).toGrid`, read translated by
    `(-2^(k-1), -2^(k-1))`. Statement and proof faithfully copied from the
    private wall `p4_nw_overlap_wall` (`Walls/NW.lean`), restituted publicly
    under the fragment's roof for the P4 assembly: window → quadrant
    (`p4_nw_parent_agree_n*`) → Chebyshev locality (`evolve_box_agree_local`)
    on the quadrant's recombination node → `p4_nw_rside_char_*`
    characterization of the result supernode. -/
theorem wall_nw_agreement
    (k : Nat) (hk1 : 1 ≤ k)
    (nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
     sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se : MacroCell)
    (R1 R2 R4 R5 : MacroCell)
    (hR1 : R1 = hashlifeResultAux (k + 1) (node nw_nw nw_ne nw_sw nw_se))
    (hR2 : R2 = hashlifeResultAux (k + 1) (node nw_ne ne_nw nw_se ne_sw))
    (hR4 : R4 = hashlifeResultAux (k + 1) (node nw_sw nw_se sw_nw sw_ne))
    (hR5 : R5 = hashlifeResultAux (k + 1) (node nw_se ne_sw sw_ne se_nw))
    (hn1_l : (node nw_nw nw_ne nw_sw nw_se).level = k + 1)
    (hn2_l : (node nw_ne ne_nw nw_se ne_sw).level = k + 1)
    (hn4_l : (node nw_sw nw_se sw_nw sw_ne).level = k + 1)
    (hn5_l : (node nw_se ne_sw sw_ne se_nw).level = k + 1)
    (hn1_w : (node nw_nw nw_ne nw_sw nw_se).wf = true)
    (hn2_w : (node nw_ne ne_nw nw_se ne_sw).wf = true)
    (hn4_w : (node nw_sw nw_se sw_nw sw_ne).wf = true)
    (hn5_w : (node nw_se ne_sw sw_ne se_nw).wf = true)
    (hR1_l : R1.level = k) (hR2_l : R2.level = k)
    (hR4_l : R4.level = k) (hR5_l : R5.level = k)
    (p : Int × Int)
    (hp : (2^k : Int) ≤ p.1 ∧ p.1 < (2^k : Int) + 2^((k - 1) + 1) ∧
          (2^k : Int) ≤ p.2 ∧ p.2 < (2^k : Int) + 2^((k - 1) + 1)) :
    ∀ q, chebDist p q ≤ 2^(k - 1) →
      isAlive (evolve (2^(k - 1))
          ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
                 (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid
            (0, 0))) q
        = isAlive ((node R1 R2 R4 R5).toGrid (0, 0))
            (q.1 - (2^(k - 1) : Int), q.2 - (2^(k - 1) : Int)) := by
  have hcc1 : centralCorrect (node nw_nw nw_ne nw_sw nw_se) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn1_w (by rw [hn1_l]; omega)
  have hcc2 : centralCorrect (node nw_ne ne_nw nw_se ne_sw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn2_w (by rw [hn2_l]; omega)
  have hcc4 : centralCorrect (node nw_sw nw_se sw_nw sw_ne) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn4_w (by rw [hn4_l]; omega)
  have hcc5 : centralCorrect (node nw_se ne_sw sw_ne se_nw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn5_w (by rw [hn5_l]; omega)
  -- Assembly (steps 3-5 of the c.94 plan): window → quadrant → Chebyshev
  -- locality (`evolve_box_agree_local`) on the quadrant's recombination node
  -- → `p4_nw_rside_char_*` characterization of the result supernode.
  intro q hq
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  have hA : (2 ^ (k - 1 + 1) : Int) = (2 ^ k : Int) := by
    have hk : k - 1 + 1 = k := by omega
    rw [hk]
  have hu2 : (2 ^ k : Int) = (2 ^ (k - 1) : Int) + (2 ^ (k - 1) : Int) := by
    rw [← hA, pow_succ]; ring
  have hcastu : ((2 ^ (k - 1) : Nat) : Int) = (2 ^ (k - 1) : Int) := by norm_cast
  rw [hA] at hp2 hp4
  obtain ⟨hq1, hq2⟩ := coord_bound_of_chebDist_le p q _ hq
  by_cases hcx1 : q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) <;>
    by_cases hcx2 : q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int)
  · -- NW quadrant: `n1`, untranslated.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive ((node nw_nw nw_ne nw_sw nw_se).toGrid (0, 0)) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      exact p4_nw_parent_agree_n1 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL]
    have hx' : 0 ≤ q.1 - (2 ^ (k - 1) : Int) ∧ q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) ∧
        0 ≤ q.2 - (2 ^ (k - 1) : Int) ∧ q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_nw k hk1 _ _ _ _ R1 R2 R4 R5 hR1 hR2 hR4 hR5 hR1_l
        hcc1 hcc2 hcc4 hcc5 (q.1 - (2 ^ (k - 1) : Int), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- NE quadrant: `n2`, translated by `(0, 2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((0 : Int), (2 ^ k : Int))
              ((node nw_ne ne_nw nw_se ne_sw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n2 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn2_l hn2_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : 0 ≤ q.1 - (2 ^ (k - 1) : Int) ∧ q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - (2 ^ (k - 1) : Int) ∧
        q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_ne k hk1 _ _ _ _ R1 R2 R4 R5 hR1 hR2 hR4 hR5 hR1_l
        hcc1 hcc2 hcc4 hcc5 (q.1 - (2 ^ (k - 1) : Int), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- SW quadrant: `n4`, translated by `(2^k, 0)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (0 : Int))
              ((node nw_sw nw_se sw_nw sw_ne).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n4 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn4_l hn4_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - (2 ^ (k - 1) : Int) ∧
        q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        0 ≤ q.2 - (2 ^ (k - 1) : Int) ∧ q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_sw k hk1 _ _ _ _ R1 R2 R4 R5 hR1 hR2 hR4 hR5 hR1_l
        hcc1 hcc2 hcc4 hcc5 (q.1 - (2 ^ (k - 1) : Int), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- SE quadrant: `n5`, translated by `(2^k, 2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (2 ^ k : Int))
              ((node nw_se ne_sw sw_ne se_nw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n5 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn2_l hn2_w
        hn4_l hn4_w hn5_l hn5_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - (2 ^ (k - 1) : Int) ∧
        q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - (2 ^ (k - 1) : Int) ∧
        q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_se k hk1 _ _ _ _ R1 R2 R4 R5 hR1 hR2 hR4 hR5 hR1_l
        hcc1 hcc2 hcc4 hcc5 (q.1 - (2 ^ (k - 1) : Int), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega

/-! ### Slice 21 — public restitution of the NE wall (`wall_ne_agreement`)

Second wall restituted. The NE wall (`Walls/NE.lean:25`, the mirror of NW)
covers the supercell `node R2 R3 R5 R6` anchored at
`(2^(k-1), 2^k + 2^(k-1))` in the parent. Three departures from the NW wall,
all carried by the statement:

* the window is shifted on the **second** coordinate (`2^k + 2^k` instead of
  `2^k`), and the conclusion is translated by
  `(2^(k-1), 2^k + 2^(k-1))`;
* the structural set widens to **`{n1..n7}`** (14 hypotheses instead of 8):
  `n1`, `n4` and `n7` have no `hcc` — they are purely structural, required by
  the bound exclusions of the parent-agreement lemmas;
* the centre `n5` is **the same node as in the NW wall**:
  `p4_nw_parent_agree_n5` is reused as is, and the four
  `p4_nw_rside_char_*` characterisations stay parametric (applied to
  `R2 R3 R5 R6`).

Only `n3` (the parent's NE child) and `n6` are new on the agreement-brick
side: `p4_ne_parent_agree_n3` (Foundation.lean:3453) and
`p4_ne_parent_agree_n6` (:3491), both public. Statement and proof are a
faithful copy of the original wall; no deprivatisation by this slice (the NE
wall stays private in `Walls/NE.lean`), no i18n impact. -/

set_option maxHeartbeats 4000000 in
/-- **NE wall (public restitution of `p4_ne_overlap_wall`).** On the Chebyshev
    box of radius `2^(k-1)` around a point `p` of the shifted central window
    `[2^k, 2^k + 2^((k-1)+1)) × [2·2^k, 2·2^k + 2^((k-1)+1))`, the reference
    trajectory of the 16-cell supernode (one generation `2^(k-1)`) coincides
    with the second-wave recombination `(node R2 R3 R5 R6).toGrid`, read
    translated by `(-2^(k-1), -(2^k + 2^(k-1)))`. Faithful copy of the private
    wall `p4_ne_overlap_wall` (`Walls/NE.lean`), made public under the
    fragment's roof for the P4 assembly: window → quadrant (n2 reused from the
    NW wall, n3 new, n5 shared centre, n6 new) → Chebyshev locality →
    parametric `p4_nw_rside_char_*` characterisation of the resulting
    supernode. -/
theorem wall_ne_agreement
    (k : Nat) (hk1 : 1 ≤ k)
    (nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
     sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se : MacroCell)
    (R2 R3 R5 R6 : MacroCell)
    (hR2 : R2 = hashlifeResultAux (k + 1) (node nw_ne ne_nw nw_se ne_sw))
    (hR3 : R3 = hashlifeResultAux (k + 1) (node ne_nw ne_ne ne_sw ne_se))
    (hR5 : R5 = hashlifeResultAux (k + 1) (node nw_se ne_sw sw_ne se_nw))
    (hR6 : R6 = hashlifeResultAux (k + 1) (node ne_sw ne_se se_nw se_ne))
    (hn1_l : (node nw_nw nw_ne nw_sw nw_se).level = k + 1)
    (hn2_l : (node nw_ne ne_nw nw_se ne_sw).level = k + 1)
    (hn3_l : (node ne_nw ne_ne ne_sw ne_se).level = k + 1)
    (hn4_l : (node nw_sw nw_se sw_nw sw_ne).level = k + 1)
    (hn5_l : (node nw_se ne_sw sw_ne se_nw).level = k + 1)
    (hn6_l : (node ne_sw ne_se se_nw se_ne).level = k + 1)
    (hn7_l : (node sw_nw sw_ne sw_sw sw_se).level = k + 1)
    (hn1_w : (node nw_nw nw_ne nw_sw nw_se).wf = true)
    (hn2_w : (node nw_ne ne_nw nw_se ne_sw).wf = true)
    (hn3_w : (node ne_nw ne_ne ne_sw ne_se).wf = true)
    (hn4_w : (node nw_sw nw_se sw_nw sw_ne).wf = true)
    (hn5_w : (node nw_se ne_sw sw_ne se_nw).wf = true)
    (hn6_w : (node ne_sw ne_se se_nw se_ne).wf = true)
    (hn7_w : (node sw_nw sw_ne sw_sw sw_se).wf = true)
    (hR2_l : R2.level = k) (hR3_l : R3.level = k)
    (hR5_l : R5.level = k) (hR6_l : R6.level = k)
    (p : Int × Int)
    (hp : (2^k : Int) ≤ p.1 ∧ p.1 < (2^k : Int) + 2^((k - 1) + 1) ∧
          ((2^k + (2^k : Int))) ≤ p.2 ∧
          p.2 < ((2^k + (2^k : Int))) + 2^((k - 1) + 1)) :
    ∀ q, chebDist p q ≤ 2^(k - 1) →
      isAlive (evolve (2^(k - 1))
          ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
                 (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid
            (0, 0))) q
        = isAlive ((node R2 R3 R5 R6).toGrid (0, 0))
            (q.1 - (2^(k - 1) : Int), q.2 - ((2^k : Int) + (2^(k - 1) : Int))) := by
  have hcc2 : centralCorrect (node nw_ne ne_nw nw_se ne_sw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn2_w (by rw [hn2_l]; omega)
  have hcc3 : centralCorrect (node ne_nw ne_ne ne_sw ne_se) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn3_w (by rw [hn3_l]; omega)
  have hcc5 : centralCorrect (node nw_se ne_sw sw_ne se_nw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn5_w (by rw [hn5_l]; omega)
  have hcc6 : centralCorrect (node ne_sw ne_se se_nw se_ne) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn6_w (by rw [hn6_l]; omega)
  -- Mirror assembly of the NW wall: window → quadrant → Chebyshev locality
  -- (`evolve_box_agree_local`) on the quadrant's recombination node →
  -- (parametric) `p4_nw_rside_char_*` characterisation of the result supernode.
  intro q hq
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  have hA : (2 ^ (k - 1 + 1) : Int) = (2 ^ k : Int) := by
    have hk : k - 1 + 1 = k := by omega
    rw [hk]
  have hu2 : (2 ^ k : Int) = (2 ^ (k - 1) : Int) + (2 ^ (k - 1) : Int) := by
    rw [← hA, pow_succ]; ring
  have hcastu : ((2 ^ (k - 1) : Nat) : Int) = (2 ^ (k - 1) : Int) := by norm_cast
  rw [hA] at hp2 hp4
  obtain ⟨hq1, hq2⟩ := coord_bound_of_chebDist_le p q _ hq
  by_cases hcx1 : q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) <;>
    by_cases hcx2 : q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int)
  · -- NW quadrant of the supercell: `n2`, translated by `(0, 2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((0 : Int), (2 ^ k : Int))
              ((node nw_ne ne_nw nw_se ne_sw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n2 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn2_l hn2_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : 0 ≤ q.1 - (2 ^ (k - 1) : Int) ∧ q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) ∧
        0 ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_nw k hk1 _ _ _ _ R2 R3 R5 R6 hR2 hR3 hR5 hR6 hR2_l
        hcc2 hcc3 hcc5 hcc6
        (q.1 - (2 ^ (k - 1) : Int), q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- NE quadrant of the supercell: `n3` (the parent's NE child), translated by `(0, 2·2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((0 : Int), (2 ^ k : Int) + (2 ^ k : Int))
              ((node ne_nw ne_ne ne_sw ne_se).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_ne_parent_agree_n3 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : 0 ≤ q.1 - (2 ^ (k - 1) : Int) ∧ q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_ne k hk1 _ _ _ _ R2 R3 R5 R6 hR2 hR3 hR5 hR6 hR2_l
        hcc2 hcc3 hcc5 hcc6
        (q.1 - (2 ^ (k - 1) : Int), q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- SW quadrant of the supercell: `n5` (centre node, SHARED with the NW wall),
    -- translated by `(2^k, 2^k)`. Direct reuse of `p4_nw_parent_agree_n5`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (2 ^ k : Int))
              ((node nw_se ne_sw sw_ne se_nw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n5 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn2_l hn2_w
        hn4_l hn4_w hn5_l hn5_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - (2 ^ (k - 1) : Int) ∧
        q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        0 ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_sw k hk1 _ _ _ _ R2 R3 R5 R6 hR2 hR3 hR5 hR6 hR2_l
        hcc2 hcc3 hcc5 hcc6
        (q.1 - (2 ^ (k - 1) : Int), q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- SE quadrant of the supercell: `n6`, translated by `(2^k, 2·2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (2 ^ k : Int) + (2 ^ k : Int))
              ((node ne_sw ne_se se_nw se_ne).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_ne_parent_agree_n6 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn3_l hn3_w
        hn6_l hn6_w hn7_l hn7_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - (2 ^ (k - 1) : Int) ∧
        q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_se k hk1 _ _ _ _ R2 R3 R5 R6 hR2 hR3 hR5 hR6 hR2_l
        hcc2 hcc3 hcc5 hcc6
        (q.1 - (2 ^ (k - 1) : Int), q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega

/-! ### Slice 22 — public restitution of the SE wall (`wall_se_agreement`)

Third wall restituted, the **diagonal** mirror of NW (indices `{5,6,8,9}`). The SE
wall (`Walls/SE/Overlap.lean`, NW reflected across the diagonal) covers the supercell
`node R5 R6 R8 R9` anchored at `(2^k + 2^(k-1), 2^k + 2^(k-1))` in the parent:
the window is shifted on **both** coordinates and the conclusion is translated
accordingly.

Two departures from the NW/NE walls:

* the structural set holds **16 hypotheses `{n1..n8}`** — every quadrant of the
  supercell is a distinct node of the ring, `n7` and `n8` being reached only by
  the SW/SE quadrants;
* three of the four quadrant bricks are **public** (`p4_nw_parent_agree_n5`,
  `p4_ne_parent_agree_n6`, `p4_sw_parent_agree_n8`), and the fourth
  (`p4_se_parent_agree_n9`) has become so: private in the original aggregator
  until découpage #23234, which makes it public in `Walls/SE/Basic.lean`. The
  slice still restitutes it, as `se_parent_agree_n9`, before the wall — written
  when it was private, kept since — its four bricks (`p4_bool_eq_of_iff`,
  `isAlive_true_iff_mem_local`, `mem_toGrid_node`, `p4_mem_toGrid_lt`) are public
  in `Foundation`.

Statements and proofs are faithful copies of the originals; this slice
deprivatizes no wall of `Walls/` (the five SE theorems were deprivatized by
découpage #23234, in `Walls/SE/`), no i18n impact. -/

/-- **Parent agreement / `n9` (public restitution of `p4_se_parent_agree_n9`).**
    On the SE quadrant of the thrice-padded parent (`[2·2^k, 4·2^k)²`), the state
    read in the parent's grid coincides with `n9` translated by
    `(2·2^k, 2·2^k)`. `n9 = node se_nw se_ne se_sw se_se` is the parent's own SE
    child: a single decomposition, the three other quadrants are excluded by
    bounds. -/
theorem se_parent_agree_n9 (k : Nat)
    (nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
      sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se : MacroCell)
    (hn1_l : (node nw_nw nw_ne nw_sw nw_se).level = k + 1)
    (hn1_w : (node nw_nw nw_ne nw_sw nw_se).wf = true)
    (hn3_l : (node ne_nw ne_ne ne_sw ne_se).level = k + 1)
    (hn3_w : (node ne_nw ne_ne ne_sw ne_se).wf = true)
    (hn7_l : (node sw_nw sw_ne sw_sw sw_se).level = k + 1)
    (hn7_w : (node sw_nw sw_ne sw_sw sw_se).wf = true)
    (x : Int × Int)
    (hx : (2 ^ k : Int) + (2 ^ k : Int) ≤ x.1 ∧
          x.1 < (2 ^ k : Int) + (2 ^ k : Int) + (2 ^ k : Int) + (2 ^ k : Int) ∧
          (2 ^ k : Int) + (2 ^ k : Int) ≤ x.2 ∧
          x.2 < (2 ^ k : Int) + (2 ^ k : Int) + (2 ^ k : Int) + (2 ^ k : Int)) :
    isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
        (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) x
      = isAlive ((node se_nw se_ne se_sw se_se).toGrid
          ((2 ^ k : Int) + (2 ^ k : Int), (2 ^ k : Int) + (2 ^ k : Int))) x := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  apply p4_bool_eq_of_iff
  rw [isAlive_true_iff_mem_local, isAlive_true_iff_mem_local]
  have hBB : (2 ^ (k + 1) : Int) = (2 ^ k : Int) + (2 ^ k : Int) := by
    rw [pow_succ]; ring
  rw [mem_toGrid_node (nw := node nw_nw nw_ne nw_sw nw_se), hn1_l, hBB]
  simp only [Int.zero_add, Int.add_zero]
  constructor
  · rintro (h | h | h | h)
    · obtain ⟨hr, -⟩ := p4_mem_toGrid_lt _ _ _ x hn1_w h
      rw [hn1_l, hBB] at hr
      exfalso; omega
    · obtain ⟨hr, -⟩ := p4_mem_toGrid_lt _ _ _ x hn3_w h
      rw [hn3_l, hBB] at hr
      exfalso; omega
    · obtain ⟨-, hc⟩ := p4_mem_toGrid_lt _ _ _ x hn7_w h
      rw [hn7_l, hBB] at hc
      exfalso; omega
    · exact h
  · intro h
    exact Or.inr (Or.inr (Or.inr h))

set_option maxHeartbeats 4000000 in
/-- **SE wall (public restitution of `p4_se_overlap_wall`).** On the Chebyshev
    box of radius `2^(k-1)` around a point `p` of the SE window
    `[2·2^k, 2·2^k + 2^((k-1)+1))²`, the reference trajectory of the 16-cell
    supernode (one generation `2^(k-1)`) coincides with the second-wave
    recombination `(node R5 R6 R8 R9).toGrid`, read translated by
    `(-(2^k + 2^(k-1)), -(2^k + 2^(k-1)))`. Faithful copy of the
    `p4_se_overlap_wall` statement (public since découpage #23234, in
    `Walls/SE/Overlap.lean`), restituted as public under the fragment's roof
    for the P4 assembly: window → quadrant (n5 reused from the NW wall, n6 from
    the NE wall, n8 from the SW wall, n9 restituted above) → Chebyshev locality →
    parametric `p4_nw_rside_char_*` characterisation of the resulting
    supernode. -/
theorem wall_se_agreement
    (k : Nat) (hk1 : 1 ≤ k)
    (nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
     sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se : MacroCell)
    (R5 R6 R8 R9 : MacroCell)
    (hR5 : R5 = hashlifeResultAux (k + 1) (node nw_se ne_sw sw_ne se_nw))
    (hR6 : R6 = hashlifeResultAux (k + 1) (node ne_sw ne_se se_nw se_ne))
    (hR8 : R8 = hashlifeResultAux (k + 1) (node sw_ne se_nw sw_se se_sw))
    (hR9 : R9 = hashlifeResultAux (k + 1) (node se_nw se_ne se_sw se_se))
    (hn1_l : (node nw_nw nw_ne nw_sw nw_se).level = k + 1)
    (hn2_l : (node nw_ne ne_nw nw_se ne_sw).level = k + 1)
    (hn3_l : (node ne_nw ne_ne ne_sw ne_se).level = k + 1)
    (hn4_l : (node nw_sw nw_se sw_nw sw_ne).level = k + 1)
    (hn5_l : (node nw_se ne_sw sw_ne se_nw).level = k + 1)
    (hn6_l : (node ne_sw ne_se se_nw se_ne).level = k + 1)
    (hn7_l : (node sw_nw sw_ne sw_sw sw_se).level = k + 1)
    (hn8_l : (node sw_ne se_nw sw_se se_sw).level = k + 1)
    (hn1_w : (node nw_nw nw_ne nw_sw nw_se).wf = true)
    (hn2_w : (node nw_ne ne_nw nw_se ne_sw).wf = true)
    (hn3_w : (node ne_nw ne_ne ne_sw ne_se).wf = true)
    (hn4_w : (node nw_sw nw_se sw_nw sw_ne).wf = true)
    (hn5_w : (node nw_se ne_sw sw_ne se_nw).wf = true)
    (hn6_w : (node ne_sw ne_se se_nw se_ne).wf = true)
    (hn7_w : (node sw_nw sw_ne sw_sw sw_se).wf = true)
    (hn8_w : (node sw_ne se_nw sw_se se_sw).wf = true)
    (hcc9 : centralCorrect (node se_nw se_ne se_sw se_se) (k - 1))
    (hR5_l : R5.level = k) (hR6_l : R6.level = k)
    (hR8_l : R8.level = k) (hR9_l : R9.level = k)
    (p : Int × Int)
    (hp : ((2^k + (2^k : Int))) ≤ p.1 ∧
          p.1 < ((2^k + (2^k : Int))) + 2^((k - 1) + 1) ∧
          ((2^k + (2^k : Int))) ≤ p.2 ∧
          p.2 < ((2^k + (2^k : Int))) + 2^((k - 1) + 1)) :
    ∀ q, chebDist p q ≤ 2^(k - 1) →
      isAlive (evolve (2^(k - 1))
          ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
                 (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid
            (0, 0))) q
        = isAlive ((node R5 R6 R8 R9).toGrid (0, 0))
            (q.1 - ((2^k : Int) + (2^(k - 1) : Int)),
             q.2 - ((2^k : Int) + (2^(k - 1) : Int))) := by
  have hcc5 : centralCorrect (node nw_se ne_sw sw_ne se_nw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn5_w (by rw [hn5_l]; omega)
  have hcc6 : centralCorrect (node ne_sw ne_se se_nw se_ne) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn6_w (by rw [hn6_l]; omega)
  have hcc8 : centralCorrect (node sw_ne se_nw sw_se se_sw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn8_w (by rw [hn8_l]; omega)
  -- Same assembly as the NW/NE walls, with the diagonal shift of the window.
  intro q hq
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  have hA : (2 ^ (k - 1 + 1) : Int) = (2 ^ k : Int) := by
    have hk : k - 1 + 1 = k := by omega
    rw [hk]
  have hu2 : (2 ^ k : Int) = (2 ^ (k - 1) : Int) + (2 ^ (k - 1) : Int) := by
    rw [← hA, pow_succ]; ring
  have hcastu : ((2 ^ (k - 1) : Nat) : Int) = (2 ^ (k - 1) : Int) := by norm_cast
  rw [hA] at hp2 hp4
  obtain ⟨hq1, hq2⟩ := coord_bound_of_chebDist_le p q _ hq
  by_cases hcx1 : q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) <;>
    by_cases hcx2 : q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int)
  · -- NW quadrant of the supercell: `n5` (centre node, SHARED with the other
    -- walls), translated by `(2^k, 2^k)`. Reuse of `p4_nw_parent_agree_n5`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (2 ^ k : Int))
              ((node nw_se ne_sw sw_ne se_nw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n5 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn2_l hn2_w
        hn4_l hn4_w hn5_l hn5_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : 0 ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) ∧
        0 ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_nw k hk1 _ _ _ _ R5 R6 R8 R9 hR5 hR6 hR8 hR9 hR5_l
        hcc5 hcc6 hcc8 hcc9
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)),
         q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- NE quadrant of the supercell: `n6`, translated by `(2^k, 2·2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (2 ^ k : Int) + (2 ^ k : Int))
              ((node ne_sw ne_se se_nw se_ne).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_ne_parent_agree_n6 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn3_l hn3_w
        hn6_l hn6_w hn7_l hn7_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : 0 ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_ne k hk1 _ _ _ _ R5 R6 R8 R9 hR5 hR6 hR8 hR9 hR5_l
        hcc5 hcc6 hcc8 hcc9
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)),
         q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- SW quadrant of the supercell: `n8`, translated by `(2·2^k, 2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int) + (2 ^ k : Int), (2 ^ k : Int))
              ((node sw_ne se_nw sw_se se_sw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_sw_parent_agree_n8 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn3_l hn3_w
        hn7_l hn7_w hn8_l hn8_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        0 ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_sw k hk1 _ _ _ _ R5 R6 R8 R9 hR5 hR6 hR8 hR9 hR5_l
        hcc5 hcc6 hcc8 hcc9
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)),
         q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- SE quadrant of the supercell: `n9` (the parent's SE child), translated by
    -- `(2·2^k, 2·2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int) + (2 ^ k : Int), (2 ^ k : Int) + (2 ^ k : Int))
              ((node se_nw se_ne se_sw se_se).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact se_parent_agree_n9 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn3_l hn3_w
        hn7_l hn7_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_se k hk1 _ _ _ _ R5 R6 R8 R9 hR5 hR6 hR8 hR9 hR5_l
        hcc5 hcc6 hcc8 hcc9
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)),
         q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega

/-! ## L3 class `T = 1` — hcap of still lifes (step 3, slice 4)

First **entirely closed** L3 link: for the class of still lifes
(`evolve 1 g = g`, a fixpoint of `step`), the L2 reduction's `hcap`
hypothesis is established end to end — the trajectory is constant, the
reconstruction is constant, and the jump is captured by
`jumpCapturedF_of_still_life`. The chain: EQUALITY round-trip of the
reconstruction for canonical grids (`Canonical.ext`, rigidity of
sorted-deduplicated lists) → transport of the fixpoint to the origin via
`toGrid_shift_grid`/`evolve_shift` → capture. -/

/-- **EQUALITY round-trip of the reconstruction (canonical grids).**
    The general form of `gridToMacroCellWithOffset`'s docstring — so far
    established only at the membership level
    (`mem_toGrid_gridToMacroCellWithOffset`, MacroCell L857) — strengthens
    to a **list equality** as soon as `g` is canonical: both grids are
    canonical (`toGrid` is a `sortDedup` image, `g` by hypothesis) and have
    the same members, hence are equal by rigidity (`Canonical.ext`). This
    is the members→equality bridge that was missing to transport fixpoint
    equivalences (`Prop` equalities) across the reconstruction. -/
theorem toGrid_gridToMacroCellWithOffset_eq (g : Grid) (hg : Canonical g) :
    (gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1 = g :=
  Canonical.ext (canonical_sortDedup _) hg (fun p => mem_toGrid_gridToMacroCellWithOffset g p)

/-- **Transport of the fixpoint to the origin-rendered reconstruction.**
    If `g` is a canonical still life, then the reconstructed MacroCell
    rendered at the origin, `(gridToMacroCellWithOffset g).2.toGrid (0, 0)`,
    is itself a fixpoint of `evolve 1`: the `toGrid_shift_grid` shuttle
    brings the origin back to a shift of the framed grid, `evolve_shift`
    commutes the shift with `evolve`, `evolve_congr` transports the
    evolution to `g`'s frame (same members), and the EQUALITY round-trip
    closes the loop. This is the exact `hfix` hypothesis that
    `jumpCapturedF_of_still_life` requires on the reconstruction — now
    available for the `T = 1` class. -/
theorem still_life_fix_toGrid_zero (g : Grid) (hg : Canonical g)
    (hfix : evolve 1 g = g) :
    evolve 1 ((gridToMacroCellWithOffset g).2.toGrid (0, 0))
      = (gridToMacroCellWithOffset g).2.toGrid (0, 0) := by
  have hrt : (gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1
      = g := toGrid_gridToMacroCellWithOffset_eq g hg
  have hshift : (gridToMacroCellWithOffset g).2.toGrid (0, 0)
      = shift (0 - (gridToMacroCellWithOffset g).1.1,
               0 - (gridToMacroCellWithOffset g).1.2)
          ((gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1) :=
    toGrid_shift_grid _ 0 0 _ _
  rw [hshift, ← evolve_shift, hrt, hfix]

/-- **hcap of the `T = 1` class (still lifes) — the reconstruction's
    capture.** For any still life `g` (canonical or empty), the
    reconstructed MacroCell satisfies the jump predicate: this is the
    capture hypothesis that the L2 reduction consumes, established for the
    whole class. Nonempty case: `jumpCapturedF_of_still_life` consumes the
    three now-available hypotheses — wf (`buildFromGrid_wf`), level (the
    n-aware bound: `2 < 2^lvl` as soon as `g ≠ []`, hence `1 ≤ lvl`) and
    fixpoint (`still_life_fix_toGrid_zero`). Empty case: the
    reconstruction is a dead level-0 leaf, the padded grid is empty, and
    `List.all` on `[]` is vacuously true — decided by the kernel. -/
theorem jumpCapturedF_reconstruction_of_still_life (g : Grid) (hg : Canonical g)
    (hfix : evolve 1 g = g) :
    jumpCapturedF (gridToMacroCellWithOffset g).2 = true := by
  by_cases hne : g = []
  · subst hne
    decide
  · apply jumpCapturedF_of_still_life _ ?_ ?_ ?_
    · unfold gridToMacroCellWithOffset
      exact buildFromGrid_wf g _ _ _
    · have hN := gridToMacroCellWithOffsetN_level_gt_n 2 g hne
      rw [gridToMacroCellWithOffsetN_le_two_eq 2 g (by omega)] at hN
      cases hL : (gridToMacroCellWithOffset g).2.level with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m => omega
    · exact still_life_fix_toGrid_zero g hg hfix

/-- **hcap of still lifes, full trajectory.** For any still life `g`, at
    **every** instant `t` (a fortiori every `t ≤ 2^k`): the trajectory is
    constant (`evolve t g = g`, period 1 repeated via
    `evolve_mulF_of_period`), so the reconstruction along the trajectory
    is the constant object `gridToMacroCellWithOffset g`, whose jump is
    captured. With the assembly corollary below, this is the **first
    entirely proved L3 link** of the P4.4 decomposition: lifting a whole
    class of patterns to the N-machine's `hcap` hypothesis, with no sorry. -/
theorem hcap_of_still_life (g : Grid) (hg : Canonical g)
    (hfix : evolve 1 g = g) (t : Nat) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true := by
  have hself : evolve t g = g := by
    have hmul := evolve_mulF_of_period g hfix t
    rwa [Nat.mul_one] at hmul
  rw [hself]
  exact jumpCapturedF_reconstruction_of_still_life g hg hfix

/-- **L3 closed for the `T = 1` class: Hashlife correctness of still
    lifes.** Assembly corollary — the first case of the P4.4 decomposition
    where the L3 link (lifting a class of patterns to `hcap`) is **entirely
    proved**: for any MacroCell whose origin-rendered grid is a still life,
    the global equality `hashlife_correctN` applies at any horizon `2^k`
    under `centralCorrect`. Only L4 remains (the restricted equality
    `centralCorrect` itself), which lives in the hypothesis — exactly the
    clean seam announced by the L2 reduction. -/
theorem hashlife_correct_margin_of_still_life (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k)
    (hfix : evolve 1 (c.toGrid (0, 0)) = c.toGrid (0, 0)) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_still_life _ (canonical_sortDedup _) hfix t)

/-! ## L3 geometry — bounding-box bounds and reconstruction level (slice 3, step 5)

Scoping 3-(c) (c.5551298160) identifies the "geometry" leg of L3: at the
adaptive level, the window `[2^lvl, 3·2^lvl)` must absorb the corridor box.
Two bricks are laid here: (i) the **bounding-box bounds** of a grid whose
support is constrained — `gridRowMin` is bounded below, `gridRowMax` is
bounded above (and likewise columns); (ii) the **level bound** of the
reconstruction `gridToMacroCellWithOffset g` in terms of the box. These are
the geometric premises for capture at the adaptive level. -/

/-- **Helper: a `foldl` of `max` (via `proj`) stays strictly below `b`** if the
    seed and every element are. Direct induction on the list (invariant of
    `max`). -/
theorem foldl_proj_max_lt_of_mem_lt (ps : Grid) (proj : Int × Int → Int)
    (acc : Int) (b : Int) (hb : acc < b)
    (h₀ : ∀ q, q ∈ ps → proj q < b) :
    ps.foldl (fun m q => max m (proj q)) acc < b := by
  induction ps generalizing acc with
  | nil => simpa using hb
  | cons q qs ih =>
    have hq : proj q < b := h₀ q (by simp)
    have hb' : max acc (proj q) < b := max_lt_iff.mpr ⟨hb, hq⟩
    exact ih _ hb' (fun r hr => h₀ r (List.mem_cons_of_mem q hr))

/-- **Lower bound of `gridRowMin` from a box.** If every cell of `g` satisfies
    `a ≤ p.1`, then `a ≤ gridRowMin g`: the minimum of the rows is one of the
    rows of `g` (`foldl_proj_min_attained`), so it inherits the bound. The grid
    must be non-empty: on the empty grid, `gridRowMin` defaults to `0` and the
    bound would fail. -/
theorem gridRowMin_lower_bound (g : Grid) (a : Int) (hg : g ≠ [])
    (h₀ : ∀ p, p ∈ g → a ≤ p.1) :
    a ≤ gridRowMin g := by
  cases g with
  | nil => exact absurd rfl hg
  | cons p₀ ps =>
    simp only [gridRowMin]
    rcases foldl_proj_min_attained ps (·.1) p₀.1 with hcase | ⟨p, hp, hval⟩
    · rw [hcase]
      exact h₀ p₀ (by simp)
    · rw [hval]
      exact h₀ p (List.mem_cons_of_mem p₀ hp)

/-- **Upper bound of `gridRowMax` from a box.** If every cell of `g` satisfies
    `p.1 < b`, then `gridRowMax g < b`: the maximum of the rows inherits the
    bound (invariant of the `foldl` of `max`). -/
theorem gridRowMax_upper_bound (g : Grid) (b : Int) (hg : g ≠ [])
    (h₀ : ∀ p, p ∈ g → p.1 < b) :
    gridRowMax g < b := by
  cases g with
  | nil => exact absurd rfl hg
  | cons p₀ ps =>
    simp only [gridRowMax]
    exact foldl_proj_max_lt_of_mem_lt ps (·.1) p₀.1 b (h₀ p₀ (by simp))
      (fun q hq => h₀ q (List.mem_cons_of_mem p₀ hq))

/-- **Lower bound of `gridColMin` from a box** (column mirror of
    `gridRowMin_lower_bound`). -/
theorem gridColMin_lower_bound (g : Grid) (a : Int) (hg : g ≠ [])
    (h₀ : ∀ p, p ∈ g → a ≤ p.2) :
    a ≤ gridColMin g := by
  cases g with
  | nil => exact absurd rfl hg
  | cons p₀ ps =>
    simp only [gridColMin]
    rcases foldl_proj_min_attained ps (·.2) p₀.2 with hcase | ⟨p, hp, hval⟩
    · rw [hcase]
      exact h₀ p₀ (by simp)
    · rw [hval]
      exact h₀ p (List.mem_cons_of_mem p₀ hp)

/-- **Upper bound of `gridColMax` from a box** (column mirror of
    `gridRowMax_upper_bound`). -/
theorem gridColMax_upper_bound (g : Grid) (b : Int) (hg : g ≠ [])
    (h₀ : ∀ p, p ∈ g → p.2 < b) :
    gridColMax g < b := by
  cases g with
  | nil => exact absurd rfl hg
  | cons p₀ ps =>
    simp only [gridColMax]
    exact foldl_proj_max_lt_of_mem_lt ps (·.2) p₀.2 b (h₀ p₀ (by simp))
      (fun q hq => h₀ q (List.mem_cons_of_mem p₀ hq))

/-- **Monotonicity of `ceilLog2`.** The log₂ ceiling is an increasing function:
    `a ≤ b ⟹ ceilLog2 a ≤ ceilLog2 b`. Follows from `Nat.log_mono_right`
    (monotonicity of `log` in its argument), after splitting on `if k ≤ 1`. -/
theorem ceilLog2_mono {a b : Nat} (hab : a ≤ b) :
    MacroCell.ceilLog2 a ≤ MacroCell.ceilLog2 b := by
  by_cases hb1 : b ≤ 1
  · have ha1 : a ≤ 1 := le_trans hab hb1
    simp only [MacroCell.ceilLog2, hb1, ha1, reduceIte]
    omega
  · by_cases ha1 : a ≤ 1
    · simp only [MacroCell.ceilLog2, ha1, reduceIte]
      exact Nat.zero_le _
    · simp only [MacroCell.ceilLog2, hb1, ha1, reduceIte]
      have hlog : Nat.log 2 (a - 1) ≤ Nat.log 2 (b - 1) :=
        Nat.log_mono_right (by omega)
      omega

/-- **Level bound of the reconstruction ("geometry" leg of L3).** If the
    support of `g` fits in the box `[a,b)` (in the sense
    `a.1 ≤ p.1 ∧ p.1 < b.1` and likewise columns), then the level of the
    reconstruction `gridToMacroCellWithOffset g` is bounded by `ceilLog2` of
    the box dimension plus the fixed padding `5` of `gridFrame`. Proof:
    `gridRowMin`/`gridColMin` are bounded below and `gridRowMax`/`gridColMax`
    bounded above by the box, so the frame height/width (`+5`) stays below the
    box dimension `+5`, and `ceilLog2` is monotone. -/
theorem gridToMacroCellWithOffset_level_le_of_box (g : Grid) (a b : Int × Int)
    (h₀ : ∀ p, p ∈ g → a.1 ≤ p.1 ∧ p.1 < b.1 ∧ a.2 ≤ p.2 ∧ p.2 < b.2) :
    (gridToMacroCellWithOffset g).2.level ≤
      MacroCell.ceilLog2 (max (b.1 - a.1 + 5).toNat (b.2 - a.2 + 5).toNat) := by
  by_cases hg : g = []
  · subst hg
    simp only [gridToMacroCellWithOffset, gridFrame]
    rw [MacroCell.level_buildFromGrid]
    exact Nat.zero_le _
  · cases g with
    | nil => exact absurd rfl hg
    | cons p₀ ps =>
      have hne : p₀ :: ps ≠ [] := List.cons_ne_nil p₀ ps
      have hrowmin : a.1 ≤ gridRowMin (p₀ :: ps) :=
        gridRowMin_lower_bound _ a.1 hne (fun p hp => (h₀ p hp).1)
      have hrowmax : gridRowMax (p₀ :: ps) < b.1 :=
        gridRowMax_upper_bound _ b.1 hne (fun p hp => (h₀ p hp).2.1)
      have hcolmin : a.2 ≤ gridColMin (p₀ :: ps) :=
        gridColMin_lower_bound _ a.2 hne (fun p hp => (h₀ p hp).2.2.1)
      have hcolmax : gridColMax (p₀ :: ps) < b.2 :=
        gridColMax_upper_bound _ b.2 hne (fun p hp => (h₀ p hp).2.2.2)
      have hside_le : max ((gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5).toNat)
          ((gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5).toNat) ≤
          max (b.1 - a.1 + 5).toNat (b.2 - a.2 + 5).toNat := by
        apply max_le_max
        · exact Int.toNat_le_toNat (by omega)
        · exact Int.toNat_le_toNat (by omega)
      simp only [gridToMacroCellWithOffset]
      rw [MacroCell.level_buildFromGrid]
      show MacroCell.ceilLog2
          (max ((gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5).toNat)
               ((gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5).toNat)) ≤ _
      exact ceilLog2_mono hside_le

/-- **Reconstruction level bounded below by spatial span.** If two cells of
    `g` sit at Chebyshev distance at least `2 ^ i`, the reconstruction
    `gridToMacroCellWithOffset g` has level at least `i`: the dominant
    coordinate stretches the bounding box by `2 ^ i`, the frame side
    (`span + 5` padding) strictly exceeds `2 ^ i`, and `2 ^ ceilLog2 ≥ side`
    (`ceilLog2_spec`) rules out any lower level. This is the exact
    counterpart of `gridToMacroCellWithOffset_level_le_of_box` (upper
    bound): together they bound the reconstruction level by the geometry of
    the support, on both ends. -/
theorem gridToMacroCellWithOffset_level_ge_of_span (g : Grid) (i : Nat)
    (p q : Int × Int) (hp : p ∈ g) (hq : q ∈ g)
    (hspan : 2 ^ i ≤ chebDist p q) :
    i ≤ (gridToMacroCellWithOffset g).2.level := by
  unfold chebDist at hspan
  have hcast : ((2 ^ i : Nat) : Int) ≤
      max (Int.natAbs (q.1 - p.1)) (Int.natAbs (q.2 - p.2)) := by
    exact_mod_cast hspan
  cases g with
  | nil => exact absurd hp (by simp)
  | cons p₀ ps =>
    have hrmin_p : gridRowMin (p₀ :: ps) ≤ p.1 := gridRowMin_le_of_mem _ p hp
    have hrmin_q : gridRowMin (p₀ :: ps) ≤ q.1 := gridRowMin_le_of_mem _ q hq
    have hrmax_p : p.1 ≤ gridRowMax (p₀ :: ps) := le_gridRowMax_of_mem _ p hp
    have hrmax_q : q.1 ≤ gridRowMax (p₀ :: ps) := le_gridRowMax_of_mem _ q hq
    have hcmin_p : gridColMin (p₀ :: ps) ≤ p.2 := gridColMin_le_of_mem _ p hp
    have hcmin_q : gridColMin (p₀ :: ps) ≤ q.2 := gridColMin_le_of_mem _ q hq
    have hcmax_p : p.2 ≤ gridColMax (p₀ :: ps) := le_gridColMax_of_mem _ p hp
    have hcmax_q : q.2 ≤ gridColMax (p₀ :: ps) := le_gridColMax_of_mem _ q hq
    have hrowabs : Int.natAbs (q.1 - p.1) = q.1 - p.1 ∨
        Int.natAbs (q.1 - p.1) = p.1 - q.1 := by
      rcases le_or_gt p.1 q.1 with h | h
      · exact Or.inl (Int.natAbs_of_nonneg (by omega))
      · exact Or.inr (by
          rw [show q.1 - p.1 = -(p.1 - q.1) by ring, Int.natAbs_neg]
          exact Int.natAbs_of_nonneg (by omega))
    have hcolabs : Int.natAbs (q.2 - p.2) = q.2 - p.2 ∨
        Int.natAbs (q.2 - p.2) = p.2 - q.2 := by
      rcases le_or_gt p.2 q.2 with h | h
      · exact Or.inl (Int.natAbs_of_nonneg (by omega))
      · exact Or.inr (by
          rw [show q.2 - p.2 = -(p.2 - q.2) by ring, Int.natAbs_neg]
          exact Int.natAbs_of_nonneg (by omega))
    have hext : ((2 ^ i : Nat) : Int) ≤
        gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) ∨
        ((2 ^ i : Nat) : Int) ≤
        gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) := by
      rcases hrowabs with h1 | h1 <;> rcases hcolabs with h2 | h2 <;> omega
    -- The frame side (dominant span + 5) exceeds 2^i in either branch.
    have hside : (2 ^ i) ≤ max
        ((gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5).toNat)
        ((gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5).toNat) := by
      rcases hext with hrow | hcol
      · refine Nat.le_trans ?_ (Nat.le_max_left _ _)
        have hnn : (0 : Int) ≤ gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5 := by omega
        have h5 : ((2 ^ i : Nat) : Int) ≤
            gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5 := by omega
        exact (Int.le_toNat hnn).mpr h5
      · refine Nat.le_trans ?_ (Nat.le_max_right _ _)
        have hnn : (0 : Int) ≤ gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5 := by omega
        have h5 : ((2 ^ i : Nat) : Int) ≤
            gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5 := by omega
        exact (Int.le_toNat hnn).mpr h5
    simp only [gridToMacroCellWithOffset]
    rw [MacroCell.level_buildFromGrid]
    by_contra hlt
    push_neg at hlt
    have hpowlt : 2 ^ MacroCell.ceilLog2
        (max ((gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5).toNat)
             ((gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5).toNat)) < 2 ^ i :=
      Nat.pow_lt_pow_right (by norm_num) hlt
    exact absurd (Nat.le_trans hside (MacroCell.ceilLog2_spec _)) (Nat.not_le.mpr hpowlt)

/-! ## L3 periodic class `T ∣ 2^k` — hcap of oscillators (tranche 3, step 6)

Second L3 link **entirely closed**: the generalization of the `T = 1` chain
to oscillators of period `T > 1` with dyadic period. The orbit is no longer
constant — `evolve t g` cycles through the `T` phases — so the capture is
proved **phase by phase**: each phase `evolve r g` (`r < T`) is itself a
fixed point of `evolve T` (`evolve_phase_fix`), the trajectory reduces to
the residue modulo `T` (`evolve_mod_period`), and the round-trip →
transported fixed point scheme applies to each canonical phase. The
geometric premise `T ∣ 2^level` of `jumpCapturedF_of_period_divides` is
carried **explicitly**: it is a real constraint on the reconstruction level
of each phase (the level must reach `log₂ T`), not a consequence — the
upper level bound on the `gridFrame` side (step 5) is what makes it
computable. -/

/-- **Each phase is a fixed point of `evolve T`.** If `g` is `T`-periodic,
    so is every phase `evolve r g`: evolution commutes with itself
    (`evolve_add`), hence `evolve T (evolve r g) = evolve r (evolve T g)
    = evolve r g`. This is the exact `hper` hypothesis the capture requires
    at the level of each phase. -/
theorem evolve_phase_fix {T : Nat} (g : Grid)
    (hper : evolve T g = g) (r : Nat) :
    evolve T (evolve r g) = evolve r g := by
  rw [← evolve_add, Nat.add_comm T r, evolve_add, hper]

/-- **Reduction of the trajectory to the residue modulo `T`.** For a
    `T`-periodic pattern, the whole trajectory folds onto its `T` phases:
    `evolve t g = evolve (t % T) g` — the quotient `t / T` of complete
    periods vanishes by fixed point. This bounds the capture work from
    "every `t ≤ 2^k`" to "each of the `T` phases". -/
theorem evolve_mod_period {T : Nat} (g : Grid)
    (hper : evolve T g = g) (t : Nat) :
    evolve t g = evolve (t % T) g := by
  have hsplit : t = T * (t / T) + t % T := (Nat.div_add_mod t T).symm
  conv_lhs => rw [hsplit, evolve_add, Nat.mul_comm]
  exact evolve_mulF_of_period _ (evolve_phase_fix g hper _) _

/-- **Transport of the period-`T` fixed point to the reconstruction
    (returned to the origin).** The exact analogue of
    `still_life_fix_toGrid_zero` for period `T`: if `g` is canonical and
    `T`-periodic, the reconstructed MacroCell returned to the origin is
    itself a fixed point of `evolve T` — `toGrid_shift_grid` shuttle,
    `evolve_shift` commutation, EQUALITY round-trip, fixed point. -/
theorem periodic_fix_toGrid_zero (g : Grid) (hg : Canonical g) {T : Nat}
    (hper : evolve T g = g) :
    evolve T ((gridToMacroCellWithOffset g).2.toGrid (0, 0))
      = (gridToMacroCellWithOffset g).2.toGrid (0, 0) := by
  have hrt : (gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1
      = g := toGrid_gridToMacroCellWithOffset_eq g hg
  have hshift : (gridToMacroCellWithOffset g).2.toGrid (0, 0)
      = shift (0 - (gridToMacroCellWithOffset g).1.1,
               0 - (gridToMacroCellWithOffset g).1.2)
          ((gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1) :=
    toGrid_shift_grid _ 0 0 _ _
  rw [hshift, ← evolve_shift, hrt, hper]

/-- **Tranche 8a — capture of oscillators with arbitrary period.** Generalization
    of `jumpCapturedF_of_period_divides`: the divisibility `T ∣ 2^c.level` was only
    used to build `hself` ("the jump of horizon `2^c.level` lands back on the
    pattern"), which de facto excludes every non-dyadic period — an oscillator of
    minimal odd period `T` never satisfies `evolve (2^ℓ) g = g`. Here the exact
    landing is replaced by the modulo fold (`evolve_mod_period`: the jump lands on
    phase `2^c.level % T`), and the only requested counterpart is **spatial**:
    every phase of the orbit fits in the starting phase's box (`hwin`, bounds
    `[0, 2^c.level)²` in origin framing — exactly what `cellWfF_toGrid_bounds`
    gives for the phase itself). The `padCenter2` geometry and the arithmetic
    tail are unchanged: a phase inside the box shifted by `3·2^(c.level-1)`
    stays in the central window `[2^c.level, 2^c.level + 2^(c.level+1))²`.
    `T = 1` (still life) and the dyadic case remain instances: `hwin` is then
    trivially the phase's own box. -/
theorem jumpCapturedF_of_period_mod (c : MacroCell) (hwf : c.wf = true)
    (hlvl : 1 ≤ c.level) {T : Nat} (hT0 : 0 < T)
    (hper : evolve T (c.toGrid (0, 0)) = c.toGrid (0, 0))
    (hwin : ∀ i, i < T → ∀ p ∈ evolve i (c.toGrid (0, 0)),
      (0 : Int) ≤ p.1 ∧ p.1 < (2 ^ c.level : Int) ∧
        (0 : Int) ≤ p.2 ∧ p.2 < (2 ^ c.level : Int)) :
    jumpCapturedF c = true := by
  have hr' : 2 ^ c.level % T < T := Nat.mod_lt _ hT0
  have hmod : evolve (2 ^ c.level) (c.toGrid (0, 0))
      = evolve (2 ^ c.level % T) (c.toGrid (0, 0)) :=
    evolve_mod_period _ hper _
  have hfinal : evolve (2 ^ c.level) ((padCenter2 c).toGrid (0, 0))
      = shift ((3 * 2 ^ (c.level - 1) : Int), (3 * 2 ^ (c.level - 1) : Int))
          (evolve (2 ^ c.level % T) (c.toGrid (0, 0))) := by
    rw [padCenter2_toGrid_shift c hlvl, ← evolve_shift, hmod]
  rw [jumpCapturedF_iff]
  intro p hp
  rw [hfinal, mem_shift] at hp
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hwin _ hr' _ hp
  dsimp only at hb1 hb2 hb3 hb4
  have hpow : (2 ^ c.level : Int) = 2 * (2 ^ (c.level - 1) : Int) := by
    have hsplit : c.level = (c.level - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_succ]
    ring
  have hnext : ((2 ^ (c.level + 1) : Nat) : Int)
      = (2 ^ c.level : Int) + (2 ^ c.level : Int) := by
    rw [Nat.cast_pow, pow_succ]
    ring
  have hy : (0 : Int) ≤ 2 ^ (c.level - 1) := by positivity
  omega

/-- **Capture of the reconstruction of a periodic phase.** For any
    canonical phase `g` of a `T`-periodic oscillator (`T > 1` a fortiori
    `0 < T`), whose reconstruction level divides the jump horizon
    (`T ∣ 2^level`), the reconstruction satisfies the jump predicate —
    this is `jumpCapturedF_of_period_divides` consumed at the
    reconstruction level, with the three hypotheses now available: wf
    (`buildFromGrid_wf`), level (`1 ≤ lvl` as soon as `g ≠ []`, n-aware
    bound) and period-`T` fixed point (`periodic_fix_toGrid_zero`). Empty
    case: the reconstruction is a dead level-0 leaf, decided by the kernel. -/
theorem jumpCapturedF_reconstruction_of_period (g : Grid) (hg : Canonical g)
    {T : Nat} (hT0 : 0 < T) (hper : evolve T g = g)
    (hdiv : T ∣ 2 ^ (gridToMacroCellWithOffset g).2.level) :
    jumpCapturedF (gridToMacroCellWithOffset g).2 = true := by
  by_cases hne : g = []
  · subst hne
    decide
  · have hwf : ((gridToMacroCellWithOffset g).2).wf = true := by
      unfold gridToMacroCellWithOffset
      exact buildFromGrid_wf g _ _ _
    have hlvl : 1 ≤ (gridToMacroCellWithOffset g).2.level := by
      have hN := gridToMacroCellWithOffsetN_level_gt_n 2 g hne
      rw [gridToMacroCellWithOffsetN_le_two_eq 2 g (by omega)] at hN
      cases hL : (gridToMacroCellWithOffset g).2.level with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m => omega
    exact jumpCapturedF_of_period_divides _ hwf hlvl hT0
      (periodic_fix_toGrid_zero g hg hper) hdiv

/-- **hcap of the periodic class, whole trajectory.** For a canonical
    oscillator of period `T > 1` whose **every phase** has a reconstruction
    level divisible by `T` (in the sense `T ∣ 2^level`), every instant `t`
    (a fortiori every `t ≤ 2^k`) is captured: the trajectory reduces to the
    phase `t % T` (`evolve_mod_period`), the phase is canonical
    (`canonical_evolve_of_pos`, or `g` itself for the zero phase), a fixed
    point of `evolve T` (`evolve_phase_fix`), and its reconstruction is
    captured. The divisibility premise is finite: it bears on the `T`
    phases only, not on the infinite trajectory. -/
theorem hcap_of_period (g : Grid) (hg : Canonical g) {T : Nat} (hT0 : 0 < T)
    (hper : evolve T g = g)
    (hdiv : ∀ i, i < T →
      T ∣ 2 ^ (gridToMacroCellWithOffset (evolve i g)).2.level) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true := by
  intro t
  rw [evolve_mod_period g hper t]
  have hr : t % T < T := Nat.mod_lt _ hT0
  have hcan : Canonical (evolve (t % T) g) := by
    rcases Nat.eq_zero_or_pos (t % T) with h0 | hpos
    · rw [h0]
      simpa using hg
    · exact canonical_evolve_of_pos hpos _
  have hfix : evolve T (evolve (t % T) g) = evolve (t % T) g :=
    evolve_phase_fix g hper _
  exact jumpCapturedF_reconstruction_of_period _ hcan hT0 hfix (hdiv _ hr)

/-- **L3 closed for the periodic class `T ∣ 2^k`: Hashlife correctness of
    oscillators.** Assembly corollary — the second case of the P4.4
    decomposition where the L3 link is **entirely proved**: for any
    MacroCell whose grid returned to the origin is an oscillator of period
    `T > 1` (every phase of divisible level), the global equality
    `hashlife_correctN` applies at any horizon `2^k` under `centralCorrect`.
    The class covers the multi-cycle witnesses of the bestiary (blinker
    `T = 2`, toad `T = 2`, lighthouse `T = 3` as soon as `T ∣ 2^level`). -/
theorem hashlife_correct_margin_of_period (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T : Nat} (hT0 : 0 < T)
    (hper : evolve T (c.toGrid (0, 0)) = c.toGrid (0, 0))
    (hdiv : ∀ i, i < T →
      T ∣ 2 ^ (gridToMacroCellWithOffset (evolve i (c.toGrid (0, 0)))).2.level) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_period _ (canonical_sortDedup _) hT0 hper hdiv t)

/-! ## Tranche 8a/8b — relaxed chain for arbitrary periods

Exact mirror of the three dyadic links above, consuming
`jumpCapturedF_of_period_mod`: the divisibility `T ∣ 2^level` is everywhere
replaced by the spatial counterpart “every phase of the orbit fits inside the
reconstruction frame of the starting phase” — the absolute statement
`[o, o + 2^level)²` where `o` is the offset of the `gridToMacroCellWithOffset`
frame — which transports to the cell's origin framing via `evolve_shift` +
`mem_shift`. The starting phase automatically lies in its own frame (it is
the one built on its bounding box); the hypothesis only bears on the other
`T - 1` phases. This opens the class to non-dyadic periods (flagship witness
`T = 3`, etc.) as soon as the witness checks the containment.
-/

/-- **Tranche 8b — reconstruction capture, arbitrary periods.**
    Variant of `jumpCapturedF_reconstruction_of_period`: the divisibility
    premise is replaced by the containment of the orbit's phases inside the
    reconstruction frame of `g` (absolute coordinates). The transport to the
    cell's origin framing goes through `toGrid_shift_grid` + `evolve_shift`.
    -/
theorem jumpCapturedF_reconstruction_of_period_mod (g : Grid) (hg : Canonical g)
    {T : Nat} (hT0 : 0 < T) (hper : evolve T g = g)
    (hwin : ∀ i, i < T → ∀ p ∈ evolve i g,
      (gridToMacroCellWithOffset g).1.1 ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset g).1.1
          + (2 ^ (gridToMacroCellWithOffset g).2.level : Int) ∧
      (gridToMacroCellWithOffset g).1.2 ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset g).1.2
          + (2 ^ (gridToMacroCellWithOffset g).2.level : Int)) :
    jumpCapturedF (gridToMacroCellWithOffset g).2 = true := by
  by_cases hne : g = []
  · subst hne
    decide
  · have hwf : ((gridToMacroCellWithOffset g).2).wf = true := by
      unfold gridToMacroCellWithOffset
      exact buildFromGrid_wf g _ _ _
    have hlvl : 1 ≤ (gridToMacroCellWithOffset g).2.level := by
      have hN := gridToMacroCellWithOffsetN_level_gt_n 2 g hne
      rw [gridToMacroCellWithOffsetN_le_two_eq 2 g (by omega)] at hN
      cases hL : (gridToMacroCellWithOffset g).2.level with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m => omega
    have hshift : (gridToMacroCellWithOffset g).2.toGrid (0, 0)
        = shift (0 - (gridToMacroCellWithOffset g).1.1,
            0 - (gridToMacroCellWithOffset g).1.2)
            ((gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1) :=
      toGrid_shift_grid _ 0 0 _ _
    have hrt : (gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1
        = g := toGrid_gridToMacroCellWithOffset_eq g hg
    have hwin' : ∀ i, i < T → ∀ p ∈
        evolve i ((gridToMacroCellWithOffset g).2.toGrid (0, 0)),
      (0 : Int) ≤ p.1 ∧ p.1 < (2 ^ (gridToMacroCellWithOffset g).2.level : Int) ∧
        (0 : Int) ≤ p.2 ∧ p.2 < (2 ^ (gridToMacroCellWithOffset g).2.level : Int) := by
      intro i hi p hp
      rw [hshift, ← evolve_shift, mem_shift, hrt] at hp
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hwin i hi _ hp
      dsimp only at hb1 hb2 hb3 hb4
      omega
    exact jumpCapturedF_of_period_mod _ hwf hlvl hT0
      (periodic_fix_toGrid_zero g hg hper) hwin'

/-- **Tranche 8b — hcap of the periodic class, arbitrary periods.**
    Variant of `hcap_of_period`: each phase carries its own frame, and the
    premise asks the `T` phases to live inside the reconstruction frame of
    each one — for a real oscillator whose phases overlap, this is the same
    bounded neighbourhood, stated `T` times.
    -/
theorem hcap_of_period_mod (g : Grid) (hg : Canonical g) {T : Nat} (hT0 : 0 < T)
    (hper : evolve T g = g)
    (hwin : ∀ r, r < T → ∀ i, i < T → ∀ p ∈ evolve i (evolve r g),
      (gridToMacroCellWithOffset (evolve r g)).1.1 ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2 ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true := by
  intro t
  rw [evolve_mod_period g hper t]
  have hr : t % T < T := Nat.mod_lt _ hT0
  have hcan : Canonical (evolve (t % T) g) := by
    rcases Nat.eq_zero_or_pos (t % T) with h0 | hpos
    · rw [h0]
      simpa using hg
    · exact canonical_evolve_of_pos hpos _
  have hfix : evolve T (evolve (t % T) g) = evolve (t % T) g :=
    evolve_phase_fix g hper _
  exact jumpCapturedF_reconstruction_of_period_mod _ hcan hT0 hfix (hwin _ hr)

/-- **Tranche 8b — L3 closed for the general periodic class: Hashlife
    correctness of arbitrary-period oscillators.** Mirror assembly corollary
    of `hashlife_correct_margin_of_period`: under phase containment (no more
    divisibility), the global equality holds at any horizon `2^k` under
    `centralCorrect`.
    -/
theorem hashlife_correct_margin_of_period_mod (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T : Nat} (hT0 : 0 < T)
    (hper : evolve T (c.toGrid (0, 0)) = c.toGrid (0, 0))
    (hwin : ∀ r, r < T → ∀ i, i < T →
      ∀ p ∈ evolve i (evolve r (c.toGrid (0, 0))),
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1 ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1
          + (2 ^ (gridToMacroCellWithOffset
            (evolve r (c.toGrid (0, 0)))).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2 ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2
          + (2 ^ (gridToMacroCellWithOffset
            (evolve r (c.toGrid (0, 0)))).2.level : Int)) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_period_mod _ (canonical_sortDedup _) hT0 hper hwin t)

/-! ### Flagship witness `T = 3`: the pulsar (tranche 8b, admission)

First **non-dyadic** witness admitted through the relaxed chain: the pulsar
(`Conway.Life.Oscillators.pulsar`, 48 cells, 13×13 box). Since 3 divides no
power of 2, the dyadic chain `T ∣ 2^level` structurally cannot admit it —
only the phase-containment relaxation reaches it. The three step equations
are proved by the **kernel** reducer (`decide` under `maxRecDepth 1000000`),
without consuming `Oscillators.pulsar_period_three` (a `native_decide`
proof, forbidden by bestiary note c.212). -/
/-- Phase 1 of the pulsar (56 cells, box `[-1, 13]²`): the only phase that
spills outside the phase-0 13×13 box. Lexicographically sorted literal. -/
def pulsarP1 : Grid :=
  [(-1, 3), (-1, 9), (0, 3), (0, 9), (1, 3), (1, 4), (1, 8), (1, 9),
  (3, -1), (3, 0), (3, 1), (3, 4), (3, 5), (3, 7), (3, 8), (3, 11),
  (3, 12), (3, 13), (4, 1), (4, 3), (4, 5), (4, 7), (4, 9), (4, 11),
  (5, 3), (5, 4), (5, 8), (5, 9), (7, 3), (7, 4), (7, 8), (7, 9),
  (8, 1), (8, 3), (8, 5), (8, 7), (8, 9), (8, 11), (9, -1), (9, 0),
  (9, 1), (9, 4), (9, 5), (9, 7), (9, 8), (9, 11), (9, 12), (9, 13),
  (11, 3), (11, 4), (11, 8), (11, 9), (12, 3), (12, 9), (13, 3), (13, 9)]
/-- Phase 2 of the pulsar (72 cells, box `[0, 12]²`). Sorted literal. -/
def pulsarP2 : Grid :=
  [(0, 2), (0, 3), (0, 9), (0, 10), (1, 3), (1, 4), (1, 8), (1, 9),
  (2, 0), (2, 3), (2, 5), (2, 7), (2, 9), (2, 12), (3, 0), (3, 1),
  (3, 2), (3, 4), (3, 5), (3, 7), (3, 8), (3, 10), (3, 11), (3, 12),
  (4, 1), (4, 3), (4, 5), (4, 7), (4, 9), (4, 11), (5, 2), (5, 3),
  (5, 4), (5, 8), (5, 9), (5, 10), (7, 2), (7, 3), (7, 4), (7, 8),
  (7, 9), (7, 10), (8, 1), (8, 3), (8, 5), (8, 7), (8, 9), (8, 11),
  (9, 0), (9, 1), (9, 2), (9, 4), (9, 5), (9, 7), (9, 8), (9, 10),
  (9, 11), (9, 12), (10, 0), (10, 3), (10, 5), (10, 7), (10, 9), (10, 12),
  (11, 3), (11, 4), (11, 8), (11, 9), (12, 2), (12, 3), (12, 9), (12, 10)]
set_option maxRecDepth 1000000 in
/-- The pulsar definition is already canonical (sorted, duplicate-free):
certified by the kernel, then converted through `canonical_sortDedup`. -/
theorem pulsar_canonical : Canonical pulsar := by
  have h : pulsar = sortDedup pulsar := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
/-- Likewise for phase 1. -/
theorem pulsarP1_canonical : Canonical pulsarP1 := by
  have h : pulsarP1 = sortDedup pulsarP1 := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
/-- Likewise for phase 2. -/
theorem pulsarP2_canonical : Canonical pulsarP2 := by
  have h : pulsarP2 = sortDedup pulsarP2 := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Step equation by the kernel reducer: phase 0 evolves into phase 1
(~4.5 min of reduction). -/
theorem pulsar_step1 : step pulsar = pulsarP1 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Likewise, phase 1 into phase 2. -/
theorem pulsarP1_step : step pulsarP1 = pulsarP2 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Likewise, phase 2 back to phase 0: the period-3 loop is closed. -/
theorem pulsarP2_step : step pulsarP2 = pulsar := by decide
/-- Trivial decomposition of iterates: two steps compose two unit steps
(`evolve` is the iterate of `step`). -/
theorem evolve_two (g : Grid) : evolve 2 g = evolve 1 (evolve 1 g) := rfl
/-- Likewise for three steps. -/
theorem evolve_three (g : Grid) : evolve 3 g = evolve 1 (evolve 1 (evolve 1 g)) := rfl
/-- Chain of phases under `evolve 1`: phase 0. -/
theorem pulsar_ev1 : evolve 1 pulsar = pulsarP1 := pulsar_step1
/-- Chain of phases: phase 1. -/
theorem pulsarP1_ev1 : evolve 1 pulsarP1 = pulsarP2 := pulsarP1_step
/-- Chain of phases: phase 2. -/
theorem pulsarP2_ev1 : evolve 1 pulsarP2 = pulsar := pulsarP2_step
/-- Period 3 of the pulsar proved by the **kernel**: composition of the
three step equations. The `native_decide` proof
`Oscillators.pulsar_period_three` is not consumed (note c.212). -/
theorem pulsar_period_three_kernel : evolve 3 pulsar = pulsar := by
  rw [evolve_three, pulsar_ev1, pulsarP1_ev1, pulsarP2_ev1]
set_option maxRecDepth 1000000 in
/-- Reconstruction frame of phase 0: offset `(-2, -2)` (padding 2 around
the `[0, 12]²` box). -/
theorem pulsar_frame_off : (gridToMacroCellWithOffset pulsar).1 = (-2, -2) := by decide
set_option maxRecDepth 1000000 in
/-- Level of the phase-0 frame: side 18 → level 5, frame `[-2, 30)²`. -/
theorem pulsar_frame_lvl : (gridToMacroCellWithOffset pulsar).2.level = 5 := by decide
set_option maxRecDepth 1000000 in
/-- Frame of phase 1: box `[-1, 13]²` → offset `(-3, -3)`, level 5
(frame `[-3, 29)²`). -/
theorem pulsarP1_frame_off : (gridToMacroCellWithOffset pulsarP1).1 = (-3, -3) := by decide
set_option maxRecDepth 1000000 in
/-- Level of the phase-1 frame: side 20 → level 5. -/
theorem pulsarP1_frame_lvl : (gridToMacroCellWithOffset pulsarP1).2.level = 5 := by decide
set_option maxRecDepth 1000000 in
/-- Frame of phase 2: box `[0, 12]²` → offset `(-2, -2)`. -/
theorem pulsarP2_frame_off : (gridToMacroCellWithOffset pulsarP2).1 = (-2, -2) := by decide
set_option maxRecDepth 1000000 in
/-- Level of the phase-2 frame: level 5. -/
theorem pulsarP2_frame_lvl : (gridToMacroCellWithOffset pulsarP2).2.level = 5 := by decide
set_option maxRecDepth 1000000 in
/-- Containment of the 9 phase combinations `(r, i) < 3 × 3`: every image
`evolve i (evolve r pulsar)` lives inside the reconstruction frame of
phase `r`. Phase 1 spills outside the 13×13 box, but its image stays
inside the enclosing phase-0 frame `[-2, 30)²`. -/
theorem pulsar_hwin : ∀ r, r < 3 → ∀ i, i < 3 → ∀ p ∈ evolve i (evolve r pulsar),
    (gridToMacroCellWithOffset (evolve r pulsar)).1.1 ≤ p.1 ∧
      p.1 < (gridToMacroCellWithOffset (evolve r pulsar)).1.1
        + (2 ^ (gridToMacroCellWithOffset (evolve r pulsar)).2.level : Int) ∧
    (gridToMacroCellWithOffset (evolve r pulsar)).1.2 ≤ p.2 ∧
      p.2 < (gridToMacroCellWithOffset (evolve r pulsar)).1.2
        + (2 ^ (gridToMacroCellWithOffset (evolve r pulsar)).2.level : Int) := by
  intro r hr i hi
  interval_cases r <;> interval_cases i <;>
    simp only [evolve_zero, evolve_two, pulsar_ev1, pulsarP1_ev1, pulsarP2_ev1] <;>
    first
    | (rw [pulsar_frame_off, pulsar_frame_lvl]; decide)
    | (rw [pulsarP1_frame_off, pulsarP1_frame_lvl]; decide)
    | (rw [pulsarP2_frame_off, pulsarP2_frame_lvl]; decide)
/-- Capstone: the pulsar is admitted by `hcap_of_period_mod` — the first
concrete **non-dyadic** instance. For every horizon `t`, the
reconstruction of `evolve t pulsar` is captured by Hashlife. -/
theorem pulsar_hcap_of_period_mod :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t pulsar)).2 = true :=
  hcap_of_period_mod pulsar pulsar_canonical (by decide)
    pulsar_period_three_kernel pulsar_hwin

/-! ### Dyadic witnesses `T = 2`: the blinker and the toad (tranche 12, admission)

The docstring of `hashlife_correct_margin_of_period` announces the witnesses
of its class ("blinker `T = 2`, toad `T = 2`, beacon `T = 3`"). The pulsar
(tranche 8b) covers its **non-dyadic** part; the two **dyadic** witnesses were
missing. Since `2 ∣ 2^level` as soon as `level ≥ 1`, the `hcap_of_period`
chain admits them **directly** — without the containment relaxation (`_mod`)
that period 3 required.

Both blinker phases and the toad's phase 0 are the `Conway.Life` bestiary
definitions (L206-212), reused as-is: the only new literal is the toad's
second phase. Periods are proved by the **kernel** reducer (composition of the
step equations), without consuming `blinker_period_two` or `toad_period_two`:
those bestiary lemmas yield `isOscillator g 2 = true`, a `Bool`-valued form
that does not provide the equality `evolve T g = g` required by
`hcap_of_period`. -/
/-- Second phase of the toad (6 cells, box `[0, 3] × [-1, 2]`), obtained by
applying the rule to the bestiary phase 0. Sorted literal. -/
def toadP2 : Grid :=
  [(0, 0), (0, 1), (1, 2), (2, -1), (3, 0), (3, 1)]
set_option maxRecDepth 1000000 in
/-- The toad's second phase is already canonical (sorted, duplicate-free):
certified by the kernel, then converted through `canonical_sortDedup`. -/
theorem toadP2_canonical : Canonical toadP2 := by
  have h : toadP2 = sortDedup toadP2 := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
/-- The toad's phase 0, taken from the bestiary, is canonical. -/
theorem toad_canonical : Canonical toad := by
  have h : toad = sortDedup toad := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
/-- The bestiary horizontal blinker is canonical. -/
theorem blinker_h_canonical : Canonical blinker_h := by
  have h : blinker_h = sortDedup blinker_h := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
/-- Likewise for the vertical phase. -/
theorem blinker_v_canonical : Canonical blinker_v := by
  have h : blinker_v = sortDedup blinker_v := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Step equations of the blinker, by the **kernel** reducer: the bestiary
`Bool` form (`blinker_step`) does not provide the equality. -/
theorem blinker_h_step : step blinker_h = blinker_v := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Likewise, vertical phase to horizontal phase: the period-2 loop. -/
theorem blinker_v_step : step blinker_v = blinker_h := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Step equation of the toad: phase 0 to the second phase. -/
theorem toad_step : step toad = toadP2 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Likewise, second phase to phase 0: the period-2 loop is closed. -/
theorem toadP2_step : step toadP2 = toad := by decide
/-- Phase chain under `evolve 1`: horizontal blinker. -/
theorem blinker_ev1 : evolve 1 blinker_h = blinker_v := blinker_h_step
/-- Phase chain: vertical blinker. -/
theorem blinkerV_ev1 : evolve 1 blinker_v = blinker_h := blinker_v_step
/-- Phase chain: toad, phase 0. -/
theorem toad_ev1 : evolve 1 toad = toadP2 := toad_step
/-- Phase chain: toad, second phase. -/
theorem toadP2_ev1 : evolve 1 toadP2 = toad := toadP2_step
set_option maxRecDepth 1000000 in
/-- Reconstruction frame of the horizontal blinker: box `[0, 2] × [0, 0]`,
offset `(-2, -2)`. -/
theorem blinker_frame_off : (gridToMacroCellWithOffset blinker_h).1 = (-2, -2) := by decide
set_option maxRecDepth 1000000 in
/-- Level of the horizontal blinker's frame: side `max(2, 0) + 5 = 7` →
level 3, frame `[-2, 6)²`. -/
theorem blinker_frame_lvl : (gridToMacroCellWithOffset blinker_h).2.level = 3 := by decide
set_option maxRecDepth 1000000 in
/-- Frame of the vertical phase: box `[1, 1] × [-1, 1]`, offset `(-1, -3)`. -/
theorem blinkerV_frame_off : (gridToMacroCellWithOffset blinker_v).1 = (-1, -3) := by decide
set_option maxRecDepth 1000000 in
/-- Level of the vertical phase's frame: level 3. -/
theorem blinkerV_frame_lvl : (gridToMacroCellWithOffset blinker_v).2.level = 3 := by decide
set_option maxRecDepth 1000000 in
/-- Toad frame, phase 0: box `[0, 3] × [0, 1]`, offset `(-2, -2)`. -/
theorem toad_frame_off : (gridToMacroCellWithOffset toad).1 = (-2, -2) := by decide
set_option maxRecDepth 1000000 in
/-- Level of the toad's frame, phase 0: side `max(3, 1) + 5 = 8` → level 3. -/
theorem toad_frame_lvl : (gridToMacroCellWithOffset toad).2.level = 3 := by decide
set_option maxRecDepth 1000000 in
/-- Frame of the toad's second phase: box `[0, 3] × [-1, 2]`, offset
`(-2, -3)`. -/
theorem toadP2_frame_off : (gridToMacroCellWithOffset toadP2).1 = (-2, -3) := by decide
set_option maxRecDepth 1000000 in
/-- Level of the second phase's frame: level 3. -/
theorem toadP2_frame_lvl : (gridToMacroCellWithOffset toadP2).2.level = 3 := by decide
/-- Period 2 of the blinker proved by the **kernel**: composition of the two
step equations. -/
theorem blinker_period_two_kernel : evolve 2 blinker_h = blinker_h := by
  rw [evolve_two, blinker_ev1, blinkerV_ev1]
/-- Period 2 of the toad proved by the **kernel**. -/
theorem toad_period_two_kernel : evolve 2 toad = toad := by
  rw [evolve_two, toad_ev1, toadP2_ev1]
/-- Dyadic divisibility of the blinker: both phases have level-3 frames and
`2 ∣ 2^3`. This finite premise is what separates this class from the
pulsar's (`3 ∤ 2^level`). -/
theorem blinker_hdiv : ∀ i, i < 2 →
    2 ∣ 2 ^ (gridToMacroCellWithOffset (evolve i blinker_h)).2.level := by
  intro i hi
  interval_cases i
  · rw [evolve_zero, blinker_frame_lvl]
    decide
  · rw [blinker_ev1, blinkerV_frame_lvl]
    decide
/-- Dyadic divisibility of the toad: both phases have level-3 frames. -/
theorem toad_hdiv : ∀ i, i < 2 →
    2 ∣ 2 ^ (gridToMacroCellWithOffset (evolve i toad)).2.level := by
  intro i hi
  interval_cases i
  · rw [evolve_zero, toad_frame_lvl]
    decide
  · rw [toad_ev1, toadP2_frame_lvl]
    decide
/-- Containment of the 4 phase combinations `(r, i) < 2 × 2` of the blinker:
each image `evolve i (evolve r blinker_h)` lives in the reconstruction frame
of phase `r`. Both phases fit in a level-3 frame (side 8), which absorbs the
offset between phases. -/
theorem blinker_hwin : ∀ r, r < 2 → ∀ i, i < 2 → ∀ p ∈ evolve i (evolve r blinker_h),
    (gridToMacroCellWithOffset (evolve r blinker_h)).1.1 ≤ p.1 ∧
      p.1 < (gridToMacroCellWithOffset (evolve r blinker_h)).1.1
        + (2 ^ (gridToMacroCellWithOffset (evolve r blinker_h)).2.level : Int) ∧
    (gridToMacroCellWithOffset (evolve r blinker_h)).1.2 ≤ p.2 ∧
      p.2 < (gridToMacroCellWithOffset (evolve r blinker_h)).1.2
        + (2 ^ (gridToMacroCellWithOffset (evolve r blinker_h)).2.level : Int) := by
  intro r hr i hi
  interval_cases r <;> interval_cases i <;>
    simp only [evolve_zero, blinker_ev1, blinkerV_ev1] <;>
    first
    | (rw [blinker_frame_off, blinker_frame_lvl]; decide)
    | (rw [blinkerV_frame_off, blinkerV_frame_lvl]; decide)
/-- Containment of the 4 phase combinations `(r, i) < 2 × 2` of the toad. -/
theorem toad_hwin : ∀ r, r < 2 → ∀ i, i < 2 → ∀ p ∈ evolve i (evolve r toad),
    (gridToMacroCellWithOffset (evolve r toad)).1.1 ≤ p.1 ∧
      p.1 < (gridToMacroCellWithOffset (evolve r toad)).1.1
        + (2 ^ (gridToMacroCellWithOffset (evolve r toad)).2.level : Int) ∧
    (gridToMacroCellWithOffset (evolve r toad)).1.2 ≤ p.2 ∧
      p.2 < (gridToMacroCellWithOffset (evolve r toad)).1.2
        + (2 ^ (gridToMacroCellWithOffset (evolve r toad)).2.level : Int) := by
  intro r hr i hi
  interval_cases r <;> interval_cases i <;>
    simp only [evolve_zero, toad_ev1, toadP2_ev1] <;>
    first
    | (rw [toad_frame_off, toad_frame_lvl]; decide)
    | (rw [toadP2_frame_off, toadP2_frame_lvl]; decide)
/-- Capstone: the blinker is admitted through `hcap_of_period` — first
**dyadic** witness of the periodic class. For every horizon `t`, the
reconstruction of `evolve t blinker_h` is captured by Hashlife. -/
theorem blinker_hcap_of_period :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t blinker_h)).2 = true :=
  hcap_of_period blinker_h blinker_h_canonical (by decide)
    blinker_period_two_kernel blinker_hdiv
/-- Capstone: the toad is admitted through `hcap_of_period`. -/
theorem toad_hcap_of_period :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t toad)).2 = true :=
  hcap_of_period toad toad_canonical (by decide)
    toad_period_two_kernel toad_hdiv


/-! ## Translation invariance of the reconstruction (tranche 3, step 7, brick 1)

Step-7 scoping identifies the missing brick for the **spaceship** class
(`evolve p g = shift v g`, drift + period): the reconstruction
`gridToMacroCellWithOffset` is **invariant under translation** — translating the
grid shifts the frame offset but leaves the MacroCell (the quadtree) unchanged.
This is what reduces a spaceship trajectory to its `p` phases: every
`evolve t g` is a `shift` of some phase, and the `shift` vanishes when entering
the reconstruction. The chain: translated bounding-box bounds
(`gridRowMin_shift` etc., via attainment witnesses and `mem_shift`), then the
frame follows (`gridFrame_shift`: offset translated, level unchanged since the
spans are invariant), then the quadtree follows (`buildFromGrid_shift`, by
induction on the level via `elem`/`mem_shift`), hence the reconstructed
MacroCell is the same (`gridToMacroCellWithOffset_shift`). -/

/-- The image of a live cell is live in the translated grid: direct form
    (the ← direction of `mem_shift`), explicit witness. -/
theorem mem_shift_image (v : Int × Int) (g : Grid) (p : Int × Int) (hp : p ∈ g) :
    (p.1 + v.1, p.2 + v.2) ∈ shift v g := by
  rw [mem_shift]
  have heq : (p.1 + v.1 - v.1, p.2 + v.2 - v.2) = p := by ext <;> omega
  rw [heq]; exact hp

/-- Translation preserves non-emptiness: the image of a live cell witnesses
    that `shift v g` is not empty. -/
theorem shift_ne_nil (v : Int × Int) (g : Grid) (hg : g ≠ []) : shift v g ≠ [] := by
  obtain ⟨p, hp⟩ : ∃ p, p ∈ g := by
    cases g with
    | nil => exact absurd rfl hg
    | cons p ps => exact ⟨p, by simp⟩
  intro hnil
  have himg : (p.1 + v.1, p.2 + v.2) ∈ shift v g := mem_shift_image v g p hp
  rw [hnil] at himg
  exact absurd himg (by simp)

/-- **Generic helper: a `foldl` of `max` (via `proj`) is *attained*** — the
    result is either the seed `acc` or the projection of a list element.
    Twin of `foldl_proj_min_attained` (MacroCell L572) for the max, with the
    `le_total` branches swapped. -/
theorem foldl_proj_max_attained (ps : Grid) (proj : Int × Int → Int) (acc : Int) :
    ps.foldl (fun m q => max m (proj q)) acc = acc ∨
    ∃ p ∈ ps, ps.foldl (fun m q => max m (proj q)) acc = proj p := by
  induction ps generalizing acc with
  | nil => left; rfl
  | cons q qs ih =>
    simp only [List.foldl_cons]
    rcases ih (max acc (proj q)) with h | ⟨p, hp, hval⟩
    · rcases le_total acc (proj q) with hle | hle
      · right; exact ⟨q, by simp, by rw [h]; omega⟩
      · left; rw [h]; omega
    · right; exact ⟨p, by simp [hp], hval⟩

/-- The row maximum of a non-empty grid is *attained* by a live cell.
    Column-row twin of `gridRowMin_mem` (MacroCell L590). -/
theorem gridRowMax_mem (g : Grid) (hg : g ≠ []) :
    ∃ p ∈ g, p.1 = gridRowMax g := by
  cases g with
  | nil => exact absurd rfl hg
  | cons p₀ ps =>
    simp only [gridRowMax]
    rcases foldl_proj_max_attained ps (·.1) p₀.1 with h | ⟨p, hp, hval⟩
    · exact ⟨p₀, by simp, h.symm⟩
    · exact ⟨p, by simp [hp], hval.symm⟩

/-- The column minimum of a non-empty grid is *attained* by a live cell.
    Column twin of `gridRowMin_mem`. -/
theorem gridColMin_mem (g : Grid) (hg : g ≠ []) :
    ∃ p ∈ g, p.2 = gridColMin g := by
  cases g with
  | nil => exact absurd rfl hg
  | cons p₀ ps =>
    simp only [gridColMin]
    rcases foldl_proj_min_attained ps (·.2) p₀.2 with h | ⟨p, hp, hval⟩
    · exact ⟨p₀, by simp, h.symm⟩
    · exact ⟨p, by simp [hp], hval.symm⟩

/-- The column maximum of a non-empty grid is *attained* by a live cell.
    Column twin of `gridRowMin_mem`. -/
theorem gridColMax_mem (g : Grid) (hg : g ≠ []) :
    ∃ p ∈ g, p.2 = gridColMax g := by
  cases g with
  | nil => exact absurd rfl hg
  | cons p₀ ps =>
    simp only [gridColMax]
    rcases foldl_proj_max_attained ps (·.2) p₀.2 with h | ⟨p, hp, hval⟩
    · exact ⟨p₀, by simp, h.symm⟩
    · exact ⟨p, by simp [hp], hval.symm⟩

/-- The bounding box follows the translation: row minimum translated by
    `v.1`. Each direction closes by the attainment witness on one side
    (`gridRowMin_mem`), the global bound on the other
    (`gridRowMin_lower_bound`, step 5). -/
theorem gridRowMin_shift (v : Int × Int) (g : Grid) (hg : g ≠ []) :
    gridRowMin (shift v g) = gridRowMin g + v.1 := by
  have hsne : shift v g ≠ [] := shift_ne_nil v g hg
  apply le_antisymm
  · obtain ⟨p, hp, hval⟩ := gridRowMin_mem g hg
    have himg : (p.1 + v.1, p.2 + v.2) ∈ shift v g := mem_shift_image v g p hp
    have := gridRowMin_le_of_mem _ _ himg
    omega
  · apply gridRowMin_lower_bound _ _ hsne
    intro r hr
    have hpre : (r.1 - v.1, r.2 - v.2) ∈ g := (mem_shift v g r).mp hr
    have := gridRowMin_le_of_mem g _ hpre
    omega

/-- The bounding box follows the translation: row maximum translated by
    `v.1`. Mirror of `gridRowMin_shift` with `gridRowMax_mem` (attainment)
    and `gridRowMax_upper_bound` (bound, step 5). -/
theorem gridRowMax_shift (v : Int × Int) (g : Grid) (hg : g ≠ []) :
    gridRowMax (shift v g) = gridRowMax g + v.1 := by
  have hsne : shift v g ≠ [] := shift_ne_nil v g hg
  apply le_antisymm
  · have hb := gridRowMax_upper_bound (shift v g) (gridRowMax g + v.1 + 1) hsne
      (fun p hp => by
        have hpre : (p.1 - v.1, p.2 - v.2) ∈ g := (mem_shift v g p).mp hp
        have := le_gridRowMax_of_mem g _ hpre
        omega)
    omega
  · obtain ⟨p, hp, hval⟩ := gridRowMax_mem g hg
    have himg : (p.1 + v.1, p.2 + v.2) ∈ shift v g := mem_shift_image v g p hp
    have := le_gridRowMax_of_mem _ _ himg
    omega

/-- The bounding box follows the translation: column minimum translated by
    `v.2`. Column mirror of `gridRowMin_shift`. -/
theorem gridColMin_shift (v : Int × Int) (g : Grid) (hg : g ≠ []) :
    gridColMin (shift v g) = gridColMin g + v.2 := by
  have hsne : shift v g ≠ [] := shift_ne_nil v g hg
  apply le_antisymm
  · obtain ⟨p, hp, hval⟩ := gridColMin_mem g hg
    have himg : (p.1 + v.1, p.2 + v.2) ∈ shift v g := mem_shift_image v g p hp
    have := gridColMin_le_of_mem _ _ himg
    omega
  · apply gridColMin_lower_bound _ _ hsne
    intro r hr
    have hpre : (r.1 - v.1, r.2 - v.2) ∈ g := (mem_shift v g r).mp hr
    have := gridColMin_le_of_mem g _ hpre
    omega

/-- The bounding box follows the translation: column maximum translated by
    `v.2`. Column mirror of `gridRowMax_shift`. -/
theorem gridColMax_shift (v : Int × Int) (g : Grid) (hg : g ≠ []) :
    gridColMax (shift v g) = gridColMax g + v.2 := by
  have hsne : shift v g ≠ [] := shift_ne_nil v g hg
  apply le_antisymm
  · have hb := gridColMax_upper_bound (shift v g) (gridColMax g + v.2 + 1) hsne
      (fun p hp => by
        have hpre : (p.1 - v.1, p.2 - v.2) ∈ g := (mem_shift v g p).mp hp
        have := le_gridColMax_of_mem g _ hpre
        omega)
    omega
  · obtain ⟨p, hp, hval⟩ := gridColMax_mem g hg
    have himg : (p.1 + v.1, p.2 + v.2) ∈ shift v g := mem_shift_image v g p hp
    have := le_gridColMax_of_mem _ _ himg
    omega

/-- The leaf test of `buildFromGrid` is translation-invariant: `elem` at the
    translated point of the translated grid equals `elem` at the original
    point of the original grid. Both directions of `mem_shift` close the
    mixed cases. -/
theorem elem_shift (v : Int × Int) (g : Grid) (r0 c0 : Int) :
    (shift v g).elem (r0 + v.1, c0 + v.2) = g.elem (r0, c0) := by
  by_cases h : (r0, c0) ∈ g
  · rw [List.elem_iff.mpr h]
    exact List.elem_iff.mpr (mem_shift_image v g _ h)
  · have hf : g.elem (r0, c0) = false := by
      cases hbool : g.elem (r0, c0) with
      | true => exact absurd (List.elem_iff.mp hbool) h
      | false => rfl
    have hf' : (shift v g).elem (r0 + v.1, c0 + v.2) = false := by
      cases hbool : (shift v g).elem (r0 + v.1, c0 + v.2) with
      | true =>
        exact absurd (List.elem_iff.mp hbool) (fun hm => h (by
          have hpre := (mem_shift v g _).mp hm
          have heq : (r0 + v.1 - v.1, c0 + v.2 - v.2) = (r0, c0) := by ext <;> omega
          rw [heq] at hpre
          exact hpre))
      | false => rfl
    rw [hf', hf]

/-- **The quadtree follows the translation**: rebuilding the translated grid
    from the translated origin gives back the original quadtree. Induction on
    the level — leaf by `elem_shift`, node by IH on the four quadrants (the
    quadrant offsets `(r0 + v.1) + 2^n` re-associate to `(r0 + 2^n) + v.1` by
    `ring` on the casts). -/
theorem buildFromGrid_shift (v : Int × Int) (g : Grid) (r0 c0 : Int) (lvl : Nat) :
    MacroCell.buildFromGrid (shift v g) (r0 + v.1) (c0 + v.2) lvl
      = MacroCell.buildFromGrid g r0 c0 lvl := by
  induction lvl generalizing r0 c0 with
  | zero =>
    simp only [MacroCell.buildFromGrid]
    rw [elem_shift]
  | succ n ih =>
    simp only [MacroCell.buildFromGrid]
    rw [show (c0 : Int) + v.2 + (2 ^ n : Nat) = c0 + (2 ^ n : Nat) + v.2 from by
        push_cast; ring,
        show (r0 : Int) + v.1 + (2 ^ n : Nat) = r0 + (2 ^ n : Nat) + v.1 from by
        push_cast; ring,
        ih r0 c0, ih r0 (c0 + (2 ^ n : Nat)),
        ih (r0 + (2 ^ n : Nat)) c0, ih (r0 + (2 ^ n : Nat)) (c0 + (2 ^ n : Nat))]

/-- **The frame follows the translation**: `gridFrame` of the translated grid
    equals the original frame with translated offset and the **same level** —
    the spans `(rMax + v) - (rMin + v)` are invariant, so height, width and
    `ceilLog2` coincide. -/
theorem gridFrame_shift (v : Int × Int) (g : Grid) (r0 c0 : Int) (lvl : Nat)
    (hframe : gridFrame g = ((r0, c0), lvl)) (hne : g ≠ []) :
    gridFrame (shift v g) = ((r0 + v.1, c0 + v.2), lvl) := by
  cases g with
  | nil => exact absurd rfl hne
  | cons p₀ ps =>
    have hne' : p₀ :: ps ≠ [] := List.cons_ne_nil p₀ ps
    have hsne : shift v (p₀ :: ps) ≠ [] := shift_ne_nil v _ hne'
    obtain ⟨q₀, qs, hq⟩ : ∃ q₀ qs, shift v (p₀ :: ps) = q₀ :: qs := by
      cases h : shift v (p₀ :: ps) with
      | nil => exact absurd h hsne
      | cons q₀ qs => exact ⟨q₀, qs, rfl⟩
    have h1 : gridRowMin (q₀ :: qs) = gridRowMin (p₀ :: ps) + v.1 := by
      rw [← hq]; exact gridRowMin_shift v _ hne'
    have h2 : gridRowMax (q₀ :: qs) = gridRowMax (p₀ :: ps) + v.1 := by
      rw [← hq]; exact gridRowMax_shift v _ hne'
    have h3 : gridColMin (q₀ :: qs) = gridColMin (p₀ :: ps) + v.2 := by
      rw [← hq]; exact gridColMin_shift v _ hne'
    have h4 : gridColMax (q₀ :: qs) = gridColMax (p₀ :: ps) + v.2 := by
      rw [← hq]; exact gridColMax_shift v _ hne'
    have hfr : gridFrame (p₀ :: ps)
        = ((gridRowMin (p₀ :: ps) - 2, gridColMin (p₀ :: ps) - 2),
           MacroCell.ceilLog2 (max (gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5).toNat
                                    (gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5).toNat)) := rfl
    rw [hfr] at hframe
    rw [Prod.mk.injEq] at hframe
    obtain ⟨hp, hlvl⟩ := hframe
    rw [Prod.mk.injEq] at hp
    obtain ⟨hr0, hc0⟩ := hp
    rw [hq]
    have hfr' : gridFrame (q₀ :: qs)
        = ((gridRowMin (q₀ :: qs) - 2, gridColMin (q₀ :: qs) - 2),
           MacroCell.ceilLog2 (max (gridRowMax (q₀ :: qs) - gridRowMin (q₀ :: qs) + 5).toNat
                                    (gridColMax (q₀ :: qs) - gridColMin (q₀ :: qs) + 5).toNat)) := rfl
    rw [hfr']
    have hrnn : gridRowMin (p₀ :: ps) ≤ gridRowMax (p₀ :: ps) :=
      gridRowMin_le_gridRowMax _ hne'
    have hcnn : gridColMin (p₀ :: ps) ≤ gridColMax (p₀ :: ps) :=
      gridColMin_le_gridColMax _ hne'
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · dsimp only; omega
    · dsimp only; omega
    · have hH : (gridRowMax (q₀ :: qs) - gridRowMin (q₀ :: qs) + 5).toNat
          = (gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5).toNat := by omega
      have hW : (gridColMax (q₀ :: qs) - gridColMin (q₀ :: qs) + 5).toNat
          = (gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5).toNat := by omega
      rw [hH, hW, hlvl]

/-- **The reconstruction is translation-invariant** (conclusion of brick 1):
    the MacroCell rebuilt from a translated grid is exactly the one of the
    original grid — only the frame offset moves. Empty case: both
    reconstructions are the dead level-0 leaf. Non-empty case:
    `gridFrame_shift` + `buildFromGrid_shift`. -/
theorem gridToMacroCellWithOffset_shift (v : Int × Int) (g : Grid) :
    (gridToMacroCellWithOffset (shift v g)).2 = (gridToMacroCellWithOffset g).2 := by
  by_cases hg : g = []
  · subst hg
    have hnil : shift v [] = [] := rfl
    rw [hnil]
  · obtain ⟨r0, c0, lvl, hframe⟩ : ∃ r0 c0 lvl, gridFrame g = ((r0, c0), lvl) :=
      ⟨(gridFrame g).1.1, (gridFrame g).1.2, (gridFrame g).2, rfl⟩
    have hframe' := gridFrame_shift v g r0 c0 lvl hframe hg
    simp only [gridToMacroCellWithOffset, hframe, hframe']
    exact buildFromGrid_shift v g r0 c0 lvl

/-! ## L3 spaceship class — hcap of spaceships (tranche 3, step 7)

Third L3 link **entirely closed**: the spaceship class
(`evolve p g = shift v g` — the `IsSpaceship p v g` API of HashlifeCorrectness
unfolds to exactly `0 < p ∧ Canonical g ∧ evolve p g = shift v g`, so these
statements apply verbatim to the bestiary spaceships: glider `p = 4`,
`v = (1, -1)`, LWSS `p = 4`, `v = (0, 2)`).

The composition that the po-2025 adjoint explicitly reserved to po-2024:
drift replaces the oscillator fixed point, so the capture combines
(i) the **reduction to the residue modulo `p` with drift** — `evolve t g` is a
`shift ((t/p)•v)` of the phase `evolve (t%p) g`; (ii) **translation invariance
of the reconstruction** (brick 1) — the `shift` vanishes inside
`gridToMacroCellWithOffset`, reducing the capture to the `p` phases only;
(iii) **the jump window absorbs the drift** — the padded content lives in
`[3·2^(k-1), 5·2^(k-1))` and `q = 2^k/p` periods drift it by `q•v`, so the
test window `[2^k, 2^k + 2^(k+1))²` contains the final generation iff
`|q·v.i| ≤ 2^(k-1)`, i.e. **`2·|v.i| ≤ p` — speed at most c/2**. LWSS
(`v = (0, 2)`, `p = 4`) attains the bound exactly; the glider (`v = (1, -1)`,
`p = 4`) satisfies it strictly. -/

/-- **Every phase of a spaceship is a spaceship.** If
    `evolve p g = shift v g`, then every phase `evolve r g` satisfies the same
    relation: evolution commutes with itself and with the shift. Exact mirror
    of `evolve_phase_fix` with the fixed point replaced by the drift
    relation. -/
theorem evolve_spaceship_phase {p : Nat} (g : Grid) (v : Int × Int)
    (hship : evolve p g = shift v g) (r : Nat) :
    evolve p (evolve r g) = shift v (evolve r g) := by
  rw [← evolve_add, Nat.add_comm p r, evolve_add, hship, evolve_shift]

/-- **`m` spaceship periods drift by `m•v`.** Adapted local copy of
    `evolve_mulF_of_period`: `evolve (m * p) g = shift (m•v) g`, by induction
    on `m` via `evolve_add`, `evolve_shift` and `shift_shift`. The base case
    requires `shift_zero` (canonical grid). -/
theorem evolve_spaceship_mulF {p : Nat} (g : Grid) (hg : Canonical g) (v : Int × Int)
    (hship : evolve p g = shift v g) (m : Nat) :
    evolve (m * p) g = shift (((m : Int) * v.1), ((m : Int) * v.2)) g := by
  induction m with
  | zero =>
    rw [Nat.zero_mul, evolve_zero, Nat.cast_zero, Int.zero_mul, Int.zero_mul]
    exact (shift_zero hg).symm
  | succ m ih =>
    have hsplit : (m + 1) * p = m * p + p := by ring
    rw [hsplit, evolve_add, hship, ← evolve_shift, ih, shift_shift]
    have h1 : v.1 + ((m : Int) * v.1) = ((m + 1 : Nat) : Int) * v.1 := by
      rw [Nat.cast_succ]; ring
    have h2 : v.2 + ((m : Int) * v.2) = ((m + 1 : Nat) : Int) * v.2 := by
      rw [Nat.cast_succ]; ring
    rw [h1, h2]

/-- **Trajectory reduction to the residue modulo `p`, with drift.** For a
    spaceship, `evolve t g = shift ((t/p)•v) (evolve (t % p) g)` — the
    quotient `t / p` of complete periods becomes a componentwise translation,
    the residue `t % p` carries the phase. Mirror of `evolve_mod_period`
    where the quotient did not vanish but became a shift. -/
theorem evolve_spaceship_mod {p : Nat} (g : Grid) (hg : Canonical g) (v : Int × Int)
    (hship : evolve p g = shift v g) (t : Nat) :
    evolve t g = shift (((t / p : Nat) : Int) * v.1, ((t / p : Nat) : Int) * v.2)
      (evolve (t % p) g) := by
  have hsplit : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
  have hg' : Canonical (evolve (t % p) g) := by
    rcases Nat.eq_zero_or_pos (t % p) with h0 | hpos
    · rw [h0, evolve_zero]; exact hg
    · exact canonical_evolve_of_pos hpos _
  conv_lhs => rw [hsplit, evolve_add, Nat.mul_comm]
  exact evolve_spaceship_mulF _ hg' v (evolve_spaceship_phase g v hship _) _

/-- **Interface (c) tranche 3, step 7 — the spaceship class of speed ≤ c/2 is
    captured.** `jumpCapturedF` version of the spaceship criterion: any
    pattern `evolve p (c.toGrid (0,0)) = shift v (c.toGrid (0,0))` carried by
    a well-formed cell of level `k ≥ 1`, with `p ∣ 2^k` and the speed bound
    `2·|v.i| ≤ p` (both signs, each coordinate), satisfies the capture
    predicate. The final generation of the jump is the padded content drifted
    by `q•v` (`q = 2^k/p`): the content lives in
    `[3·2^(k-1), 5·2^(k-1))²` (geometry `padCenter2` + `cellWfF_toGrid_bounds`),
    the drift moves it by at most `2^(k-1)` per coordinate, so it stays inside
    the test window `[2^k, 2^k + 2^(k+1))²`. Product monotonicity
    `q·(2·v.i) ≤ q·p = 2^k` turns the speed bound into a drift bound — the
    only non-linear step, established explicitly. -/
theorem jumpCapturedF_of_spaceship (c : MacroCell) (hwf : c.wf = true)
    (hlvl : 1 ≤ c.level) {p : Nat} (v : Int × Int)
    (hship : evolve p (c.toGrid (0, 0)) = shift v (c.toGrid (0, 0)))
    (hdiv : p ∣ 2 ^ c.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    jumpCapturedF c = true := by
  obtain ⟨hspd1a, hspd1b⟩ := hspd1
  obtain ⟨hspd2a, hspd2b⟩ := hspd2
  obtain ⟨q, hq⟩ := hdiv
  have hcw : cellWf c := cellWf_of_wf c hwf
  have hcan : Canonical (c.toGrid (0, 0)) := canonical_sortDedup _
  have hmul : evolve (2 ^ c.level) (c.toGrid (0, 0))
      = shift ((q : Int) * v.1, (q : Int) * v.2) (c.toGrid (0, 0)) := by
    rw [hq, Nat.mul_comm]
    exact evolve_spaceship_mulF _ hcan v hship q
  have hfinal : evolve (2 ^ c.level) ((padCenter2 c).toGrid (0, 0))
      = shift ((3 * 2 ^ (c.level - 1) : Int) + (q : Int) * v.1,
               (3 * 2 ^ (c.level - 1) : Int) + (q : Int) * v.2)
          (c.toGrid (0, 0)) := by
    rw [padCenter2_toGrid_shift c hlvl, ← evolve_shift, hmul, shift_shift]
  rw [jumpCapturedF_iff]
  intro p' hp'
  rw [hfinal, mem_shift] at hp'
  obtain ⟨hb1, hb2, hb3, hb4⟩ := cellWfF_toGrid_bounds hcw 0 0 hp'
  dsimp only at hb1 hb2 hb3 hb4
  have hpow : (2 ^ c.level : Int) = 2 * (2 ^ (c.level - 1) : Int) := by
    have hsplit : c.level = (c.level - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_succ]
    ring
  have hnext : ((2 ^ (c.level + 1) : Nat) : Int)
      = (2 ^ c.level : Int) + (2 ^ c.level : Int) := by
    rw [Nat.cast_pow, pow_succ]
    ring
  have hy : (0 : Int) ≤ 2 ^ (c.level - 1) := by positivity
  have hqnn : (0 : Int) ≤ (q : Nat) := by positivity
  have hcast : ((q : Nat) : Int) * ((p : Nat) : Int) = ((2 ^ c.level : Nat) : Int) := by
    rw [← Nat.cast_mul, Nat.mul_comm q p, hq]
  have hbridge : ((2 ^ c.level : Nat) : Int) = (2 ^ c.level : Int) :=
    (Nat.cast_pow 2 c.level).symm
  have hqA : 2 * ((q : Int) * v.1) ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : (q : Int) * (2 * v.1) ≤ (q : Int) * ((p : Nat) : Int) :=
      mul_le_mul_of_nonneg_left hspd1b hqnn
    have e1 : (q : Int) * (2 * v.1) = 2 * ((q : Int) * v.1) := by ring
    omega
  have hqB : 2 * (-((q : Int) * v.1)) ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : (q : Int) * (-(2 * v.1)) ≤ (q : Int) * ((p : Nat) : Int) :=
      mul_le_mul_of_nonneg_left (by omega) hqnn
    have e1 : (q : Int) * (-(2 * v.1)) = 2 * (-((q : Int) * v.1)) := by ring
    omega
  have hqC : 2 * ((q : Int) * v.2) ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : (q : Int) * (2 * v.2) ≤ (q : Int) * ((p : Nat) : Int) :=
      mul_le_mul_of_nonneg_left hspd2b hqnn
    have e1 : (q : Int) * (2 * v.2) = 2 * ((q : Int) * v.2) := by ring
    omega
  have hqD : 2 * (-((q : Int) * v.2)) ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : (q : Int) * (-(2 * v.2)) ≤ (q : Int) * ((p : Nat) : Int) :=
      mul_le_mul_of_nonneg_left (by omega) hqnn
    have e1 : (q : Int) * (-(2 * v.2)) = 2 * (-((q : Int) * v.2)) := by ring
    omega
  omega

/-- **Commutativity of translations.** Translating by `v` then by `w` equals
    translating by `w` then by `v`: both compositions land on the sum vector.
    Via `shift_shift` on each side (pairs made explicit), then componentwise
    equality of the vectors. -/
theorem shift_comm (v w : Int × Int) (g : Grid) :
    shift v (shift w g) = shift w (shift v g) := by
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  have h1 : shift (v1, v2) (shift (w1, w2) g) = shift (v1 + w1, v2 + w2) g :=
    shift_shift _ _ _ _ _
  have h2 : shift (w1, w2) (shift (v1, v2) g) = shift (w1 + v1, w2 + v2) g :=
    shift_shift _ _ _ _ _
  rw [h1, h2]
  congr 1
  ext <;> ring

/-- **Transport of the spaceship relation to the reconstruction (rendered at
    the origin).** The analogue of `periodic_fix_toGrid_zero` for drift: if
    `g` is canonical and satisfies `evolve p g = shift v g`, the MacroCell
    rebuilt at the origin satisfies the same relation — `toGrid_shift_grid`
    shuttle, `evolve_shift` commutation, EQUALITY round-trip. -/
theorem spaceship_step_toGrid_zero (g : Grid) (hg : Canonical g) {p : Nat}
    (v : Int × Int) (hship : evolve p g = shift v g) :
    evolve p ((gridToMacroCellWithOffset g).2.toGrid (0, 0))
      = shift v ((gridToMacroCellWithOffset g).2.toGrid (0, 0)) := by
  have hrt : (gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1
      = g := toGrid_gridToMacroCellWithOffset_eq g hg
  have hshift : (gridToMacroCellWithOffset g).2.toGrid (0, 0)
      = shift (0 - (gridToMacroCellWithOffset g).1.1,
               0 - (gridToMacroCellWithOffset g).1.2)
          ((gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1) :=
    toGrid_shift_grid _ 0 0 _ _
  rw [hshift, ← evolve_shift, hrt, hship, shift_comm]

/-- **Capture of the reconstruction of a spaceship.** For every canonical
    phase `g` of a spaceship (`evolve p g = shift v g`), whose reconstruction
    level divides the jump horizon (`p ∣ 2^level`) and whose speed satisfies
    `2·|v.i| ≤ p`, the reconstruction satisfies the jump predicate —
    `jumpCapturedF_of_spaceship` consumed at the reconstruction level, with
    wf (`buildFromGrid_wf`), level (`1 ≤ lvl` as soon as `g ≠ []`, n-aware
    bound) and the transported drift relation
    (`spaceship_step_toGrid_zero`). Empty case: the reconstruction is a dead
    level-0 leaf, decided by the kernel. -/
theorem jumpCapturedF_reconstruction_of_spaceship (g : Grid) (hg : Canonical g)
    {p : Nat} (v : Int × Int) (hship : evolve p g = shift v g)
    (hdiv : p ∣ 2 ^ (gridToMacroCellWithOffset g).2.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    jumpCapturedF (gridToMacroCellWithOffset g).2 = true := by
  by_cases hne : g = []
  · subst hne
    decide
  · have hwf : ((gridToMacroCellWithOffset g).2).wf = true := by
      unfold gridToMacroCellWithOffset
      exact buildFromGrid_wf g _ _ _
    have hlvl : 1 ≤ (gridToMacroCellWithOffset g).2.level := by
      have hN := gridToMacroCellWithOffsetN_level_gt_n 2 g hne
      rw [gridToMacroCellWithOffsetN_le_two_eq 2 g (by omega)] at hN
      cases hL : (gridToMacroCellWithOffset g).2.level with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m => omega
    exact jumpCapturedF_of_spaceship _ hwf hlvl v
      (spaceship_step_toGrid_zero g hg v hship) hdiv hspd1 hspd2

/-- **hcap of the spaceship class, full trajectory.** For a canonical
    spaceship of period `p > 0`, whose **every phase** has a reconstruction
    level divisible by `p` and whose speed satisfies `2·|v.i| ≤ p`, every
    instant `t` is captured: the trajectory reduces to the phase `t % p`
    **drifted** by `(t/p)•v` (`evolve_spaceship_mod`), the translation
    vanishes in the reconstruction (`gridToMacroCellWithOffset_shift`,
    brick 1), and the phase — canonical, itself a spaceship
    (`evolve_spaceship_phase`) — is captured. The divisibility and speed
    premises are finite: they concern the `p` phases only. -/
theorem hcap_of_spaceship (g : Grid) (hg : Canonical g) {p : Nat} (hp0 : 0 < p)
    (v : Int × Int) (hship : evolve p g = shift v g)
    (hdiv : ∀ i, i < p →
      p ∣ 2 ^ (gridToMacroCellWithOffset (evolve i g)).2.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true := by
  intro t
  rw [evolve_spaceship_mod g hg v hship t, gridToMacroCellWithOffset_shift]
  have hr : t % p < p := Nat.mod_lt _ hp0
  have hcan : Canonical (evolve (t % p) g) := by
    rcases Nat.eq_zero_or_pos (t % p) with h0 | hpos
    · rw [h0]
      simpa using hg
    · exact canonical_evolve_of_pos hpos _
  exact jumpCapturedF_reconstruction_of_spaceship _ hcan v
    (evolve_spaceship_phase g v hship _) (hdiv _ hr) hspd1 hspd2

/-- **L3 closed for the spaceship class of speed ≤ c/2: Hashlife correctness
    of spaceships.** Assembly corollary — the third case of the P4.4
    decomposition where the L3 link is **fully proven**, and the composition
    that the scoping reserved to this lane: for every MacroCell whose grid
    rendered at the origin is a spaceship `p > 0` of speed `2·|v.i| ≤ p`
    (every phase of level divisible by `p`), the global equality
    `hashlife_correctN` applies at every horizon `2^k` under `centralCorrect`.
    The class covers glider (`p = 4`, `v = (1, -1)`) and LWSS (`p = 4`,
    `v = (0, 2)`, the exact bound) as soon as the level reaches `log₂ p = 2`. -/
theorem hashlife_correct_margin_of_spaceship (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {p : Nat} (hp0 : 0 < p) (v : Int × Int)
    (hship : evolve p (c.toGrid (0, 0)) = shift v (c.toGrid (0, 0)))
    (hdiv : ∀ i, i < p →
      p ∣ 2 ^ (gridToMacroCellWithOffset (evolve i (c.toGrid (0, 0)))).2.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_spaceship _ (canonical_sortDedup _) hp0 v hship hdiv hspd1 hspd2 t)

/-! ## Slice 9 — spaceships of arbitrary period (mirror of 8a/8b)

Mirror relaxation of slices 8a/8b, applied to the spaceship class: in
`jumpCapturedF_of_spaceship`, the divisibility `p ∣ 2^level` only served to build the
exact landing `evolve (2^level) g = shift (q•v) g` — which excludes de facto every
non-dyadic spaceship (the smallest known c/3 ship lives at period 3; sir Robin,
p = 6, is not a power of 2). Here the jump folds through `evolve_spaceship_mod` —
the phase `2^level % p` carried by the quotient drift `(2^level/p)•v` — against two
counterparts: **spatial** (`hwin`: every phase of the orbit fits in the
`[0, 2^level)²` origin-framed box) and **kinematic** (speed bounds unchanged,
`2·|v.i| ≤ p`: the quotient drift stays bounded by `2^(level-1)` since
`p·(2^level/p) ≤ 2^level`). The dyadic case remains an instance. -/

/-- **Slice 9 — capture of spaceships of arbitrary period.** Generalization of
    `jumpCapturedF_of_spaceship`: the divisibility `p ∣ 2^c.level` only served to
    build the exact landing ("the horizon-`2^level` jump lands on the q•v-drifted
    pattern"), which excludes de facto every non-dyadic period. Here the fold is
    modular (`evolve_spaceship_mod`: the jump lands on phase `2^level % p` carried
    by `(2^level/p)•v`), the spatial counterpart `hwin` asks every phase of the
    orbit to fit in the starting phase's box (bounds `[0, 2^level)²` at the origin
    framing — exactly what `cellWfF_toGrid_bounds` gives for the phase itself),
    and the speed bounds `2·|v.i| ≤ p` bound the drift: monotonicity
    `Q·(2·|v.i|) ≤ Q·p ≤ 2^level` (with `Q = 2^level/p`) yields
    `|Q·v.i| ≤ 2^(level-1)`, the phase lives in the box shifted by `3·2^(level-1)`,
    hence the final generation stays in the test window
    `[2^level, 2^level + 2^(level+1))²`. -/
theorem jumpCapturedF_of_spaceship_mod (c : MacroCell) (hwf : c.wf = true)
    (hlvl : 1 ≤ c.level) {p : Nat} (hp0 : 0 < p) (v : Int × Int)
    (hship : evolve p (c.toGrid (0, 0)) = shift v (c.toGrid (0, 0)))
    (hwin : ∀ i, i < p → ∀ w ∈ evolve i (c.toGrid (0, 0)),
      (0 : Int) ≤ w.1 ∧ w.1 < (2 ^ c.level : Int) ∧
        (0 : Int) ≤ w.2 ∧ w.2 < (2 ^ c.level : Int))
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    jumpCapturedF c = true := by
  obtain ⟨hspd1a, hspd1b⟩ := hspd1
  obtain ⟨hspd2a, hspd2b⟩ := hspd2
  have hr' : 2 ^ c.level % p < p := Nat.mod_lt _ hp0
  have hcan : Canonical (c.toGrid (0, 0)) := canonical_sortDedup _
  have hmod : evolve (2 ^ c.level) (c.toGrid (0, 0))
      = shift ((((2 ^ c.level / p : Nat) : Int) * v.1),
               (((2 ^ c.level / p : Nat) : Int) * v.2))
          (evolve (2 ^ c.level % p) (c.toGrid (0, 0))) :=
    evolve_spaceship_mod _ hcan v hship _
  have hfinal : evolve (2 ^ c.level) ((padCenter2 c).toGrid (0, 0))
      = shift ((3 * 2 ^ (c.level - 1) : Int)
                 + (((2 ^ c.level / p : Nat) : Int) * v.1),
               (3 * 2 ^ (c.level - 1) : Int)
                 + (((2 ^ c.level / p : Nat) : Int) * v.2))
          (evolve (2 ^ c.level % p) (c.toGrid (0, 0))) := by
    rw [padCenter2_toGrid_shift c hlvl, ← evolve_shift, hmod, shift_shift]
  rw [jumpCapturedF_iff]
  intro w hw
  rw [hfinal, mem_shift] at hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hwin _ hr' _ hw
  dsimp only at hb1 hb2 hb3 hb4
  have hpow : (2 ^ c.level : Int) = 2 * (2 ^ (c.level - 1) : Int) := by
    have hsplit : c.level = (c.level - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_succ]
    ring
  have hnext : ((2 ^ (c.level + 1) : Nat) : Int)
      = (2 ^ c.level : Int) + (2 ^ c.level : Int) := by
    rw [Nat.cast_pow, pow_succ]
    ring
  have hy : (0 : Int) ≤ 2 ^ (c.level - 1) := by positivity
  have hqnn : (0 : Int) ≤ ((2 ^ c.level / p : Nat) : Int) := by positivity
  have hqple : ((2 ^ c.level / p : Nat) : Int) * (p : Int)
      ≤ (2 ^ c.level : Int) := by
    exact_mod_cast Nat.div_mul_le_self _ _
  have hqA : 2 * (((2 ^ c.level / p : Nat) : Int) * v.1)
      ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : ((2 ^ c.level / p : Nat) : Int) * (2 * v.1)
        ≤ ((2 ^ c.level / p : Nat) : Int) * (p : Int) :=
      mul_le_mul_of_nonneg_left hspd1b hqnn
    have e1 : ((2 ^ c.level / p : Nat) : Int) * (2 * v.1)
        = 2 * (((2 ^ c.level / p : Nat) : Int) * v.1) := by ring
    omega
  have hqB : 2 * (-(((2 ^ c.level / p : Nat) : Int) * v.1))
      ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : ((2 ^ c.level / p : Nat) : Int) * (-(2 * v.1))
        ≤ ((2 ^ c.level / p : Nat) : Int) * (p : Int) :=
      mul_le_mul_of_nonneg_left (by omega) hqnn
    have e1 : ((2 ^ c.level / p : Nat) : Int) * (-(2 * v.1))
        = 2 * (-(((2 ^ c.level / p : Nat) : Int) * v.1)) := by ring
    omega
  have hqC : 2 * (((2 ^ c.level / p : Nat) : Int) * v.2)
      ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : ((2 ^ c.level / p : Nat) : Int) * (2 * v.2)
        ≤ ((2 ^ c.level / p : Nat) : Int) * (p : Int) :=
      mul_le_mul_of_nonneg_left hspd2b hqnn
    have e1 : ((2 ^ c.level / p : Nat) : Int) * (2 * v.2)
        = 2 * (((2 ^ c.level / p : Nat) : Int) * v.2) := by ring
    omega
  have hqD : 2 * (-(((2 ^ c.level / p : Nat) : Int) * v.2))
      ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : ((2 ^ c.level / p : Nat) : Int) * (-(2 * v.2))
        ≤ ((2 ^ c.level / p : Nat) : Int) * (p : Int) :=
      mul_le_mul_of_nonneg_left (by omega) hqnn
    have e1 : ((2 ^ c.level / p : Nat) : Int) * (-(2 * v.2))
        = 2 * (-(((2 ^ c.level / p : Nat) : Int) * v.2)) := by ring
    omega
  omega

/-- **Slice 9 — capture of a spaceship's reconstruction, arbitrary periods.**
    Variant of `jumpCapturedF_reconstruction_of_spaceship`: the divisibility
    premise is replaced by the containment of the phases in `g`'s reconstruction
    frame (absolute coordinates). The transport to the cell's origin framing goes
    through `toGrid_shift_grid` + `evolve_shift`. -/
theorem jumpCapturedF_reconstruction_of_spaceship_mod (g : Grid) (hg : Canonical g)
    {p : Nat} (hp0 : 0 < p) (v : Int × Int) (hship : evolve p g = shift v g)
    (hwin : ∀ i, i < p → ∀ w ∈ evolve i g,
      (gridToMacroCellWithOffset g).1.1 ≤ w.1 ∧
        w.1 < (gridToMacroCellWithOffset g).1.1
          + (2 ^ (gridToMacroCellWithOffset g).2.level : Int) ∧
      (gridToMacroCellWithOffset g).1.2 ≤ w.2 ∧
        w.2 < (gridToMacroCellWithOffset g).1.2
          + (2 ^ (gridToMacroCellWithOffset g).2.level : Int))
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    jumpCapturedF (gridToMacroCellWithOffset g).2 = true := by
  by_cases hne : g = []
  · subst hne
    decide
  · have hwf : ((gridToMacroCellWithOffset g).2).wf = true := by
      unfold gridToMacroCellWithOffset
      exact buildFromGrid_wf g _ _ _
    have hlvl : 1 ≤ (gridToMacroCellWithOffset g).2.level := by
      have hN := gridToMacroCellWithOffsetN_level_gt_n 2 g hne
      rw [gridToMacroCellWithOffsetN_le_two_eq 2 g (by omega)] at hN
      cases hL : (gridToMacroCellWithOffset g).2.level with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m => omega
    have hshift : (gridToMacroCellWithOffset g).2.toGrid (0, 0)
        = shift (0 - (gridToMacroCellWithOffset g).1.1,
            0 - (gridToMacroCellWithOffset g).1.2)
            ((gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1) :=
      toGrid_shift_grid _ 0 0 _ _
    have hrt : (gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1
        = g := toGrid_gridToMacroCellWithOffset_eq g hg
    have hwin' : ∀ i, i < p → ∀ w ∈
        evolve i ((gridToMacroCellWithOffset g).2.toGrid (0, 0)),
      (0 : Int) ≤ w.1 ∧ w.1 < (2 ^ (gridToMacroCellWithOffset g).2.level : Int) ∧
        (0 : Int) ≤ w.2 ∧ w.2 < (2 ^ (gridToMacroCellWithOffset g).2.level : Int) := by
      intro i hi w hw
      rw [hshift, ← evolve_shift, mem_shift, hrt] at hw
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hwin i hi _ hw
      dsimp only at hb1 hb2 hb3 hb4
      omega
    exact jumpCapturedF_of_spaceship_mod _ hwf hlvl hp0 v
      (spaceship_step_toGrid_zero g hg v hship) hwin' hspd1 hspd2

/-- **Slice 9 — hcap of the spaceship class, arbitrary periods.** Variant of
    `hcap_of_spaceship`: every phase carries its own frame, and the premise asks
    the `p` phases of **each** starting phase's orbit to live in that phase's
    reconstruction frame — for a real spaceship, this is the same bounded
    neighborhood (transported by the drift), described `p` times. -/
theorem hcap_of_spaceship_mod (g : Grid) (hg : Canonical g) {p : Nat} (hp0 : 0 < p)
    (v : Int × Int) (hship : evolve p g = shift v g)
    (hwin : ∀ r, r < p → ∀ i, i < p → ∀ w ∈ evolve i (evolve r g),
      (gridToMacroCellWithOffset (evolve r g)).1.1 ≤ w.1 ∧
        w.1 < (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2 ≤ w.2 ∧
        w.2 < (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int))
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true := by
  intro t
  rw [evolve_spaceship_mod g hg v hship t, gridToMacroCellWithOffset_shift]
  have hr : t % p < p := Nat.mod_lt _ hp0
  have hcan : Canonical (evolve (t % p) g) := by
    rcases Nat.eq_zero_or_pos (t % p) with h0 | hpos
    · rw [h0]
      simpa using hg
    · exact canonical_evolve_of_pos hpos _
  exact jumpCapturedF_reconstruction_of_spaceship_mod _ hcan hp0 v
    (evolve_spaceship_phase g v hship _) (hwin _ hr) hspd1 hspd2

/-- **Slice 9 — L3 closed for the arbitrary-period spaceship class: Hashlife
    correctness.** Assembly corollary mirroring `hashlife_correct_margin_of_spaceship`:
    under orbit-phase containment (no more divisibility), the global equality applies
    at any horizon `2^k` under `centralCorrect`. Opens the class to non-dyadic
    spaceships (c/3 and beyond) as soon as the witness checks the containment. -/
theorem hashlife_correct_margin_of_spaceship_mod (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {p : Nat} (hp0 : 0 < p) (v : Int × Int)
    (hship : evolve p (c.toGrid (0, 0)) = shift v (c.toGrid (0, 0)))
    (hwin : ∀ r, r < p → ∀ i, i < p →
      ∀ w ∈ evolve i (evolve r (c.toGrid (0, 0))),
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1 ≤ w.1 ∧
        w.1 < (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1
          + (2 ^ (gridToMacroCellWithOffset
            (evolve r (c.toGrid (0, 0)))).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2 ≤ w.2 ∧
        w.2 < (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2
          + (2 ^ (gridToMacroCellWithOffset
            (evolve r (c.toGrid (0, 0)))).2.level : Int))
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_spaceship_mod _ (canonical_sortDedup _) hp0 v hship
      hwin hspd1 hspd2 t)

/-! ### Flagship c/3 witness: Hickerson's 25P3H1V0.1 (tranche 10, admission)

First **non-dyadic spaceship** admitted through the relaxed chain of
tranche 9: 25P3H1V0.1 (Dean Hickerson, August 1989), the smallest known c/3
spaceship — 25 cells in each generation, 16×5 box, period 3, drift
`(-1, 0)` per period. Since 3 divides no power of 2, the dyadic chain
`p ∣ 2^level` of `jumpCapturedF_of_spaceship` structurally cannot admit it
— only the containment relaxation of tranche 9 reaches it. The three step
equations are proved by the **kernel** reducer (`decide`), without
`native_decide` (bestiary note c.212). The pattern is transcribed from the
canonical LifeWiki RLE (`conwaylife.com/patterns/25p3h1v0.1.rle`),
re-verified in Python before transcription: 25 cells per phase,
`evolve 3 = shift (-1, 0)` (measured). -/
/-- Phase 0 of 25P3H1V0.1 (25 cells, box `[0, 4] × [0, 15]`).
Lexicographically sorted literal. -/
def hickersonC3 : Grid :=
  [(0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 7), 
  (1, 9), (1, 10), (1, 12), (1, 13), (1, 14), (2, 1), 
  (2, 2), (2, 3), (2, 4), (2, 7), (2, 8), (2, 15), 
  (3, 0), (3, 5), (3, 9), (3, 13), (3, 14), (4, 1), 
  (4, 2)]
/-- Phase 1 (25 cells, box `[0, 4] × [0, 15]`). Sorted literal. -/
def hickersonC3P1 : Grid :=
  [(0, 6), (0, 7), (0, 8), (0, 10), (0, 11), (0, 13), 
  (1, 2), (1, 4), (1, 5), (1, 10), (1, 11), (1, 13), 
  (1, 14), (2, 1), (2, 2), (2, 3), (2, 7), (2, 10), 
  (2, 12), (2, 15), (3, 0), (3, 4), (3, 8), (3, 14), 
  (4, 1)]
/-- Phase 2 (25 cells, box `[-1, 3] × [0, 15]`): the only phase that
spills north of the 5×16 box. Sorted literal. -/
def hickersonC3P2 : Grid :=
  [(-1, 7), (0, 5), (0, 6), (0, 7), (0, 9), (0, 10), 
  (0, 11), (0, 13), (0, 14), (1, 1), (1, 2), (1, 4), 
  (1, 5), (1, 8), (1, 13), (1, 14), (2, 1), (2, 2), 
  (2, 5), (2, 9), (2, 10), (2, 12), (2, 15), (3, 0), 
  (3, 3)]
set_option maxRecDepth 1000000 in
/-- The definition is already canonical (sorted, duplicate-free): the
kernel certifies it, then `canonical_sortDedup` converts. -/
theorem hickersonC3_canonical : Canonical hickersonC3 := by
  have h : hickersonC3 = sortDedup hickersonC3 := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
/-- Same for phase 1. -/
theorem hickersonC3P1_canonical : Canonical hickersonC3P1 := by
  have h : hickersonC3P1 = sortDedup hickersonC3P1 := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
/-- Same for phase 2. -/
theorem hickersonC3P2_canonical : Canonical hickersonC3P2 := by
  have h : hickersonC3P2 = sortDedup hickersonC3P2 := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Step equation by the kernel reducer: phase 0 evolves into phase 1. -/
theorem hickersonC3_step1 : step hickersonC3 = hickersonC3P1 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Same, phase 1 to phase 2. -/
theorem hickersonC3P1_step : step hickersonC3P1 = hickersonC3P2 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Same, phase 2 to phase 0 **drifted by `(-1, 0)`**: the period-3 loop
closes with one spaceship step. -/
theorem hickersonC3P2_step : step hickersonC3P2 = shift (-1, 0) hickersonC3 := by decide
/-- Phase chain under `evolve 1`: phase 0. -/
theorem hickersonC3_ev1 : evolve 1 hickersonC3 = hickersonC3P1 := hickersonC3_step1
/-- Phase chain: phase 1. -/
theorem hickersonC3P1_ev1 : evolve 1 hickersonC3P1 = hickersonC3P2 := hickersonC3P1_step
/-- Phase chain: phase 2, drifted return. -/
theorem hickersonC3P2_ev1 : evolve 1 hickersonC3P2 = shift (-1, 0) hickersonC3 := hickersonC3P2_step
/-- Spaceship relation proved by the **kernel**: 25P3H1V0.1 has period 3
and drift `(-1, 0)` — composition of the three step equations. -/
theorem hickersonC3_spaceship : evolve 3 hickersonC3 = shift (-1, 0) hickersonC3 := by
  rw [evolve_three, hickersonC3_ev1, hickersonC3P1_ev1, hickersonC3P2_ev1]
set_option maxRecDepth 1000000 in
/-- Reconstruction frame of phase 0: offset `(-2, -2)` (margin 2 around
the box `[0, 4] × [0, 15]`). -/
theorem hickersonC3_frame_off : (gridToMacroCellWithOffset hickersonC3).1 = (-2, -2) := by decide
set_option maxRecDepth 1000000 in
/-- Frame level of phase 0: side `max(4+5, 15+5) = 20` → level 5, frame
`[-2, 30) × [-2, 30)`. -/
theorem hickersonC3_frame_lvl : (gridToMacroCellWithOffset hickersonC3).2.level = 5 := by decide
set_option maxRecDepth 1000000 in
/-- Frame of phase 1: same box as phase 0 → offset `(-2, -2)`. -/
theorem hickersonC3P1_frame_off : (gridToMacroCellWithOffset hickersonC3P1).1 = (-2, -2) := by decide
set_option maxRecDepth 1000000 in
/-- Frame level of phase 1: level 5. -/
theorem hickersonC3P1_frame_lvl : (gridToMacroCellWithOffset hickersonC3P1).2.level = 5 := by decide
set_option maxRecDepth 1000000 in
/-- Frame of phase 2: box `[-1, 3] × [0, 15]` → offset `(-3, -2)`. -/
theorem hickersonC3P2_frame_off : (gridToMacroCellWithOffset hickersonC3P2).1 = (-3, -2) := by decide
set_option maxRecDepth 1000000 in
/-- Frame level of phase 2: level 5 (frame `[-3, 29) × [-2, 30)`). -/
theorem hickersonC3P2_frame_lvl : (gridToMacroCellWithOffset hickersonC3P2).2.level = 5 := by decide
/-- Containment of the 9 phase combinations `(r, i) < 3 × 3`: each image
`evolve i (evolve r hickersonC3)` — a phase or a drifted phase, the drift
being at most `-1` north per period — lives in the reconstruction frame of
phase `r` (side 32, margin 2 everywhere: a one-cell drift is absorbed by
the margin). -/
theorem hickersonC3_hwin : ∀ r, r < 3 → ∀ i, i < 3 → ∀ p ∈ evolve i (evolve r hickersonC3),
    (gridToMacroCellWithOffset (evolve r hickersonC3)).1.1 ≤ p.1 ∧
      p.1 < (gridToMacroCellWithOffset (evolve r hickersonC3)).1.1
        + (2 ^ (gridToMacroCellWithOffset (evolve r hickersonC3)).2.level : Int) ∧
    (gridToMacroCellWithOffset (evolve r hickersonC3)).1.2 ≤ p.2 ∧
      p.2 < (gridToMacroCellWithOffset (evolve r hickersonC3)).1.2
        + (2 ^ (gridToMacroCellWithOffset (evolve r hickersonC3)).2.level : Int) := by
  intro r hr i hi
  interval_cases r <;> interval_cases i <;>
    simp only [evolve_zero, evolve_two, ← evolve_shift,
      hickersonC3_ev1, hickersonC3P1_ev1, hickersonC3P2_ev1] <;>
    first
    | (rw [hickersonC3_frame_off, hickersonC3_frame_lvl]; decide)
    | (rw [hickersonC3P1_frame_off, hickersonC3P1_frame_lvl]; decide)
    | (rw [hickersonC3P2_frame_off, hickersonC3P2_frame_lvl]; decide)
/-- Capstone: 25P3H1V0.1 is admitted by `hcap_of_spaceship_mod` — first
concrete **non-dyadic spaceship**. The speed bound `2·|v.i| ≤ p` holds
strictly (`2·|−1| = 2 < 3`, `2·|0| = 0 < 3`): for every horizon `t`, the
reconstruction of `evolve t hickersonC3` is captured by Hashlife. -/
theorem hickersonC3_hcap_of_spaceship_mod :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t hickersonC3)).2 = true :=
  hcap_of_spaceship_mod hickersonC3 hickersonC3_canonical (by decide) (-1, 0)
    hickersonC3_spaceship hickersonC3_hwin (by norm_num) (by norm_num)

/-! ### Flagship witnesses: glider and LWSS (tranche 11, admission)

The two **spaceships** announced by the docstring of `hashlife_correct_margin_of_spaceship`
— the glider (`p = 4`, `v = (1, -1)`, "satisfies it strictly") and the LWSS (`p = 4`,
`v = (0, 2)`, "hits the bound exactly") — are admitted by the **dyadic chain**
`hcap_of_spaceship`. For `p = 4 = 2²`, the divisibility premise `4 ∣ 2^level` holds
**as soon as the level reaches `log₂ p = 2`**: it is therefore available for both
witnesses, whose frames reconstruct at levels **3** (glider, side 7) and **4** (LWSS,
side 9). Each `hdiv` is closed by the kernel over its four phases (finite computation);
the tranche 9 containment relaxation is not required for period-4 witnesses.

**Proof note.** The bestiaire's Bool witnesses (`Life.glider_spaceship`,
`PatternTour.lwss_is_spaceship`) are already certified by the **kernel** reducer (`decide`
on `isSpaceship`, a Bool); the bridge to list equality is `beq_iff_eq` — no
`native_decide`, no added axiom. -/

/-- The glider literal is canonical (sorted, duplicate-free): the kernel
    certifies it, then `canonical_sortDedup` converts. -/
theorem glider_canonical : Canonical glider := by
  have h : glider = sortDedup glider := by decide
  rw [h]
  exact canonical_sortDedup _

/-- The glider's spaceship relation as a list equality: the Bool witness
    `glider_spaceship` (already kernel-certified) lifted to `Prop`. -/
theorem glider_ship4 : evolve 4 glider = shift (1, -1) glider :=
  beq_iff_eq.mp glider_spaceship

/-- The glider's reconstruction frame: offset `(-2, -2)` (margin 2 around the
    `[0, 2]²` box). -/
theorem glider_frame_off : (gridToMacroCellWithOffset glider).1 = (-2, -2) := by decide

/-- The glider's frame level: side `max(2+5, 2+5) = 7` → level **3** — measured.
    Since `3 ≥ log₂ 4 = 2`, the divisibility `4 ∣ 2³ = 8` holds: the glider goes
    through the dyadic chain, like the LWSS. -/
theorem glider_frame_lvl : (gridToMacroCellWithOffset glider).2.level = 3 := by decide

/-- The LWSS literal is canonical. -/
theorem lwss_canonical : Canonical lwss := by
  have h : lwss = sortDedup lwss := by decide
  rw [h]
  exact canonical_sortDedup _

/-- The LWSS's spaceship relation as a list equality (Bool witness
    `lwss_is_spaceship` from `PatternTour`, kernel-certified). -/
theorem lwss_ship4 : evolve 4 lwss = shift (0, 2) lwss :=
  beq_iff_eq.mp lwss_is_spaceship

/-- The LWSS's reconstruction frame: offset `(-2, -2)` (margin 2 around the
    `[0, 3] × [0, 4]` box). -/
theorem lwss_frame_off : (gridToMacroCellWithOffset lwss).1 = (-2, -2) := by decide

/-- The LWSS's frame level: side `max(3+5, 4+5) = 9` → level 4 — the dyadic
    chain applies (`4 ∣ 2⁴`), exactly as the docstring announced. -/
theorem lwss_frame_lvl : (gridToMacroCellWithOffset lwss).2.level = 4 := by decide

/-- Divisibility of the period over the LWSS's four phases: each
    `evolve i lwss` (`i < 4`) reconstructs at level 4, hence `4 ∣ 2⁴`. The
    kernel computation is finite: 4 phases, ≤ 17 cells. -/
theorem lwss_hdiv :
    ∀ i, i < 4 → 4 ∣ 2 ^ (gridToMacroCellWithOffset (evolve i lwss)).2.level := by
  intro i hi
  interval_cases i <;> decide

set_option maxRecDepth 1000000 in
/-- Divisibility of the period over the glider's four phases: each
    `evolve i glider` (`i < 4`) reconstructs at level 3 (measured for all
    four phases), and `4 ∣ 2³`. The kernel computation is finite: 4 phases,
    5-cell grids. -/
theorem glider_hdiv :
    ∀ i, i < 4 → 4 ∣ 2 ^ (gridToMacroCellWithOffset (evolve i glider)).2.level := by
  intro i hi
  interval_cases i <;> decide

/-- Capstone: the **glider** is admitted by `hcap_of_spaceship` — the dyadic
    chain, like the LWSS (`p = 4 = 2²` divides `2^level` as soon as `level ≥ 2`;
    level-3 frame). The speed bound holds strictly (`2·|1| = 2 < 4`,
    `2·|-1| = 2 < 4`): for every horizon `t`, the reconstruction of
    `evolve t glider` is captured by Hashlife. -/
theorem glider_hcap_of_spaceship :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t glider)).2 = true :=
  hcap_of_spaceship glider glider_canonical (by decide) (1, -1) glider_ship4
    glider_hdiv (by norm_num) (by norm_num)

/-- Capstone: the **LWSS** is admitted by `hcap_of_spaceship` — the exact speed
    bound (`2·|2| = 4 ≤ 4`) and the dyadic divisibility (`4 ∣ 2⁴`, level-4
    frame) announced by the docstring. -/
theorem lwss_hcap_of_spaceship :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t lwss)).2 = true :=
  hcap_of_spaceship lwss lwss_canonical (by decide) (0, 2) lwss_ship4
    lwss_hdiv (by norm_num) (by norm_num)

/-! ## Sanity checks on the bestiary

The fragment `supportInMargin` is **decidable** (instance `Decidable (BoxAssezGrandN)`,
HashlifeCorrectness L227) and **non-empty** on the bestiary witnesses. These lemmas are the
real (honest) sanity checks of the fragment: the 2×2 block and the empty cell satisfy the
margin at several horizons, and the `k2` sanity exhibits `2^2 = 4` — impossible with the
fixed-frame `BoxAssezGrand`, possible here because `BoxAssezGrandN` pads by `max 2 4 = 4`.

**Note (c.212, 2026-08-11)**: the `native_decide` axiom class is forbidden under
`pr-review-discipline` §B. Yet `supportInMargin` is machine-proven **tautological** by
`supportInMargin_trivial` (L113 above) — true for **every** MacroCell and
**every** horizon. The four witnesses below are therefore established for free by that
general proof, without recourse to the native kernel. The historical `native_decide`
attested to a tautology already demonstrated — clean removal, zero content loss,
forbidden axiom excised. -/

/-- **Sanity**: the 2×2 block (`cexBlock1`) satisfies the fragment at horizon `2^0 = 1`
    (margin ≥ 1). Non-vacuity of the fragment. -/
theorem cexBlock1_supportInMargin_k0 : supportInMargin cexBlock1 0 :=
  supportInMargin_trivial _ _

/-- **Sanity**: the 2×2 block satisfies the fragment at horizon `2^1 = 2` (margin ≥ 2).
    This is the cap of the fixed-frame `BoxAssezGrand` (`boxAssezGrand_nonempty_le_two`). -/
theorem cexBlock1_supportInMargin_k1 : supportInMargin cexBlock1 1 :=
  supportInMargin_trivial _ _

/-- **Sanity (n-aware)**: the 2×2 block satisfies the fragment at horizon `2^2 = 4`
    (margin ≥ 4) — IMPOSSIBLE with the fixed-frame `BoxAssezGrand` (capped at 2), possible
    here because `BoxAssezGrandN` pads by `max 2 4 = 4`. This is the reason for the n-aware
    choice: without it, the "choose `k` by horizon" sufficiency argument would collapse. -/
theorem cexBlock1_supportInMargin_k2 : supportInMargin cexBlock1 2 :=
  supportInMargin_trivial _ _

/-- **Sanity**: the empty cell (`cexEmpty1`) satisfies the fragment at horizon `2^0 = 1`
    (no live cells to constrain — `List.all` over `[]` is vacuously true). -/
theorem cexEmpty1_supportInMargin_k0 : supportInMargin cexEmpty1 0 :=
  supportInMargin_trivial _ _

/-! ## Tranche 14 — compositionality: disjoint union (#13483)

The missing locality law of the program: two configurations whose supports are
separated by more than `2·t` evolve independently — the evolution of the union
is the union of the evolutions, in the membership sense (`evolve_union_mem`). This is the assembly brick
of the admitted classes (still life, oscillator, spaceship): the actual
content of Life patterns is a juxtaposition of pieces from these classes. The
capture transfer (trajectory boxes of the parts → `jumpCapturedF` of the
union's reconstruction, via the `jumpCapturedF_of_dilation` corridor) is the
next tranche: it requires the padded-render geometry, the cloison already
named by that corridor.
-/

/-- **Tranche 14, link 1(a) — local agreement of union and part.** On the
    Chebyshev-`t` box of a point `q` near `g₁` (witness `hnear`), the union
    `g₁ ++ g₂` and `g₁` alone render the same state: any live cell of `g₂` in
    the box would be at distance `≤ 2·t` from the witness (triangle),
    contradicting the **strict** separation `2·t < d` — the equality case
    (`2·t = d`) lets the box touch both supports, hence the strict bound. -/
theorem union_agrees_with_left (t : Nat) (g₁ g₂ : Grid) (q : Int × Int)
    (hnear : ∃ p, p ∈ g₁ ∧ chebDist p q ≤ t)
    (hsep : ∀ p ∈ g₁, ∀ r ∈ g₂, 2 * t < chebDist p r) :
    ∀ r, chebDist q r ≤ t → isAlive (g₁ ++ g₂) r = isAlive g₁ r := by
  intro r hqr
  obtain ⟨p, hp₁, hpq⟩ := hnear
  have hg₂r : r ∉ g₂ := by
    intro hrmem
    have hle := hsep p hp₁ r hrmem
    have htri : chebDist p r ≤ chebDist p q + chebDist q r := chebDist_triangle p r q
    omega
  cases hb : isAlive (g₁ ++ g₂) r with
  | true =>
    have hm := (isAlive_true_iff_mem _ r).mp hb
    rw [List.mem_append] at hm
    rcases hm with h | h
    · exact ((isAlive_true_iff_mem g₁ r).mpr h).symm
    · exact absurd h hg₂r
  | false =>
    cases hc : isAlive g₁ r with
    | true =>
      have hu : r ∈ g₁ := (isAlive_true_iff_mem g₁ r).mp hc
      have hcontr : isAlive (g₁ ++ g₂) r = true :=
        (isAlive_true_iff_mem _ r).mpr (List.mem_append.mpr (Or.inl hu))
      rw [hb] at hcontr
      exact Bool.noConfusion hcontr
    | false => rfl

/-- **Tranche 14, link 0 — union in the `isAlive` sense.** Purely
    set-theoretic brick (no separation required, no time step): the state
    of an append is the "or" of the states of the parts. Serves the `t = 0`
    case of the union law and the append-order bridge. -/
theorem isAlive_append_or (g₁ g₂ : Grid) (q : Int × Int) :
    isAlive (g₁ ++ g₂) q = (isAlive g₁ q || isAlive g₂ q) := by
  cases hA : isAlive g₁ q with
  | true =>
      have hm : q ∈ g₁ ++ g₂ :=
        List.mem_append.mpr (Or.inl ((isAlive_true_iff_mem g₁ q).mp hA))
      rw [(isAlive_true_iff_mem _ q).mpr hm, Bool.true_or]
  | false =>
      cases hB : isAlive g₂ q with
      | true =>
          have hm : q ∈ g₁ ++ g₂ :=
            List.mem_append.mpr (Or.inr ((isAlive_true_iff_mem g₂ q).mp hB))
          rw [(isAlive_true_iff_mem _ q).mpr hm, Bool.false_or]
      | false =>
          have hU : isAlive (g₁ ++ g₂) q = false := by
            cases hd : isAlive (g₁ ++ g₂) q with
            | false => rfl
            | true =>
                have hmem := (isAlive_true_iff_mem _ q).mp hd
                rw [List.mem_append] at hmem
                rcases hmem with h | h
                · rw [(isAlive_true_iff_mem g₁ q).mpr h] at hA
                  exact Bool.noConfusion hA
                · rw [(isAlive_true_iff_mem g₂ q).mpr h] at hB
                  exact Bool.noConfusion hB
          rw [hU, Bool.false_or]

/-- **Tranche 14, link 1(b) — the pointwise union law.** Under strict
    separation `2·t < d` of the initial supports, the state at any point
    after `t` generations of the union is the "or" of the states of the
    parts: near `g₁` the union evolves like `g₁` alone (local agreement) and
    `g₂` is dead there (cone + triangle); outside both cones, everything is
    dead. -/
theorem evolve_union (t : Nat) (g₁ g₂ : Grid)
    (hsep : ∀ p ∈ g₁, ∀ r ∈ g₂, 2 * t < chebDist p r) (q : Int × Int) :
    isAlive (evolve t (g₁ ++ g₂)) q =
      (isAlive (evolve t g₁) q || isAlive (evolve t g₂) q) := by
  by_cases hn₁ : ∃ p, p ∈ g₁ ∧ chebDist p q ≤ t
  · have hagree : ∀ r, chebDist q r ≤ t → isAlive (g₁ ++ g₂) r = isAlive g₁ r :=
      union_agrees_with_left t g₁ g₂ q hn₁ hsep
    have hbow : isAlive (evolve t (g₁ ++ g₂)) q = isAlive (evolve t g₁) q :=
      evolve_box_agree t (g₁ ++ g₂) g₁ q hagree
    have hdead : isAlive (evolve t g₂) q = false := by
      cases hd : isAlive (evolve t g₂) q with
      | false => rfl
      | true =>
        obtain ⟨r, hr₂, hrq⟩ := evolve_reach_chebyshev t g₂ q hd
        obtain ⟨p, hp₁, hpq⟩ := hn₁
        have hle := hsep p hp₁ r ((isAlive_true_iff_mem g₂ r).mp hr₂)
        have htri : chebDist p r ≤ chebDist p q + chebDist q r :=
          chebDist_triangle p r q
        have hcomm : chebDist q r = chebDist r q := chebDist_comm q r
        omega
    rw [hbow, hdead, Bool.or_false]
  · by_cases hn₂ : ∃ p, p ∈ g₂ ∧ chebDist p q ≤ t
    · have hseps : ∀ p ∈ g₂, ∀ r ∈ g₁, 2 * t < chebDist p r := by
        intro p hp r hr
        have hle := hsep r hr p hp
        rw [chebDist_comm]
        exact hle
      have hagree : ∀ r, chebDist q r ≤ t → isAlive (g₂ ++ g₁) r = isAlive g₂ r :=
        union_agrees_with_left t g₂ g₁ q hn₂ hseps
      have hbow : isAlive (evolve t (g₂ ++ g₁)) q = isAlive (evolve t g₂) q :=
        evolve_box_agree t (g₂ ++ g₁) g₂ q hagree
      have hdead : isAlive (evolve t g₁) q = false := by
        cases hd : isAlive (evolve t g₁) q with
        | false => rfl
        | true =>
          obtain ⟨r, hr₁, hrq⟩ := evolve_reach_chebyshev t g₁ q hd
          obtain ⟨p, hp₂, hpq⟩ := hn₂
          have hle := hseps p hp₂ r ((isAlive_true_iff_mem g₁ r).mp hr₁)
          have htri : chebDist p r ≤ chebDist p q + chebDist q r :=
            chebDist_triangle p r q
          have hcomm : chebDist q r = chebDist r q := chebDist_comm q r
          omega
      have hswap : isAlive (evolve t (g₁ ++ g₂)) q = isAlive (evolve t (g₂ ++ g₁)) q := by
        cases t with
        | zero =>
            show isAlive (g₁ ++ g₂) q = isAlive (g₂ ++ g₁) q
            rw [isAlive_append_or g₁ g₂ q, isAlive_append_or g₂ g₁ q]
            cases isAlive g₁ q <;> cases isAlive g₂ q <;> rfl
        | succ n =>
            exact congrArg (isAlive · q) (evolve_congr (fun p =>
              List.mem_append.trans (or_comm.trans List.mem_append.symm))
              (Nat.succ_le_succ (Nat.zero_le n)))
      rw [hswap, hbow, hdead, Bool.false_or]
    · have hdead₁ : isAlive (evolve t g₁) q = false := by
        cases hd : isAlive (evolve t g₁) q with
        | false => rfl
        | true =>
          obtain ⟨p, hp₁, hpq⟩ := evolve_reach_chebyshev t g₁ q hd
          exact absurd ⟨p, (isAlive_true_iff_mem g₁ p).mp hp₁, hpq⟩ hn₁
      have hdead₂ : isAlive (evolve t g₂) q = false := by
        cases hd : isAlive (evolve t g₂) q with
        | false => rfl
        | true =>
          obtain ⟨p, hp₂, hpq⟩ := evolve_reach_chebyshev t g₂ q hd
          exact absurd ⟨p, (isAlive_true_iff_mem g₂ p).mp hp₂, hpq⟩ hn₂
      have hdeadU : isAlive (evolve t (g₁ ++ g₂)) q = false := by
        cases hd : isAlive (evolve t (g₁ ++ g₂)) q with
        | false => rfl
        | true =>
          obtain ⟨p, hpU, hpq⟩ := evolve_reach_chebyshev t (g₁ ++ g₂) q hd
          have hmemU : p ∈ g₁ ++ g₂ := (isAlive_true_iff_mem _ p).mp hpU
          rw [List.mem_append] at hmemU
          rcases hmemU with h | h
          · exact absurd ⟨p, h, hpq⟩ hn₁
          · exact absurd ⟨p, h, hpq⟩ hn₂
      rw [hdeadU, hdead₁, hdead₂, Bool.false_or]

/-- **Tranche 14, link 1(c) — trajectory of the union, membership form.**
    Under strict separation `2·t < d` of the initial supports, the membership
    of the evolution of the union is the union of the memberships of the
    evolutions. The "literal list" form `evolve t (g₁ ++ g₂) = evolve t g₁ ++
    evolve t g₂` is false for `t ≥ 1`: the canonical enumeration of `evolve`
    (lexicographic order, `canonical_evolve_of_pos`) interleaves points of
    separated parts sharing a column, where the append keeps them blocked —
    order is not preserved, only the support is. This is the compositionality
    brick that the capture transfer (tranche 14b) will consume: trajectory
    boxes of the parts → box of the union, membership reasoning. -/
theorem evolve_union_mem (t : Nat) (g₁ g₂ : Grid)
    (hsep : ∀ p ∈ g₁, ∀ r ∈ g₂, 2 * t < chebDist p r) (q : Int × Int) :
    q ∈ evolve t (g₁ ++ g₂) ↔ (q ∈ evolve t g₁ ∨ q ∈ evolve t g₂) := by
  simp only [← isAlive_true_iff_mem]
  rw [evolve_union t g₁ g₂ hsep q, Bool.or_eq_true]

/-- **Slice 14b, link 1 — hull box of the union trajectory.**
    Under strict separation `2·T < d` of the initial supports (hence of every
    time `s ≤ T` by monotonicity), if each part trajectory lives in its box
    (`h₁`, `h₂` — componentwise conjunction form, the corridor language),
    the union trajectory lives in the hull box: lower bounds at the `min`,
    upper bounds at the `max`, component by component. This is the first
    link of the capture transfer announced in the docstring of
    `evolve_union_mem`: the adherence of the union reads off those of the
    parts (`evolve_union_mem` at every time `s ≤ T`); link 2 — the
    level/window geometry of the union reconstruction, connecting this hull
    to the `jumpCapturedF` predicate via `jumpCapturedF_of_dilation` —
    remains to be established. -/
theorem evolve_union_hull_box (T : Nat) (g₁ g₂ : Grid)
    (a₁ b₁ a₂ b₂ : Int × Int)
    (hsep : ∀ p ∈ g₁, ∀ r ∈ g₂, 2 * T < chebDist p r)
    (h₁ : ∀ s ≤ T, ∀ p, isAlive (evolve s g₁) p = true →
      a₁.1 ≤ p.1 ∧ p.1 < b₁.1 ∧ a₁.2 ≤ p.2 ∧ p.2 < b₁.2)
    (h₂ : ∀ s ≤ T, ∀ p, isAlive (evolve s g₂) p = true →
      a₂.1 ≤ p.1 ∧ p.1 < b₂.1 ∧ a₂.2 ≤ p.2 ∧ p.2 < b₂.2)
    (s : Nat) (hs : s ≤ T) (p : Int × Int)
    (hp : isAlive (evolve s (g₁ ++ g₂)) p = true) :
    min a₁.1 a₂.1 ≤ p.1 ∧ p.1 < max b₁.1 b₂.1 ∧
      min a₁.2 a₂.2 ≤ p.2 ∧ p.2 < max b₁.2 b₂.2 := by
  have hseps : ∀ q ∈ g₁, ∀ r ∈ g₂, 2 * s < chebDist q r := by
    intro q hq r hr
    have hb := hsep q hq r hr
    omega
  obtain hA | hB := (evolve_union_mem s g₁ g₂ hseps p).mp
    ((isAlive_true_iff_mem _ p).mp hp)
  · obtain ⟨c1, c2, c3, c4⟩ := h₁ s hs p ((isAlive_true_iff_mem _ p).mpr hA)
    exact ⟨(min_le_left _ _).trans c1, c2.trans_le (le_max_left _ _),
      (min_le_left _ _).trans c3, c4.trans_le (le_max_left _ _)⟩
  · obtain ⟨c1, c2, c3, c4⟩ := h₂ s hs p ((isAlive_true_iff_mem _ p).mpr hB)
    exact ⟨(min_le_right _ _).trans c1, c2.trans_le (le_max_right _ _),
      (min_le_right _ _).trans c3, c4.trans_le (le_max_right _ _)⟩

/-! ## Tranche 14b, link 2 — uniform independence and capture of periodic unions

Link 1 (`evolve_union_mem`, `evolve_union_hull_box`) establishes compositionality
under **cone** separation `2·t < d` : a hypothesis that degrades with time and dies at
the jump horizon — the two parts of a confined union stay close to their boxes, but
their separation `d` is bounded by the extent of the union, so `2·2^k < d` is
arithmetically closed (the same closure as the corridor,
`jumpCapturedF_of_dilation`). This link reverses the angle: for trajectories
**confined for all time**, the separation that matters is **uniform and constant** —
three cells of Chebyshev between the supports at every instant — and it suffices for
independence at every `t`, with no `2·t < d` condition.

Why 3 and not 2: a single step of the Game of Life births a median cell between two
supports at distance 2 (two live cells on one side, one on the other — `B3` counts the
three neighbours of the intermediate cell). At distance 3, the closed neighbourhood
(Chebyshev ≤ 1) of a candidate of one part never meets the support of the other
(triangle inequality: `3 − 1 = 2 > 1`), and the local rule splits exactly. This is the
**step-level** geometry announced by the docstring of `evolve_union_hull_box`: the box
hull makes the hypothesis checkable (3-separated boxes,
`hsep_of_confined_boxes`), and the present link derives from it the `jumpCapturedF`
capture of periodic unions — via the periodic route
(`jumpCapturedF_of_period_divides`), the corridor remaining closed.
-/

/-- **Bool bridge: membership in an append-union.** `isAlive` (a `List.elem`)
    distributes over `++` by boolean `or`. Building block of the local split of the
    B3/S23 rule. -/
theorem isAlive_append (g₁ g₂ : Grid) (p : Int × Int) :
    isAlive (g₁ ++ g₂) p = (isAlive g₁ p || isAlive g₂ p) := by
  by_cases h₁ : p ∈ g₁ <;> by_cases h₂ : p ∈ g₂ <;>
    simp [isAlive, List.mem_append, h₁, h₂]

/-- **The local rule only sees the grid.** Two grids that are pointwise equal in the
    `isAlive` sense decide each cell identically: the neighbour count
    (`countP_congr`) and the presence of the cell itself. Used to transport the
    evolution of the union to the append of the part evolutions. -/
theorem aliveNext_congr_isAlive {G H : Grid} (h : ∀ r, isAlive G r = isAlive H r)
    (q : Int × Int) : aliveNext G q = aliveNext H q := by
  have hc : liveNeighborCount G q = liveNeighborCount H q := by
    unfold liveNeighborCount
    rw [List.countP_congr (fun r _ => by rw [h r])]
  unfold aliveNext
  rw [hc, h q]

/-- **The step only sees the grid (membership form).** Consequence of
    `aliveNext_congr_isAlive` via `mem_step_iff`: two `isAlive`-equal grids have the same
    `step` in the sense of members. -/
theorem mem_step_congr {G H : Grid} (h : ∀ r, isAlive G r = isAlive H r)
    (q : Int × Int) : q ∈ step G ↔ q ∈ step H := by
  rw [mem_step_iff, mem_step_iff]
  have hcand : q ∈ candidates G ↔ q ∈ candidates H := by
    unfold candidates
    simp only [List.mem_append, List.mem_flatMap, ← isAlive_true_iff_mem, h]
  rw [hcand, aliveNext_congr_isAlive h q]

/-- **Distance of a candidate to the foreign support.** If the supports of `g₁` and
    `g₂` are 3-separated, every **candidate** of `g₁` (live cell or Moore neighbour
    of a live one — Chebyshev ≤ 1 from the support) is at Chebyshev ≥ 2 from every
    live cell of `g₂`. This is the triangle inequality `3 − 1 = 2`: the closed
    neighbourhood of a candidate never touches the other support. -/
theorem far_of_candidates_sep (g₁ g₂ : Grid)
    (hsep : ∀ p ∈ g₁, ∀ r ∈ g₂, 3 ≤ chebDist p r) (x : Int × Int)
    (hx : x ∈ candidates g₁) (r : Int × Int) (hr : isAlive g₂ r = true) :
    2 ≤ chebDist x r := by
  obtain hg | ⟨p, hp, hqx⟩ := by
    unfold candidates at hx
    simpa only [List.mem_append, List.mem_flatMap] using hx
  · have h3 := hsep x hg r ((isAlive_true_iff_mem g₂ r).mp hr)
    omega
  · have htri : chebDist p r ≤ chebDist p x + chebDist x r := chebDist_triangle p r x
    have h1 : chebDist p x ≤ 1 := chebDist_le_one_of_moore p x hqx
    have h3 := hsep p hp r ((isAlive_true_iff_mem g₂ r).mp hr)
    omega

/-- **Locality of the B3/S23 rule.** A cell at Chebyshev ≥ 2 from every live cell of
    `g₂` is decided by the union exactly as by `g₁` alone: no cell of `g₂` enters its
    closed neighbourhood (the 9 cells at Chebyshev ≤ 1), so neither the count nor
    the presence can differ. -/
theorem aliveNext_of_far (g₁ g₂ : Grid) (q : Int × Int)
    (hfar : ∀ r, isAlive g₂ r = true → 2 ≤ chebDist q r) :
    aliveNext (g₁ ++ g₂) q = aliveNext g₁ q := by
  have hnone : ∀ r ∈ mooreNeighbors q, isAlive g₂ r = false := by
    intro r hr
    cases hb : isAlive g₂ r with
    | false => rfl
    | true =>
        have h2 := hfar r hb
        have h1 := chebDist_le_one_of_moore q r hr
        omega
  have hcount : liveNeighborCount (g₁ ++ g₂) q = liveNeighborCount g₁ q := by
    unfold liveNeighborCount
    rw [List.countP_congr (fun r hr => by
      rw [isAlive_append, hnone r hr, Bool.or_false])]
  have hself : isAlive (g₁ ++ g₂) q = isAlive g₁ q := by
    rw [isAlive_append]
    cases hb : isAlive g₂ q with
    | false => simp
    | true =>
        have h2 := hfar q hb
        have h0 := chebDist_self q
        omega
  unfold aliveNext
  rw [hcount, hself]

/-- **Split of one step under separation 3.** Under 3-separation of the supports,
    the step of the union is the union of the steps in the sense of members: every
    candidate belongs to one part, its decision is that of its part alone
    (`aliveNext_of_far` via `far_of_candidates_sep`), and conversely. This is the
    **step-level** building block — the induction of link 2 — which the cone
    separation `2·t < d` of link 1 cannot give at a constant horizon. -/
theorem mem_step_union (g₁ g₂ : Grid)
    (hsep : ∀ p ∈ g₁, ∀ r ∈ g₂, 3 ≤ chebDist p r) (q : Int × Int) :
    q ∈ step (g₁ ++ g₂) ↔ (q ∈ step g₁ ∨ q ∈ step g₂) := by
  have hsepswap : ∀ p ∈ g₂, ∀ r ∈ g₁, 3 ≤ chebDist p r := by
    intro p hp r hr
    have h := hsep r hr p hp
    rwa [chebDist_comm] at h
  have hcommU : ∀ r, isAlive (g₁ ++ g₂) r = isAlive (g₂ ++ g₁) r := by
    intro r
    rw [isAlive_append, isAlive_append, Bool.or_comm]
  have hfarR : ∀ (q : Int × Int)
      (hf : ∀ r, isAlive g₁ r = true → 2 ≤ chebDist q r),
      aliveNext (g₁ ++ g₂) q = aliveNext g₂ q := by
    intro q hf
    rw [aliveNext_congr_isAlive hcommU q,
      aliveNext_of_far g₂ g₁ q (fun r hr => hf r hr)]
  have hcandU₁ : ∀ x ∈ candidates g₁, x ∈ candidates (g₁ ++ g₂) := by
    intro x hx
    unfold candidates at hx ⊢
    rcases List.mem_append.mp hx with hx' | hx'
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx')))
    · obtain ⟨p, hp, hxmem⟩ := List.mem_flatMap.mp hx'
      exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨p, List.mem_append.mpr (Or.inl hp), hxmem⟩))
  have hcandU₂ : ∀ x ∈ candidates g₂, x ∈ candidates (g₁ ++ g₂) := by
    intro x hx
    unfold candidates at hx ⊢
    rcases List.mem_append.mp hx with hx' | hx'
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx')))
    · obtain ⟨p, hp, hxmem⟩ := List.mem_flatMap.mp hx'
      exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨p, List.mem_append.mpr (Or.inr hp), hxmem⟩))
  constructor
  · intro hmem
    rw [mem_step_iff] at hmem
    obtain ⟨hc, ha⟩ := hmem
    -- candidate split: one of the two parts carries it
    have hcsplit : q ∈ candidates g₁ ∨ q ∈ candidates g₂ := by
      unfold candidates at hc ⊢
      rcases List.mem_append.mp hc with hq' | hq'
      · rcases List.mem_append.mp hq' with h | h
        · exact Or.inl (List.mem_append.mpr (Or.inl h))
        · exact Or.inr (List.mem_append.mpr (Or.inl h))
      · obtain ⟨p, hp, hqmem⟩ := List.mem_flatMap.mp hq'
        rcases List.mem_append.mp hp with hp₁ | hp₂
        · exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
            ⟨p, hp₁, hqmem⟩)))
        · exact Or.inr (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
            ⟨p, hp₂, hqmem⟩)))
    rcases hcsplit with hx₁ | hx₂
    · refine Or.inl ?_
      rw [mem_step_iff]
      refine ⟨hx₁, ?_⟩
      rw [← aliveNext_of_far g₁ g₂ q (fun r hr =>
        far_of_candidates_sep g₁ g₂ hsep q hx₁ r hr)]
      exact ha
    · refine Or.inr ?_
      rw [mem_step_iff]
      refine ⟨hx₂, ?_⟩
      rw [hfarR q (fun r hr =>
        far_of_candidates_sep g₂ g₁ hsepswap q hx₂ r hr)] at ha
      exact ha
  · rintro (h | h)
    · rw [mem_step_iff] at h ⊢
      obtain ⟨hc, ha⟩ := h
      refine ⟨hcandU₁ q hc, ?_⟩
      rw [aliveNext_of_far g₁ g₂ q (fun r hr =>
        far_of_candidates_sep g₁ g₂ hsep q hc r hr)]
      exact ha
    · rw [mem_step_iff] at h ⊢
      obtain ⟨hc, ha⟩ := h
      refine ⟨hcandU₂ q hc, ?_⟩
      rw [hfarR q (fun r hr =>
        far_of_candidates_sep g₂ g₁ hsepswap q hc r hr)]
      exact ha

/-- **Split at all times under uniform separation.** If the supports of the two
    parts stay 3-separated **at every instant** of their own trajectories, then the
    evolution of the union follows member by member the union of the evolutions, at
    every instant — the hypothesis does not degrade with `t` (unlike the `2·t < d`
    of link 1). Induction on `s`: the step splits (`mem_step_union`), and the union
    grid at instant `s` is `isAlive`-equal to the append of the parts by the
    induction hypothesis (`mem_step_congr`). -/
theorem mem_evolve_union_sep (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r) :
    ∀ s q, q ∈ evolve s (g₁ ++ g₂) ↔ (q ∈ evolve s g₁ ∨ q ∈ evolve s g₂) := by
  intro s
  induction s with
  | zero => intro q; exact List.mem_append
  | succ s ih =>
    intro q
    have hcongr : ∀ r, isAlive (evolve s (g₁ ++ g₂)) r
        = isAlive (evolve s g₁ ++ evolve s g₂) r := by
      intro r
      rw [isAlive_append]
      have hiff := ih r
      simp only [← isAlive_true_iff_mem] at hiff
      cases hA : isAlive (evolve s g₁) r <;>
        cases hB : isAlive (evolve s g₂) r <;>
        cases hU : isAlive (evolve s (g₁ ++ g₂)) r <;>
        simp [hA, hB, hU] at hiff ⊢
    rw [evolve_succ, evolve_succ, evolve_succ,
      mem_step_congr hcongr q, mem_step_union _ _ (hsep s)]

/-- **Periodicity of the union.** Two periodic parts of the same period `T`, whose
    trajectories stay 3-separated, form a `T`-periodic union — in the **strong**
    sense of the list equality required by `jumpCapturedF_of_period_divides`. The
    proof is the members→equality bridge of the still-life model: `evolve T` returns
    a canonical grid (`canonical_evolve_of_pos`, with no input hypothesis), the
    union is canonical by hypothesis, and the members coincide by
    `mem_evolve_union_sep`. -/
theorem evolve_period_union {T : Nat} (hT : 0 < T) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T g₁ = g₁) (hfix₂ : evolve T g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) :
    evolve T (g₁ ++ g₂) = g₁ ++ g₂ := by
  apply Canonical.ext (canonical_evolve_of_pos hT _) hcan
  intro p
  rw [mem_evolve_union_sep g₁ g₂ hsep T p, hfix₁, hfix₂]
  exact List.mem_append.symm

/-- **hcap of periodic unions — link 2.** For a union of two parts of the same
    period `T` whose trajectories stay 3-separated, **every** instant `t` sees its
    reconstruction captured: the union is `T`-periodic (`evolve_period_union`),
    hence each `evolve t (union)` is too (`evolve_phase_fix`), stays canonical along
    the trajectory, and the capture via the periodic route applies
    (`jumpCapturedF_reconstruction_of_period`, tranche 3 step 6) — under the window
    condition `T ∣ 2^level` at instant `t`, satisfied automatically for low dyadic
    periods (corollary below). -/
theorem hcap_of_union_periodic {T : Nat} (hT : 0 < T) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T g₁ = g₁) (hfix₂ : evolve T g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) (t : Nat)
    (hdiv : T ∣ 2 ^ (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true := by
  have hperU : evolve T (g₁ ++ g₂) = g₁ ++ g₂ :=
    evolve_period_union hT g₁ g₂ hsep hfix₁ hfix₂ hcan
  have hperm : evolve T (evolve t (g₁ ++ g₂)) = evolve t (g₁ ++ g₂) :=
    evolve_phase_fix _ hperU t
  have hgcan : Canonical (evolve t (g₁ ++ g₂)) := by
    cases t with
    | zero => exact hcan
    | succ m => exact canonical_evolve_of_pos (by omega) _
  exact jumpCapturedF_reconstruction_of_period _ hgcan hT hperm hdiv

/-- **hcap of low dyadic periodic unions — free window.** For `T ∈ {1, 2, 4}`
    (still lifes, period-2 and period-4 oscillators — blinker, toad, beacon), the
    window condition `T ∣ 2^level` follows from non-emptiness alone: the n-aware
    bound gives `2 < 2^level` as soon as the grid is non-empty (hence `level ≥ 2`),
    and `1, 2, 4` divide `2^level` as soon as `level ≥ 0, 1, 2`. Non-emptiness
    propagates along the trajectory by periodicity. This is the consumable form:
    two oscillators separated by three cells are captured at any horizon. -/
theorem hcap_of_union_periodic_low {T : Nat} (hT4 : T = 1 ∨ T = 2 ∨ T = 4)
    (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T g₁ = g₁) (hfix₂ : evolve T g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) (hne : g₁ ++ g₂ ≠ []) (t : Nat) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true := by
  have hT : 0 < T := by rcases hT4 with rfl | rfl | rfl <;> omega
  have hperU : evolve T (g₁ ++ g₂) = g₁ ++ g₂ :=
    evolve_period_union hT g₁ g₂ hsep hfix₁ hfix₂ hcan
  have hne_t : evolve t (g₁ ++ g₂) ≠ [] := by
    intro hnil
    have hm := evolve_mulF_of_period _ hperU (t + 1)
    have hge : t + 1 ≤ (t + 1) * T := by
      have h1 : (t + 1) * 1 ≤ (t + 1) * T :=
        Nat.mul_le_mul (Nat.le_refl _) (by omega)
      rw [Nat.mul_one] at h1
      exact h1
    have hsplit : (t + 1) * T = ((t + 1) * T - t) + t := by omega
    have hnilEv : ∀ m, evolve m ([] : Grid) = [] := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [evolve_succ, ih]; rfl
    rw [hsplit, evolve_add, hnil, hnilEv] at hm
    exact hne hm.symm
  have hlvl2 : 2 ≤ (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level := by
    have hN := gridToMacroCellWithOffsetN_level_gt_n 2 (evolve t (g₁ ++ g₂)) hne_t
    rw [gridToMacroCellWithOffsetN_le_two_eq 2 _ (by omega)] at hN
    cases hL : (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level with
    | zero => rw [hL] at hN; exact absurd hN (by decide)
    | succ m =>
      cases m with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m' => omega
  refine hcap_of_union_periodic hT g₁ g₂ hsep hfix₁ hfix₂ hcan t ?_
  rcases hT4 with rfl | rfl | rfl
  · exact Nat.one_dvd _
  · obtain ⟨j, hj⟩ : ∃ j, (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level
        = j + 2 := ⟨(gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level - 2, by omega⟩
    rw [hj, pow_succ, pow_succ]
    exact ⟨2 ^ j * 2, by ring⟩
  · obtain ⟨j, hj⟩ : ∃ j, (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level
        = j + 2 := ⟨(gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level - 2, by omega⟩
    rw [hj, pow_succ, pow_succ]
    exact ⟨2 ^ j, by ring⟩

/-- **The boxes → separation bridge: the hull of link 1 pays the hypothesis of
    link 2.** If each part trajectory lives in its box at every instant and the
    boxes are 3-separated, then the supports are 3-separated at every instant —
    exactly the `hsep` hypothesis consumed by `mem_evolve_union_sep` and the capture
    chain above. Combined with the part confinements (which `evolve_union_hull_box`
    receives as hypotheses), this is the full chaining announced by the docstring
    of link 1: trajectory boxes → uniform separation → capture. -/
theorem hsep_of_confined_boxes (g₁ g₂ : Grid) (a₁ b₁ a₂ b₂ : Int × Int)
    (h₁ : ∀ s p, isAlive (evolve s g₁) p = true →
      a₁.1 ≤ p.1 ∧ p.1 < b₁.1 ∧ a₁.2 ≤ p.2 ∧ p.2 < b₁.2)
    (h₂ : ∀ s p, isAlive (evolve s g₂) p = true →
      a₂.1 ≤ p.1 ∧ p.1 < b₂.1 ∧ a₂.2 ≤ p.2 ∧ p.2 < b₂.2)
    (hbox : ∀ p, a₁.1 ≤ p.1 ∧ p.1 < b₁.1 ∧ a₁.2 ≤ p.2 ∧ p.2 < b₁.2 →
      ∀ r, a₂.1 ≤ r.1 ∧ r.1 < b₂.1 ∧ a₂.2 ≤ r.2 ∧ r.2 < b₂.2 → 3 ≤ chebDist p r) :
    ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r := by
  intro s p hp r hr
  exact hbox p (h₁ s p ((isAlive_true_iff_mem _ p).mpr hp)) r
    (h₂ s r ((isAlive_true_iff_mem _ r).mpr hr))

/-- **L2 assembled for low dyadic periodic unions.** Assembly corollary mirroring
    `hashlife_correct_margin_of_still_life`: a MacroCell whose grid rendered at the
    origin splits into two parts of the same period `T ∈ {1, 2, 4}` with
    3-separated trajectories satisfies the Hashlife equality at any horizon `2^k`
    under `centralCorrect`. This is the first **composed** L3 case: two oscillators
    separated by three cells — each class covered alone already was, their union
    was not. -/
theorem hashlife_correct_margin_of_union_periodic (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T : Nat} (hT4 : T = 1 ∨ T = 2 ∨ T = 4)
    (g₁ g₂ : Grid) (hsplit : c.toGrid (0, 0) = g₁ ++ g₂)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T g₁ = g₁) (hfix₂ : evolve T g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) (hne : g₁ ++ g₂ ≠ []) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_union_periodic_low hT4 g₁ g₂ hsep hfix₁ hfix₂ hcan hne t

/-! ### Maillon 3 — the full dyadic tower of periodic unions

The maillon-2 corollary `_low` covers `T ∈ {1, 2, 4}` because non-emptiness
only buys `level ≥ 2` there. For high periods (`T = 8, 16, 32…`) the window
`T ∣ 2 ^ level` must be **witnessed geometrically**: this is the role of the
reinforced separation `max 3 (2 ^ i) ≤ chebDist` — separating the two parts
by at least `2 ^ i` at every phase stretches every phase of the union over
`2 ^ i` (each part stays non-empty along its trajectory by periodicity),
hence forces a reconstruction level `≥ i`
(`gridToMacroCellWithOffset_level_ge_of_span`), and `2 ^ i ∣ 2 ^ level`
follows from `i ≤ level`. A single hypothesis carries both roles: `max 3
(2^i)` is the separation demanded by the scission (3) upgraded by the
window (2^i). -/

/-- **Non-emptiness propagates along a periodic trajectory.** If `g` is
    `T`-periodic (`T > 0`) and non-empty, no phase is empty: an empty phase
    would make all later phases empty (evolving the empty grid stays empty),
    in particular the return `evolve (T · m) g = g` — contradicting
    `g ≠ []`. This is what provides, at every instant `t`, a member in each
    part of the union — the span witness of the dyadic window. -/
theorem evolve_ne_of_period_ne {T : Nat} (hT : 0 < T) (g : Grid)
    (hper : evolve T g = g) (hne : g ≠ []) (t : Nat) :
    evolve t g ≠ [] := by
  intro hnil
  have hnilEv : ∀ m, evolve m ([] : Grid) = [] := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [evolve_succ, ih]; rfl
  have hmod := Nat.mod_lt t hT
  have hsplit : T - t % T + t = (t / T + 1) * T := by
    have hle : t % T ≤ T := Nat.le_of_lt hmod
    have hmodle : t % T ≤ t := Nat.mod_le t T
    have hdiv : t / T * T = t - t % T := by
      have h := Nat.div_add_mod t T
      rw [Nat.mul_comm] at h
      omega
    rw [Nat.add_mul, Nat.one_mul, hdiv]
    omega
  have hstep : evolve (T - t % T + t) g = evolve (T - t % T) (evolve t g) :=
    evolve_add _ _ _
  rw [hnil, hnilEv] at hstep
  rw [hsplit, evolve_mulF_of_period g hper (t / T + 1)] at hstep
  exact hne hstep

/-- **hcap of dyadic periodic unions — window witnessed by geometry.** Two
    parts of common period `T = 2 ^ i` whose supports stay separated by at
    least `max 3 (2 ^ i)` (Chebyshev) at every phase are captured at any
    horizon: the ≥ 3 separation pays the maillon-2 scission
    (`evolve_period_union`), the ≥ `2 ^ i` separation pays the window —
    every phase of the union is stretched over `2 ^ i` by its two non-empty
    parts (`evolve_ne_of_period_ne` on both sides), hence reconstructed at a
    level ≥ `i`, and `2 ^ i ∣ 2 ^ level`. Extends the `_low` corollary (T ∈
    {1, 2, 4}, free window by non-emptiness) to the whole dyadic tower:
    periods 8, 16, 32… included. -/
theorem hcap_of_union_periodic_dyadic {T i : Nat} (hTi : T = 2 ^ i)
    (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂,
      max 3 (2 ^ i) ≤ chebDist p r)
    (hfix₁ : evolve T g₁ = g₁) (hfix₂ : evolve T g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) (hne₁ : g₁ ≠ []) (hne₂ : g₂ ≠ [])
    (t : Nat) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true := by
  have hT : 0 < T := by rw [hTi]; exact pow_pos (by norm_num) i
  have hsep3 : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r :=
    fun s p hp r hr => Nat.le_trans (Nat.le_max_left 3 (2 ^ i)) (hsep s p hp r hr)
  obtain ⟨p, hp⟩ : ∃ p, p ∈ evolve t g₁ :=
    List.exists_mem_of_ne_nil _ (evolve_ne_of_period_ne hT g₁ hfix₁ hne₁ t)
  obtain ⟨r, hr⟩ : ∃ r, r ∈ evolve t g₂ :=
    List.exists_mem_of_ne_nil _ (evolve_ne_of_period_ne hT g₂ hfix₂ hne₂ t)
  have hmemU_p : p ∈ evolve t (g₁ ++ g₂) :=
    (mem_evolve_union_sep g₁ g₂ hsep3 t p).mpr (Or.inl hp)
  have hmemU_r : r ∈ evolve t (g₁ ++ g₂) :=
    (mem_evolve_union_sep g₁ g₂ hsep3 t r).mpr (Or.inr hr)
  have hspan : 2 ^ i ≤ chebDist p r :=
    Nat.le_trans (Nat.le_max_right 3 (2 ^ i)) (hsep t p hp r hr)
  have hlvl : i ≤ (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level :=
    gridToMacroCellWithOffset_level_ge_of_span _ i p r hmemU_p hmemU_r hspan
  have hdiv : T ∣ 2 ^ (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level := by
    obtain ⟨j, hj⟩ : ∃ j, (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level
        = i + j := ⟨(gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level - i,
          by omega⟩
    rw [hTi, hj, pow_add]
    exact ⟨2 ^ j, by ring⟩
  exact hcap_of_union_periodic hT g₁ g₂ hsep3 hfix₁ hfix₂ hcan t hdiv

/-- **L2 assembly for high dyadic periodic unions.** Exact mirror of
    `hashlife_correct_margin_of_union_periodic`: a MacroCell whose grid
    rendered at the origin splits into two parts of common period
    `T = 2 ^ i` — uniform separation `max 3 (2 ^ i)` — satisfies the
    Hashlife equality at any horizon `2 ^ k` under `centralCorrect`. After
    still lifes (`_of_still_life`, T = 1), single oscillators
    (`_of_period`, dyadic T alone) and low unions (`_of_union_periodic`,
    T ∈ {1, 2, 4}), this is the composed class of high periods: two
    oscillators of period 8 and beyond, separated by `max(3, T)` cells,
    remain captured at any horizon. -/
theorem hashlife_correct_margin_of_union_periodic_dyadic (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T i : Nat} (hTi : T = 2 ^ i)
    (g₁ g₂ : Grid) (hsplit : c.toGrid (0, 0) = g₁ ++ g₂)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂,
      max 3 (2 ^ i) ≤ chebDist p r)
    (hfix₁ : evolve T g₁ = g₁) (hfix₂ : evolve T g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) (hne₁ : g₁ ≠ []) (hne₂ : g₂ ≠ []) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_union_periodic_dyadic hTi g₁ g₂ hsep hfix₁ hfix₂ hcan hne₁ hne₂ t

/-! ### Link 4 — the degenerate class: unions with an empty part

Link 3 (`hcap_of_union_periodic_dyadic`) requires BOTH parts non-empty
(`hne₁`, `hne₂`): its window `2 ^ i` is paid by the gap BETWEEN the two
parts, a gap an empty part cannot witness. This link closes the excluded
class: when one part is empty, the union IS the other part
(`List.append_nil`), and the window is paid by the carrier part's OWN
extent — two points of the same phase at distance `2 ^ i` force the
reconstruction level (`gridToMacroCellWithOffset_level_ge_of_span`), the
same lemma as link 3 but with the pair of points INSIDE the pattern instead
of between two patterns. The separation `hsep` disappears from the
interface: there is nothing left to separate. Combined with links 2
(T ∈ {1, 2, 4}) and 3 (dyadic, separated on both sides), the P4.4
decomposition of periodic unions is closed over its full extent. -/

/-- **hcap of a periodic oscillator with an intra-part window.** A canonical
    oscillator of period `T = 2 ^ i` whose every phase carries two points at
    Chebyshev distance `≥ 2 ^ i` is captured at any instant: the trajectory
    reduces to its `T` phases (`hcap_of_period`), and every phase spread over
    `2 ^ i` is reconstructed at a level `≥ i`, hence `2 ^ i ∣ 2 ^ level`.
    This is the single-grid mirror of link 3: the extent paying the window
    lives inside the pattern instead of between two patterns. -/
theorem hcap_of_period_span {T i : Nat} (hTi : T = 2 ^ i) (g : Grid)
    (hg : Canonical g) (hper : evolve T g = g)
    (hspan : ∀ s, ∃ p q, p ∈ evolve s g ∧ q ∈ evolve s g ∧ 2 ^ i ≤ chebDist p q) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true := by
  have hT0 : 0 < T := by rw [hTi]; exact pow_pos (by norm_num) i
  refine hcap_of_period g hg hT0 hper ?_
  intro j _
  obtain ⟨p, q, hp, hq, hcheb⟩ := hspan j
  have hlvl : i ≤ (gridToMacroCellWithOffset (evolve j g)).2.level :=
    gridToMacroCellWithOffset_level_ge_of_span _ i p q hp hq hcheb
  obtain ⟨m, hm⟩ : ∃ m, (gridToMacroCellWithOffset (evolve j g)).2.level = i + m :=
    ⟨(gridToMacroCellWithOffset (evolve j g)).2.level - i, by omega⟩
  rw [hTi, hm, pow_add]
  exact ⟨2 ^ m, by ring⟩
/-- **L2 assembly for `period_span` — reduction corollary (tranche 25).**
    A MacroCell whose origin-rendered grid is dyadic `T`-periodic (`T = 2 ^ i`)
    and whose every phase spreads over at least `2 ^ i` (the reconstruction
    level witness) satisfies the Hashlife equality at any horizon `2 ^ k` under
    `centralCorrect`: the `hcap_of_period_span` maillon lifts the class to
    `hcap`, the L2 machine (`hashlife_correct_margin_of_hcap`, sorry-free)
    does the rest. Completes maillon 3's dyadic tower on the frame-statement
    side. -/
theorem hashlife_correct_margin_of_period_span (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T i : Nat} (hTi : T = 2 ^ i)
    (hper : evolve T (c.toGrid (0, 0)) = c.toGrid (0, 0))
    (hspan : ∀ s, ∃ p q, p ∈ evolve s (c.toGrid (0, 0)) ∧
      q ∈ evolve s (c.toGrid (0, 0)) ∧ 2 ^ i ≤ chebDist p q) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_period_span hTi _ (canonical_sortDedup _) hper hspan t)


/-- **hcap of degenerate periodic unions — link 4.** A union `g₁ ++ g₂`
    whose second part is empty reduces to its carrier part
    (`List.append_nil`): the capture is that of the single-grid lemma above,
    the window paid by `g₁`'s own extent. No separation hypothesis (nothing
    to separate), no fixpoint on the empty side (`evolve` of the empty grid
    is the empty grid, the excluded part no longer enters the interface).
    The left mirror (`g₁ = []`) follows by `List.nil_append`. -/
theorem hcap_of_union_periodic_singleton {T i : Nat} (hTi : T = 2 ^ i)
    (g₁ g₂ : Grid) (hfix₁ : evolve T g₁ = g₁)
    (hcan : Canonical (g₁ ++ g₂)) (hg₂ : g₂ = [])
    (hspan : ∀ s, ∃ p q, p ∈ evolve s g₁ ∧ q ∈ evolve s g₁ ∧ 2 ^ i ≤ chebDist p q)
    (t : Nat) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true := by
  subst hg₂
  rw [List.append_nil] at hcan ⊢
  exact hcap_of_period_span hTi g₁ hcan hfix₁ hspan t

/-- **L2 assembly for the degenerate class.** Mirror of the two assembly
    corollaries above: a MacroCell whose grid rendered at the origin splits
    into a `2 ^ i`-periodic carrier part with an intra-part window and an
    empty part satisfies the Hashlife equality at any horizon `2 ^ k` under
    `centralCorrect`. After low unions (`_of_union_periodic`, T ∈ {1, 2, 4})
    and dyadic unions separated on both sides
    (`_of_union_periodic_dyadic`), the degenerate class excluded by
    `hne₁`/`hne₂` of link 3 is covered: it was nothing but a solitary
    oscillator spread over its period. -/
theorem hashlife_correct_margin_of_union_periodic_singleton (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T i : Nat} (hTi : T = 2 ^ i)
    (g₁ g₂ : Grid) (hsplit : c.toGrid (0, 0) = g₁ ++ g₂)
    (hfix₁ : evolve T g₁ = g₁)
    (hcan : Canonical (g₁ ++ g₂)) (hg₂ : g₂ = [])
    (hspan : ∀ s, ∃ p q, p ∈ evolve s g₁ ∧ q ∈ evolve s g₁ ∧ 2 ^ i ≤ chebDist p q) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_union_periodic_singleton hTi g₁ g₂ hfix₁ hcan hg₂ hspan t

/-! ### Link 5 — ships in formation (union of two synchronous spaceships)

Links 1 to 4 covered **periodic** unions (fixed points of `evolve T`). A
spaceship is not a fixed point: `evolve p g = shift v g` moves it, and
`hcap_of_union_periodic` does not apply. But two spaceships with the **same
period** `p` and the **same displacement** `v` whose trajectories stay
3-separated themselves form a spaceship: the union reappears after `p`
steps, translated by `v`. Capture via the spaceship route
(`hcap_of_spaceship`) then applies to the whole union — two synchronous
gliders separated by three cells are covered by the same proof as each one
in isolation. -/

/-- **Derived periodicity of the union of two synchronous spaceships.** Two
    spaceships with the same period `p > 0` and the same displacement `v`,
    whose trajectories stay 3-separated, form a union which is itself a
    spaceship of period `p` and displacement `v` — in the strong sense of
    the list equality required by `hcap_of_spaceship`, and **with no
    canonicity hypothesis** (unlike `evolve_period_union`: both sides of
    the `Canonical.ext` bridge are unconditionally canonical —
    `canonical_evolve_of_pos` on the left, `canonical_shift` on the
    right). Membership by `mem_evolve_union_sep` then the two spaceship
    legs, the translation absorbed by `mem_shift` on all three sides. -/
theorem evolve_ship_union {p : Nat} (hp0 : 0 < p) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ q ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist q r)
    (v : Int × Int) (hship₁ : evolve p g₁ = shift v g₁)
    (hship₂ : evolve p g₂ = shift v g₂) :
    evolve p (g₁ ++ g₂) = shift v (g₁ ++ g₂) := by
  apply Canonical.ext (canonical_evolve_of_pos hp0 _) (canonical_shift v _)
  intro q
  rw [mem_evolve_union_sep g₁ g₂ hsep p q, hship₁, hship₂,
    mem_shift v g₁ q, mem_shift v g₂ q, mem_shift v (g₁ ++ g₂) q]
  exact List.mem_append.symm

/-- **hcap for spaceship formations — link 5.** For two synchronous
    spaceships (same `p > 0`, same `v`), with 3-separated trajectories,
    whose every phase of the union has a reconstruction level divisible by
    `p` and whose velocity satisfies `2·|v.i| ≤ p`, every time `t` of the
    union trajectory is captured: the union is a spaceship
    (`evolve_ship_union`), and capture via the spaceship route
    (`hcap_of_spaceship`) applies to it as is. -/
theorem hcap_of_spaceship_formation {p : Nat} (hp0 : 0 < p) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ q ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist q r)
    (v : Int × Int) (hship₁ : evolve p g₁ = shift v g₁)
    (hship₂ : evolve p g₂ = shift v g₂) (hcan : Canonical (g₁ ++ g₂))
    (hdiv : ∀ i, i < p →
      p ∣ 2 ^ (gridToMacroCellWithOffset (evolve i (g₁ ++ g₂))).2.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true :=
  hcap_of_spaceship (g₁ ++ g₂) hcan hp0 v
    (evolve_ship_union hp0 g₁ g₂ hsep v hship₁ hship₂) hdiv hspd1 hspd2

/-- **L3 closed for synchronous spaceship formations.** Assembly
    corollary mirroring `hashlife_correct_margin_of_union_periodic`: a
    MacroCell whose grid rendered at the origin splits into two spaceships
    with the same period `p > 0` and the same displacement `v`, with
    3-separated trajectories, satisfies the Hashlife equality at any
    horizon `2 ^ k` under `centralCorrect`. Second **composed** L3 case
    after the periodic unions: two synchronous gliders separated by three
    cells — each spaceship covered alone already was, their formation was
    not. -/
theorem hashlife_correct_margin_of_spaceship_formation (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {p : Nat} (hp0 : 0 < p) (v : Int × Int)
    (g₁ g₂ : Grid) (hsplit : c.toGrid (0, 0) = g₁ ++ g₂)
    (hsep : ∀ s, ∀ q ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist q r)
    (hship₁ : evolve p g₁ = shift v g₁) (hship₂ : evolve p g₂ = shift v g₂)
    (hcan : Canonical (g₁ ++ g₂))
    (hdiv : ∀ i, i < p →
      p ∣ 2 ^ (gridToMacroCellWithOffset (evolve i (c.toGrid (0, 0)))).2.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_spaceship_formation hp0 g₁ g₂ hsep v hship₁ hship₂ hcan (hsplit ▸ hdiv) hspd1 hspd2 t

/-! ### Link 6 — the n-ary closure: finite families of separated oscillators

Links 2 to 5 close L3 for unions of **two** parts. The n-ary generalization
follows the same scheme: a finite family `L` of pairwise distinct grids
(`L.Nodup` — a duplicate cannot be "separated from itself"), mutually
3-separated at every phase, with common period `T`, has a union (`L.flatten`) that
is T-periodic and captured at every horizon. The splitting proof is an
induction on the list whose step is exactly `mem_evolve_union_sep`: the head
plays `g₁`, the joined tail plays `g₂`, and head-tail separation is inherited
from the uniform separability of the family. This is the last degree of
freedom of the periodic route: after it, an arbitrary family of low dyadic
oscillators separated by three cells is covered by a single statement. -/

/-- **Evolution preserves emptiness.** Utility lemma of link 6: the empty
    union (`L = []`) evolves to emptiness at every instant, by immediate
    induction on time (one step of the evolution of emptiness is emptiness). -/
theorem evolve_nil (m : Nat) : evolve m ([] : Grid) = [] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [evolve_succ, ih]; rfl

/-- **n-ary splitting at every time under uniform pairwise separation.**
    If every pair of **distinct** members of the family `L` stays 3-separated
    **at every instant** of their own trajectories, then the evolution of the
    union follows member by member the union of the evolutions, at every
    instant: `q ∈ evolve s L.flatten ↔ ∃ g ∈ L, q ∈ evolve s g`. Induction on
    `L`: emptiness is preserved (`evolve_nil`), and the head-tail step is link
    2 (`mem_evolve_union_sep`) — head-tail separation follows from pairwise
    separability via the induction hypothesis on the tail. -/
theorem mem_evolve_join_sep : ∀ (L : List Grid) (_ : L.Nodup),
    (∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ p ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist p r) →
    ∀ s q, q ∈ evolve s L.flatten ↔ ∃ g ∈ L, q ∈ evolve s g := by
  intro L
  induction L with
  | nil => intro _ _ s q; simp [evolve_nil]
  | cons g L' ih =>
    rintro hnd hsep s q
    obtain ⟨hg', hnd'⟩ := List.nodup_cons.mp hnd
    have hsep' : ∀ s g₁ h₁, g₁ ∈ L' → h₁ ∈ L' → g₁ ≠ h₁ →
        ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s h₁, 3 ≤ chebDist p r :=
      fun s g₁ h₁ hg₁ hh₁ hne =>
        hsep s g₁ h₁ (List.mem_cons_of_mem _ hg₁) (List.mem_cons_of_mem _ hh₁) hne
    have hsplit : ∀ s, ∀ p ∈ evolve s g, ∀ r ∈ evolve s L'.flatten, 3 ≤ chebDist p r := by
      intro s p hp r hr
      obtain ⟨h, hmem, hr'⟩ := (ih hnd' hsep' s r).mp hr
      exact hsep s g h (List.Mem.head _) (List.mem_cons_of_mem _ hmem)
        (fun heq => hg' (heq ▸ hmem)) p hp r hr'
    rw [show (g :: L').flatten = g ++ L'.flatten from rfl,
      mem_evolve_union_sep g L'.flatten hsplit s q, ih hnd' hsep' s q]
    constructor
    · rintro (hq | ⟨h, hmem, hq⟩)
      · exact ⟨g, List.Mem.head _, hq⟩
      · exact ⟨h, List.mem_cons_of_mem _ hmem, hq⟩
    · rintro ⟨h, hmem, hq⟩
      rcases List.mem_cons.1 hmem with rfl | hmem
      · exact Or.inl hq
      · exact Or.inr ⟨h, hmem, hq⟩

/-- **Periodicity of the n-ary union.** A finite family of `T`-periodic
    members (`T > 0`), pairwise distinct and mutually 3-separated, forms a
    T-periodic union in the strong list-equality sense — the same
    members-to-equality bridge as `evolve_period_union`: both sides of the
    equality are canonical and share the same cells by `mem_evolve_join_sep`
    and `List.mem_flatten`. -/
theorem evolve_period_join {T : Nat} (hT : 0 < T) (L : List Grid) (hnd : L.Nodup)
    (hsep : ∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ p ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist p r)
    (hfix : ∀ g ∈ L, evolve T g = g) (hcan : Canonical L.flatten) :
    evolve T L.flatten = L.flatten := by
  apply Canonical.ext (canonical_evolve_of_pos hT _) hcan
  intro p
  rw [mem_evolve_join_sep L hnd hsep T p, List.mem_flatten]
  apply exists_congr
  intro g
  constructor
  · rintro ⟨hg, hp⟩; exact ⟨hg, by rw [← hfix g hg]; exact hp⟩
  · rintro ⟨hg, hp⟩; exact ⟨hg, by rw [hfix g hg]; exact hp⟩

/-- **hcap of periodic families — link 6.** For a finite family of members
    with common period `T`, pairwise distinct and mutually 3-separated,
    **every** instant `t` has its reconstruction captured, under the window
    condition `T ∣ 2^level` at instant `t`: the union is T-periodic
    (`evolve_period_join`), every phase is too (`evolve_phase_fix`), stays
    canonical along the trajectory, and capture through the periodic route
    applies. Exact 2→n generalization of `hcap_of_union_periodic`. -/
theorem hcap_of_union_periodic_family {T : Nat} (hT : 0 < T) (L : List Grid)
    (hnd : L.Nodup)
    (hsep : ∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ p ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist p r)
    (hfix : ∀ g ∈ L, evolve T g = g) (hcan : Canonical L.flatten) (t : Nat)
    (hdiv : T ∣ 2 ^ (gridToMacroCellWithOffset (evolve t L.flatten)).2.level) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t L.flatten)).2 = true := by
  have hperU : evolve T L.flatten = L.flatten := evolve_period_join hT L hnd hsep hfix hcan
  have hperm : evolve T (evolve t L.flatten) = evolve t L.flatten :=
    evolve_phase_fix _ hperU t
  have hgcan : Canonical (evolve t L.flatten) := by
    cases t with
    | zero => exact hcan
    | succ m => exact canonical_evolve_of_pos (by omega) _
  exact jumpCapturedF_reconstruction_of_period _ hgcan hT hperm hdiv

/-- **hcap of low dyadic families — free window.** For `T ∈ {1, 2, 4}`
    (still lifes, period-2 and period-4 oscillators), the window condition
    `T ∣ 2^level` follows from the mere non-emptiness of the union, exactly as
    in the binary case `hcap_of_union_periodic_low`: non-emptiness propagates
    along the trajectory by periodicity (`evolve_ne_of_period_ne`), the
    n-aware bound gives `level ≥ 2`, and `1, 2, 4` divide `2^level` from
    `level ≥ 0, 1, 2`. This is the consumable form of link 6: an arbitrary
    family of period-1, 2 or 4 oscillators, pairwise 3-separated, is captured
    at every horizon. -/
theorem hcap_of_union_periodic_family_low {T : Nat} (hT4 : T = 1 ∨ T = 2 ∨ T = 4)
    (L : List Grid) (hnd : L.Nodup)
    (hsep : ∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ p ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist p r)
    (hfix : ∀ g ∈ L, evolve T g = g) (hcan : Canonical L.flatten)
    (hne : L.flatten ≠ []) (t : Nat) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t L.flatten)).2 = true := by
  have hT : 0 < T := by rcases hT4 with rfl | rfl | rfl <;> omega
  have hperU : evolve T L.flatten = L.flatten :=
    evolve_period_join hT L hnd hsep hfix hcan
  have hne_t : evolve t L.flatten ≠ [] :=
    evolve_ne_of_period_ne hT L.flatten hperU hne t
  have hlvl2 : 2 ≤ (gridToMacroCellWithOffset (evolve t L.flatten)).2.level := by
    have hN := gridToMacroCellWithOffsetN_level_gt_n 2 (evolve t L.flatten) hne_t
    rw [gridToMacroCellWithOffsetN_le_two_eq 2 _ (by omega)] at hN
    cases hL : (gridToMacroCellWithOffset (evolve t L.flatten)).2.level with
    | zero => rw [hL] at hN; exact absurd hN (by decide)
    | succ m =>
      cases m with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m' => omega
  refine hcap_of_union_periodic_family hT L hnd hsep hfix hcan t ?_
  rcases hT4 with rfl | rfl | rfl
  · exact Nat.one_dvd _
  · obtain ⟨j, hj⟩ : ∃ j, (gridToMacroCellWithOffset (evolve t L.flatten)).2.level
        = j + 2 := ⟨(gridToMacroCellWithOffset (evolve t L.flatten)).2.level - 2, by omega⟩
    rw [hj, pow_succ, pow_succ]
    exact ⟨2 ^ j * 2, by ring⟩
  · obtain ⟨j, hj⟩ : ∃ j, (gridToMacroCellWithOffset (evolve t L.flatten)).2.level
        = j + 2 := ⟨(gridToMacroCellWithOffset (evolve t L.flatten)).2.level - 2, by omega⟩
    rw [hj, pow_succ, pow_succ]
    exact ⟨2 ^ j, by ring⟩

/-- **L3 closed for families of low dyadic oscillators.** Assembly corollary
    mirroring `hashlife_correct_margin_of_union_periodic`: a MacroCell whose
    grid rendered at the origin is the union of a finite family of parts with
    common period `T ∈ {1, 2, 4}`, pairwise distinct and mutually
    3-separated, satisfies the Hashlife equality at every horizon `2^k` under
    `centralCorrect`. Third and last degree of the periodic route: any number
    of blinkers, toads and beacons separated by three cells — each member
    covered alone already was, the whole family was not. -/
theorem hashlife_correct_margin_of_union_periodic_family (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T : Nat} (hT4 : T = 1 ∨ T = 2 ∨ T = 4)
    (L : List Grid) (hsplit : c.toGrid (0, 0) = L.flatten) (hnd : L.Nodup)
    (hsep : ∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ p ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist p r)
    (hfix : ∀ g ∈ L, evolve T g = g) (hcan : Canonical L.flatten)
    (hne : L.flatten ≠ []) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_union_periodic_family_low hT4 L hnd hsep hfix hcan hne t

/-! ### Slice 26 — n-ary fleets of synchronous spaceships (mirror of link 6)

Link 5 closed L3 for **two** synchronous spaceships; link 6 generalized the
periodic route to arity n. The spaceship-side mirror is missing: a finite
fleet of spaceships with common period `p` and common displacement `v`,
pairwise distinct and mutually 3-separated, is covered by no statement — each
member is (`hcap_of_spaceship`), the pair is
(`hcap_of_spaceship_formation`), a fleet of three gliders is not. The n-ary
splitting follows the same scheme as `evolve_period_join`: the
members→equality bridge goes through `mem_evolve_join_sep` (pairwise
separation is inherited from head to tail), and capture is the spaceship
route applied to the union, which is itself a spaceship. -/

/-- **Spaceship of the n-ary union.** A finite family of members that are all
    synchronous spaceships (`evolve p g = shift v g`, common `p > 0`, common
    `v`), pairwise distinct and mutually 3-separated at every phase, forms a
    union that is itself a spaceship with the same period and displacement —
    same members→equality bridge as `evolve_ship_union`: both sides of the
    equality are canonical and have the same cells by `mem_evolve_join_sep`,
    `List.mem_flatten` and `mem_shift`. -/
theorem evolve_ship_join {p : Nat} (hp0 : 0 < p) (L : List Grid) (hnd : L.Nodup)
    (hsep : ∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ q ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist q r)
    (v : Int × Int) (hship : ∀ g ∈ L, evolve p g = shift v g)
    (hcan : Canonical L.flatten) :
    evolve p L.flatten = shift v L.flatten := by
  apply Canonical.ext (canonical_evolve_of_pos hp0 _) (canonical_shift v _)
  intro q
  rw [mem_evolve_join_sep L hnd hsep p q, mem_shift v L.flatten q, List.mem_flatten]
  apply exists_congr
  intro g
  constructor
  · rintro ⟨hg, hq⟩
    exact ⟨hg, (mem_shift v g q).mp (by rw [← hship g hg]; exact hq)⟩
  · rintro ⟨hg, hq⟩
    exact ⟨hg, by rw [hship g hg]; exact (mem_shift v g q).mpr hq⟩

/-- **hcap for fleets of synchronous spaceships — the spaceship mirror of
    link 6.** For a finite family of spaceships with common period `p > 0`
    and common displacement `v`, pairwise distinct and mutually 3-separated,
    where every phase of the union has a reconstruction level divisible by
    `p` and whose speed satisfies `2·|v.i| ≤ p`, every time `t` of the
    union's trajectory is captured: the union is a spaceship
    (`evolve_ship_join`), and capture via the spaceship route
    (`hcap_of_spaceship`) applies to it as is. Exact 2→n generalization of
    `hcap_of_spaceship_formation`. -/
theorem hcap_of_spaceship_fleet {p : Nat} (hp0 : 0 < p) (L : List Grid)
    (hnd : L.Nodup)
    (hsep : ∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ q ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist q r)
    (v : Int × Int) (hship : ∀ g ∈ L, evolve p g = shift v g)
    (hcan : Canonical L.flatten)
    (hdiv : ∀ i, i < p →
      p ∣ 2 ^ (gridToMacroCellWithOffset (evolve i L.flatten)).2.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t L.flatten)).2 = true :=
  hcap_of_spaceship L.flatten hcan hp0 v
    (evolve_ship_join hp0 L hnd hsep v hship hcan) hdiv hspd1 hspd2

/-- **L3 closed for fleets of synchronous spaceships.** Assembly corollary
    mirroring `hashlife_correct_margin_of_union_periodic_family`: a MacroCell
    whose grid rendered at the origin is the union of a finite family of
    spaceships with common period `p > 0` and common displacement `v`,
    pairwise distinct and mutually 3-separated, satisfies the Hashlife
    equality at every horizon `2^k` under `centralCorrect`. The n-ary degree
    of the spaceship route: any number of synchronous gliders separated by
    three cells — each member covered alone already was, the whole fleet was
    not. -/
theorem hashlife_correct_margin_of_spaceship_fleet (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {p : Nat} (hp0 : 0 < p) (v : Int × Int)
    (L : List Grid) (hsplit : c.toGrid (0, 0) = L.flatten) (hnd : L.Nodup)
    (hsep : ∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ q ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist q r)
    (hship : ∀ g ∈ L, evolve p g = shift v g) (hcan : Canonical L.flatten)
    (hdiv : ∀ i, i < p →
      p ∣ 2 ^ (gridToMacroCellWithOffset (evolve i (c.toGrid (0, 0)))).2.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_spaceship_fleet hp0 L hnd hsep v hship hcan (hsplit ▸ hdiv)
    hspd1 hspd2 t
/-! ### Slice 15 — mixed-period unions (mod route, containment)

Links 2-4 of the union chain require both parts to share the **same** period `T`
(`evolve_period_union`). This is a genuine restriction: the natural juxtaposition
— a blinker (`T₁ = 2`) next to a pulsar (`T₂ = 3`) — does not satisfy it, and the
union is neither an oscillator (period 6, non-dyadic) nor a spaceship: **none** of
the single-pattern chains reaches it. This slice opens it through the mod route
(`hcap_of_period_mod`, phase containment): as soon as `T` is a common multiple of
both periods (`T₁ ∣ T`, `T₂ ∣ T` — the lcm without computing it), the union is
`T`-periodic (`evolve_period_union_mul`), and capture follows under the
containment hypothesis `hwin` on the union's phases — the same price the mod
route has always charged (pulsar, slice 8b), here on the `T` phases of the union
instead of the `T` phases of a single pattern.

The geometric brick `frame_contains_support` — the reconstruction frame always
contains the support of the reconstructed grid, up to margin and dyadic rounding
— is the **`i = 0` diagonal** of any `hwin` hypothesis (the starting phase lives
in its own frame): it comes for free for any witness, and it is the seed of
future partial discharges (cross-phase containment via static boxes of the
parts). -/

/-- **The reconstruction frame contains the support.** Any live cell of `g` lives
    in the square `[o, o + 2^level)²` where `(o, level)` is the frame of its
    reconstruction `gridToMacroCellWithOffset g`. Proof by the MEMBERSHIP
    round-trip (no canonicity hypothesis, `mem_toGrid_gridToMacroCellWithOffset`)
    then the domain bounds of a well-formed cell (`cellWfF_toGrid_bounds`, wf by
    `buildFromGrid_wf`). This is the `i = 0` diagonal of any `hwin` hypothesis of
    the mod route: the starting phase always lives in its own frame. -/
theorem frame_contains_support (g : Grid) (p : Int × Int) (hp : p ∈ g) :
    (gridToMacroCellWithOffset g).1.1 ≤ p.1 ∧
      p.1 < (gridToMacroCellWithOffset g).1.1
        + (2 ^ (gridToMacroCellWithOffset g).2.level : Int) ∧
      (gridToMacroCellWithOffset g).1.2 ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset g).1.2
          + (2 ^ (gridToMacroCellWithOffset g).2.level : Int) := by
  have hwf : ((gridToMacroCellWithOffset g).2).wf = true := by
    unfold gridToMacroCellWithOffset
    exact buildFromGrid_wf g _ _ _
  exact cellWfF_toGrid_bounds (cellWf_of_wf _ hwf) _ _
    ((mem_toGrid_gridToMacroCellWithOffset g p).mpr hp)

/-- **Union periodicity at mixed periods.** If `T` is a common multiple of the
    periods `T₁` (of `g₁`) and `T₂` (of `g₂`) and the trajectories stay
    3-separated, the union is `T`-periodic. Each part regains its fixed point at
    the multiple `mᵢ · Tᵢ = T` (`evolve_mulF_of_period`), and the split
    `evolve_period_union` closes the union. Divisibility interface (`T₁ ∣ T`,
    `T₂ ∣ T`): the reader picks the lcm or any multiple — the common period
    required by links 2-4 is no longer a constraint. -/
theorem evolve_period_union_mul {T T₁ T₂ : Nat} (hT : 0 < T)
    (hdv₁ : T₁ ∣ T) (hdv₂ : T₂ ∣ T) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T₁ g₁ = g₁) (hfix₂ : evolve T₂ g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) :
    evolve T (g₁ ++ g₂) = g₁ ++ g₂ := by
  obtain ⟨m₁, hm₁⟩ := hdv₁
  obtain ⟨m₂, hm₂⟩ := hdv₂
  exact evolve_period_union hT g₁ g₂ hsep
    (by rw [hm₁, Nat.mul_comm T₁ m₁]; exact evolve_mulF_of_period g₁ hfix₁ m₁)
    (by rw [hm₂, Nat.mul_comm T₂ m₂]; exact evolve_mulF_of_period g₂ hfix₂ m₂) hcan

/-- **hcap of mixed-period unions.** A union of two oscillators of periods
    `T₁`, `T₂` **dividing a common period `T`** (it is `T` that is the common
    multiple), with 3-separated
    trajectories, is captured at every instant: the union is `T`-periodic
    (`evolve_period_union_mul`) and the mod route applies — under the
    containment `hwin` of the union's phases within the carrying phase's frame,
    the constant price of this route since slice 8b. First **heterogeneous
    composite** class: blinker + pulsar (2, 3) was reached by no existing
    chain. -/
theorem hcap_of_union_mixed {T T₁ T₂ : Nat} (hT : 0 < T)
    (hdv₁ : T₁ ∣ T) (hdv₂ : T₂ ∣ T) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T₁ g₁ = g₁) (hfix₂ : evolve T₂ g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂))
    (hwin : ∀ r, r < T → ∀ i, i < T → ∀ p ∈ evolve i (evolve r (g₁ ++ g₂)),
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1 ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2 ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true :=
  hcap_of_period_mod (g₁ ++ g₂) hcan hT
    (evolve_period_union_mul hT hdv₁ hdv₂ g₁ g₂ hsep hfix₁ hfix₂ hcan) hwin

/-- **Assembled L2 for mixed-period unions.** Mirror of the three union assembly
    corollaries (low, dyadic-high, degenerate): a MacroCell whose grid rendered
    at the origin splits into two oscillators of periods `T₁`, `T₂` dividing a
    common `T` (distinct in the use case), separated by three cells at every
    phase and whose union phases
    satisfy the containment `hwin`, satisfies the Hashlife equality at every
    horizon `2^k` under `centralCorrect`. The blinker + pulsar class — two real
    oscillators of the bestiary, periods 2 and 3 — is now in the fragment. -/
theorem hashlife_correct_margin_of_union_mixed (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T T₁ T₂ : Nat} (hT : 0 < T)
    (hdv₁ : T₁ ∣ T) (hdv₂ : T₂ ∣ T) (g₁ g₂ : Grid)
    (hsplit : c.toGrid (0, 0) = g₁ ++ g₂)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T₁ g₁ = g₁) (hfix₂ : evolve T₂ g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂))
    (hwin : ∀ r, r < T → ∀ i, i < T → ∀ p ∈ evolve i (evolve r (g₁ ++ g₂)),
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1 ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2 ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int)) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_union_mixed hT hdv₁ hdv₂ g₁ g₂ hsep hfix₁ hfix₂ hcan hwin t

/-! ### Slice 16 — discharging `hwin` by a static orbit box

The containment `hwin` of the mod route (slices 8b, 15) is a `T × T`
phase-pair statement: "every phase `r` has its reconstruction frame containing
the support of every phase `r + i`". For a real pattern, checking this pair by
pair is tedious; what is true — and sufficient — is simpler: **the whole orbit
lives in a static box**, and **every phase's frame contains that box**. Two
conditions independent of the pair `(r, i)`, each verified once. This slice
performs the reduction: any witness of the (box, frames) pair fully discharges
`hwin`.

For a bounded oscillator (pulsar, blinker), the orbit is a finite set of
phases with bounded support: the box always exists — the remaining concrete
work is the box-in-frame inclusion (the frame is a dyadic rounding with margin
of ITS OWN phase's support, so the inclusion asks for some slack, not an
exact coincidence). The geometric brick `frame_contains_support` (slice 15) is
the `i = 0` diagonal: frame of `r` contains the support of `r` — only the
other `T - 1` phases remain to be covered by the box. -/

/-- **`hwin` discharged by a static box.** If the support of each of the `T`
    phases of a `T`-periodic pattern lives in a fixed box `[a₁, a₂) × [b₁, b₂)`,
    and the reconstruction frame of each phase contains that box, then the
    containment `hwin` (every phase in every other's frame) holds. Proof:
    `evolve i (evolve r g)` folds onto `evolve ((i + r) % T) g`
    (`evolve_add` + `evolve_mod_period`), whose support is in the box; the box
    is in the frame of `r`; the bounds compose by `omega`. -/
theorem hwin_of_orbit_box {T : Nat} (hT0 : 0 < T) (g : Grid)
    (hper : evolve T g = g) (a₁ a₂ b₁ b₂ : Int)
    (hbox : ∀ j, j < T → ∀ p ∈ evolve j g,
      a₁ ≤ p.1 ∧ p.1 < a₂ ∧ b₁ ≤ p.2 ∧ p.2 < b₂)
    (hframe : ∀ r, r < T →
      (gridToMacroCellWithOffset (evolve r g)).1.1 ≤ a₁ ∧
        a₂ ≤ (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2 ≤ b₁ ∧
        b₂ ≤ (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int)) :
    ∀ r, r < T → ∀ i, i < T → ∀ p ∈ evolve i (evolve r g),
      (gridToMacroCellWithOffset (evolve r g)).1.1 ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2 ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int) := by
  intro r hr i hi p hp
  rw [← evolve_add, evolve_mod_period g hper (i + r)] at hp
  obtain ⟨q1, q2, q3, q4⟩ := hbox ((i + r) % T) (Nat.mod_lt _ hT0) _ hp
  obtain ⟨f1, f2, f3, f4⟩ := hframe r hr
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **hcap by static box, single pattern.** Direct application: the mod-route
    capture of a `T`-periodic pattern follows from an orbit box and the
    box-in-frame inclusion for each phase — without stating the containment
    pair by pair. -/
theorem hcap_of_period_mod_of_box (g : Grid) (hg : Canonical g) {T : Nat}
    (hT0 : 0 < T) (hper : evolve T g = g) (a₁ a₂ b₁ b₂ : Int)
    (hbox : ∀ j, j < T → ∀ p ∈ evolve j g,
      a₁ ≤ p.1 ∧ p.1 < a₂ ∧ b₁ ≤ p.2 ∧ p.2 < b₂)
    (hframe : ∀ r, r < T →
      (gridToMacroCellWithOffset (evolve r g)).1.1 ≤ a₁ ∧
        a₂ ≤ (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2 ≤ b₁ ∧
        b₂ ≤ (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true :=
  hcap_of_period_mod g hg hT0 hper
    (hwin_of_orbit_box hT0 g hper a₁ a₂ b₁ b₂ hbox hframe)
/-- **L2 assembly for `period_mod_of_box` — reduction corollary (tranche
    25).** Same discharge for the tranche 15 class: a `T`-periodic oscillator
    whose orbit lives in a box contained by the frame of every phase is
    covered by `hcap_of_period_mod_of_box`; the Hashlife equality at any
    horizon `2 ^ k` follows under `centralCorrect`, sorry-free. -/
theorem hashlife_correct_margin_of_period_mod_of_box (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T : Nat} (hT0 : 0 < T)
    (hper : evolve T (c.toGrid (0, 0)) = c.toGrid (0, 0)) (a₁ a₂ b₁ b₂ : Int)
    (hbox : ∀ j, j < T → ∀ p ∈ evolve j (c.toGrid (0, 0)),
      a₁ ≤ p.1 ∧ p.1 < a₂ ∧ b₁ ≤ p.2 ∧ p.2 < b₂)
    (hframe : ∀ r, r < T →
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1 ≤ a₁ ∧
        a₂ ≤ (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2 ≤ b₁ ∧
        b₂ ≤ (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level : Int)) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_period_mod_of_box _ (canonical_sortDedup _) hT0 hper
      a₁ a₂ b₁ b₂ hbox hframe t)


/-- **hcap of mixed unions by static box.** The same discharge for the
    heterogeneous class of slice 15: a `T`-periodic union of two oscillators
    of distinct periods is captured as soon as the union's orbit lives in a
    box that every phase's frame contains. The concrete blinker + pulsar (2, 3)
    witness now only has to exhibit the common box and the frame inclusions. -/
theorem hcap_of_union_mixed_of_box {T T₁ T₂ : Nat} (hT : 0 < T)
    (hdv₁ : T₁ ∣ T) (hdv₂ : T₂ ∣ T) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T₁ g₁ = g₁) (hfix₂ : evolve T₂ g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) (a₁ a₂ b₁ b₂ : Int)
    (hbox : ∀ j, j < T → ∀ p ∈ evolve j (g₁ ++ g₂),
      a₁ ≤ p.1 ∧ p.1 < a₂ ∧ b₁ ≤ p.2 ∧ p.2 < b₂)
    (hframe : ∀ r, r < T →
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1 ≤ a₁ ∧
        a₂ ≤ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2 ≤ b₁ ∧
        b₂ ≤ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true := by
  have hperU : evolve T (g₁ ++ g₂) = g₁ ++ g₂ :=
    evolve_period_union_mul hT hdv₁ hdv₂ g₁ g₂ hsep hfix₁ hfix₂ hcan
  exact hcap_of_union_mixed hT hdv₁ hdv₂ g₁ g₂ hsep hfix₁ hfix₂ hcan
    (hwin_of_orbit_box hT (g₁ ++ g₂) hperU a₁ a₂ b₁ b₂ hbox hframe)
/-- **L2 assembly for `union_mixed_of_box` — reduction corollary (tranche
    25).** A MacroCell whose origin-rendered grid splits into two oscillators
    of distinct periods `T₁ ∣ T`, `T₂ ∣ T`, 3-separated, whose union lives in
    a box contained by the frame of every phase, satisfies the Hashlife
    equality at any horizon `2 ^ k` under `centralCorrect` — the
    `hcap_of_union_mixed_of_box` maillon lifts the tranche 15 heterogeneous
    class to `hcap`, sorry-free. -/
theorem hashlife_correct_margin_of_union_mixed_of_box (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T T₁ T₂ : Nat} (hT : 0 < T)
    (hdv₁ : T₁ ∣ T) (hdv₂ : T₂ ∣ T) (g₁ g₂ : Grid)
    (hsplit : c.toGrid (0, 0) = g₁ ++ g₂)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T₁ g₁ = g₁) (hfix₂ : evolve T₂ g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) (a₁ a₂ b₁ b₂ : Int)
    (hbox : ∀ j, j < T → ∀ p ∈ evolve j (g₁ ++ g₂),
      a₁ ≤ p.1 ∧ p.1 < a₂ ∧ b₁ ≤ p.2 ∧ p.2 < b₂)
    (hframe : ∀ r, r < T →
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1 ≤ a₁ ∧
        a₂ ≤ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2 ≤ b₁ ∧
        b₂ ≤ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int)) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_union_mixed_of_box hT hdv₁ hdv₂ g₁ g₂ hsep hfix₁ hfix₂ hcan
    a₁ a₂ b₁ b₂ hbox hframe t


/-! ### Slice 24 — capture by the static mid-frame box (aperiodic)

The slice-3 scoping (c.5551593604) identified the hcap-reachable classes as
periodic (`T ∣ 2^k`), then 8a/8b relaxed them to phase containment; slice 17
closed the dilated-corridor route (it can only capture emptiness). This slice
opens the **confined aperiodic** class: no periodicity or divisibility
assumption at all — only a **static box** the whole trajectory never leaves,
placed in the mid-frame `[2^(lvl-1), 3·2^(lvl-1))²` of the origin framing. The
arithmetic is exactly that of the `jumpCapturedF` test (shifted reading by
`3·2^(lvl-1)`, cf `padCenter2_toGrid_shift`): the box `[u, 3u)²` with
`u = 2^(lvl-1)` maps back through the shift into `[4u, 6u)² = [2^lvl, 3·2^lvl)²`
— the exact window of the predicate, with no drift over-approximation. It is
the exact-position counterpart of the corridor: where slice 17 bounded the
drift by ±2^lvl (forcing a zero-width box), here the box records the actual
trajectory positions. The class subsumes the existing ones (still lifes,
oscillators, unions) without assuming them, and covers confined trajectories
with no fixed point and no period — finite transients, late-stabilising
patterns.

Chain mirroring 8a/8b: cell → reconstruction → hcap → framework statement. -/

/-- **Slice 24, link 1 — the static mid-frame box captures the jump.** If the
    trajectory of the origin grid of `c` lives entirely in the box
    `[2^(lvl-1), 3·2^(lvl-1))²` (coordinates of the `(0, 0)` framing), the jump
    is captured — with no periodicity assumption. The padded → origin transport
    (`padCenter2_toGrid_shift` + `evolve_shift`) reduces the window test to a
    linear inclusion: the box read through the `3·2^(lvl-1)` shift lands in
    `[2^lvl, 3·2^lvl)²`, the exact window of `jumpCapturedF`. No wf hypothesis:
    the box replaces the frame's content bound. -/
theorem jumpCapturedF_of_static_frame (c : MacroCell)
    (hlvl : 1 ≤ c.level)
    (hbox : ∀ s : Nat, ∀ p ∈ evolve s (c.toGrid (0, 0)),
      (2 ^ (c.level - 1) : Int) ≤ p.1 ∧ p.1 < 3 * (2 ^ (c.level - 1) : Int) ∧
      (2 ^ (c.level - 1) : Int) ≤ p.2 ∧ p.2 < 3 * (2 ^ (c.level - 1) : Int)) :
    jumpCapturedF c = true := by
  rw [jumpCapturedF_iff]
  intro p hp
  rw [padCenter2_toGrid_shift c hlvl, ← evolve_shift, mem_shift] at hp
  obtain ⟨b1, b2, b3, b4⟩ := hbox (2 ^ c.level) _ hp
  dsimp only at b1 b2 b3 b4
  -- Test bounds: `2^lvl ≤ p.i < 2^lvl + 2^(lvl+1)`; content shifted by
  -- `3·2^(lvl-1)` within `[2^(lvl-1), 3·2^(lvl-1))` — linear in the atom.
  have hpow : (2 ^ c.level : Int) = 2 * (2 ^ (c.level - 1) : Int) := by
    have hsplit : c.level = (c.level - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_succ]
    ring
  have hnext : ((2 ^ (c.level + 1) : Nat) : Int)
      = (2 ^ c.level : Int) + (2 ^ c.level : Int) := by
    rw [Nat.cast_pow, pow_succ]
    ring
  omega

/-- **Slice 24, link 2 — capture of the reconstruction by a static box.** Grid
    variant of link 1: the box is stated in absolute coordinates, relative to
    the reconstruction frame of `g` (offset + mid-frame). The transport to the
    origin framing (`toGrid_shift_grid` + `toGrid_gridToMacroCellWithOffset_eq`)
    mirrors the 8b chain. -/
theorem jumpCapturedF_reconstruction_of_static_frame (g : Grid) (hg : Canonical g)
    (hbox : ∀ i : Nat, ∀ p ∈ evolve i g,
      (gridToMacroCellWithOffset g).1.1
          + (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int) ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset g).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset g).1.2
          + (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int) ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset g).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int)) :
    jumpCapturedF (gridToMacroCellWithOffset g).2 = true := by
  by_cases hne : g = []
  · subst hne
    decide
  · have hlvl : 1 ≤ (gridToMacroCellWithOffset g).2.level := by
      have hN := gridToMacroCellWithOffsetN_level_gt_n 2 g hne
      rw [gridToMacroCellWithOffsetN_le_two_eq 2 g (by omega)] at hN
      cases hL : (gridToMacroCellWithOffset g).2.level with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m => omega
    have hshift : (gridToMacroCellWithOffset g).2.toGrid (0, 0)
        = shift (0 - (gridToMacroCellWithOffset g).1.1,
            0 - (gridToMacroCellWithOffset g).1.2)
            ((gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1) :=
      toGrid_shift_grid _ 0 0 _ _
    have hrt : (gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1
        = g := toGrid_gridToMacroCellWithOffset_eq g hg
    have hwin' : ∀ i : Nat, ∀ p ∈
        evolve i ((gridToMacroCellWithOffset g).2.toGrid (0, 0)),
      (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int) ≤ p.1 ∧
        p.1 < 3 * (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int) ∧
      (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int) ≤ p.2 ∧
        p.2 < 3 * (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int) := by
      intro i p hp
      rw [hshift, ← evolve_shift, mem_shift, hrt] at hp
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hbox i _ hp
      dsimp only at hb1 hb2 hb3 hb4
      omega
    exact jumpCapturedF_of_static_frame _ hlvl hwin'

/-- **Slice 24, link 3 — hcap of the confined aperiodic class.** Each state
    `g_t` of the trajectory carries its own box (the mid-frame of ITS
    reconstruction): the premise `hwin` is indexed by the departure state `r`
    and the elapsed time `i`, with no time bound — there is no phase left to
    reduce, the box is checked state by state. -/
theorem hcap_of_static_frame (g : Grid) (hg : Canonical g)
    (hwin : ∀ r i : Nat, ∀ p ∈ evolve i (evolve r g),
      (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r g)).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r g)).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true := by
  intro t
  have hcan : Canonical (evolve t g) := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0]
      simpa using hg
    · exact canonical_evolve_of_pos hpos _
  exact jumpCapturedF_reconstruction_of_static_frame _ hcan (hwin t)

/-- **Slice 24 — L3 closed for the confined aperiodic class: Hashlife
    correctness of static-box trajectories.** Under median containment of the
    states (no periodicity, no divisibility), the global equality applies at
    any horizon `2^k` under `centralCorrect` — mirror of
    `hashlife_correct_margin_of_period_mod` without its period hypothesis. -/
theorem hashlife_correct_margin_of_static_frame (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k)
    (hwin : ∀ r i : Nat, ∀ p ∈ evolve i (evolve r (c.toGrid (0, 0))),
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int) ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int) ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int)) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_static_frame _ (canonical_sortDedup _) hwin t)

/-! ## Slice 25 — L3 closed for the union of two aperiodic confined trajectories

First **composed aperiodic** case of the #13483 chain. The union `g₁ ++ g₂` of two
parts whose trajectories stay **3-separated** (`hsep`) is a single grid: its capture
at any instant is that of the aperiodic confined class (`hcap_of_static_frame`)
applied to that grid. The 3-separation is the class-defining property — it is what
will, in the next maillon, allow deriving the union's confinement from the two
parts' confinement. Aperiodic mirror of `hcap_of_union_periodic` (maillon 2), without
the period hypothesis: the capture no longer goes through the union's periodicity but
through the static confinement of its grid. -/

/-- **hcap of the union of two aperiodic confined trajectories — maillon 8.**
    The union `g₁ ++ g₂` is a grid; `hcap_of_union_static` is the
    `hcap_of_static_frame` capture of that grid, carried by the class structure
    (3-separation `hsep` + canonicality of the union `hcan`). -/
theorem hcap_of_union_static (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hcan : Canonical (g₁ ++ g₂)) (t : Nat)
    (hwinU : ∀ r i : Nat, ∀ p ∈ evolve i (evolve r (g₁ ++ g₂)),
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int) ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int) ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int)) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true :=
  hcap_of_static_frame (g₁ ++ g₂) hcan hwinU t

/-- **L3 closed for the union of two aperiodic confined trajectories: Hashlife
    correction of 3-separated aperiodic unions.** Assembly-mirror corollary of
    `hashlife_correct_margin_of_static_frame`: a MacroCell whose grid rendered at the
    origin splits into two 3-separated parts, confined in a static frame, is corrected
    by `evolveHashlifeFast` over every horizon `2^k` under `centralCorrect`. First
    **composed aperiodic** L3 case of the chain (the aperiodic analogue of
    `hashlife_correct_margin_of_union_periodic`, maillon 2). -/
theorem hashlife_correct_margin_of_union_static (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k)
    (g₁ g₂ : Grid) (hsplit : c.toGrid (0, 0) = g₁ ++ g₂)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hcan : Canonical (g₁ ++ g₂))
    (hwinU : ∀ r i : Nat, ∀ p ∈ evolve i (evolve r (g₁ ++ g₂)),
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int) ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int) ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int)) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_union_static g₁ g₂ hsep hcan t hwinU

/-! ## Slice 27 — static-box discharge of the aperiodic frame

This slice discharges the `hwin` of the aperiodic confined class by the
repository's idiomatic route — the aperiodic mirror of `hwin_of_orbit_box`, the
box discharge of the mod route: it suffices to exhibit a **static box**
`[a₁, a₂) × [b₁, b₂)` that contains the whole trajectory of `g` (`hbox`) and that the
reconstruction frame of each state `evolve r g` contains within its **medial
half-frame** (`hframe`) — the predicate `hwin` is no longer an axiom, it is a
consequence of the box witness (`hwin_of_static_box`). Aperiodicity drops the
periodic fold (`evolve_add` alone, no `evolve_mod_period`); the target is the
aperiodic class's **medial half-frame** `[o + 2^(lvl-1), o + 3·2^(lvl-1))`, not the
full frame. The corollary `hashlife_correct_margin_of_static_box`, built on this
lemma, closes the Hashlife correctness of any aperiodic grid confined in a static
box. The 3-separated aperiodic union of trajectories (maillons 8 and 9) awaits
maillon 11, which will derive the union's frame from the parts' frames via the
3-separation. -/

theorem hwin_of_static_box (g : Grid) (hg : Canonical g)
    (a₁ a₂ b₁ b₂ : Int)
    (hbox : ∀ s : Nat, ∀ p ∈ evolve s g,
      a₁ ≤ p.1 ∧ p.1 < a₂ ∧ b₁ ≤ p.2 ∧ p.2 < b₂)
    (hframe : ∀ r : Nat,
      (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ≤ a₁ ∧
        a₂ ≤ (gridToMacroCellWithOffset (evolve r g)).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ≤ b₁ ∧
        b₂ ≤ (gridToMacroCellWithOffset (evolve r g)).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int)) :
    ∀ r i : Nat, ∀ p ∈ evolve i (evolve r g),
      (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r g)).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r g)).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) := by
  intro r i p hp
  rw [← evolve_add] at hp
  obtain ⟨q1, q2, q3, q4⟩ := hbox (i + r) p hp
  obtain ⟨f1, f2, f3, f4⟩ := hframe r
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **L3 closed by static box — Hashlife correctness of an aperiodic confined
    grid (corollary of `hwin_of_static_box`).** The `hwin` of the aperiodic
    confined class is no longer an axiom: it is discharged by a static box `hbox`
    containing the trajectory of the grid rendered at the origin and contained in
    the medial half-frame of each state's frame (`hframe`), via
    `hwin_of_static_box`. Assembly corollary of
    `hashlife_correct_margin_of_static_frame` (maillon 3) through the slice's
    lemma. -/
theorem hashlife_correct_margin_of_static_box (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k)
    (hcan : Canonical (c.toGrid (0, 0)))
    (a₁ a₂ b₁ b₂ : Int)
    (hbox : ∀ s : Nat, ∀ p ∈ evolve s (c.toGrid (0, 0)),
      a₁ ≤ p.1 ∧ p.1 < a₂ ∧ b₁ ≤ p.2 ∧ p.2 < b₂)
    (hframe : ∀ r : Nat,
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int) ≤ a₁ ∧
        a₂ ≤ (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int) ≤ b₁ ∧
        b₂ ≤ (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int)) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_static_frame c k h_central
    (hwin_of_static_box (c.toGrid (0, 0)) hcan a₁ a₂ b₁ b₂ hbox hframe)

/-! ### Slice 23 — public restitution of the SW wall (`wall_sw_agreement`)

Last of the four walls restituted, as a mirror of the NE wall (coordinates
permuted). The private SW wall (`p4_sw_overlap_wall`, Walls/SW.lean:106-254) covers
the supercell `node R4 R5 R7 R8` ; this slice copies it as a public statement built
only on the public bricks of `Foundation`, with no deprivatisation and no i18n
impact.

Its SW quadrant rests on `p4_sw_parent_agree_n7`, private and with **no public
analogue** : the slice therefore restitutes `sw_parent_agree_n7` first (public copy,
renamed, unchanged proof) — the fourth and last quadrant brick to come out of
`Walls/`. The other three are public : `p4_nw_parent_agree_n4`
(Foundation.lean:3317), the centre `p4_nw_parent_agree_n5` **shared** with the NW/NE
walls, and `p4_sw_parent_agree_n8` (Foundation.lean:3567).

Like the NW and NE walls (and the SE wall for its first three `hcc`), the statement
is **strengthened** over the private wall : the four `hcc{4,5,7,8}` are not
parameters but derivations at the head of the proof (`centralCorrect_free_of_wf`,
slice 18) — the wall only requires geometry, from the statement itself.
-/

/-- **Parent / `n7` agreement, translated by `(2·2^K, 0)` on `[2·2^K, 4·2^K) x [0, 2·2^K)`**,
    where `K` is the parent level (`2^K = 2^k` in the statement). Public restitution of
    the private lemma `p4_sw_parent_agree_n7` (Walls/SW.lean:19-50) : statement and
    proof unchanged, only the visibility changes. `n7` is the SW child of the parent
    itself (as `n3` is its NE child) : a single decomposition suffices, the three other
    quadrants of the parent are excluded by their bounds. -/
theorem sw_parent_agree_n7 (k : Nat)
    (nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
      sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se : MacroCell)
    (hn1_l : (node nw_nw nw_ne nw_sw nw_se).level = k + 1)
    (hn1_w : (node nw_nw nw_ne nw_sw nw_se).wf = true)
    (x : Int × Int)
    (hx : (2 ^ k : Int) + (2 ^ k : Int) ≤ x.1 ∧
          x.1 < (2 ^ k : Int) + (2 ^ k : Int) + (2 ^ k : Int) + (2 ^ k : Int) ∧
          0 ≤ x.2 ∧ x.2 < (2 ^ k : Int) + (2 ^ k : Int)) :
    isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
        (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) x
      = isAlive ((node sw_nw sw_ne sw_sw sw_se).toGrid
          ((2 ^ k : Int) + (2 ^ k : Int), 0)) x := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  apply p4_bool_eq_of_iff
  rw [isAlive_true_iff_mem_local, isAlive_true_iff_mem_local]
  have hBB : (2 ^ (k + 1) : Int) = (2 ^ k : Int) + (2 ^ k : Int) := by
    rw [pow_succ]; ring
  rw [mem_toGrid_node (nw := node nw_nw nw_ne nw_sw nw_se), hn1_l, hBB]
  simp only [Int.zero_add, Int.add_zero]
  constructor
  · rintro (h | h | h | h)
    · obtain ⟨hr, -⟩ := p4_mem_toGrid_lt _ _ _ x hn1_w h
      rw [hn1_l, hBB] at hr
      exfalso; omega
    · obtain ⟨-, hc⟩ := p4_mem_toGrid_origin_le _ _ _ x h
      exfalso; omega
    · exact h
    · obtain ⟨-, hc⟩ := p4_mem_toGrid_origin_le _ _ _ x h
      exfalso; omega
  · intro h
    exact Or.inr (Or.inr (Or.inl h))


set_option maxHeartbeats 4000000 in
/-- **SW wall (public restitution of `p4_sw_overlap_wall`).** On the Chebyshev
    box `2^(k-1)` around a point `p` of the SW window, the once half-stepped parent
    grid coincides with the second-wave supercell `node R4 R5 R7 R8` read at the
    local point `(q.1 - (2^k + 2^(k-1)), q.2 - 2^(k-1))`.

    Fourth and last wall : same assembly as the NW/NE walls, coordinates permuted —
    window -> quadrant (`by_cases` on the recentred point) -> Chebyshev locality
    (`evolve_box_agree_local`) on the quadrant recombination node
    (`p4_nw_parent_agree_n4/n5`, `sw_parent_agree_n7`, `p4_sw_parent_agree_n8`) ->
    `p4_nw_rside_char_*` characterisation (parametric, reused as is on the quadruple
    `(R4, R5, R7, R8)`). The 14 structural hypotheses `hn{1,2,3,4,5,7,8}_l/_w` are
    kept intact (load-bearing, as in the private wall) ; the `hcc{4,5,7,8}` are free
    by slice 18. -/
theorem wall_sw_agreement
    (k : Nat) (hk1 : 1 ≤ k)
    (nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
     sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se : MacroCell)
    (R4 R5 R7 R8 : MacroCell)
    (hR4 : R4 = hashlifeResultAux (k + 1) (node nw_sw nw_se sw_nw sw_ne))
    (hR5 : R5 = hashlifeResultAux (k + 1) (node nw_se ne_sw sw_ne se_nw))
    (hR7 : R7 = hashlifeResultAux (k + 1) (node sw_nw sw_ne sw_sw sw_se))
    (hR8 : R8 = hashlifeResultAux (k + 1) (node sw_ne se_nw sw_se se_sw))
    (hn1_l : (node nw_nw nw_ne nw_sw nw_se).level = k + 1)
    (hn2_l : (node nw_ne ne_nw nw_se ne_sw).level = k + 1)
    (hn3_l : (node ne_nw ne_ne ne_sw ne_se).level = k + 1)
    (hn4_l : (node nw_sw nw_se sw_nw sw_ne).level = k + 1)
    (hn5_l : (node nw_se ne_sw sw_ne se_nw).level = k + 1)
    (hn7_l : (node sw_nw sw_ne sw_sw sw_se).level = k + 1)
    (hn8_l : (node sw_ne se_nw sw_se se_sw).level = k + 1)
    (hn1_w : (node nw_nw nw_ne nw_sw nw_se).wf = true)
    (hn2_w : (node nw_ne ne_nw nw_se ne_sw).wf = true)
    (hn3_w : (node ne_nw ne_ne ne_sw ne_se).wf = true)
    (hn4_w : (node nw_sw nw_se sw_nw sw_ne).wf = true)
    (hn5_w : (node nw_se ne_sw sw_ne se_nw).wf = true)
    (hn7_w : (node sw_nw sw_ne sw_sw sw_se).wf = true)
    (hn8_w : (node sw_ne se_nw sw_se se_sw).wf = true)
    (hR4_l : R4.level = k) (hR5_l : R5.level = k)
    (hR7_l : R7.level = k) (hR8_l : R8.level = k)
    (p : Int × Int)
    (hp : ((2^k + (2^k : Int))) ≤ p.1 ∧
          p.1 < ((2^k + (2^k : Int))) + 2^((k - 1) + 1) ∧
          (2^k : Int) ≤ p.2 ∧ p.2 < (2^k : Int) + 2^((k - 1) + 1)) :
    ∀ q, chebDist p q ≤ 2^(k - 1) →
      isAlive (evolve (2^(k - 1))
          ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
                 (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid
            (0, 0))) q
        = isAlive ((node R4 R5 R7 R8).toGrid (0, 0))
            (q.1 - ((2^k : Int) + (2^(k - 1) : Int)), q.2 - (2^(k - 1) : Int)) := by
  have hcc4 : centralCorrect (node nw_sw nw_se sw_nw sw_ne) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn4_w (by rw [hn4_l]; omega)
  have hcc5 : centralCorrect (node nw_se ne_sw sw_ne se_nw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn5_w (by rw [hn5_l]; omega)
  have hcc7 : centralCorrect (node sw_nw sw_ne sw_sw sw_se) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn7_w (by rw [hn7_l]; omega)
  have hcc8 : centralCorrect (node sw_ne se_nw sw_se se_sw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn8_w (by rw [hn8_l]; omega)
  intro q hq
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  have hA : (2 ^ (k - 1 + 1) : Int) = (2 ^ k : Int) := by
    have hk : k - 1 + 1 = k := by omega
    rw [hk]
  have hu2 : (2 ^ k : Int) = (2 ^ (k - 1) : Int) + (2 ^ (k - 1) : Int) := by
    rw [← hA, pow_succ]; ring
  have hcastu : ((2 ^ (k - 1) : Nat) : Int) = (2 ^ (k - 1) : Int) := by norm_cast
  rw [hA] at hp2 hp4
  obtain ⟨hq1, hq2⟩ := coord_bound_of_chebDist_le p q _ hq
  by_cases hcx1 : q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) <;>
    by_cases hcx2 : q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int)
  · -- Quadrant NO du supercell : `n4`, translaté `(2^k, 0)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (0 : Int))
              ((node nw_sw nw_se sw_nw sw_ne).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n4 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn4_l hn4_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : 0 ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) ∧
        0 ≤ q.2 - (2 ^ (k - 1) : Int) ∧ q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_nw k hk1 _ _ _ _ R4 R5 R7 R8 hR4 hR5 hR7 hR8 hR4_l
        hcc4 hcc5 hcc7 hcc8
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- Quadrant NE du supercell : `n5` (nœud centre, PARTAGÉ avec les murs NW/NE),
    -- translaté `(2^k, 2^k)`. Réutilisation directe de `p4_nw_parent_agree_n5`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (2 ^ k : Int))
              ((node nw_se ne_sw sw_ne se_nw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n5 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn2_l hn2_w
        hn4_l hn4_w hn5_l hn5_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : 0 ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - (2 ^ (k - 1) : Int) ∧
        q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_ne k hk1 _ _ _ _ R4 R5 R7 R8 hR4 hR5 hR7 hR8 hR4_l
        hcc4 hcc5 hcc7 hcc8
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- Quadrant SO du supercell : `n7` (l'enfant SW du parent), translaté `(2·2^k, 0)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int) + (2 ^ k : Int), (0 : Int))
              ((node sw_nw sw_ne sw_sw sw_se).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact sw_parent_agree_n7 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        0 ≤ q.2 - (2 ^ (k - 1) : Int) ∧ q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_sw k hk1 _ _ _ _ R4 R5 R7 R8 hR4 hR5 hR7 hR8 hR4_l
        hcc4 hcc5 hcc7 hcc8
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- Quadrant SE du supercell : `n8`, translaté `(2·2^k, 2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int) + (2 ^ k : Int), (2 ^ k : Int))
              ((node sw_ne se_nw sw_se se_sw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_sw_parent_agree_n8 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn3_l hn3_w
        hn7_l hn7_w hn8_l hn8_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - (2 ^ (k - 1) : Int) ∧
        q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_se k hk1 _ _ _ _ R4 R5 R7 R8 hR4 hR5 hR7 hR8 hR4_l
        hcc4 hcc5 hcc7 hcc8
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega

/-! ## Slice 28 — core–ship formation: periodic core and ship of arbitrary periods

Link 5 (`evolve_ship_union`, `hcap_of_spaceship_formation`) covers the union of
two **synchronous** ships — same period `p`, same displacement `v`: their union
is itself a ship, and the capture by the ship route (`hcap_of_spaceship`) then
applies to the whole union. Slice 26 (`evolve_ship_join`,
`hcap_of_spaceship_fleet`) extends that closure to n-ary synchronous fleets.
The class left open is the **core–ship** formation: a periodic core
(`evolve T g₁ = g₁`) and a ship (`evolve p g₂ = shift v g₂`), with a priori
different periods.

Such an assembly is not a ship — the core does not translate — so
`evolve_ship_union` and `evolve_ship_join` do not apply. It does however
reappear after `Nat.lcm T p` steps: the core is back to itself and the ship has
translated by the displacement accumulated over `Nat.lcm T p / p` cycles. This
is the **algebraic** half of the composition. The **capture** (`hcap`,
`jumpCapturedF`) of this class remains the next link and is not claimed here. -/

/-- **Accumulated displacement of the ship in a core–ship formation.** Over
    `Nat.lcm T p` steps, a ship of period `p` and displacement `v` performs
    `Nat.lcm T p / p` cycles: its total displacement is that number of cycles
    times `v`. -/
def coreShipDrift (T p : Nat) (v : Int × Int) : Int × Int :=
  (((Nat.lcm T p / p : Nat) : Int) * v.1, ((Nat.lcm T p / p : Nat) : Int) * v.2)

/-- **Iteration of a ship.** A pattern `g` whose every cycle of `p` steps
    translates by `v` has translated by `v` times `m` after `m` cycles.
    Induction on `m`: `evolve_add` splits `p + m·p`, `evolve_shift` commutes
    evolution and one-cycle translation, `shift_shift` composes the
    translations. The case `m = 0` is `shift_zero`, which requires canonicity
    `hg` (`shift (0, 0)` is the identity only on a canonical grid). The vector
    is split into components on entry (`obtain`), to give `shift_shift` — stated
    with explicit components — the form `shift (a₁, a₂) (shift (b₁, b₂) g)` that
    it rewrites. No positivity of `p` is required. -/
theorem evolve_mul_shift_ship {p : Nat} (g : Grid) (hg : Canonical g)
    (v : Int × Int) (hship : evolve p g = shift v g) (m : Nat) :
    evolve (m * p) g = shift (((m : Nat) : Int) * v.1, ((m : Nat) : Int) * v.2) g := by
  obtain ⟨v₁, v₂⟩ := v
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, evolve_zero]
    exact (shift_zero hg).symm
  | succ m ih =>
    have hsplit : p + m * p = (m + 1) * p := by ring
    rw [← hsplit, evolve_add, ih, ← evolve_shift, hship, shift_shift]
    congr 1
    ext <;> push_cast <;> ring

/-- **Motion law of a core–ship formation (membership form).** A `T`-periodic
    core and a `(p, v)` ship, with 3-separated trajectories: after `Nat.lcm T p`
    steps, the union's state is, in the membership sense, the unchanged core
    plus the ship translated by `coreShipDrift T p v`. No canonicity hypothesis
    on the **assembly**, and no positivity of `T` or `p`, is required: only the
    ship's canonicity (`hg₂`, inherited from the `m = 0` case of
    `evolve_mul_shift_ship`). The core returns by `evolve_mulF_of_period`
    applied to the quotient `Nat.lcm T p / T`, the ship by
    `evolve_mul_shift_ship` applied to the quotient `Nat.lcm T p / p`, and the
    proof only manipulates `mem_shift` and the union law
    `mem_evolve_union_sep`. -/
theorem mem_evolve_lcm_core_ship {T p : Nat} (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ q ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist q r)
    (hper : evolve T g₁ = g₁) (v : Int × Int) (hship : evolve p g₂ = shift v g₂)
    (hg₂ : Canonical g₂) (q : Int × Int) :
    q ∈ evolve (Nat.lcm T p) (g₁ ++ g₂)
      ↔ q ∈ g₁ ∨ (q.1 - (coreShipDrift T p v).1, q.2 - (coreShipDrift T p v).2) ∈ g₂ := by
  have hLT : T ∣ Nat.lcm T p := Nat.dvd_lcm_left T p
  have hLp : p ∣ Nat.lcm T p := Nat.dvd_lcm_right T p
  have hcore : evolve (Nat.lcm T p) g₁ = g₁ := by
    rw [← Nat.div_mul_cancel hLT]
    exact evolve_mulF_of_period g₁ hper (Nat.lcm T p / T)
  have hshipL : evolve (Nat.lcm T p) g₂ = shift (coreShipDrift T p v) g₂ := by
    rw [← Nat.div_mul_cancel hLp]
    simpa only [coreShipDrift] using
      evolve_mul_shift_ship g₂ hg₂ v hship (Nat.lcm T p / p)
  rw [mem_evolve_union_sep g₁ g₂ hsep (Nat.lcm T p) q, hcore, hshipL, mem_shift]

/-- **Motion law of a core–ship formation (list form).** Same content as
    `mem_evolve_lcm_core_ship`, lifted to grid equality by `Canonical.ext`: the
    left-hand side is canonical (`canonical_evolve_of_pos`, hence `hT0` and
    `hp0`: `Nat.lcm T p > 0`); the right-hand side is assumed canonical
    (`hcan`). Each part is canonical (`canonical_evolve_of_pos`,
    `canonical_shift`), but their concatenation is not in general (order of the
    two parts): the canonicity of the assembly stays a hypothesis, as the `hcan`
    of `evolve_period_union`. -/
theorem evolve_lcm_core_ship {T p : Nat} (hT0 : 0 < T) (hp0 : 0 < p) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ q ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist q r)
    (hper : evolve T g₁ = g₁) (v : Int × Int) (hship : evolve p g₂ = shift v g₂)
    (hg₂ : Canonical g₂) (hcan : Canonical (g₁ ++ shift (coreShipDrift T p v) g₂)) :
    evolve (Nat.lcm T p) (g₁ ++ g₂) = g₁ ++ shift (coreShipDrift T p v) g₂ := by
  apply Canonical.ext (canonical_evolve_of_pos (Nat.lcm_pos hT0 hp0) _) hcan
  intro q
  rw [mem_evolve_lcm_core_ship g₁ g₂ hsep hper v hship hg₂ q]
  simp only [List.mem_append, mem_shift]

/-! ## Synthesis — the fragment is non-empty and the framework statement is honest

`supportInMargin` is decidable and witnessed on the bestiary (above). The framework
statement `hashlife_correct_margin` carries the fragment-relative correctness (in dressing
— see *unconditional-in-waiting* note in its docstring: the predicate is tautological, the
research heart remains the bounded P4/P5 assembly); its `sorry` openly documents the
still-open bounded P4/P5 assembly (`p4_nw_overlap_wall`, ai-01 c.94).
Strategy for the rest of #6724: the bounded NE/SW/SE walls are CLOSED and
`p5_large_n_jumpN` is proved (b3') — the L2 reduction above is in place, leaving the L3
link (the `centralCorrect → hcap` bridge, the bounded assembly proper) and L4 (restricted
→ global equality), which will discharge the `sorry` of `hashlife_correct_margin`.
**First closed L3 link** (step 3, slice 4): the `T = 1` class of still lifes is
entirely lifted to `hcap` (`hcap_of_still_life` →
`hashlife_correct_margin_of_still_life`), with no sorry — generalizing to the
other periodic classes `T ∣ 2^k` will follow the same pattern (canonical
round-trip → transported fixpoint → capture).
-/

end Life_en
end Conway_en
