/-
Knots.ReidemeisterInvariance — Invariance of invariants under Reidemeister moves
================================================================================

Home of the invariance theorem: `alexanderPolynomialSigned` is invariant under
the three Reidemeister moves (issue #16650, tranche 3 of the Alexander socle,
strategy `docs/lean/alexander-strategy/c652-reidemeister-invariance.md`).

State (section 7, #2874): the theorem is not established. Unit-invariance is
refuted (sections 4 and 6), and the connected R3 move is for now characterised
by a **congruence**: under preserved head and arc partition,
`Δ₂ = -t · Δ₁ + (t² - 1) · q`.

Why a separate module: the theorem crosses `Reidemeister3Connected`
(`Knots.Reidemeister`) and `alexanderPolynomialSigned` (`Knots.Conway`).
`Knots.Conway` imports `Knots.Invariant`, which imports `Knots.Reidemeister` —
so importing `Knots.Conway` suffices to see both, and the converse would be a
cycle. This module is where the two theories meet.

English mirror of `ReidemeisterInvariance.lean` (FR canonical). Convention EPIC
#4980 (ratified 2026-07-04, cf `code-style.md` §Lean i18n): distinct FR + EN
sibling files — no inline bilingual block. The module docstring and the theorem
docstrings below differ from the FR version; the body signatures, proofs and
tactics remain byte-identical between the two files.
-/

import Knots.Conway_en

namespace Knots_en

/-! ## 1. The `i = 0` / `i ≥ 1` split (a point the strategy misses)

Strategy c652 (§4.1) presents R3 as "trivial by reindexation". Section 7
overturns that reading for both positions of the triangle: even outside the row
the designated minor deletes, the minor changes, by a multiple of `t² - 1`.

`alexanderPolynomialSigned` deletes the **first** row (`rest` = tail of
`crossings`) and the last column of the minor. Hence:

* **`i ≥ 1`** — the three rewritten rows of the triangle lie in the body of the
  matrix; the surgery changes neither the number of crossings nor the number of
  edges, and the arc partition is preserved at the class level (section 5
  below). It is nevertheless not a reindexation: row `i + 2` becomes `-t` times
  the former row `i` plus `(t² - 1)` times a correction row, and the designated
  minor follows the congruence `Δ₂ = -t · Δ₁ + (t² - 1) · q` (section 7). On a
  kink-free witness it is not even invariant up to a unit.
* **`i = 0`** — row 0 carries a vertex of the triangle, and that is precisely
  the row the designated minor **deletes**. The row identity of section 7 then
  involves a row absent from the minor: this case is not covered by the
  congruence. Under a preserved head it is empty; without one, the
  determinantal argument of sections 4.2-4.3 of the strategy (non-shared
  column, rank of the augmented minor) remains to be written — the witness of
  sections 3 to 6 illustrates it (triangle at position `0`, different heads).

The two cases are therefore of different nature and must be distinct theorems.
Conflating them would make `i = 0` look like a missing proof when the row
identity does not suffice there, and `i ≥ 1` look like a reindexation when the
minor changes there too.

## 2. The arc-partition preservation obligation

The argument expected for `i ≥ 1` (strategy: reindexation) rests on a premise the strategy **assumes
without proving**: `arcPartition` is preserved by the surgery.

Let us make the obstacle precise on the witness: the connected R3 surgery
rewrites the `(e2, e4)` pairs of the triangle's three crossings (cf
`Conway_en.lean`, `pairs := d.crossings.map (fun c => (c.e2, c.e4))`). On the
lake's witness (`reidemeister3Connected_satisfiable`), those pairs coincide as
**unordered** pairs —

    X : (2,8), (7,4), (8,6)      Y : (4,7), (2,8), (8,6)

— but only the **orientation** of the middle pair differs ((7,4) versus (4,7)),
and the rewritten crossings change **position** in the fold's list. The fold
sees oriented pairs taken in list order: the preservation is therefore **not
vacuous** — it requires absorbing both differences, through insensitivity to a
pair's orientation (`mergePair_symm`, #17429) and through commutation of the
fusions at the class level (`mergePair_mergePair_comm_equiv`, #17646). What is
preserved besides is the **multiset of labels** (docstring of
`Reidemeister3Connected`), whence `wf`.

This witness alone does not, however, ground the general preservation: a
diagram where the triangle's `(e2, e4)` pairs genuinely differ as a multiset
remains to be exhibited. This is the first lock of the tranche, before any
reindexation argument.
-/

/-! ## 3. Check: the R3 witness's arc partition is preserved

The witness is that of `reidemeister3Connected_satisfiable` (literals copied
verbatim): both diagrams are well formed (`decide` on `wf` in the lake), and
their arc partition — 5 classes for 10 edges — is **the same** on both sides of
the surgery. This is the positive control of section 2: the triangle's `(e2,e4)`
pairs there coincide unordered, with differing orientation and fold position —
the fold still yields the same partition, and it is `foldl_mergePair_swap`
(orientation) then `foldl_mergePair_permute_adjacent` (transposition of
positions) that justify it. The general form (on diagrams where the triangle's
pairs differ) is established in section 5.
-/

/-- Check of tranche 3 (step 1): on the witness pair of the connected R3 move,
    the surgery preserves `arcPartition` — the triangle's `(e2,e4)` pairs
    coincide unordered, and the fold absorbs their orientation and position
    differences (`foldl_mergePair_swap`, `foldl_mergePair_permute_adjacent`).
    This is the first premise the reindexation argument (case `i ≥ 1`) assumes;
    the general form is established by
    `Reidemeister3Connected.arcPartition_sameRel` (section 5). -/
theorem reidemeister3Connected_arcPartition_witness :
    arcPartition
        { crossings := [⟨1, 2, 7, 8⟩, ⟨3, 7, 9, 4⟩, ⟨9, 8, 5, 6⟩,
                        ⟨1, 2, 10, 10⟩, ⟨3, 4, 5, 6⟩], numEdges := 10 }
      = arcPartition
        { crossings := [⟨3, 4, 9, 7⟩, ⟨9, 2, 5, 8⟩, ⟨7, 8, 1, 6⟩,
                        ⟨1, 2, 10, 10⟩, ⟨3, 4, 5, 6⟩], numEdges := 10 } := by
  decide

/-! ## 4. Negative control: the designated minor collapses on the Y witness

Section 3 establishes the **first premise** of the reindexation argument (the
arc partition is preserved). The expected **conclusion** check — the signed
polynomial of the witness is the same on both sides — is **refuted on this
witness**, and that is framing information, not a proof failure:

* on the X side, the designated minor is `t³ - t²` (all-positive chirality);
* on the Y side, the designated minor is **identically zero** — and the Python
  probe faithful to the construction (validated against the kernel values of
  the signed `trefoil` and `figureEight`) measures the same nullity for each
  of the five deletable columns and each of the 32 chirality assignments.

The cause reads off the matrix rows: the surgery rewrites `(9, 8, 5, 6)` into
`(7, 8, 1, 6)`, whose non-singleton labels (`7`, `8`, `6`) all fall into the
witness's big class — its row, like the kink row `(1, 2, 10, 10)` (an exact
R1 kink: `e3 = e4`), now only touches the singleton arc column `{1}` and the
deleted big-class column. Two proportional rows: the rank drops to 3 and
every `4 × 4` minor vanishes.

The classical "every `(n-1) × (n-1)` minor of the Alexander matrix equals
`± t^k · Δ`" assumes the matrix has rank `n - 1`; the kink adds a relation,
and the designated normalization (first row and last column deleted,
**fixed**) does not survive the surgery. Consequence for section 1: the
reindexation argument of the `i ≥ 1` case must either restrict to kink-free
diagrams or make the deleted (row, column) pair adaptive. Section 7 corrects
that consequence: the `i ≥ 1` case changes the minor too, and the "kink-free"
criterion does not suffice.
-/

/-- Generic 4×4 determinant, same spirit as `det_two_aux` / `det_three_aux`
    from `Conway.lean`: Laplace expansion along the first column, the 3×3
    minors being handled by `det_three_aux`. -/
theorem det_four_aux (A : Matrix (Fin 4) (Fin 4) (Polynomial ℤ)) :
    A.det = A 0 0 * (A.submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det
          - A 1 0 * (A.submatrix (Fin.succAbove 1) (Fin.succAbove 0)).det
          + A 2 0 * (A.submatrix (Fin.succAbove 2) (Fin.succAbove 0)).det
          - A 3 0 * (A.submatrix (Fin.succAbove 3) (Fin.succAbove 0)).det := by
  rw [Matrix.det_succ_column_zero]
  simp (config := { decide := true }) [Fin.sum_univ_succ]
  simp (config := { decide := true }) [det_three_aux, Matrix.submatrix_apply,
    Fin.succAbove]
  ring

/-- Tranche 3 check: on the X side, the designated minor of the signed
    polynomial (all-positive chirality) equals `t³ - t²` — it is not
    degenerate. This is the positive counterpart of the negative control
    below: it is the surgery that collapses the minor, not a prior
    degeneracy. -/
theorem reidemeister3Connected_alexanderSigned_witness_X :
    alexanderPolynomialSigned
        { crossings := [⟨1, 2, 7, 8⟩, ⟨3, 7, 9, 4⟩, ⟨9, 8, 5, 6⟩,
                        ⟨1, 2, 10, 10⟩, ⟨3, 4, 5, 6⟩], numEdges := 10 }
        [true, true, true, true, true]
      = Polynomial.X ^ 3 - Polynomial.X ^ 2 := by
  simp only [alexanderPolynomialSigned]
  simp (config := { decide := true })
  rw [det_four_aux]
  simp only [det_three_aux]
  simp only [Matrix.submatrix_apply, Fin.succAbove, Matrix.of_apply]
  simp (config := { decide := true }) [alexanderEntrySigned, alexanderEntry,
    alexanderEntryNeg]
  ring

/-- Tranche 3 negative control: on the Y side, **the same designated minor is
    identically zero** — the witness's R3 surgery aligns the rewritten
    crossing's row `(7, 8, 1, 6)` with the kink row `(1, 2, 10, 10)` (both now
    only touch the singleton arc `{1}` and the deleted big class), the rank
    drops to 3 and the determinant vanishes (probe: null for all five
    deletable columns and all 32 chirality assignments). The designated
    normalization does not survive the surgery on a kink-carrying witness —
    cf section 4 of the module. -/
theorem reidemeister3Connected_alexanderSigned_witness_Y_zero :
    alexanderPolynomialSigned
        { crossings := [⟨3, 4, 9, 7⟩, ⟨9, 2, 5, 8⟩, ⟨7, 8, 1, 6⟩,
                        ⟨1, 2, 10, 10⟩, ⟨3, 4, 5, 6⟩], numEdges := 10 }
        [true, true, true, true, true]
      = 0 := by
  simp only [alexanderPolynomialSigned]
  simp (config := { decide := true })
  rw [det_four_aux]
  simp only [det_three_aux]
  simp only [Matrix.submatrix_apply, Fin.succAbove, Matrix.of_apply]
  simp (config := { decide := true }) [alexanderEntrySigned, alexanderEntry,
    alexanderEntryNeg]
/-! ## 5. General preservation of the arc partition (first lock, #16650)

The connected R3 surgery rewrites the triangle's three crossings X into the
triangle Y. Read on the over-strand pairs `(e2, e4)` that feed the
`arcPartition` fold, the surgery only changes **positions `i` and `i+1`** of
the pair list:

* triangle X — `⟨a₂,a₁,g₁,g₂⟩, ⟨a₃,g₁,g₃,b₃⟩, ⟨g₃,g₂,b₂,b₁⟩` — pairs
  `(a₁,g₂), (g₁,b₃)`, then `(g₂,b₁)` unchanged at position `i+2`;
* triangle Y — `⟨a₃,b₃,g₃,g₁⟩, ⟨g₃,a₁,b₂,g₂⟩, ⟨g₁,g₂,a₂,b₁⟩` — pairs
  `(b₃,g₁), (a₁,g₂)`, same `(g₂,b₁)` at `i+2`.

Going from X to Y is therefore exactly: an **adjacent transposition** of the
first two pairs, composed with an **internal symmetry** of the pair at
position `i` (`(g₁,b₃)` becoming `(b₃,g₁)`). The internal symmetry is absorbed
by `mergePair_symm` / `foldl_mergePair_swap`; the adjacent transposition is
absorbed by the class-level commutation `mergePair_mergePair_comm_equiv`
(#17646): the two intermediate partitions differ as lists (counterexample
documented on #16650) but carry the same "share a class" relation.

The remaining step established here: this class-level equivalence **traverses
the rest of the fold** — two partitions carrying the same relation still do
after any common suffix of merges (`sameRel_foldl`), under the
`ClassesDisjoint` hypothesis (guaranteed for any partition arising from the
fold over the singletons, `foldl_partition_inv`). The result is the
**general** preservation of the arc partition — the "first lock" named in
section 2, now established at the class level.

What remains outside this theorem: the ascent to the **matrix** level. It is
started in section 7 for the partition taken **equal** (as lists): the
congruence `Δ₂ = -t · Δ₁ + (t² - 1) · q` is established there under that
hypothesis. From the class equivalence to that equality, a permutation of the
minor's columns is still missing; it would give the same congruence up to sign.
-/

/-- Under class disjointness, the first disjunct of the post-merge `SameClass`
    characterization reads in pure `SameClass`: a common untouched class is
    `x ~ y` without `x ~ u` nor `x ~ v` (uniqueness of x's class comes from
    disjointness). -/
lemma exists_class_not_hit_iff {P : List (List Nat)} (hd : ClassesDisjoint P)
    {x y u v : Nat} :
    (∃ C ∈ P, x ∈ C ∧ y ∈ C ∧ ¬((C.contains u || C.contains v) = true)) ↔
      SameClass P x y ∧ ¬ SameClass P x u ∧ ¬ SameClass P x v := by
  constructor
  · rintro ⟨C, hC, hx, hy, hnot⟩
    refine ⟨⟨C, hC, hx, hy⟩, ?_, ?_⟩ <;> rintro ⟨D, hD, hxD, hzD⟩
    · by_cases hCD : C = D
      · have : (C.contains u || C.contains v) = true := by
          rw [hit_iff_mem]; exact Or.inl (by rw [hCD]; exact hzD)
        exact hnot this
      · exact hd C hC D hD hCD x hx hxD
    · by_cases hCD : C = D
      · have : (C.contains u || C.contains v) = true := by
          rw [hit_iff_mem]; exact Or.inr (by rw [hCD]; exact hzD)
        exact hnot this
      · exact hd C hC D hD hCD x hx hxD
  · rintro ⟨⟨C, hC, hx, hy⟩, h1, h2⟩
    refine ⟨C, hC, hx, hy, ?_⟩
    rw [hit_iff_mem]
    push_neg
    exact ⟨fun huC => h1 ⟨C, hC, hx, huC⟩, fun hvC => h2 ⟨C, hC, hx, hvC⟩⟩

/-- `SameClass` after one merge, characterized purely in `SameClass` of the
    original partition (under class disjointness): either a common class
    outside the merged group, or two labels caught by the merge. This is the
    form that makes partition equivalence transportable. -/
lemma sameClass_mergePair_iff_rel {P : List (List Nat)} (hd : ClassesDisjoint P)
    {u v x y : Nat} :
    SameClass (mergePair P u v) x y ↔
      (SameClass P x y ∧ ¬ SameClass P x u ∧ ¬ SameClass P x v) ∨
      ((SameClass P u x ∨ SameClass P v x) ∧ (SameClass P u y ∨ SameClass P v y)) := by
  rw [sameClass_mergePair_iff, exists_class_not_hit_iff hd,
    touches_iff_sameClass, touches_iff_sameClass]

/-- Two partitions are equivalent when they carry the same "share a class"
    relation. This is the right invariance level of `arcPartition` under the
    R3 surgery: list equality is refuted by the counterexample documented on
    #16650, but the class relation — the one the Alexander matrix depends on —
    is preserved. -/
def SameRel (P Q : List (List Nat)) : Prop :=
  ∀ x y : Nat, SameClass P x y ↔ SameClass Q x y

/-- Partition equivalence traverses one merge step: the characterization
    `sameClass_mergePair_iff_rel` speaks only in `SameClass` of the original
    partition, so two equivalent partitions remain so after the same merge. -/
lemma sameRel_mergeStep {P Q : List (List Nat)} (hrel : SameRel P Q)
    (hdP : ClassesDisjoint P) (hdQ : ClassesDisjoint Q) (p : Nat × Nat) :
    SameRel (mergeStep P p) (mergeStep Q p) := by
  intro x y
  simp only [mergeStep]
  rw [sameClass_mergePair_iff_rel hdP, sameClass_mergePair_iff_rel hdQ]
  simp only [SameRel] at hrel
  simp only [hrel]

/-- Partition equivalence traverses a whole fold: two equivalent (and
    disjoint) partitions remain so after any common suffix of merges. -/
lemma sameRel_foldl {P Q : List (List Nat)} (hrel : SameRel P Q)
    (hdP : ClassesDisjoint P) (hdQ : ClassesDisjoint Q)
    (pairs : List (Nat × Nat)) :
    SameRel (pairs.foldl mergeStep P) (pairs.foldl mergeStep Q) := by
  induction pairs generalizing P Q with
  | nil => exact hrel
  | cons p ps ih =>
      rw [List.foldl_cons]
      exact ih (sameRel_mergeStep hrel hdP hdQ p)
        (classesDisjoint_mergePair hdP) (classesDisjoint_mergePair hdQ)

/-! ### Reading `List.set` in take/drop form

The surgery being a triple `List.set`, the take/cons/drop reading of these
rewrites is the tool of the fold decomposition. Three standard lemmas, proved
by induction — the bounds are needed: on a too-short list, `set` is a no-op
while the right-hand side truncates.
-/

/-- `List.set` in take/cons/drop reading (bounded index). -/
lemma set_take_drop {α : Type} (l : List α) (i : Nat) (x : α)
    (h : i < l.length) :
    l.set i x = l.take i ++ [x] ++ l.drop (i + 1) := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons a as ih =>
      rcases i with _ | j
      · simp
      · have hj : j < as.length := by simpa using h
        simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append,
          List.drop_succ_cons, ih j hj]

/-- Rewriting a value already in place: a bounded `set` with the current
    value is the identity. -/
lemma set_get_self {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    l.set i (l.get ⟨i, h⟩) = l := by
  rw [set_take_drop l i _ h, take_cons_drop_eq l i h]

/-- Double consecutive `List.set` in take/drop reading. -/
lemma set2_take_drop {α : Type} (l : List α) (i : Nat) (x₀ x₁ : α)
    (h1 : i + 1 < l.length) :
    (l.set i x₀).set (i + 1) x₁ = l.take i ++ [x₀, x₁] ++ l.drop (i + 2) := by
  induction l generalizing i with
  | nil => exact absurd h1 (Nat.not_lt_zero (i + 1))
  | cons a as ih =>
      rcases i with _ | j
      · have hA : 0 < as.length := by simpa using h1
        simp only [List.set_cons_zero, List.set_cons_succ, List.cons_append,
          List.drop_succ_cons, List.drop_drop, List.nil_append, List.cons_append]
        simpa using set_take_drop as 0 x₁ hA
      · have hj : j + 1 < as.length := by simpa using h1
        simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append,
          List.drop_succ_cons, ih j hj]

/-- Triple consecutive `List.set` in take/drop reading — the exact shape of
    the connected R3 surgery read on the pair list. -/
lemma set3_take_drop {α : Type} (l : List α) (i : Nat) (x₀ x₁ x₂ : α)
    (h2 : i + 2 < l.length) :
    ((l.set i x₀).set (i + 1) x₁).set (i + 2) x₂ =
      l.take i ++ [x₀, x₁, x₂] ++ l.drop (i + 3) := by
  induction l generalizing i with
  | nil => exact absurd h2 (Nat.not_lt_zero (i + 2))
  | cons a as ih =>
      rcases i with _ | j
      · have hB : 0 + 1 < as.length := by
          simp only [List.length_cons] at h2 ⊢; omega
        have h2as := set2_take_drop as 0 x₁ x₂ hB
        simp only [List.set_cons_zero, List.set_cons_succ, List.cons_append]
        simpa using h2as
      · have hj : j + 2 < as.length := by
          simp only [List.length_cons] at h2 ⊢; omega
        simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append,
          List.drop_succ_cons, ih j hj]

/-- `map` commutes with `List.set`: rewriting a crossing then projecting, or
    projecting then rewriting the projection, yields the same pair list. -/
lemma map_set {α β : Type} (f : α → β) (l : List α) (i : Nat) (x : α) :
    (l.set i x).map f = (l.map f).set i (f x) := by
  induction l generalizing i with
  | nil => simp
  | cons a as ih =>
      rcases i with _ | j
      · simp
      · simpa using ih j

/-! ### `wf` gives `EdgesInRange`

Coverage of the pairs by the singletons (`crossings_covered_singles`)
requires `EdgesInRange`; now the non-degenerate branch of `wf` contains
exactly that condition — extracting it avoids adding an ad hoc hypothesis to
the Reidemeister moves, which already carry `wf`. -/

/-- The non-degenerate branch of `wf` contains exactly `EdgesInRange`: a
    well-formed non-empty diagram has all its labels in the `1..numEdges`
    range. -/
lemma wf_edgesInRange {d : KnotDiagram} (hne : d.crossings ≠ [])
    (hwf : d.wf = true) : EdgesInRange d := by
  simp only [KnotDiagram.wf, if_neg hne, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hwf
  intro c hc
  have hall : ∀ z ∈ [c.e1, c.e2, c.e3, c.e4], 1 ≤ z ∧ z ≤ d.numEdges := by
    intro z hz
    exact hwf.1 z (List.mem_flatMap.mpr ⟨c, hc, hz⟩)
  have h1 := hall c.e1 (by simp)
  have h2 := hall c.e2 (by simp)
  have h3 := hall c.e3 (by simp)
  have h4 := hall c.e4 (by simp)
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2⟩

/-- Consecutive triple `List.set` re-setting the values already in place:
    the R3 surgery seen from `d₁` rewrites each position with its current
    value. Generic tool lemma (terms closed over list variables), split out
    to keep elaboration cost bounded: the identity + decomposition machinery
    is elaborated once and for all here, on small terms. -/
private lemma set3_self_decomp {α : Type} (L : List α) (i : Nat) (x₀ x₁ x₂ : α)
    (h0 : i < L.length) (h1 : i + 1 < L.length) (h2 : i + 2 < L.length)
    (e0 : L.get ⟨i, h0⟩ = x₀) (e1 : L.get ⟨i + 1, h1⟩ = x₁)
    (e2 : L.get ⟨i + 2, h2⟩ = x₂) :
    ((L.set i x₀).set (i + 1) x₁).set (i + 2) x₂ = L ∧
    ((L.set i x₀).set (i + 1) x₁).set (i + 2) x₂ =
      L.take i ++ [x₀, x₁, x₂] ++ L.drop (i + 3) := by
  have s0 : L.set i x₀ = L := by
    have hs := set_get_self L i h0
    rwa [e0] at hs
  have s1 : (L.set i x₀).set (i + 1) x₁ = L := by
    rw [s0]
    have hs := set_get_self L (i + 1) h1
    rwa [e1] at hs
  have s2 : ((L.set i x₀).set (i + 1) x₁).set (i + 2) x₂ = L := by
    rw [s1]
    have hs := set_get_self L (i + 2) h2
    rwa [e2] at hs
  exact ⟨s2, set3_take_drop L i x₀ x₁ x₂ h2⟩

/-- get/map bridge: the `List.get` shape (the one produced by the
    `rw`s in this file) is not that of `List.getElem_map` (getElem), and moving
    the proof of `i < l.length` to `i < (l.map f).length` needs a transport
    that `rw` refuses. Generic lemma by induction, isolated here to keep the
    terms inside `pairs_append_forms` small. -/
private lemma map_get_bridge {α β : Type} (f : α → β) (l : List α) (i : Nat)
    (h : i < l.length) (h' : i < (l.map f).length) :
    (l.map f).get ⟨i, h'⟩ = f (l.get ⟨i, h⟩) := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons a as ih =>
      rcases i with _ | j
      · simp
      · simpa using ih j (by simpa using h) (by simpa using h')


/-- Reading the R3 surgery on the (e2, e4) pair lists: the pair lists of
    `d₁` and `d₂` share prefix and suffix, differing only on two consecutive
    positions — adjacent transposition `(a₁,g₂) (g₁,b₃)` vs `(b₃,g₁) (a₁,g₂)`.
    Singleton coverage is carried over for both middles. Intermediate lemma
    of `arcPartition_sameRel`, split out to keep elaboration cost bounded: the
    big term `d₁.crossings.map (fun c => (c.e2, c.e4))` is folded by `set`,
    and the identity/decomposition machinery lives in `set3_self_decomp`. -/
private lemma pairs_append_forms {d₁ d₂ : KnotDiagram}
    (h : Reidemeister3Connected d₁ d₂) :
    ∃ A B : List (Nat × Nat), ∃ a₁ b₁ b₃ g₁ g₂ : Nat,
      d₁.crossings.map (fun c => (c.e2, c.e4)) = A ++ [(a₁, g₂), (g₁, b₃), (g₂, b₁)] ++ B ∧
      d₂.crossings.map (fun c => (c.e2, c.e4)) = A ++ [(b₃, g₁), (a₁, g₂), (g₂, b₁)] ++ B ∧
      (∀ q ∈ A ++ [(a₁, g₂), (g₁, b₃)],
        Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.1 ∧
        Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.2) ∧
      (∀ q ∈ A ++ [(b₃, g₁), (a₁, g₂)],
        Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.1 ∧
        Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.2) := by
  obtain ⟨hwf₁, _, _, _, i, hi, a₁, a₂, a₃, b₁, b₂, b₃, g₁, g₂, g₃,
      hnd, hg0, hg1, hg2, hsurg⟩ := h
  have hne : d₁.crossings ≠ [] := by
    intro hc
    rw [hc] at hi
    exact absurd hi (Nat.not_lt_zero _)
  have hEIR := wf_edgesInRange hne hwf₁
  set L := d₁.crossings.map (fun c => (c.e2, c.e4)) with hL
  have hlen : L.length = d₁.crossings.length := by
    rw [hL]
    exact List.length_map _
  have hi0 : i < L.length := by omega
  have hi1 : i + 1 < L.length := by omega
  have hi2 : i + 2 < L.length := by omega
  have hic0 : i < d₁.crossings.length := by omega
  have hic1 : i + 1 < d₁.crossings.length := by omega
  have hic2 : i + 2 < d₁.crossings.length := hi
  have hg0' : d₁.crossings.get ⟨i, hic0⟩ = { e1 := a₂, e2 := a₁, e3 := g₁, e4 := g₂ } := hg0
  have hg1' : d₁.crossings.get ⟨i + 1, hic1⟩ = { e1 := a₃, e2 := g₁, e3 := g₃, e4 := b₃ } := hg1
  have hg2' : d₁.crossings.get ⟨i + 2, hic2⟩ = { e1 := g₃, e2 := g₂, e3 := b₂, e4 := b₁ } := hg2
  have hgp0 : L.get ⟨i, hi0⟩ = (a₁, g₂) := by
    show (d₁.crossings.map (fun c => (c.e2, c.e4))).get ⟨i, hi0⟩ = (a₁, g₂)
    rw [map_get_bridge _ _ _ hic0 hi0, hg0']
  have hgp1 : L.get ⟨i + 1, hi1⟩ = (g₁, b₃) := by
    show (d₁.crossings.map (fun c => (c.e2, c.e4))).get ⟨i + 1, hi1⟩ = (g₁, b₃)
    rw [map_get_bridge _ _ _ hic1 hi1, hg1']
  have hgp2 : L.get ⟨i + 2, hi2⟩ = (g₂, b₁) := by
    show (d₁.crossings.map (fun c => (c.e2, c.e4))).get ⟨i + 2, hi2⟩ = (g₂, b₁)
    rw [map_get_bridge _ _ _ hic2 hi2, hg2']
  have hpairs₂' : d₂.crossings.map (fun c => (c.e2, c.e4)) =
      ((L.set i (b₃, g₁)).set (i + 1) (a₁, g₂)).set (i + 2) (g₂, b₁) := by
    rw [hsurg, map_set, map_set, map_set]
  obtain ⟨s2eq, hdec₁⟩ :=
    set3_self_decomp L i (a₁, g₂) (g₁, b₃) (g₂, b₁) hi0 hi1 hi2 hgp0 hgp1 hgp2
  have hdec₂ : ((L.set i (b₃, g₁)).set (i + 1) (a₁, g₂)).set (i + 2) (g₂, b₁) =
      L.take i ++ [(b₃, g₁), (a₁, g₂), (g₂, b₁)] ++ L.drop (i + 3) :=
    set3_take_drop L i _ _ _ hi2
  have hP1 : L = L.take i ++ [(a₁, g₂), (g₁, b₃), (g₂, b₁)] ++ L.drop (i + 3) := by
    rw [← hdec₁, s2eq]
  have hP2 : d₂.crossings.map (fun c => (c.e2, c.e4)) =
      L.take i ++ [(b₃, g₁), (a₁, g₂), (g₂, b₁)] ++ L.drop (i + 3) := by
    rw [hpairs₂', hdec₂]
  have hmem0 : d₁.crossings.get ⟨i, hic0⟩ ∈ d₁.crossings := List.getElem_mem hic0
  have hmem1 : d₁.crossings.get ⟨i + 1, hic1⟩ ∈ d₁.crossings := List.getElem_mem hic1
  have hEIR0 := hEIR _ hmem0
  have hEIR1 := hEIR _ hmem1
  rw [hg0] at hEIR0
  rw [hg1] at hEIR1
  obtain ⟨_, _, ha₁, ha₁', hg₁lo, hg₁hi, hg₂lo, hg₂hi⟩ := hEIR0
  obtain ⟨_, _, _, _, _, _, hb₃lo, hb₃hi⟩ := hEIR1
  have hcovA : ∀ q ∈ L.take i,
      Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.1 ∧
      Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.2 := by
    intro q hq
    refine crossings_covered_singles hEIR q ?_
    rw [← hL]
    exact List.mem_of_mem_take hq
  have hcovmid1 : ∀ q ∈ [(a₁, g₂), (g₁, b₃)],
      Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.1 ∧
      Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.2 := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨covered_singles ha₁ ha₁', covered_singles hg₂lo hg₂hi⟩
    · exact ⟨covered_singles hg₁lo hg₁hi, covered_singles hb₃lo hb₃hi⟩
  have hcovmid2 : ∀ q ∈ [(b₃, g₁), (a₁, g₂)],
      Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.1 ∧
      Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.2 := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨covered_singles hb₃lo hb₃hi, covered_singles hg₁lo hg₁hi⟩
    · exact ⟨covered_singles ha₁ ha₁', covered_singles hg₂lo hg₂hi⟩
  refine ⟨L.take i, L.drop (i + 3), a₁, b₁, b₃, g₁, g₂, hP1, hP2, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hcovA q hq
    · exact hcovmid1 q hq
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hcovA q hq
    · exact hcovmid2 q hq


/-- **General preservation of the arc partition under connected R3**
    (first lock of #16650): if `d₂` is obtained from `d₁` by the triangular
    move, the two arc partitions carry the same "share a class" relation — for
    any pair of labels, sharing a class in `arcPartition d₁` and sharing a
    class in `arcPartition d₂` are equivalent. The list form is NOT preserved
    (counterexample documented on #16650: two consecutive merges of the same
    pairs in reverse order produce different lists); the class form — the one
    the Alexander matrix depends on, column by column — is. -/
theorem Reidemeister3Connected.arcPartition_sameRel {d₁ d₂ : KnotDiagram}
    (h : Reidemeister3Connected d₁ d₂) :
    SameRel (arcPartition d₁) (arcPartition d₂) := by
  obtain ⟨A, B, a₁, b₁, b₃, g₁, g₂, hP1, hP2, hcov1, hcov2⟩ := pairs_append_forms h
  obtain ⟨hwf₁, _, _, henum, _, _⟩ := h
  rw [arcPartition_eq, arcPartition_eq, hP1, hP2]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [← henum]
  set S := (List.range d₁.numEdges).map (fun k => [k + 1]) with hS
  have hfoldA1 : (A ++ [(a₁, g₂), (g₁, b₃)]).foldl mergeStep S =
      mergeStep (mergeStep (A.foldl mergeStep S) (a₁, g₂)) (g₁, b₃) := by
    simp
  have hfoldA2 : (A ++ [(b₃, g₁), (a₁, g₂)]).foldl mergeStep S =
      mergeStep (mergeStep (A.foldl mergeStep S) (b₃, g₁)) (a₁, g₂) := by
    simp
  have hd1 := (foldl_partition_inv (P := S) (pairs := A ++ [(a₁, g₂), (g₁, b₃)])
    classesDisjoint_singles pairwise_singles hcov1).1
  have hd2 := (foldl_partition_inv (P := S) (pairs := A ++ [(b₃, g₁), (a₁, g₂)])
    classesDisjoint_singles pairwise_singles hcov2).1
  rw [hfoldA1] at hd1
  rw [hfoldA2] at hd2
  have hmid : SameRel (mergeStep (mergeStep (A.foldl mergeStep S) (a₁, g₂)) (g₁, b₃))
      (mergeStep (mergeStep (A.foldl mergeStep S) (b₃, g₁)) (a₁, g₂)) := by
    intro x y
    have hq0 : mergeStep (A.foldl mergeStep S) (b₃, g₁) =
        mergeStep (A.foldl mergeStep S) (g₁, b₃) := by
      simp only [mergeStep]
      rw [mergePair_symm]
    show SameClass (mergeStep (mergeStep (A.foldl mergeStep S) (a₁, g₂)) (g₁, b₃)) x y ↔ _
    rw [hq0]
    exact mergePair_mergePair_comm_equiv _ a₁ g₂ g₁ b₃ x y
  have hmid3 : SameRel
      (mergeStep (mergeStep (mergeStep (A.foldl mergeStep S) (a₁, g₂)) (g₁, b₃)) (g₂, b₁))
      (mergeStep (mergeStep (mergeStep (A.foldl mergeStep S) (b₃, g₁)) (a₁, g₂)) (g₂, b₁)) :=
    sameRel_mergeStep hmid hd1 hd2 (g₂, b₁)
  exact sameRel_foldl hmid3 (classesDisjoint_mergePair hd1)
    (classesDisjoint_mergePair hd2) B

/-- Coverage corollary: the preserved class relation gives equivalence of the
    coverages — a label is carried by the arc partition of `d₁` if and only if
    it is by that of `d₂`. -/
theorem Reidemeister3Connected.arcPartition_covered_iff {d₁ d₂ : KnotDiagram}
    (h : Reidemeister3Connected d₁ d₂) (z : Nat) :
    Covered (arcPartition d₁) z ↔ Covered (arcPartition d₂) z := by
  have heq := h.arcPartition_sameRel z z
  constructor
  · rintro ⟨C, hC, hz⟩
    obtain ⟨D, hD, hzD, _⟩ := heq.mp ⟨C, hC, hz, hz⟩
    exact ⟨D, hD, hzD⟩
  · rintro ⟨D, hD, hzD⟩
    obtain ⟨C, hC, hz, _⟩ := heq.mpr ⟨D, hD, hzD, hzD⟩
    exact ⟨C, hC, hz⟩

/-! ## 6. The naive invariance is refuted (explicit form, #16650 acceptance)

Section 4 measured the two values of the witness's designated minor for the
**same** chirality data `[true, true, true, true, true]`: on the X side,
`t³ - t²` (the witness theorem of brick 4); on the Y side, `0` — the surgery
aligns the rewritten crossing's row with the kink's, the rank drops to 3,
and **every** 4×4 minor vanishes. No unit `ε · t^k` relates `t³ - t²` to
`0`: this is the formal refutation of unit-invariance for
`alexanderPolynomialSigned` on diagrams carrying a kink.

The witness is R3-connected (`reidemeister3Connected_satisfiable`): the
counter-example is internal to the lake, kernel-verified, with no extra
hypothesis. Scope — what the refutation does not say:

* the `i ≥ 1` case (section 1) is untouched by this witness: its triangle is at
  position `0` and its heads differ. Section 7 treats it separately and reaches
  the same conclusion: outside the deleted row, on a kink-free witness, the
  designated minor is not invariant up to a unit either;
* the "kink-free diagrams" lead does not suffice (section 7): what remains is to
  take the classical rank `n - 1` hypothesis (recalled in section 4), or make
  the deleted (row, column) pair adaptive;
* the matrix-level lift sketched at the end of section 5 does not repair the
  refutation: the counter-example already shares the **same** arc partition
  on both sides (section 3 check), so the surgery plays on no columns
  there — it is the rewritten **row** that aligns with the kink's.
-/

/-- Explicit refutation of unit-invariance: on the R3-connected witness
    pair, for the common chirality data `[true, true, true, true, true]`, no
    unit `ε · t^k` (`ε = ±1`) relates the two values of the signed
    polynomial — X side `t³ - t²` (non-zero: value `4` at `2`), Y side `0`.
    This answers the "or documented, motivated refutation" branch of
    #16650's acceptance. -/
theorem reidemeister3Connected_alexanderSigned_witness_not_unit_related :
    ¬ ∃ (k : ℕ) (ε : ℤ), ε * ε = 1 ∧
      alexanderPolynomialSigned
        { crossings := [⟨1, 2, 7, 8⟩, ⟨3, 7, 9, 4⟩, ⟨9, 8, 5, 6⟩,
                        ⟨1, 2, 10, 10⟩, ⟨3, 4, 5, 6⟩], numEdges := 10 }
        [true, true, true, true, true]
      = Polynomial.C ε * Polynomial.X ^ k *
        alexanderPolynomialSigned
          { crossings := [⟨3, 4, 9, 7⟩, ⟨9, 2, 5, 8⟩, ⟨7, 8, 1, 6⟩,
                          ⟨1, 2, 10, 10⟩, ⟨3, 4, 5, 6⟩], numEdges := 10 }
          [true, true, true, true, true] := by
  rintro ⟨k, ε, -, h⟩
  rw [reidemeister3Connected_alexanderSigned_witness_X,
    reidemeister3Connected_alexanderSigned_witness_Y_zero, mul_zero] at h
  have h2 := congrArg (Polynomial.eval (2 : ℤ)) h
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_zero] at h2
  norm_num at h2

/-- **The naive invariance of `alexanderPolynomialSigned` is refuted**: there
    exist a pair of R3-connected diagrams and common chirality data for which
    no unit `ε · t^k` relates the two values of the signed polynomial. The
    witness pair of `reidemeister3Connected_satisfiable` suffices —
    existential form of the pointwise refutation above. -/
theorem reidemeister3Connected_alexanderSigned_invariance_refuted :
    ∃ (d₁ d₂ : KnotDiagram) (s : List Bool),
      Reidemeister3Connected d₁ d₂ ∧
      ¬ ∃ (k : ℕ) (ε : ℤ), ε * ε = 1 ∧
        alexanderPolynomialSigned d₁ s =
          Polynomial.C ε * Polynomial.X ^ k * alexanderPolynomialSigned d₂ s :=
  ⟨_, _, [true, true, true, true, true], reidemeister3Connected_satisfiable,
    reidemeister3Connected_alexanderSigned_witness_not_unit_related⟩

/-! ## 7. The row mechanism of the triangle: congruence modulo `t² - 1`

Section 1 expected from a triangle outside the deleted row (`i ≥ 1`) a minor
that is invariant "up to the transport of columns". This section establishes the
exact form of the change and corrects that expectation: **the designated minor is
not invariant**, neither outside the deleted row nor without kink.

**The statement.** Under three side hypotheses — uniform signs (the internal
lemma only needs the three signs of the triangle to coincide), preserved arc
partition (`arcPartition d₁ = arcPartition d₂`), preserved head of the list — a
`Reidemeister3Connected` move rewrites the designated minor as

    Δ₂ = -t · Δ₁ + (t² - 1) · q

for an explicit polynomial `q`
(`Reidemeister3Connected.alexanderSigned_triangle_congruence`). The value at
`-1` is therefore invariant, for the signed polynomial as for the unsigned
`alexanderPolynomialAux`.

**The mechanism.** Three row identities, read on a class `C` of the common arc
partition. They hold for the three positions of the triangle:

* position `i` — the row of `⟨a₃, b₃, g₃, g₁⟩` (triangle Y) equals that of
  `⟨a₃, g₁, g₃, b₃⟩` (triangle X): same under arcs, same over pair up to order,
  for any sign;
* position `i + 1` — the row of `⟨g₃, a₁, b₂, g₂⟩` (Y) equals that of
  `⟨g₃, g₂, b₂, b₁⟩` (X), because `a₁` and `b₁` lie on the arc of `g₂`
  (`arcPartition_sameClass_overStrand`), for any sign;
* position `i + 2` — the row of `⟨g₁, g₂, a₂, b₁⟩` (Y) equals `-t` times that of
  `⟨a₂, a₁, g₁, g₂⟩` (X), plus `(t² - 1)` times a correction row, the two
  crossings carrying the same sign.

The minor's matrix on the `d₂` side is therefore that of the cycle of the three
rows of `d₁` (`i` receives `i + 1`, `i + 1` receives `i + 2`, `i + 2` receives
`i`), whose determinant is that of `d₁` (`det_row_cycle3`), with a single row
restored: linearity of the determinant along that row gives the congruence, `q`
being the determinant of the cycle equipped with the correction row alone.

**The two side hypotheses.** Under a preserved head, a triangle at position `0`
is impossible: the head would be both `⟨a₂, a₁, g₁, g₂⟩` and `⟨a₃, b₃, g₃, g₁⟩`,
which `List.Nodup` of the nine labels forbids. The `i = 0` case of section 1 is
therefore empty under that hypothesis, and the identity of position `i + 2`
never involves the deleted row. Without it, the identity involves a row absent
from the minor: nothing is said here. The arc partition is taken equal (as
lists), not equivalent as in section 5: the entries depend only on membership
in a class, and the passage from `arcPartition_sameRel` to a permutation of the
columns (a sign) remains to be written.

**The kink is not the culprit.** On a kink-free pair — triangle at position
`1`, common arc partition and head — the minor goes from `-t²` to
`t⁴ - t² + t`: no unit `ε · t^k` relates the two
(`reidemeister3Connected_alexanderSigned_invariance_refuted_kinkfree`). The
refutation of section 6 holds without the "kink-free diagrams" hypothesis, and
the positive variant sought is not an invariance of the designated minor up to
a unit.
-/

/-- The signed Alexander row of a crossing does not depend on the order of the
    over pair: two crossings with the same under arcs (`e1`, `e3`) and the same
    over pair (`e2`, `e4`) have the same row, for any sign. -/
lemma alexanderEntrySigned_overPairSwap (c c' : PDCrossing) (s : Bool) (C : List Nat)
    (h1 : c.e1 = c'.e1) (h3 : c.e3 = c'.e3) (h2 : c.e2 = c'.e4) (h4 : c.e4 = c'.e2) :
    alexanderEntrySigned c s C = alexanderEntrySigned c' s C := by
  cases s <;>
    simp [alexanderEntrySigned, alexanderEntry, alexanderEntryNeg, h1, h3, h2, h4,
      Bool.or_comm]

/-- Position `i + 1` of the triangle: the row of `⟨g₃, a₁, b₂, g₂⟩` (triangle
    Y) equals that of `⟨g₃, g₂, b₂, b₁⟩` (triangle X) as soon as `a₁` and `b₁`
    belong to the class of `g₂`, for any sign. -/
lemma alexanderEntrySigned_triangleMiddle (s : Bool) (C : List Nat) (a₁ b₁ b₂ g₂ g₃ : Nat)
    (hga : C.contains a₁ = C.contains g₂) (hgb : C.contains b₁ = C.contains g₂) :
    alexanderEntrySigned ⟨g₃, a₁, b₂, g₂⟩ s C = alexanderEntrySigned ⟨g₃, g₂, b₂, b₁⟩ s C := by
  cases s <;>
    simp only [alexanderEntrySigned, alexanderEntry, alexanderEntryNeg, hga, hgb,
      Bool.or_self]

/-- Position `i + 2` of the triangle: `t` times the row of `⟨a₂, a₁, g₁, g₂⟩`
    (triangle X) plus the row of `⟨g₁, g₂, a₂, b₁⟩` (triangle Y) equal `(t² - 1)`
    times a correction row, for one and the same sign `s` on both crossings. The
    correction depends only on the class `C`: `[a₂] - [a₁]` for a positive
    crossing, `[a₁] - [g₁]` otherwise. -/
lemma alexanderEntrySigned_triangleFoot (s : Bool) (C : List Nat) (a₁ a₂ b₁ g₁ g₂ : Nat)
    (hga : C.contains a₁ = C.contains g₂) (hgb : C.contains b₁ = C.contains g₂) :
    (Polynomial.X : Polynomial ℤ) • alexanderEntrySigned ⟨a₂, a₁, g₁, g₂⟩ s C
        + alexanderEntrySigned ⟨g₁, g₂, a₂, b₁⟩ s C =
      (Polynomial.X ^ 2 - 1 : Polynomial ℤ) •
        (if s then
          (if C.contains a₂ then (1 : Polynomial ℤ) else 0)
            - if C.contains a₁ then (1 : Polynomial ℤ) else 0
          else
          (if C.contains a₁ then (1 : Polynomial ℤ) else 0)
            - if C.contains g₁ then (1 : Polynomial ℤ) else 0) := by
  cases s <;>
    simp only [alexanderEntrySigned, if_true, alexanderEntry, alexanderEntryNeg, hga,
      hgb, Bool.or_self, smul_eq_mul] <;>
    cases h2 : C.contains a₂ <;> cases h1 : C.contains g₁ <;> cases hg : C.contains g₂ <;>
    simp (config := { decide := true }) <;> ring

/-! ### Membership in a class under disjointness
-/

/-- Under disjointness of the classes, two labels of one class belong to
    exactly the same classes: membership depends only on the label's class. -/
lemma contains_of_sameClass {P : List (List Nat)} (hd : ClassesDisjoint P) {x y : Nat}
    (hsc : SameClass P x y) {C : List Nat} (hC : C ∈ P) :
    C.contains x = C.contains y := by
  obtain ⟨D, hD, hxD, hyD⟩ := hsc
  have key : x ∈ C ↔ y ∈ C := by
    by_cases hCD : C = D
    · subst hCD
      simp [hxD, hyD]
    · have hx : x ∉ C := fun hxC => hd C hC D hD hCD x hxC hxD
      have hy : y ∉ C := fun hyC => hd C hC D hD hCD y hyC hyD
      simp [hx, hy]
  by_cases hxC : x ∈ C
  · have hyC : y ∈ C := key.mp hxC
    simp [hxC, hyC]
  · have hyC : y ∉ C := fun hyC => hxC (key.mpr hyC)
    simp [hxC, hyC]

/-! ### Unfolding on a non-empty diagram
-/

/-- Unfolding of the signed polynomial on a non-empty diagram: determinant of
    the designated minor, under the cardinality condition `arcs = rest + 1`.
    Definitional equality. -/
lemma alexanderPolynomialSigned_cons (c : PDCrossing) (rest : List PDCrossing) (n : Nat)
    (signs : List Bool) :
    alexanderPolynomialSigned ⟨c :: rest, n⟩ signs =
      if (arcPartition ⟨c :: rest, n⟩).length = rest.length + 1 then
        (Matrix.of fun (k j : Fin rest.length) =>
          alexanderEntrySigned ((rest[k.1]?).getD ⟨1, 1, 1, 1⟩)
            ((signs[k.1 + 1]?).getD true) (((arcPartition ⟨c :: rest, n⟩)[j.1]?).getD [])).det
      else 0 := rfl

/-- Without sign data, the signed polynomial is the unsigned polynomial
    `alexanderPolynomialAux`: the `getD true` designates the positive convention. -/
lemma alexanderPolynomialSigned_nil_signs (d : KnotDiagram) :
    alexanderPolynomialSigned d [] = alexanderPolynomialAux d := rfl

/-! ### Cycle of three consecutive rows: the determinant is unchanged
-/

/-- The cycle of three consecutive rows `i`, `i + 1`, `i + 2` (row `i`
    receives `i + 1`, `i + 1` receives `i + 2`, `i + 2` receives `i`) does not
    change the determinant: it is the composite of two row transpositions. -/
lemma det_row_cycle3 {m : Nat} {R : Type*} [CommRing R] (M : Matrix (Fin m) (Fin m) R)
    (i : Nat) (hi : i + 2 < m) :
    (Matrix.of fun (k j : Fin m) =>
      if k.1 = i then M ⟨i + 1, by omega⟩ j
      else if k.1 = i + 1 then M ⟨i + 2, hi⟩ j
      else if k.1 = i + 2 then M ⟨i, by omega⟩ j
      else M k j).det = M.det := by
  have hi1 : i + 1 < m := by omega
  have hi0 : i < m := by omega
  have hneA : (⟨i + 1, hi1⟩ : Fin m) ≠ ⟨i + 2, hi⟩ := by
    intro hh
    have hv : i + 1 = i + 2 := congrArg Fin.val hh
    omega
  have hneB : (⟨i, hi0⟩ : Fin m) ≠ ⟨i + 1, hi1⟩ := by
    intro hh
    have hv : i = i + 1 := congrArg Fin.val hh
    omega
  have hneC : (⟨i, hi0⟩ : Fin m) ≠ ⟨i + 2, hi⟩ := by
    intro hh
    have hv : i = i + 2 := congrArg Fin.val hh
    omega
  have hP : (Matrix.of fun (k j : Fin m) =>
      if k.1 = i then M ⟨i + 1, hi1⟩ j
      else if k.1 = i + 1 then M ⟨i + 2, hi⟩ j
      else if k.1 = i + 2 then M ⟨i, hi0⟩ j
      else M k j)
      = (M.submatrix (Equiv.swap ⟨i, hi0⟩ ⟨i + 1, hi1⟩) id).submatrix
          (Equiv.swap ⟨i + 1, hi1⟩ ⟨i + 2, hi⟩) id := by
    ext k j
    show (if k.1 = i then M ⟨i + 1, hi1⟩ j
        else if k.1 = i + 1 then M ⟨i + 2, hi⟩ j
        else if k.1 = i + 2 then M ⟨i, hi0⟩ j
        else M k j)
      = M (Equiv.swap ⟨i, hi0⟩ ⟨i + 1, hi1⟩
          (Equiv.swap ⟨i + 1, hi1⟩ ⟨i + 2, hi⟩ k)) j
    by_cases hk : k.1 = i
    · have hk' : k = ⟨i, hi0⟩ := Fin.ext hk
      subst hk'
      rw [if_pos rfl, Equiv.swap_apply_of_ne_of_ne hneB hneC, Equiv.swap_apply_left]
    · rw [if_neg hk]
      by_cases hk1 : k.1 = i + 1
      · have hk' : k = ⟨i + 1, hi1⟩ := Fin.ext hk1
        subst hk'
        rw [if_pos rfl, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hneC.symm hneA.symm]
      · rw [if_neg hk1]
        by_cases hk2 : k.1 = i + 2
        · have hk' : k = ⟨i + 2, hi⟩ := Fin.ext hk2
          subst hk'
          rw [if_pos rfl, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [if_neg hk2]
          have h1 : k ≠ ⟨i, hi0⟩ := fun hh => hk (congrArg Fin.val hh)
          have h2 : k ≠ ⟨i + 1, hi1⟩ := fun hh => hk1 (congrArg Fin.val hh)
          have h3 : k ≠ ⟨i + 2, hi⟩ := fun hh => hk2 (congrArg Fin.val hh)
          rw [Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [hP, Matrix.det_permute, Matrix.det_permute, Equiv.Perm.sign_swap hneA,
    Equiv.Perm.sign_swap hneB]
  simp

/-! ### Matrix congruence on lists of crossings
-/

/-- Form of the congruence theorem on lists of crossings, with the weakest
    hypotheses: only the three signs of the triangle must coincide. The triangle
    occupies `rest₁[i]`, `rest₁[i + 1]`, `rest₁[i + 2]`, behind the head `c₀`. -/
private lemma alexanderSigned_triangle_lists (c₀ : PDCrossing) (rest₁ : List PDCrossing)
    (n₁ n₂ : Nat) (i : Nat) (hi : i + 2 < rest₁.length)
    (a₁ a₂ a₃ b₁ b₂ b₃ g₁ g₂ g₃ : Nat)
    (hg0 : rest₁[i]? = some ⟨a₂, a₁, g₁, g₂⟩)
    (hg1 : rest₁[i + 1]? = some ⟨a₃, g₁, g₃, b₃⟩)
    (hg2 : rest₁[i + 2]? = some ⟨g₃, g₂, b₂, b₁⟩)
    (hclasses : ∀ C ∈ arcPartition ⟨c₀ :: rest₁, n₁⟩,
      C.contains a₁ = C.contains g₂ ∧ C.contains b₁ = C.contains g₂)
    (harcs : arcPartition ⟨c₀ :: rest₁, n₁⟩ =
      arcPartition ⟨c₀ :: ((rest₁.set i ⟨a₃, b₃, g₃, g₁⟩).set (i + 1)
        ⟨g₃, a₁, b₂, g₂⟩).set (i + 2) ⟨g₁, g₂, a₂, b₁⟩, n₂⟩)
    (signs : List Bool)
    (hsign : (signs[i + 2]?).getD true = (signs[i + 1]?).getD true ∧
      (signs[i + 3]?).getD true = (signs[i + 2]?).getD true) :
    ∃ q : Polynomial ℤ,
      alexanderPolynomialSigned ⟨c₀ :: ((rest₁.set i ⟨a₃, b₃, g₃, g₁⟩).set (i + 1)
          ⟨g₃, a₁, b₂, g₂⟩).set (i + 2) ⟨g₁, g₂, a₂, b₁⟩, n₂⟩ signs =
        -(Polynomial.X : Polynomial ℤ) • alexanderPolynomialSigned ⟨c₀ :: rest₁, n₁⟩ signs
          + (Polynomial.X ^ 2 - 1 : Polynomial ℤ) • q := by
  rw [alexanderPolynomialSigned_cons, alexanderPolynomialSigned_cons, ← harcs]
  simp only [List.length_set]
  by_cases hcard : (arcPartition ⟨c₀ :: rest₁, n₁⟩).length = rest₁.length + 1
  · rw [if_pos hcard, if_pos hcard]
    set A := arcPartition ⟨c₀ :: rest₁, n₁⟩ with hA
    set rest₂ := ((rest₁.set i ⟨a₃, b₃, g₃, g₁⟩).set (i + 1) ⟨g₃, a₁, b₂, g₂⟩).set (i + 2)
      ⟨g₁, g₂, a₂, b₁⟩ with hrest₂
    have hlen : rest₂.length = rest₁.length := by
      rw [hrest₂]; simp only [List.length_set]
    rw [hlen]
    obtain ⟨hs12, hs23⟩ := hsign
    rw [hs12] at hs23
    set s := (signs[i + 1]?).getD true with hsdef
    have hsi : (signs[i + 1]?).getD true = s := hsdef.symm
    have hsii : (signs[i + 1 + 1]?).getD true = s := hs12
    have hsiii : (signs[i + 2 + 1]?).getD true = s := hs23
    let w : Fin rest₁.length → Polynomial ℤ := fun j =>
      if s then (if ((A[j.1]?).getD []).contains a₂ then (1 : Polynomial ℤ) else 0)
          - if ((A[j.1]?).getD []).contains a₁ then (1 : Polynomial ℤ) else 0
        else (if ((A[j.1]?).getD []).contains a₁ then (1 : Polynomial ℤ) else 0)
          - if ((A[j.1]?).getD []).contains g₁ then (1 : Polynomial ℤ) else 0
    let M₁ : Matrix (Fin rest₁.length) (Fin rest₁.length) (Polynomial ℤ) :=
      Matrix.of fun (k j : Fin rest₁.length) =>
        alexanderEntrySigned ((rest₁[k.1]?).getD ⟨1, 1, 1, 1⟩) ((signs[k.1 + 1]?).getD true)
          ((A[j.1]?).getD [])
    let M₂ : Matrix (Fin rest₁.length) (Fin rest₁.length) (Polynomial ℤ) :=
      Matrix.of fun (k j : Fin rest₁.length) =>
        alexanderEntrySigned ((rest₂[k.1]?).getD ⟨1, 1, 1, 1⟩) ((signs[k.1 + 1]?).getD true)
          ((A[j.1]?).getD [])
    let P : Matrix (Fin rest₁.length) (Fin rest₁.length) (Polynomial ℤ) :=
      Matrix.of fun (k j : Fin rest₁.length) =>
        if k.1 = i then M₁ ⟨i + 1, by omega⟩ j
        else if k.1 = i + 1 then M₁ ⟨i + 2, hi⟩ j
        else if k.1 = i + 2 then M₁ ⟨i, by omega⟩ j
        else M₁ k j
    refine ⟨(P.updateRow ⟨i + 2, hi⟩ w).det, ?_⟩
    have hM₂ : (Matrix.of fun (k j : Fin rest₁.length) =>
        alexanderEntrySigned ((rest₂[k.1]?).getD ⟨1, 1, 1, 1⟩) ((signs[k.1 + 1]?).getD true)
          ((A[j.1]?).getD [])) = M₂ := rfl
    have hM₁ : (Matrix.of fun (k j : Fin rest₁.length) =>
        alexanderEntrySigned ((rest₁[k.1]?).getD ⟨1, 1, 1, 1⟩) ((signs[k.1 + 1]?).getD true)
          ((A[j.1]?).getD [])) = M₁ := rfl
    rw [hM₂, hM₁]
    have hi1 : i + 1 < rest₁.length := by omega
    have hi0 : i < rest₁.length := by omega
    have hAsub : ∀ j : Fin rest₁.length, ∃ C ∈ A, A[j.1]? = some C := by
      intro j
      have hj : j.1 < A.length := by rw [hA]; rw [hcard]; exact Nat.lt_succ_of_lt j.isLt
      refine ⟨A[j.1], List.getElem_mem hj, ?_⟩
      exact List.getElem?_eq_getElem hj
    have hcl : ∀ C ∈ A, C.contains a₁ = C.contains g₂ ∧ C.contains b₁ = C.contains g₂ := by
      rw [hA]
      exact hclasses
    have hrow0 : rest₂[i]? = some ⟨a₃, b₃, g₃, g₁⟩ := by
      rw [hrest₂]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact List.getElem?_set_self (by omega)
    have hrow1 : rest₂[i + 1]? = some ⟨g₃, a₁, b₂, g₂⟩ := by
      rw [hrest₂]
      rw [List.getElem?_set]
      rw [if_neg (by omega)]
      exact List.getElem?_set_self (by simp only [List.length_set]; omega)
    have hrow2 : rest₂[i + 2]? = some ⟨g₁, g₂, a₂, b₁⟩ := by
      rw [hrest₂]
      exact List.getElem?_set_self (by simp only [List.length_set]; omega)
    have hrow_other : ∀ k : Fin rest₁.length, k.1 ≠ i → k.1 ≠ i + 1 → k.1 ≠ i + 2 →
        rest₂[k.1]? = rest₁[k.1]? := by
      intro k hk0 hk1 hk2
      rw [hrest₂]
      simp only [List.getElem?_set]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hR0 : ∀ (k j : Fin rest₁.length), k.1 = i →
        M₂ k j = M₁ ⟨i + 1, hi1⟩ j := by
      intro k j hk
      show alexanderEntrySigned ((rest₂[k.1]?).getD ⟨1, 1, 1, 1⟩)
          ((signs[k.1 + 1]?).getD true) ((A[j.1]?).getD [])
        = alexanderEntrySigned ((rest₁[i + 1]?).getD ⟨1, 1, 1, 1⟩)
          ((signs[i + 1 + 1]?).getD true) ((A[j.1]?).getD [])
      rw [hk, hrow0, hg1]
      simp only [hsi, hsii, Option.getD_some]
      exact alexanderEntrySigned_overPairSwap _ _ _ _ rfl rfl rfl rfl
    have hR1 : ∀ (k j : Fin rest₁.length), k.1 = i + 1 →
        M₂ k j = M₁ ⟨i + 2, hi⟩ j := by
      intro k j hk
      show alexanderEntrySigned ((rest₂[k.1]?).getD ⟨1, 1, 1, 1⟩)
          ((signs[k.1 + 1]?).getD true) ((A[j.1]?).getD [])
        = alexanderEntrySigned ((rest₁[i + 2]?).getD ⟨1, 1, 1, 1⟩)
          ((signs[i + 2 + 1]?).getD true) ((A[j.1]?).getD [])
      rw [hk, hrow1, hg2]
      simp only [hsii, hsiii, Option.getD_some]
      obtain ⟨C, hC, hCj⟩ := hAsub j
      rw [hCj]
      simp only [Option.getD_some]
      exact alexanderEntrySigned_triangleMiddle _ C a₁ b₁ b₂ g₂ g₃ (hcl C hC).1 (hcl C hC).2
    have hR2 : ∀ (k j : Fin rest₁.length), k.1 = i + 2 →
        M₂ k j = -(Polynomial.X : Polynomial ℤ) • M₁ ⟨i, hi0⟩ j
          + (Polynomial.X ^ 2 - 1 : Polynomial ℤ) • w j := by
      intro k j hk
      show alexanderEntrySigned ((rest₂[k.1]?).getD ⟨1, 1, 1, 1⟩)
          ((signs[k.1 + 1]?).getD true) ((A[j.1]?).getD [])
        = -(Polynomial.X : Polynomial ℤ) •
            alexanderEntrySigned ((rest₁[i]?).getD ⟨1, 1, 1, 1⟩) ((signs[i + 1]?).getD true)
              ((A[j.1]?).getD [])
          + (Polynomial.X ^ 2 - 1 : Polynomial ℤ) • w j
      rw [hk, hrow2, hg0]
      simp only [hsiii, hsi, Option.getD_some]
      rw [show w j = (if s then
            (if ((A[j.1]?).getD []).contains a₂ then (1 : Polynomial ℤ) else 0)
              - if ((A[j.1]?).getD []).contains a₁ then (1 : Polynomial ℤ) else 0
            else
            (if ((A[j.1]?).getD []).contains a₁ then (1 : Polynomial ℤ) else 0)
              - if ((A[j.1]?).getD []).contains g₁ then (1 : Polynomial ℤ) else 0) from rfl]
      obtain ⟨C, hC, hCj⟩ := hAsub j
      rw [hCj]
      simp only [Option.getD_some]
      have h := alexanderEntrySigned_triangleFoot s C a₁ a₂ b₁ g₁ g₂ (hcl C hC).1 (hcl C hC).2
      linear_combination h
    have hRk : ∀ (k j : Fin rest₁.length), k.1 ≠ i → k.1 ≠ i + 1 → k.1 ≠ i + 2 →
        M₂ k j = M₁ k j := by
      intro k j hk0 hk1 hk2
      show alexanderEntrySigned ((rest₂[k.1]?).getD ⟨1, 1, 1, 1⟩)
          ((signs[k.1 + 1]?).getD true) ((A[j.1]?).getD [])
        = alexanderEntrySigned ((rest₁[k.1]?).getD ⟨1, 1, 1, 1⟩)
          ((signs[k.1 + 1]?).getD true) ((A[j.1]?).getD [])
      rw [hrow_other k hk0 hk1 hk2]
    have hPdef : ∀ (k j : Fin rest₁.length), P k j =
        if k.1 = i then M₁ ⟨i + 1, hi1⟩ j
        else if k.1 = i + 1 then M₁ ⟨i + 2, hi⟩ j
        else if k.1 = i + 2 then M₁ ⟨i, hi0⟩ j
        else M₁ k j := fun k j => rfl
    have hM₂eq : M₂ = P.updateRow ⟨i + 2, hi⟩
        ((-(Polynomial.X : Polynomial ℤ)) • P ⟨i + 2, hi⟩
          + (Polynomial.X ^ 2 - 1 : Polynomial ℤ) • w) := by
      refine Matrix.ext (fun k j => ?_)
      by_cases hk2 : k.1 = i + 2
      · have hkr : k = ⟨i + 2, hi⟩ := Fin.ext hk2
        subst hkr
        rw [Matrix.updateRow_self]
        simp only [Pi.add_apply, Pi.smul_apply]
        rw [hPdef]
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
        exact hR2 ⟨i + 2, hi⟩ j rfl
      · rw [Matrix.updateRow_ne (by intro hh; exact hk2 (congrArg Fin.val hh))]
        by_cases hk0 : k.1 = i
        · rw [hPdef, if_pos hk0]
          exact hR0 k j hk0
        · rw [hPdef, if_neg hk0]
          by_cases hk1 : k.1 = i + 1
          · rw [if_pos hk1]
            exact hR1 k j hk1
          · rw [if_neg hk1]
            rw [if_neg hk2]
            exact hRk k j hk0 hk1 hk2
    have hPdet : P.det = M₁.det := det_row_cycle3 M₁ i hi
    rw [hM₂eq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
      Matrix.updateRow_eq_self, hPdet]
    simp only [smul_eq_mul]
  · exact ⟨0, by simp [hcard]⟩

/-! ### The congruence theorem and its corollaries
-/

/-- **Congruence of the designated minor under connected R3** (a proof step of
    the reformulation of invariance, #2874): if `d₂` is obtained from `d₁` by the
    triangular move, for uniform signs, with the same arc partition and the same
    head of list, then `Δ₂ = -t · Δ₁ + (t² - 1) · q` for an explicit polynomial
    `q`. The designated minor is not invariant under the move: what crosses the
    move is its class modulo `t² - 1`, up to the unit `-t`. -/
theorem Reidemeister3Connected.alexanderSigned_triangle_congruence {d₁ d₂ : KnotDiagram}
    (h : Reidemeister3Connected d₁ d₂) (signs : List Bool)
    (hsign : ∀ k : Nat, (signs[k]?).getD true = (signs[0]?).getD true)
    (harcs : arcPartition d₁ = arcPartition d₂)
    (hhead : d₁.crossings.head? = d₂.crossings.head?) :
    ∃ q : Polynomial ℤ,
      alexanderPolynomialSigned d₂ signs =
        -(Polynomial.X : Polynomial ℤ) • alexanderPolynomialSigned d₁ signs
          + (Polynomial.X ^ 2 - 1 : Polynomial ℤ) • q := by
  obtain ⟨hwf₁, _, _, _, i, hi, a₁, a₂, a₃, b₁, b₂, b₃, g₁, g₂, g₃, hnd,
    hg0, hg1, hg2, hsurg⟩ := h
  obtain ⟨crs₁, n₁⟩ := d₁
  obtain ⟨crs₂, n₂⟩ := d₂
  simp only at hg0 hg1 hg2 hi hsurg hhead
  cases crs₁ with
  | nil =>
      simp only [List.length_nil] at hi
      omega
  | cons c₀ rest₁ =>
      simp only [List.length_cons] at hi
      by_cases hiz : i = 0
      · subst hiz
        exfalso
        have hm0 : c₀ = ⟨a₂, a₁, g₁, g₂⟩ := by simpa using hg0
        have hi' : 0 + 2 < (c₀ :: rest₁).length := by simp only [List.length_cons]; omega
        have hs := set3_take_drop (c₀ :: rest₁) 0 ⟨a₃, b₃, g₃, g₁⟩ ⟨g₃, a₁, b₂, g₂⟩
          ⟨g₁, g₂, a₂, b₁⟩ hi'
        rw [hsurg, hs] at hhead
        simp only [List.take_zero, List.nil_append, List.head?_cons] at hhead
        have heq : c₀ = ⟨a₃, b₃, g₃, g₁⟩ := Option.some.inj hhead
        rw [hm0] at heq
        have h23 : a₂ = a₃ := congrArg PDCrossing.e1 heq
        have hnot := (List.nodup_cons.mp hnd).1
        rw [h23] at hnot
        exact hnot (by simp)
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        simp only [List.set_cons_succ] at hsurg
        have hiR : i' + 2 < rest₁.length := by omega
        have hi1c : i' + 1 < (c₀ :: rest₁).length := by simp only [List.length_cons]; omega
        have hi2c : i' + 1 + 1 < (c₀ :: rest₁).length := by
          simp only [List.length_cons]; omega
        have hi3c : i' + 1 + 2 < (c₀ :: rest₁).length := by
          simp only [List.length_cons]; omega
        have hg0' : rest₁[i']? = some ⟨a₂, a₁, g₁, g₂⟩ := by
          have h1 := List.getElem?_eq_getElem (l := c₀ :: rest₁) (i := i' + 1) hi1c
          rw [List.getElem?_cons_succ] at h1
          rw [h1]
          exact congrArg some hg0
        have hg1' : rest₁[i' + 1]? = some ⟨a₃, g₁, g₃, b₃⟩ := by
          have h1 := List.getElem?_eq_getElem (l := c₀ :: rest₁) (i := i' + 1 + 1) hi2c
          rw [List.getElem?_cons_succ] at h1
          rw [h1]
          exact congrArg some hg1
        have hg2' : rest₁[i' + 2]? = some ⟨g₃, g₂, b₂, b₁⟩ := by
          have h1 := List.getElem?_eq_getElem (l := c₀ :: rest₁) (i := i' + 1 + 2) hi3c
          rw [List.getElem?_cons_succ] at h1
          rw [h1]
          exact congrArg some hg2
        have hne : (⟨c₀ :: rest₁, n₁⟩ : KnotDiagram).crossings ≠ [] := by simp
        have hEIR := wf_edgesInRange hne hwf₁
        have hX1mem : (⟨a₂, a₁, g₁, g₂⟩ : PDCrossing) ∈
            (⟨c₀ :: rest₁, n₁⟩ : KnotDiagram).crossings := by
          change PDCrossing.mk a₂ a₁ g₁ g₂ ∈ c₀ :: rest₁
          rw [← hg0]
          exact List.getElem_mem _
        have hX3mem : (⟨g₃, g₂, b₂, b₁⟩ : PDCrossing) ∈
            (⟨c₀ :: rest₁, n₁⟩ : KnotDiagram).crossings := by
          change PDCrossing.mk g₃ g₂ b₂ b₁ ∈ c₀ :: rest₁
          rw [← hg2]
          exact List.getElem_mem _
        have hsc1 := arcPartition_sameClass_overStrand ⟨c₀ :: rest₁, n₁⟩ hEIR hX1mem
        have hsc3 := arcPartition_sameClass_overStrand ⟨c₀ :: rest₁, n₁⟩ hEIR hX3mem
        have hdisj := (arcPartition_classes ⟨c₀ :: rest₁, n₁⟩ hEIR).1
        have hclasses : ∀ C ∈ arcPartition ⟨c₀ :: rest₁, n₁⟩,
            C.contains a₁ = C.contains g₂ ∧ C.contains b₁ = C.contains g₂ := by
          intro C hC
          exact ⟨contains_of_sameClass hdisj hsc1 hC,
            (contains_of_sameClass hdisj hsc3 hC).symm⟩
        have hsign' : (signs[i' + 2]?).getD true = (signs[i' + 1]?).getD true ∧
            (signs[i' + 3]?).getD true = (signs[i' + 2]?).getD true :=
          ⟨by rw [hsign (i' + 2), hsign (i' + 1)], by rw [hsign (i' + 3), hsign (i' + 2)]⟩
        rw [hsurg] at harcs
        rw [hsurg]
        exact alexanderSigned_triangle_lists c₀ rest₁ n₁ n₂ i' hiR a₁ a₂ a₃ b₁ b₂ b₃ g₁ g₂ g₃
          hg0' hg1' hg2' hclasses harcs signs hsign'

/-- The value at `-1` of the signed polynomial is invariant under connected
    R3 (same hypotheses as the congruence): it is the first quantity that the
    move really preserves here. -/
theorem Reidemeister3Connected.alexanderSigned_eval_neg_one {d₁ d₂ : KnotDiagram}
    (h : Reidemeister3Connected d₁ d₂) (signs : List Bool)
    (hsign : ∀ k : Nat, (signs[k]?).getD true = (signs[0]?).getD true)
    (harcs : arcPartition d₁ = arcPartition d₂)
    (hhead : d₁.crossings.head? = d₂.crossings.head?) :
    (alexanderPolynomialSigned d₂ signs).eval (-1) =
      (alexanderPolynomialSigned d₁ signs).eval (-1) := by
  obtain ⟨q, hq⟩ :=
    Reidemeister3Connected.alexanderSigned_triangle_congruence h signs hsign harcs hhead
  have hh := congrArg (Polynomial.eval (-1 : ℤ)) hq
  simp only [smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_one] at hh
  norm_num at hh
  exact hh

/-- The same congruence for the unsigned polynomial `alexanderPolynomialAux`,
    without sign data. -/
theorem Reidemeister3Connected.alexanderPolynomialAux_triangle_congruence
    {d₁ d₂ : KnotDiagram} (h : Reidemeister3Connected d₁ d₂)
    (harcs : arcPartition d₁ = arcPartition d₂)
    (hhead : d₁.crossings.head? = d₂.crossings.head?) :
    ∃ q : Polynomial ℤ,
      alexanderPolynomialAux d₂ =
        -(Polynomial.X : Polynomial ℤ) • alexanderPolynomialAux d₁
          + (Polynomial.X ^ 2 - 1 : Polynomial ℤ) • q := by
  have hs : ∀ k : Nat, (([] : List Bool)[k]?).getD true = (([] : List Bool)[0]?).getD true := by
    intro k; simp
  have hh :=
    Reidemeister3Connected.alexanderSigned_triangle_congruence h [] hs harcs hhead
  rw [alexanderPolynomialSigned_nil_signs, alexanderPolynomialSigned_nil_signs] at hh
  exact hh

/-- The value at `-1` of the Alexander polynomial `alexanderPolynomialAux` is
    invariant under connected R3 (preserved arc partition and head). -/
theorem Reidemeister3Connected.alexanderPolynomialAux_eval_neg_one
    {d₁ d₂ : KnotDiagram} (h : Reidemeister3Connected d₁ d₂)
    (harcs : arcPartition d₁ = arcPartition d₂)
    (hhead : d₁.crossings.head? = d₂.crossings.head?) :
    (alexanderPolynomialAux d₂).eval (-1) = (alexanderPolynomialAux d₁).eval (-1) := by
  obtain ⟨q, hq⟩ :=
    Reidemeister3Connected.alexanderPolynomialAux_triangle_congruence h harcs hhead
  have hh := congrArg (Polynomial.eval (-1 : ℤ)) hq
  simp only [smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_one] at hh
  norm_num at hh
  exact hh

/-! ### Kink-free witness, triangle at position 1
-/

/-- Kink-free witness, X side: the triangle occupies positions `1` to `3`,
    behind the head `⟨4, 3, 6, 10⟩`; the ten labels each appear exactly twice. -/
def r3KinkFreeX : KnotDiagram :=
  { crossings := [⟨4, 3, 6, 10⟩, ⟨1, 2, 7, 8⟩, ⟨3, 7, 9, 4⟩, ⟨9, 8, 5, 6⟩, ⟨1, 5, 10, 2⟩],
    numEdges := 10 }

/-- The diagram after the move: triangle Y at the same positions, head and
    tail unchanged. -/
def r3KinkFreeY : KnotDiagram :=
  { crossings := [⟨4, 3, 6, 10⟩, ⟨3, 4, 9, 7⟩, ⟨9, 2, 5, 8⟩, ⟨7, 8, 1, 6⟩, ⟨1, 5, 10, 2⟩],
    numEdges := 10 }

/-- The witness pair is R3-connected: triangle at position `1`, `wf` on both
    sides by `decide`. -/
theorem reidemeister3Connected_kinkFree :
    Reidemeister3Connected r3KinkFreeX r3KinkFreeY := by
  refine ⟨by decide, by decide, rfl, rfl,
    ⟨1, by decide, 2, 1, 3, 6, 5, 4, 7, 8, 9, by decide, rfl, rfl, rfl, rfl⟩⟩

/-- No crossing of witness X is a kink (R1 kink: `e3 = e4`). -/
theorem r3KinkFreeX_noKink : ∀ c ∈ r3KinkFreeX.crossings, c.e3 ≠ c.e4 := by
  decide

/-- No crossing of witness Y is a kink (R1 kink: `e3 = e4`). -/
theorem r3KinkFreeY_noKink : ∀ c ∈ r3KinkFreeY.crossings, c.e3 ≠ c.e4 := by
  decide

/-- The head of the list is preserved by the move. -/
theorem r3KinkFree_head : r3KinkFreeX.crossings.head? = r3KinkFreeY.crossings.head? := rfl

/-- The arc partition is the same on both sides: the witness satisfies every
    hypothesis of the congruence theorem. -/
theorem r3KinkFree_arcPartition : arcPartition r3KinkFreeX = arcPartition r3KinkFreeY := by
  decide

/-- Designated minor on the X side (all-positive chirality): `-t²`. -/
theorem r3KinkFreeX_alexander :
    alexanderPolynomialSigned r3KinkFreeX [true, true, true, true, true]
      = -Polynomial.X ^ 2 := by
  simp only [alexanderPolynomialSigned, r3KinkFreeX]
  simp (config := { decide := true })
  rw [det_four_aux]
  simp only [det_three_aux]
  simp only [Matrix.submatrix_apply, Fin.succAbove, Matrix.of_apply]
  simp (config := { decide := true }) [alexanderEntrySigned, alexanderEntry]
  ring

/-- Designated minor on the Y side, same chirality: `t⁴ - t² + t`. -/
theorem r3KinkFreeY_alexander :
    alexanderPolynomialSigned r3KinkFreeY [true, true, true, true, true]
      = Polynomial.X ^ 4 - Polynomial.X ^ 2 + Polynomial.X := by
  simp only [alexanderPolynomialSigned, r3KinkFreeY]
  simp (config := { decide := true })
  rw [det_four_aux]
  simp only [det_three_aux]
  simp only [Matrix.submatrix_apply, Fin.succAbove, Matrix.of_apply]
  simp (config := { decide := true }) [alexanderEntrySigned, alexanderEntry]
  ring

/-- Positive control of the congruence theorem:
    `t⁴ - t² + t = -t · (-t²) + (t² - 1) · (t² - t)`. -/
theorem r3KinkFree_congruence :
    alexanderPolynomialSigned r3KinkFreeY [true, true, true, true, true]
      = -(Polynomial.X : Polynomial ℤ) • alexanderPolynomialSigned r3KinkFreeX
          [true, true, true, true, true]
        + (Polynomial.X ^ 2 - 1 : Polynomial ℤ) • (Polynomial.X ^ 2 - Polynomial.X) := by
  rw [r3KinkFreeX_alexander, r3KinkFreeY_alexander]
  simp only [smul_eq_mul]
  ring

/-- No unit `ε · t^k` relates `t⁴ - t² + t` to `-t²`: argument by evaluation
    at `2`. -/
theorem r3KinkFree_not_unit_related :
    ¬ ∃ (k : Nat) (ε : ℤ), ε * ε = 1 ∧
      alexanderPolynomialSigned r3KinkFreeY [true, true, true, true, true]
        = Polynomial.C ε * Polynomial.X ^ k *
          alexanderPolynomialSigned r3KinkFreeX [true, true, true, true, true] := by
  rintro ⟨k, ε, hε, hh⟩
  rw [r3KinkFreeX_alexander, r3KinkFreeY_alexander] at hh
  have h2 := congrArg (Polynomial.eval (2 : ℤ)) hh
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C] at h2
  norm_num at h2
  have h0 : (ε - 1) * (ε + 1) = 0 := by nlinarith [hε]
  rcases mul_eq_zero.mp h0 with h | h
  · have : ε = 1 := by omega
    subst this
    omega
  · have : ε = -1 := by omega
    subst this
    omega

/-- **Unit-invariance is refuted without kink**: there exist a pair of
    R3-connected diagrams, kink-free on both sides, with the same head and arc
    partition, and uniform sign data, for which no unit `ε · t^k` relates the two
    designated minors. The "kink-free diagrams" lead of section 6 therefore does
    not suffice. -/
theorem reidemeister3Connected_alexanderSigned_invariance_refuted_kinkfree :
    ∃ (d₁ d₂ : KnotDiagram) (s : List Bool),
      Reidemeister3Connected d₁ d₂ ∧
      d₁.crossings.head? = d₂.crossings.head? ∧
      arcPartition d₁ = arcPartition d₂ ∧
      (∀ c ∈ d₁.crossings, c.e3 ≠ c.e4) ∧ (∀ c ∈ d₂.crossings, c.e3 ≠ c.e4) ∧
      ¬ ∃ (k : Nat) (ε : ℤ), ε * ε = 1 ∧
        alexanderPolynomialSigned d₂ s =
          Polynomial.C ε * Polynomial.X ^ k * alexanderPolynomialSigned d₁ s :=
  ⟨r3KinkFreeX, r3KinkFreeY, [true, true, true, true, true],
    reidemeister3Connected_kinkFree, r3KinkFree_head, r3KinkFree_arcPartition,
    r3KinkFreeX_noKink, r3KinkFreeY_noKink, r3KinkFree_not_unit_related⟩

end Knots_en

