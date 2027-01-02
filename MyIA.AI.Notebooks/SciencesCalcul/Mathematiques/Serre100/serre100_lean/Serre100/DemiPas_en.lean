/-
# The half-step: ending up in the middle without having noticed

Seed **M11** of the "Mathematics" sheet (#30001), a pendant of the notebook
`SERRE-04-lemme-yoneda-categories-finies-Python.ipynb` (*Serre 100* series,
EPIC #16334 — "kernel pendants" graduation track).

Notebook 04 *computes* the Yoneda lemma on finite categories: it enumerates
the natural transformations and checks the bijection entry by entry. This
module proves a fact the notebook cannot compute, because it speaks of no
finite set at all.

**Two reversible gestures, a departure, an arrival.** We know `x` (departure)
and `y` (arrival). Two gestures `A` and `B`, each its own inverse. A
*description* `S` says what we see of the current state. We then ask the two
questions:

- "what would `S` say after `A`, from `x`?" → `S (A x)`;
- "after `B`, from `y`?" → `S (B y)`.

If `A` was done first (`y = B (A x)`), the two answers coincide: `B y = A x`,
because `B` is its own inverse. If `B` was done first (`y = A (B x)`), then
`B y = (BA)² (A x)`: the second gesture does not bring us back to `A x`, it
brings us **to the middle** — half a step further. The two answers are then
equal only if `S` does not distinguish `z` from `(BA)² z`.

The three theorems are stated **without any finiteness hypothesis**: `X` is
an arbitrary type, and the only hypotheses used are `hA` and `hB` (each
gesture is its own inverse) and, for detection, the separation
`S z ≠ S ((BA)² z)`.

The finite witness, on the other hand, is checked by the kernel: on the
eight-state cycle, with `A (x) = -x` and `B (x) = 2 - x`, there are **16
descriptions out of 256** that detect the half-step, and **none of the other
240** works everywhere.

Plan:

1. `IsInvolution`: a reversible gesture.
2. The three theorems: coincidence, half-step, detection.
3. The witness: the eight-state cycle, 256 descriptions, 16 good ones.
-/

set_option autoImplicit false

-- The two counts of the witness (256 descriptions, 16 good ones) are
-- reduced by the kernel: the default recursion depth is too shallow for the
-- `List.filter` over the 256 descriptions.
set_option maxRecDepth 400000

namespace Serre100_en

/-! ## 1. A reversible gesture -/

/-- A gesture `f` is reversible when it is its own inverse. -/
def IsInvolution {X : Type} (f : X → X) : Prop := ∀ x : X, f (f x) = x

/-! ## 2. The two questions -/

/-- The answer to "what would `S` say after `A`, from `x`?". -/
def repereA {X : Type} (S : X → Bool) (A : X → X) (x : X) : Bool := S (A x)

/-- The answer to "what would `S` say after `B`, from `y`?". -/
def repereB {X : Type} (S : X → Bool) (B : X → X) (y : X) : Bool := S (B y)

/-- The middle: the state reached by the second gesture when `B` was done
first, namely `(BA)² (A x)`. -/
def milieu {X : Type} (A B : X → X) (x : X) : X := B (A (B (A x)))

/-! ## 3. The three theorems -/

/-- **A first.** If `A` was done first (`y = B (A x)`), the two answers
coincide: `B y = A x`. No finiteness hypothesis. -/
theorem reponses_coincident {X : Type} (A B : X → X)
    (hB : ∀ y : X, B (B y) = y) (S : X → Bool) (x : X) :
    repereA S A x = repereB S B (B (A x)) := by
  simp [repereA, repereB, hB]

/-- **B first.** If `B` was done first (`y = A (B x)`), the second gesture
lands in the middle: `B y = (BA)² (A x)`. No finiteness hypothesis. -/
theorem demi_pas {X : Type} (A B : X → X)
    (hA : ∀ z : X, A (A z) = z) (x : X) :
    B (A (B x)) = B (A (B (A (A x)))) := by
  simp [hA]

/-- **Detection.** If `S` always distinguishes `z` from `(BA)² z`, the two
answers differ when `B` was done first: the half-step is visible. No
finiteness hypothesis. -/
theorem demi_pas_detecte {X : Type} (A B : X → X)
    (hA : ∀ z : X, A (A z) = z) (S : X → Bool)
    (hsep : ∀ z : X, S z ≠ S (B (A (B (A z))))) (x : X) :
    repereA S A x ≠ repereB S B (A (B x)) := by
  intro h
  refine hsep (A x) ?_
  rw [← demi_pas A B hA x]
  exact h

/-! ## 4. The witness: the eight-state cycle

The eight states are enumerated (`z0` … `z7`), the step of the cycle is
`succ8`, and the two gestures are the reflections about axes `0` and `1`:

- `A (x) = -x`: `z0 ↦ z0`, `z1 ↦ z7`, `z2 ↦ z6`, `z3 ↦ z5`, `z4 ↦ z4`;
- `B (x) = 2 - x`: `z0 ↦ z2`, `z1 ↦ z1`, `z3 ↦ z7`, `z4 ↦ z6`, `z5 ↦ z5`.

The half-step `(BA)²` is then the quarter turn: `x ↦ x + 4`. A description
that distinguishes `z` from `z + 4` must therefore oppose the four pairs
`{z0, z4}`, `{z1, z5}`, `{z2, z6}`, `{z3, z7}`: two choices per pair,
`2⁴ = 16` descriptions. The kernel counts the 256 possible descriptions and
confirms the 16.
-/

/-- The eight states of the cycle. -/
inductive Cycle8 where
  | z0 | z1 | z2 | z3 | z4 | z5 | z6 | z7
  deriving DecidableEq

/-- The rank of a state, from `0` to `7`. -/
def idx : Cycle8 → Nat
  | .z0 => 0 | .z1 => 1 | .z2 => 2 | .z3 => 3
  | .z4 => 4 | .z5 => 5 | .z6 => 6 | .z7 => 7

/-- The next step on the cycle. -/
def succ8 : Cycle8 → Cycle8
  | .z0 => .z1 | .z1 => .z2 | .z2 => .z3 | .z3 => .z4
  | .z4 => .z5 | .z5 => .z6 | .z6 => .z7 | .z7 => .z0

/-- The eight states, in order. -/
def etats : List Cycle8 := [.z0, .z1, .z2, .z3, .z4, .z5, .z6, .z7]

/-- The gesture `A`: the reflection about axis `0`, `x ↦ -x`. -/
def A8 : Cycle8 → Cycle8
  | .z0 => .z0 | .z1 => .z7 | .z2 => .z6 | .z3 => .z5
  | .z4 => .z4 | .z5 => .z3 | .z6 => .z2 | .z7 => .z1

/-- The gesture `B`: the reflection about axis `1`, `x ↦ 2 - x`. -/
def B8 : Cycle8 → Cycle8
  | .z0 => .z2 | .z1 => .z1 | .z2 => .z0 | .z3 => .z7
  | .z4 => .z6 | .z5 => .z5 | .z6 => .z4 | .z7 => .z3

/-- The half-step on the cycle: `(BA)²`, namely `x ↦ x + 4`. -/
def demi8 : Cycle8 → Cycle8 := fun x => B8 (A8 (B8 (A8 x)))

/-- The 256 possible descriptions: one per eight-bit pattern. -/
def descriptions : List (Cycle8 → Bool) :=
  (List.range 256).map (fun n => fun x => (n / 2 ^ idx x) % 2 == 1)

/-- A description *separates* the half-step when it distinguishes every
state from its half-step. -/
def separe (S : Cycle8 → Bool) : Bool := etats.all (fun x => S x != S (demi8 x))

/-- The descriptions that detect the half-step. -/
def bonnes : List (Cycle8 → Bool) := descriptions.filter separe

/-- `A` is its own inverse on the cycle. -/
theorem A8_est_reversible : etats.all (fun x => A8 (A8 x) == x) = true := by decide

/-- `B` is its own inverse on the cycle. -/
theorem B8_est_reversible : etats.all (fun x => B8 (B8 x) == x) = true := by decide

/-- The half-step is indeed the quarter turn. -/
theorem demi_est_quart_de_tour :
    etats.all (fun x => demi8 x == succ8 (succ8 (succ8 (succ8 x)))) = true := by decide

/-- There are 256 possible descriptions. -/
theorem total_descriptions : descriptions.length = 256 := by decide

/-- **16** descriptions out of 256 detect the half-step. -/
theorem bonnes_descriptions : bonnes.length = 16 := by decide

/-- The other **240** descriptions fail somewhere. -/
theorem descriptions_qui_echouent : descriptions.length - bonnes.length = 240 := by decide

/-- Each of the 16 good descriptions does detect the half-step: the two
answers differ when `B` was done first. -/
theorem bonnes_detectent_le_demi_pas :
    bonnes.all (fun S => etats.all (fun x => S (A8 x) != S (B8 (A8 (B8 x))))) = true := by decide

end Serre100_en
