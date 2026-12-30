# Decision Theory in Lean — What Does a Value Computation Prove?

[↑ Decision theory](../README.md) · [Comparing decisions with and without information](../voi/README.md) · [Français](README.md)

A machine pays out two units every round. If each round to come is worth half as much as the previous one, the first three payouts add up to 3.5 and the whole series is worth 4. You now know how to evaluate that machine. What would still have to be proved to claim that you are better off choosing it at every round?

Moving from a computation to a decision rule is the thread running through this Lean project. You meet it again when ranking lotteries, when setting the price of a bet, and when choosing between the arms of a bandit. In each case, start by identifying what the definition grants the decision-maker. Then read the theorem and look for what it adds.

## How to read this README — Discovery

[Choose your reading speed](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **To start from a computation**, find the geometric sum in the `Gittins` module.
- **To study choices under risk**, compare two lotteries with `Utility`, then look for incompatible prices in `Coherence`.
- **To check a proof**, open the Lean file, read its hypotheses and examine the dependencies of the statement with `#print axioms`.

## Main path — Discovery

| Question | Companion notebook | What you learn there | Source to open |
|---|---|---|---|
| What is a series of payouts worth? | [DecInfer 07b, bandits](../DecInfer/DecInfer-07b-Gittins-Lean.ipynb) | Move from a finite sum to a discounted value. | [Discounting](Gittins/Discount.lean) and [examples](Gittins/Panel.lean) |
| What survives a change of scale? | [DecInfer 01b, expected utility](../DecInfer/DecInfer-01b-ExpectedUtility-Lean.ipynb) | Derive properties of preference from a representation. | [Lotteries](Utility/Basic.lean), [axioms](Utility/Axioms.lean) and [representation](Utility/Representation.lean) |
| When does a price force a certain loss? | [DecInfer 01c, coherence](../DecInfer/DecInfer-01c-Coherence-Lean.ipynb) | Build a portfolio of bets whose net gain does not depend on the outcome. | [Events](Coherence/Basic.lean), [bets](Coherence/DutchBook.lean) and [premiums](Coherence/Premium.lean) |

### Start the count in the right place

In `geometricPartialSum γ n`, the powers run from 0 to `n − 1`. The first payout is immediate. For a constant reward of 2 and a discount factor γ of 1/2, we get after three rounds `2 × (1 + 1/2 + 1/4) = 3.5`. The fourth round adds 0.25. How much of the total value is still there to be received?

The result `geometricPartialSum_closed` gives the sum of the powers in the form `(1 − γⁿ) / (1 − γ)` for γ different from 1. In [Panel.lean](Gittins/Panel.lean), `panel_partial_sums_tendsto` establishes the convergence of the sums multiplied by the reward for `0 < γ < 1`. You also find the example `panel_quarter_partial_sum`. With γ equal to 1/4, three terms of the power sum give 21/16.

### From the computation to the choice policy

Open [the definition of an arm](Gittins/Basic.lean), then [the one of the index](Gittins/GittinsTheorem.lean). The mean `trueMean` is known. The function `gittinsIndex` returns that mean whatever the history and the discount factor. In this model, waiting for one more observation therefore does not change the index.

The theorem `gittinsPolicy_eq_greedyPolicy` establishes that the index policy chooses the same arm as the policy that takes the best mean. The statement `gittins_optimality` asks for more. For `0 < γ < 1` and non-negative means, it compares the discounted value obtained with the value of any other policy. Its proof is written here, in the [French version](Gittins/GittinsTheorem.lean) as in the [English version](Gittins/GittinsTheorem_en.lean): the index policy reaches the maximal mean at each step, every term of the series of any other policy is bounded by the corresponding term, and the comparison of the sums concludes. To study an arm whose yield is learned progressively, the model would also have to be enriched with uncertainty.

## Installation — Reproducing a check

Use Lake from this directory with the [version of Lean pinned by the project](lean-toolchain), 4.33.0. The [configuration file](lakefile.lean) also pins the Mathlib revision and includes the English modules. Expect the dependencies to be downloaded on the first run. Under Windows, run these commands in WSL.

```bash
lake build Gittins Utility Coherence
```

In a trial Lean file at the root of the project, compare the dependencies of two statements.

```lean
import Gittins

#print axioms Gittins.panel_partial_sums_tendsto
#print axioms Gittins.gittins_optimality
```

With `lake env lean Essai.lean`, both results are limited to the usual axioms (`propext`, `Classical.choice`, `Quot.sound`) and do not mention `sorryAx`. The 07b notebook also explores formulations with floating-point numbers. To know exactly what is established on the reals with Mathlib, come back to the library files.

## Going further — Two senses of the word coherence

### Ranking lotteries

A first lottery gives a utility of 0 or 4 with the same probability. A second gives 2 with certainty. Their expectations are both 2. Apply to each utility the transformation `u ↦ 3u + 1`. The two expectations are now 7 and indifference is preserved.

In [Representation.lean](Utility/Representation.lean), `affine_rep_is_rep` generalizes this stability to every affine transformation of strictly positive slope. The results on strict preference and indifference specify how to read comparisons of expectations. The theorem `expected_utility_rep_is_rational` starts from a utility that already represents the preference and deduces completeness, transitivity, independence and continuity. Building such a utility from the axioms alone remains an open direction in this project.

### Putting a price on events

A ticket pays one unit if its event occurs. Take two disjoint events A and B. Their tickets are worth 0.40 and 0.35. A ticket covering their union is worth 0.80. Buying the first two and selling the last immediately yields 0.05. At the deadline, the payments cancel out in every case. In exchange, the loss is certain.

For events that overlap, [DutchBook.lean](Coherence/DutchBook.lean) adds the intersection ticket. The identity of the indicators makes it possible to choose the direction of the bets according to the sign of the price gap. [Probability.lean](Coherence/Probability.lean) then distinguishes several guarantees.

- On a single ticket, prices must stay between 0 and 1, with a zero price for the impossible event and a price of 1 for the certain one.
- For the four inclusion–exclusion tickets, `priceFromWeights_coherent_on` establishes the coherence of prices derived from positive or zero weights summing to 1.
- The general equivalence for portfolios of arbitrary size remains to be established here. [Premium.lean](Coherence/Premium.lean) applies the four-ticket case to an insurance premium.

## Going further — Research

Start the machine over and assume that its mean is unknown. After a weak reward, a policy could switch arms. What information should be part of the state for the value of a future observation to sway the choice? Compare your proposal with [the example where a signal changes the decision to drill](../voi/README.md).

## Resources — All levels

- [Imports of the bandit module](Gittins.lean) · [Expected utility](Utility.lean) · [Price coherence](Coherence.lean)
- [English modules for bandits](Gittins_en.lean) · [Lotteries](Utility_en.lean) · [Bets](Coherence_en.lean)
- [References on the index and optimal stopping](Gittins/GittinsTheorem.lean) · [Foundations of the representation of preferences](Utility/Representation.lean) · [Prices of bets and probabilities](Coherence/Probability.lean)

## Appendix — Module reference

Kept from the previous version of this page, so that nothing is lost: the file-by-file
inventory, the status of the proofs and the former reasons why the optimality theorem
was deemed intractable. The sections above follow the current French page.

### Modules delivered

- **Gittins** — the **multi-armed bandit** problem and the **Gittins index**
  (Gittins 1979, Weber 1992): the optimal policy for the discounted
  infinite-horizon bandit. The **geometric-discount building blocks are fully
  proven** (PR #2911, plus the finite partial-sum companion #4252); the **marquee
  optimality theorem is proven too**, in the known-mean model this lake
  formalizes, with no `sorry` (see below).
- **Utility** (#4049, #4250) — the **von Neumann–Morgenstern** expected-utility
  representation. Proves **sorry-free** the **sound direction** (a utility
  representation ⟹ rationality, i.e. the four axioms), **affine stability**
  (cardinality), and the **strict-preference / indifference characterization**
  (`rep_strict_iff`, `rep_indifference_iff`). The existence direction
  (Herstein–Milnor 1953) is an **open milestone** (deliberately not `sorry`-backed).
- **Coherence** (#4050, #4193, #4244) — the **de Finetti / Dutch Book**
  coherence argument. Proves **sorry-free** the **constructive direction** (prices
  violating inclusion–exclusion expose the agent to an explicit Dutch Book) and its
  contrapositive; the **single-ticket case is fully closed**
  (`single_coherent_iff_prob_bounds`); weights ⟹ single-coherent price
  (`priceFromWeights_single_coherent`). The full reciprocal on arbitrary book sizes
  (`coherent_iff_probability`, needs hyperplane separation / LP duality) is an
  **open milestone** (deliberately not `sorry`-backed).
  [Premium.lean](Coherence/Premium.lean) reads the four-ticket case as an
  insurance tariff (`TariffArbitrage`).

Every French module has an English sibling (`*_en.lean`), included in the build
by [lakefile.lean](lakefile.lean).

### Status

- **Toolchain**: `leanprover/lean4:v4.33.0` (as pinned in `lean-toolchain`).
- **Sorry**: **0** — the proof of `gittins_optimality` is written in
  `Gittins/GittinsTheorem.lean` and its English sibling
  `Gittins/GittinsTheorem_en.lean`, measured with
  `scripts/lean/count_code_sorry.py --lake
  MyIA.AI.Notebooks/Probas/DecisionTheory/decision_theory_lean --json`
  (`distinct_code_sorry`: 0).
  `Gittins/Discount.lean` = **0 sorry** (fully proven), `Gittins/Basic.lean` = 0,
  `Gittins/Panel.lean` = 0. The **entire `Utility` and `Coherence` modules = 0
  sorry** (fully proven, open milestones documented, not `sorry`-backed).
- **Build**: `lake build Gittins Utility Coherence` (depends on Mathlib4).
- **Dependencies**: Mathlib4 — real analysis for the discount lemmas,
  the ordered and affine structure of `ℝ` for vNM, `Finset` / inclusion–exclusion for
  de Finetti coherence.

### Module inventory

| File | sorry | Content |
|------|-------|---------|
| `Gittins/Basic.lean` | 0 | Core types — `BanditArm`, `BanditInstance` (arms + discount γ), `Policy := Nat → Nat`, `RewardHistory`, `pullCount`, `empiricalMean`. Pure Lean 4, no Mathlib. |
| `Gittins/Discount.lean` | 0 | Geometric discounting **proven** via Mathlib real analysis: `geometric_series_converges`, `one_minus_gamma_pos`, `present_value_constant`, `discount_monotone`. **Finite partial-sum companion** (PR #4252): `geometricPartialSum γ n` with `_zero`/`_succ` (telescoping recurrence) and `_closed` (closed form `(1−γ^n)/(1−γ)`). |
| `Gittins/Panel.lean` | 0 | Training grounds of the prover programme (#1453): `panel_quarter_partial_sum` (γ = 1/4, three terms give 21/16), `panel_constant_stream_monotone` and `panel_partial_sums_tendsto` — the three are proven today. |
| `Gittins/GittinsTheorem.lean` | 0 | The marquee theorem **proven**: `gittinsIndex` (def proven = `trueMean` in the known-mean model), `gittinsPolicy` (argmax), `gittins_index_known_arm` (**proven** `rfl`), `gittins_index_monotone_discount` (**proven** PR #5272 — `Float→ℝ` port, barrier B closed), `discountedValue` (the value operator `V`, **def** — non-circular statement), `gittins_optimality` (**proven** — the index policy reaches the maximal mean `bestMean` at each step, `policyMeanAt_gittins`, then `tsum_mono`; axioms `propext`, `Classical.choice`, `Quot.sound`). (`gittins_beats_greedy` is no longer declared in the lake — the `gittinsPolicy_eq_greedyPolicy` docstring recalls the former statement as vacuous, and it survives only in the DecInfer-07b companion notebook's own `Float` model as `: True := trivial`, not a sorry.) |
| `Gittins.lean` | 0 | Umbrella imports |
| `Utility/Basic.lean` | 0 | vNM primitives — `Lottery` (lottery on `Fintype`), `expectation`, convex `mix`, affine expectation identities (`expectation_mix`, `expectation_add`, `expectation_smul`, `expectation_const`, `expectation_affine`). |
| `Utility/Axioms.lean` | 0 | The **four vNM axioms** — `IsComplete`, `IsTransitive`, `IsIndependent`, `IsContinuous` (mixture solvability), `IsRational`, plus `StrictPref`. |
| `Utility/Representation.lean` | 0 | **Sound direction proven** (`rep_complete`, `rep_transitive`, `rep_independent`, `rep_continuous`, `expected_utility_rep_is_rational`) + **affine stability** (`affine_rep_is_rep`) + **strict/indifference characterization** (PR #4250: `rep_strict_iff` `StrictPref ↔ E_p > E_q`, `rep_indifference_iff`, `strict_irrefl`). Existence direction documented as open milestone. |
| `Utility.lean` | 0 | Umbrella imports + status doc |
| `Coherence/Basic.lean` | 0 | Finetti primitives — `Event` (= `Finset Ω`), `Price` (= `Event Ω → ℝ`), indicator `ind`, and the keystone `ind_inclusion_exclusion`. |
| `Coherence/DutchBook.lean` | 0 | **Constructive direction proven** (`non_additive_implies_dutch_book`, explicit stakes `(1,1,−1,−1)`/inverse) + contrapositive `coherent_on_implies_additive`. Full reciprocal (LP duality) documented as open milestone. |
| `Coherence/Probability.lean` | 0 | **Single-ticket coherence** (PR #4193: `single_coherent_iff_prob_bounds` — iff between single-ticket coherence and probability bounds `0 ≤ q ≤ 1`, via trichotomy on stake sign + explicit Dutch Books) + **weights-to-coherence** (PR #4244: `priceFromWeights_single_coherent`). The full `coherent_iff_probability` (arbitrary book sizes) remains open. |
| `Coherence/Premium.lean` | 0 | The four-ticket case read as an insurance tariff: `PremiumSchedule`, `InsurerNet`, `TariffArbitrage`, `NoSureProfit`, then `coherent_on_iff_no_sure_profit`, `incoherent_premium_sure_insurer_loss`, `coherent_premium_disjoint_additive` and `pure_premium_tariff_unarbitrageable`. |
| `Coherence.lean` | 0 | Umbrella imports + status doc |
| `*_en.lean` (siblings) | 0 | English version of each module; the English twin of `gittins_optimality` is proven too. |

### Status of the optimality theorem

The statement is restricted to the regime this lake formalizes: arms with a known
mean. There the index equals `trueMean` and the index policy coincides with the
greedy one, so the statement is the optimality of the greedy policy with known
means, and it is true in that capacity. It is **proven** here: the argmax fold of
`gittinsPolicy` reaches the maximal mean `bestMean` at each step
(`policyMeanAt_gittins`), every term `γⁿ · μ(π n)` of any policy is bounded by
`γⁿ · bestMean` (`policyMeanAt_le`) with non-negative terms, and `tsum_mono`
concludes. The uncertain regime — the theorem in its real scope, where the index
arbitrates between exploration and exploitation — remains outside this lake.

The former `INTRINSIC` note of the theorem's docstring (#4039) predicted that the
proof required the **Bellman operator / dynamic programming**, the
**decomposability of the index across arms** and a **recurrence on the planning
horizon**. None of these was needed for the known-mean statement: `discountedValue`
gives it a meaning, and the comparison of the discounted sums is termwise.

### See also

- **PR #2911** — `discount_monotone` proven closed-form (sorry 1→0)
- **PR #24705** — `V` defined as `discountedValue` (value operator, `tsum`): the `V` sorry disappears, the `gittins_optimality` statement is no longer circular (sorry 2→1, lake 4→2 with the EN sibling)
- **`Probas/Infer/`** — Infer.NET probabilistic series (Bayesian inference, conjugate priors)
- **Epic #2651** — README/structure audit (Lean-series)
