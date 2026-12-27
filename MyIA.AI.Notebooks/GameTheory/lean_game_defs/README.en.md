# Lean Game Definitions

Shared Lean 4 type definitions used by multiple GameTheory Lean projects. A **self-contained standalone** Lake project (zero dependencies, core Lean only) — provides reference definitions copied into the teaching notebooks; `lake build` is the verification path (locally and in CI).

## Status

- **Type:** Standalone Lake project (`lakefile.toml`, `lean-toolchain` pinned `v4.33.0`, `lake-manifest.json`)
- **Files:** see catalogue (FR + `_en` siblings, EPIC #4980 Pattern A)
- **`sorry` count:** 0 (definitions only, no proofs)
- **Mathlib dependency:** None — all files use core Lean 4 only
- **Buildable in isolation:** Yes — `lake build` (harness added by #2752, ai-01 review)
- **Dedicated CI:** `.github/workflows/lean-game-defs.yml` + `lean-game-defs-ext.yml`
- **Last sorry audit:** 2026-05-29
- **Last compilation fix:** 2026-06-10 (See #2748)

## Files

- [Basic.lean](Basic.lean) — see catalogue. `NormalFormGame`, `FiniteGame`, `Game2x2` structures + expected payoffs. Source: `GameTheory-16-Lean-Definitions.ipynb`.
- [Nash.lean](Nash.lean) — see catalogue. Best response, pure/mixed Nash equilibrium, strict dominance. Source: `GameTheory-16-Lean-Definitions.ipynb`.
- [Combinatorial.lean](Combinatorial.lean) — see catalogue. `GameTree`, minimax evaluation, win/loss determination. Source: `GameTheory-18-Lean-CombinatorialGames.ipynb`.
- [SocialChoice.lean](SocialChoice.lean) — see catalogue. `Preference`, `StrictPref`, Arrow's axioms and impossibility theorem **proved**. Source: `GameTheory-19-Lean-SocialChoice.ipynb`.
- [Bayesian.lean](Bayesian.lean) — Bayesian games with incomplete information: `BayesianGame`, `TypeStrategy`, `BayesianNashEquilibrium`, `InformationSet`, `SignalingGame`, `FirstPriceAuction`, Kuhn poker definitions. Source: `GameTheory-11-BayesianGames-Python.ipynb`, `GameTheory-13-ImperfectInfo-CFR-Python.ipynb`.
- [Regret.lean](Regret.lean) — Regret minimization and CFR: `CumulativeRegret`, `regretMatchingStrategy`, `CounterfactualRegret`, `CFRState`, `FictitiousPlayState`. Source: `GameTheory-13-ImperfectInfo-CFR-Python.ipynb`, `GameTheory-17-MultiAgent-RL-Python.ipynb`.

## Usage

These files are reference definitions (introductory layer, 0 proofs), verifiable via `lake build`. Use them by:

1. **Copy-paste into a notebook cell** (typical pedagogical workflow in `GameTheory-2b`, `GameTheory-8b`, etc.).
2. **Import from an adjacent Lake project** by adding the file path to the project's `lakefile.lean`. Example from `SocialChoice/social_choice_core_lean/`:

   ```lean
   import GameTheory.lean_game_defs.Basic
   import GameTheory.lean_game_defs.SocialChoice
   ```

3. **Standalone exploration** via the Lean 4 `lean4-wsl` kernel (WSL only on Windows; see [scripts/README.md](../scripts/README.md) for kernel setup).

For full `PGame` support (combinatorial game theory in its mathematical generality), use Mathlib directly:

```lean
import Mathlib.SetTheory.PGame.Basic
import Mathlib.SetTheory.Game.Nim
```

## Relation to other GameTheory Lean projects

- [game_theory_lean/](../game_theory_lean/) — Multi-module Lake project (StableMarriage = Gale-Shapley formalization, EPIC #4365; CooperativeGames absorbed from `cooperative_games_lean/` rm #6587).
- [SocialChoice/social_choice_core_lean/](../SocialChoice/social_choice_core_lean/) — Autonomous lake descended from the `game_theory_lean` hub (Arrow / Sen / median voter / Voting, EPIC #4365 then #24183 T3).
- [social_choice_lean_peters/](../SocialChoice/social_choice_lean_peters/) — Independent Lake project referencing Peters at commit `94a4c650` (per `lake-manifest.json`; Gibbard-Satterthwaite, Duggan-Schwartz).

These projects do **not** depend on `lean_game_defs/` at build time — they vendor their own definitions tailored to their proof obligations. `lean_game_defs/` is the **introductory** layer used by the teaching notebooks.

## See also

- [GameTheory/README.md](../README.md) — Series overview (OpenSpiel + Lean tracks)
- [scripts/README.md](../scripts/README.md) — Lean 4 `lean4-wsl` kernel setup
- [.claude/rules/wsl-kernels.md](../../../.claude/rules/wsl-kernels.md) — Kernel rules

## Conclusion

`lean_game_defs/` is the **introductory definition layer** of the GameTheory Lean
track: shared Lean 4 type definitions (no proofs, 0 `sorry`) used by the teaching
notebooks and copied by adjacent Lake projects. It has been a standalone Lake
project since #2752 — `lakefile.toml`, pinned `lean-toolchain`, dedicated CI — with
no Mathlib dependency; every file is core Lean 4 only, and `lake build` checks the
whole set (FR + `_en` siblings).

### What it provides

Six reference files covering the game-theory curriculum: normal-form / finite games
([Basic.lean](Basic.lean)), Nash equilibrium and dominance ([Nash.lean](Nash.lean)),
combinatorial game trees with minimax ([Combinatorial.lean](Combinatorial.lean)),
social-choice primitives and Arrow's proved impossibility theorem ([SocialChoice.lean](SocialChoice.lean)),
Bayesian games and signaling ([Bayesian.lean](Bayesian.lean)), and regret
minimization / CFR ([Regret.lean](Regret.lean)). Each maps to a specific teaching
notebook and is self-contained.

### How it is used

- **Copy-paste** into a notebook cell (the typical pedagogical workflow);
- **Import** from an adjacent Lake project via `import GameTheory.lean_game_defs.*`; or
- **Standalone exploration** via the Lean 4 `lean4-wsl` kernel (WSL only on Windows).

For full combinatorial-game theory (`PGame`, surreals, nimbers), the track points to
Mathlib's `SetTheory.PGame` / the [`conway_cgt_lean/`](../conway_cgt_lean/) tour
rather than redefining it here.

### Where to go next

- **Buildable projects** (each vendors its own proof-tailored definitions):
  [`SocialChoice/social_choice_core_lean/`](../SocialChoice/social_choice_core_lean/) (Arrow / Sen / median voter / Voting, autonomous lake since #24183 T3),
  [`game_theory_lean/`](../game_theory_lean/) (StableMarriage + CooperativeGames absorbed: Shapley value, Core, EPIC #4365).
- **CGT tour**: [`conway_cgt_lean/`](../conway_cgt_lean/) — surreals, nimbers via
  `vihdzp/combinatorial-games`.
- **Kernel setup**: [scripts/README.md](../scripts/README.md) and
  [.claude/rules/wsl-kernels.md](../../../.claude/rules/wsl-kernels.md).
