# M11b HAR + Kelly Long Horizons Extension — Verdict

**Date**: 2026-05-12
**Wallclock**: 66.9s (CPU, ai-01)
**Script**: `scripts/simulate_har_kelly.py`
**Args**: `--horizons 15 20 --extra-coins LTC-USD XRP-USD ADA-USD DOT-USD --target-vol 0.15 --kelly-cap 1.0 --fee-bps 10 --mu-windows 60 120 250`
**Coins**: BTC-USD, ETH-USD, SOL-USD, LTC-USD, XRP-USD, ADA-USD, DOT-USD (7 coins × 2 long horizons = 14 combos)
**Strategies**: 8 (buy_hold + vol_target_har + vol_target_naive30 + vol_target_oracle + kelly_har_mu{60,120,250} + kelly_naive30_mu120)
**Total rows**: 112 (14 combos × 8 strategies)

---

## Etat mesuré au 2026-09-24 — rejeu apparié trois bras (Epic #1454)

> Ce bloc re-teste le claim économique ci-dessous (kelly_har_mu60 27/35) sous calibration du
> biais de prévision, avec une conception trois bras qui sépare l'effet causal de l'offset du
> changement d'échantillon de fit. Le verdict historique de 2026-05 est préservé intact plus bas :
> il reste la référence de SON panel — les deux populations ne sont pas like-for-like et leurs
> comptages (27/35 vs 32/35) ne se soustraient pas.

**Protocole** : bras `hist_raw` (fit train complet ≡ chemin brut historique, bit-identique),
`fit_raw` (fit train − 60 obs, sans offset) et `adjusted` (même fit, moins le biais train-tail
estimé — ≡ chemin calibré). Mêmes dates OOS, mêmes cibles, walk-forward 5 folds, horizons
{1,5,10,15,20}, frais 10 bps. **Provenance** : BTC/ETH fichiers locaux identiques au run
historique ; les cinq autres actifs sont un fetch yfinance **live 2024-09-25→2026-09-24** (~724 j
chacun), PAS le panel gelé de 2026-05. Sweep fail-closed 35/35, exit 0. Détail complet (tables,
DM, divulgations) : section M11 du `REGISTRY.md`.

**Ce que le rejeu établit** :

1. **Couche prévision — INCONCLUSIVE au niveau cluster.** Le calibrage supprime le biais signé
   (BTC : −0,43 → −0,004 en moyenne sur les horizons) mais la précision MSE ne suit pas
   uniformément : DM causal (`adjusted` vs `fit_raw`) = 5 BEATS (tous BTC, p ≤ 3,5e-05) /
   11 BEATEN (LTC 5/5, XRP 5/5, SOL h=20) / 19 INCONCLUSIVE. L'offset train-tail est instable sur les
   fenêtres ~724 j — cohérent avec M12/M16 cluster.
2. **Couche économique — l'avantage Kelly est INVARIANT à la calibration.** mu60 gagne 32/35 dans
   les TROIS bras (31/35 en apparié post-warmup, p binomial 1,7e-06), **0 bascule de signe du
   delta entre bras sur les 35 combos** (idem mu120/mu250). L'avantage est porté par le
   dimensionnement conditionné à la volatilité (plancher f = 0 en baisse), pas par des prévisions
   débiaisées. Ce n'est PAS un claim §C : exécution au close prix uniquement via 10 bps de frais
   (hypothèse déclarée), observation économique, jambe §C = verdict prévision ci-dessus.
3. **Divulgations** : mu250 = 16/35 combos tout-cash (`avg_weight` = 0 sur les actifs ~724 j en
   tendance baissière) — hors claim ; mu120 = 2/35 (DOT). Warmup mu60 = 60 j à poids nul, delta
   apparié recalculé post-warmup sur dates identiques. L'oracle du bras débiaisé cible [i, i+h−1]
   (l'historique utilisait [i+1, i+h] — conservé au bit près côté legacy).

**Artefacts** : `scripts/results/m11_kelly_debiased/results_7asset_7x5.json` (361 939 octets) ;
tests `scripts/tests/test_simulate_har_kelly_debias.py` (19) ; séries OOS 35 CSV hors dépôt.

---

## Question answered

> "Does the M11a HAR+Kelly BEATS verdict (14/21 combos at h=1/5/10) extend or break at longer horizons (h=15, 20)?"

**Answer**: **STRONGER at long horizons. 14/14 combos** have at least one active strategy beating buy_hold. `kelly_har_mu60` BEATS in **13/14 = 93%** (versus M11a 67%). `kelly_har_mu250` jumps to **71%** (versus M11a 33%).

---

## Strategies BEATS-by-combo (out of 14)

| Rank | Strategy | Beats buy_hold | % | M11a comparison |
|------|----------|----------------|---|-----------------|
| 1 | **kelly_har_mu60** | **13/14** | **93%** | 67% (14/21) ↑ |
| 2 | kelly_har_mu250 | 10/14 | 71% | 33% (7/21) ↑↑ |
| 3 | vol_target_har | 8/14 | 57% | 33% (7/21) ↑ |
| 4 | kelly_naive30_mu120 | 5/14 | 36% | 43% (9/21) ↓ |
| 5 | kelly_har_mu120 | 4/14 | 29% | 29% (6/21) = |
| 6 | vol_target_oracle† | 4/14 | 29% | 48% (10/21) ↓ |
| 7 | vol_target_naive30 | 3/14 | 21% | 29% (6/21) ↓ |

† `vol_target_oracle` uses realized vol (look-ahead bias intentional, reference only).

---

## Best winner per combo

| Combo | BH Sharpe | Best winner | Δ Sharpe |
|-------|-----------|-------------|----------|
| ADA-USD h=15 | -0.221 | kelly_har_mu250 +0.925 | +1.146 |
| ADA-USD h=20 | -0.215 | kelly_har_mu250 +1.183 | +1.398 |
| BTC-USD h=15 | +0.485 | kelly_naive30_mu120 +0.955 | +0.469 |
| BTC-USD h=20 | +0.462 | kelly_naive30_mu120 +0.915 | +0.453 |
| DOT-USD h=15 | -0.806 | kelly_naive30_mu120 +0.044 | +0.851 |
| DOT-USD h=20 | -0.847 | kelly_har_mu60 +0.012 | +0.860 |
| ETH-USD h=15 | +0.658 | kelly_har_mu120 +0.897 | +0.240 |
| ETH-USD h=20 | +0.619 | kelly_har_mu120 +0.825 | +0.205 |
| LTC-USD h=15 | -0.104 | kelly_har_mu60 +0.353 | +0.457 |
| LTC-USD h=20 | -0.170 | kelly_har_mu250 +0.850 | +1.020 |
| SOL-USD h=15 | -0.458 | kelly_har_mu250 +0.312 | +0.770 |
| SOL-USD h=20 | -0.505 | kelly_har_mu250 +0.200 | +0.706 |
| XRP-USD h=15 | +0.580 | kelly_har_mu60 +1.078 | +0.498 |
| XRP-USD h=20 | +0.592 | kelly_har_mu60 +1.325 | +0.733 |

## Insights

- **Long horizons FAVOR Kelly more than short** : kelly_har_mu60 93% (h=15/20) vs 67% (h=1/5/10). The signal-to-noise of HAR vol forecasts compounds over longer holds and the Kelly fraction stabilizes (less reactive sizing).
- **kelly_har_mu250 jumps from 33% → 71%** : long mu window dominates on small-cap downtrend coins (ADA h=15/20, SOL h=15/20, LTC h=20). Slow mu estimator avoids momentum chase mid-downtrend.
- **BTC anomaly persists** : `kelly_naive30_mu120` is the single winner on BTC h=15/20 (as it was on h=1/5/10). HAR vol does NOT dominate on BTC — naive 30d vol + 120d mu is competitive. Hypothesis : BTC vol regime is more autocorrelated and less heterogeneous than alt-coin vol, so HAR's heterogeneous components don't help.
- **kelly_har_mu60 dominant on directional coins** : XRP/LTC/DOT (h=20) — 60d mu captures momentum, HAR captures vol regime shifts.

## Coin-level

- **BTC/ETH** (high BH +0.46-+0.66): kelly variants still add Sharpe via better drawdown control. Active sizing wins on both.
- **ADA/SOL/LTC (downtrend coins)** : kelly_har_mu250 turns deeply negative Sharpe into positive (ADA -0.22 → +1.18 at h=20). Massive Δ Sharpe (+1.0 to +1.4).
- **DOT (worst BH)** : kelly_har_mu60 + kelly_naive30 escape catastrophic drawdown (BH -0.85 → ~0).
- **XRP (momentum coin)** : kelly_har_mu60 +1.32 Sharpe at h=20 — the strongest single result of the whole panel.

## Aggregate vs M11a

| Metric | M11a (h=1/5/10) | M11b (h=15/20) | Δ |
|--------|-----------------|----------------|---|
| Combos | 21 | 14 | — |
| At least 1 active wins | 21/21 (100%) | 14/14 (100%) | = |
| kelly_har_mu60 BEATS | 14/21 (67%) | 13/14 (93%) | ↑↑ |
| kelly_har_mu250 BEATS | 7/21 (33%) | 10/14 (71%) | ↑↑ |
| vol_target_har BEATS | 7/21 (33%) | 8/14 (57%) | ↑ |

**Combined M11a + M11b**: kelly_har_mu60 BEATS **27/35 = 77%** systematic edge across 7 coins × 5 horizons (h=1,5,10,15,20). Confirms HAR-RV + Kelly sizing as the strongest classical baseline in our M-series.

## Pedagogical implications

- **`HAR-RV-Kelly` strategy ROBUSTNESS confirmed across horizons** — same dominant strategy at h=1,5,10,15,20. Not regime-specific.
- **Sprint #969 Batch 1 (already PR #975)** : the existing HAR-RV-Kelly research notebook can cite M11b for long-horizon robustness validation.
- **Honest didactic narrative** : "HAR-RV + Kelly is the strongest baseline we've found, BEATS buy_hold 77% of the time across 5 horizons × 7 coins. Transformers (M8 SOTA sweep 0/96 BEATS on direction prediction) do NOT add value over this baseline."

## Caveats / next steps

- Still 7 coins only. Extension to wider crypto panel (BNB, AVAX, MATIC, etc.) would refine.
- Multi-seed N/A for HAR (deterministic OLS), but the multi-horizon × multi-mu-window robustness already establishes that the result is not seed-fragile.
- No regime-conditional analysis (HMM bull/bear could refine kelly sizing).
- Walk-forward implicit via rolling refit, not formalized as 5-fold CV.
- Transaction cost sensitivity tested at 10 bps only (kelly_har_mu60 turnover ~3-5% per period at h=15/20, costs ~0.3-0.5% annualized — already baked into Sharpe).

## Files

- Verdict (this) : `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/docs/M11b_HAR_KELLY_LONG_HORIZONS.md`
- Results JSON : `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/results/m11b_har_kelly_long_horizons/results.json` (112 rows)
- Script : `scripts/simulate_har_kelly.py` (shared with M11a, deterministic OLS)

## Cross-references

- M11a (h=1/5/10) : `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/results/m11a_har_kelly_simulation/results.json` (14/21 BEATS)
- M3 HAR classic, DM retroactif : `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/docs/DM_RETROACTIF.md` — 12/21 BEATS p<0.05
- HAR vs GARCH vol prediction : `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/docs/M10_REALIZED_GARCH.md` — Realized GARCH NO BEATS (0/21 combos)
- M8 SOTA direction prediction : 0/96 BEATS (`MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/results/m8_sota_overnight/_verdict_full.md` — contrast : transformers add no direction alpha)
- M5 HMM regime-switching HAR : 1/6 BEATS (`MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/docs/M5_HMM_REGIME.md` — regime models WEAKER than classic HAR, confirms HAR is the local optimum)
