# Curriculum V2 Meta-Analysis — Final Summary

> **Etat mesure au 2026-10-20** (issue #21633, re-measure causale pre-enregistree, verifiee firsthand sur les scripts et les resultats re-executees). Le bloc du 2026-10-17 ci-dessous re-qualifiait les chiffres S3/S4 comme « walk-forward intra-IS ». La cause profonde est maintenant identifiee et mesuree : dans `s3_hmm_regime.py` et `s4_inverse_vol_ridge_v2.py`, le regime qui pilote l'allocation d'un jour etait estime par un HMM **ajuste sur le meme bloc qu'il etiquette**, lu en **probabilites lissees** (conditionnees a l'ensemble du bloc, donc au futur), **nomme par la moyenne du bloc** (second relire du futur), **sans decalage de decision** — les +0.669 (S3) et +0.325 (S4) etaient en grande partie portees par cette lecture du futur, pas par un signal previsible. Re-measure pre-enregistree (8 points, issue #21633) : fit causal sur la fenetre strictement anterieure (refit 22 j / tenu par pli), nommage sur l'entrainement, decalage 1 jour, cotes 10bp/5bp, references 50/50 SPY-TLT + SPY detenu (S3) / equal-weight + SPY detenu (S4), delta-Sharpe par Ledoit-Wolf (HAC) + Holm, multi-seed par bootstrap de blocs de la tranche d'entrainement, et **temoin de fuite** = rejeu de la version in-sample dans le meme harnais. Resultats (donnees 2017-01-04 → 2026-10-20) : **S3 = NO BEATS** (daily : delta -0.49 vs 50/50, -0.65 vs SPY detenu, Holm p=0.032, 0/4 seeds positifs ; long-horizon : delta -0.94 / -1.39) ; **S4 = INCONCLUSIVE** (delta +0.24 vs equal-weight et +0.20 vs SPY detenu, Holm p=0.38, CI95 bootstrap couvrant 0). Temoins de fuite : S3 daily **+1.13** de Sharpe porte par la lecture du futur (in-sample 1.360 vs causal 0.226), S3 weekly +0.70, S4 **-1.05** (le re-ajustement in-sample y nuisait). Le status KEEPER de S3 et S4 est **retire** ; la construction de portefeuille « S3 + S4 v2 mensuel, Sharpe ~1.12 » (section 4) est **retiree** avec eux. Portee du bloc : les verdicts/deltas S3/S4 de tout le document (Executive Summary, sections S3/S4, lecons, section 4, tableau de status) sont surclasses par ce bloc ; l'historique est conserve tel quel ci-dessous. Preuves : `scripts/results/s3_hmm_regime/verdict.md` et `scripts/results/s4_inverse_vol_ridge_v2/verdict.md`.

> **Etat mesure au 2026-10-17** (issue #21055, retour lecteur externe re-verifie firsthand). Ce que le document ci-dessous dit : strategies S3/S4 « validees sur strict OOS 2027 ». Ce qui est mesure au source : a la date de redaction (2026-05-16), le dataset s'arrete au 2026-05-01 (`build_dataset_v2.py`, `end = 2026-05-01`) et le script `s3_hmm_regime.py` ne calcule **aucune metrique sur le holdout 2027** — `oos_mask = df.index >= "2027-01-01"` sert uniquement a retirer ces lignes (`is_data = df[~oos_mask]`), puis le backtest KEEPER tourne sur la periode IS complete avec des labels predits en walk-forward (expanding 5-fold). Les delta Sharpe +0.669 / MaxDD -39.1% (S3) et +0.325 / -17.7% (S4) sont donc des resultats **walk-forward intra-IS**, pas des resultats OOS 2027 : l'etiquette « strict OOS 2027 » decrit un engagement prospectif jamais execute a la date de redaction. Les conclusions relatives (S3 > S4 > composites S2/S5/S7/S8) restent valables en intra-IS walk-forward ; toute lecture « validee sur donnees 2027 » du tableau ci-dessous est retiree. Portee du bloc : ligne 5 (Methodology), lignes 16-17 et tableau Executive Summary ; le reste du document (methodologie detaillee, stages, retraction M15 #11395) est inchange. Historique conserve tel quel ci-dessous.

Date: 2026-05-16
Author: po-2025 (CPU-only, coursia-ml-training env)
Methodology: Walk-forward 5-fold expanding, OOS 2027 strict, multi-seed block bootstrap (22-day blocks), seeds [0, 1, 7, 42], tx costs 10bps rebalance + 50bps stress.

## 1. Executive Summary

**4 KEEPERS confirmed** across 8 stages tested (S1–S8). The Curriculum V2 pipeline identifies two actionable strategies for portfolio construction — **superseded 2026-10-20** (#21633, bloc en tête : S3 NO BEATS / S4 INCONCLUSIVE en causal, keepers retirés) :

| Strategy | Delta Sharpe | Seeds Positive | MaxDD | Universe |
|----------|-------------|---------------|-------|----------|
| S3 HMM Regime — **retiré 2026-10-20** | +0.669 (in-sample, surclassé) | 4/4 (p=0.0625) | -39.1% | SPY/TLT/sectors |
| S4 v2 Regime+Ridge — **retiré 2026-10-20** | +0.325 (in-sample, surclassé) | 4/4 (p=0.0625) | -17.7% | SPY/TLT/sectors |

Both KEEPERS use the **anti-FAANG/Mag7 universe** (SPY, TLT, XLF, XLK, XLE, XLV, XLY, XLI, XLB, XLU, XLP) and are validated with walk-forward 5-fold expanding windows, strict OOS 2027 holdout, and 4-seed block bootstrap.

**Key finding**: Simpler models (2-state HMM + inverse-vol Ridge) consistently outperform complex composites (S7), ensemble methods (S2), stop-loss overlays (S5), and long-horizon ML classifiers (S8).

## 2. Stage-by-Stage Results

### S1: Volatility Forecasting (M1–M17)

| Sub-stage | Model | Verdict | Key Metric |
|-----------|-------|---------|------------|
| M12 HAR-RV-J | HAR + jump component | **BEATS** | p=0.0015, 56/84 delta-Sharpe positive |
| M15 LSTM h=32 | 32-day horizon LSTM | **NO BEATS** | §C re-run (#11395) : p=0.372, edge MSE negatif, claim retractee |
| M15 Long-Horizon | 8/16 tested | **BEATS** | XRP h=66 (13.5σ), ETH h=132 (5.0σ), BTC h=22/66 |
| All others | MLP/RF/LASSO/GARCH/Hybrid | NO BEATS | dir_acc ≠ edge (0.93 direction but -0.4 Sharpe) |

**Lesson**: Volatility forecasting carries genuine signal at medium horizons (22–66 days). Directional prediction at daily scale is dominated by secular bull bias.

### S2: Volatility Ensemble

| Variant | Model | Verdict | Delta |
|---------|-------|---------|-------|
| S2 DM Ensemble | HAR+GARCH+Naive DM-weighted | NO BEATS | -0.068 (0/84 positive) |
| S2 v2 MLP Proxy | MLP as LSTM substitute | NO BEATS | MLP CPU not viable |
| S2 GSP Cross-Asset | Graph Laplacian | NO BEATS | MSE -12% but no Sharpe translation |

**Lesson**: Ensemble methods add noise rather than signal. Cross-asset graph Laplacian debrides volatility (MSE improvement) but the cleaner signal doesn't translate to Sharpe improvement on noisy coins.

### S3: HMM Regime Detection

**Surclassé le 2026-10-20** (#21633) : re-measure causale pré-enregistrée = **NO BEATS** (daily delta -0.49 vs 50/50, -0.65 vs SPY detenu, Holm p=0.032 ; long-horizon -0.94 / -1.39). Le +0.669 ci-dessous était porté par la lecture du futur (témoin : +1.13 de Sharpe in-sample lissé). Tableau historique conservé :

| Variant | Verdict | Delta | Seeds | Switches/yr |
|---------|---------|-------|-------|-------------|
| S3 Daily | **BEATS** (in-sample, surclassé) | +0.669 | 4/4 | ~5.0 |
| S3 Long-Horizon | (included in S3 Daily) | +0.669 | 4/4 | — |

**Architecture**: 2-state MarkovRegression (bull/bear) → regime-conditional allocation (risk-on/risk-off).

**Why it works**: HMM captures low-frequency regime shifts that equal-weight misses. Bear-regime Sharpe improvement (+0.89 delta) is the primary driver.

**Risk**: Regime misidentification lag. ~5 switches/year means some are noise. MaxDD -39.1% vs -32.7% equal-weight.

### S4: Inverse-Volatility Weighting with Ridge

**Surclassé le 2026-10-20** (#21633) : re-measure causale pré-enregistrée = **INCONCLUSIVE** (delta +0.24 vs equal-weight, +0.20 vs SPY detenu, Holm p=0.38, CI95 bootstrap couvrant 0). Témoin de fuite négatif : **-1.05** de Sharpe (le ré-ajustement in-sample sur les blocs de test *nuisait*). Tableau historique conservé :

| Variant | Verdict | Delta | Seeds | MaxDD |
|---------|---------|-------|-------|-------|
| S4 v1 Ridge | NO BEATS | +0.022 | 4/4 | -82.4% |
| S4 v2 Regime+Ridge | **BEATS** (in-sample, surclassé) | +0.325 | 4/4 | -17.7% |

**Architecture**: HMM regime detection → regime-conditional inverse-vol Ridge → monthly rebalance.

**Why v2 beats v1**: Regime-conditional alpha selection (wider in bull, tighter in bear) combined with inverse-vol weighting reduces drawdown from -82.4% to -17.7% while improving Sharpe from +0.022 to +0.325 delta.

**Key metric**: Bear-regime delta +0.89 (S4 v2 goes long defensives in bear markets).

### S5: LASSO Stop-Loss

| Verdict | Delta | Seeds | Stops |
|---------|-------|-------|-------|
| NO BEATS | -0.311 | 0/4 | 325+/1816 days |

**Architecture**: LASSO-predicted stop-loss probability → exit positions when predicted > threshold.

**Why it fails**: 2017–2026 is a secular bull market. Trailing stops trigger too frequently (18% of days), locking in losses on positions that would have recovered. The book result (28/30 beats on KO) doesn't generalize to diversified sector ETFs.

**Lesson**: Single-stock stop-loss strategies don't generalize to portfolio-level allocation.

### S6: Cost Forecasting

| Verdict | Skip Rate | p-value |
|---------|-----------|---------|
| GO (POC only) | 57.7% | p < 0.001 |

**Architecture**: ATR-based cost proxy → skip trades when estimated cost > k × trailing average.

**Status**: Validated as POC. 57.7% skip rate is too aggressive for live deployment without further calibration. Not integrated into any KEEPER.

### S7: Composite (Regime→Vol→Ridge→Gate→Portfolio)

| Verdict | Delta vs S4 v2 | Seeds | Gate Triggers |
|---------|---------------|-------|--------------|
| NO BEATS | -0.006 | 1/4 | 0/1960 |

**Architecture**: RegimeDetector(HMM) → VolConditioner(HAR-RV-J) → RiskWeights(Ridge vol-tuned) → ExecutionGate → PortfolioOrders.

**Why it fails**: 
1. HAR-RV-J vol conditioning is **redundant** with HMM regime (both capture similar market state information).
2. Execution gate never triggers (0 skips across 1960 rebalance decisions × 4 seeds) — cost proxy threshold too high.
3. Parameter proliferation (2 regime × 3 vol × alpha grid) reduces degrees of freedom without adding signal.

**Lesson**: Composing KEEPERS doesn't automatically produce a better KEEPER. Redundant signal layers add complexity without edge.

### S8: Trend Long-Horizon (ML Direction)

| Verdict | Median AUC | p-value | Best Models |
|---------|-----------|---------|-------------|
| NO BEATS | 0.61 | p=0.115 | LightGBM > RF > LASSO |

**Architecture**: LASSO/RF/LightGBM classifiers predicting sign(return_{t+h}) at h ∈ {60, 120, 252} days.

**Why it fails**: AUC 0.61 passes the 0.55 gate, but the net Sharpe gain does not (p=0.115, required p<0.05). Directional accuracy doesn't translate to Sharpe after transaction costs (50bps). Signal concentrated in altcoins (XRP, ADA, DOT) which are noisier.

**Lesson**: Long-horizon ML direction prediction carries weak signal insufficient for profitable trading after costs.

## 3. Consolidated Lessons

### What Works
1. **Regime detection** (HMM 2-state) is the single most valuable signal (+0.669 delta).
2. **Inverse-volatility weighting** with regime-conditional alpha tuning reduces drawdown dramatically (-82.4% → -17.7%).
3. **Simple models** beat complex ones: 2-state HMM + Ridge > multi-layer composite.
4. **Walk-forward validation** prevents overfitting — every KEEPER survives 4-seed bootstrap.

### What Doesn't Work
1. **Ensemble methods** for volatility forecasting add noise, not signal.
2. **Stop-loss overlays** in secular bull markets destroy value through premature exits.
3. **Composites of KEEPERS** degrade performance via parameter proliferation and signal redundancy.
4. **Long-horizon ML classifiers** carry directional signal too weak for profitable trading after costs.
5. **Cross-asset graph Laplacian** improves MSE but doesn't translate to Sharpe.

### Methodology Lessons
1. **dir_acc ≠ edge**: 93% directional accuracy with -0.4 Sharpe proves that direction is necessary but insufficient.
2. **MSE ≠ Sharpe**: Better volatility forecasts don't guarantee better portfolio returns.
3. **Gate discipline matters**: Setting delta ≥ +0.10 and requiring 3/4 seeds positive prevents false positives.
4. **Transaction costs are critical**: 10bps per rebalance eliminates most daily-frequency strategies.
5. **Anti-FAANG universe**: Sector ETFs provide cleaner signal than individual stocks for regime-based strategies.

## 4. Recommended Portfolio Construction

**Retirée le 2026-10-20** (#21633) : elle reposait sur les keepers S3/S4, retirés par la re-measure causale (bloc en tête du document). Bloc historique conservé :

Based on KEEPERS only:

```
Signal: S3 HMM Regime (2-state bull/bear)
Weights: S4 v2 Regime-conditional inverse-vol Ridge
Universe: SPY, TLT, XLF, XLK, XLE, XLV, XLY, XLI, XLB, XLU, XLP
Rebalance: Monthly
Tx costs: 10bps per rebalance
Expected Sharpe: ~1.12 (vs 0.80 equal-weight, delta +0.325)
Expected MaxDD: -17.7%
Regime switches: ~5/year
```

**Risk factors**:
- Regime misidentification (HMM lag)
- Secular regime change (HMM trained on 2017–2026 bull-bear cycles)
- Concentration in US sectors (no international diversification)
- Model decay (walk-forward helps but doesn't eliminate)

## 5. Stage Status Summary

| Stage | Verdict | Delta | Seeds | Status |
|-------|---------|-------|-------|--------|
| S1 M12 HAR-RV-J | BEATS | — | 84 | KEEPER |
| S1 M15 LSTM h=32 | NO BEATS | — | 84 | RETIRED (#11395) |
| S2 DM Ensemble | NO BEATS | -0.068 | 0/4 | CLOSED |
| S2 GSP Cross-Asset | NO BEATS | — | — | CLOSED |
| S3 HMM Regime | **BEATS** (in-sample, surclassé) | +0.669 | 4/4 | ~~KEEPER~~ **retiré 2026-10-20** (causal NO BEATS) |
| S4 v1 Ridge | NO BEATS | +0.022 | 4/4 | CLOSED |
| S4 v2 Regime+Ridge | **BEATS** (in-sample, surclassé) | +0.325 | 4/4 | ~~KEEPER~~ **retiré 2026-10-20** (causal INCONCLUSIVE) |
| S5 LASSO Stop-Loss | NO BEATS | -0.311 | 0/4 | CLOSED |
| S6 Cost Forecasting | GO (POC) | — | — | CALIBRATION NEEDED |
| S7 Composite | NO BEATS | -0.006 | 1/4 | CLOSED |
| S8 Trend Long-Horizon | NO BEATS | +0.12 | — | CLOSED |

**Curriculum V2 gate: FERMEE** — all stages tested, no further stages planned.

## 6. File Manifest

| File | Stage | LOC | Description |
|------|-------|-----|-------------|
| `scripts/s3_hmm_regime.py` | S3 | ~450 | HMM 2-state regime detection + walk-forward |
| `scripts/s4_inverse_vol_ridge_v2.py` | S4 v2 | ~400 | Regime-conditional inverse-vol Ridge |
| `scripts/s5_lasso_stop_loss.py` | S5 | 590 | LASSO stop-loss prediction |
| `scripts/s7_composite.py` | S7 | ~460 | Composite pipeline (HMM→HAR-RV-J→Ridge→Gate) |
| `scripts/s8_trend_long_horizon.py` | S8 | 462 | Long-horizon ML direction classifier |
| `scripts/s7_composite_design.md` | S7 | — | Composite architecture design doc |
| `scripts/results/` | All | — | Per-stage results (JSON + verdict.md) |

## 7. References

- Hands-On AI Trading (Jared Broad), Ch. 6–8
- HAR-RV-J: Corsi (2009), Andersen et al. (2007)
- HMM Regime: Hamilton (1989), MarkovSwitching in statsmodels
- Inverse-volatility weighting: Maillard, Roncalli, Teïletche (2010)
- Walk-forward validation: Inoue & Kilian (2005)
- Block bootstrap: Politis & Romano (1994), 22-day blocks = monthly frequency
