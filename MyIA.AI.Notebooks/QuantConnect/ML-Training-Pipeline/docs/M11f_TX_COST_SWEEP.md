# M11f Transaction cost sensitivity — kelly_har_mu60 edge survives to ~50 bps, dies at 100 bps

**Date** : 2026-05-12 (Cycle 28 prep)
**Author** : ai-01 BG ML track
**Wallclock** : 100.1s (CPU, ai-01)
**Script** : `scripts/m11f_tx_cost_sweep.py`
**Coins** : BTC-USD, ETH-USD, SOL-USD, LTC-USD, XRP-USD, ADA-USD, DOT-USD (7 coins × 5 horizons = 35 combos)
**Strategy** : `kelly_har_mu60` (only — M11a/b/c dominant)
**Fees swept** : 5, 10, 20, 50, 100 bps

## Question

> À quel coût de transaction l'edge de `kelly_har_mu60` vs `buy_hold` (sign-test p≈0.001 à 10 bps M11c) disparaît-il ?

**Réponse** : edge population SURVIVE jusqu'à ~50 bps (sign-test p=0.045) puis DISPARAÎT à 100 bps (sign-test p=0.155). Aucun combo individuel à p<0.05 même à 5 bps.

## Méthodologie

- HAR forecasts deterministic (OLS) → calculés une fois par (coin, horizon), réutilisés
- Pour chaque fee level : recalcul Kelly fraction + position sizing + net return avec `fee_bps/1e4 * |Δw|`
- Per-combo Ledoit-Wolf 2008 paired Sharpe-diff p-value (Newey-West q=floor(T^¼))
- Sign-test binomial sur (Δ Sharpe > 0) — null = ½

## Fee-sensitivity curve

| fee_bps | BEATS_Δ>0 | BEATS p<0.10 | BEATS p<0.05 | Median Δ Sharpe | Sign-test p |
|---------|-----------|--------------|--------------|-----------------|-------------|
| **5** | 29/35 | 6/35 | 0/35 | +0.313 | **0.0001** |
| **10** | 27/35 | 5/35 | 0/35 | +0.299 | **0.0009** |
| **20** | 26/35 | 4/35 | 0/35 | +0.270 | **0.0030** |
| **50** | 23/35 | 2/35 | 0/35 | +0.186 | **0.0448** |
| **100** | 21/35 | 0/35 | 0/35 | +0.044 | 0.1553 |

**Break-even** :
- BEATS_p005 = 0 dès **5 bps** (signal per-combo trop faible vs SE même à coût minimal)
- Sign-test p>0.05 entre 50 et 100 bps (edge population disparaît dans cette fourchette)
- Médiane Δ Sharpe passe de +0.31 (5 bps) à +0.044 (100 bps) — décroissance ~quasi-linéaire

## Lecture économique

### Coût "réaliste" pour le panel crypto

| Plateforme | Spot | Futures perp |
|-----------|------|--------------|
| Binance VIP-0 (taker) | 10 bps | 5 bps |
| Coinbase (taker) | 60 bps | n/a |
| Kraken (taker) | 26 bps | 5 bps |
| FTX (legacy) | 7 bps | 5 bps |

→ Pour un trader retail crypto Binance/Kraken (10-26 bps), l'edge K60 vs BH SURVIT (sign-test p<0.005).
→ Pour un trader retail crypto Coinbase (60 bps), l'edge population est à la limite de signification (sign-test entre 50 et 100 bps).
→ Pour un trader retail USA forcé à des spreads plus larges (ex Robinhood crypto effective ~75 bps via spread markup), l'edge disparaît avant le statistical significance.

### À comparer aux equity baselines

- SPY ETF retail moderne : 1-3 bps round-trip via IBKR/Schwab — l'edge survie largement.
- Alt-coins illiquides (DOT, ADA) : spreads effectifs souvent > 30 bps en retail → edge limite.

## Top combos par fee-robustness

| Combo | 5 bps Δ | 100 bps Δ | Δ-decay | Verdict |
|-------|---------|-----------|---------|---------|
| LTC h=20 | +0.678 | +0.545 | -19.5% | ROBUSTE |
| ADA h=20 | +0.595 | +0.457 | -23.3% | ROBUSTE |
| BTC h=15 | +0.305 | +0.016 | -94.9% | sensible |
| BTC h=20 | +0.313 | +0.044 | -86.0% | sensible |
| SOL h=15 | +0.070 | -0.232 | -434.2% | NON ROBUSTE (Δ négatif dès 50 bps) |
| XRP h=20 | +0.744 | +0.545 | -26.7% | ROBUSTE |
| DOT h=20 | +0.867 | +0.754 | -13.0% | TRÈS ROBUSTE |

La colonne Δ-decay est la décroissance relative du Δ entre 5 et 100 bps, soit (Δ100 − Δ5) / Δ5, calculée sur les valeurs non arrondies de l'agrégat `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/results/m11f_tx_cost_sweep/results.json`. Recalculée depuis les cellules arrondies du tableau, elle s'écarte d'un dixième de point sur quatre lignes (ex. LTC h=20 : -19,6 % au lieu de -19,5 %) et de 2,8 points sur SOL h=15, dont le Δ à 5 bps n'a que deux chiffres significatifs (-431,4 % au lieu de -434,2 %).

→ Sur les 29 combos dont le Δ 5 bps est positif, la décroissance médiane du Δ entre 5 et 100 bps est la plus faible aux horizons longs (-26.7 % à h=20, -46.0 % à h=15) et la plus forte à h=1 (-89.9 %) — turnover plus faible. Ce n'est pas systématique : à h=20, SOL-USD (+0.259 → -0.140) et ETH-USD (+0.010 → -0.246) passent négatifs à 100 bps, et sur BTC-USD h=15 décroît de -94.9 %, plus que h=1 (-89.9 %).

## Conclusion / pédagogique

- **Edge K60 vs BH économiquement viable jusqu'à ~50 bps** au niveau population (sign-test p<0.05). Cohérent avec spread crypto Binance/Kraken (~10-25 bps).
- **Per-combo p<0.05 = 0/35 même à 5 bps** : confirme M11c — signal faible par combo individuel, fort en agrégat.
- **Long horizons (h=20) plus robustes** que courts horizons (h=1-5) au coût en médiane (décroissance du Δ entre 5 et 100 bps : -26.7 % à h=20 contre -61.7 % à h=5 et -89.9 % à h=1) — turnover ↓ → fee-drag ↓ ; pas une garantie par combo (SOL-USD et ETH-USD h=20 passent négatifs à 100 bps).
- **Caveat** : à 100 bps (retail US/Robinhood/Coinbase taker), l'edge population perd sa significativité.

### Narrative honnête

> "HAR-RV + Kelly sizing avec mu rolling 60d a un edge AGGREGATE significatif (sign-test p≈0.001 à 10 bps, p=0.045 à 50 bps) sur un panel crypto 35-combo. Per-combo, aucun combo n'atteint p<0.05 même à 5 bps — c'est un effet de population, pas d'un coin/horizon spécifique. Au-delà de 50 bps de coût (taker retail US), l'edge population se dissout. C'est honnête, c'est mesuré, c'est une contribution. Pas de marketing transformer."

## How to apply

- **Pour le cours** : afficher la fee-sensitivity curve. Ne pas vendre K60 comme "garanti à toute condition de coût".
- **Pour utilisation prod** : préférer h=20 (plus fee-robust) sur alt-coins downtrend (LTC, ADA, DOT).
- **Pour deeper research** : tester (a) fee-aware Kelly (ne trader que si |Δw| > seuil), (b) volatility-aware position sizing (réduire fraction quand vol forecast bouge peu) — pourrait pousser break-even au-delà de 100 bps.

## Fichiers

- Verdict (this) : `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/docs/M11f_TX_COST_SWEEP.md`
- Script : `scripts/m11f_tx_cost_sweep.py` (reuses `simulate_har_kelly` + LW2008 SE)
- Results : `results/m11f_tx_cost_sweep/results.{csv,json}` (35 combos × 5 fee levels = 175 rows)

## Cross-references

- M11a/b : K60 raw BEATS (`M11b_HAR_KELLY_LONG_HORIZONS.md`, agrégats `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/results/m11a_har_kelly_simulation/results.json` et `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/results/m11b_har_kelly_long_horizons/results.json`)
- M11c : DM test rétroactif (`M11c_DM_SIGNIFICANCE.md`) — base pour méthodo LW2008 réutilisée
- M11d : HMM regime conditioning HURTS (`M11d_HMM_REGIME_KELLY.md`)
- M11e : ensemble equal-weight DILUE (`M11e_ENSEMBLE.md`)
