# PCA-StatArbitrage

**Classe d'actifs :** Actions US (top 100 par volume en dollars)
**ID projet Cloud :** `33281920` (`1630-baseline-PCAStatArbitrage`, IBKR + aligné 2018-2025 ; `main.py` = canonique + paramétrage des dates uniquement)

## Description

Arbitrage statistique par PCA compatible QC Cloud utilisant la PCA de sklearn au lieu de numpy/scipy. Ajuste les composantes principales sur le panneau des log-prix d'un univers top 100 actions US, régresse chaque titre sur les facteurs PCA, et trade les z-scores résiduels comme signal contrarien de retour à la moyenne (long sur la queue z<-1.5, pondérations proportionnelles à la déviation du z, rotation mensuelle complète via `set_holdings(liquidate=True)`).

**Consolidé depuis PCA-StatArb** (version statsmodels, non compatible QC Cloud) et **ML-PCA-StatArb** (code identique avec commentaires supplémentaires).

## Comment exécuter

**Lean CLI :** `lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/PCA-StatArbitrage"`
**QC Cloud :** Déployé (voir ID projet Cloud ci-dessus). Le `main.py` commité ici est la copie canonique avec `set_brokerage_model(IBKR, MARGIN)` (frais réels) ; les dates 2015-2024 codées en dur sont celles par défaut de l'auteur.

## Métriques de backtest

| Métrique | Valeur | Fenêtre / frais |
|----------|--------|-----------------|
| Méthode | sklearn PCA + OLS résiduel mean-reversion | — |
| Rééquilibrage | Mensuel (rotation complète, `set_holdings liquidate=True`) | — |
| Univers | Top 100 actions US par volume en dollars | — |
| Sharpe | **0.205** | 2018-2025, IBKR frais réels (#1630-aligné) |
| CAGR | 6.76 % | 2018-2025, IBKR |
| MaxDD | 31.8 % | 2018-2025, IBKR |
| PSR | 1.4 % (niveau bruit) | 2018-2025, IBKR |
| Sharpe (précédent) | 0.399 | 2015-2024, IBKR (fenêtre auteur) |
| Sharpe (contrôle sans frais) | 0.205 (byte-identical) | 2018-2025, sans brokerage |

**Caveat #1630 (vérifié 2026-06-23).** Le 0.40 du catalogue ne survit pas à l'alignement #1630 : 0.399 -> **0.205** (-49 %, PSR 1.4 % = bruit). Deux constats : **(a) la chute est un effet de FENÊTRE, pas de frais** — le 0.399 du README était déjà un chiffre IBKR, donc la dégradation vient de la montée en momentum Mag7 2024-25 de la fenêtre alignée, structurellement hostile à la mean-reversion PCA contrarienne (les noms résiduels oversold continuent de tomber, les gagnants continuent de gagner) ; **(b) la stratégie est IMMUNE aux frais** — un clone sans brokerage codé en dur de la logique identique (backtest `63fce57d`) retourne un 0.205 byte-identical, donc retirer le brokerage ne change rien à 3 décimales près. Ceci réfute la prédiction pré-run « rotation mensuelle complète => vulnérable aux frais » et étend la classe regime-3 near-immune du discriminateur #1630 (l'homogénéité des frais du panier actions US domine sur le turnover par événement ; cf EMA-Cross-Stocks IBKR 0.991 = no-brokerage 0.991). Analyse complète : `docs/qc/qc-comparative-backtests.md` finding #40 (See #1630).

## Variantes de recherche (issue #31791)

Le calcul des résidus, les extracteurs et l'allocation vivent dans `residuals.py`, importé par `main.py`. Ces variantes reprennent, en version réduite, les éléments du papier de Guijarro-Ordonez, Pelger et Zanotti, *Deep Learning Statistical Arbitrage* (arXiv:2106.04028). Avec les valeurs par défaut, l'algorithme passe les mêmes ordres que la version d'origine : les tests le vérifient, et le backtest par défaut redonne à chaque tranche 2 973 ordres et un Sharpe de 0,201.

| Paramètre QC | Valeurs | Rôle |
|---|---|---|
| `extractor` | `zscore` (défaut), `fourier` | z-score d'origine, ou filtre de Fourier du papier |
| `fourier_window`, `fourier_keep` | 30, 3 | fenêtre du filtre et nombre de basses fréquences gardées |
| `signal_input` | `residuals` (défaut), `raw` | résidus d'ACP, ou log-prix bruts centrés (contraste du papier) |
| `permute_seed` | −1 (défaut, inactif), entier ≥ 0 | témoin négatif : ordre temporel de la fenêtre mélangé |
| `allocation` | `long` (défaut), `long_short`, `beta_neutral` | long seul ; neutre en dollars (jambes de 0,5) ; bêta face au panier équipondéré de l'univers annulé |

Backtests 2015-2024 (projet QC 40940629, compte IB sur marge, capital fictif de backtest, frais du courtier comptés) :

| Variante | Sharpe | CAGR | MaxDD |
|---|---|---|---|
| Long seul, z-score sur résidus (défaut) | 0,201 | 5,4 % | 31,9 % |
| Témoin permuté du défaut (5 graines) | moyenne 0,129, écart-type 0,146 | — | — |
| `long_short` | 0,190 | 5,1 % | 34,6 % |
| `beta_neutral` | 0,006 | 1,9 % | 29,3 % |
| `beta_neutral` + Fourier | −0,074 | 1,2 % | 30,5 % |
| `beta_neutral` + log-prix bruts | −0,017 | 1,4 % | 49,5 % |
| `beta_neutral` + Fourier sur log-prix bruts | 0,684 | 15,5 % | 23,3 % |
| Témoin permuté de `beta_neutral` (5 graines) | moyenne −0,266, écart-type 0,217 | — | — |
| Témoin permuté de Fourier sur bruts (5 graines) | moyenne −0,405, écart-type 0,176 | — | — |

**Lecture.** Une fois le bêta neutralisé, le z-score sur résidus tombe à un Sharpe de 0,006 : le 0,201 du long seul tenait donc pour l'essentiel à l'exposition au marché. La neutralité en dollars seule laisse le Sharpe presque inchangé (0,190). Une seule variante se détache : le filtre de Fourier sur log-prix bruts, à 0,684, qui était déjà la meilleure en long seul (0,377). Ce n'est pas encore un résultat : elle est retenue après coup parmi quatre configurations, sur une seule fenêtre, sans validation hors échantillon. Les témoins permutés des modes neutres sont négatifs (9 runs sur 10) au lieu de rester près de zéro ; tant que la cause n'est pas établie, une variante se juge contre zéro, pas contre son témoin.

## Fichiers

- `main.py` — Stratégie (sklearn PCA + OLS mean-reversion, consolidé depuis PCA-StatArb + ML-PCA-StatArb, brokerage IBKR).
- `residuals.py` — Résidus d'ACP, extracteurs (z-score, Fourier), contrôles (log-prix bruts, permutation) et allocation (long, neutre en dollars, neutre en bêta) ; numpy, pandas et scikit-learn, importable hors LEAN (issue #31791).
- `tests/` — Tests pytest de `residuals.py` (58 tests) : `python -m pytest MyIA.AI.Notebooks/QuantConnect/projects/PCA-StatArbitrage/tests` depuis la racine du dépôt.

## Références

- Avellaneda, M. & Lee, J.-H. (2010), *Statistical Arbitrage in the US Equities Market*. (Framework de mean-reversion résiduelle PCA.)
