# Vol-Ensemble-Conservative

**Classe d'actifs :** Multi-actifs (Actions, Obligations, Matières premières)

**Cloud project ID :** `33248352` (voir `config.json`, local-id : `209093652`)

## Description

Ensemble conservateur de prévision de volatilité combinant les modèles GARCH(1,1) et HAR-RV sur six actifs (SPY, EFA, EEM, TLT, GLD, DBC). Utilise le maximum des deux prévisions de volatilité (approche conservatrice). Chaque titre reçoit un poids de 8 % divisé par sa volatilité annuelle prévue, plafonné à 25 % : la cible de 8 % porte sur chaque titre, pas sur le portefeuille. Applique un filtre de régime SMA200 avec réduction de position de 50 % en marché baissier, et une SMA50 pour la direction des trades. Rebalance hebdomadaire. La plus conservatrice des trois stratégies de volatilité.

En pratique, le plafond de 25 % fixe environ neuf poids sur dix, et jusqu'au 2026-12-25 la prévision HAR n'entrait jamais dans le maximum. La section [Ce que la prévision décide](#ce-que-la-prévision-décide-34669) donne la correction, activée par défaut, et les bras témoins. Les mesures plus anciennes de cette page se rejouent avec `variance=legacy`.

## Comment exécuter

### Lean CLI
```bash
lean backtest --algorithm Vol-Ensemble-Conservative/main.py
```

### QC Cloud
Ouvrir le projet cloud (project-id : `33248352`), compiler et lancer un backtest.

## Métriques de backtest

| Méthode | Rebalance | Paramètres clés |
|---------|-----------|-----------------|
| Ensemble GARCH+HAR (max conservateur) | Hebdomadaire | Vol target 8 %, régime SMA200 (-50 % baissier), direction SMA50, fenêtre 500 jours |

### Baseline alignée (2018-2025)

Exécution dorsale standardisée #1630 (projet QC Cloud `33248352`, backtest `db77ae49`).

| Métrique | Valeur |
|----------|--------|
| Sharpe Ratio | 0.265 |
| CAGR | 6.142 % |
| Max Drawdown | 10.40 % |
| Probabilistic Sharpe Ratio | 13.6 % |
| Dates négociables | 1761 |

Interprétation : MaxDD 10.40 % = baseline dorsale la plus serrée à ce jour (bat Vol-GARCH-Target 10.80 %, GlobalMacro-Regime 22.8 %, HAR-RV-J-Kelly 37.1 %). Sharpe positif 0.265 mais inférieur au GARCH seul Vol-GARCH-Target (0.325) : les deux stratégies diffèrent par la cible par titre (8 % contre 10 %), le plafond (25 % contre 30 %), la direction (SMA50 contre SMA200) et le régime SMA200 (-50 % baissier). Cette mesure ne dit rien de l'apport de HAR : la prévision HAR était si basse qu'elle ne dépassait jamais celle de GARCH, et l'« ensemble » était GARCH seul (#34669, plus bas). Promue Tier 4 -> 2 (Historique). totalOrders = 0 = artefact d'extraction du wrapper (un CAGR de 6.14 % suppose des ordres exécutés).

## Mesure contre des références détenues (#26322)

`main.py` est mesuré contre deux références détenues — SPY détenu et le 60/40 (SPY 60 %, BND 40 %) — et deux diagnostics : `ew6` (les six ETF de l'univers à poids égal) et `noregime` (la même règle sans le filtre de régime SMA200). Le protocole est écrit dans #26322 avant le premier backtest ; le paramètre `mode` ajoute ces exécutions sans toucher la décision de la stratégie. Tous les backtests tournent sur les nœuds QC le même jour (2026-11-13, compile de la tête `1d12269`). Les tests viennent de `Paradox46Benchmarks/significance.py`, à taux sans risque nul : écart de Sharpe de Ledoit-Wolf, bootstrap stationnaire et écart de moyennes de Newey-West.

- **Verdict.** Il compare la stratégie à SPY détenu et au 60/40, avec une correction de Holm sur six p-valeurs. `BEATS` exige un écart de Sharpe positif et une p de Holm (Ledoit-Wolf) inférieure à 0,05 contre les deux références. `NO BEATS` signifie un Sharpe inférieur à celui de SPY détenu. Tous les autres cas sont `INCONCLUSIVE`.
- **Diagnostic.** `ew6` et `noregime` passent dans une exécution séparée, avec Holm sur six p-valeurs. `ew6` demande si le vol-targeting d'ensemble apporte quelque chose à la détention de l'univers à poids égal ; `noregime`, si le filtre SMA200 améliore la stratégie. Ils ne changent pas le verdict.

**Contrôle d'innocuité : tenu.** Sur la fenêtre codée, le code instrumenté (backtest `8e7e531a`) et le code d'origine (`28f542c7`, lancé le même jour) produisent 884 ordres chacun, 1761 dates négociables chacun, et des statistiques identiques au centime : Sharpe 0,27, CAGR 6,148 %, drawdown 10,400 %, PSR 0,933 %, profit net $50 485,89, équité finale $151 875,62, frais −$1 508,92. L'identité vérifiée est celle des compteurs et des statistiques ; le diff ordre par ordre n'a pas été extrait.

**Fenêtres.** La stratégie n'investit qu'après avoir accumulé 500 rendements ; son préchauffage de 250 séances en fournit la moitié. La trace de la fenêtre 1 reste à $100 000 pendant 251 séances : son premier mouvement date du 2019-01-02. Toute l'année 2018 passe donc en liquidités, quand SPY détenu y perd 7,0 % et le 60/40 3,7 % (mesurés sur les traces). Cette année compte dans la mesure : elle épargne à la stratégie la baisse de 2018, et ses séances à rendement nul pèsent dans son Sharpe.

- **Fenêtre 1** : 2018-01-02 → 2024-12-31, 1761 séances.
- **Fenêtre 2** : 2025-01-02 → 2026-06-30, 373 séances sur la trace (QC rapporte 374 dates négociables) ; la fin effective a été lue sur la trace.

Sharpe annualisé de la trace `shadow`, taux sans risque nul. L'écart est celui de la stratégie moins la référence.

| Fenêtre | Séances | Stratégie | SPY détenu (écart, p LW, p Holm) | 60/40 (écart, p LW, p Holm) | Verdict |
|---|---|---|---|---|---|
| 2018-01-02 → 2024-12-31 | 1761 | 0,783 | 0,744 (+0,039 ; 0,920 ; 1,0) | 0,742 (+0,042 ; 0,916 ; 1,0) | `INCONCLUSIVE` |
| 2025-01-02 → 2026-06-30 | 373 | 0,847 | 0,983 (−0,136 ; 0,887 ; 1,0) | 1,137 (−0,290 ; 0,762 ; 1,0) | `NO BEATS` |

Diagnostics `ew6` et `noregime`, même convention, exécution séparée. La corrélation est celle des rendements journaliers.

| Fenêtre | Mode | Sharpe trace | Corrélation | Écart | p LW | p Holm |
|---|---|---|---|---|---|---|
| 2018 → 2024 | `ew6` | 0,527 | 0,625 | +0,256 | 0,453 | 1,0 |
| 2018 → 2024 | `noregime` | 0,844 | 0,989 | −0,061 | 0,217 | 0,867 |
| 2025 → 2026-06 | `ew6` | 1,813 | 0,555 | −0,965 | 0,215 | 1,0 |
| 2025 → 2026-06 | `noregime` | 0,867 | 0,998 | −0,020 | 0,570 | 1,0 |

Volatilité annualisée, rendement annualisé et drawdown maximal des mêmes traces :

| Mode | Fenêtre | Volatilité | Rendement annualisé | Drawdown max |
|---|---|---|---|---|
| stratégie | 2018-2024 | 8,1 % | 6,2 % | 10,4 % |
| SPY détenu | 2018-2024 | 19,4 % | 13,4 % | 33,7 % |
| 60/40 | 2018-2024 | 12,2 % | 8,7 % | 21,7 % |
| `ew6` | 2018-2024 | 11,5 % | 5,6 % | 21,5 % |
| `noregime` | 2018-2024 | 8,5 % | 7,1 % | 10,4 % |
| stratégie | 2025-01 → 2026-06-30 | 7,5 % | 6,3 % | 5,4 % |
| SPY détenu | 2025-01 → 2026-06-30 | 17,9 % | 17,3 % | 18,7 % |
| 60/40 | 2025-01 → 2026-06-30 | 11,1 % | 12,7 % | 11,2 % |
| `ew6` | 2025-01 → 2026-06-30 | 12,2 % | 23,8 % | 9,1 % |
| `noregime` | 2025-01 → 2026-06-30 | 7,6 % | 6,5 % | 5,4 % |

Statistiques QC des mêmes backtests. Le Sharpe QC déduit un taux sans risque, celui de la trace non : les deux tableaux ne se comparent pas colonne à colonne.

| Mode | Fenêtre | Sharpe QC | CAGR | Drawdown max | PSR | Ordres |
|---|---|---|---|---|---|---|
| stratégie | 2018-2024 | 0,27 | 6,15 % | 10,4 % | 0,93 % | 884 |
| SPY détenu | 2018-2024 | 0,483 | 13,27 % | 33,7 % | 4,19 % | 1 |
| 60/40 | 2018-2024 | 0,371 | 8,58 % | 21,7 % | 2,05 % | 449 |
| `ew6` | 2018-2024 | 0,171 | 5,54 % | 21,5 % | 0,40 % | 914 |
| `noregime` | 2018-2024 | 0,345 | 7,05 % | 10,4 % | 1,68 % | 861 |
| stratégie | 2025-01 → 2026-06-30 | −0,023 | 5,57 % | 5,4 % | 6,35 % | 76 |
| SPY détenu | 2025-01 → 2026-06-30 | 0,6 | 17,53 % | 18,7 % | 24,79 % | 1 |
| 60/40 | 2025-01 → 2026-06-30 | 0,533 | 12,67 % | 11,2 % | 22,22 % | 85 |
| `ew6` | 2025-01 → 2026-06-30 | 1,169 | 23,02 % | 9,1 % | 53,24 % | 203 |
| `noregime` | 2025-01 → 2026-06-30 | −0,001 | 5,77 % | 5,4 % | 6,78 % | 74 |

**Lecture.** Sur la fenêtre 1, la stratégie rend moins de la moitié de SPY détenu (6,2 % contre 13,4 % par an sur les traces), avec une volatilité 2,4 fois plus faible et un drawdown trois fois plus faible ; à taux nul, elle fait jeu égal avec SPY détenu et le 60/40 (0,783 contre 0,744 et 0,742), sans écart mesurable. Sur la fenêtre 2, elle rend 6,3 % contre 17,3 % (SPY détenu) avec un tiers de la volatilité, mais son Sharpe à taux nul reste derrière les deux références : `NO BEATS`, sans qu'aucun écart ne soit significatif (373 séances).

**La convention de Sharpe change le classement — la prédiction de la fenêtre 1 est réfutée.** La prédiction écrite dans #26322 annonçait `NO BEATS` sur la fenêtre 1. Sous la convention QC, la stratégie est derrière SPY détenu (0,27 contre 0,483) ; à taux nul, elle est devant en point (0,783 contre 0,744). La stratégie est 2,4 fois moins volatile (8,1 % contre 19,4 % par an sur les traces) : la même déduction du taux sans risque pèse d'autant plus sur son Sharpe QC — le mécanisme documenté par Vol-GARCH-Target (#21778). Le verdict mesuré est `INCONCLUSIVE`. Les autres prédictions : innocuité tenue ; « stratégie inférieure ou égale à `ew6` » réfutée en point (0,783 contre 0,527, écart +0,256 non significatif — la question reste ouverte) ; « écart `noregime` non significatif » tenue (`noregime` devant de 0,061, p LW 0,217).

**Sur la fenêtre 2, le vol-targeting n'ajoute rien de mesurable à la détention de l'univers.** `ew6` y domine : Sharpe trace 1,813 contre 0,847, écart −0,965, écart de moyennes de Newey-West p brut 0,043 (Holm 0,257). Sur la fenêtre 1, c'est l'inverse en point (+0,256), sans significativité. Sur l'ensemble des deux fenêtres, aucune exécution ne sépare la stratégie de l'univers équipondéré de façon significative après Holm.

**Le filtre SMA200 ne change rien de mesurable.** Les rendements de la stratégie et de `noregime` sont corrélés à 0,989 (fenêtre 1) et 0,998 (fenêtre 2) ; les écarts (−0,061, puis −0,020) ne sont jamais significatifs. L'overlay conservateur resserre le drawdown sans coût ni gain de Sharpe mesurable : en sortie d'année 2018 il était débrayé (marché haussier), et sur toute la période, 107 poids sur 1007 seulement passent sous le plafond de 0,25, que ce soit par le régime ou par la volatilité prévue (#34669, plus bas).

**Écart avec la baseline ci-dessus.** Le contrôle reprend les chiffres de la baseline — Sharpe 0,27 contre 0,265, CAGR 6,148 % contre 6,142 %, drawdown 10,400 % contre 10,40 % (écart d'arrondi et rafraîchissement des prix entre juin et novembre) — mais pas son PSR : 13,6 % n'est pas reproduit (0,933 %). Le `totalOrders = 0` de la baseline était bien un artefact d'extraction : le contrôle compte 884 ordres.

**Propriétés du code, gardées telles quelles dans cette mesure.** Ces dix exécutions utilisent le calcul de variance d'origine (`variance=legacy` depuis #34669). Les rendements journaliers se calculent dans `on_data` par `history(sym, 2, Resolution.DAILY)`, sans vérifier que l'avant-dernière barre est la veille de la courante ; un éventuel décalage toucherait les cinq modes de la même façon. Le compte est déclaré sur marge IBKR ; le plafond de 0,25 par actif et la normalisation limitent l'exposition brute. La première exécution `w1-6040` (`74c62256`) est morte en erreur d'exécution — BND abonné mais absent des dictionnaires d'état — d'où la garde du commit `1d12269` ; l'exécution reprise (`1cdcde24`, mêmes paramètres) est celle consignée ici.

**Traces et panier.** Les traces `shadow` des dix exécutions, les relectures des onze backtests et les sorties des quatre exécutions de `significance.py` sont déposées dans le dossier partagé des traces QC, sous `26322-vol-ensemble-conservative-held-references/` (le chemin complet se lit dans la PR de consignation). La stratégie est inscrite comme candidate au panier de la matrice de corrélation hebdomadaire (#19821 brique 4), variante déclarée par défaut : `w1-strategy`. Cette trace vient du calcul de variance d'origine.

## Ce que la prévision décide (#34669)

**Ce qui n'allait pas.**

1. **HAR ne comptait pas.** Le modèle HAR prévoit le logarithme de la variance ; l'exponentielle de cette prévision, sans correction, est très inférieure à la variance moyenne. De plus, la régression n'était estimée qu'une fois : la fonction GARCH, appelée juste avant, remettait à zéro le compteur commun qui déclenche la ré-estimation.
2. **GARCH prenait du retard.** Entre deux estimations, la variance conditionnelle avançait d'un pas par semaine au lieu d'un pas par jour, et le dernier rendement comptait deux fois. C'est le défaut #21782, déjà corrigé dans `Vol-GARCH-Target`.
3. **Le plafond cache la prévision.** Le poids `0,08/σ` dépasse 0,25 dès que la volatilité prévue passe sous 32 % (16 % en régime baissier). Ce point ne vient pas d'une erreur de calcul, et corriger la variance ne le change pas.

**Le paramètre `variance`** vaut `corrected` par défaut : HAR ré-estimée tous les 22 jours environ et multipliée par un facteur de lissage (la moyenne des exponentielles des résidus), variance GARCH recalculée jour par jour sur la fenêtre. `legacy` garde le calcul d'origine.

**Trois modes témoins** s'ajoutent au paramètre `mode` :

- `garch` : la stratégie sans HAR ;
- `flat` : 0,25 sur chaque titre au-dessus de sa SMA50, sans prévision ni régime ;
- `portfolio` : poids en inverse de la volatilité prévue, mis à l'échelle pour que la volatilité prévue du *portefeuille* soit de 8 % (4 % en régime baissier), avec la matrice de corrélation des 500 derniers rendements et une exposition plafonnée à 1.

**Mesure.** Backtests du 2026-12-25 sur les nœuds QC (projet 41623414), 2018-01-01 → 2025-01-01, mêmes coûts IBKR que plus haut. Statistiques QC ; « vol. par an » est la plus basse et la plus haute volatilité annualisée du portefeuille sur les années 2019 à 2024 :

| Mode | `variance` | Sharpe QC | CAGR | Max DD | PSR | Ordres | Poids au plafond | Vol. par an | Backtest |
|---|---|---|---|---|---|---|---|---|---|
| `strategy` | `legacy` | 0,269 | 6,15 % | 10,4 % | 0,93 % | 883 | 900 sur 1007 | 6,9 à 11,2 % | `0fe91b5e` |
| `garch` | `legacy` | 0,269 | 6,15 % | 10,4 % | 0,93 % | 883 | 900 sur 1007 | 6,9 à 11,2 % | `75e63d1b` |
| `strategy` | `corrected` | 0,314 | 6,63 % | 10,4 % | 1,33 % | 906 | 894 sur 1007 | 6,9 à 11,4 % | celui du corps de la PR |
| `garch` | `corrected` | 0,315 | 6,65 % | 10,4 % | 1,34 % | 893 | 909 sur 1007 | 6,9 à 11,6 % | `6d81766c` |
| `flat` | sans effet | 0,349 | 7,15 % | 10,4 % | 1,74 % | 860 | 1007 sur 1007 | 6,9 à 12,4 % | `a745afb2` |
| `portfolio` | `legacy` | 0,311 | 6,07 % | 7,6 % | 1,26 % | 1111 | 202 sur 1007 | 5,2 à 8,1 % | `af4afe34` |
| `portfolio` | `corrected` | 0,227 | 5,28 % | 6,5 % | 0,62 % | 1093 | 129 sur 1007 | 4,9 à 7,0 % | `24e27c76` |

En mode `portfolio`, « au plafond » veut dire que l'exposition totale est bloquée à 1.

Chaque prévision est aussi comparée à la variance moyenne des cinq rendements qui la suivent (1686 comparaisons) :

| Calcul | GARCH prévue / observée | HAR prévue / observée | HAR dépasse GARCH |
|---|---|---|---|
| `legacy` | 1,044 | 0,124 | 0,0 % |
| `corrected` | 0,989 | 0,945 | 58,0 % |

**Lecture.**

- **`legacy` est bien le code d'origine.** Le `main.py` d'avant #34669, relancé le même jour (projet 41623643, `19cdcf4f`), donne les mêmes statistiques que la première ligne. L'écart avec les 884 ordres et le CAGR de 6,148 % mesurés en novembre tient donc à la date d'exécution, pas à ce changement.
- **L'« ensemble » publié était GARCH seul.** Les deux premières lignes sont identiques, et HAR n'a dépassé GARCH dans aucune des 1686 comparaisons.
- **Corrigée, HAR entre dans le maximum et ne change presque rien** : Sharpe 0,314 avec elle, 0,315 sans elle. L'ordre des deux s'inverse, mais l'écart de 0,001 ne veut rien dire sur un seul backtest. Le plafond fixe toujours 894 poids sur 1007.
- **Le poids fixe fait un peu mieux que la stratégie en point** : Sharpe 0,349 contre 0,314, avec la même pire baisse de 10,4 %. Cette faible baisse s'obtient donc sans aucune prévision de volatilité.
- **La cible de 8 % n'agit que si elle porte sur le portefeuille.** En mode `portfolio`, la pire baisse descend à 6,5 % et la volatilité de l'année la plus agitée passe de 11,2 % à 6,4 % (2020). La volatilité reste sous 8 % chaque année, en partie par construction : la cible est divisée par deux en régime baissier et l'exposition est plafonnée à 1. Le Sharpe est plus bas (0,227).
- **Limite.** Chaque ligne est un seul backtest, sur une seule période ; aucun test de significativité n'a été fait sur ces écarts. L'année 2018 est passée en liquidités dans tous les modes.

Une prédiction écrite avant ces backtests est réfutée : le mode `portfolio` corrigé devait tenir la volatilité plus près de 8 % que la stratégie, année par année. Son écart moyen à 8 % est de 1,82 point, contre 1,05 point pour la stratégie d'origine, parce qu'il reste nettement au-dessous de la cible.

Le projet cloud `33248352` porte encore le code d'avant #34669 : y copier `main.py` avant de lancer ces variantes.

## Fichiers

| Fichier | Description |
|---------|-------------|
| `main.py` | Vol-targeting d'ensemble conservateur (max de GARCH + HAR) avec filtre de régime ; modes de référence et témoins (`mode`), calcul de variance (`variance`) |
| `tests/test_ensemble_variance_forecast.py` | Tests hors ligne : échelle de HAR sur une variance connue, ré-estimation, récurrence GARCH jour par jour, poids du mode `portfolio` |
| `config.json` | Configuration du projet (local-id) |
| `research.ipynb` | Notebook de recherche avec comparaison des modèles d'ensemble et analyse des paramètres conservateurs |

## Références

- Bollerslev, T. (1986). *Generalized Autoregressive Conditional Heteroskedasticity*. Journal of Econometrics.
- Corsi, F. (2009). *A Simple Approximate Long-Memory Model of Realized Volatility*. Journal of Financial Econometrics.
- [Documentation QuantConnect](https://www.quantconnect.com/docs/)
