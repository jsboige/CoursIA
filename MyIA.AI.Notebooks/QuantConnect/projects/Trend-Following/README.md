# Trend-Following — pourquoi acheter des obligations quand SPY monte ?

[↑ Projets QuantConnect](../README.md) · [Programme multi-actifs](main.py) · [Expérience sur actions](quantbook.ipynb)

Le cours de SPY se maintient au-dessus de sa moyenne sur 200 séances. Parmi les fonds examinés, un seul satisfait les deux conditions de tendance. Combien reçoit-il ? Un quart du portefeuille. Les trois quarts restants vont à BND, le fonds obligataire de réserve.

Ce cas révèle deux raisons de limiter l’exposition. Le marché américain peut être en baisse. Il peut aussi manquer de placements qui montent ensemble. Pour comprendre la version 7, il faut compter les fonds admissibles avant de regarder le régime du marché.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). [Construisez les poids du mois](#objectif--répartir-le-capital-par-rang), puis [retirez le filtre de marché](#résultats--effet-du-plafond-sur-les-baisses). La [carte des fichiers](#fichiers--deux-expériences-de-tendance) sépare le programme multi-actifs de l’expérience sur actions proposée dans le carnet.

## Objectif — répartir le capital par rang

Le premier jour de bourse du mois, [`main.py`](main.py) examine SPY, EFA, EEM, TLT, GLD et DBC. Ces fonds exposent le portefeuille aux actions américaines, aux autres marchés développés, aux marchés émergents, aux obligations longues, à l’or et aux matières premières. TLT concourt au classement. BND reçoit ce que le classement laisse disponible.

Le programme s’appelle `TrendFollowingAQR`, dans sa version 7. Le commentaire qui le décrit cite Antonacci (2014) et le style AQR Trend Following comme sources de la règle.

Pour être retenu, chaque fonds doit clôturer au-dessus de sa propre moyenne mobile simple sur 200 séances (`SMA(200)`) et avoir progressé sur les 126 dernières clôtures (rendement de six mois, `ret_6m`). Le programme classe ensuite les élus selon leur progression sur 252 clôtures. Le premier de trois fonds reçoit trois parts, le deuxième deux et le dernier une. L’amplitude des écarts de rendement ne modifie pas ces proportions.

À partir de deux candidats, SPY limite le budget commun à 50 % si son cours est strictement sous sa moyenne. Supposons que GLD devance DBC et que les autres fonds aient échoué au premier filtre.

| Fonds retenus | Position de SPY par rapport à sa moyenne | GLD | DBC | BND |
|---|---|---:|---:|---:|
| GLD puis DBC | Au-dessus ou à égalité | 2/3 | 1/3 | 0 |
| GLD puis DBC | En dessous | 1/3 | 1/6 | 1/2 |
| GLD seul | Indifférente | 1/4 | 0 | 3/4 |
| Aucun | Indifférente | 0 | 0 | 1 |

Le mode `nobear` permet de rejouer la deuxième ligne sans le plafond. On retrouve les poids de la première. En revanche, il laisse intactes les deux dernières lignes.

## Résultats — effet du plafond sur les baisses

En 2020, le plafond a ramené la pire baisse de 13,9 % à 10,9 %, avec un rendement annuel de 21,6 % au lieu de 24,6 %. En 2022, la baisse passe de 14,9 % à 13,5 %, mais le rendement revient près de zéro contre +4,0 % sans plafond. La protection de certaines années suffit-elle à changer le risque de toute la période ? Ces baisses sont calculées sur la valeur du portefeuille à l’ouverture de chaque séance, sans test statistique.

Sur 2015–2024, **la pire baisse atteint 15,0 % dans les deux versions**, le 26 août 2015, hors régime baissier. Le panier des sept fonds à parts égales connaît déjà une baisse moins forte que SPY, 19,3 % contre 33,7 %. Comparer seulement la stratégie à SPY confondrait donc les effets de la diversification, de la sélection, des poids et du plafond.

Sur la même décennie, la stratégie rend moins que SPY détenu (croissance annuelle QC de 7,29 % contre 12,97 %). Elle relève de la gestion de risque systématique, pas de la génération d’alpha. À rapprocher de l’[Option-Wheel](../Option-Wheel/README.md) et de l’[EMA-Cross-Stocks](../EMA-Cross-Stocks/README.md) : même famille pédagogique de stratégies qui rendent au marché, pas qui le battent.

### Comparaison aux deux témoins

Le protocole compare les rendements calculés à partir des valeurs à l’ouverture de SPY, à taux sans risque nul. Ses deux références sont SPY détenu et un portefeuille composé de 60 % de SPY et 40 % de BND. La première période recoupe celle du choix des paramètres. La seconde vient après la fin programmée et ne couvre que 374 séances.

Le protocole est écrit dans #22959 avant la première simulation, sur le modèle de #21594, repris par #22828, #22869 et #22923. Les deux témoins et le panier des sept fonds à parts égales, sur les deux périodes, reproduisent les résultats de ces trois mesures, lancées dans d’autres algorithmes : mêmes Sharpe à taux nul et mêmes statistiques QC. Le commentaire du programme classe les versions 8 et 9 comme moins bonnes, sans dire sur quelle fenêtre.

La simulation de la seconde période va jusqu’à sa date codée : sa dernière séance est le 2026-07-01, et la coupure d’environ 90 jours que les nœuds QC appliquent à la fin des simulations ne l’a pas atteinte. Sur ses 374 séances, la période a peu de puissance.

| Fenêtre | Séances | Sharpe stratégie (taux nul) | SPY détenu (taux nul) | 60/40 (taux nul) | p Holm (Ledoit-Wolf, SPY / 60/40) | Verdict |
|---|---|---|---|---|---|---|
| 1, 2015-01-02 → 2024-12-31 | 2516 | 0,715 | 0,786 | 0,802 | 1,0 / 1,0 | **NO BEATS** |
| 2, 2025-01-02 → 2026-07-01 | 374 | 1,593 | 1,080 | 1,224 | 1,0 / 1,0 | **INCONCLUSIVE** |

Sur la première fenêtre, la stratégie reste sous SPY. Sur la seconde, elle dépasse les deux témoins mais les écarts sont trop incertains pour établir une supériorité. L’intervalle à 95 % de l’écart de Sharpe face à SPY s’étend de −0,66 à +0,53, puis de −1,26 à +2,20. Sur la première fenêtre, les corrélations des rendements avec SPY et le 60/40 valent respectivement 0,40 et 0,46.

<details>
<summary>Isoler la sélection des fonds et la réduction de l’exposition</summary>

Le mode `ew7` détient les sept fonds à parts égales et révise les poids chaque mois. Le mode `nobear` conserve la sélection et les rangs. Ces diagnostics ont leur propre correction statistique.

| Fenêtre | Diagnostic | Sharpe du diagnostic (taux nul) | Écart stratégie − diagnostic | Intervalle bootstrap 95 % | p Holm (Ledoit-Wolf) | Corrélation | Lecture |
|---|---|---|---|---|---|---|---|
| 1 | 7 ETF à poids égal | 0,577 | +0,138 | −0,32 à +0,62 | 1,0 | 0,66 | question ouverte |
| 1 | régime désactivé | 0,725 | −0,010 | −0,10 à +0,08 | 1,0 | 0,97 | rien de mesurable |
| 2 | 7 ETF à poids égal | 1,865 | −0,272 | −1,13 à +0,67 | 1,0 | 0,87 | rien de mesurable |
| 2 | régime désactivé | 1,636 | −0,043 | −0,32 à +0,32 | 1,0 | 0,97 | rien de mesurable |

Avec et sans plafond, les rendements présentent une corrélation de 0,97 sur chaque fenêtre. Sur la seconde, le recul maximal atteint 9,2 % et 9,3 % le 27 mars 2026. La réduction attendue du recul maximal sur la première décennie n’apparaît pas. Les écarts de Sharpe face au panier équipondéré changent même de signe.

Les [tests de significativité](../Paradox46Benchmarks/significance.py) associent deux tests d’écart de Sharpe, dont un bootstrap stationnaire, et un test d’écart de moyennes. Sur chaque fenêtre, la correction de Holm porte sur les six probabilités des deux références. Elle est reprise séparément pour les deux diagnostics.

`BEATS` exige un avantage de Sharpe significatif au seuil de 5 % après correction sur le premier test contre les deux témoins. Un Sharpe inférieur à SPY donne `NO BEATS`. Les autres cas restent indécis. Pour les références, le test des moyennes contre SPY donne 0,94 sur la première période. Les cinq autres probabilités corrigées valent 1,0, comme les six suivantes. La règle de verdict est écrite avant la mesure.

Ces prédictions sont inscrites avant la mesure : le contrôle d’innocuité tient ; sur la première période, aucun écart significatif contre l’une ou l’autre référence, donc `INCONCLUSIVE` ou `NO BEATS` ; le diagnostic `ew7` voit le Sharpe de la stratégie supérieur sans écart significatif ; le diagnostic `nobear` donne un écart non significatif, de signe négatif ; la pire baisse QC de la stratégie est inférieure à celle de la règle sans régime ; la seconde période ne fait l’objet d’aucune prédiction. Le contrôle d’innocuité tient et la première période donne bien `NO BEATS`. Le diagnostic `ew7` se confirme. L’écart du diagnostic `nobear` n’est pas significatif, et son signe est négatif. En revanche, la pire baisse QC de la stratégie n’est pas inférieure à celle de la règle sans régime : les deux sont à 15,0 %.

</details>

## Fichiers — deux expériences de tendance

[`quantbook.ipynb`](quantbook.ipynb) compare des moyennes exponentielles sur actions. Sa sortie enregistre 1 760 dates du 2 janvier 2019 au 31 décembre 2025 et deux actions, AAPL et GOOGL, parmi les vingt prévues. Avec deux titres, limiter le portefeuille à cinq, dix ou vingt positions donne nécessairement le même résultat.

| Périodes des moyennes | Sharpe du carnet | Croissance annualisée | Pire baisse |
|---|---:|---:|---:|
| 20/200 | 0,442 | 10,3 % | −31,5 % |
| 50/150 | 0,477 | 10,8 % | −29,5 % |
| 50/200 | 0,459 | 10,5 % | −29,5 % |

Pour retrouver les architectures antérieures, suivre [`alpha.py`](alpha.py), [le calculateur de tendance](trendCalculator.py) et les modules [MACD](macd_oracle.py), [RSI](rsi_oracle.py) et [bandes de Bollinger](bollinger_oracle.py). La version 7 définit sa règle directement dans `main.py`. Le dossier contient également [une figure d’analyse](trend_following_analysis.png).

## Exécution — suivre les dates et les prix

Depuis la racine du dépôt, après [configuration de LEAN](../../GETTING-STARTED.md), lancer le projet [`28797562`](config.json) localement.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Trend-Following"
```

Le capital initial vaut 100 000. Choisir `mode=strategy`, `spy`, `6040`, `ew7` ou `nobear`, puis fixer `start_date` et `end_date`, par défaut `2015-01-01` et `2024-12-31`. Les dates sont au format `AAAA-MM-JJ`. Ces trois paramètres servent à la mesure #22959. Le courtage `ibkr` simule un compte sur marge. Avec `brokerage=none`, LEAN conserve son modèle par défaut.

Le programme initialise ses indicateurs sur 300 jours calendaires. Lors des simulations rapportées, les références ont envoyé leurs ordres à 9 h 31 et la stratégie à 10 h, heure de New York, sur les cours connus de la veille. Les ordres ont été exécutés à la clôture (`MarketOnClose`). Les poids demandés totalisent 100 %, mais les prix peuvent évoluer avant exécution.

<details>
<summary>Diagnostiquer un historique incomplet</summary>

Vérifier la longueur des historiques renvoyés par `history`. Les contrôles acceptent 80 % de la longueur demandée, alors que le calcul suivant accède aux cours de rangs −126 et −252. Avec 112 ou 225 observations respectivement, un essai sur données fictives provoque une erreur d’index. Pour moins de 80 % des 252 observations, la règle de classement reprend le rendement court si celui-ci est disponible.

Dans les relevés historiques, le portefeuille est déjà investi le 2 janvier 2015 (SPY 33,2 %, TLT 67,1 %) et le 2 janvier 2025 (GLD 67,2 %, SPY 32,7 %). Aucun ordre des douze simulations n’a été refusé. Le programme ne réémet pas les achats refusés.

</details>

<details>
<summary>Retrouver les simulations QC et la vérification des ordres</summary>

Le Sharpe QC tient compte d’un taux sans risque et de la série quotidienne propre au moteur. Le tableau de verdict utilise les valeurs à l’ouverture du graphique `shadow`.

| Fenêtre | Mode | Sharpe QC (taux de QC, autre échelle) | CAGR | Pire baisse | Volatilité annuelle (QC) | Ordres | Backtest |
|---|---|---|---|---|---|---|---|
| 1 | stratégie | 0,362 | 7,29 % | 15,0 % | 8,9 % | 451 | `ca8435b0a9b7f5b12860dbf501cca1da` |
| 1 | SPY détenu | 0,533 | 12,97 % | 33,7 % | 14,6 % | 1 | `095212aecc61a05f39baae2d65434566` |
| 1 | 60/40 | 0,442 | 8,41 % | 21,7 % | 9,0 % | 201 | `44b67213258d1be9583cb7af800f43cb` |
| 1 | 7 ETF à poids égal | 0,210 | 5,12 % | 19,3 % | 7,9 % | 534 | `b84302a36c6f43073e3513f4d802cc2e` |
| 1 | régime désactivé | 0,394 | 8,07 % | 15,0 % | 9,7 % | 441 | `e69505da172f57cce8a16f1ea09be972` |
| 2 | stratégie | 0,982 | 21,50 % | 9,2 % | 11,2 % | 77 | `03fcbf4f885a5537f3857b3d671f2bf2` |
| 2 | SPY détenu | 0,665 | 18,96 % | 18,7 % | 14,7 % | 2 | `5d8d74a39c9e973ade3ae4e7cb53f346` |
| 2 | 60/40 | 0,590 | 13,37 % | 11,2 % | 9,1 % | 30 | `eaeb376257875af6cc32f61ade4cf3ba` |
| 2 | 7 ETF à poids égal | 1,127 | 20,34 % | 8,0 % | 8,8 % | 83 | `b40421ab3077010ebe23cbfdd72b8644` |
| 2 | régime désactivé | 1,084 | 25,26 % | 9,3 % | 12,6 % | 71 | `4442711057c51f88007b668de327aba4` |

Le 27 octobre 2026, la simulation instrumentée `dd791beaa55fadf85d3ce0f5cc60c6f2` du projet `38527905` a reproduit la simulation `82c5da38456d3b38d73366273434e027` du projet `38527898`. Les 451 ordres concordent en date, symbole et quantité, ainsi que les 27 statistiques QC et les huit statistiques d’exécution.

| Métrique | Valeur |
|----------|--------|
| Sharpe ratio | **0.36** |
| CAGR | **7.29 %** |
| Pire baisse | **15.00 %** |
| Rendement total net | 102.3 % |
| PSR (Probabilistic Sharpe Ratio) | **0.676 %** |
| Ordres exécutés | 451 |
| Séances | 2516 |

Le ratio de Sharpe probabiliste (PSR) ne permet pas à lui seul d’attribuer le rendement à l’exposition au marché. Le PSR de QC se lit contre un Sharpe annualisé de 1 : à 0,676 %, un vrai Sharpe supérieur à 1 est très improbable. Il ne dit pas que le Sharpe est nul, et il ne compare pas la stratégie à SPY ([lire le PSR](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)). Le relevé du 6 août 2026 comptait 454 ordres et un PSR de 0,659 %. Le Sharpe de 0,577 du commentaire du programme n’a pas de fenêtre précisée. Les anciens chiffres du registre (Sharpe QC de 0,407, croissance de 7,89 %, pire baisse de 14,6 % et PSR de 8,68 %) n’ont pas été reproduits sur cette version. Le registre des stratégies QC consigne ce verdict : [`docs/qc/qc-strategies-status.md`](../../../../docs/qc/qc-strategies-status.md).

</details>

## Références

Pour isoler l’effet du choix initial des titres dans une autre stratégie de tendance, comparer les deux univers d’[EMA-Cross-Stocks](../EMA-Cross-Stocks/README.md).
