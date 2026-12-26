# Cloud-RiskParity-Composite — une décision à minuit ou à la clôture

[↑ Projets QuantConnect](../README.md) · [Comparer des rendements appariés](../Paradox46Benchmarks/README.md) · [Pondérer par la volatilité](../Cloud-VolTargeting/README.md)

Le lundi 3 février 2025, le délai de trente jours est écoulé. À minuit, un avis de dividende réveille le programme. Avec les derniers cours du vendredi, il retient EEM. À la clôture du lundi, le même filtre l’écarte. Il faudra attendre le 5 mars pour que le fonds retrouve sa place.

La date de rééquilibrage n’a pas changé. **Seule l’information disponible à l’heure de la décision a changé.** Ce projet permet de suivre les conséquences d’un décalage d’une séance sur un portefeuille qui conserve ses positions pendant un mois environ.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Refaites [la sélection de deux fonds](#objectif--répartir-le-capital-entre-les-fonds-retenus). Suivez ensuite [les deux horloges](#exécution--deux-horloges) du simulateur. Pour évaluer la règle, consultez [la comparaison avec les témoins](#résultats--les-deux-portefeuilles-de-référence).

## Objectif — répartir le capital entre les fonds retenus

SPY, EFA et EEM représentent différents marchés d’actions. TLT apporte les obligations longues, GLD l’or et DBC les matières premières. Pour chaque fonds, le programme vérifie que le prix dépasse strictement la moyenne mobile de 200 séances et que la dernière clôture dépasse la première de l’historique demandé sur 126 séances. Il écarte les séries de moins de trente observations.

| Fonds retenus | Cibles | Ce qu'on y apprend |
|---|---|---|
| SPY et DBC | 50 % sur chacun | Deux tendances admissibles ont le même poids, quelle que soit leur amplitude. |
| SPY seul | 100 % sur SPY | Le retrait d’un fonds concentre tout le capital sur le dernier candidat. |
| Aucun | Toutes les cibles à zéro | La stratégie peut rester en liquidités jusqu’à la prochaine décision. |

Le nom du projet évoque la parité de risque. Le calcul de `on_data` distribue en réalité **des parts égales de capital**. Avec deux fonds de volatilités très différentes, ces parts peuvent contribuer très inégalement au risque total.

## Fichiers et paramètres

[`main.py`](main.py) contient à la fois la stratégie et les deux portefeuilles de comparaison. Le projet 30820857 démarre avec 100 000 sur compte sur marge et prépare 252 séances d’historique. Depuis le répertoire des projets dans un [espace LEAN](../../GETTING-STARTED.md), lancez `lean backtest "Cloud-RiskParity-Composite"`. Les paramètres de date acceptent huit chiffres sans séparateur (`%Y%m%d`), par exemple `start_date=20180101` et `end_date=20250101` pour la période par défaut, alignée sur la baseline cross-stratégie (#1630).

## Exécution — deux horloges

Avec `mode=strategy`, `rebalance_days=30` compte les jours calendaires depuis le début de la simulation, puis depuis chaque décision. Le portefeuille reste donc liquide les trente premiers jours. Une fois le délai atteint, le programme attend une barre de prix d’au moins un des six fonds. Un événement de dividende seul ne déclenche plus de revue.

Les modes de référence amorcent les prix dès l’abonnement et revoient les cibles une minute après la première ouverture mensuelle de SPY. Cette amorce (`settings.seed_initial_prices`) est une précaution pour qu’un ordre de référence ne parte jamais sur un prix nul ; le mode `strategy` ne l’active pas et reste le code d’origine. Ils ignorent la sélection de `on_data`. Le mode `spy` vise 100 % sur SPY. Le mode `6040` ajoute aux six fonds un septième abonnement, BND, pour viser 60 % de SPY et 40 % de BND. Ce choix obligataire diffère de celui des [témoins utilisant IEF](../ThreeZone781Benchmarks/README.md).

### Refaire le trajet du dividende au prix

Les avis de dividende de TLT peuvent parvenir à minuit dans une tranche sans barre de prix ; TLT verse un dividende chaque mois. Avant le contrôle, une décision prise à cette heure utilisait les cours de la veille. Le garde placé en tête de `on_data` ignore toute tranche sans barre (correctif #20264) : chaque rééquilibrage part à 16 h. Les journaux des simulations corrigées situent les décisions à 16 h à New York ; aucun ordre n’est passé à minuit sur les deux fenêtres. Sur la première période, le seul changement de sélection intervient le 1er août 2018, lorsque SPY reste seul au lieu de partager le capital avec DBC. Sur la période suivante, c’est le cas d’EEM qui ouvre cette page.

<details>
<summary>Vérifier les quatre essais sur l’heure de décision et le relevé historique</summary>

Le [plan de comparaison](https://github.com/jsboige/CoursIA/issues/20264#issuecomment-6149675428) oppose la révision `064dc1c732` à la version qui ignore les événements sans barre.

| Indicateur | Codée, avant | Codée, après | Hors échantillon, avant | Hors échantillon, après |
|---|---|---|---|---|
| Fenêtre | 2018-01-01 → 2025-01-01 | idem | 2025-01-02 → 2026-07-10 | idem |
| Rééquilibrages partis à minuit | 9 sur 80 | 0 sur 80 | 1 sur 18 | 0 sur 18 |
| Rééquilibrages à sélection différente | | 1 sur 80 | | 1 sur 18 |
| Ratio de Sharpe | 0,029 | 0,035 | 1,014 | 0,963 |
| CAGR | 3,49 % | 3,58 % | 23,01 % | 22,05 % |
| Drawdown max | 24,5 % | 24,4 % | 11,9 % | 12,1 % |
| Profit net | 27,14 % | 27,90 % | 36,98 % | 35,37 % |
| PSR | 0,096 % | 0,102 % | 45,07 % | 42,56 % |
| Ordres | 298 | 296 | 77 | 76 |
| Backtest | `3a4eae48` | `1b75d5ce` | `d0b4101a` | `42018e5d` |

Sur 2018–2024, le gain de Sharpe de 0,006 reste inférieur au seuil de 0,05 choisi pour cette comparaison. Sur la période suivante, la baisse de Sharpe de 0,051 reste sous le seuil de 0,10, mais la perte de rendement annuel dépasse la limite de 0,5 point. Le compte rendu indique 0,95 point et les valeurs arrondies du tableau donnent 0,96. L’uniformisation de l’heure de décision peut donc diminuer la performance mesurée.

Une simulation antérieure du 14 août 2026, `RiskParity-Composite-2018-2025-aligned-status-2026-08`, donnait sur 1 761 dates et 297 ordres un Sharpe de 0,027, un rendement annuel composé de 3,50 %, un recul maximal de 24,400 % et un ratio de Sharpe probabiliste de 0,094 %. Son bilan associait +27,282 % à +17 435 dollars. Ces chiffres ne se déduisent pas l’un de l’autre sur le capital initial de 100 000. Le détail disponible ne permet pas de rapprocher les deux montants. Cette mesure, compilation `BuildSuccess`, avait reçu le verdict `NO-BEATS` : elle comparait le rendement annuel composé de la stratégie à celui, à deux chiffres, de SPY sur 2018–2025, sans simulation de SPY ni test. La comparaison testée de la section [Résultats](#résultats--les-deux-portefeuilles-de-référence) la remplace : `NO BEATS` sur la fenêtre codée, `INCONCLUSIVE` hors échantillon.

Le ratio de Sharpe probabiliste se lit contre un Sharpe de 1 : 0,094 % est la probabilité que le vrai Sharpe dépasse 1, et un vrai Sharpe supérieur à 1 est très improbable ([lire le PSR](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)).

</details>

## Résultats — les deux portefeuilles de référence

Le graphique `shadow` enregistre la valeur du compte à chaque ouverture de SPY, y compris les premières semaines en liquidités. Sur ces traces, le Sharpe est calculé à taux sans risque nul. Le protocole (#21534) a été écrit avant le premier backtest, sur le modèle de #21329. Il demande une avance significative face aux deux témoins après correction de Holm au seuil de 0,05. Un Sharpe inférieur à celui de SPY donne `NO BEATS`. Les autres cas restent indécis.

| Fenêtre | Séances | Sharpe stratégie (taux nul) | SPY détenu (taux nul) | 60/40 (taux nul) | p Holm (Ledoit-Wolf, SPY / 60/40) | Verdict |
|---|---|---|---|---|---|---|
| Codée, 2018-01-02 → 2024-12-31 | 1761 | 0,350 | 0,758 | 0,751 | 1,0 / 1,0 | **NO BEATS** |
| Hors échantillon, 2025-01-02 → 2026-07-22 | 388 | 1,500 | 1,063 | 1,180 | 1,0 / 1,0 | **INCONCLUSIVE** |

Sur la première période, les p-valeurs brutes de Ledoit-Wolf sont de 0,23 face à SPY et 0,25 face au 60/40. Avec des volatilités annuelles proches selon la plateforme (10,2 % et 10,1 %), la stratégie et le 60/40 affichent respectivement 3,58 % et 8,66 % de croissance annuelle. Le recul est plus profond pour la stratégie.

Sur la seconde, le classement en Sharpe s’inverse. L’intervalle à 95 % de l’écart face à SPY s’étend de −0,90 à +1,67. L’écart de rendement moyen reste incertain (p-valeur de Newey-West de 0,80), avec des volatilités de 11,8 % pour la stratégie et 14,6 % pour SPY. La simulation demandée jusqu’au 20 octobre 2026 s’arrête le 22 juillet, après 388 séances : les nœuds QC utilisés coupent les backtests environ 90 jours avant la date du jour, et aucun paramètre n’a été réglé sur cette période. La comparaison de l’heure de décision, elle, finit le 10 juillet.

## Approfondissements — Licence et Master

### Deux conventions pour un même portefeuille

Sur 2018–2024, les mêmes décisions donnent 0,350 de Sharpe sur la trace à l’ouverture et 0,035 sur le bilan natif. La plateforme utilise sa propre série quotidienne et déduit un taux sans risque. Pour refaire un classement, gardez la même convention pour les trois portefeuilles.

<details>
<summary>Retrouver les statistiques natives et les identifiants des six simulations</summary>

| Fenêtre | Mode | Sharpe QC (taux de QC, autre échelle) | CAGR | Pire baisse | Ordres | Backtest |
|---|---|---|---|---|---|---|
| Codée | stratégie | 0,035 | 3,58 % | 24,4 % | 296 | `612dcc9e67a272b2dafe85a6dc982e8b` |
| Codée | SPY détenu | 0,496 | 13,58 % | 33,7 % | 3 | `be5102e822d65d785a742dc384db68ab` |
| Codée | 60/40 | 0,378 | 8,66 % | 21,7 % | 147 | `d82b8a947cadca01d14cb0714f916811` |
| Hors échantillon | stratégie | 0,989 | 22,47 % | 12,1 % | 76 | `fe725f78b216a529e3dbd78c29772ba2` |
| Hors échantillon | SPY détenu | 0,647 | 18,40 % | 18,7 % | 2 | `6cd30dea278e0861f1fe727231f53780` |
| Hors échantillon | 60/40 | 0,548 | 12,71 % | 11,2 % | 30 | `5f210726035d1da458622076e2d9d102` |

L’ajout de la trace dans le projet 38145133 reproduit les 296 ordres du témoin `63302edb192f3ac25750fe0021c1016b` du projet 38145130, dates, fonds et quantités compris. Les 27 statistiques de la plateforme concordent également.

</details>

### Séparer l’effet de la tendance de celui de l’attente

Les témoins investissent dès le premier mois, tandis que la stratégie attend trente jours. Un essai complémentaire consisterait à faire démarrer les trois portefeuilles à la même première décision puis à comparer les mêmes dates. Il permettrait d’examiner l’effet du délai initial. Les résultats publiés incluent ce délai.

## Sources et méthode

[Le script de comparaison](../Paradox46Benchmarks/significance.py) apparie les dates et calcule les écarts de Sharpe et de moyenne par les méthodes de Ledoit-Wolf, du bootstrap stationnaire et de Newey-West. Les six p-valeurs de chaque fenêtre reçoivent ensemble la correction de Holm. *A Century of Evidence on Trend-Following Investing* de Hurst, Ooi et Pedersen (2014) situe la règle de tendance. La [documentation de la plateforme](https://www.quantconnect.com/docs/) décrit les événements de marché utilisés par le programme.
