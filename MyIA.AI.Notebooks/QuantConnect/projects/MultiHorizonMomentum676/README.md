# Momentum à cinq horizons — le mois que le classement oublie

Une hausse brutale hier peut réduire la place d’un fonds dans le portefeuille sans lui faire gagner un seul rang. La stratégie 676 laisse de côté les 21 dernières séances pour juger de la progression des cours. Elle les réintègre pour mesurer la volatilité qui détermine la taille des lignes. **Un même cours peut donc compter pour le risque et rester invisible pour la sélection.**

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

[Refaites le calcul sur cinq séances](#objectif--dater-les-deux-prix) avant de chercher les cinq fonds retenus. Pour estimer le coût de la règle, [comparez deux façons de renouveler les lignes](#résultats--le-prix-du-renouvellement). Les [paramètres](#exécution-et-paramètres) permettent de retrouver les choix effectués à partir de la fiche publique.

## Objectif — dater les deux prix

Soit `t` la dernière clôture connue. Le rendement de chaque horizon suit `P[t−21] / P[t−21−h] − 1`, sur les clôtures ajustées : à cinq séances, il vaut `P[t−21] / P[t−26] − 1`. Le rendement à 252 séances se termine au même point et commence à `t−273`. Il faut donc 274 clôtures ajustées pour produire le score par défaut. Un titre dont l’historique est trop court reste hors du classement.

[main.py](main.py) fait la moyenne simple des variations sur 5, 21, 63, 126 et 252 séances. Le premier jour de cotation de SPY, trente minutes après l’ouverture, il retient les cinq meilleurs scores disponibles parmi vingt fonds. Un classement vide ou des scores retenus tous strictement négatifs conduisent aux liquidités. Avec un score nul et quatre scores négatifs, **les cinq lignes restent admissibles**.

Le poids de chacune est proportionnel à l’inverse de l’écart-type des 63 derniers rendements journaliers, sans saut. Une volatilité double vaut donc une demi-part relative. Les poids sont ensuite ramenés à un total de 100 %, sans levier. Vérifiez toutefois les séries constantes. Un fonds à score et volatilité nuls peut rester dans la sélection. La pondération `invvol` tente alors de diviser par zéro et lève `ZeroDivisionError`. Dans le journal, la ligne `sel <date> <ticker>:<poids>:<score> ...` donne les trois valeurs pour chaque ligne retenue ; la forme `sel <date> cash` marque un mois en liquidités.

## Résultats — le prix du renouvellement

Sur les 105 révisions rapportées, 3,5 positions sur cinq en moyenne restent dans le portefeuille d’un mois à l’autre. Pourquoi vendre puis racheter ces positions ? La règle publiée le demande. Pour en mesurer le coût, le programme sait aussi passer seulement les différences de quantités (`liquidate=0`). À cibles identiques, la rotation annuelle descend de 23,6 à 9,0 et les frais annuels de 0,27 % à 0,14 % du capital initial. La rotation est ainsi divisée par 2,6 et les frais presque par deux, pour environ 0,1 point de croissance annualisée en plus (8,59 % au lieu de 8,48 %).

Aucun mois ne se termine entièrement en liquidités à la suite du classement. Huit sélections comprennent au moins un score négatif. QQQ figure dans 70 sélections, SPY dans 53, GLD dans 52 et AIA dans 43. TLT et IEF y entrent 17 et 10 fois.

| Essai | Sharpe | CAGR | Pire baisse | Rotation / an | Frais / an | Ordres |
|-----|--------|------|-------------|---------------|------------|--------|
| 676 | 0,675 | 8,48 % | −22,72 % | 23,6 | 0,27 % | 1 035 |
| 676, frais doublés | 0,658 | 8,23 % | −22,76 % | 23,6 | 0,54 % | 1 035 |
| 676, `liquidate=0` | 0,683 | 8,59 % | −22,74 % | 9,0 | 0,14 % | 646 |
| 676, fenêtre de la fiche (2021-10-01 → 2026-09-30) | 0,776 | 9,58 % | −12,15 % | 23,3 | 0,25 % | 585 |
| SPY détenu | 0,785 | 13,92 % | −33,61 % | 0,11 | 0,00 % | — |
| 60/40 SPY/IEF | 0,815 | 8,87 % | −21,19 % | 0,32 | 0,02 % | — |

Les mesures utilisent un taux sans risque nul sur les valeurs à la clôture. Du 1er janvier 2018 au 25 septembre 2026, la version de référence affiche un Sharpe de 0,675 contre 0,785 pour SPY et 0,815 pour le 60/40 **SPY/IEF**. Son recul maximal de 22,72 % dépasse aussi celui du 60/40 (21,19 %). Les séries des [deux témoins](../FourSleeve774Benchmarks/main.py) ont été réutilisées sur les mêmes dates, avec les mêmes conventions de frais et de révision. Elles viennent de l’évaluation #18904 ([PR #19139](https://github.com/jsboige/CoursIA/pull/19139)) et n’ont pas été relancées.

La règle de verdict a été inscrite sur [#19174](https://github.com/jsboige/CoursIA/issues/19174) avant le premier backtest.

| Comparaison | Différence de Sharpe | p Holm | IC 95 % | Verdict |
|-------------|----------------------|--------|---------|---------|
| 676 − SPY détenu | −0,110 | 1,000 | [−0,600 à 0,347] | `NO BEATS` |
| 676 − 60/40 SPY/IEF | −0,140 | 1,000 | [−0,638 à 0,358] | `NO BEATS` |

<details>
<summary>Lire les contrôles statistiques et comparer les périodes</summary>

Les 2 194 rendements journaliers sont alignés sans séance manquante. Les intervalles proviennent de 10 000 tirages circulaires par blocs de 21 séances, avec la graine 18921. Les deux écarts de Sharpe sont négatifs sur la période complète et les intervalles comprennent zéro. Le verdict `NO BEATS` laisse ouverte l’ampleur réelle de l’écart.

| Condition | 676 − SPY | 676 − 60/40 |
|-----------|-----------|-------------|
| Frais doublés | −0,128 | −0,157 |
| Sous-période 2018-2020 | −0,371 | −0,637 |
| Sous-période 2021-2023 | −0,013 | +0,225 |
| Sous-période 2024 → 2026-09-25 | −0,117 | −0,110 |

Sur 2021–2023, la rotation devance le 60/40. Cet avantage ponctuel disparaît sur les deux autres sous-périodes. La grille prévue avec trois ou sept titres, sans saut ou à poids égaux (`top` 3 et 7, `skip=0`, `weights=equal`) exigeait au moins une probabilité corrigée de Holm sous 0,05. Le test principal donne 1,000 contre les deux références. La grille n’a donc pas été exécutée : elle ne pouvait plus changer le verdict.

Les corrélations hebdomadaires, sur la fenêtre principale, sont de 0,76 avec `vt2` et de 0,73 avec `aw` (paniers proxys du projet compagnon de #18904), et de 0,73 avec [la stratégie 774](../FourSleeve774/README.md). Les Sharpe correspondants atteignent 1,048, 1,033 et 0,978. Le [relevé détaillé](https://github.com/jsboige/CoursIA/issues/19174#issuecomment-5985904599) donne les probabilités brutes et les séries utilisées.

</details>

## Fichiers et exécution des ordres

Dans [`_rebalance`](main.py), avec `liquidate=1`, supposons que le portefeuille possède sept parts et en vise dix. Le calcul d’ajustement renvoie trois. Si la vente des sept parts est déjà demandée mais attend encore la clôture, racheter seulement trois parts laisserait sept parts manquantes. La méthode fixe donc **la quantité entière à reprendre**, sept plus trois, avant de demander la vente. En données journalières, les ventes puis les achats passent à la même clôture. Les premiers essais, qui appelaient `set_holdings` après `liquidate()` et ne rachetaient que l’écart, ont été écartés de la mesure. Le défaut est documenté sur #19174.

## Exécution et paramètres

Dans un [environnement LEAN](../../GETTING-STARTED.md), ouvrez le projet et renseignez `start` et `end` au format `AAAA-MM-JJ`. Pour la comparaison principale, utilisez `2018-01-01` et `2026-09-25`. Le capital initial est de 100 000 dollars.

| Paramètre | Défaut | Rôle |
|-----------|--------|------|
| `start`, `end` | aucun (obligatoires) | bornes de la fenêtre, suivant le [contrat du rejeu en ombre](../../ML-Training-Pipeline/shadow/README.md) (#18923) |
| `fee_mult` | 1 | multiplicateur des frais (2 = frais doublés) |
| `top` | 5 | nombre d'ETF retenus |
| `skip` | 21 | saut, en séances, avant chaque taux de variation (0 = sans saut) |
| `liquidate` | 1 | `1` pour tout vendre puis racheter · `0` pour ne traiter que les écarts |
| `weights` | `invvol` | `invvol` (inverse de la volatilité) ou `equal` (poids égaux) |

À chaque clôture de SPY, le graphique `shadow` répartit la valeur sur `e0` à `e4`, enregistre les frais cumulés rapportés au capital de départ (`fees`) et additionne les montants échangés rapportés à la valeur du portefeuille (`turnover`). Les mesures (Sharpe à taux sans risque nul, CAGR, pire baisse, rotation annuelle) se calculent sur ces séries, pas sur les statistiques du rapport QuantConnect.

Le [registre de suivi](../../ML-Training-Pipeline/shadow/registry.json) (#18923) identifie la configuration figée le 5 octobre 2026 sous `mhm676` : le code est gelé à la date du verdict, sans paramètre. Dans les [relevés successifs](../../ML-Training-Pipeline/shadow/passes.csv), le passage du 26 octobre couvre 14 jours et celui du 2 novembre en couvre 19 : tous deux restent sans transaction, le premier rendez-vous mensuel du code n’étant pas encore atteint. Le passage du 1er décembre couvre 40 jours avec un Sharpe net de −0,6999. Ces premières observations couvrent une période bien trop courte pour départager les stratégies.

## Références et limites de la reproduction

La [discussion de la stratégie 676](https://www.quantconnect.com/forum/discussion/21181/) accompagne la fiche *Multi-Horizon ETF Momentum Rotation Strategy*, version 1.1.0 du 1er octobre 2026 (auteur affiché : Jon Thibodeaux). Le code du projet publié (`34803853`) n’était pas accessible (`files/read` répondait « You do not own this project »), et la page de la discussion ne rend pas son contenu sans navigateur. Aucune ligne du code d’origine n’est donc reprise. Cette réimplémentation suit la description publique de la fiche, lue par l’API publique `POST /api/v2/strategies/read`. La fiche nomme cinq ajouts, UUP, FXF, AIA, DBA et RLY. Le choix des quinze autres fonds reste une hypothèse. Un écart avec les chiffres de la fiche peut venir de ces choix, en particulier de l’univers, et pas seulement de la règle : il est rapporté, il ne sert pas de verdict.

<details>
<summary>Retrouver les vingt fonds et les conventions de calcul</summary>

Aux cinq ajouts s’ajoutent SPY, QQQ, IWM et VNQ pour le marché américain, EFA, EEM, EWJ et VGK pour les autres marchés, TLT, IEF, SHY, LQD et TIP pour les obligations, GLD et DBC pour les matières premières. La volatilité utilise l’écart-type d’échantillon (`ddof=1`). Les dollars non investis ne rapportent rien. Les frais suivent le modèle du courtier (`InteractiveBrokersFeeModel`), mis à l’échelle par `fee_mult`. Dans les simulations rapportées, faute de prix connu à 10 h au premier rendez-vous, le premier investissement attend le mois suivant, comme chez les témoins.

Sur les cinq ans supposés de la fiche, du 1er octobre 2021 au 30 septembre 2026, la simulation donne 9,58 % de croissance annualisée et −12,15 % de recul contre 8,07 % et −15,6 % publiés. Sans connaître l’univers et les conventions d’origine, on ne peut attribuer cet écart à la règle.

</details>

[Comparer avec quatre horizons sans saut](../AssetClassMomentum-QC/README.md) · [Retour aux projets](../README.md)
