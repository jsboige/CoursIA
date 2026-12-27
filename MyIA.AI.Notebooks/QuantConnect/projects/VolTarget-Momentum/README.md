# VolTarget-Momentum — pourquoi commencer par des obligations ?

[↑ Projets QuantConnect](../README.md) · [Cibler la volatilité d’un fonds](../Cloud-VolTargeting/README.md) · [Comparer des portefeuilles](../Paradox46Benchmarks/README.md)

Le 2 janvier 2015, les six fonds en compétition sont écartés. Le portefeuille place tout son capital en BND. Un mois plus tard, il demande 50 % sur SPY et 100 % sur TLT. Comment passe-t-on en une seule décision d’un refuge obligataire à une exposition de **150 % du capital** ?

Le premier mois fournit la clé du second. Les indicateurs de tendance n’ont pas encore assez de données en janvier. En février, ils peuvent sélectionner des fonds, mais le risque qui détermine la taille des nouvelles positions est toujours celui du portefeuille détenu en janvier.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Reconstituez [le classement](#objectif--du-classement-à-la-taille) puis [le passage des ordres](#exécution--quand-un-achat-est-refusé). Pour évaluer la sélection et la cible de risque séparément, consultez [les comparaisons](#résultats--deux-fenêtres-de-marché).

## Objectif — du classement à la taille

Au début de chaque mois, le programme examine SPY, EFA, EEM, TLT, GLD et DBC, six fonds risqués d’une classe multi-actifs (actions, obligations, matières premières), avec BND comme refuge défensif. Il faut une moyenne mobile de 200 séances disponible, une dernière clôture au-dessus de cette moyenne et un rendement positif sur environ six mois. Le programme classe les fonds retenus selon leur rendement sur douze mois. Les deux horizons utilisent respectivement 126 et 252 clôtures.

| Fonds retenus | Allocation de départ | Ce qu'on y apprend |
|---|---|---|
| Aucun | 100 % en BND | Le journal indique `BEAR` même lorsque les indicateurs sont simplement indisponibles. |
| Un | 25 % sur le fonds et 75 % en BND | Après mise à l’échelle de la ligne risquée, BND reçoit le complément. |
| Deux | Deux tiers au premier, un tiers au second | Le rang fixe le rapport des poids, quelle que soit la distance entre les deux rendements. |
| Trois ou plus | Parts proportionnelles aux rangs décroissants, par exemple 3, 2 et 1 | Chaque candidat conserve une place. La somme des poids risqués vaut un avant ajustement. |

Le préchauffage de 280 jours calendaires n’a fourni que 194 séances lors des deux démarrages étudiés. Le 2 janvier 2015 comme le 2 janvier 2025, aucune moyenne n’est prête. Le 2 février 2015, le portefeuille encore investi en BND présente une volatilité estimée de 3,2 %. Le rapport de la cible de 15 % à ces 3,2 % dépasse la borne de 1,5. Les deux tiers de TLT deviennent 100 % et le tiers de SPY devient 50 %.

## Fichiers et paramètres

[`main.py`](main.py) contient la sélection (`rebalance`), la mesure du risque (`_get_portfolio_vol`) et les témoins (`_rebalance_reference`). [La configuration](config.json) identifie le projet 30784745. Dans un [espace LEAN](../../GETTING-STARTED.md), lancez `lean backtest "VolTarget-Momentum"` depuis le dossier des projets. Le compte sur marge démarre avec 100 000. Les dates par défaut sont `start_date=2015-01-01` et `end_date=2025-01-01`. Les trois paramètres de la mesure #22923 sont `mode`, `start_date` et `end_date` (format `AAAA-MM-JJ`, valeurs par défaut les dates codées).

Gardez le même modèle de courtage et changez uniquement `mode`. Comparez `strategy` à `spy` et `6040`, qui détiennent respectivement SPY seul et le mélange de 60 % de SPY et 40 % de BND. Pour isoler le rôle des règles, `ew7` répartit le capital à parts égales entre les sept fonds et `novt` garde le classement avec un multiplicateur fixé à un. Les sept fonds, BND compris, sont déjà abonnés par le code : aucun mode n’ajoute d’abonnement.

## Exécution — quand un achat est refusé

À l’ouverture de SPY, le graphique `shadow` enregistre la valeur du compte. Les références envoient leurs cibles à 9 h 31, la stratégie à 10 h, heure de New York, soit trente minutes après l’ouverture. Dans les simulations journalières rapportées, les ordres sont exécutés à la clôture : tous partent en `MarketOnClose`. Le filtre de tendance lit la clôture de la veille. Le contrôle de marge d’un achat peut intervenir avant l’exécution des ventes qui le financent, et impute alors la marge des achats déjà acceptés ce jour-là.

Le 1er septembre 2015 et le 1er novembre 2018, un refus sur BND (cible 100 %, régime `BEAR`) avait ainsi laissé le portefeuille entièrement liquide jusqu’au mois suivant. Désormais, `on_order_event` mémorise le symbole et la date d’un ordre invalide (statut `Invalid`). À la séance suivante, `_resend_refused` redemande le poids en vigueur par `set_holdings`, selon un protocole posé avant les runs (#20523). Cherchez `RETRY` dans le journal pour retrouver le décalage entre cible et position.

<details>
<summary>Comparer les mesures avant et après le renvoi des ordres</summary>

| Fenêtre | Achats refusés | Renvoyés et remplis | Sharpe | Rendement annuel composé | Pire baisse |
|---|---|---|---|---|---|
| 2015-01-01 → 2025-01-01 | 11 avant, 13 après | 0 avant, 13 après | 0,470 → 0,441 | 10,55 % → 10,13 % | 21,1 % → 20,8 % |
| 2025-01-01 → 2026-07-10 | 1 avant, 1 après | 0 avant, 1 après | 1,051 → 1,072 | 28,19 % → 28,84 % | 10,2 % → 10,1 % |

Le renvoi réduit à une séance l’écart observé lors de ces essais. Il peut aider ou pénaliser le rendement selon la trajectoire de la ligne manquante. En février 2025, par exemple, la cible de GLD était de 50 %. La deuxième fenêtre de cet essai va jusqu’au 10 juillet 2026, neuf jours après la fin de la comparaison qui suit.

</details>

## Résultats — deux fenêtres de marché

Le Sharpe ci-dessous est calculé à taux sans risque nul sur les valeurs à l’ouverture. La règle retenue demande une avance significative face aux deux références après correction de Holm au seuil de 0,05. Un Sharpe inférieur à celui de SPY suffit pour classer l’essai `NO BEATS`. Les autres cas restent indécis (`INCONCLUSIVE`). Le protocole a été écrit dans #22923 avant le premier backtest, sur le modèle de #21594, repris par #22828 et #22869. Les deux références du verdict, SPY détenu et le 60/40 (SPY 60 %, BND 40 %), tournent dans le même algorithme que la stratégie, sous le même modèle de courtage. Les fenêtres sont coupées au 1er janvier 2025, date de fin du code.

| Fenêtre | Séances | Sharpe stratégie (taux nul) | SPY détenu (taux nul) | 60/40 (taux nul) | p Holm (Ledoit-Wolf, SPY / 60/40) | Verdict |
|---|---|---|---|---|---|---|
| 1, 2015-01-02 → 2024-12-31 | 2516 | 0,713 | 0,786 | 0,802 | 1,0 / 1,0 | **NO BEATS** |
| 2, 2025-01-02 → 2026-07-01 | 374 | 1,508 | 1,080 | 1,224 | 1,0 / 1,0 | **INCONCLUSIVE** |

Sur 2015–2024, le Sharpe est inférieur à celui des deux témoins. L’intervalle à 95 % de l’écart avec SPY s’étend de −0,66 à +0,53. Le classement s’inverse sur les 374 séances suivantes, mais l’intervalle devient encore plus large, de −1,41 à +2,02. Aucune des deux fenêtres n’établit une amélioration significative. La première recouvre au moins en partie la période de conception de la stratégie.

<details>
<summary>Retrouver les statistiques natives, les identifiants et les mesures antérieures</summary>

Les Sharpe de la plateforme reposent sur ses séries quotidiennes et son taux sans risque. Le rendement annuel composé (CAGR) et la pire baisse permettent de comparer croissance et pertes sur la même période.

| Fenêtre | Mode | Sharpe QC (taux de QC, autre échelle) | CAGR | Pire baisse | Volatilité annuelle (QC) | Ordres | Backtest |
|---|---|---|---|---|---|---|---|
| 1 | stratégie | 0,441 | 10,13 % | 20,8 % | 12,6 % | 488 | `56646b0e63c81276b74d6d89c2007fdd` |
| 1 | SPY détenu | 0,533 | 12,97 % | 33,7 % | 14,6 % | 1 | `686a3baca1c4fe271d840e4740031c1f` |
| 1 | 60/40 | 0,442 | 8,41 % | 21,7 % | 9,0 % | 201 | `e267340331387e61d8c9bb1587f677fd` |
| 1 | 7 ETF à poids égal | 0,210 | 5,12 % | 19,3 % | 7,9 % | 534 | `30db40ef963550c03440fcd1a9ffaf78` |
| 1 | multiplicateur fixé à 1 | 0,372 | 7,75 % | 15,1 % | 9,7 % | 442 | `b98f9d2b7db1ad91d5855a7edc6d4dc9` |
| 2 | stratégie | 1,037 | 28,13 % | 10,1 % | 15,4 % | 91 | `d02adf2774364975e61413990edbbd96` |
| 2 | SPY détenu | 0,665 | 18,96 % | 18,7 % | 14,7 % | 2 | `7b557e7e152bb3fda75455447fdeeb96` |
| 2 | 60/40 | 0,590 | 13,37 % | 11,2 % | 9,1 % | 30 | `f2212fa820dad1637760f5000ce3ef56` |
| 2 | 7 ETF à poids égal | 1,127 | 20,34 % | 8,0 % | 8,8 % | 83 | `d2bb8dc6991fc742e41400e5987299b2` |
| 2 | multiplicateur fixé à 1 | 0,922 | 21,99 % | 9,3 % | 12,4 % | 71 | `592b179ab5e45225430cf52be0f2b391` |

Sur la première fenêtre, le programme instrumenté du projet 38520062 (`6144b57d3390d3b946e1e0e1877e1af2`) retrouve les 488 ordres du témoin du projet 38520056 (`d82bc1c1fe30846bf5f41b21948b0e07`), ainsi que les 27 statistiques de la plateforme et les huit statistiques d’exécution. Contrôle d’innocuité : tenu. Les deux runs tournent en mode `strategy` sur la fenêtre codée (2015-01-01 → 2025-01-01) et ont été lancés le même jour : 488 ordres sur 488, sans écart de date, de symbole ni de quantité.

Le backtest de la fenêtre 2 va jusqu’à sa date codée : sa dernière séance est le 1er juillet 2026, et la coupure d’environ 90 jours que les nœuds QC utilisés appliquent à la fin des backtests ne l’a pas atteinte. Ses deux références reproduisent celles des mesures #22828 et #22869 sur la même fenêtre, lancées dans d’autres algorithmes : mêmes Sharpe à taux nul (1,080 et 1,224) et mêmes statistiques QC.

La description du programme distingue la mesure actuelle de la v5 historique, dont le Sharpe de 0,651 et le rendement annuel de 14,72 % n’ont pas été reproduits. La docstring classe six versions (« v6 : marginal ») sans dire sur quelle fenêtre, et cet écart n’est pas instruit ici. Un autre bilan antérieur au renvoi des achats indiquait 0,500 de Sharpe, 11,12 % de rendement annuel, 21,2 % de baisse et 9,45 % de Sharpe probabiliste : c’est l’ancienne ligne du [registre des stratégies](../../../../docs/qc/qc-strategies-status.md), qui date d’avant #20523. Pour le code actuel sur cette période, les valeurs à retenir sont 0,441 de Sharpe, 10,13 % de rendement annuel et 20,8 % de baisse.

</details>

## Approfondissements — Licence et Master

### Quel risque sert à régler le levier ?

Le calcul additionne les variances des rendements journaliers des positions détenues sur les 60 dernières séances, chacune multipliée par le carré du poids courant. Il multiplie la racine du résultat par celle de 252. Les covariances entre fonds sont absentes. Une hausse simultanée de leurs corrélations peut donc modifier le risque réel sans changer la mesure utilisée.

Dès qu’un candidat risqué est retenu et que la volatilité estimée dépasse 1 %, le rapport entre la cible de 15 % et cette estimation est borné entre 0,3 et 1,5. Avec un seul candidat au plafond, le programme lui attribue 37,5 % et laisse 62,5 % en BND. Avec plusieurs candidats, il peut emprunter. Le 3 février 2025, les 5,3 % de volatilité estimée de BND ont ainsi conduit à viser 150 % répartis entre DBC, EEM, EFA, GLD et SPY.

Le graphique d’exposition (`Exposure`, dans Lean) dépasse 100 % sur 2 943 des 3 654 points de la première fenêtre (80,5 %) et 388 sur 548 dans la seconde (70,8 %). Les maxima sont 1,566 le 30 octobre 2018 et 1,495 le 3 décembre 2025. Avec `novt`, ils valent 1,032 et 0,998. Le premier dépasse encore un sur 11,5 % des points, sans explication établie. **La comparaison à taux nul ne déduit aucun coût d’emprunt.**

### Retirer le multiplicateur puis retirer le classement

| Fenêtre | Diagnostic | Sharpe du diagnostic (taux nul) | Écart stratégie − diagnostic | Intervalle bootstrap 95 % | p Holm (Ledoit-Wolf) | Corrélation | Lecture |
|---|---|---|---|---|---|---|---|
| 1 | 7 ETF à poids égal | 0,577 | +0,136 | −0,36 à +0,64 | 1,0 | 0,60 | question ouverte |
| 1 | multiplicateur fixé à 1 | 0,700 | +0,013 | −0,09 à +0,12 | 1,0 | 0,98 | question ouverte |
| 2 | 7 ETF à poids égal | 1,865 | −0,357 | −1,31 à +0,46 | 1,0 | 0,87 | rien de mesurable |
| 2 | multiplicateur fixé à 1 | 1,472 | +0,036 | −0,25 à +0,34 | 1,0 | 0,98 | question ouverte |

Un levier constant et sans coût multiplie la moyenne et l’écart type des rendements par le même facteur. Que reste-t-il quand le levier varie ? Face à `novt`, la différence de Sharpe est de +0,013 puis +0,036, avec une corrélation de 0,98. Sur la première fenêtre, la croissance annuelle passe de 7,75 % à 10,13 % et la volatilité de 9,7 % à 12,6 %. La contribution du calendrier d’exposition reste incertaine.

En remplaçant aussi la sélection par sept parts égales, on obtient 1,865 de Sharpe sur la seconde fenêtre. Les fonds disponibles suffisent donc à produire un résultat élevé sur cette période. La comparaison ne permet pas de l’attribuer au classement.

## Sources et méthode

[Le programme de tests appariés](../Paradox46Benchmarks/significance.py) rapproche l’écart de Sharpe de Ledoit-Wolf, le bootstrap stationnaire et l’écart de moyennes de Newey-West. Par fenêtre, les six p-valeurs associées aux deux références reçoivent une correction de Holm commune. Les deux diagnostics ont leur propre correction. La [documentation de la plateforme](https://www.quantconnect.com/docs/) permet de vérifier les conventions de compte et d’exécution.

Prédictions écrites avant la mesure : contrôle d’innocuité tenu, juste ; fenêtre 1 sans écart significatif contre l’une ou l’autre référence, donc `INCONCLUSIVE` ou `NO BEATS`, juste (`NO BEATS`) ; diagnostic `ew7` sur la fenêtre 1 avec un Sharpe de la stratégie supérieur sans écart significatif, juste ; diagnostic `novt` sur la fenêtre 1 sans écart significatif, juste, avec un signe positif non prédit ; fenêtre 2 : pas de prédiction.
