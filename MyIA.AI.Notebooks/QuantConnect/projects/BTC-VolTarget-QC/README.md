# BTC-VolTarget-QC — quelle fraction du portefeuille garder en bitcoin ?

[↑ Projets QuantConnect](../README.md) · [Ciblage mensuel sur SPY](../Cloud-VolTargeting/README.md) · [Bitcoin comme indicateur de régime](../BitcoinRegimeGate-QC/README.md)

La volatilité du bitcoin passe de 30 % à 60 % en rythme annuel. Le portefeuille vise toujours 30 %. Il doit donc passer d’une exposition entière à une demi-position. Si le cours a déjà fait tomber la part du bitcoin à 53 %, la stratégie attend. À 57 %, elle essaie de vendre.

Pourquoi cette différence pour quatre points d’exposition ? Le projet permet de suivre le chemin d’une **cible théorique** jusqu’à l’ordre. Entre les deux interviennent une bande de tolérance, le solde du compte et la taille minimale que le programme accepte de négocier.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Reconstituez [la décision quotidienne](#objectif--tenir-un-budget-de-risque), puis [comparez la stratégie à la détention simple](#résultats--la-baisse-maximale-et-son-coût). Pour exploiter les traces, vérifiez [la version mesurée](#deux-versions-pour-une-même-fenêtre).

## Objectif — tenir un budget de risque

Le projet est un candidat de la ligue de stratégies (#19821), étudié dans l’issue #21143, où le protocole a été écrit avant tout backtest. L’hypothèse n’est **pas** un avantage directionnel. Les mesures de timing crypto du dépôt (cohorte BTC tranche 11, `BitcoinRegimeGate` #19929, `BTC-ETH-Rotation` #20189, momentum crypto transversal #20214) sont toutes `NO BEATS`. On teste ici le ciblage de volatilité : lisser le risque d’un actif volatil sans en prédire la direction, et fournir une poche aux pertes bornées, peu corrélée à un cœur en actions.

Le projet se distingue de `BitcoinRegimeGate-QC`. Là-bas, le bitcoin sert de **signal** pour répartir entre QQQ et SHY. Ici, il est l’**actif détenu**, et sa volatilité ne pilote que sa propre taille.

Le portefeuille détient BTCUSD au comptant et laisse le solde en dollars. Chaque nouvelle clôture fournit un rendement simple. La moyenne exponentielle de ses carrés donne plus de poids aux variations récentes, qu’elles soient positives ou négatives.

| Étape dans [le programme](main.py) | Calcul par défaut | Ce qu'on y apprend |
|---|---|---|
| `_ewma_vol` | 31 clôtures, 30 rendements et coefficient 2/31 | Repartir de zéro sur chaque fenêtre pour pondérer les carrés sans retrancher la moyenne. |
| `on_data` | Racine du moment pondéré multiplié par 365, puis 30 % divisés par cette volatilité | Tenir compte d’un marché ouvert tous les jours et borner le poids entre 0 et 100 %. |
| `_trim_to_target` et `_buy_sized_to_cash` | Agir à partir de cinq points d’écart, vendre l’excédent puis limiter l’achat à 99,5 % des liquidités | Distinguer une tentative de rééquilibrage d’un ordre réellement envoyé. |

En formule, avec `sigma_hat` la volatilité estimée : cible `w = clip(sigma_etoile / sigma_hat, 0, 1)`, `sigma_etoile = 30 %`, jamais de levier. Un ordre part seulement si `|w_cible − w_courant| ≥ 0,05`. La vente passe d’abord, puis l’achat est borné aux liquidités qui restent, mécanisme mesuré dans #20388.

Si `sigma_hat ≤ 0` (cours plats), la dernière cible subsiste. En l’absence de cible, le programme attend. Les quantités à vendre et à acheter sont arrondies à l’entier inférieur. Si le portefeuille vaut 100 000 dollars et le bitcoin 40 000 dollars, l’écart de sept points de l’exemple représente 7 000 dollars. La vente calculée porte sur **zéro bitcoin**. Le compteur de franchissements peut donc augmenter sans ordre. La marge de liquidités à l’achat repose sur le cours courant et laisse subsister le risque d’un changement de prix à l’exécution.

## Exécution sur une période explicite

Dans [`main.py`](main.py), les paramètres `start` et `end` sont obligatoires. Pour retrouver la période des mesures, indiquez `start=2016-01-01` et `end=2026-09-30`. Les autres paramètres sont `mode=base`, `fee_mult=1`, `sigma_etoile=30`, `vol_span=30` et `trade_band=0.05`. La cible s’exprime en pourcentage et la bande en fraction. Le capital initial est de 100 000 dollars. Les modes `base` et `hold-btc` tournent avec le modèle de courtier Bitfinex, les modes `spy` et `sixty40` avec celui d’IBKR ; `fee_mult` met les frais à l’échelle de la même façon partout.

### Fichiers et portefeuilles témoins

Faites varier `mode` à frais constants. `hold-btc` achète le bitcoin pour le conserver, `spy` conserve SPY et `sixty40` rééquilibre chaque mois 60 % de SPY et 40 % d’IEF. Le [script de comparaison](significance.py) apparie les dates des séries de valeur du portefeuille. Une journée de week-end peut figurer dans le premier couple sans être commune au second.

## Résultats — la baisse maximale et son coût

Dans la première version, le recul maximal du bitcoin détenu atteint 82,9 %. L’exposition variable le limite à 55,3 %. Les 27,6 points de baisse évités s’accompagnent d’un rendement annuel composé (CAGR) de 37,4 % contre 63,2 %. La perte maximale reste supérieure à la moitié du capital atteint au sommet.

| Mode | Sharpe | CAGR | Pire baisse | Profit total | Ordres |
|---|---|---|---|---|---|
| `base` | 1,259 | 37,4 % | 55,3 % | +2 951 % | 736 |
| `hold-btc` | 1,522 | 63,2 % | 82,9 % | +19 302 % | 1 |
| `spy` | 0,677 | 21,2 % | 46,1 % | +689 % | 3 |
| `sixty40` | 0,481 | 9,3 % | 21,3 % | +161 % | 205 |

Ces mesures de la plateforme concernent le projet 37950433, à frais du courtier (`fee_mult` = 1). L’essai initial du premier trimestre 2016 comptait 12 ordres, un gain de 6,05 % et une baisse maximale de 8,1 %. Il servait à vérifier les enregistrements.

## Approfondissements — Licence et Master

### Comparer sur les dates communes

Recalculer les Sharpe à taux nul sur les traces communes change la comparaison. Le script choisit une base de 365 ou 252 observations par an selon la densité du calendrier. Dans chaque ligne, le premier Sharpe appartient au témoin, le second à `base`. La différence est celle de `base` moins le témoin.

| Référence | Sharpe du témoin puis de la stratégie | Δ Sharpe | p brut | p Holm |
|---|---|---|---|---|
| `hold-btc` (3 925 barres) | 1,070 puis 1,098 | +0,028 | 0,417 | 0,834 |
| `sixty40` (3 632 barres) | 1,121 puis 1,145 | +0,024 | 0,488 | 0,834 |

Sur les deux comparaisons, la p-valeur ajustée par Holm atteint 0,834. **Verdict : `NO BEATS`.** Les différences sont positives, mais aucune n’atteint le seuil de 0,05 prévu pour ouvrir les essais de paramètres et de frais doublés, qui n’ont donc pas été lancés. Les écarts de Sharpe face au bitcoin détenu passent de +0,20 en 2016–2020 à −0,05 en 2021–2023 puis −0,10 de 2024 à septembre 2026 : l’avantage éventuel se concentre sur la seule première période.

La pente de la régression des rendements de la stratégie sur ceux du bitcoin vaut environ 0,46. C’est une estimation de sensibilité. Elle ne permet pas de compter les jours entièrement en liquidités. Pour mesurer la part moyenne effectivement détenue, le programme actuel cumule directement les poids dans `w_bar_num`. La corrélation hebdomadaire au 60/40 vaut +0,20 contre +0,18 pour le bitcoin détenu : ajuster la taille ne décorrèle pas mieux que la détention simple.

Le ciblage de volatilité fait donc ce qu’il annonce. Il **façonne le risque, il ne crée pas de rendement**. Sur cette fenêtre, la détention simple domine ce candidat. Pour un panier qui veut une poche en bitcoin, la bonne question est celle du budget de risque alloué, pas celle d’un avantage de timing.

<details>
<summary>Vérifier le tirage des blocs dans le test apparié</summary>

Le rééchantillonnage circulaire utilise des blocs de 21 observations, 10 000 tirages et la graine 18921. Les deux séries partagent les mêmes départs de blocs, choisis indépendamment et uniformément. Un ancien tirage systématique pouvait parcourir le cercle entier quand la longueur de la série était première avec 21 et ramener les probabilités à 0, 0,5 ou 1. Le calcul publié utilise le tirage corrigé : aucune p-valeur du verdict n’a été calculée avec la version défectueuse. Sur 15 paires indépendantes de même loi, les probabilités de contrôle allaient de 0,04 à 0,85, avec une moyenne de 0,458.

</details>

### Deux versions pour une même fenêtre

La première version du 17 octobre 2026 attendait 31 barres après chaque démarrage. Sur un mois, la simulation pouvait ainsi s’achever avant la première décision. Le premier passage du rejeu en ombre (#24153, contrat #18923) a été refusé pour cette raison et pour deux autres : le graphique ne portait ni `fees` ni `turnover`, et un passage lancé avant minuit en temps universel recevait une barre qui répétait la clôture de la veille. Depuis le 10 novembre, le programme demande `vol_span + 5` jours de préchauffage et désactive la répétition de la dernière clôture en l’absence de nouvelle barre.

| Version | Sharpe | CAGR | Pire baisse | Profit total | Ordres |
|---|---|---|---|---|---|
| 1 (gelée le 2026-10-17) | 1,259 | 37,4 % | 55,3 % | +2 951 % | 736 |
| 2 | 1,225 | 36,4 % | 55,7 % | +2 726 % | 751 |

Le graphique `shadow` répartit la valeur avant décision sur `e0` à `e4`. La v2 ajoute les frais cumulés rapportés au capital initial (`fees`) et les montants échangés rapportés à la valeur du portefeuille lors de chaque exécution (`turnover`). Retirer les cinq séries de cours évite de dépasser la limite de dix séries et de perdre `e0`. Les frais cumulés de la v2 représentent environ 5 % de la valeur finale.

**Le test apparié concerne la v1.** Aucun résultat équivalent n’est rapporté pour la v2. L’écart entre les deux lignes vient des corrections, la v2 négociant dès janvier 2016, et peut-être d’une révision des données entre les deux simulations. Rejouer la v1 le même jour les départagerait ; ce rejeu n’a pas été lancé. La v1, gelée à la date du verdict, reste inscrite au registre d’ombre mais ne peut produire aucun passage accepté. Le hors-échantillon s’accumule avec la v2, sans être choisi après coup. Les valeurs par défaut de `start` et `end` ont été retirées le 2026-11-11, car un backtest lancé sans elles tournait sur une période implicite. Le contrôle des dates explicites sur le projet 39243885 simule la période du 17 octobre au 10 novembre 2026. La version `btc-voltarget-v2` du 12 novembre correspond à la révision `fa1d63e`.

## Sources

- Moskowitz, Ooi, Pedersen, *Time Series Momentum* (2012, JFE 104(2)) : l’origine du constat entre volatilité et rendement qui motive le dimensionnement par le risque.
- Moreira et Muir, *Volatility-Managed Portfolios* (2017, JF 72(4)) : l’exposition gérée par la volatilité réalisée, mesurée sur des poches diversifiées.
- [Registre des séries](../../ML-Training-Pipeline/shadow/league_members.json), entrée `btc-voltarget`, pour retrouver la trace historique de comparaison.
