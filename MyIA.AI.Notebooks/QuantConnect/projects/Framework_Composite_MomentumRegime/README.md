# Momentum et régimes de marché — deux décisions pour une seule ligne SPY

[↑ Projets QuantConnect](../README.md) · [Carnet de recherche](quantbook.ipynb) · [Version anglaise](README.en.md) · [Corrélations entre stratégies](../Alpha-Correlation-Analysis/README.md)

Sur un capital de 100 000, une première stratégie veut investir ses 60 000 dans SPY. La seconde consacre 70 % de ses 40 000 au même fonds et le reste à QQQ. La ligne SPY doit-elle valoir **28 000 ou 88 000** ?

La réponse dépend d’une information que l’on risque de perdre en regroupant les demandes par titre. Il faut connaître l’auteur de chaque signal pour distinguer une nouvelle décision de la première stratégie d’une décision de la seconde qui vient s’y ajouter.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Refaites [l’addition des deux budgets](#objectif--construire-une-cible-par-titre), puis observez [les règles des deux stratégies](#fichiers--les-deux-sources-de-signaux). Les [résultats](#résultats--le-rendement-par-unité-de-risque) séparent l’effet sur l’exposition et la comparaison avec les témoins.

## Objectif — construire une cible par titre

Un modèle de signal, ou *alpha*, émet une prévision (`Insight`) par titre. Le modèle de construction de portefeuille (PCM) transforme ces prévisions en fractions du capital. La règle retenue à cette étape suffit à changer la quantité de liquidités du compte.

| Dans l’exemple | SPY | QQQ | Liquidités |
|---|---:|---:|---:|
| Budget de SectorMomentum, entièrement sur SPY | 60 000 | 0 | 0 |
| Budget de RegimeSwitching, partagé à 70/30 | 28 000 | 12 000 | 0 |
| `base`, seul le dernier signal par symbole arrive au constructeur | 28 000 | 12 000 | 60 000 |
| `intent`, les deux budgets sont additionnés | 88 000 | 12 000 | 0 |

Les deux modèles peuvent émettre le même jour. Le second, RegimeSwitching, couvre tous les fonds du premier. Dans l’expérience en mode `base`, les signaux du premier modèle ont disparu des 403 appels observés. L’exposition brute moyenne est tombée à 0,40. La corrélation hebdomadaire avec RegimeSwitching seul atteint 1,00 et l’écart de Sharpe vaut +0,001 [−0,012 à +0,016]. Le liquide atténue les pertes comme les gains.

Le [constructeur partagé](../SharedPCM/pouches_pcm.py) en mode `intent` retrouve la dernière prévision active de chaque **couple titre et modèle**. Une instruction `FLAT` annule ainsi la contribution de sa propre stratégie. Le constructeur additionne ensuite les contributions par titre et renvoie à LEAN une seule cible pour SPY. C’est le réglage par défaut du projet.

## Fichiers — les deux sources de signaux

Dans [`alpha_models.py`](alpha_models.py), SectorMomentum compare chaque mois SPY, IEF et GLD. Les horizons de 21, 63, 126 et 252 séances pèsent respectivement 40 %, 20 %, 20 % et 20 % dans le score. Si SPY arrive premier, il lui faut encore un score positif et un cours supérieur à sa moyenne mobile simple sur 200 séances. À défaut, le modèle cherche la meilleure solution parmi IEF et GLD.

RegimeSwitching réexamine son allocation au changement de mois et au changement de régime. Le cours de SPY et sa moyenne sur 50 séances sont comparés à la moyenne sur 200 séances. Les poids suivants s’appliquent à l’intérieur de sa poche de 40 %.

| Situation | Affectation du budget de RegimeSwitching |
|---|---|
| Cours et moyenne courte au-dessus de la moyenne longue | Le meilleur momentum ajusté du risque entre SPY et QQQ reçoit 70 %, l’autre 30 %. |
| Hors hausse, avec survente (indice de force relative inférieur à 30) | Les fonds survendus se partagent 30 %. GLD et IEF reçoivent chacun 35 %. Une position risquée qui ne remplit plus le critère doit être annulée. |
| Cours et moyenne courte en dessous de la moyenne longue, sans survente | GLD et IEF à 50 % chacun. |
| Autres cas sans survente | SPY à 30 %, GLD et IEF à 35 % chacun. |

[`main.py`](main.py) prépare les indicateurs sur 252 séances et configure le constructeur avec un intervalle de 31 jours. Si les deux modèles se replient ensemble sur les fonds défensifs, la même addition peut concentrer les positions sur IEF ou GLD.

### Lire le carnet avant de comparer les simulations

[`quantbook.ipynb`](quantbook.ipynb) affiche 7 741 observations au chargement puis 3 717 jours de marché. Vérifier la couverture de chaque fonds séparément. Le carnet donne, pour un partage 55/45, un Sharpe de 0,613, une croissance annualisée de 10 % et une pire baisse de −24 %. Pour 60/40, les valeurs sont 0,596, 9,9 % et −25,1 %.

Le calcul applique le signal au rendement du jour même, avec un risque d’anticipation. Le compteur `rebal_freq` ne pilote pas les poids. Le calcul simplifié de l’indice de force relative et les poids fixes en hausse diffèrent également des règles de l’algorithme. Avant de choisir une proportion, décaler les signaux d’une séance et vérifier sur quelles dates les positions changent réellement.

## Résultats — le rendement par unité de risque

La [mesure du 22 octobre 2026](https://github.com/jsboige/CoursIA/issues/21349#issuecomment-6329681428) utilise la révision `7a2d9b84f0`, avec frais IBKR, sur les 2 894 séances du 2 janvier 2015 au 9 juillet 2026. Le Sharpe est recalculé à taux sans risque nul sur les valeurs de clôture. Le rapport standard de QuantConnect (QC) retranche un taux sans risque. Le CAGR exprime la croissance annuelle composée.

| Version | Sharpe | CAGR | Pire baisse | Rotation par an | Exposition brute moyenne |
|---------|--------|------|-------------|-----------------|--------------------------|
| `intent` (défaut) | 0,70 | 8,9 % | −28,3 % | 8,6 | 1,00 |
| SectorMomentum seul (`sm`) | 0,48 | 6,6 % | −32,5 % | 7,9 | 1,00 |
| RegimeSwitching seul (`rs`) | 0,87 | 11,9 % | −27,4 % | 9,7 | 1,00 |
| SPY détenu (`spy`) | 0,83 | 13,9 % | −33,7 % | 0,09 | 1,00 |
| 60 % SPY / 40 % IEF (`sixty40`) | 0,89 | 9,0 % | −21,1 % | 0,30 | 1,00 |

Le portefeuille combiné gagne 0,22 point de Sharpe face à SectorMomentum seul [+0,01 à +0,43] et cède 0,17 point face à RegimeSwitching seul [−0,52 à +0,17]. Ces deux comparaisons sont descriptives. Le test annoncé porte sur la détention de SPY et sur un portefeuille de 60 % de SPY et 40 % d’IEF. Ici les proportions 60/40 désignent des titres, alors que dans le composite elles désignent des stratégies.

| Candidate | Écart avec SPY [IC 95 %] | Écart avec le 60/40 [IC 95 %] | p Holm |
|-----------|--------------------------|-------------------------------|--------|
| `intent` | −0,13 [−0,60 ; +0,30] | −0,19 [−0,63 ; +0,24] | 1,00 |

Les deux écarts observés sont négatifs et les intervalles à 95 % incluent zéro. Le verdict est **`NO BEATS`**. Le calcul emploie 10 000 tirages de blocs circulaires de 21 séances et une correction de Holm sur les deux témoins. Le protocole réservait le doublement des frais et l’exploration des paramètres à un résultat significatif. Le mode `base` n’a pas été remesuré.

Sur les trois périodes, seule celle de 2023 à juillet 2026 donne une avance face aux deux témoins (+0,23 et +0,18). Le composite reste derrière en 2015–2018 et 2019–2022. En prolongeant l’ensemble jusqu’au 24 juillet 2026, on obtient −0,14 et −0,19. Ces dates comptent car la demande initiale allait au 30 septembre 2026, et le service écartait les 90 derniers jours. De plus, IEF a remplacé TLT en connaissance de la période. Celle-ci ne constitue pas un échantillon indépendant de ce choix.

## Exécution et contrôles

Joindre la bibliothèque [SharedPCM](../SharedPCM/README.md) au [projet configuré](config.json) `31243821` dans [l’environnement QuantConnect](../../GETTING-STARTED.md). Pour isoler l’effet du regroupement, commencer par deux simulations aux mêmes dates en faisant varier uniquement `mode`.

| Paramètre | Défaut | Description |
|-----------|--------|-------------|
| `mode` | `intent` | `intent` ou `base` pour les deux budgets, `sm` ou `rs` pour un seul à 100 %, `spy` ou `sixty40` pour les témoins |
| `sm_allocation` | 0.60 | Tranche SectorMomentum (0.60 = 60 %) |
| `rs_allocation` | 0.40 | Tranche RegimeSwitching (0.40 = 40 %) |
| `sm_weights` | 0.4,0.2,0.2,0.2 | Poids des horizons 1, 3, 6 et 12 mois dans le score de SectorMomentum |
| `rs_lookback` | 63 | Horizon du momentum de RegimeSwitching, en séances |
| `start`, `end` | 2015-01-01, 2025-12-31 | Dates du backtest (`AAAA-MM-JJ`) |
| `brokerage` | `ibkr` | `none` : modèle de courtier par défaut de Lean, sans le modèle de frais IBKR |
| `fee_mult` | 1 | Multiplicateur des frais du courtier (2 = frais doublés) |

Le graphique `shadow` suit valeur à la clôture, frais et rotation cumulés. Lire `Gross exposure` avec `Orders <ETF>`. Dans la première comparaison, GLD passe de 111 ordres en `base` à 203 en `intent`. Les compteurs `PCM calls`, `PCM calls with SM` et `SM UP reaching PCM` décrivent les appels et les signaux reçus **avant** reconstruction. Un compteur nul à cette étape est compatible avec une contribution effective de SectorMomentum.

## Références de calcul

<details>
<summary>Expliquer le passage de 0,83 à 0,70 sur les mêmes séances</summary>

Le projet `38257493` a été comparé au témoin `38257551` et à deux variantes intermédiaires (`38258154` et `38258197`). Le témoin `8207c650ab` reprend la série initiale sans écart quotidien supérieur à 0,01 %. Les mesures intermédiaires ont été ajoutées après lecture du résultat.

| Modification | Écart de Sharpe [IC 95 %] | Séances qui diffèrent de plus de 0,01 % |
|----------------|---------------------------|-----------------------------------------|
| Extraction du PCM partagé (`777f502a2a`) | 0,000 | 0 |
| Tranche de minuit et historique court (`e8a077acb0`) | −0,120 [−0,298 ; +0,040] | 483 |
| Annulation du signal résiduel en survente | −0,006 [−0,014 ; +0,000] | 23 |

La première différence tombe le 2 février 2015, une séance complète. Un avis de dividende seul à minuit pouvait déclencher une décision sur la clôture précédente et une exécution dès l’ouverture. Les modèles attendent désormais une barre de prix. La même révision allonge aussi la demande d’historique pour les séances écourtées. Le tableau ne sépare pas les deux contributions. Les intervalles restent compatibles avec un écart nul.

</details>

<details>
<summary>Retrouver la première comparaison, y compris le mode base</summary>

La [mesure du 7 octobre 2026](https://github.com/jsboige/CoursIA/issues/19740) sur le projet `37485593` utilise les mêmes 2 894 séances. Les résultats des modèles actifs ci-dessous précèdent les corrections de calendrier, d’historique et de survente.

| Version | Sharpe | CAGR | Pire baisse | Rotation par an | Exposition brute moyenne |
|---------|--------|------|-------------|-----------------|--------------------------|
| `intent` (défaut) | 0,83 | 10,6 % | −24,4 % | 7,8 | 1,00 |
| `base` (regroupement par symbole) | 0,90 | 5,0 % | −11,5 % | 3,8 | 0,40 |
| SectorMomentum seul (`sm`) | 0,63 | 8,9 % | −24,9 % | 6,7 | 1,00 |
| RegimeSwitching seul (`rs`) | 0,90 | 12,5 % | −27,5 % | 9,5 | 1,00 |
| SPY détenu (`spy`) | 0,83 | 13,8 % | −33,7 % | 0,09 | 1,00 |
| 60 % SPY / 40 % IEF (`sixty40`) | 0,88 | 8,9 % | −21,1 % | 0,29 | 1,00 |

| Candidate | Écart avec SPY [IC 95 %] | Écart avec le 60/40 [IC 95 %] | p Holm |
|-----------|--------------------------|-------------------------------|--------|
| `intent` | −0,00 [−0,47 ; +0,43] | −0,05 [−0,50 ; +0,37] | 1,00 |
| `base` | +0,08 [−0,29 ; +0,41] | +0,02 [−0,36 ; +0,38] | 0,72 |

Le verdict était déjà `NO BEATS`. Seule la période 2015–2018 favorisait `base` contre les deux témoins, seule la période 2023–2026 favorisait `intent`. Les écarts descriptifs de `intent` avec chaque stratégie isolée étaient de +0,20 [−0,03 à +0,43] pour SectorMomentum et −0,08 [−0,46 à +0,29] pour RegimeSwitching.

</details>

<details>
<summary>Comparer les ordres à minuit et à la clôture sur les deux témoins</summary>

La [vérification du 11 octobre 2026](https://github.com/jsboige/CoursIA/issues/20264#issuecomment-6103552152) part de `bb89b25ab5` sur la fenêtre du 1er janvier 2015 au 31 décembre 2025. Elle réserve le rééquilibrage mensuel des témoins à la première séance portant une barre de prix. Cette modification a ensuite été étendue aux deux modèles de signal.

| | `spy` avant | `spy` après | `sixty40` avant | `sixty40` après |
|---|---|---|---|---|
| Ordres datés de minuit, heure de New York | 1, sur 1 mois | 0 | 192, sur 101 mois | 0 |
| Ordres | 2 | 2 | 213 | 220 |
| Sharpe (QC) | 0,538 | 0,538 | 0,461 | 0,465 |
| CAGR | 13,46 % | 13,46 % | 8,73 % | 8,77 % |
| Pire baisse | −33,7 % | −33,7 % | −21,1 % | −21,1 % |
| Frais, part du capital initial | 0,004 % | 0,004 % | 0,215 % | 0,222 % |
| Backtest | `1beca6af` | `47c3a129` | `f6e7540d` | `2936bdba` |

Le déplacement maximal du Sharpe QC, 0,004, reste sous le seuil prévu de 0,05. Le [contrôle sur une période disjointe](https://github.com/jsboige/CoursIA/issues/20264#issuecomment-6109598714) porte sur les 131 dates du 2 janvier au 13 juillet 2026, borne effective pour une demande allant au 30 septembre.

| | `spy` avant | `spy` après | `sixty40` avant | `sixty40` après |
|---|---|---|---|---|
| Ordres | 2 | 2 | 13 | 13 |
| Ordres de minuit | 1 | 0 | 11 | 0 |
| Sharpe (QC) | 0,860 | 0,861 | 0,482 | 0,483 |
| CAGR | 19,08 % | 19,09 % | 10,43 % | 10,45 % |
| Pire baisse | −8,8 % | −8,8 % | −5,9 % | −5,9 % |
| Backtest | `4b8005f1` | `f3ca6eb1` | `443bc016` | `196a80fd` |

Au total, 12 ordres sur 15 partaient à minuit. Désormais tous partent à la clôture. Les écarts de Sharpe ne dépassent pas 0,001 (`NO DEGRADATION`).

</details>

<details>
<summary>Vérifier la migration vers le module partagé et situer les premières simulations</summary>

Le [contrôle du 26 octobre 2026](https://github.com/jsboige/CoursIA/issues/20188) compare la révision `54f9b9eec1` à la copie locale de `portfolio_construction.py` issue de `777f502a2a^` sur la période 2015–2025. B omet `watch_source="SectorMomentum"` et expose les deux compteurs sous les noms lus par le programme. Les valeurs sont relevées à minuit, préparation comprise.

| | A (module partagé) | B (ancienne copie) |
|---|---|---|
| Ordres | 676 | 676 |
| Valeurs relevées | 4 382 | 4 382 |
| Dernière valeur relevée | 238 628,49 | 238 628,49 |
| Sharpe (QC) | 0,353 | 0,353 |
| CAGR | 8,152 % | 8,152 % |
| Pire baisse | 28,3 % | 28,3 % |

Les empreintes des ordres et des valeurs concordent pour chacune des douze années relevées. Les 27 statistiques QC et les compteurs concordent aussi. Les traces `QC-traces/20188-nr/` sont externes au dépôt.

Les premières mesures sur 2015–2025 décrivaient un compte investi à 40 %.

| Métrique | Valeur |
|----------|--------|
| Sharpe Ratio | 0.185 |
| CAGR | 4.728 % |
| Net Profit | 66.272 % |
| Max Drawdown | 11.500 % |
| Total Orders | 520 |
| Win Rate | 73 % |
| Alpha | -0.008 |
| Beta | 0.218 |
| Sortino | 0.196 |

Le rejeu `readme` en mode `base` donne un Sharpe QC de 0,21, une croissance de 4,72 %, une pire baisse de 11,5 % et 522 ordres. Dans ce mode, passer à 80/20 ou à 90/10 augmente encore les liquidités.

L’ancien projet `28871239` indiquait pour 2023–2026 un Sharpe QC de 0,145, un ratio de Sharpe probabiliste (PSR) de 73,52 % et 183 ordres. Le rejeu `oos` du 1er janvier 2023 au 1er mai 2026 sur 834 séances donne 0,133, 2,5 % et 136 ordres. L’origine de cet écart reste à établir. Le PSR seul ne mesure pas l’avance sur une référence.

</details>
