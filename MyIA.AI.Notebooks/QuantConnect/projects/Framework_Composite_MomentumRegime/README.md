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

Le défaut est corrigé par #19740. Avant d’appeler `determine_target_percent`, le `PortfolioConstructionModel` de LEAN ne garde que le signal actif le plus récent de chaque titre. Les deux modèles émettent le premier jour de bourse du mois. L’univers de SectorMomentum (SPY, IEF, GLD) est entièrement inclus dans celui de RegimeSwitching. RegimeSwitching, ajouté en second au `CompositeAlphaModel`, l’emporte donc sur chaque titre commun. Le comportement reste disponible sous `base` pour reproduire les chiffres antérieurs.

Le [constructeur partagé](../SharedPCM/pouches_pcm.py), importé par [`main.py`](main.py) sous le nom `MultiStrategyPouchesPCM`, attribue une part du capital à chaque modèle. En mode `intent`, il retrouve la dernière prévision active de chaque **couple titre et modèle**. Une instruction `FLAT` annule ainsi la contribution de sa propre stratégie. Le constructeur additionne ensuite les contributions par titre et renvoie à LEAN une seule cible pour SPY. C’est le réglage par défaut du projet depuis #19740.

## Fichiers — les deux sources de signaux

| Fichier | Rôle |
|---|---|
| [`main.py`](main.py) | Assemble les deux modèles avec `CompositeAlphaModel` et configure `MultiStrategyPouchesPCM`. |
| [`alpha_models.py`](alpha_models.py) | Classes `SectorMomentumAlpha` et `RegimeSwitchingAlpha`. |
| [`../SharedPCM/pouches_pcm.py`](../SharedPCM/pouches_pcm.py) | Constructeur de portefeuille par poches, importé par `main.py` (extraction #19821, brique 1). |
| [`quantbook.ipynb`](quantbook.ipynb) | Carnet de recherche du composite, sur les données natives QC, avant le backtest LEAN. |

Dans [`alpha_models.py`](alpha_models.py), SectorMomentum compare chaque mois SPY, IEF et GLD. Un commentaire du code explique le choix d’IEF à la place de TLT par la perte de valeur de TLT sur la période 2015-2026 : ce choix connaît donc la période qui sert ensuite à mesurer. Les horizons de 21, 63, 126 et 252 séances pèsent respectivement 40 %, 20 %, 20 % et 20 % dans le score. Si SPY arrive premier, il lui faut encore un score positif et un cours supérieur à sa moyenne mobile simple sur 200 séances. À défaut, le modèle cherche la meilleure solution parmi IEF et GLD.

RegimeSwitching réexamine son allocation au changement de mois et au changement de régime. Le cours de SPY et sa moyenne sur 50 séances sont comparés à la moyenne sur 200 séances. Les poids suivants s’appliquent à l’intérieur de sa poche de 40 %.

| Situation | Affectation du budget de RegimeSwitching |
|---|---|
| Cours et moyenne courte au-dessus de la moyenne longue | Le meilleur momentum ajusté du risque entre SPY et QQQ reçoit 70 %, l’autre 30 %. |
| Hors hausse, avec survente (indice de force relative inférieur à 30) | Les fonds survendus se partagent 30 %. GLD et IEF reçoivent chacun 35 %. Une position risquée qui ne remplit plus le critère doit être annulée. |
| Cours et moyenne courte en dessous de la moyenne longue, sans survente | GLD et IEF à 50 % chacun. |
| Autres cas sans survente | SPY à 30 %, GLD et IEF à 35 % chacun. |

[`main.py`](main.py) assemble les deux modèles dans un `CompositeAlphaModel`, prépare les indicateurs sur 252 séances et configure le constructeur avec un intervalle de 31 jours. Si les deux modèles se replient ensemble sur les fonds défensifs, la même addition peut concentrer les positions sur IEF ou GLD.

### Lire le carnet avant de comparer les simulations

[`quantbook.ipynb`](quantbook.ipynb) affiche 7 741 observations au chargement puis 3 717 jours de marché. Vérifier la couverture de chaque fonds séparément. Le carnet donne, pour un partage 55/45, un Sharpe de 0,613, une croissance annualisée de 10 % et une pire baisse de −24 %. Pour 60/40, les valeurs sont 0,596, 9,9 % et −25,1 %.

Le calcul applique le signal au rendement du jour même, avec un risque d’anticipation. Le compteur `rebal_freq` ne pilote pas les poids. Le calcul simplifié de l’indice de force relative et les poids fixes en hausse diffèrent également des règles de l’algorithme. Avant de choisir une proportion, décaler les signaux d’une séance et vérifier sur quelles dates les positions changent réellement.

## Résultats — le rendement par unité de risque

La re-mesure [#21349](https://github.com/jsboige/CoursIA/issues/21349#issuecomment-6329681428) du 22 octobre 2026 utilise la révision `7a2d9b84f0` de `main`, avec frais IBKR, sur les 2 894 séances du 2 janvier 2015 au 9 juillet 2026, sur QC Cloud. La fenêtre de verdict, la statistique et la règle sont celles de #19740, et le protocole a été écrit sur l’issue avant le premier backtest (commentaire `c.6329681428`). Le Sharpe est recalculé à taux sans risque nul sur les valeurs de clôture, par une analyse hors dépôt. Le rapport standard de QuantConnect (QC) retranche un taux sans risque. Le CAGR exprime la croissance annuelle composée.

Depuis #19740, les modèles de signaux ont reçu trois correctifs : la tranche de minuit sans barre (#20264) et l’historique court en demi-séance (#20286), dans un même commit, puis le signal du titre risqué non survendu laissé actif en survente (#21352). Toutes les versions de cette mesure ont tourné le même jour, sur les mêmes séances.

| Version | Sharpe | CAGR | Pire baisse | Rotation par an | Exposition brute moyenne |
|---------|--------|------|-------------|-----------------|--------------------------|
| `intent` (défaut) | 0,70 | 8,9 % | −28,3 % | 8,6 | 1,00 |
| SectorMomentum seul (`sm`) | 0,48 | 6,6 % | −32,5 % | 7,9 | 1,00 |
| RegimeSwitching seul (`rs`) | 0,87 | 11,9 % | −27,4 % | 9,7 | 1,00 |
| SPY détenu (`spy`) | 0,83 | 13,9 % | −33,7 % | 0,09 | 1,00 |
| 60 % SPY / 40 % IEF (`sixty40`) | 0,89 | 9,0 % | −21,1 % | 0,30 | 1,00 |

Le portefeuille combiné gagne 0,22 point de Sharpe face à SectorMomentum seul [+0,01 à +0,43] et cède 0,17 point face à RegimeSwitching seul [−0,52 à +0,17]. Ces deux comparaisons sont descriptives, hors correction de Holm. Additionner les tranches améliore SectorMomentum, pas RegimeSwitching. Le test annoncé porte sur la détention de SPY et sur un portefeuille de 60 % de SPY et 40 % d’IEF. Ici les proportions 60/40 désignent des titres, alors que dans le composite elles désignent des stratégies.

| Candidate | Écart avec SPY [IC 95 %] | Écart avec le 60/40 [IC 95 %] | p Holm |
|-----------|--------------------------|-------------------------------|--------|
| `intent` | −0,13 [−0,60 ; +0,30] | −0,19 [−0,63 ; +0,24] | 1,00 |

Les deux écarts observés sont négatifs et les intervalles à 95 % incluent zéro. Le verdict est **`NO BEATS`**. Le calcul emploie 10 000 tirages de blocs circulaires de 21 séances et une correction de Holm sur les deux témoins. Le protocole réservait le doublement des frais et l’exploration des paramètres à un résultat significatif. Le mode `base` n’a pas été remesuré.

Sur les trois périodes, seule celle de 2023 à juillet 2026 donne une avance face aux deux témoins (+0,23 et +0,18). Le composite reste derrière en 2015–2018 et 2019–2022. En prolongeant l’ensemble jusqu’au 24 juillet 2026, on obtient −0,14 et −0,19. Ces dates comptent car la demande initiale allait au 30 septembre 2026 : l’organisation QC utilisée retient les 90 derniers jours et a ramené la fin au 9 juillet, sans erreur. Toutes les versions ont tourné dans cette même organisation : les comparaisons portent sur les mêmes séances. De plus, IEF a remplacé TLT en connaissance de la période, comme signalé plus haut. La période ne constitue donc pas un échantillon indépendant de ce choix. Ce biais favorisait la candidate, ce qui renforce le `NO BEATS`.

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

Le graphique `shadow` porte la valeur du portefeuille à chaque clôture, les frais cumulés et la rotation cumulée (contrat du rejeu en ombre, #18923). Les statistiques `Orders <ETF>` comptent les ordres exécutés par titre et `Gross exposure` est l’exposition brute moyenne. Lire `Gross exposure` avec `Orders <ETF>`. Dans la première comparaison, GLD passe de 111 ordres en `base` à 203 en `intent`. Les compteurs `PCM calls`, `PCM calls with SM` et `SM UP reaching PCM` décrivent les appels et les signaux reçus **avant** reconstruction. Un compteur nul à cette étape est compatible avec une contribution effective de SectorMomentum : sous `intent`, `PCM calls with SM` reste à 0 par construction, puisqu’il compte les signaux reçus par `determine_target_percent`, avant reconstruction. L’addition se lit alors dans l’exposition brute (1,00) et dans les ordres sur GLD (203 contre 111 sous `base`).

## Références de calcul

<details>
<summary>Expliquer le passage de 0,83 à 0,70 sur les mêmes séances</summary>

Le projet `38257493` a été comparé au témoin `38257551` et à deux variantes intermédiaires (`38258154` et `38258197`). Le témoin `8207c650ab`, qui reprend le code de #19758 tel que fusionné et a été relancé le même jour, reproduit la série initiale sans écart quotidien supérieur à 0,01 %. Les données QC n’ont pas bougé ; l’écart vient du code. Deux exécutions ajoutées après lecture du verdict décomposent cet écart par commit, à titre descriptif.

| Modification | Écart de Sharpe [IC 95 %] | Séances qui diffèrent de plus de 0,01 % |
|----------------|---------------------------|-----------------------------------------|
| Extraction du PCM partagé (#21134, `777f502a2a`) | 0,000 | 0 |
| Tranche de minuit et historique court (`e8a077acb0`) | −0,120 [−0,298 ; +0,040] | 483 |
| Annulation du signal résiduel en survente (#21352) | −0,006 [−0,014 ; +0,000] | 23 |

La première différence tombe le 2 février 2015, une séance complète. Le correctif d’historique n’agit que si l’historique revient court, mesuré en demi-séance par #20286. Une part au moins de l’écart vient donc de la tranche de minuit : un avis de dividende seul pouvait déclencher une décision sur la clôture précédente et une exécution dès l’ouverture. Les modèles attendent une barre de prix. La même révision allonge aussi la demande d’historique pour les séances écourtées. Le tableau ne sépare pas les deux contributions. Les intervalles restent compatibles avec un écart nul. On ne peut donc pas affirmer que les correctifs ont dégradé la stratégie, seulement que les chiffres de #19740 ne décrivent plus le code.

</details>

<details>
<summary>Retrouver la première comparaison, y compris le mode base</summary>

La mesure [#19740](https://github.com/jsboige/CoursIA/issues/19740) du 7 octobre 2026 porte sur le projet `37485593`, dans une organisation éducative sponsorisée par QuantConnect. Elle utilise les mêmes 2 894 séances et les frais du courtier Interactive Brokers. Le protocole et la règle de verdict ont été fixés avant tout calcul. Les résultats des modèles actifs ci-dessous précèdent les corrections de calendrier, d’historique et de survente. La re-mesure #21349 remplace donc leurs lignes ; la ligne `base` et la discussion du choix du défaut restent celles du code de l’époque.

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

Le verdict était déjà `NO BEATS` pour `base` comme pour `intent` : aucun écart de Sharpe avec les références n’est significatif. Seule la période 2015–2018 favorisait `base` contre les deux témoins, seule la période 2023–2026 favorisait `intent`. Les écarts descriptifs de `intent` avec chaque stratégie isolée étaient de +0,20 [−0,03 à +0,43] pour SectorMomentum et −0,08 [−0,46 à +0,29] pour RegimeSwitching. Additionner les tranches améliore SectorMomentum, pas RegimeSwitching. La grille de paramètres et le run à frais doublés n’ont pas été lancés faute de candidate significative.

Sous `base`, le composite est RegimeSwitching dilué par des espèces. Rendement moyen et volatilité diminuent dans la même proportion : un Sharpe calculé à taux sans risque nul ne voit pas cette dilution, d’où 0,90 pour un CAGR de 5,0 %. Le mode `intent` est la conception annoncée : la docstring du constructeur décrit l’addition des tranches, et `base` laisse 60 % du capital en espèces en ignorant SectorMomentum. Le changement de défaut rend le projet conforme à sa description, sans créer d’avantage mesuré ; son Sharpe est même inférieur à celui de `base` (0,83 contre 0,90).

</details>

<details>
<summary>Comparer les ordres à minuit et à la clôture sur les deux témoins</summary>

La vérification [#20264](https://github.com/jsboige/CoursIA/issues/20264#issuecomment-6103552152) du 11 octobre 2026, menée sur les nœuds QC, compare le code avant et après le correctif de la tranche de minuit sur la fenêtre codée du 1er janvier 2015 au 31 décembre 2025. Le protocole a été pré-enregistré sur l’issue avant les runs (commentaire `c.6103552152`). La colonne « avant » est le code de `main` au commit `bb89b25ab5`, exécuté tel quel. La colonne « après » réserve le rééquilibrage mensuel des témoins à la première séance portant une barre de prix. Le commit `e8a077acb0` (#20286) a ensuite étendu le même test aux deux modèles de signal, dont la re-mesure #21349 mesure l’effet.

Les livres `spy` et `sixty40` se rééquilibrent à la première barre journalière du mois. En résolution journalière, LEAN livre un avis de dividende seul, dans une tranche datée de minuit, sans barre de cotation : cette tranche consommait le rééquilibrage du mois. L’ordre partait alors à minuit et s’exécutait à l’ouverture du jour même. Les autres mois, il partait à la clôture de la première séance et s’exécutait à l’ouverture de la suivante. Le correctif ne consomme le mois que sur une tranche portant une barre d’un titre du livre : tous les mois suivent le second calendrier.

| | `spy` avant | `spy` après | `sixty40` avant | `sixty40` après |
|---|---|---|---|---|
| Ordres datés de minuit, heure de New York | 1, sur 1 mois | 0 | 192, sur 101 mois | 0 |
| Ordres | 2 | 2 | 213 | 220 |
| Sharpe (QC) | 0,538 | 0,538 | 0,461 | 0,465 |
| CAGR | 13,46 % | 13,46 % | 8,73 % | 8,77 % |
| Pire baisse | −33,7 % | −33,7 % | −21,1 % | −21,1 % |
| Frais, part du capital initial | 0,004 % | 0,004 % | 0,215 % | 0,222 % |
| Backtest | `1beca6af` | `47c3a129` | `f6e7540d` | `2936bdba` |

Le déplacement maximal du Sharpe QC, 0,004, reste sous le seuil prévu de 0,05 : les lignes `spy` et `sixty40` de la mesure #19740, calculées avec le code d’avant, ne sont pas réécrites, et le verdict ne change pas. Le mode Framework ne passait pas par ce test et n’a pas changé.

Le [contrôle sur une période disjointe](https://github.com/jsboige/CoursIA/issues/20264#issuecomment-6109598714), hors échantillon, porte sur les 131 dates du 2 janvier au 13 juillet 2026. L’arbitrage #20310 l’a exigé et son protocole a été pré-enregistré avant les runs (commentaire `c.6109598714`). Les projets Cloud et le code sont ceux de la première comparaison, sans modification ; seules les dates passent par les paramètres `start` et `end`. La fin demandée allait au 30 septembre : les nœuds de calcul QC retiennent les 90 derniers jours et l’ont ramenée au 13 juillet, sans erreur. Avant et après tournent sur les mêmes séances. La fenêtre est courte : ses premières semaines portent la préparation des indicateurs de momentum, à l’identique pour les deux variantes.

| | `spy` avant | `spy` après | `sixty40` avant | `sixty40` après |
|---|---|---|---|---|
| Ordres | 2 | 2 | 13 | 13 |
| Ordres de minuit | 1 | 0 | 11 | 0 |
| Sharpe (QC) | 0,860 | 0,861 | 0,482 | 0,483 |
| CAGR | 19,08 % | 19,09 % | 10,43 % | 10,45 % |
| Pire baisse | −8,8 % | −8,8 % | −5,9 % | −5,9 % |
| Backtest | `4b8005f1` | `f3ca6eb1` | `443bc016` | `196a80fd` |

Au total, 12 ordres sur 15 partaient à minuit ; avec le correctif, tous partent à la clôture. Les deux variantes passent le même nombre d’ordres et les écarts de Sharpe ne dépassent pas 0,001 : le verdict est `NO DEGRADATION`.

</details>

<details>
<summary>Vérifier la migration vers le module partagé et situer les premières simulations</summary>

Depuis #21134, [`main.py`](main.py) importe [`MultiStrategyPouchesPCM`](../SharedPCM/pouches_pcm.py), le modèle de construction par poches extrait de la copie locale (extraction #19821, brique 1). Le [contrôle #20188](https://github.com/jsboige/CoursIA/issues/20188) du 26 octobre 2026 compare, par deux backtests QC Cloud aux paramètres par défaut sur la fenêtre du 1er janvier 2015 au 31 décembre 2025, deux exécutions qui ne modifient aucun ordre :

- **A** : le code de `main` au commit `54f9b9eec1`, avec le module partagé ;
- **B** : les mêmes `main.py` et `alpha_models.py`, avec la copie locale `portfolio_construction.py` prise au commit qui précède la migration (`777f502a2a^`). Sa classe s’appelait `MultiStrategyPCM`. B omet l’argument `watch_source="SectorMomentum"`, que cette copie ne connaît pas, et expose ses deux compteurs de diagnostic sous les noms lus par le programme.

Les deux exécutions portent la même instrumentation, qui ne passe aucun ordre. Elle relève la valeur du portefeuille chaque jour à minuit, préparation de 252 séances comprise. En fin de backtest, elle calcule une empreinte SHA-256 par année des ordres (identifiant, date, titre, quantité, statut, prix) et des valeurs relevées.

| | A (module partagé) | B (copie locale d’avant migration) |
|---|---|---|
| Ordres | 676 | 676 |
| Valeurs relevées | 4 382 | 4 382 |
| Dernière valeur relevée | 238 628,49 | 238 628,49 |
| Sharpe (QC) | 0,353 | 0,353 |
| CAGR | 8,152 % | 8,152 % |
| Pire baisse | 28,3 % | 28,3 % |

Les empreintes annuelles sont égales : 12 sur 12 pour les ordres, 12 sur 12 pour les valeurs. Les 27 statistiques QC sont égales, rotation comprise, ainsi que les compteurs de diagnostic du modèle de construction. La migration ne change donc pas le comportement du projet. Les traces `QC-traces/20188-nr/` sont externes au dépôt.

Les premières mesures sur 2015–2025 décrivaient un compte investi à 40 %. Le verdict d’alors était « Sous-performance » : RegimeSwitching aurait dilué les rendements dans le mélange 60/40, et l’étape suivante proposée était de tester T80/RS20 ou T90/RS10.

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

Le rejeu `readme` en mode `base` reproduit ce tableau, avec un Sharpe QC de 0,21, une croissance de 4,72 %, une pire baisse de 11,5 % et 522 ordres. La lecture donnée jusqu’ici ne tient donc pas : ces chiffres mesuraient RegimeSwitching à 40 % et 60 % d’espèces, pas un mélange 60/40, puisque SectorMomentum n’a jamais tradé. Le beta faible (0,218) et le CAGR bas viennent des espèces. Dans ce mode, changer les parts ne change que la part d’espèces : passer à 80/20 ou à 90/10 augmente encore les liquidités, et la piste T80/RS20 n’avait pas d’objet.

L’ancien projet `28871239` indiquait pour 2023–2026 un Sharpe QC de 0,145, un ratio de Sharpe probabiliste (PSR) de 73,52 % et 183 ordres ; le statut « Edge » du registre citait ce run. Le rejeu `oos` du 1er janvier 2023 au 1er mai 2026 sur 834 séances ne le reproduit pas : 0,133, 2,5 % et 136 ordres. L’origine de cet écart reste à établir. Hypothèse non vérifiée : ce projet a tourné sur une autre version du code. Le PSR seul ne mesure pas l’avance sur une référence.

</details>
