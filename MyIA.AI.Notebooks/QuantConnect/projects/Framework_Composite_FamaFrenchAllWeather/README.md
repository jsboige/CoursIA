# FamaFrench et AllWeather — où passent les 20 % réservés aux facteurs ?

[↑ Projets QuantConnect](../README.md) · [Rotation factorielle](../FamaFrench/README.md) · [Allocation diversifiée](../AllWeather/README.md) · [Carnet](quantbook.ipynb) · [Version anglaise](README.en.md)

Un portefeuille de 100 000 réserve 20 000 à une rotation entre cinq fonds d’actions. Après plusieurs années de simulation, le journal compte 343 ordres. Aucun ne porte sur ces cinq fonds. Où est passé leur budget ?

Il est resté disponible en espèces. Les quatre fonds de la seconde stratégie ont suffi à produire toute la courbe de performance. Pour comprendre pourquoi le ratio de Sharpe a si peu changé lorsqu’on a enfin investi les 20 000, il faut distinguer la décision d’achat, la part de capital qu’elle mobilise et la manière dont on mesure le risque.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Suivez [une répartition mensuelle](#objectif--suivre-le-capital-jusquaux-fonds), vérifiez [les données du carnet](#fichiers--du-carnet-à-la-simulation) et comparez [les résultats sur les mêmes séances](#mesures--lapport-des-facteurs). Les expériences de contrôle et les anciens chiffres se déplient en fin de page.

## Objectif — suivre le capital jusqu’aux fonds

La poche AllWeather reçoit 80 % du capital. Elle consacre 30 % de cette somme à chacun des fonds SPY, IEF et GLD, puis 10 % à XLP. Les cibles dans le portefeuille entier valent donc 24 %, 24 %, 24 % et 8 %. Les 20 % restants dépendent du signal de la poche factorielle.

Les cinq candidats sont VLUE (valorisation), MTUM (momentum), SIZE (taille), QUAL (qualité) et USMV (faible volatilité). Si seuls VLUE et QUAL ont un score positif, ils reçoivent chacun 10 % du portefeuille. Un troisième score positif réduirait les trois parts à environ 6,67 %. On retient **tous les scores positifs**, à parts égales. Les deux poches ont des symboles distincts mais partagent une exposition aux actions.

| Mode | Décision sur la poche factorielle |
|---|---|
| `base` | Le modèle attend une moyenne mobile de SPY sans l’avoir créée. Aucun signal factoriel ne parvient au constructeur de portefeuille. Celui-ci conserve les 20 % en liquidités. |
| `intent`, par défaut | Le modèle sélectionne les scores positifs sans condition sur SPY. Si aucun n’est positif, il affecte la poche à USMV. |
| `sma` | Le filtre est actif. SPY doit dépasser sa moyenne mobile simple sur 200 séances pour autoriser la sélection. Sinon, le modèle se replie sur USMV. |

Une absence de données peut aussi expliquer l’absence de position. Si moins de deux scores sont disponibles une fois les conditions de régime satisfaites, le modèle demande de solder les positions factorielles (`FLAT`). Une exception pendant le calcul fait disparaître le score correspondant.

### Ce que change la volatilité

Dans [`alpha_models.py`](alpha_models.py), le numérateur compare le cours au rang `-21` au cours le plus ancien de la fenêtre conservée. L’idée est de mesurer la tendance sur environ un an en écartant le dernier mois. Pour reproduire le calcul exact, repérer la tranche des `lookback + 5` derniers cours, soit jusqu’à 257 cours avec le réglage de 252 séances. Le dénominateur est la volatilité annualisée des rendements issus des 63 derniers cours.

Diviser par un nombre strictement positif laisse le signe inchangé. Tant que les mêmes scores restent calculables, modifier la fenêtre de volatilité ne change donc ni la sélection ni les poids. Le passage à 126 séances a reproduit les ordres du mode `intent`. Un classement des facteurs selon la valeur du score aurait pu conduire à un autre résultat.

## Fichiers — du carnet à la simulation

Ouvrir d’abord [`quantbook.ipynb`](quantbook.ipynb) et regarder les colonnes chargées avant de lire les graphiques. La sortie conservée affiche **4 024 jours pour SPY seul**. Les cinq scores factoriels valent `NaN`. Le tableau donne un Sharpe de −0,182 et une croissance annualisée de 2,4 % pour FF20/AW80, et `-inf` pour la poche factorielle seule. La comparaison avec et sans moyenne mobile donne un écart nul. La phrase imprimée en faveur du filtre est donc sans appui dans ce tableau.

Pour étudier les neuf fonds, [`main.py`](main.py) assemble les deux modèles de signaux et importe [`MultiStrategyPouchesPCM`](../SharedPCM/pouches_pcm.py). Ce modèle de construction de portefeuille affecte les budgets aux signaux actifs. Les modèles examinent le changement de mois et émettent des signaux de 31 jours. Le constructeur reçoit séparément une cadence de 31 jours. Le programme prévoit 252 séances de préparation et une exécution immédiate des cibles.

<a id="mesure-19621--no-beats" name="mesure-19621--no-beats"></a>

## Mesures — l’apport des facteurs

La [comparaison avec deux témoins](https://github.com/jsboige/CoursIA/issues/19621) porte sur les simulations Cloud du 7 octobre 2026 avec frais IBKR. La fenêtre demandée débute le 1er janvier 2015. Les 2 949 séances observées vont du 2 janvier 2015 au 25 septembre 2026. Le Sharpe ci-dessous est recalculé **à taux sans risque nul** sur les valeurs de clôture. Le rapport standard de QuantConnect déduit un taux sans risque. Le taux de croissance annuel composé est noté CAGR.

| Version | Sharpe | CAGR | Pire baisse | Rotation par an | Ordres sur les ETF factoriels |
|---------|--------|------|-------------|-----------------|-------------------------------|
| `intent` (défaut) | 1,02 | 9,6 % | −17,6 % | 0,79 | 232 |
| `base` (poche inactive) | 1,03 | 7,0 % | −13,2 % | 0,33 | 0 |
| `sma` (filtre SMA200 effectif) | 1,01 | 9,4 % | −17,2 % | 1,09 | 243 |
| AllWeather seul (`base`, 0 / 1) | 1,03 | 8,8 % | −16,2 % | 0,43 | 0 |
| SPY détenu (`spy`) | 0,83 | 13,9 % | −33,7 % | 0,09 | — |
| 60 % SPY / 40 % IEF (`sixty40`) | 0,87 | 8,8 % | −21,1 % | 0,28 | — |

Par rapport à AllWeather seul, `intent` apporte 0,8 point de croissance annuelle et creuse la pire baisse de 1,4 point. Son écart de Sharpe vaut −0,01 [−0,14 à +0,14]. Avec `sma`, il vaut −0,02 [−0,15 à +0,12] pour une rotation plus élevée. Dans `base`, l’écart est de −0,002. Si l’on réduit simplement une position à 80 % et laisse le solde à rendement nul, rendement moyen et volatilité sont tous deux multipliés par 0,8. Leur quotient reste inchangé.

### Une avance observée suffit-elle ?

| Candidate | Écart avec SPY [IC 95 %] | Écart avec le 60/40 [IC 95 %] | p Holm |
|-----------|--------------------------|-------------------------------|--------|
| `intent` | +0,19 [−0,13 ; +0,48] | +0,15 [−0,10 ; +0,39] | 0,22 |
| `base` | +0,20 [−0,25 ; +0,59] | +0,16 [−0,20 ; +0,49] | 0,37 |

Le protocole compare des écarts de Sharpe par rééchantillonnage circulaire de blocs de 21 séances, avec 10 000 tirages et correction de Holm pour deux références. Tous les intervalles de confiance à 95 % contiennent zéro. Le verdict prévu pour `intent` et `base` est **`NO BEATS`**.

Les écarts restent positifs à frais doublés, sur au moins deux des trois périodes 2015–2018, 2019–2022 et 2023–septembre 2026, ainsi qu’aux cinq réglages voisins (part factorielle de 10 % ou 40 %, horizon de 189 ou 315 séances, volatilité sur 126 séances). Ces contrôles ne lèvent pas l’incertitude statistique. La période étudiée a en outre servi à explorer les allocations entre 2010 et 2026. Elle ne constitue donc pas un test indépendant du choix 20/80.

## Exécution et diagnostic

Dans [l’environnement QuantConnect](../../GETTING-STARTED.md), joindre la bibliothèque [SharedPCM](../SharedPCM/README.md) au projet. [`config.json`](config.json) indique `30747169`. L’identifiant historique de déploiement est `28882145`. Vérifier la révision réellement chargée avant de rapprocher deux simulations. Le programme fixe le capital initial à 100 000.

| Paramètre | Défaut | Description |
|-----------|--------|-------------|
| `mode` | `intent` | `intent`, `base`, `sma` pour le composite, `spy` et `sixty40` pour les témoins |
| `ff_allocation` | 0.20 | Tranche FamaFrench (0.20 = 20 %) |
| `aw_allocation` | 0.80 | Tranche AllWeather (0.80 = 80 %) |
| `lookback` | 252 | Horizon du momentum, en séances |
| `vol_window` | 63 | Fenêtre de la volatilité réalisée, en séances (effet du signe expliqué plus haut) |
| `start`, `end` | 2018-01-01, 2025-01-01 | Dates du backtest (`AAAA-MM-JJ`) |
| `fee_mult` | 1 | Multiplicateur des frais du courtier (2 = frais doublés) |

Conserver les dates et les frais et faire varier seulement `mode`. Lire `Orders FamaFrench` puis les compteurs `Orders <ETF>`. Contrôler ensuite les valeurs de clôture, frais et rotations cumulés dans le graphique `shadow`. Pour remonter d’une cible au signal qui l’a créée, consulter les [exemples de modèles Alpha](../_docs/SESSION5_PATTERNS.md).

## Références de calcul

<details>
<summary>Vérifier le passage au constructeur partagé sur 517 ordres</summary>

Le [contrôle de migration](https://github.com/jsboige/CoursIA/issues/20188) du 26 octobre 2026 compare deux exécutions du 1er janvier 2018 au 1er janvier 2025 avec les paramètres par défaut. A utilise la révision `54f9b9eec1` avec `additive=True` et `algorithm=self`. B conserve les mêmes signaux et reprend `portfolio_construction.py` à `777f502a2a^` sans ces deux arguments. L’addition par symbole est sans incidence puisque les univers sont disjoints.

| | A (module partagé) | B (ancienne copie) |
|---|---|---|
| Ordres | 517 | 517 |
| Valeurs relevées | 2 924 | 2 924 |
| Dernière valeur relevée | 178 975,17 | 178 975,17 |
| Sharpe (QC) | 0,429 | 0,429 |
| CAGR | 8,671 % | 8,671 % |
| Pire baisse | 17,6 % | 17,6 % |

Le relevé quotidien à minuit inclut les 252 séances de préparation. Les empreintes annuelles coïncident pour les ordres (8 sur 8) et les valeurs (9 sur 9), ainsi que les 27 statistiques du rapport. Les traces `QC-traces/20188-nr/` sont conservées hors du dépôt.

</details>

<details>
<summary>Contrôler la date des ordres des deux portefeuilles témoins</summary>

Un avis de dividende peut arriver à minuit sans cours de marché. Si le programme le traite comme la première cotation du mois, l’ordre est exécuté dès l’ouverture du jour même. En attendant une barre de prix du portefeuille, la décision se prend à la clôture de la première séance pour l’ouverture suivante. Seuls les témoins empruntent cette voie.

La [comparaison du 11 octobre 2026](https://github.com/jsboige/CoursIA/issues/20264#issuecomment-6103552152) part de `bb89b25ab5` sur la période du 1er janvier 2018 au 1er janvier 2025.

| | `spy` avant | `spy` après | `sixty40` avant | `sixty40` après |
|---|---|---|---|---|
| Ordres datés de minuit, heure de New York | 0 | 0 | 129, sur 67 mois | 0 |
| Ordres | 1 | 1 | 143 | 148 |
| Sharpe (QC) | 0,495 | 0,495 | 0,378 | 0,383 |
| CAGR | 13,55 % | 13,55 % | 8,42 % | 8,49 % |
| Pire baisse | −33,6 % | −33,6 % | −21,1 % | −21,1 % |
| Frais, part du capital initial | 0,002 % | 0,002 % | 0,145 % | 0,150 % |
| Backtest | `031fde8b` | `7f2fdb33` | `d8cc6b49` | `b13cb64c` |

Un achat initial unique de SPY suffit pour que les mois suivants passent inaperçus dans le journal. Le témoin 60/40 révèle le changement de calendrier. L’écart maximal de Sharpe QC de 0,005 reste inférieur au seuil fixé de 0,05. Le tableau principal conserve les mesures antérieures à la correction.

La [seconde comparaison](https://github.com/jsboige/CoursIA/issues/20264#issuecomment-6109598714) porte sur 381 dates du 2 janvier 2025 au 13 juillet 2026. La fin demandée au 30 septembre a été ramenée au 13 juillet sur les deux exécutions, les 90 derniers jours étant indisponibles sur les machines utilisées.

| | `spy` avant | `spy` après | `sixty40` avant | `sixty40` après |
|---|---|---|---|---|
| Ordres | 1 | 1 | 30 | 31 |
| Ordres de minuit | 0 | 0 | 28 | 0 |
| Sharpe (QC) | 0,649 | 0,649 | 0,560 | 0,558 |
| CAGR | 18,50 % | 18,50 % | 12,82 % | 12,79 % |
| Pire baisse | −18,7 % | −18,7 % | −10,5 % | −10,5 % |
| Backtest | `15cd4eda` | `7ebc1164` | `52d0675f` | `73bc60b2` |

L’écart de Sharpe du 60/40 atteint −0,002, avec un ordre supplémentaire. Le verdict `NO DEGRADATION` concerne la date des ordres sur cette fenêtre disjointe.

</details>

<details>
<summary>Retrouver les anciennes mesures et les essais d’allocation</summary>

| Métrique | Essais 2010–2026 | Catalogue (2015-2025) | Alignée (2018-2025) |
|----------|-----------------------------------|-----------------------|---------------------|
| Sharpe | 0.588 | 0.472 | 0.338 |
| CAGR | 9.9 % | 7.226 % | 6.578 % |
| MaxDD | 17.1 % | 13.1 % | 13.1 % |
| PSR | — | 35.0 % | 22.9 % |

Les simulations `70415edc` (`FF20_AW80_2015_2025_extended`, 2 766 dates) et `e9ac7c66` (1 761 dates) couvrent des périodes différentes. Le rejeu `orig` sur la fenêtre alignée de 2018 à 2025 retrouve en mode `base` un Sharpe QC de 0,341, une croissance de 6,57 % et une pire baisse de 13,1 %. L’extraction qui annonçait zéro ordre avait omis les 343 ordres AllWeather. Seul le compte factoriel était nul.

Le ratio de Sharpe probabiliste (PSR) de 87,5 % associé à `b08c8956` et au Sharpe de 0,684 porte sur 835 dates de 2023 à 2026. Il ne donne pas une probabilité de battre un témoin.

Le balayage du 1er janvier 2010 au 10 mars 2026 a fourni les deux tableaux suivants. La version précise qui a produit ces chiffres reste à établir. La variation de la croissance avec le poids factoriel ne suffit pas à identifier le code utilisé.

| Allocation | Sharpe | CAGR | Max DD |
|------------|--------|------|--------|
| FF20/AW80 | 0.588 | 9.9 % | 17.1 % |
| FF40/AW60 | 0.564 | 10.5 % | 19.3 % |
| FF50/AW50 | 0.539 | 10.8 % | 21.7 % |
| FF60/AW40 | 0.512 | 11.2 % | 24.1 % |

| Stratégie | Sharpe | CAGR | Max DD |
|-----------|--------|------|--------|
| FamaFrench v3.0 | 0.540 | 12.1 % | 24.2 % |
| AllWeather | 0.667 | 9.3 % | 16.4 % |
| Composite (FF20/AW80) | 0.588 | 9.9 % | 17.1 % |

</details>
