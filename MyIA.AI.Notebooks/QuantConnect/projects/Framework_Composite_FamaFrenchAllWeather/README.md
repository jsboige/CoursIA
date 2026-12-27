# FamaFrench et AllWeather — où passent les 20 % réservés aux facteurs ?

[↑ Projets QuantConnect](../README.md) · [Rotation factorielle](../FamaFrench/README.md) · [Allocation diversifiée](../AllWeather/README.md) · [Carnet](quantbook.ipynb) · [Version anglaise](README.en.md)

Un portefeuille de 100 000 réserve 20 000 à une rotation entre cinq fonds d’actions. Après plusieurs années de simulation, le journal compte 343 ordres. Aucun ne porte sur ces cinq fonds. Où est passé leur budget ?

Il est resté disponible en espèces. Les quatre fonds de la seconde stratégie ont suffi à produire toute la courbe de performance. Pour comprendre pourquoi le ratio de Sharpe a si peu changé lorsqu’on a enfin investi les 20 000, il faut distinguer la décision d’achat, la part de capital qu’elle mobilise et la manière dont on mesure le risque.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Suivez [une répartition mensuelle](#objectif--suivre-le-capital-jusquaux-fonds), vérifiez [les données du carnet](#fichiers--du-carnet-à-la-simulation) et comparez [les résultats sur les mêmes séances](#mesures--lapport-des-facteurs). Les expériences de contrôle et les anciens chiffres se déplient en fin de page.

## Objectif — suivre le capital jusqu’aux fonds

La poche AllWeather reçoit 80 % du capital. Elle consacre 30 % de cette somme à chacun des fonds SPY, IEF et GLD, puis 10 % à XLP. Cette allocation statique s’inspire du portefeuille « All Weather » de Ray Dalio, en version simplifiée, sans le fonds d’obligations longues TLT. Les cibles dans le portefeuille entier valent donc 24 %, 24 %, 24 % et 8 %. Les 20 % restants dépendent du signal de la poche factorielle.

Les deux univers sont disjoints : les fonds factoriels sont des fonds d’actions, AllWeather combine actions, obligations, or et un fonds défensif. Les cinq candidats sont VLUE (valorisation), MTUM (momentum), SIZE (taille), QUAL (qualité) et USMV (faible volatilité). Si seuls VLUE et QUAL ont un score positif, ils reçoivent chacun 10 % du portefeuille. Un troisième score positif réduirait les trois parts à environ 6,67 %. On retient **tous les scores positifs**, à parts égales. Seul leur signe décide : diviser par une volatilité positive ne change pas ce signe, la sélection est donc celle du momentum brut, et la fenêtre de volatilité n’a aucun effet sur les ordres (le point de grille `vol_window` 126 reproduit `intent` à l’identique). Les deux poches partagent néanmoins une exposition aux actions.

| Mode | Décision sur la poche factorielle |
|---|---|
| `base` | Le modèle attend une moyenne mobile de SPY sans l’avoir créée, SPY n’appartenant pas à l’univers factoriel. Aucun signal factoriel ne parvient au constructeur de portefeuille. Celui-ci conserve les 20 % en liquidités. C’est le code d’avant #19621 : le composite vaut alors 80 % d’AllWeather et 20 % d’espèces. |
| `intent`, par défaut | Le modèle sélectionne les scores positifs sans condition sur SPY. Si aucun n’est positif, il affecte la poche à USMV. |
| `sma` | Le filtre est actif. SPY doit dépasser sa moyenne mobile simple sur 200 séances pour autoriser la sélection. Sinon, le modèle se replie sur USMV. |

Une absence de données peut aussi expliquer l’absence de position. Si moins de deux scores sont disponibles une fois les conditions de régime satisfaites, le modèle demande de solder les positions factorielles (`FLAT`). Une exception pendant le calcul fait disparaître le score correspondant.

### Ce que change la volatilité

Dans [`alpha_models.py`](alpha_models.py), le numérateur compare le cours au rang `-21` au cours le plus ancien de la fenêtre conservée. L’idée est de mesurer la tendance sur douze mois en écartant le dernier mois (*skip-month*), ce dernier étant sujet à des retournements de court terme. Pour reproduire le calcul exact, repérer la tranche des `lookback + 5` derniers cours, soit jusqu’à 257 cours avec le réglage de 252 séances. Le dénominateur est la volatilité annualisée des rendements issus des 63 derniers cours.

Diviser par un nombre strictement positif laisse le signe inchangé. Tant que les mêmes scores restent calculables, modifier la fenêtre de volatilité ne change donc ni la sélection ni les poids : le point de grille `vol_window` 126 reproduit les ordres du mode `intent` à l’identique. Un classement des facteurs selon la valeur du score aurait pu conduire à un autre résultat.

## Fichiers — du carnet à la simulation

| Fichier | Rôle |
|---|---|
| [`main.py`](main.py) | Assemble les deux modèles avec `CompositeAlphaModel` et configure `MultiStrategyPouchesPCM`. |
| [`alpha_models.py`](alpha_models.py) | Classes `FamaFrenchAlpha` et `AllWeatherAlpha`. |
| [`../SharedPCM/pouches_pcm.py`](../SharedPCM/pouches_pcm.py) | Constructeur de portefeuille par poches, importé par `main.py` (extraction #19821, brique 1). |
| [`quantbook.ipynb`](quantbook.ipynb) | Carnet de recherche avec analyse de backtest. |

Ouvrir d’abord [`quantbook.ipynb`](quantbook.ipynb) et regarder les colonnes chargées avant de lire les graphiques. La sortie conservée affiche **4 024 jours pour SPY seul**. Les cinq scores factoriels valent `NaN`. Le tableau donne un Sharpe de −0,182 et une croissance annualisée de 2,4 % pour FF20/AW80, et `-inf` pour la poche factorielle seule. La comparaison avec et sans moyenne mobile donne un écart nul. La phrase imprimée en faveur du filtre est donc sans appui dans ce tableau.

Pour étudier les neuf fonds, [`main.py`](main.py) assemble les deux modèles de signaux avec `CompositeAlphaModel` et importe [`MultiStrategyPouchesPCM`](../SharedPCM/pouches_pcm.py) (extraction #19821, brique 1), à la place de la copie locale `portfolio_construction.py` (#21134). Ce modèle de construction de portefeuille affecte les budgets aux signaux actifs et rééquilibre tous les 31 jours. Il ne contient ni seuil de dérive ni sélection des deux meilleurs facteurs. Les modèles examinent le changement de mois et émettent des signaux de 31 jours. Le constructeur reçoit séparément une cadence de 31 jours. Le programme prévoit 252 séances de préparation et une exécution immédiate des cibles.

<a id="mesure-19621--no-beats" name="mesure-19621--no-beats"></a>

## Mesures — l’apport des facteurs

La [comparaison avec deux témoins](https://github.com/jsboige/CoursIA/issues/19621) porte sur les simulations Cloud du 7 octobre 2026 avec frais IBKR. Le protocole et la règle de verdict ont été fixés avant tout calcul sur cette issue. La fenêtre demandée débute le 1er janvier 2015. Les 2 949 séances observées vont du 2 janvier 2015 au 25 septembre 2026. Le Sharpe ci-dessous est recalculé **à taux sans risque nul** sur les valeurs de clôture, par une analyse hors dépôt. Le rapport standard de QuantConnect déduit un taux sans risque. Le taux de croissance annuel composé est noté CAGR.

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

Les écarts restent positifs à frais doublés, sur au moins deux des trois périodes 2015–2018, 2019–2022 et 2023–septembre 2026, ainsi qu’aux cinq réglages voisins (part factorielle de 10 % ou 40 %, horizon de 189 ou 315 séances, volatilité sur 126 séances). Ces contrôles ne lèvent pas l’incertitude statistique. Sur près de douze ans, l’avance du composite reste indiscernable du bruit.

`intent` est la conception annoncée : la poche factorielle n’utilise que le momentum ajusté du risque, sans filtre sur SPY, et la poche AllWeather porte la défense par son allocation statique. `sma` ajoute de la rotation (1,09 contre 0,79 par an) pour un Sharpe qui n’est pas meilleur. `base` laisse un cinquième du capital en espèces. Le choix du mode par défaut rend le projet conforme à sa description ; il ne crée pas d’avantage mesuré.

La période étudiée a en outre servi à explorer les allocations entre 2010 et 2026. Elle ne constitue donc pas un test indépendant du choix 20/80. Ce biais favorisait la candidate, ce qui rend le `NO BEATS` plus net.

## Exécution et diagnostic

Dans [l’environnement QuantConnect](../../GETTING-STARTED.md), joindre la bibliothèque [SharedPCM](../SharedPCM/README.md) au projet. [`config.json`](config.json) indique `30747169`. Le [recensement des projets Cloud](../../docs/audits/AUDIT_QC_CLOUD.md) rattache à ce composite une seconde copie, `28882145`, dans l’organisation personnelle, déjà déployée et backtestée. Vérifier la révision effectivement chargée avant de rapprocher deux simulations. Le programme fixe le capital initial à 100 000.

| Paramètre | Défaut | Description |
|-----------|--------|-------------|
| `mode` | `intent` | `intent`, `base`, `sma` pour le composite, `spy` et `sixty40` pour les témoins |
| `ff_allocation` | 0.20 | Tranche FamaFrench (0.20 = 20 %) |
| `aw_allocation` | 0.80 | Tranche AllWeather (0.80 = 80 %) |
| `lookback` | 252 | Horizon du momentum, en séances |
| `vol_window` | 63 | Fenêtre de la volatilité réalisée, en séances (effet du signe expliqué plus haut) |
| `start`, `end` | 2018-01-01, 2025-01-01 | Dates du backtest (`AAAA-MM-JJ`) |
| `fee_mult` | 1 | Multiplicateur des frais du courtier (2 = frais doublés) |

Conserver les dates et les frais et faire varier seulement `mode`. Lire `Orders FamaFrench` puis les compteurs `Orders <ETF>`, qui comptent les ordres exécutés par fonds. Contrôler ensuite les valeurs de clôture, frais et rotations cumulés dans le graphique `shadow` (contrat du rejeu en ombre, #18923). Pour remonter d’une cible au signal qui l’a créée, consulter les [exemples de modèles Alpha](../_docs/SESSION5_PATTERNS.md).

## Références de calcul

<details>
<summary>Vérifier le passage au constructeur partagé sur 517 ordres</summary>

Le [contrôle de migration](https://github.com/jsboige/CoursIA/issues/20188) du 26 octobre 2026 compare deux exécutions du 1er janvier 2018 au 1er janvier 2025 avec les paramètres par défaut. A utilise la révision `54f9b9eec1` avec `additive=True` et `algorithm=self`. B conserve les mêmes signaux et reprend `portfolio_construction.py` à `777f502a2a^`, dont la classe s’appelait `MultiStrategyPCM`, sans ces deux arguments. L’addition par symbole est sans incidence puisque les univers sont disjoints.

| | A (module partagé) | B (copie locale d’avant migration) |
|---|---|---|
| Ordres | 517 | 517 |
| Valeurs relevées | 2 924 | 2 924 |
| Dernière valeur relevée | 178 975,17 | 178 975,17 |
| Sharpe (QC) | 0,429 | 0,429 |
| CAGR | 8,671 % | 8,671 % |
| Pire baisse | 17,6 % | 17,6 % |

Les deux exécutions portent la même instrumentation, qui ne passe aucun ordre. Elle relève la valeur du portefeuille chaque jour à minuit, les 252 séances de préparation comprises. Une empreinte SHA-256 est calculée par année sur les ordres (identifiant, date, titre, quantité, statut, prix) et sur les valeurs relevées. Les empreintes annuelles coïncident pour les ordres (8 sur 8) et les valeurs (9 sur 9), ainsi que les 27 statistiques du rapport, rotation comprise. La migration ne change donc pas le comportement du projet. Les traces `QC-traces/20188-nr/` sont conservées hors du dépôt.

</details>

<details>
<summary>Contrôler la date des ordres des deux portefeuilles témoins</summary>

Un avis de dividende peut arriver à minuit sans cours de marché. Si le programme le traite comme la première cotation du mois, l’ordre est exécuté dès l’ouverture du jour même. Quand la décision attend une barre de prix du portefeuille, elle se prend à la clôture de la première séance pour l’ouverture suivante. Seuls les témoins empruntent cette voie : les modes Framework ne passaient pas par ce test et ne changent pas.

La [comparaison #20264](https://github.com/jsboige/CoursIA/issues/20264#issuecomment-6103552152), menée le 11 octobre 2026 sur les nœuds QC, part de `bb89b25ab5` sur la période du 1er janvier 2018 au 1er janvier 2025. Le protocole est pré-enregistré sur l’issue avant les runs (commentaire `c.6103552152`), et la colonne « avant » exécute le code tel quel.

| | `spy` avant | `spy` après | `sixty40` avant | `sixty40` après |
|---|---|---|---|---|
| Ordres datés de minuit, heure de New York | 0 | 0 | 129, sur 67 mois | 0 |
| Ordres | 1 | 1 | 143 | 148 |
| Sharpe (QC) | 0,495 | 0,495 | 0,378 | 0,383 |
| CAGR | 13,55 % | 13,55 % | 8,42 % | 8,49 % |
| Pire baisse | −33,6 % | −33,6 % | −21,1 % | −21,1 % |
| Frais, part du capital initial | 0,002 % | 0,002 % | 0,145 % | 0,150 % |
| Backtest | `031fde8b` | `7f2fdb33` | `d8cc6b49` | `b13cb64c` |

Un achat initial unique de SPY suffit pour que les mois suivants passent inaperçus dans le journal : un mois consommé à minuit sans écart à corriger ne laisse aucune trace. Le zéro de la colonne ne prouve donc pas l’absence du défaut. Le témoin 60/40 révèle le changement de calendrier. L’écart maximal de Sharpe QC de 0,005 reste inférieur au seuil fixé d’avance de 0,05 : les lignes `spy` et `sixty40` du tableau principal, calculées avec le code d’avant, ne sont pas réécrites, et le verdict ne change pas.

La [seconde comparaison](https://github.com/jsboige/CoursIA/issues/20264#issuecomment-6109598714) porte sur 381 dates du 2 janvier 2025 au 13 juillet 2026. Cette fenêtre hors échantillon, disjointe de la première, est exigée par l’arbitrage #20310 et pré-enregistrée avant les runs (commentaire `c.6109598714`). Les projets Cloud et le code sont ceux de la première comparaison, sans modification ; seules les dates passent par les paramètres `start` et `end`. La fin demandée au 30 septembre a été ramenée au 13 juillet sur les deux exécutions, sans erreur, les nœuds de calcul retenant les 90 derniers jours. Avant et après tournent sur les mêmes séances.

| | `spy` avant | `spy` après | `sixty40` avant | `sixty40` après |
|---|---|---|---|---|
| Ordres | 1 | 1 | 30 | 31 |
| Ordres de minuit | 0 | 0 | 28 | 0 |
| Sharpe (QC) | 0,649 | 0,649 | 0,560 | 0,558 |
| CAGR | 18,50 % | 18,50 % | 12,82 % | 12,79 % |
| Pire baisse | −18,7 % | −18,7 % | −10,5 % | −10,5 % |
| Backtest | `15cd4eda` | `7ebc1164` | `52d0675f` | `73bc60b2` |

L’écart de Sharpe du 60/40 atteint −0,002, avec un ordre de plus après la correction : le mois ne se consomme plus sur la tranche de dividende. Les deux exécutions sont identiques en `spy`, détention simple de SPY. Le verdict `NO DEGRADATION` concerne la date des ordres sur cette fenêtre disjointe. Les marges fixées d’avance sont respectées partout.

</details>

<details>
<summary>Retrouver les anciennes mesures et les essais d’allocation</summary>

| Métrique | Essais 2010–2026 | Catalogue (2015-2025) | Alignée (2018-2025) |
|----------|-----------------------------------|-----------------------|---------------------|
| Sharpe | 0.588 | 0.472 | 0.338 |
| CAGR | 9.9 % | 7.226 % | 6.578 % |
| MaxDD | 17.1 % | 13.1 % | 13.1 % |
| PSR | — | 35.0 % | 22.9 % |

La fenêtre alignée est celle de #1630, du 1er janvier 2018 au 1er janvier 2025, soit 1 761 dates négociables, avec les frais du courtier d’après #2801. Les simulations `70415edc` (`FF20_AW80_2015_2025_extended`, 2 766 dates) et `e9ac7c66` (1 761 dates) couvrent des périodes différentes. Le rejeu `orig` sur la fenêtre alignée de 2018 à 2025 retrouve en mode `base` un Sharpe QC de 0,341, une croissance de 6,57 % et une pire baisse de 13,1 %. L’extraction qui annonçait zéro ordre (`totalOrders=0`, fournie par le wrapper MCP) avait omis les 343 ordres AllWeather. Seul le compte factoriel était nul.

Il en résulte deux corrections de lecture. L’explication « la poche AllWeather tire le composite sous la rotation FamaFrench » ne tenait pas : il n’y avait pas de rotation FamaFrench, seulement 20 % d’espèces. Et le registre avait promu le projet du niveau 4 (non testé) au niveau 2 (historique) sur des chiffres qui mesuraient déjà la poche inerte.

Le ratio de Sharpe probabiliste (PSR) de 87,5 % associé à `b08c8956` et au Sharpe de 0,684 porte sur 835 dates de 2023 à 2026. Il ne donne pas une probabilité de battre un témoin.

Le balayage du 1er janvier 2010 au 10 mars 2026 a fourni les deux tableaux suivants. La version précise qui a produit ces chiffres reste à établir. La pire baisse, 17,1 %, et la hausse de la croissance avec la part factorielle ressemblent à une poche active (−17,6 % en `intent`, −17,2 % en `sma`), pas à la poche inerte (−13,2 %). L’hypothèse d’une version antérieure du code n’est pas vérifiée : la variation de la croissance avec le poids factoriel ne suffit pas à identifier le code utilisé.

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
