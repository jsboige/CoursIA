# ML-RandomForest — Que gagne-t-on à choisir parmi dix actions ?

Sur la décennie 2015–2024, la forêt aléatoire sélectionne jusqu’à cinq titres et le portefeuille croît de 24,10 % par an dans la simulation de contrôle. En achetant les dix actions et en rétablissant des poids égaux chaque mois, on obtient 32,42 %. Lequel de ces chiffres nous renseigne sur la qualité du modèle ?

C’est leur comparaison qui rend l’expérience intéressante. Avant que le premier arbre apprenne quoi que ce soit, quelqu’un a déjà choisi les dix entreprises dont les titres pourront entrer dans le portefeuille. Pour étudier ce que la forêt apporte à ce choix, gardons la liste et retirons la sélection.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Pour suivre une décision, partez de [la probabilité de hausse](#objectif--de-la-prévision-au-portefeuille). Pour comprendre les résultats, comparez [les quatre portefeuilles](#mesures--garder-les-titres-retirer-la-forêt). Pour expérimenter, choisissez entre [les deux carnets](#fichiers--deux-carnets-pour-deux-questions) puis retrouvez [les paramètres de simulation](#exécution).

## Objectif — De la prévision au portefeuille

Chaque mois, [main.py](main.py) demande les 120 dernières séances de chaque titre. Une observation réunit douze variables techniques et une réponse binaire. Le cours a-t-il monté à la clôture suivante ? La forêt apprend sur les observations mises en commun. Ses arbres se répartissent le travail en examinant des échantillons et des sous-ensembles de variables différents.

La probabilité fournie par `predict_proba` concerne le **lendemain**. Le portefeuille, lui, ne change de composition qu’un lundi sur deux. Entre deux décisions, même une prévision exacte sur la première séance laisse ouverts tous les mouvements suivants.

Au rééquilibrage, le programme classe les titres dont la probabilité dépasse strictement 0,54. Il conserve les cinq premiers au maximum et leur partage 90 % du capital. Cinq titres reçoivent chacun 18 %. Deux en reçoivent 45 % chacun. Un seul peut en recevoir 90 %. Quand des prévisions sont disponibles mais qu’aucune ne passe, le programme liquide les positions. Si toutes les prévisions manquent, il rend la main avant d’envoyer des ordres.

<details>
<summary>Retrouver les paramètres et examiner les bords de la fenêtre</summary>

L’univers fixe réunit AAPL, MSFT, GOOGL, AMZN, NVDA, META, TSLA, JPM, V et WMT. Les variables décrivent la force relative, la position dans les bandes de prix, l’histogramme du MACD, les rendements à cinq, dix et vingt séances, la volatilité, le volume et les rapports entre prix et moyennes mobiles.

Le `RandomForestClassifier` utilise cent arbres, une profondeur maximale de cinq et un minimum de dix exemples pour diviser un nœud. La graine est 42. Pour apprécier la sensibilité à l’aléa, il faudrait répéter la mesure sur les mêmes dates avec d’autres graines.

En début de fenêtre, `calculate_features` remplace par zéro les indicateurs qui manquent encore d’historique. À la fin, `future_return > 0` transforme en faux l’absence de rendement futur. La dernière observation de chaque titre reçoit ainsi la classe zéro et survit à `dropna()`. Comparez les effectifs de classes avant et après retrait explicite de cette date.

</details>

## Mesures — Garder les titres, retirer la forêt

Dans le contrôle QuantConnect, le premier point de comparaison est SPY. Le deuxième est un portefeuille détenant 60 % de SPY et 40 % de BND. Le troisième, `ew10`, ramène chaque mois les dix actions à 10 % chacune. Voici les chiffres de la simulation complète, frais de courtage inclus.

| Du 1er janvier 2015 au 31 décembre 2024 | Sharpe QC | Croissance annualisée | Recul maximal |
|---|---:|---:|---:|
| Forêt | 0,834 | 24,10 % | 49,6 % |
| SPY | 0,533 | 12,97 % | 33,7 % |
| 60/40 | 0,442 | 8,41 % | 21,7 % |
| Dix titres équipondérés | 1,109 | 32,42 % | 37,7 % |

La forêt devance SPY en rendement, au prix d’une baisse qui atteint presque la moitié de la valeur du portefeuille. Le panier des dix titres fait mieux sur ces deux critères. Les actions ont été choisies rétrospectivement et plusieurs ont connu une très forte hausse. Le panier partage ce biais avec la forêt. Il permet de discuter l’apport de la sélection, mais les écarts de fréquence, de concentration et de liquidités comptent eux aussi.

### Pourquoi le classement peut changer

À partir de la première séance de 2025, la forêt repasse devant le panier. Pour examiner ce retournement, on rapproche les valeurs des portefeuilles aux mêmes dates d’ouverture. La trace `shadow` permet de recalculer les Sharpe avec un taux sans risque nul. Dans cette convention commune aux deux fenêtres, l’écart est celui de la forêt moins celui du panier.

| Fenêtre | Stratégie | `ew10` | Corrélation journalière | Écart | p brute | p corrigée (3 tests) |
|---|---|---|---|---|---|---|
| 2015-01-02 → 2024-12-31 | 1,056 | 1,327 | 0,763 | −0,271 | 0,215 | 0,597 |
| 2025-01-02 → 2026-07-23 | 1,256 | 0,849 | 0,798 | +0,407 | 0,355 | 0,844 |

Le signe de l’écart change et les deux valeurs p corrigées restent bien au-dessus de 0,05. Aucun des deux écarts n’est établi au seuil retenu. La période récente ne couvre que 389 séances. Il serait imprudent d’attribuer l’inversion à un apprentissage devenu plus efficace.

<details>
<summary>Comparer à SPY et au portefeuille 60/40 aux mêmes dates</summary>

Le [programme de comparaison](../Paradox46Benchmarks/significance.py) apparie les rendements. Il teste la différence de Sharpe, la réexamine par rééchantillonnage stationnaire et teste séparément la différence de rendement moyen en tenant compte de la dépendance temporelle. La procédure de Holm corrige les six valeurs p obtenues face aux deux références.

Chaque colonne de référence donne son Sharpe, puis entre parenthèses l’écart, la valeur p brute et la valeur p corrigée du test de Sharpe.

| Fenêtre | Séances | Stratégie | SPY détenu (écart, p brute, p corrigée) | 60/40 (écart, p brute, p corrigée) | Verdict |
|---|---|---|---|---|---|
| 2015-01-02 → 2024-12-31 | 2516 | 1,056 | 0,786 (+0,270 · 0,277 · 1,0) | 0,802 (+0,255 · 0,327 · 1,0) | `INCONCLUSIVE` |
| 2025-01-02 → 2026-07-23 | 389 | 1,256 | 1,047 (+0,210 · 0,677 · 1,0) | 1,157 (+0,099 · 0,852 · 1,0) | `INCONCLUSIVE` |

Le protocole demande un écart de Sharpe positif et une valeur p corrigée inférieure à 0,05 contre chacune des deux références pour conclure `BEATS`. Un Sharpe inférieur à celui de SPY conduit à `NO BEATS`. Les autres cas restent `INCONCLUSIVE`. Le diagnostic contre `ew10` est traité séparément.

Sur la décennie, le rendement moyen de la stratégie dépasse celui du 60/40 de 0,063 % par séance. La valeur p de cette différence passe de 0,0041 à 0,0245 après correction. Contre SPY, elle passe de 0,046 à 0,232. Seul le premier écart de moyennes résiste à la correction. La volatilité de la forêt dépasse le double de celle du 60/40. Le gain de rendement moyen ne suffit donc pas à établir un avantage de Sharpe.

Pour `ew10`, les trois valeurs p brutes sont 0,215, 0,215 et 0,199, puis 0,355, 0,338 et 0,281. Dans chaque fenêtre, la plus petite valeur multipliée par trois fixe le maximum cumulé de la correction. Les résultats publiés, 0,597 et 0,844, tiennent compte de la précision avant arrondi.

</details>

<details>
<summary>Retrouver les dates, les risques et les statistiques de chaque simulation</summary>

Le premier ordre intervient le 12 janvier 2015, après six séances en liquidités incluses dans la mesure. L’ajout de la trace a laissé inchangés les 1 069 ordres, comparés par date, symbole et quantité, ainsi que les 27 statistiques du contrôle. Les ordres ont tous été exécutés, à partir de demandes créées à 10 h, heure de New York.

La suite démarre le 1er novembre 2024 avec un premier ordre le 4. Les traces sont coupées à la première séance de 2025 pour observer des portefeuilles déjà constitués. La dernière date disponible est le 23 juillet 2026, malgré une demande allant au 21 octobre.

| Mode | Fenêtre | Volatilité | Rendement annualisé | Recul maximal |
|---|---|---|---|---|
| stratégie | 2015-2024 | 23,2 % | 24,4 % | 49,6 % |
| SPY détenu | 2015-2024 | 17,6 % | 13,0 % | 33,7 % |
| 60/40 | 2015-2024 | 10,9 % | 8,5 % | 21,7 % |
| `ew10` | 2015-2024 | 23,4 % | 32,7 % | 37,7 % |
| stratégie | 2025-01 → 2026-07-23 | 24,0 % | 31,3 % | 16,1 % |
| SPY détenu | 2025-01 → 2026-07-23 | 17,6 % | 18,4 % | 18,7 % |
| 60/40 | 2025-01 → 2026-07-23 | 10,8 % | 12,7 % | 11,2 % |
| `ew10` | 2025-01 → 2026-07-23 | 22,2 % | 17,8 % | 24,1 % |

La trace reste inchangée pour 343 des 2 515 rendements de la première fenêtre (13,6 %) et 42 des 388 de la seconde (10,8 %). Ce décompte donne un indice des périodes en liquidités. Pour connaître les positions exactes, il faut consulter les avoirs.

Le tableau suivant reprend les rapports QC complets, y compris les mois de novembre et décembre 2024 pour la seconde simulation. Le Sharpe QC déduit un taux sans risque, ce qui pénalise davantage le portefeuille le moins volatil. Le classement du 60/40 et de SPY s’inverse ainsi entre les deux conventions sur la décennie.

| Mode | Simulation | Sharpe QC | Croissance annualisée | Recul maximal | Ordres |
|---|---|---|---|---|---|
| stratégie | 2015-2024 | 0,834 | 24,10 % | 49,6 % | 1069 |
| SPY détenu | 2015-2024 | 0,533 | 12,97 % | 33,7 % | 1 |
| 60/40 | 2015-2024 | 0,442 | 8,41 % | 21,7 % | 201 |
| `ew10` | 2015-2024 | 1,109 | 32,42 % | 37,7 % | 844 |
| stratégie | 2024-11 → 2026-07-23 | 0,989 | 32,85 % | 16,1 % | 204 |
| SPY détenu | 2024-11 → 2026-07-23 | 0,606 | 17,41 % | 18,7 % | 1 |
| 60/40 | 2024-11 → 2026-07-23 | 0,479 | 11,79 % | 11,2 % | 31 |
| `ew10` | 2024-11 → 2026-07-23 | 0,659 | 21,44 % | 24,1 % | 171 |

</details>

<details>
<summary>Distinguer le relevé historique du contrôle de la décennie</summary>

Le relevé du 6 août 2026 mentionne 2 914 séances, 1 250 ordres, un Sharpe de 0,819, une croissance annualisée de 24,25 %, un recul maximal de 40,50 % et un ratio de Sharpe probabiliste de 14,52 %. Il donne aussi un gain net de 1 141,6 % et 1 119 957 dollars pour 100 000 dollars initiaux. Ces deux expressions du gain ne coïncident pas arithmétiquement.

Le contrôle sur 2 516 séances donne 1 069 ordres, un gain net de 767 % et un ratio de Sharpe probabiliste de 18,0 %. À 24,25 % par an, un gain de 1 141,6 % supposerait environ 11,6 ans. L’ancienne période effective reste à établir. À série de valeurs identique sur la décennie, prolonger la simulation ne pourrait pas effacer un recul maximal déjà atteint de 49,6 %. La seule longueur de la période n’explique donc pas les 40,5 % du relevé antérieur.

</details>

## Fichiers — Deux carnets pour deux questions

### Reconnaître la direction de SPY

Dans [QuantBook](quantbook.ipynb), vérifiez la première et la dernière date des cours chargés. L’initialisation indique 2020–2024, mais la requête rétrospective donne 1 825 séances du 28 septembre 2012 au 31 décembre 2019. Le carnet construit seize variables par actif pour cinq actifs, puis extrait les colonnes de SPY pour la classification.

Sur les 365 observations qui suivent les 1 460 exemples d’apprentissage, la forêt retrouve 55,07 % des signes. La grille de 108 configurations donne un meilleur score de validation de 53,97 %. En avançant la fenêtre par blocs de 63 séances après 252 séances d’apprentissage, on obtient 53,24 %. Ces trois taux répondent à des découpages différents.

La simulation finale réajuste des modèles par actif et peut retenir deux positions au-dessus de 0,55 tous les cinq jours de cotation. Elle transforme 100 000 dollars en 134 263,41 dollars. Son univers et sa règle de décision diffèrent de ceux du programme LEAN.

### Modifier une hypothèse à la fois

Le [carnet de recherche](research.ipynb) charge 2 011 séances de 2018 à 2025 avec `yfinance`. Les résultats ci-dessous sont ceux des sorties conservées. Les liens ouvrent les figures archivées dans le [manifeste](assets/readme/MANIFEST.md). Leurs légendes proviennent d’une autre série de calculs. Pour cinquante arbres, par exemple, la figure donne 0,841 et la sortie actuelle 0,888.

| Expérience | Réglages comparés dans l’ordre | Sharpe du carnet dans cet ordre |
|---|---|---|
| [Nombre d’arbres](assets/readme/mrf-h1-nestimators.png) | 50 · 100 · 200 | 0,888 · 0,754 · 0,698 |
| [Profondeur](assets/readme/mrf-h2-maxdepth.png) | 3 · 5 · 10 | 0,658 · 0,754 · 1,084 |
| [Seuil de probabilité](assets/readme/mrf-h3-threshold.png) | 0,50 · 0,54 · 0,58 | 0,778 · 0,754 · 0,708 |
| [Taille de l’univers](assets/readme/mrf-h4-universe.png) | 5 · 10 · 15 titres | 1,046 · 0,754 · 0,868 |
| [Intervalle entre rééquilibrages](assets/readme/mrf-h5-trainfreq.png) | 5 · 10 · 20 séances | 0,488 · 0,754 · 0,857 |

La dernière expérience garde un apprentissage toutes les 21 séances. Seule la fréquence des décisions varie. Sur la [figure des importances](assets/readme/mrf-synthese.png), la position dans les bandes de prix occupe la première place. Elle décrit les séparations retenues par les arbres. Pour savoir si cette variable améliore les décisions futures, retirez-la puis comparez les deux modèles sur des dates restées à l’écart de tous ces essais.

<details>
<summary>Lire les cinq graphiques historiques avec leurs propres légendes</summary>

Dans chaque graphique, le panneau supérieur représente la valeur du portefeuille. Le panneau inférieur indique la perte depuis le dernier sommet. Les valeurs des légendes ci-dessous appartiennent à ces graphiques archivés.

![Nombre d’arbres, avec la courbe bleue des cinquante arbres en tête à droite et un creux vert marqué en 2023.](assets/readme/mrf-h1-nestimators.png)

Au dernier point, la courbe bleue de cinquante arbres dépasse les deux autres forêts. Suivez son recul au début de 2025 pour voir ce que le classement final laisse de côté.

![Profondeur des arbres, avec une courbe verte de profondeur dix qui dépasse six fois la mise initiale.](assets/readme/mrf-h2-maxdepth.png)

Le Sharpe de 1,064 pour une profondeur de dix est celui de la figure. Le contrôle pertinent serait de figer cette profondeur avant d’observer une nouvelle période.

![Seuil de probabilité, avec la courbe orange qui culmine début 2025 et la bleue qui la dépasse en fin de période.](assets/readme/mrf-h3-threshold.png)

Les seuils 0,50 et 0,54 échangent leur place selon la date à laquelle on arrête la lecture.

![Taille de l’univers, avec une courbe bleue de cinq titres qui se détache fortement à partir de 2024.](assets/readme/mrf-h4-universe.png)

Le Sharpe de 1,118 correspond ici à cinq titres. Modifier la taille de l’univers change en même temps les titres auxquels on s’expose.

![Fréquence de rééquilibrage, avec la courbe verte mensuelle au-dessus de la courbe orange et de la bleue hebdomadaire en fin de période.](assets/readme/mrf-h5-trainfreq.png)

L’écart entre les courbes grandit après 2022. Pour l’interpréter, comparez le nombre de transactions occasionnées par chaque cadence.

</details>

## Exécution

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-RandomForest"
```

Le fichier [config.json](config.json) identifie le projet Cloud 29434751. `mode` accepte `strategy` par défaut, `spy`, `6040` ou `ew10`. Les paramètres `start_date` et `end_date` prennent des dates au format `AAAAMMJJ`. Sans surcharge, les bornes sont `20150101` et `20241231`.

Les quatre modes prévoient soixante séances de préchauffage sans ordre ni trace. Les références retrouvent leurs poids le premier jour de cotation de chaque mois, une minute après l’ouverture. Pour reconstituer `shadow`, réunissez les séries `e0` à `e4` dans l’ordre des dates.

[Notice anglaise](README.en.md) · [Comparer avec le SVM](../ML-SVM/README.md) · [Étudier les arbres ajustés successivement](../ML-XGBoost/README.md) · [Retrouver les projets](../README.md)
