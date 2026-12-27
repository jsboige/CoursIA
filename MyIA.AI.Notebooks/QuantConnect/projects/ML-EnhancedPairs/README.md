# ML-EnhancedPairs — Que prédit une forêt juste à 99,4 % ?

Le cours d’un fonds s’écarte de celui de son partenaire. Pour ouvrir une position, on aimerait savoir si l’écart va se refermer assez vite pour couvrir les frais. Or le [carnet](quantbook.ipynb) pose à la forêt une question à laquelle les cours du jour permettent déjà de répondre. C’est en retrouvant cette question que l’on peut comprendre comment une excellente exactitude coexiste avec un Sharpe négatif.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Partez de [l’écart entre deux cours](#objectif--mesurer-un-écart-et-définir-la-cible). Pour tester l’apport du regroupement, passez aux [deux simulations Cloud](#mesures--quand-la-liste-des-paires-change). Le carnet permet de suivre le calcul sur une paire précise.

## Objectif — Mesurer un écart et définir la cible

Pour comparer deux fonds dont les parts n’ont pas le même prix, on estime par moindres carrés la pente qui relie leurs cours. Dans `CalculateSpread`, la régression estime aussi une constante. Pour construire l’écart, la fonction retranche au premier cours le seul produit de la pente par le second cours. Sur SPY et QQQ, le carnet obtient un coefficient de 1,226. Il estime à 42,8 séances la demi-vie de l’écart, le temps caractéristique pour résorber la moitié d’un écart à l’équilibre.

Dans [main.py](main.py), un test ADF sur cet écart écarte les paires dont la valeur p dépasse 0,05. La demi-vie doit rester entre 5 et 60 séances. On centre ensuite l’écart sur sa moyenne à vingt séances et on le divise par son écart-type sur la même fenêtre. Le résultat, **z**, indique de combien d’écarts-types les deux titres se sont éloignés.

La forêt reçoit z, la demi-vie, un indicateur de volatilité et la variation de l’écart sur cinq séances. Elle doit reconnaître les observations où **la valeur absolue de z dépasse 2**. On peut donc reconstruire sa cible à partir de sa première entrée. Pour évaluer une prévision de convergence, il faudrait définir une réponse future, par exemple le gain des deux positions à un horizon fixé, frais déduits.

## Mesures — Quand la liste des paires change

Avec `useClusterPairs=false`, la valeur par défaut, le programme examine XLE/XLP, XLV/XLU, XLF/XLK, XLY/XLP et XLK/XLE. Avec `true`, il cherche chaque mois des voisins parmi les mêmes sept fonds. Que coûte ce changement de partenaires ?

| Mesure Cloud, 2015–2024 | Paires fixes | Regroupement PCA et OPTICS |
|---|---:|---:|
| Sharpe | −2,486 | −1,415 |
| Rendement annuel composé | −0,361 % | −0,857 % |
| Recul maximal | 4,900 % | 12,700 % |
| Ordres | 158 | 540 |
| Rotation | 1,58 % | 6,01 % |
| Frais | 920 $ | 2 984 $ |
| Résultat net | −3,55 % | −8,25 % |

En simulation, avec 100 000 dollars sur marge et le modèle de courtage d’Interactive Brokers, du 1er janvier 2015 au 31 décembre 2024, le Sharpe se rapproche de zéro tandis que les pertes et les frais augmentent. Le regroupement fait passer les ordres de 158 à 540, soit 3,4 fois plus, et les frais de 920 à 2 984 dollars, soit 3,2 fois plus. Le verdict **`NO BEATS`** concerne ce petit univers. Sur sept fonds sectoriels américains voisins, OPTICS fragmente l’univers sans écarter les rapprochements sectoriels trompeurs. L’exemple 9 du chapitre 6 de *Hands-On AI Trading* étudie le regroupement à l’échelle de l’univers IWB, environ mille actions américaines (927 après nettoyage des données manquantes), où le nombre de combinaisons à examiner est bien plus grand. Son carnet de référence, `06 Applied Machine Learning/09 ML Trading Pairs Selection/research.ipynb` dans le dépôt `HandsOnAITradingBook` (commit `e025f21`), place ce regroupement avant la cointégration ; ce mode de [main.py](main.py) en reprend les étapes 1 et 2.

<details>
<summary>Suivre une paire du regroupement aux ordres</summary>

Au premier jour de bourse du mois (`MonthStart("SPY")`), `UpdateClusterPairs` standardise trois ans de rendements journaliers, en extrait trois composantes principales et applique OPTICS aux expositions obtenues. Il combine les fonds au sein de chaque groupe en excluant les points classés comme bruit. Le regroupement précède donc la cointégration : les paires candidates passent ensuite par les mêmes filtres que les paires fixes, le test ADF et la demi-vie, avant d’alimenter la forêt. Si aucune paire ne ressort, la liste précédente reste en place, initialement celle des paires fixes.

La forêt est entraînée le lundi. Le calcul du régime de volatilité mérite une comparaison entre `PrepareMLFeatures` et `Rebalance`. Le premier compare la volatilité sur vingt séances à sa moyenne mobile sur soixante. Le second la compare à la moyenne des volatilités calculées sur soixante séances.

Chaque jour, la probabilité estimée multipliée par la valeur absolue de z classe les paires. Le programme retient les trois premières au plus, liquide les positions puis vérifie le seuil d’entrée. Au-dessus de +2, il vend à découvert le premier fonds et achète le second. Sous −2, il inverse les rôles. Chaque ordre vise 45 % du capital en valeur absolue. Si deux paires partagent XLP, une nouvelle cible sur ce fonds peut remplacer celle de la paire précédente. Le coefficient de couverture utilisé pour calculer l’écart ne fixe donc pas les poids du portefeuille.

</details>

## Fichiers

Dans [quantbook.ipynb](quantbook.ipynb), les dates configurées couvrent 2020–2025. La requête de 1 825 barres (`365*5`) remonte pourtant depuis le début de cette période. Le mécanisme : `qb.History` recule depuis `qb.Time`, que le carnet, dans un QuantBook neuf, ne fixe qu’au début de la période déclarée. La sortie va du **28 septembre 2012 au 31 décembre 2019**. La fenêtre s’arrête donc avant la crise du COVID et le repli de 2022, deux régimes qu’une stratégie de paires devrait justement traverser ; le carnet ne dit rien de 2020 à 2025. Parmi SPY, QQQ, IWM, EFA et AGG, seuls les trois premiers fournissent des cours. Seule la paire SPY/QQQ passe le filtre.

Sur la cible de seuil, la forêt obtient 1,000 à l’apprentissage et 0,994 sur les 20 % de fin de série. La simulation réajuste ensuite le modèle sur la fenêtre qu’elle parcourt, sans déduire de frais. Elle affiche un Sharpe de −1,360, un rendement annualisé de 0,2 % et un recul de 6 %. La [figure des seuils](ml_enhanced_pairs_analysis.png) montre les effets du seuil sur z et de celui sur la probabilité. Le regroupement se teste dans [main.py](main.py). Les valeurs de référence et les champs « à remplir » des conclusions du carnet, par exemple « Sharpe ~1.2-1.8 (2020-2025) », ne sont pas des mesures et ne sont pas reportés dans le tableau Cloud.

## Exécution

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-EnhancedPairs"
```

Pour reproduire la comparaison, changez uniquement `useClusterPairs`. Le projet Cloud `37318734` identifie les deux simulations sous les noms `18961-baseline-fixed-pairs` et `18961-cluster-pca-optics`.

[Retrouver les projets](../README.md) · [Comparer des prédictions de nature différente](../ML-Ensemble/README.md)
