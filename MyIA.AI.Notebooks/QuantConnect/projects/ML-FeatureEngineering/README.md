# ML-FeatureEngineering — Trois noms pour un seul rendement

Les trois premières places du classement reviennent à `Return_20`, `Momentum_20` et `CumReturn_20`. Les trois scores sont identiques jusqu’à la sixième décimale. Avant de les confier à un modèle, prenez un crayon et deux cours de clôture. Combien d’informations différentes ces trois colonnes apportent-elles ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Dans le [carnet de recherche](quantbook.ipynb), partez des courbes et remontez aux formules. Pour comprendre la sélection d’actions, passez aux [poids du portefeuille](#du-score-au-poids). Si vous préparez une expérience, vérifiez d’abord [la date de la dernière cible](#à-la-frontière-de-la-fenêtre).

## Objectif — Reconnaître la même information sous plusieurs formes

Supposons que le cours soit passé de 100 à 105 en vingt séances. Diviser 105 par 100 et retirer un donne le même résultat que diviser la différence de 5 par le cours initial. Le rendement vaut 5 % dans les deux cas. Deux des colonnes utilisent `pct_change(20)`, la troisième écrit la seconde formule en toutes lettres.

Le carnet étudie les cours journaliers de SPY du 2 janvier 2020 au 31 décembre 2025. Les 1 508 observations initiales donnent 1 308 exemples complets une fois les fenêtres glissantes et le rendement du lendemain alignés. L’information mutuelle mesure ici la dépendance de chaque variable avec ce rendement. Les trois premières obtiennent **0,090108** chacune. Puisqu’on a soumis trois fois la même information au classement, il suffit d’une seule relation pour occuper le podium.

## Mesures — Du classement à la compression

Dans la [matrice de corrélation](feature_correlation.png), observez le carré rouge en haut à gauche. Le carnet affiche 1,000 pour chacune des trois paires. Plus loin, `ROC_10` et `Return_10` ont aussi une corrélation de 1. Cette fois les valeurs diffèrent d’un facteur cent. Une corrélation parfaite signale une relation linéaire et invite à revenir aux unités.

La [courbe de variance cumulée](pca_analysis.png) pose une autre question. Après standardisation, quatorze composantes principales suffisent à restituer 95 % de la variance des 45 colonnes. La courbe bleue atteint le seuil rouge à hauteur du repère vert. **Cette proportion décrit les variables d’entrée.** Il reste à mesurer ce que les composantes retenues permettent de prévoir le lendemain.

<details>
<summary>Comparer une sélection de colonnes à une projection</summary>

Réservez d’abord les dates les plus récentes pour le test. Sur le seul passé disponible, retirez les doublons, classez les variables puis ajustez la standardisation et la projection. Comparez, sur les mêmes dates de test, le modèle complet, le modèle sans doublons et le modèle qui reçoit les composantes. Recommencez en avançant la coupure.

Le carnet calcule ses diagnostics sur l’ensemble de la fenêtre. Réutiliser tels quels le classement ou la projection dans cette expérience ferait intervenir les dates de test dans la préparation du modèle.

</details>

## Fichiers — Trois ensembles de variables

| Étape | Entrées obtenues | Usage |
|---|---|---|
| Comparaison dans le carnet | 45 variables | Chercher les dépendances et la redondance sur SPY |
| Fonction de fin de carnet | 17 variables | Refaire les calculs sur une autre série de cours |
| Sélection dans LEAN | 18 variables | Classer des actions selon leur probabilité de hausse |

Le [carnet](quantbook.ipynb) se termine par une fonction réutilisable qui produit 17 colonnes, dont le jour de la semaine et le mois. Ce dernier exemple permet de comparer directement `Return_20` et `Momentum_20` sur les dernières dates de décembre.

Dans [main.py](main.py), `calculate_features` construit **18 variables techniques** pour chacune de dix actions. Aux douze indicateurs de départ s’ajoutent la tendance du volume, l’intensité de la tendance mesurée par l’ADX, la largeur relative des bandes de prix, l’amplitude normalisée, le rendement et la volatilité sur soixante séances. Les ratios fondamentaux évoqués dans la présentation du programme ne figurent pas dans le tableau renvoyé.

### Du score au poids

L’algorithme réentraîne chaque mois une forêt aléatoire et un modèle de gradient boosting sur un historique demandé de 252 séances par titre. Tous deux visent une hausse **à cinq séances**. Un lundi sur deux, le programme fait la moyenne des probabilités, retient au plus cinq titres au-dessus de 0,57 et leur répartit 90 % du capital en proportion de leur écart à 0,50.

Essayez trois scores fictifs de 0,57, 0,60 et 0,70. Le premier tombe exactement sur le seuil et reste dehors. Les deux autres s’écartent de 0,50 dans un rapport de un à deux. Leurs poids cibles sont donc de 30 % et 60 %.

### À la frontière de la fenêtre

Sur les cinq dernières dates de chaque historique d’apprentissage, le rendement futur manque. Le test `future_return > 0` le convertit pourtant en faux, puis en classe zéro. Quand `dropna()` intervient, ces étiquettes ont déjà l’apparence de réponses connues.

Pour isoler l’effet de cette convention, conservez le rendement futur jusqu’au filtrage, écartez les dates sans réponse et comparez les prédictions aux mêmes dates. Il faudra ensuite simuler les ordres et les frais pour évaluer la stratégie. Les diagnostics obtenus sur SPY ne donnent pas sa performance.

## Exécution

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-FeatureEngineering"
```

Le projet est fourni pour une exécution locale. Pour prolonger l’expérience, [la classification](../ML-Classification/README.md) suit une probabilité jusqu’à une décision et [la régression](../ML-Regression/README.md) examine l’effet des coûts sur le rendement prévu.

[Retrouver les projets](../README.md)
