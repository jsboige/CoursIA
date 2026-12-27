# ML-Classification — Prévoir le sens de SPY avec une forêt chargée depuis l'Object Store

Ce projet LEAN charge depuis l'Object Store de QuantConnect une forêt aléatoire entraînée dans un carnet de recherche, puis l'applique chaque jour à SPY : position acheteuse au-dessus d'une probabilité de hausse de 0,55, liquidation sous 0,45. Sans modèle enregistré, l'algorithme ne prend aucune décision. Sur la période de test du [carnet](quantbook.ipynb), la forêt reconnaît 13 des 324 séances de hausse, et le carnet conclut `NO BEATS`.

## Quand la forêt manque les jours de hausse

Sur les 324 séances de hausse du test, le classifieur en reconnaît treize. Pourtant, il a raison plus de quatre fois sur dix. Pour réconcilier ces deux observations, il faut compter les baisses qu’il a su reconnaître, puis regarder combien de fois ses prévisions l’auraient réellement conduit à détenir SPY.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Le [carnet de classification](quantbook.ipynb) permet de refaire le décompte. Pour passer de la prévision à l’ordre, suivez [les deux seuils](#deux-seuils-et-une-mémoire). Pour essayer le modèle dans LEAN, vérifiez [ce que reçoit le programme](#exécution--du-carnet-à-lean).

## Objectif — Prévoir le signe du rendement suivant

À chaque clôture de SPY, le carnet réunit quinze variables tirées des prix, des rendements et de leurs fluctuations. La cible vaut un si le cours monte entre cette clôture et la suivante. Le rendement à venir reste dans le tableau jusqu’au retrait des données manquantes. La dernière clôture, pour laquelle on ne connaît pas encore la réponse, sort donc de l’échantillon.

Une forêt de cent arbres apprend sur 2 196 exemples du 2 février 2015 au 20 octobre 2023. Son exactitude atteint 78,55 % sur ces observations. Le carnet réserve la fin de la série au test, du 23 octobre 2023 au 30 décembre 2025.

## Mesures — Lire la matrice avant la courbe

| Séance observée | Baisse prédite | Hausse prédite |
|---|---:|---:|
| Baisse | 221 | 4 |
| Hausse | 311 | 13 |

Les 221 baisses et les 13 hausses reconnues donnent 234 bonnes réponses sur 549, soit **42,62 %**. Si la question porte uniquement sur les hausses, le dénominateur devient 324. Le rappel tombe à **4 %**. Le modèle a rarement annoncé une hausse, même pendant une période où le marché montait près de six jours sur dix.

Ouvrez la [distribution des probabilités](ml_classification_results.png). La plupart des observations se concentrent à gauche du trait rouge de 50 %. Le franchir suffit pour changer la classe prédite. Pour acheter, la stratégie demande davantage.

### Deux seuils et une mémoire

Au-dessus de 0,55, la stratégie vise une position acheteuse sur SPY. Sous 0,45, elle liquide la position éventuelle. Entre les deux, bornes comprises, elle conserve sa décision précédente. Une probabilité de 0,52 peut donc laisser deux portefeuilles dans des états opposés.

Le carnet applique à cette position le rendement de la séance **suivante**. Chaque changement de position coûte cinq points de base. Sur la période de test, la stratégie n’effectue que quatre transactions et reste investie pendant 2 % des séances.

| Sur les mêmes 549 séances | Sharpe | Croissance annualisée | Recul maximal |
|---|---:|---:|---:|
| Règle de la forêt | 0,915 | 1,7 % | 0,8 % |
| SPY conservé | 1,547 | 26,5 % | 18,8 % |

Le faible recul de la stratégie accompagne une présence très rare sur le marché. Pour le comprendre, comparez son exposition à celle de la détention continue avant d’y voir un talent pour prévoir les baisses.

<details>
<summary>Avancer la fenêtre de test et changer la graine</summary>

Le carnet réentraîne la forêt sur un historique croissant et rassemble cinq périodes de test successives, du 15 juillet 2020 au 30 décembre 2025. Les 1 373 séances ainsi obtenues couvrent une période plus longue que la coupe précédente. Selon la graine, l’exposition va de 60,3 à 67,2 % et le nombre de transactions de 64 à 82.

Sur les cinq graines, l’exactitude moyenne vaut 50,9 %, contre 55,0 % pour la règle qui annonce la classe majoritaire de l’apprentissage. Le test sur les erreurs favorise la règle majoritaire. Chaque graine donne son propre test sur les mêmes dates. La médiane des statistiques vaut 2,41 et celle des valeurs p vaut 0,016. Le Sharpe reste inférieur à celui de SPY pour chaque graine, avec un écart moyen de −0,465. Le carnet conclut `NO BEATS`.

</details>

## Logique de la stratégie — Deux seuils sur SPY

- Prédit la direction du marché (hausse/baisse) à T+1 via un classifieur RandomForest chargé depuis l'Object Store
- Prend position long lorsque la probabilité prédite dépasse 0,55
- Liquide la position lorsque la probabilité prédite passe sous 0,45
- Entre les deux seuils, conserve la décision précédente
- Trade SPY en quotidien, du 1er janvier 2018 au 1er janvier 2025, avec 100 000 dollars de capital initial sur marge et 50 séances de préchauffage

## Prérequis — Un modèle enregistré avant le backtest

Cette stratégie **nécessite un modèle pré-entraîné** stocké dans l'Object Store de QuantConnect. Sans l'artefact, `load_model` journalise l'erreur et laisse le modèle vide : le backtest se déroule, mais `OnData` s'arrête avant toute décision et aucun ordre n'est passé. Le [relevé Cloud](../../../../docs/qc/qc-strategies-status.md) de la tranche 25 a enregistré sur le projet `35167230` une erreur d'exécution, `joblib.loads` n'existant pas ; [main.py](main.py) lit désormais les octets avec `joblib.load`.

### Étapes de configuration

1. Ouvrir l'environnement de recherche QC
2. Exécuter le [carnet local](quantbook.ipynb) ou [`QC-Py-Research-01-Classification-Python.ipynb`](../../Python/research/QC-Py-Research-01-Classification-Python.ipynb) pour entraîner le modèle
3. Sauvegarder le modèle dans l'Object Store via `qb.object_store.save_bytes()` : la cellule de sauvegarde écrit les deux clés ci-dessous
4. Puis lancer cet algorithme en backtest

### Clés de l'Object Store

- `classification_model` — classifieur sklearn sérialisé avec `pickle.dumps` dans le carnet, relu par `joblib.load`
- `classification_config` — configuration JSON du modèle (colonnes de features, seuils, périodes et résultats)

## Fichiers — Ce que le modèle emporte

Le [carnet local](quantbook.ipynb) illustre la transmission d’un modèle par le stockage partagé de QuantConnect. Le [carnet du cours](../../Python/research/QC-Py-Research-01-Classification-Python.ipynb) reprend le thème. Le fichier [config.json](config.json) décrit le projet LEAN. La configuration produite à l’entraînement se trouve ailleurs, dans l’Object Store.

| Clé | Écriture dans le carnet | Lecture dans [main.py](main.py) |
|---|---|---|
| `classification_model` | Forêt sérialisée avec `pickle.dumps` | `joblib.load` lit les octets. Sans modèle chargé, `OnData` s’arrête avant toute décision. |
| `classification_config` | Colonnes, seuils, périodes et résultats en JSON | Le programme lit les noms de colonnes ou utilise une liste de repli. La méthode de décision utilise les seuils définis dans la classe. |

### Quinze valeurs dans le bon ordre

Le programme construit son vecteur à la main. Comparez une même date dans les deux environnements, en commençant par `volatility_20d`. Le carnet calcule l’écart-type glissant de vingt rendements. Dans `build_features`, même lorsque la fenêtre contient soixante prix, la boucle extrait au plus dix-neuf rendements. La condition qui en exige vingt échoue donc toujours et cette entrée vaut zéro.

Le contrôle le plus simple consiste à choisir une suite de prix dont les variations changent d’un jour à l’autre. Avant de comparer les probabilités dans les deux environnements, exigez que leurs variables aient le même ordre, la même définition et la même valeur à l’arrondi près.

## Conventions de nommage — PEP 8 et API LEAN

Les méthodes propres au projet (`load_model`, `setup_indicators`, `build_features`, `execute_trading_logic`) utilisent le naming `snake_case` selon les conventions PEP 8. Les méthodes appelées par le moteur (`Initialize`, `OnData`, `OnEndOfAlgorithm`) conservent leur naming PascalCase comme l'exige l'API.

## Exécution — Du carnet à LEAN

Utilisez un espace de recherche isolé avec les données journalières de SPY et les dépendances Python de la forêt. La cellule de sauvegarde écrit les deux clés ci-dessus. Vérifiez leur destination avant de l’exécuter et ne chargez que des artefacts de confiance. Pour comprendre la transmission, suivez `Initialize`, `load_model`, `OnData`, puis `execute_trading_logic`.

La fenêtre par défaut de [main.py](main.py) commence en 2018. La forêt de la coupe unique a déjà vu des données allant jusqu’en octobre 2023. Pour évaluer un modèle figé, commencez après la fin de son apprentissage, une fois sa dernière cible observable. Le seul succès du chargement ne garantit aucune indépendance temporelle.

[Configurer LEAN](../../GETTING-STARTED.md) · [Étudier la construction des variables](../ML-FeatureEngineering/README.md) · [Passer du signe à l’amplitude](../ML-Regression/README.md) · [Retrouver les projets](../README.md)
