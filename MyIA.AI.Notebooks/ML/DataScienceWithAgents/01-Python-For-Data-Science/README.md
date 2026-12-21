# Fondations Python — que mesure-t-on quand on regroupe les données ?

[↑ DataScienceWithAgents](../README.md) · [Suite du cours de machine learning →](../02-ML-Cours/README.md)

Chez les manchots de l’archipel Palmer, les becs longs sont-ils aussi les plus profonds ? Tracez un point par oiseau. La droite qui traverse le nuage descend. Demandez maintenant à tracer une droite par espèce. **Toutes les trois montent.** Entre ces deux dessins, personne n’a corrigé la moindre mesure.

Pour comprendre ce retournement, il faut savoir ce que représente un point, quelles observations ont été retenues et ce qui change quand on les rassemble. On apprend ici juste assez de Python pour remonter d’une affirmation à ses lignes de données. Le chemin commence par une liste de températures, passe par les tableaux de NumPy et les jointures de pandas, puis rejoint les relevés de terrain. Au terme du parcours, vous pourrez demander à un agent de refaire l’analyse et reconnaître, à quelques millièmes près, un calcul fait sur la mauvaise population.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour voir le phénomène, commencez par [les deux nuages de points](#autour-de-16). Pour apprendre à le reproduire, suivez le tableau dans l’ordre. Si vous manipulez déjà des tables, ouvrez le [journal de nettoyage](#autour-de-15) et décidez quelles lignes garder avant de regarder la solution.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| 1.1 | [Écrire un premier calcul](notebooks/PyDS-01-Python_pour_la_Data_Science-Python.ipynb) | Choisir un type, parcourir une liste et tester une fonction à la limite du domaine. | Débutant, aucun prérequis Python | [Un seuil](#autour-de-11) |
| 1.2 | [Manipuler des tableaux avec NumPy](notebooks/PyDS-02-Manipulation_de_Donnees_avec_NumPy-Python.ipynb) | Prévoir la forme d’un résultat avant de vectoriser le calcul. | Boucles et fonctions | [Deux axes](#autour-de-12) |
| 1.3 | [Analyser des tables avec pandas](notebooks/PyDS-03-Analyse_de_Donnees_avec_Pandas-Python.ipynb) | Filtrer, rapprocher des tables, agréger par date et retrouver les lignes qui ont contribué au résultat. | Tableaux et index | [Une moyenne](#autour-de-13) |
| 1.4 | [Visualiser avec Matplotlib et Seaborn](notebooks/PyDS-04-Visualisation_Matplotlib_Seaborn-Python.ipynb) | Choisir une représentation selon la question et lire les échelles avant de comparer. | Colonnes d’une table | [Un axe tronqué](#autour-de-14) |
| 1.5 | [Explorer et nettoyer les relevés de terrain](notebooks/PyDS-05-Exploration_Nettoyage_Donnees_Reelles-Python.ipynb) | Examiner les anomalies, documenter chaque décision et la confronter à une table de référence. | Sélection et regroupement | [Deux individus](#autour-de-15) |
| 1.6 | [Décrire des distributions et des associations](notebooks/PyDS-06-Statistiques_Descriptives-Python.ipynb) | Relier moyenne, médiane, dispersion et corrélation à la population étudiée. | Lecture d’un graphique | [Trois espèces](#autour-de-16) |

## Approfondissements — Licence

### Autour de 1.1

Une température de 38,0 figure bien dans la liste. Pourquoi la recherche des températures supérieures à 38 renvoie-t-elle une liste vide ? Écrivez le résultat attendu avant de remplacer `>` par `>=`. Reprenez ensuite le filtre sous forme de compréhension de liste. En vérifiant la sortie sur la valeur frontière, vous venez d’écrire le premier cas de test de votre sélection.

La somme `0.1 + 0.2` réserve une difficulté différente. Le nombre affiché garde la trace de l’approximation binaire. Quand deux calculs sur des réels doivent donner le même résultat, il faut choisir quelle différence on accepte. Comparez les types et les tests d’égalité dans la [version C# de 1.1](notebooks/PyDS-01-Python_pour_la_Data_Science-CSharp.ipynb).

### Autour de 1.2

Disposez les entiers de 1 à 6 sur deux lignes. En sommant sur l’axe 0, on rapproche les deux lignes et il reste un total par colonne, `[5, 7, 9]`. Sur l’axe 1, il reste un total par ligne, `[6, 15]`. Le même raisonnement permet de diagnostiquer une addition refusée. Pour ajouter une correction par ligne à un tableau de forme `(2, 3)`, essayez `(2,)` puis `(2, 1)`. NumPy aligne les dimensions à partir de la droite.

La somme des entiers de 0 à 999 999 vaut 499 999 500 000 par les deux méthodes du carnet. Sur l’exécution enregistrée, le calcul vectorisé prend environ 33 fois moins de temps que la boucle Python. La [comparaison entre boucle et instructions SIMD en C#](notebooks/PyDS-02-Manipulation_de_Donnees_avec_NumPy-CSharp.ipynb) donne un rapport de durées boucle/SIMD de 0,16. La boucle y gagne. Pour interpréter un chronométrage, commencez par nommer les deux implémentations comparées et vérifiez qu’elles produisent la même somme.

### Autour de 1.3

Dans l’exemple de jointure, deux clés ont une correspondance des deux côtés. `inner` rend deux lignes. `left` et `right` en rendent trois chacune, avec une ligne différente sans partenaire. `outer` en rend quatre. Relevez les clés absentes de chaque résultat. Deux tables de même longueur peuvent conduire à deux analyses différentes.

Même précaution avec les notes manquantes. La moyenne des notes observées vaut 17,33. Si on attribue la médiane de 12 aux cases vides, elle passe à 15,20. Quelle hypothèse sur les absents accepteriez-vous de défendre en publiant cette deuxième moyenne ? Cette question reviendra quand les valeurs manquantes seront des mesures de terrain.

### Autour de 1.4

Un histogramme répond à une question de fréquence. Entre 3 500 et 4 000 grammes, où les observations se concentrent-elles ? Essayez de répondre d’abord sur le panneau de droite, puis sur celui de gauche.

![À droite, l’axe des effectifs s’arrête à 12 et coupe les sommets de l’histogramme de gauche.](assets/readme/echelle.png)

*Les intervalles de masse et les effectifs sont identiques. La limite supérieure de droite masque les différences entre les classes les plus peuplées.*

Pour les exercices à compléter, écrivez une question en marge de chaque figure. Un histogramme renseigne sur les masses les plus fréquentes. Pour comparer leur dispersion selon l’espèce, faites apparaître les groupes. Pour relier deux mesures prises sur un même individu, conservez leurs couples dans un nuage de points.

### Autour de 1.5

Le [relevé brut](data/penguins_raw.csv) contient 344 observations et 17 colonnes. Aucune ligne ne se répète à l’identique. Pourtant, en prenant `studyName` et `Sample Number` pour clé, on trouve 124 répétitions. La clé proposée manque donc d’information. Si on cherche plutôt un doublon sur les quatre mesures physiques, pandas signale une paire. Regardez de près les fiches `N2A2` et `N38A2`. Pour chacune, les quatre cases sont vides. Ce qui coïncide ici, c’est l’absence de mesures. Les identifiants distinguent bien deux oiseaux.

Le journal du carnet consigne aussi les décisions de conserver. Les bornes calculées à partir de l’écart interquartile vont de 1 750 à 6 550 g. Toutes les masses observées sont à l’intérieur. La [table de référence](data/penguins.csv) conserve ces 344 observations sur huit colonnes. Ses 19 valeurs manquantes se répartissent entre onze indications de sexe et les quatre mesures absentes pour deux oiseaux. Le [parcours de nettoyage en C#](notebooks/PyDS-05-Exploration_Nettoyage_Donnees_Reelles-CSharp.ipynb) permet de retrouver ces décisions dans un autre langage.

### Autour de 1.6

La masse moyenne vaut 4 201,8 g, la médiane 4 050 g. Pour passer d’une description de la masse à une relation entre longueur et profondeur du bec, il faut définir quelles paires entrent dans le calcul. Voici une expérience à refaire depuis le répertoire de la série.

```python
import pandas as pd

table = pd.read_csv("data/penguins.csv")
x, y = "bill_length_mm", "bill_depth_mm"
becs = table.dropna(subset=[x, y])
print(len(becs), round(becs[x].corr(becs[y]), 3))
for espece, groupe in becs.groupby("species"):
    print(espece, len(groupe), round(groupe[x].corr(groupe[y]), 3))
```

![La droite descend quand on réunit les manchots et monte dans chacune des trois espèces.](assets/readme/correlation.png)

*Chaque point garde ses coordonnées. La couleur révèle que les Gentoo, aux becs souvent longs et peu profonds, occupent le bas droit du nuage commun.*

Sur les 342 paires, la corrélation vaut −0,235. Elle atteint +0,391 chez les Adélie, +0,654 chez les Chinstrap et +0,643 chez les Gentoo. Le déplacement des groupes les uns par rapport aux autres suffit ici à inverser la tendance observée dans chacun. C’est le paradoxe de Simpson. Une comparaison entre espèces et une comparaison entre individus d’une même espèce répondent à deux questions différentes. L’une comme l’autre laisse ouverte la question des causes.

Remplacez maintenant `dropna(subset=[x, y])` par `dropna()`. Il reste 333 individus et le coefficient passe à −0,229. On vient d’exiger, entre autres, que le sexe soit renseigné pour pouvoir mesurer le lien entre deux dimensions du bec. Comparez ce choix à celui du [carnet de statistiques en C#](notebooks/PyDS-06-Statistiques_Descriptives-CSharp.ipynb).

## Installation — Pratique

Depuis ce dossier, dans un environnement Python dédié, installez les bibliothèques et ouvrez JupyterLab. Python 3.13 convient pour suivre le parcours. Les fichiers de données sont fournis localement.

```bash
python -m pip install numpy pandas matplotlib seaborn jupyterlab pytest
python -m pytest -q tests
python -m jupyter lab
```

Dans JupyterLab, ouvrez les carnets sous [notebooks](notebooks/). Pour les variantes C#, choisissez le noyau `.net-csharp` de .NET Interactive. Les tests Python portent sur [les tableaux](tests/test_numpy_basics.py), [les opérations sur les tables](tests/test_pandas_basics.py) et [le nettoyage](tests/test_penguins_cleaning.py). Le dernier compare notamment les quatre mesures physiques à la référence.

## Pour aller plus loin — Découverte et recherche

Confiez la question du bec à [un premier agent de données](../06-Agents-de-Donnees/Day1-Foundations/Labs/AgD-01-PythonForDataScience-Python.ipynb). Demandez-lui d’indiquer les effectifs et d’expliquer son filtre. Vous disposez désormais d’un moyen de contrôler sa réponse. Le [premier atelier de machine learning](../02-ML-Cours/MLC-01-Workflow-ML-Python.ipynb) reprend ces choix de préparation avant d’entraîner un modèle. Pour étudier l’incertitude d’une estimation ou formuler une hypothèse causale, poursuivez avec les [probabilités](../../../Probas/README.md).

## Ressources et licence

La [fiche de provenance](data/PROVENANCE.md) précise la diffusion sous CC0 de la compilation *Palmer Penguins*, l’attribution attendue pour les relevés et la référence de [l’étude de terrain](https://doi.org/10.1371/journal.pone.0090081). Le [manifeste](assets/readme/MANIFEST.md) situe les deux graphiques dans les sorties des carnets.
