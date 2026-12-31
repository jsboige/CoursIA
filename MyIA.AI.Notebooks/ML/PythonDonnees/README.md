# PythonDonnees (01) — Fondations NumPy & Pandas

[← ML (famille parente)](../README.md) | [02-ML-Cours (suite) →](../DataScienceWithAgents/02-ML-Cours/README.md)

**Kernel** : Python 3 · **Bibliothèques** : NumPy, Pandas, matplotlib, seaborn · **Niveau** : débutant (socle de la formation)

**Environnement** : CPython 3.13 — la série n'embarque pas de `requirements.txt` ; les dépendances sont celles que les carnets importent (NumPy, Pandas, matplotlib, seaborn). Le carnet 1.1 n'utilise que la bibliothèque standard.

## Pourquoi cette série — découverte

Le socle Python data science qui précède tout le reste du fil Python et agents de la famille ML : **NumPy** pour les tableaux et la vectorisation, **Pandas** pour les données tabulaires.

Avant d'orchestrer des agents LLM qui *écrivent* du code data science (labs LangChain / Google ADK), il faut lire, transformer et visualiser soi-même des données. Cette série installe les deux briques indépassables : la **vectorisation** NumPy — pourquoi une opération sur un tableau est à la fois plus courte et plus rapide qu'une boucle Python — et le **DataFrame** Pandas, le conteneur tabulaire qui structure tout le travail ultérieur. Sans elles, les labs agentiques sont une boîte noire ; avec elles, on comprend *ce que* l'agent manipule et *pourquoi* son code tient.

La suite n'est pas un cours généraliste de Python : chaque notion est introduite parce qu'elle ressert deux cellules plus loin ou au carnet suivant. Les six carnets se lisent comme une **voie des prérequis** — le langage strict-minimum, puis le tableau, puis la table, puis la figure, puis le terrain réel, puis les chiffres — dont l'aboutissement est le socle Machine Learning canonique ([`02-ML-Cours`](../DataScienceWithAgents/02-ML-Cours/README.md)).

## Comment lire ce README — découverte

Le principe [« Choisir sa vitesse de lecture »](../../../README.md#choisir-sa-vitesse-de-lecture) distingue trois vitesses de lecture, qui suivent le même fil : le parcours principal, les approfondissements et la recherche.

- **Vous découvrez** : lisez les numéros nus du parcours principal, de 1.1 à 1.6, dans l'ordre, sans ouvrir une seule lettre. Ils forment à eux seuls le fil du socle : le langage strict-minimum, le tableau NumPy, la table Pandas, la figure, l'audit des données réelles et les statistiques descriptives.
- **Vous creusez un palier** : la section « Approfondissements » présente palier par palier ce que le carnet du palier montre et mesure — son noyau, son jeu de données et la mesure qui atteste le propos. Cette série ne compte **aucun carnet lettré** : les numéros nus sont tout le chemin, et la profondeur se prend dans le carnet lui-même.
- **Vous cherchez la recherche ou l'outillage** : « Références transverses » donne les travaux canoniques ancrés dans la série, « Pour prolonger » (en conclusion) donne les prolongements ; « Prérequis » et « Installation » donnent les prérequis et les noyaux.

Chaque section annonce son public dans son titre : découverte, Licence, recherche ou tous niveaux.

## Parcours principal — Licence

Les numéros nus forment le fil de la sous-série : le Python strict-minimum d'abord, puis le tableau vectorisé, la table tabulaire, la figure qui rend le tableau lisible, l'audit des données réelles, enfin les chiffres qui résument ces données propres.

| # | Notebook | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| 1.1 | [1.1-Python pour la data science](notebooks/PyDS-01-Python_pour_la_Data_Science-Python.ipynb) · [Version C#](notebooks/PyDS-01-Python_pour_la_Data_Science-CSharp.ipynb) · [Version Rust](notebooks/PyDS-01-Python_pour_la_Data_Science-Rust.ipynb) | Le strict-minimum de Python : types et conversions, structures (`list`/`tuple`/`dict`/`set`), fonctions et `return`, compréhensions, lecture-écriture de fichiers, lecture d'un *traceback* | Licence. Noyau `python3`, bibliothèque standard seule. Aucune connaissance préalable de NumPy ou Pandas. | [Autour de 1.1](#autour-de-11) : le carnet en détail. |
| 1.2 | [1.2-Manipulation de données avec NumPy](notebooks/PyDS-02-Manipulation_de_Donnees_avec_NumPy-Python.ipynb) | Le `ndarray` : forme (`shape`) et type (`dtype`), vectorisation contre boucle, broadcasting et son message d'erreur, masques booléens, sémantique de `axis`, tirage reproductible par graine | Licence. Noyau `python3`, NumPy. S'appuie sur 1.1 (listes, indexation, compréhensions). | [Autour de 1.2](#autour-de-12) : le carnet en détail. |
| 1.3 | [1.3-Analyse de données avec Pandas](notebooks/PyDS-03-Analyse_de_Donnees_avec_Pandas-Python.ipynb) | Le `DataFrame` : sélection et filtrage, jointures selon `how`, valeurs manquantes (`isna`/`dropna`/`fillna`), séries temporelles (`to_datetime`, `resample`), `read_csv` et ses arguments décisifs | Licence. Noyau `python3`, Pandas. S'appuie sur 1.2 (tableau, masque, indexation). | [Autour de 1.3](#autour-de-13) : le carnet en détail. |
| 1.4 | [1.4-Visualisation Matplotlib / Seaborn](notebooks/PyDS-04-Visualisation_Matplotlib_Seaborn-Python.ipynb) · [Version C#](notebooks/PyDS-04-Visualisation_Matplotlib_Seaborn-CSharp.ipynb) | Choisir le graphique selon la question posée ; construire une figure lisible ; reconnaître les erreurs classiques (axe tronqué, surcharge) ; passer à seaborn (`hue`, `pairplot`, heatmap) | Licence. Python : noyau `python3`, matplotlib et seaborn. C# : noyau `.net-csharp`, `Microsoft.Data.Analysis` (NuGet) et une boîte à outils de tracé SVG écrite pour l'exercice. Les deux s'appuient sur 1.3 (tables et colonnes). | [Autour de 1.4](#autour-de-14) : le carnet en détail. |
| 1.5 | [1.5-Exploration et nettoyage de données réelles](notebooks/PyDS-05-Exploration_Nettoyage_Donnees_Reelles-Python.ipynb) | L'audit de première rencontre (dimensions, types, manquants, doublons, plages), le nettoyage consigné dans un journal des décisions, la différence entre faux doublon et quasi-doublon, nettoyer sans supprimer | Licence. Noyau `python3`, Pandas. S'appuie sur 1.3 et sur le jeu brut `penguins_raw.csv`. | [Autour de 1.5](#autour-de-15) : le carnet en détail. |
| 1.6 | [1.6-Statistiques descriptives (Python)](notebooks/PyDS-06-Statistiques_Descriptives-Python.ipynb) · [Version C#](notebooks/PyDS-06-Statistiques_Descriptives-CSharp.ipynb) | Résumer une série (tendance centrale, dispersion, quartiles), reconnaître une distribution (skewness), calculer une corrélation et la tenir à distance de la causalité — le paradoxe de Simpson, mesuré ici | Python : noyau `python3`, Pandas. C# : noyau `.net-csharp`, bibliothèque standard .NET. Les deux s'appuient sur la table propre de 1.5 ; la suite (inférence, modèles) est dans [`Probas/`](../../Probas/README.md). | [Autour de 1.6](#autour-de-16) : le carnet en détail. |

> **Numérotation.** La série commence à `1.1` (Python strict-minimum pour lire 1.2). La continuité logique est `1.1` (Python) → `1.2` (NumPy) → `1.3` (Pandas) → `1.4` (Visualisation) → `1.5` (Exploration) → `1.6` (Statistiques) → [Lab 1](../AgentsDonnees/Day1-Foundations/Labs/AgD-01-PythonForDataScience-Python.ipynb) (mise en pratique) → [02-ML-Cours MLC-01](../DataScienceWithAgents/02-ML-Cours/MLC-01-Workflow-ML-Python.ipynb).

## Approfondissements — Licence et lectures avancées

Chaque palier a sa sous-section : ce que le carnet du palier montre et mesure, son noyau et son jeu de données, puis la mesure qui atteste son propos.

### Autour de 1.1

Le strict-minimum, et le geste de lire ses propres sorties.

**1.1** — [1.1-Python pour la data science](notebooks/PyDS-01-Python_pour_la_Data_Science-Python.ipynb)

- *Ce qu'on y apprend* : les types de base et leurs conversions, le choix de la bonne structure, la fonction qui **rend** (`return`) au lieu d'afficher, la compréhension de liste, la lecture-écriture d'un fichier avec ses fins de ligne, et le déchiffrement d'un *traceback*.
- *Noyau* : python3 (bibliothèque standard). *Dataset* : des relevés de température (Fahrenheit convertis en Celsius), un point, des ventes de la semaine, des espèces — des données écrites à la main dans le carnet.
- *Mesure* : `0.1 + 0.2` rend `0.30000000000000004` — l'arithmétique flottante n'est pas exacte ; `int(7.9)` rend `7`, convertir n'est pas arrondir ; la compréhension et la boucle donnent la même liste `[37.0, 37.3, 36.6, 38.0]`, et un filtre strict (`> 38`) rend une liste vide ; `readlines()` rend `'lundi,3\n'` — il faut `strip()` avant de convertir ; une fonction qui se termine par un `print` rend `None`.

### Autour de 1.2

Le tableau : trois contrats — performance, forme, reproductibilité.

**1.2** — [1.2-Manipulation de données avec NumPy](notebooks/PyDS-02-Manipulation_de_Donnees_avec_NumPy-Python.ipynb)

- *Ce qu'on y apprend* : le `ndarray` typé et contigu, la vectorisation qui bat la boucle, le broadcasting et son refus, le masque booléen comme idiome courant, `axis` et la dimension qu'il fait disparaître, l'indexation par tranches et l'indexation avancée.
- *Noyau* : python3 (NumPy). *Dataset* : tableaux NumPy construits à la main.
- *Mesure* : `arr.nbytes` vaut 40 octets de données contiguës contre 104 octets de pointeurs pour la liste équivalente ; `(2,3) + (2,)` refuse de se diffuser (`ValueError: operands could not be broadcast together`) ; `X.sum(axis=0)` rend `[5 7 9]` et `X.sum(axis=1)` rend `[6 15]` ; deux `default_rng(42)` successifs rendent le même tableau (`Identiques ? True`) ; le masque composé se compose avec `&`, jamais avec `and`.

### Autour de 1.3

La table : chaque choix se juge sur la statistique aval.

**1.3** — [1.3-Analyse de données avec Pandas](notebooks/PyDS-03-Analyse_de_Donnees_avec_Pandas-Python.ipynb)

- *Ce qu'on y apprend* : la `Series` et la sélection par étiquette, le filtrage booléen, la jointure et le rôle de `how`, le diagnostic des manquants avant leur traitement, le typage et l'agrégation du temps, et les deux arguments qui font de `read_csv` un vrai parseur.
- *Noyau* : python3 (Pandas). *Dataset* : les clients et leurs commandes, des notes d'élèves, puis des ventes datées.
- *Mesure* : la jointure rend 2 appariements en `inner`, 3 en `left`, 3 en `right`, 4 en `outer` ; `dropna` garde les notes observées et tire la moyenne à 17,33 quand `fillna` à la médiane (12,0) l'abaisse à 15,20 ; `resample('ME')` agrège les ventes mensuelles en 200, 200 puis 240.
- *Version C#* : [PyDS-03-Analyse_de_Donnees_avec_Pandas-CSharp](notebooks/PyDS-03-Analyse_de_Donnees_avec_Pandas-CSharp.ipynb) — jumeau standard sur `Microsoft.Data.Analysis` (NuGet) : construction, filtrage, `merge` par `how`, manquants, `resample` mensuel et `read_csv` ; mêmes valeurs, assertions exécutables, figure en SVG inline.
- *Accrétion from scratch* : [PyDS-03-Analyse_de_Donnees_avec_Pandas-BCL](notebooks/PyDS-03-Analyse_de_Donnees_avec_Pandas-From-Scratch-CSharp.ipynb) — réimplémentation BCL (aucun NuGet) d'un `DataFrame`, pour lire le contrat d'un tableau de données.

### Autour de 1.4

La figure : une question, un graphique, des unités dans les libellés.

**1.4** — [1.4-Visualisation Matplotlib / Seaborn](notebooks/PyDS-04-Visualisation_Matplotlib_Seaborn-Python.ipynb)

- *Ce qu'on y apprend* : construire une figure matplotlib et la lire, associer chaque question à son graphique, vérifier un axe de barres à ses deux bouts, connaître les deux erreurs classiques démontrées ici (axe tronqué, surcharge), et passer à seaborn — la couche statistique de matplotlib.
- *Version C#* : [PyDS-04-Visualisation_Matplotlib_Seaborn-CSharp](notebooks/PyDS-04-Visualisation_Matplotlib_Seaborn-CSharp.ipynb) — jumeau sur `Microsoft.Data.Analysis` (NuGet) : ni matplotlib ni seaborn n'existent en .NET, le carnet écrit donc sa propre boîte à outils de tracé qui produit du SVG ; mêmes données, mêmes valeurs, assertions exécutables.
- *Noyau* : python3 (matplotlib, seaborn) pour la version Python, `.net-csharp` pour la version C#. *Dataset* : manchots de Palmer (`data/penguins.csv`).
- *Mesure* : la heatmap de corrélation donne +0,87 pour les ailes et la masse, mais −0,24 pour la longueur et la profondeur du bec sur l'ensemble — alors qu'elles montent à +0,39…+0,65 au sein de chaque espèce ; la démonstration du plafond d'axe coupe 12 bandes alors que la plus peuplée atteint 39.

![À droite, l'axe des effectifs s'arrête à 12 et coupe les sommets de l'histogramme de gauche.](assets/readme/echelle.png)

Les deux panneaux répartissent les mêmes masses en grammes dans les mêmes intervalles. À gauche, l'axe va jusqu'à 40 : on lit que la bande la plus peuplée atteint 39 manchots et que les hauteurs de barres se distinguent. À droite, l'axe s'arrête à 12 : toutes les barres qui dépassent ce seuil sont tronquées au même niveau, et deux bandes de populations très différentes paraissent égales. Aucune donnée n'a changé — seule l'échelle affichée. Comparer deux groupes commence donc par vérifier les deux bouts de l'axe.

### Autour de 1.5

Le terrain réel : quatre verbes — auditer, statuer, consigner, comparer.

**1.5** — [1.5-Exploration et nettoyage de données réelles](notebooks/PyDS-05-Exploration_Nettoyage_Donnees_Reelles-Python.ipynb)

- *Ce qu'on y apprend* : l'audit de première rencontre, la distinction entre problème structurel, de saisie et d'observation, la différence entre faux doublon (collision de clé) et quasi-doublon (mesures identiques), et le principe que la table propre **garde** ce que l'analyse **filtre**.
- *Noyau* : python3 (Pandas). *Dataset* : `data/penguins_raw.csv`, le jeu brut de terrain.
- *Mesure* : le brut arrive en `(344, 17)` et ressort en `(344, 16)` après retrait de la colonne quasi vide ; 11 sexes inconnus et deux individus sans aucune mesure morphologique sont **conservés**, pas supprimés ; les doublons exacts sont 0, les doublons de clé 124 (légitimes : `Sample Number` se remet à zéro à chaque campagne), les doublons de mesures 1 paire, instruite → **deux individus distincts**, toutes deux conservées ; la règle IQR sur la masse donne les bornes `[1750, 6550]` et ne retire personne (plage observée 2700 à 6300 g) ; la table reconstruite `(344, 8)` rejoint la référence, effectifs par espèce 152, 124 et 68, aucune divergente sur les quatre mesures.

### Autour de 1.6

Les chiffres : ce qu'ils résument, et ce qu'ils ne concluent pas.

**1.6** — [1.6-Statistiques descriptives](notebooks/PyDS-06-Statistiques_Descriptives-Python.ipynb)

- *Ce qu'on y apprend* : choisir la bonne statistique de tendance centrale, mesurer la dispersion (étendue, écart-type, coefficient de variation, quartiles), lire une asymétrie et sa décomposition par sous-groupe, et tenir une corrélation à distance de la causalité.
- *Noyau* : python3 (Pandas). *Dataset* : la table propre issue de 1.5, et ses 342 mesures complètes.
- *Mesure* : masse moyenne 4201,8 g contre médiane 4050,0 g et mode Adelie (152 individus) ; étendue 3600 g, écart-type 802 g, coefficient de variation 19,1 % ; quartiles `[3550, 4050, 4750]` (IQR 1200 g) ; skewness +0,47 sur le mélange, décomposée en +0,29 (Adelie), +0,25 (Chinstrap) et +0,07 (Gentoo) ; la corrélation du bec vaut −0,235 sur l'ensemble contre +0,391, +0,654 et +0,643 par espèce.

![La droite descend quand on réunit les manchots et monte dans chacune des trois espèces.](assets/readme/correlation.png)

Le paradoxe de Simpson se lit sur ces deux panneaux. À gauche, tous les manchots confondus, la droite de régression descend : longueur et profondeur du bec paraissent anticorrelées. À droite, la même relation calculée dans chaque espèce monte dans les trois cas. C'est la répartition des espèces le long des deux axes qui produit la pente descendante du mélange, et non une relation inverse à l'intérieur d'une espèce. Une corrélation calculée sur un ensemble hétérogène décrit l'ensemble, pas les groupes : on la décompose avant de la discuter.

## L'arc pédagogique — découverte

Le fil rouge de la série : on installe le **langage** strict-minimum, puis on passe au **tableau** vectorisé, à la **table** tabulaire, à la **figure** qui la rend lisible, à l'**audit** des données réelles, et l'on clore par les **chiffres** qui résument ces données propres. Chaque carnet rend visible un concept-phare distinct, et le carnet suivant prend le geste du précédent comme acquis.

```mermaid
flowchart TD
    A["1.1 - Python pour la data science<br/>types, structures, fonctions, fichiers<br/>lire ses propres sorties"]
    B["1.2 - Manipulation de donnees avec NumPy<br/>ndarray, vectorisation, broadcasting<br/>masques, axis, graine"]
    C["1.3 - Analyse de donnees avec Pandas<br/>DataFrame, jointures, manquants<br/>temps, read_csv"]
    D["1.4 - Visualisation Matplotlib / Seaborn<br/>une question, un graphique<br/>erreurs classiques : axe, surcharge"]
    E["1.5 - Exploration et nettoyage<br/>auditer, statuer, consigner, comparer<br/>faux doublon et quasi-doublon"]
    F["1.6 - Statistiques descriptives<br/>tendance centrale, dispersion<br/>skewness, correlation"]
    A --> B --> C --> D --> E --> F
    D -. "la heatmap revele le signe inverse du bec" .-> F
    E -. "les bornes IQR deviennent les quartiles" .-> F
    F --> G["Lab 1 - Python for data science<br/>mise en pratique"]
    G --> H["2.1 - Workflow ML<br/>le socle scikit-learn"]
```

## Pédagogie — tous niveaux

Chaque carnet suit les mêmes conventions :

- **Concept-phare rendu visible.** Chaque carnet pose une démonstration non triviale qui exerce la capacité distinctive de l'outil — le refus du broadcasting, la lecture d'un axe tronqué, le quasi-doublon instruit, le signe de la corrélation inversé par le mélange des espèces.
- **Exemples résolus et exercices cohabitent.** Les cellules d'exemple (solutions complètes) ne sont jamais stubbées ; les cellules d'exercice sont laissées à compléter (`# TODO etudiant`, `# Etape N`, `# Indice` selon le carnet), avec au moins trois exercices par carnet, groupés dans un bloc d'exercices en fin de carnet. Le carnet s'exécute de bout en bout même exercices non complétés (jamais d'erreur volontaire).
- **Les sorties sont lues, pas seulement produites.** Chaque carnet s'arrête sur ses propres mesures (`0.30000000000000004`, `Identiques ? True`, `febriles : []`, `outer : 4` appariements rendus, `IQR masse : [3550, 4750]`, `correlation (ensemble) : -0.235`) et les met en discussion dans les sections qui suivent.
- **Citations ancrées.** Chaque carnet se clôt sur une cellule `## Références` qui reprend ses sources canoniques avec une glose en français ; les carnets 1.2 et 1.3 y insèrent en cours de route un repère en ligne (`> **Repère bibliographique.**`). La provenance des données de terrain est dans [`data/PROVENANCE.md`](data/PROVENANCE.md).
- **Sorties réelles committées.** Les carnets sont exécutés (kernel `python3`), outputs et `execution_count` inclus — la preuve d'exécution fait partie du livrable.

## Objectifs d'apprentissage (série) — découverte

À l'issue de la série, l'étudiant sait :

1. **Manier le Python dont on a besoin** : distinguer les types de base et convertir entre eux, choisir la structure qui porte la donnée, écrire une fonction qui rend une valeur, lire et écrire une compréhension, lire un fichier et un *traceback*.
2. **Vectoriser** : créer un `ndarray`, l'inspecter (`shape`, `dtype`), lui appliquer des opérations sans boucle explicite, et mesurer l'avantage obtenu sur la boucle Python.
3. **Propager une forme** : appliquer le broadcasting et savoir lire son message d'erreur, sélectionner par tranches, indexation avancée et masques booléens, et comprendre la sémantique de `axis` dans les réductions.
4. **Rendre reproductible un tirage** : paramétrer un aléa par sa graine (`default_rng(seed)`), pour qu'une expérience se rejoue à l'identique.
5. **Construire et interroger une table** : sélectionner et filtrer un `DataFrame`, choisir le `how` d'une jointure, diagnostiquer les valeurs manquantes avant de les traiter, typer et agréger le temps, lire un CSV avec les bons arguments.
6. **Rendre une figure lisible** : associer chaque question à son graphique, vérifier un axe à ses deux bouts, construire une figure titrée et annotée, et passer de matplotlib à seaborn.
7. **Auditer puis nettoyer** : conduire l'audit de première rencontre, statuer sur chaque anomalie, consigner chaque décision dans un journal, distinguer faux doublon et quasi-doublon, et nettoyer **sans supprimer** ce qui porte de l'information.
8. **Résumer sans conclure à tort** : choisir la statistique de tendance centrale pertinente, mesurer la dispersion, lire une asymétrie et sa décomposition par sous-groupe, et garder une corrélation à distance de la causalité.

## Prérequis — découverte

- **Python 3.10+** (annotations de type, f-strings). Aucune connaissance préalable de NumPy ou de Pandas n'est requise : le carnet 1.1 couvre les bases du langage utiles pour lire 1.2.
- **Les données** : le jeu de terrain de la série est versionné dans [`data/`](data/) — `penguins_raw.csv` (le brut) et `penguins.csv` (la table propre de référence), avec la provenance, la licence et les dimensions exactes dans [`data/PROVENANCE.md`](data/PROVENANCE.md).
- **Les tests** : [`tests/test_numpy_basics.py`](tests/test_numpy_basics.py), [`tests/test_pandas_basics.py`](tests/test_pandas_basics.py) et [`tests/test_penguins_cleaning.py`](tests/test_penguins_cleaning.py) — le dernier couvre le nettoyage de 1.5.

## Installation — pratique, tous niveaux

Un seul noyau porte la série : **`python3`**. Aucune installation n'est optionnelle pour les carnets qui la déclarent.

- **`python3`** : tous les carnets. Le 1.1 n'utilise que la bibliothèque standard ; les suivants importent leurs dépendances au fur et à mesure.
- **Dépendances** : `pip install numpy pandas matplotlib seaborn` installe ce que les carnets importent. Sans elles, la première cellule de code de 1.2 (`import numpy as np`) échoue avant tout calcul.

## Suite logique — découverte

Ces fondations posées, la formation se poursuit sur deux axes complémentaires :

- **[02-ML-Cours](../DataScienceWithAgents/02-ML-Cours/README.md)** — le socle scikit-learn canonique (workflow ML, descente de gradient, régression, arbres, biais-variance, clustering) qui ouvre la boîte noire de `fit()`.
- **[AgentsDonnees (06)](../AgentsDonnees/README.md)** — le track LangChain (labs) qui passe « de la data aux agents IA » : on y interroge un `DataFrame` et on y entraîne un modèle.

Le [Lab 1](../AgentsDonnees/Day1-Foundations/Labs/AgD-01-PythonForDataScience-Python.ipynb) fait le pont : il met en pratique, sur des ventes synthétiques, exactement les gestes posés ici.

## Références transverses — recherche

Les citations canoniques ancrées dans la série (cellule `## Références` de chaque carnet) incluent : Rossum, *The Python Tutorial* (chapitres 3 et 5, docs.python.org) et la documentation officielle « Reading and Writing Files » (le gestionnaire `with`, 1.1) ; Peters, *The Zen of Python* (`import this`, 1.1) ; Harris et al. 2020 (*Array programming with NumPy*, Nature 585) ; van der Walt, Colbert & Varoquaux 2011 (*The NumPy Array: A Structure for Efficient Numerical Computation*, *Computing in Science & Engineering* 13) ; Oliphant 2006 (*A Guide to NumPy*, Trelgol Publishing) — les trois du 1.2 ; McKinney 2010 (*Data Structures for Statistical Computing in Python*, SciPy 2010) et McKinney 2011 (*pandas: a Foundational Python Library for Data Analysis and Statistics*) — le 1.3 ; Hunter 2007 (« Matplotlib: A 2D Graphics Environment », *Computing in Science & Engineering* 9) et Waskom (*seaborn: statistical data visualization*) — le 1.4 ; Wickham 2014 (« Tidy Data », *Journal of Statistical Software* 59) — le 1.5 ; Pearson 1920 (« Notes on the History of Correlation », *Biometrika* 13) et Simpson 1951 (« The Interpretation of Interaction in Contingency Tables », *JRSS-B* 13) — le 1.6. McKinney, *Python for Data Analysis* (3ᵉ éd.) est cité par le 1.2, le 1.3 et le 1.6 ; VanderPlas 2016 (*Python Data Science Handbook*, O'Reilly) et Géron 2022 (*Hands-On Machine Learning with Scikit-Learn, Keras, and TensorFlow*, 3ᵉ éd.) par le 1.2. Les données de terrain viennent de la station Palmer LTER / K. Gorman (*Penguin size clutches*, 2007-2009) : voir [`data/PROVENANCE.md`](data/PROVENANCE.md).

## Conclusion — ce que vous emportez — découverte

La série s'ouvrait sur une thèse : *avant d'orchestrer un agent qui écrit du code data science, il faut savoir lire, transformer et visualiser des données soi-même*. Six carnets plus tard, cette compétence a un nom et des gestes : un tableau se vectorise au lieu de se boucler, une forme se propage ou se refuse avec un message qui se lit, une jointure se choisit selon ce qu'on accepte de perdre, une donnée manquante se traite selon la statistique qu'on vise, une figure se vérifie à ses deux bouts, un nettoyage se consigne, et un chiffre ne conclut jamais seul.

### Le fil rouge

Le geste du 1.1 — exécuter, puis **lire** la sortie — est le fil qui traverse toute la série. Le 1.2 le prolonge aux tableaux, le 1.3 aux tables, le 1.4 aux figures, le 1.5 aux anomalies, le 1.6 aux statistiques. C'est exactement le réflexe dont un agent a besoin pour que son code tienne : chaque décision se justifie par une mesure lisible, et non par une syntaxe qui a l'air correcte. Là où un lab agentique vous montrera un agent filtrer une table et annoncer un chiffre, vous saurez lire d'où il sort.

### Pour prolonger

- **Formaliser la suite** : [`Probas/`](../../Probas/README.md) prend la suite — « des observations à la décision » : inférence, théorie de la décision, modèles probabilistes sous PyMC, causalité. Le 1.6 envoie vers cette suite explicitement : les statistiques descriptives répondent « que voit-on », pas « est-ce réel ».
- **Monter d'un cran** : [`02-ML-Cours`](../DataScienceWithAgents/02-ML-Cours/README.md) applique le vocabulaire de cette série à des modèles — la table devient l'entrée du workflow ML, et la graine du 1.2 trouve sa suite dans la robustesse mesurée sur plusieurs graines (multi-seed).
- **Réviser par la lecture** : les sections « À retenir » et « Vérifiez votre compréhension » de chaque carnet se relisent comme des fiches ; les exercices de fin sont le vrai travail, la relecture n'est que la correction.

---

## Licence — tous niveaux

Voir la licence du repository principal.
