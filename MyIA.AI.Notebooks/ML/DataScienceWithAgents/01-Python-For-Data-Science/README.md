# 01-Python-For-Data-Science — Fondations NumPy & Pandas

[← DataScienceWithAgents (série parente)](../README.md) | [02-ML-Cours (suite) →](../02-ML-Cours/README.md)

**Kernel** : Python 3 · **Bibliothèques** : NumPy, Pandas, matplotlib, seaborn · **Niveau** : débutant (socle de la formation)

**Environnement** : CPython 3.13 — la série n'embarque pas de `requirements.txt` ; les dépendances sont celles que les carnets importent (NumPy, Pandas, matplotlib, seaborn). Le carnet 1.1 n'utilise que la bibliothèque standard.

## Pourquoi cette série — découverte

Le socle Python data science qui précède tout le reste de la formation `DataScienceWithAgents` : **NumPy** pour les tableaux et la vectorisation, **Pandas** pour les données tabulaires.

Avant d'orchestrer des agents LLM qui *écrivent* du code data science (labs LangChain / Google ADK), il faut lire, transformer et visualiser soi-même des données. Cette série installe les deux briques indépassables : la **vectorisation** NumPy — pourquoi une opération sur un tableau est à la fois plus courte et plus rapide qu'une boucle Python — et le **DataFrame** Pandas, le conteneur tabulaire qui structure tout le travail ultérieur. Sans elles, les labs agentiques sont une boîte noire ; avec elles, on comprend *ce que* l'agent manipule et *pourquoi* son code tient.

La suite n'est pas un cours généraliste de Python : chaque notion est introduite parce qu'elle ressert deux cellules plus loin ou au carnet suivant. Les six carnets se lisent comme une **voie des prérequis** — le langage strict-minimum, puis le tableau, puis la table, puis la figure, puis le terrain réel, puis les chiffres — dont l'aboutissement est le socle Machine Learning canonique ([`02-ML-Cours`](../02-ML-Cours/README.md)).

## Comment lire ce README — découverte

Le principe [« Choisir sa vitesse de lecture »](../../../../README.md#choisir-sa-vitesse-de-lecture) distingue trois vitesses de lecture, qui suivent le même fil : le parcours principal, les approfondissements et la recherche.

- **Vous découvrez** : lisez les numéros nus du parcours principal, de 1.1 à 1.6, dans l'ordre, sans ouvrir une seule lettre. Ils forment à eux seuls le fil du socle : le langage strict-minimum, le tableau NumPy, la table Pandas, la figure, l'audit des données réelles et les statistiques descriptives.
- **Vous creusez un palier** : la section « Approfondissements » présente palier par palier ce que le carnet du palier montre et mesure — son noyau, son jeu de données et la mesure qui atteste le propos. Cette série ne compte **aucun carnet lettré** : les numéros nus sont tout le chemin, et la profondeur se prend dans le carnet lui-même.
- **Vous cherchez la recherche ou l'outillage** : « Références transverses » donne les travaux canoniques ancrés dans la série, « Pour aller plus loin » (au bas de ce README) donne les prolongements ; « Prérequis » et « Installation » donnent les prérequis et les noyaux.

Chaque section annonce son public dans son titre : découverte, Licence, recherche ou tous niveaux.

## Parcours principal — Licence

Les numéros nus forment le fil de la sous-série : le Python strict-minimum d'abord, puis le tableau vectorisé, la table tabulaire, la figure qui rend le tableau lisible, l'audit des données réelles, enfin les chiffres qui résument ces données propres.

| # | Notebook | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| 1.1 | [1.1-Python pour la data science](notebooks/PyDS-01-Python_pour_la_Data_Science-Python.ipynb) | Le strict-minimum de Python : types et conversions, structures (`list`/`tuple`/`dict`/`set`), fonctions et `return`, compréhensions, lecture-écriture de fichiers, lecture d'un *traceback* | Licence. Noyau `python3`, bibliothèque standard seule. Aucune connaissance préalable de NumPy ou Pandas. | [Autour de 1.1](#autour-de-11) : le carnet en détail. |
| 1.2 | [1.2-Manipulation de données avec NumPy](notebooks/PyDS-02-Manipulation_de_Donnees_avec_NumPy-Python.ipynb) | Le `ndarray` : forme (`shape`) et type (`dtype`), vectorisation contre boucle, broadcasting et son message d'erreur, masques booléens, sémantique de `axis`, tirage reproductible par graine | Licence. Noyau `python3`, NumPy. Pose sur 1.1 (listes, indexation, comprehensions). | [Autour de 1.2](#autour-de-12) : le carnet en détail. |
| 1.3 | [1.3-Analyse de données avec Pandas](notebooks/PyDS-03-Analyse_de_Donnees_avec_Pandas-Python.ipynb) | Le `DataFrame` : sélection et filtrage, jointures selon `how`, valeurs manquantes (`isna`/`dropna`/`fillna`), séries temporelles (`to_datetime`, `resample`), `read_csv` et ses arguments décisifs | Licence. Noyau `python3`, Pandas. Pose sur 1.2 (tableau, masque, indexation). | [Autour de 1.3](#autour-de-13) : le carnet en détail. |
| 1.4 | [1.4-Visualisation Matplotlib / Seaborn](notebooks/PyDS-04-Visualisation_Matplotlib_Seaborn-Python.ipynb) | Choisir le graphique selon la question posée ; construire une figure lisible ; reconnaître les erreurs classiques (axe tronqué, surcharge) ; passer à seaborn (`hue`, `pairplot`, heatmap) | Licence. Noyau `python3`, matplotlib et seaborn. Pose sur 1.3 (tables et colonnes). | [Autour de 1.4](#autour-de-14) : le carnet en détail. |
| 1.5 | [1.5-Exploration et nettoyage de données réelles](notebooks/PyDS-05-Exploration_Nettoyage_Donnees_Reelles-Python.ipynb) | L'audit de première rencontre (dimensions, types, manquants, doublons, plages), le nettoyage consigné dans un journal des décisions, la différence entre faux doublon et quasi-doublon, nettoyer sans supprimer | Licence. Noyau `python3`, Pandas. Pose sur 1.3 et sur le jeu brut `penguins_raw.csv`. | [Autour de 1.5](#autour-de-15) : le carnet en détail. |
| 1.6 | [1.6-Statistiques descriptives](notebooks/PyDS-06-Statistiques_Descriptives-Python.ipynb) | Résumer une série (tendance centrale, dispersion, quartiles), reconnaître une distribution (skewness), calculer une corrélation et la tenir à distance de la causalité — le paradoxe de Simpson, mesuré ici | Licence. Noyau `python3`, Pandas. Pose sur la table propre de 1.5 ; la suite (inférence, modèles) est dans [`Probas/`](../../../Probas/README.md). | [Autour de 1.6](#autour-de-16) : le carnet en détail. |

> **Numérotation.** La série commence à `1.1` (Python strict-minimum pour lire 1.2). La continuité logique est `1.1` (Python) → `1.2` (NumPy) → `1.3` (Pandas) → `1.4` (Visualisation) → `1.5` (Exploration) → `1.6` (Statistiques) → [Lab 1](../06-Agents-de-Donnees/Day1-Foundations/Labs/Lab1-PythonForDataScience.ipynb) (mise en pratique) → [02-ML-Cours 2.1](../02-ML-Cours/2.1-Workflow-ML.ipynb).

## Approfondissements — Licence et lectures avancées

Chaque palier a sa sous-section : ce que le carnet du palier montre et mesure, son noyau et son jeu de données, puis la mesure qui atteste son propos.

### Autour de 1.1

Le strict-minimum, et le geste de lire ses propres sorties.

**1.1** — [1.1-Python pour la data science](notebooks/PyDS-01-Python_pour_la_Data_Science-Python.ipynb)

- *Ce qu'on y apprend* : les types de base et leurs conversions, le choix de la bonne structure, la fonction qui **rend** (`return`) au lieu d'afficher, la compréhension de liste, la lecture-écriture d'un fichier avec ses fins de ligne, et le déchiffrement d'un *traceback*.
- *Noyau* : python3 (bibliothèque standard). *Dataset* : séries de températures et de ventes hebdomadaires, écrite à la main.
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
- *Noyau* : python3 (Pandas). *Dataset* : tables de clients et de commandes, transactions datées.
- *Mesure* : la jointure rend 2 appariements en `inner`, 3 en `left`, 3 en `right`, 4 en `outer` ; `dropna` garde les notes observées et tire la moyenne à 17,33 quand `fillna` à la médiane (12,0) l'abaisse à 15,20 ; `resample('ME')` agrège les transactions en 200, 200 puis 240.

### Autour de 1.4

La figure : une question, un graphique, des unités dans les libellés.

**1.4** — [1.4-Visualisation Matplotlib / Seaborn](notebooks/PyDS-04-Visualisation_Matplotlib_Seaborn-Python.ipynb)

- *Ce qu'on y apprend* : construire une figure matplotlib et la lire, associer chaque question à son graphique, vérifier un axe de barres à ses deux bouts, connaître les deux erreurs classiques démontrées ici (axe tronqué, surcharge), et passer à seaborn — la couche statistique de matplotlib.
- *Noyau* : python3 (matplotlib, seaborn). *Dataset* : manchots de Palmer (`data/penguins.csv`).
- *Mesure* : la heatmap de corrélation donne +0,87 pour les ailes et la masse, mais −0,24 pour la longueur et la profondeur du bec sur l'ensemble — alors que les valeurs montent à +0,39, +0,65 et +0,64 au sein de chaque espèce ; la démonstration du plafond d'axe coupe 12 bandes alors que la plus peuplée en atteint 39.

### Autour de 1.5

Le terrain réel : quatre verbes — auditer, statuer, consigner, comparer.

**1.5** — [1.5-Exploration et nettoyage de données réelles](notebooks/PyDS-05-Exploration_Nettoyage_Donnees_Reelles-Python.ipynb)

- *Ce qu'on y apprend* : l'audit de première rencontre, la distinction entre problème structurel, de saisie et d'observation, la différence entre faux doublon (collision de clé) et quasi-doublon (mesures identiques), et le principe que la table propre **conserve** ce que l'analyse **filtre**.
- *Noyau* : python3 (Pandas). *Dataset* : `data/penguins_raw.csv`, le jeu brut de terrain.
- *Mesure* : le brut arrive en `(344, 17)` et ressort en `(344, 16)` après retrait de la colonne quasi vide ; 11 sexes inconnus et deux individus sans aucune mesure morphologique sont **conservés**, pas supprimés ; les doublons exacts sont 0, les doublons de clé 124 (légitimes : un numéro par campagne), les quasi-doublons 1 paire, instruit comme **deux** individus distincts ; la règle IQR sur la masse donne les bornes `[1750, 6550]` et ne retire personne (plage observée 2700 à 6300 g) ; la table reconstruite `(344, 8)` rejoint la référence, effectifs par espèce 152, 124 et 68, aucune divergente sur les quatre mesures.

### Autour de 1.6

Les chiffres : ce qu'ils résument, et ce qu'ils ne concluent pas.

**1.6** — [1.6-Statistiques descriptives](notebooks/PyDS-06-Statistiques_Descriptives-Python.ipynb)

- *Ce qu'on y apprend* : choisir la bonne statistique de tendance centrale, mesurer la dispersion (étendue, écart-type, coefficient de variation, quartiles), lire une asymétrie et sa décomposition par sous-groupe, et tenir une corrélation à distance de la causalité.
- *Noyau* : python3 (Pandas). *Dataset* : la table propre issue de 1.5, et ses 342 mesures complètes.
- *Mesure* : masse moyenne 4201,8 g contre médiane 4050,0 g et mode Adelie (152 individus) ; étendue 3600 g, écart-type 802 g, coefficient de variation 19,1 % ; quartiles `[3550, 4050, 4750]` (IQR 1200 g) ; skewness +0,47 sur le mélange, décomposée en +0,29 (Adelie), +0,25 (Chinstrap) et +0,07 (Gentoo) ; la corrélation du bec vaut −0,235 sur l'ensemble contre +0,391, +0,654 et +0,643 par espèce.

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
- **Exemples résolus et exercices cohabitent.** Les cellules d'exemple (solutions complètes) ne sont jamais stubbées ; les cellules d'exercice sont laissées à compléter (`# TODO etudiant`), avec indices et `# Etape N`. Le carnet s'exécute de bout en bout même exercices non complétés (jamais d'erreur volontaire).
- **Les sorties sont lues, pas seulement produites.** Chaque carnet s'interrompt sur ses propres mesures (`0.30000000000000004`, `Identiques ? True`, `febriles : []`, `outer : 4`, `[3550, 4750]`, `-0.235`) et les met en discussion dans les sections qui suivent.
- **Citations ancrées.** Chaque concept fondateur renvoie à son article canonique (blocknote `> **Référence.**` et cellule `## References` finale avec glose en français) ; la provenance des données de terrain est dans [`data/PROVENANCE.md`](data/PROVENANCE.md).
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
- **Dépendances** : `pip install numpy pandas matplotlib seaborn` installe ce que les carnets importent. Sans elles, 1.2 lève une `ImportError` dès la première cellule.

## Suite logique — découverte

Ces fondations posées, la formation se poursuit sur deux axes complémentaires :

- **[02-ML-Cours](../02-ML-Cours/README.md)** — le socle scikit-learn canonique (workflow ML, descente de gradient, régression, arbres, biais-variance, clustering) qui ouvre la boîte noire de `fit()`.
- **[06-Agents-de-Donnees](../06-Agents-de-Donnees/README.md)** — le track LangChain (labs) qui passe « de la data aux agents IA » : on y interroge un `DataFrame` et on y entraîne un modèle.

Le [Lab 1](../06-Agents-de-Donnees/Day1-Foundations/Labs/Lab1-PythonForDataScience.ipynb) fait le pont : il met en pratique, sur des données de ventes, exactement les gestes posés ici.

## Références transverses — recherche

Les citations canoniques ancrées dans la série (cellule `## References` de chaque carnet) incluent : Van Rossum 1995 (*Python reference manual* — la syntaxe et la sémantique du langage, cadre du 1.1) ; Peters, Harvey & Dehghani 2021 (*Python tutorial*) ; Harris et al. 2020 (*Array programming with NumPy*, Nature 585) ; Oliphant 2006 (*Array programming with NumPy*, *Computing in Science & Engineering* 8) ; van der Walt et al. 2011 (*The NumPy array: a structure for efficient numerical computation*, *Computing in Science & Engineering* 13) ; McKinney 2010 (*Data structures for statistical computing in Python*, *Science in Python Conference*) et 2022 (*pandas 1.5.3*, *Zenodo*) ; Hunter 2007 (*Matplotlib: A 2D graphics environment*, *Computing in Science & Engineering* 9) ; Waskom 2021 (*seaborn: statistical data visualization*, *Journal of Open Source Software* 6) ; Wickham 2014 (*Tidy data*, *Journal of Statistical Software* 59) ; Pearson 1920 (*On a new form of the correlation between two variables*, *Biometrika* 15) ; Simpson 1951 (*The interpretation of interaction in contingency tables*, *JRSS* 15) ; Gorman, Williams & Fraser 2014 (*Ecological sexual dimorphism and environmental variability within a community of Antarctic penguins*, *PLoS ONE* 9) ; VanderPlas 2016 (*Python Data Science Handbook*, O'Reilly) ; Géron 2022 (*Hands-On Machine Learning with Scikit-Learn, Keras and TensorFlow*, 3ᵉ éd.).

## Conclusion — ce que vous emportez — découverte

La série s'ouvrait sur une thèse : *avant d'orchestrer un agent qui écrit du code data science, il faut savoir lire, transformer et visualiser des données soi-même*. Six carnets plus tard, cette compétence a un nom et des gestes : un tableau se vectorise au lieu de se boucler, une forme se propage ou se refuse avec un message qui se lit, une jointure se choisit selon ce qu'on accepte de perdre, une donnée manquante se traite selon la statistique qu'on vise, une figure se vérifie à ses deux bouts, un nettoyage se consigne, et un chiffre ne conclut jamais seul.

### Le fil rouge

Le geste du 1.1 — exécuter, puis **lire** la sortie — est le fil qui traverse toute la série. Le 1.2 le prolonge aux tableaux, le 1.3 aux tables, le 1.4 aux figures, le 1.5 aux anomalies, le 1.6 aux statistiques. C'est exactement le réflexe dont un agent a besoin pour que son code tienne : chaque décision se justifie par une mesure lisible, et non par une syntaxe qui a l'air correcte. Là où un lab agentique vous montrera un agent filtrer une table et annoncer un chiffre, vous saurez lire d'où il sort.

### Pour prolonger

- **Formaliser la suite** : [`Probas/`](../../../Probas/README.md) prend la suite — échantillonnage, tests, estimation et modèles probabilistes. Le 1.6 envoie vers cette suite explicitement : les statistiques descriptives répondent « que voit-on », pas « est-ce réel ».
- **Monter d'un cran** : [`02-ML-Cours`](../02-ML-Cours/README.md) applique le vocabulaire de cette série à des modèles — le `DataFrame` devient matrice de conception, la graine du 1.2 devient protocole multi-seed.
- **Réviser par la lecture** : les sections « À retenir » et « Vérifiez votre compréhension » de chaque carnet se relisent comme des fiches ; les exercices de fin sont le vrai travail, la relecture n'est que la correction.

---

## Licence — tous niveaux

Voir la licence du repository principal.
