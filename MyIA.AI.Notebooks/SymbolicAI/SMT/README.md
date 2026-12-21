<!-- CATALOG-STATUS
series: SymbolicAI-SMT
pedagogical_count: 76
breakdown: SMT=76
maturity: BETA=75, DRAFT=1
-->

# SMT - Satisfiability Modulo Theories

[← Intelligence Symbolique](../README.md) | [Z3 (C# .NET) →](Z3-Linq2Z3/README.md) | [Z3-Python →](Z3-API/README.md)

Ce répertoire regroupe les séries consacrées aux **solveurs SMT** (*Satisfiability Modulo Theories*) et, en pratique, au solveur de référence **Z3**. Le changement de regard est le même d'un carnet à l'autre : ne plus écrire l'algorithme qui cherche une solution, mais décrire ce qu'une solution doit vérifier et laisser le solveur trancher — il rend un modèle, ou il prouve qu'il n'y en a aucun. La question à poser n'est plus « quel algorithme écrire pour résoudre ceci ? » mais « quelles contraintes doivent être satisfaites, et dans quelle théorie les exprimer ? ».

Un solveur **SAT** décide si une formule booléenne est satisfiable ; un solveur **SMT** étend SAT en raisonnant directement sur des *théories* : arithmétique linéaire sur les entiers et les réels, tableaux (`Array`), vecteurs de bits (`BitVec`), chaînes de caractères, fonctions non interprétées. Z3 est l'un des solveurs SMT les plus employés, en recherche comme en industrie : vérification de programmes, planification, synthèse, sécurité. Les séries de ce répertoire l'exploitent par des bindings différents et traitent en grande partie les mêmes problèmes, ce qui rend la comparaison possible d'un langage à l'autre.

**À qui ce répertoire s'adresse.** Des lecteurs qui savent programmer sans formation en logique formelle : en Python pour [Z3-API](Z3-API/README.md), en C# et LINQ pour [Z3-Linq2Z3](Z3-Linq2Z3/README.md). Les jumeaux Rust de Z3-API supposent en plus le noyau Rust installé (voir [Installation](#installation--pratique-tous-niveaux)).

**Ce que vous y apprenez.** À l'issue d'un parcours dans ce répertoire, vous savez :

1. **Passer du booléen aux théories** — le saut SAT → SMT : exprimer un problème dans sa théorie naturelle plutôt que de l'encoder en variables booléennes à la main, et lire un verdict `sat`, `unsat` ou `unknown`. C'est ce gain d'expressivité qui rend Z3 indispensable en vérification de programmes, en planification et en sécurité.
2. **Lire les deux portes, délibérément juxtaposées** — Z3.Linq gagne en lisibilité ce qu'il perd en couverture, z3-py gagne en puissance ce qu'il perd en abstraction ; les jumeaux C# et Rust montrent que le solveur reste le même quand le langage change. Comprendre les deux portes, c'est savoir quand la lisibilité déclarative suffit et quand il faut descendre au contrôle de bas niveau.
3. **Retrouver les mêmes problèmes d'une série à l'autre** — Sudoku, ordonnancement, coloration, cryptarithmes, énigme d'Einstein, planificateur de repas : la comparaison déclaratif/impératif se fait sur un terrain commun, et les mesures disent ce que l'encodage change.
4. **Tenir un verdict pour ce qu'il est** — `unsat` démontre, `unknown` dépend du budget, un modèle est un témoin parmi d'autres ; et un cœur d'insatisfiabilité n'est minimal que si on le calcule.

Ces idées se rencontrent dès les premiers exemples : une solution de triplets pythagoriciens est un témoin parmi d'autres, tandis qu'un ordonnancement sous `Optimize` demande la meilleure solution selon un objectif. Avec les chaînes, on peut chercher une valeur satisfaisant un motif plutôt que seulement reconnaître une valeur donnée ; avec les réels, la racine algébrique exacte ne se confond pas avec son approximation décimale. Dans l'énigme d'Einstein, nier un indice et obtenir `unsat` permet de vérifier qu'il découle déjà des autres.

Z3 n'est qu'un point du spectre des solveurs : savoir le situer face à un backtracking, un CP-SAT ou une métaheuristique est précisément ce que les séries voisines (Sudoku, Search/CSP, Planners) enseignent — voir [Ponts avec les autres séries](#ponts-avec-les-autres-séries).

## Comment lire ce README — découverte

**Découverte.** Ce README suit le principe des parcours à plusieurs vitesses du dépôt : [« Choisir sa vitesse de lecture »](../../../README.md#choisir-sa-vitesse-de-lecture). Il oriente vers les séries, qui portent chacune leur parcours.

- **Vous découvrez** : lisez [Le saut SAT → SMT](#le-saut-sat--smt), puis ouvrez le carnet 01 de la série écrite dans votre langage, repérée dans le [parcours principal](#parcours-principal--deux-portes-pour-un-même-solveur).
- **Vous comparez les deux portes** : la table [Un même sujet dans les deux séries](#un-même-sujet-dans-les-deux-séries) met en regard les carnets qui traitent le même problème. Les numéros diffèrent d'une série à l'autre.
- **Vous creusez un sujet** : [Approfondissements](#approfondissements--compagnons-et-sujets-transversaux) rassemble les compagnons lettrés et les branches longues des deux séries, puis [Ce que les carnets établissent](#ce-que-les-carnets-établissent) dit ce que leurs mesures permettent de conclure, et ce qu'elles ne permettent pas.
- **Vous cherchez la recherche en amont** : [Fondements bibliographiques](#fondements-bibliographiques) retrace l'arc des automates symboliques et ses ancres dans le dépôt.

Dans les deux séries, les numéros nus forment le parcours principal et les lettres marquent des compagnons, jamais des étapes obligatoires. Un jumeau C# ou Rust porte le numéro de son carnet Python et se lit sur sa ligne. Z3-API n'a pas de numéro 07 ; dans Z3-Linq2Z3, le carnet 07 — la préparation des données réelles du planificateur de repas — est le jumeau C# du compagnon 16b de Z3-API.

### Du problème de satisfaisabilité au diagnostic d’un programme

Vous devez répartir un budget entre plusieurs demandes. Les montants ne doivent pas être négatifs et la somme dépensée ne doit pas dépasser le crédit disponible. Une implémentation qui attribue systématiquement zéro satisfait ces deux obligations. Ce comportement convient-il si certaines demandes sont prioritaires et les fonds suffisants ?

La série apprend à transformer ce désaccord en objets vérifiables. Pour **construire** une répartition, décrivez les montants autorisés et demandez un modèle. Pour **contrôler** un programme, traduisez ses calculs et cherchez une entrée sur laquelle une obligation est violée. Pour **éprouver le contrat**, cherchez deux répartitions qui le satisfont et dont l’une serait refusée par le donneur d’ordre.

Commencez avec [les quantificateurs et la réfutation](Z3-API/Z3-05-Quantifiers-Proofs-Python.ipynb). Sur une formule satisfaisable, lisez le modèle variable par variable. Sur une réponse `unsat`, dites exactement de quelle conjonction vous excluez l’existence. Si le moteur répond `unknown`, gardez la question ouverte. Reconstituez ensuite la même expression dans la voie C# avec Linq2Z3. Le partage entre les opérations déjà évaluées par le langage hôte et celles transmises au solveur mérite autant d’attention que la syntaxe logique.

## Parcours principal — deux portes pour un même solveur

**Découverte.** Le parcours principal de ce répertoire est celui de ses séries : chacune a son README, qui fait foi pour l'ordre de ses carnets, les prérequis et les durées. Les deux lignes ci-dessous ne se suivent pas : ce sont deux portes du même solveur, et l'on entre par celle qui parle son langage — voir [Quelle série choisir ?](#quelle-série-choisir-).

| Langage | Série | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| Python | [**Z3-API**](Z3-API/README.md) | L'API intégrale du solveur : `Solver` et `Optimize`, tactiques, théories `BitVec`, `Array`, `String` et `Real`, quantificateurs et preuves par réfutation. Puis des problèmes complets — un Sudoku servi par une API HTTP, l'ordonnancement d'atelier, l'énigme d'Einstein, les cryptarithmes, la coloration, un planificateur de repas — jusqu'à l'optimisation multi-objectif et une machine de Gödel qui ne se réécrit que sur preuve. Chaque carnet du parcours a un jumeau C# sur le binding .NET `Microsoft.Z3` ; plusieurs ont aussi un jumeau Rust sur le crate `z3`. | Découverte. Python ; aucune formation en logique formelle | [01b](Z3-API/Z3-01b-Style-Declaratif-Linq.ipynb) · [13b](Z3-API/Z3-13b-UnsatCores-MUS-Python.ipynb) · [16b](Z3-API/Z3-16b-Meal-Planner-Data-External-Python.ipynb) · [16c](Z3-API/Z3-16c-Meal-Planner-Patient-Capstone-Python.ipynb) · [16d](Z3-API/Z3-16d-Meal-Planner-Convergence-Scale-Python.ipynb) · [16e](Z3-API/Z3-16e-Meal-Planner-Optimize-Python.ipynb) |
| C# | [**Z3-Linq2Z3**](Z3-Linq2Z3/README.md) | Écrire un système de contraintes comme un `Theorem<T>` et lire le verdict, choisir comment une collection est transmise au solveur, poser des grilles avec des tableaux, conduire un planificateur de repas d'une base jouet à un corpus réel, traiter les classiques de l'optimisation combinatoire, raisonner sur les entiers machine et les réels exacts, expliquer une contradiction ; enfin régler le solveur et étendre la bibliothèque par des *rewriters*. L'API .NET brute `Microsoft.Z3` sert quand la démonstration l'exige. | Découverte à lecture avancée. C# et LINQ ; aucune formation en logique | — |

### Le saut SAT → SMT

Un solveur **SAT** décide si une formule booléenne est satisfiable. Un solveur **SMT** étend SAT en raisonnant directement sur des *théories* : arithmétique linéaire sur les entiers et les réels, tableaux (`Array`), vecteurs de bits (`BitVec`), chaînes de caractères, fonctions non interprétées. Plutôt que d'encoder un Sudoku ou un planificateur de repas en variables booléennes à la main, on exprime les contraintes dans le langage naturel de la théorie concernée, et le solveur retourne un modèle (`sat`) ou prouve l'impossibilité (`unsat`).

```mermaid
flowchart LR
    SAT["<b>SAT</b><br/>booléens seuls<br/>(encodage manuel)"]
    SMT["<b>SMT</b><br/>booléens + théories"]
    SAT -->|"+ théories"| SMT
    TH1["arithmétique linéaire<br/>(int, real)"]
    TH2["tableaux<br/>Array select/store"]
    TH3["vecteurs de bits<br/>BitVec"]
    TH4["chaînes<br/>+ regex"]
    SMT --> TH1
    SMT --> TH2
    SMT --> TH3
    SMT --> TH4
    TH1 --> V{"check()"}
    TH2 --> V
    TH3 --> V
    TH4 --> V
    V -->|"sat"| M["modèle<br/>(solution)"]
    V -->|"unsat"| U["impossibilité<br/>prouvée"]
    %% color: explicite -- sans lui, libelle clair sur fond clair en mode sombre GitHub (#15022) ; ton parfois plus fonce que le stroke (le stroke en couleur de texte rendrait infer illisible) : ne pas harmoniser
    classDef sat fill:#fff3cd,stroke:#856404,stroke-width:2px,color:#856404;
    classDef smt fill:#d1ecf1,stroke:#0c5460,stroke-width:2px,color:#0c5460;
    class SAT sat;
    class SMT smt;
```

Le saut **SAT → SMT** : plutôt que d'encoder un problème en variables booléennes à la main (coûteux, illisible), on l'exprime directement dans sa théorie naturelle — entiers, tableaux, bits, chaînes — et le solveur raisonne sur cette expressivité avant de rendre son verdict.

## Approfondissements — compagnons et sujets transversaux

**Licence et recherche.** Les compagnons et les branches longues ne font pas avancer le parcours de leur série : ils creusent un numéro. Comme les deux séries traitent en grande partie les mêmes sujets, la table ci-dessous se lit par ligne : un sujet, son carnet Python (et ses jumeaux), son carnet Z3.Linq.

### Un même sujet dans les deux séries

| Sujet | Z3-API (Python, jumeaux C# et Rust) | Z3-Linq2Z3 (C#) | Ce qu'on y apprend |
|-------|-------------------------------------|-----------------|--------------------|
| Premiers pas | [01](Z3-API/Z3-01-Introduction-Python.ipynb) | [01](Z3-Linq2Z3/01_Linq2Z3_Intro.ipynb) | Déclarer des inconnues, poser des contraintes, lire `sat` ou `unsat` ; `Optimize` pour le plus court trajet des missionnaires et des cannibales côté C# |
| Sudoku et modes d'encodage | [02](Z3-API/Z3-02-Sudoku-Python.ipynb), [18](Z3-API/Z3-18-Sudoku-Modes-Python.ipynb) | [02](Z3-Linq2Z3/02_Sudoku_Theorem_vs_Array.ipynb), [03](Z3-Linq2Z3/03_Sudoku_Modes_Comparison.ipynb) | `Distinct` par ligne, colonne et bloc ; une constante par case ou un tableau Z3, pour la même grille |
| Tactiques et choix du solveur | [03](Z3-API/Z3-03-Tactics-Python.ipynb) | [19](Z3-Linq2Z3/19_Solver_Choice_And_Tactics.ipynb) | Chaîner des tactiques, spécialiser le solveur par une logique ; côté C#, des configurations mal formées refusées |
| Chaînes et expressions régulières | [04](Z3-API/Z3-04-Strings-Regex-Python.ipynb) | [10](Z3-Linq2Z3/10_Witness_Generation_Automata.ipynb) | La théorie des chaînes de Z3 ; côté C#, reconnaître, produire et résoudre avec la bibliothèque Automata |
| Quantificateurs et preuves par réfutation | [05](Z3-API/Z3-05-Quantifiers-Proofs-Python.ipynb) | [02](Z3-Linq2Z3/02_Sudoku_Theorem_vs_Array.ipynb) | `ForAll` et `Exists`, le verdict `unknown` ; côté C#, les quantificateurs sur un domaine fini |
| Optimisation et MaxSAT | [06](Z3-API/Z3-06-Advanced-Optimization-Python.ipynb), [19](Z3-API/Z3-19-Optimization-Lexicographic-Python.ipynb) | [14](Z3-Linq2Z3/14_Optimize_MaxSAT.ipynb) | Pareto, ordre lexicographique, somme pondérée ; contraintes souples et poids qui décident ce qui est sacrifié |
| Ordonnancement d'atelier | [08](Z3-API/Z3-08-Ordonnancement-Python.ipynb) | [11](Z3-Linq2Z3/11_Job_Shop_Scheduling.ipynb) | Contraintes disjonctives, makespan minimal, comparaison à une règle gloutonne |
| Énigme d'Einstein | [09](Z3-API/Z3-09-Enigme-Einstein-Python.ipynb) | [18](Z3-Linq2Z3/18_Einsteins_Riddle.ipynb) | Encodage par position, puis l'unicité prouvée par un second appel insatisfiable |
| Cryptarithmes | [10](Z3-API/Z3-10-Cryptarithmetic-Python.ipynb) | [13](Z3-Linq2Z3/13_Cryptarithmetic_SMT.ipynb) | SEND + MORE = MONEY, confronté à l'énumération |
| Coloration de graphe | [11](Z3-API/Z3-11-Graph-Coloring-Python.ipynb) | [12](Z3-Linq2Z3/12_Graph_Coloring_Petersen.ipynb) | Le nombre chromatique du graphe de Petersen ; les réponses `unsat` sont des preuves d'optimalité |
| Réels exacts | [12](Z3-API/Z3-12-Real-Arithmetic-Python.ipynb) | [16](Z3-Linq2Z3/16_RealArithmetic.ipynb) | Racines algébriques exactes, absence de racine réelle prouvée, un tiers exact contre son écriture décimale |
| Expliquer une contradiction | [13](Z3-API/Z3-13-UnsatCores-Python.ipynb), compagnon 13b | [17](Z3-Linq2Z3/17_UnsatCores.ipynb) | Cœurs d'insatisfiabilité ; côté Python, le sous-ensemble minimal (MUS) calculé quand Z3 ne garantit pas la minimalité |
| Entiers machine | [14](Z3-API/Z3-14-BitVectors-Overflow-Python.ipynb) | [15](Z3-Linq2Z3/15_BitVectors_Overflow.ipynb) | Arithmétique modulaire sur 32 bits ; débordement prouvé inévitable sur une plage, impossible sur une autre |
| Tableaux et grilles | [15](Z3-API/Z3-15-Nested-Arrays-2D-Python.ipynb), [17](Z3-API/Z3-17-Array-Theory-Python.ipynb) | [04](Z3-Linq2Z3/04_Array_Theory.ipynb), [05](Z3-Linq2Z3/05_Nested_Arrays_2D.ipynb) | `Select` et `Store`, les axiomes de McCarthy vérifiés comme théorèmes, carrés latins et magiques |
| Planificateur de repas | [16](Z3-API/Z3-16-Meal-Planner-Python.ipynb), compagnons 16b à 16e | [06](Z3-Linq2Z3/06_Meal_Planner_Modelisation.ipynb) à [09](Z3-Linq2Z3/09_Meal_Planner_Convergence_Scale.ipynb) | D'un menu jouet à un corpus réel de recettes et de compositions nutritionnelles ; l'encodage décide de ce qui passe à l'échelle |
| Étendre la bibliothèque | — | [20](Z3-Linq2Z3/20_Theorem_Rewriters.ipynb) | Des *rewriters* qui apprennent un prédicat métier à Z3.Linq ou retirent une contrainte |
| Se réécrire sur preuve | [20](Z3-API/Z3-20-Machine-de-Goedel-Python.ipynb) | — | Une machine de Gödel jouet : le théorème cible prouvé par réfutation, le prix d'une amélioration non prouvable, le temps de preuve borné par `rlimit` |

### Des exemples guidés aux questions ouvertes

Les exemples guidés prolongent les modèles sans remplacer les exercices proposés au lecteur :

- [Introduction Python](Z3-API/Z3-01-Introduction-Python.ipynb) : un triplet pythagoricien illustre la différence entre un modèle et une solution unique ; l'ordonnancement de tâches et l'allocation de ressources introduisent ensuite la minimisation et la maximisation avec `Optimize`.
- [Chaînes et expressions régulières](Z3-API/Z3-04-Strings-Regex-Python.ipynb) : les contraintes de préfixe, suffixe, longueur et alphabet construisent une chaîne inconnue ; un autre exemple extrait l'extension d'un nom concret, tandis qu'une politique de mot de passe demande un témoin lisible dans le modèle.
- [Arithmétique réelle](Z3-API/Z3-12-Real-Arithmetic-Python.ipynb) : la racine cubique positive de deux est représentée exactement ; la réfutation vérifie l'équation, contrairement à un calcul sur son affichage décimal approché.
- [Énigme d'Einstein en C#](Z3-Linq2Z3/18_Einsteins_Riddle.ipynb) : un indice supplémentaire est confronté à sa négation ; le blocage itératif des modèles utilise l'API brute, puis une variante plus petite reprend la modélisation déclarative.

### Du carnet à un outil réutilisable

Le [service Sudoku](Z3-API/gateway/README.md) accepte une grille par `POST /sudoku/solve` et distingue une solution, des indices contradictoires et une entrée invalide. Son lanceur vérifie que le cœur est chargeable avant de démarrer : la disponibilité du descripteur du service ne suffit pas à prouver que le solveur répond. Le même carnet reste utilisable comme cours local.

Le module [z3_instances.py](Z3-API/z3_instances.py) expose les encodages du graphe de Petersen et de `SEND + MORE = MONEY` pour les instruments qui les utilisent hors carnet. Sa parité avec les sorties des carnets est testée : cela permet de réutiliser une instance sans entretenir silencieusement une seconde copie de son modèle.

### Compagnons de Z3-API

- [01b — Du style déclaratif LINQ au solveur Z3](Z3-API/Z3-01b-Style-Declaratif-Linq.ipynb) : le pont entre les deux séries, écrit en Python. Il part de l'idiome LINQ de Z3.Linq, le traduit en appels `Solver.add`, diagnostique un système insatisfiable par son noyau et termine sur une coloration de graphe.
- [13b — UNSAT cores : le MUS](Z3-API/Z3-13b-UnsatCores-MUS-Python.ipynb), avec ses jumeaux [C#](Z3-API/Z3-13b-UnsatCores-MUS-CSharp.ipynb) et [Rust](Z3-API/Z3-13b-UnsatCores-MUS-Rust.ipynb) : un cœur invisible à l'inspection, une minimalité que Z3 ne garantit pas, et un sous-ensemble minimal insatisfiable calculé par suppression successive — deux preuves du même verdict.
- Les compagnons du planificateur de repas, chacun avec son jumeau C# : [16b](Z3-API/Z3-16b-Meal-Planner-Data-External-Python.ipynb) prépare les données réelles (table de composition Ciqual et corpus de recettes RecipeML, lus en flux et appariés par similarité lexicale), [16c](Z3-API/Z3-16c-Meal-Planner-Patient-Capstone-Python.ipynb) impose les restrictions d'un patient sur plusieurs jours, [16d](Z3-API/Z3-16d-Meal-Planner-Convergence-Scale-Python.ipynb) compare les encodages à l'échelle et [16e](Z3-API/Z3-16e-Meal-Planner-Optimize-Python.ipynb) passe de la satisfaction à l'optimisation.
- Le carnet [02](Z3-API/Z3-02-Sudoku-Python.ipynb) est à la fois un cours et un service : sa dernière section place le modèle derrière une API HTTP que sert le [gateway Kernel Gateway](Z3-API/gateway/README.md), sans second carnet à maintenir.

### Branches de Z3-Linq2Z3

- **Le planificateur de repas, de la base jouet au corpus (06 à 09).** Quatre écritures d'un même choix de menu, un glouton qui échoue là où le solveur remplit la semaine, la préparation des données réelles sans solveur, un théorème hiérarchique patient-menus-plats-denrées, puis trois encodages du même problème sur tout le cache.
- **Reconnaître, produire, résoudre (10).** Trois questions que l'on confond volontiers se séparent nettement dès qu'on les pose à une expression régulière : la reconnaissance par `Regex.IsMatch`, la production d'un mot par la bibliothèque Automata, la résolution d'une contrainte posée sur une chaîne inconnue par Z3.
- **Régler et étendre (19 et 20).** Le choix du solveur s'étudie par ses refus plutôt que par le chronomètre, et la bibliothèque s'étend par des points d'extension explicites.
- **Les deux stacks.** La table du README de la série situe, carnet par carnet, la construction de l'API brute et son pendant Z3.Linq.

### Ce que les carnets établissent

Les deux séries mesurent leurs affirmations dans des sorties enregistrées. Quatre conclusions reviennent d'un carnet à l'autre.

- **L'encodage décide.** Le même problème de menus, posé au même solveur, explose sous un encodage par disjonctions, reste sans réponse dans le temps imparti sous la théorie des tableaux, et aboutit sous un encodage pseudo-booléen (Z3-Linq2Z3 09, Z3-API 16d). La conclusion vaut pour ce problème et ce solveur, pas comme classement général des encodages.
- **Un verdict `unsat` est une preuve.** Le graphe de Petersen non colorable avec deux couleurs, le débordement inévitable sur une plage d'entiers, l'absence de racine réelle, l'unicité de la solution d'une énigme : chaque fois, c'est l'insatisfiabilité qui porte la démonstration.
- **Sur une petite instance, un solveur n'est pas plus rapide qu'une énumération.** Z3-Linq2Z3 13 le mesure et le dit. Ce que le solveur apporte à cette taille, c'est un modèle court et des verdicts qui valent preuve.
- **Ce qui se reproduit.** Les verdicts et les valeurs optimales se retrouvent d'une exécution à l'autre ; les durées, non. Un verdict `unknown` dépend du délai accordé et de la machine, et un modèle rendu est un témoin parmi d'autres.

La machine de Gödel de Z3-API 20 ajoute une leçon d'une autre nature : un agent qui ne se réécrit que sur preuve renonce aux améliorations qu'il ne sait pas prouver, et le temps qu'il passe à prouver se paie sur sa durée de vie.

## Sous-séries — découverte

**Découverte.** Deux séries vivent dans ce répertoire, chacune dans son dossier avec son README. Le [parcours principal](#parcours-principal--deux-portes-pour-un-même-solveur) les présente ; cette section dit laquelle ouvrir, puis ce que chacune ajoute à l'autre.

### Quelle série choisir ?

- **Découvrir le paradigme déclaratif en C# / .NET** : commencer par [Z3-Linq2Z3](Z3-Linq2Z3/README.md). Idéal si vous venez de l'écosystème .NET (Sudoku, Search/CSP du dépôt).
- **Exploiter toute la puissance de Z3 en Python** : aller vers [Z3-API](Z3-API/README.md). Idéal pour la recherche, le prototypage rapide et les théories avancées (BitVec, Array, tactiques).
- **Lire Z3 en Rust** : les jumeaux Rust de Z3-API rejouent leurs démonstrations avec le crate `z3` ; ils supposent le carnet Python correspondant, et le noyau Rust installé (voir [Installation](#installation--pratique-tous-niveaux)).

### Z3.Linq (C#) — la porte d'entrée déclarative

`Z3.Linq` traduit des expressions LINQ C# en formules SMT. Les inconnues sont les propriétés d'un type .NET, les contraintes s'écrivent dans des clauses `where`, et la réponse revient sous la forme d'un objet rempli — ou de `null` quand les contraintes se contredisent. Un théorème s'énonce presque comme une spécification, et le compilateur C# en vérifie les types.

La contrepartie est une couverture bornée de l'API du solveur. La série la montre au lieu de la cacher : sa table « Les deux stacks » met en regard, carnet par carnet, l'écriture Z3.Linq et l'écriture avec l'API brute, et les carnets 09 et 15 à 17 posent d'abord le problème avec l'API brute — contraintes pseudo-booléennes à l'échelle, bit-vectors, réels exacts, cœurs d'insatisfiabilité — avant de montrer l'équivalent déclaratif. Les deux derniers carnets ouvrent la bibliothèque elle-même : choisir le solveur et ses tactiques (`SolverKind`, `Logic`, `Tactics`), puis écrire des *rewriters* qui lui apprennent un prédicat métier ou retirent une contrainte d'un théorème.

### z3-py (Python) — l'API complète

`z3-py` n'impose aucune couche déclarative : tactiques (`simplify`, `Then`, `OrElse`), théories `BitVec`, `Array` et `String`, `Optimize` avec objectifs multiples et contraintes souples, quantificateurs, `SolverFor(...)` spécialisés, `assert_and_track` et `unsat_core()`. C'est l'outil de référence pour dépasser la modélisation introductive et explorer les ressorts internes du solveur. La série s'appuie sur un ouvrage public de résolution SAT/SMT par l'exemple, dont son README donne l'index chapitre par chapitre.

### Trois langages pour un même solveur

Le [Sudoku à deux encodages en Rust](Z3-API/Z3-18-Sudoku-Modes-Rust.ipynb) rejoint les versions Python et C# : constantes nommées et tableau Z3 servent à exprimer la même grille, puis les solutions sont comparées case par case. Cette comparaison porte sur les solutions obtenues, sans établir à elle seule l'égalité des ensembles de solutions. En Rust, `Ast::eq` construit l'égalité symbolique, distincte de l'égalité structurelle du langage ; le carnet ne mesure pas de temps de résolution comparatif.

| Pile | Où elle sert | Ce qu'elle montre |
|------|--------------|-------------------|
| Python, `z3-solver` | Tout le parcours de Z3-API, et le service HTTP du carnet 02 ([`gateway/`](Z3-API/gateway/README.md)) | Le solveur nu, avec la syntaxe la plus directe |
| C#, `Microsoft.Z3` (NuGet) | Les jumeaux C# de Z3-API, et l'API brute de Z3-Linq2Z3 | Les mêmes appels en .NET ; l'écart avec le DSL quand on les compare à Z3.Linq |
| C#, Z3.Linq | La série Z3-Linq2Z3 | Le théorème écrit comme une requête, vérifié par le compilateur |
| Rust, crate `z3` | Les jumeaux Rust de Z3-API : ordonnancement (08), coloration (11), cœurs d'insatisfiabilité (13 et 13b), théorie des tableaux (17), Sudoku à deux encodages (18) | La même démonstration, rejouée sous evcxr avec la bibliothèque Z3 du poste |

### Les bibliothèques du répertoire

Le répertoire héberge aussi trois bibliothèques. [Z3.Linq](https://github.com/MyIntelligenceAgency/Z3.Linq) et [Automata](https://github.com/MyIntelligenceAgency/Automata) sont des **sous-modules Git** : la première sert toute la série C#, la seconde manipule des automates symboliques et sert la génération de témoins du carnet 10 de Z3-Linq2Z3. [`Resharp/`](Resharp/README.md) porte un moteur d'expressions régulières compilé, en attente de son carnet d'accueil ; son état est détaillé sous [Pour aller plus loin](#re-sharp-point-darrivée-de-larc).

### Comparer un contrat faible et un contrat renforcé

[La vérification appliquée d’une allocation](Z3-API/Z3-21-Verification-Appliquee-Contrat-Faible-Python.ipynb) réunit ces usages. Une référence indépendante donne le résultat attendu sur un domaine fini. Un programme volontairement modifié permet de demander si le contrat repère un défaut connu. Si le mutant passe le premier contrôle, relevez la condition qu’il satisfait encore et celle que le contrat ne lui imposait jamais.

Confrontez le témoin de Z3 à l’énumération puis rejouez-le sur le code. L’énumération contrôle l’encodage sur les bornes choisies. Le rejeu contrôle la correspondance avec l’exécution. Pour passer à une propriété inductive d’un programme, la [série Lean](../Lean/README.md) reprend la question en rendant explicites l’état initial et la transformation qui doit préserver l’invariant.

## Installation — pratique, tous niveaux

**Pratique.** Chaque série décrit son installation complète ; ces points sont communs au répertoire.

- **Z3-API, Python** : `pip install -r Z3-API/requirements.txt` installe `z3-solver` et `matplotlib`. Le service HTTP du carnet 02 demande en plus `Z3-API/gateway/requirements.txt`.
- **Jumeaux C# de Z3-API** : .NET 9 et .NET Interactive ; le binding `Microsoft.Z3` se tire de NuGet dans la première cellule.
- **Z3-Linq2Z3** : .NET 9 et .NET Interactive, plus les deux sous-modules, que l'on initialise par `git submodule update --init --recursive MyIA.AI.Notebooks/SymbolicAI/SMT/Z3.Linq MyIA.AI.Notebooks/SymbolicAI/SMT/Automata`. Les carnets chargent la bibliothèque depuis le dossier `.deploy/` du sous-module ; le [README de la série](Z3-Linq2Z3/README.md) donne les scripts de déploiement par plateforme et la table des symptômes.
- **Jumeaux Rust** : le noyau Rust evcxr, dont l'installation et le piège Windows sont décrits dans [la référence des noyaux](../../../docs/reference/kernels-runtime.md#rust-notebooks-rust-via-evcxr). Le crate `z3` 0.23.0 est lié dynamiquement à la bibliothèque Z3 installée sur le poste ; la première cellule affiche la version effective.

Pour les jumeaux C# de Z3-API sous Linux ou macOS Apple Silicon, le [chargeur natif](Z3-API/Z3NativeLoader.cs) cherche notamment `libz3` via `Z3_LIBRARY_PATH` ou le paquet Python `z3-solver` ; le dépannage détaillé figure dans le [README Z3-API](Z3-API/README.md#faq--troubleshooting). Pour les repas, le [téléchargeur de données](Z3-Linq2Z3/download_meal_data.py) prépare les sources nécessaires à la construction du cache ; les carnets de planification consomment ensuite les données préparées.

Aucun carnet ne demande de GPU.

## Pour aller plus loin — recherche

**Recherche.** Ce répertoire ne se réduit pas à Z3 : il s'appuie sur un arc de recherche, dont les ancres sont des carnets du dépôt.

### Fondements bibliographiques

L'arc tourne autour des **automates symboliques** (SFA) et de la résolution de contraintes sur les expressions régulières étendues, dont Z3, par sa théorie des chaînes et les expressions régulières de SMT-LIB, est un point d'application. Il est constitué en grande partie par les travaux de Veanes et de ses coauteurs entre 2010 et 2025, et alimente deux dossiers de ce répertoire : [`Automata/`](https://github.com/MyIntelligenceAgency/Automata), le sous-module Git de la bibliothèque d'automates symboliques, point d'arrivée opérationnel de l'arc sur le binding .NET ; et [`Resharp/`](Resharp/README.md), l'arrivée de 2025, en attente d'un carnet d'accueil (voir ci-dessous). Les papiers vivent dans le gisement bibliographique partagé, jamais dans le dépôt.

| Année | Papier | Ancre typique dans le dépôt |
|-------|--------|-----------------------------|
| 2010 | Veanes, Bjørner, de Moura, *Symbolic Automata Constraint Solving* (CAV) | fondement théorique de `Automata/` ; `Search-10` |
| 2010 | Veanes, de Halleux, Tillmann, *Rex — Symbolic Regular Expression Explorer* (ICST), aussi dans sa version *Technical Report* MSR-TR-2009-137 | `Search-10` (exploration interactive) |
| 2013 | Veanes, *Applications of Symbolic Finite Automata* (CIAA) | panorama applications, `Sudoku-13` |
| 2020 | Turonova, Holik, Lengal, Saarikivi, Veanes, Vojnar, *Regex Matching with Counting-Set Automata* (OOPSLA) | `Automata/` (Counting-Set automata) |
| 2021 | D'Antoni, Veanes, *Automata Modulo Theories* (CACM) | théorie générale, `Automata/` |
| 2021 | Stanford, Veanes, Bjørner, *Symbolic Boolean Derivatives for Extended Regex Constraints* (PLDI) | `Lean-14`, `Lean-14b` (dérivées booléennes) |
| 2024 | Zhuchko, Veanes, Ebner, *Lean Formalization of Extended Regex Matching with Lookarounds* (CPP) | pont direct `Lean-14b` / `Automata/` (formalisation Lean) |
| 2025 | Veanes et al, *RE-sharp — High-Performance Derivative-Based Regex Matching* (POPL) | `Resharp/` (point d'arrivée 2025) |
| 2025 | Veanes, Ball, Ebner, Zhuchko, *Symbolic Automata: ω-Regularity Modulo Theories* (POPL) | `Automata/`, perspective ω-régularité |

Socle théorique en amont : Mohri 1997 (*Finite-State Transducers in Language and Speech Processing*) et le collectif Tree Automata 2008 (*TATA*, théorie générale).

Un papier « non extractible » l'est à cause du cache, non du document : une copie locale d'un fichier Drive non hydraté a bien la taille annoncée, mais sa fin est remplie de zéros. Les ancres qui dépendent d'un tel papier sont marquées comme telles dans les cellules `## References` des carnets, sans que cela remette en cause l'existence du document.

### Explorer, résoudre, produire un témoin

L'arc SFA est mis en œuvre dans le dépôt sous **trois angles complémentaires**, qui se répondent :

- **Explorer** — [Search-10](../../Search/Part1-Foundations/Search-10-SymbolicAutomata.ipynb), et son [jumeau C#](../../Search/Part1-Foundations/Search-10-SymbolicAutomata-CSharp.ipynb) : l'exploration interactive d'un automate symbolique, dans la lignée de Rex (2010).
- **Résoudre** — [Sudoku-13](../../Sudoku/Sudoku-13-SymbolicAutomata-CSharp.ipynb), et son [jumeau Python](../../Sudoku/Sudoku-13-SymbolicAutomata-Python.ipynb) : un automate symbolique au service d'un cas pédagogique (Veanes 2013, *Applications*).
- **Produire un témoin** — [Z3-Linq2Z3 10](Z3-Linq2Z3/10_Witness_Generation_Automata.ipynb) : générer un mot à partir d'une expression régulière, avec la bibliothèque Automata, puis résoudre une contrainte sur une chaîne par Z3.

Le pont **théorie ↔ exécution certifiée** passe par [Lean-14](../Lean/Lean-14-Finiteness-Derivatives.ipynb) et [Lean-14b](../Lean/Lean-14b-Finiteness-Lean-Companion.ipynb), qui rejouent les dérivées booléennes de Stanford, Veanes et Bjørner (PLDI 2021) et le pont vers la formalisation Lean 4 de Zhuchko, Veanes et Ebner (CPP 2024).

### RE-sharp, point d'arrivée de l'arc

Le dossier `Resharp/` porte un **package compilé** RE-sharp dans `.deploy/` (`Resharp.dll`, `Resharp.Runtime.dll`, `FSharp.Core.dll`), référencé hors de ces bibliothèques par plusieurs fichiers et configurations du dépôt — `.gitignore`, des utilitaires de `Config/`, les carnets Sudoku-13, les traductions. RE-sharp (POPL 2025) est le point d'arrivée opérationnel de l'arc SFA et mérite un carnet d'accueil dédié, à écrire depuis une copie lisible du papier ; un retrait brutal du dossier est exclu, car les bibliothèques sont consommées ailleurs dans le dépôt. L'état en attente est documenté dans [`Resharp/README.md`](Resharp/README.md).

### Ponts avec les autres séries

| Série | Carnets | Ce que le fil apporte |
|-------|---------|-----------------------|
| [Sudoku](../../Sudoku/README.md) | [Sudoku-12](../../Sudoku/Sudoku-12-Z3-Python.ipynb) (Python, C#, Rust), [Sudoku-12b](../../Sudoku/Sudoku-12b-Z3-Linq2Z3-CSharp.ipynb), [Sudoku-13](../../Sudoku/Sudoku-13-SymbolicAutomata-CSharp.ipynb) | Z3 situé parmi une dizaine d'autres approches d'un même problème NP-complet ; une ligne de Sudoku écrite comme une expression régulière, reconnue par un automate et remplie par Z3 |
| [Search](../../Search/README.md) | [Search-10](../../Search/Part1-Foundations/Search-10-SymbolicAutomata.ipynb), [CSP-10](../../Search/Part2-CSP/CSP-10-Optimisation-Z3-Python.ipynb) (Python, C#, Rust) | L'exploration d'un automate symbolique ; la programmation par contraintes avec OR-Tools, dont la dernière étape reformule une optimisation pour Z3 ([partie CSP](../../Search/Part2-CSP/README.md)) |
| [Planners](../Planners/README.md) | [Planners-07](../Planners/03-Advanced/Planners-07-OR-Tools-Python.ipynb) | Le même ordonnancement d'atelier résolu par CP-SAT, à comparer aux carnets 08 de Z3-API et 11 de Z3-Linq2Z3 |
| [Lean](../Lean/README.md) | [Lean-14](../Lean/Lean-14-Finiteness-Derivatives.ipynb), [Lean-14b](../Lean/Lean-14b-Finiteness-Lean-Companion.ipynb) | Les dérivées booléennes d'expressions régulières étendues et leur formalisation en Lean 4 : le pont entre la théorie des automates et l'exécution certifiée |
| [Geometry](../../SciencesCalcul/Mathematiques/Geometry/README.md) | [Geometry-02b](../../SciencesCalcul/Mathematiques/Geometry/Geometry-02b-Saturation-Nullstellensatz-Python.ipynb) | Un témoin négatif non dégénéré trouvé par Z3 sur les réels, à côté des bases de Gröbner |
| [Tweety](../Tweety/README.md) | [Tweety-04](../Tweety/Tweety-04-Belief-Revision-Python.ipynb), [Tweety-05d](../Tweety/Tweety-05d-Stable-Synthesis-Lean-Python.ipynb) | L'énumération des sous-ensembles minimaux insatisfiables par MARCO, qui s'appuie sur Z3, au service de la révision de croyances ; la sémantique stable d'un cadre d'argumentation encodée en contraintes booléennes Z3 |

### Prochaines étapes

- **Z3 en C# déclaratif** : la série [Z3-Linq2Z3](Z3-Linq2Z3/README.md) — patron `Theorem<T>`, tableaux, planificateur de repas à l'échelle réelle, ordonnancement, coloration, cryptarithmes, MaxSAT, entiers machine, réels exacts, cœurs d'insatisfiabilité, puis le réglage du solveur et les *rewriters*.
- **Z3 en Python** : la série [Z3-API](Z3-API/README.md) — tactiques, `BitVec`, `Array` et `String`, quantificateurs, preuve par réfutation, optimisation multi-objectif et MaxSAT, MUS, machine de Gödel.
- **Z3 parmi d'autres paradigmes** : la [série Sudoku](../../Sudoku/README.md) compare Z3 à une dizaine d'autres approches algorithmiques (backtracking, DLX, métaheuristiques, inférence probabiliste, réseaux de neurones) sur un même problème NP-complet.
- **Programmation par contraintes industrielle** : la série [Search / CSP](../../Search/Part2-CSP/README.md) généralise la modélisation par contraintes (OR-Tools CP-SAT) à une famille plus large de problèmes d'optimisation et d'ordonnancement, avec un solveur complémentaire de Z3.
- **De la décision à la preuve** : la série [Lean](../Lean/README.md) vérifie au noyau ce que le solveur décide ; ses carnets 14 et 14b font le pont depuis l'arc des automates symboliques.

## Ressources — tous niveaux

**Tous niveaux.**

### Documentation

- [Z3 Prover (upstream)](https://github.com/Z3Prover/z3) — le solveur SMT lui-même
- [Z3.Linq](https://github.com/MyIntelligenceAgency/Z3.Linq) — le binding C# déclaratif, sous-module de ce répertoire
- [Automata](https://github.com/MyIntelligenceAgency/Automata) — la bibliothèque d'automates symboliques, sous-module de ce répertoire

### Dans le dépôt

- [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md) — durées et maturités par carnet, régénérées automatiquement

## Licence

**Tous niveaux.** Les notebooks sont distribués sous licence MIT, comme le précise [LICENSE](../../../LICENSE) à la racine du dépôt ; les bibliothèques tierces (Z3, Z3.Linq, Automata) gardent la licence de leur dépôt d'origine.
