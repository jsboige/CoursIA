---
pagetitle: "Sudoku — comparer les méthodes de résolution"
---

<!-- CATALOG-STATUS
series: Sudoku
pedagogical_count: 70
breakdown: root=70
maturity: BETA=70
-->

[↑ Parcours de notebooks](../README.md) · [Search : recherche et contraintes](../Search/README.md)

# Sudoku — résoudre une grille, vérifier une solution et comparer les méthodes

Comment résoudre la même grille par des méthodes aussi différentes que le retour arrière, la programmation par contraintes et un réseau de neurones ? Le Sudoku offre un problème commun pour étudier ce que chaque représentation rend possible : explorer des candidats, propager une déduction, déclarer les règles à un solveur ou apprendre à prédire les cases.

Cette série s'adresse aux étudiants en informatique et aux enseignants cherchant un fil conducteur pour comparer les paradigmes de l'IA. Les bases de Python ou de C# suffisent pour commencer ; les notions de recherche et de contraintes sont introduites dans les premiers paliers. Les approches probabilistes, neuronales et formelles demandent ensuite les prérequis indiqués ci-dessous. Les variantes C# et Python permettent de choisir son langage ; elles présentent le même problème pédagogique avec des bibliothèques et parfois des expériences différentes.

Vous apprendrez à implémenter un solveur, à modéliser ses contraintes, à distinguer une solution valide d'une prédiction plausible et à concevoir une comparaison expérimentale. Le Sudoku généralisé est NP-complet ; les grilles de taille fixée du cours permettent d'en examiner concrètement les stratégies, sans déduire leur difficulté de leur seul nombre d'indices.

**Une série plate.** Tous les carnets vivent à la racine, sans dossier intermédiaire : le sujet commun — la même grille soumise à des représentations différentes — fait le fil, la numérotation continue ordonne la progression, et aucun sous-arc ne se dessine qui grouperait naturellement des carnets. C'est un choix de niveau déclaré (règle 2 de [niveau-serie.md](../../docs/reference/niveau-serie.md)), pas un oubli.

Une même case vide change de rôle selon la méthode. Pour le retour arrière, elle ouvre des branches à essayer. Pour la programmation par contraintes, elle possède un domaine de valeurs que les règles réduisent. Pour une métaheuristique, elle participe au score de conflits d'une grille candidate. Pour un réseau, elle reçoit des probabilités apprises. Cette différence de représentation détermine les opérations possibles, les erreurs à observer et les garanties que l'on peut demander au résultat.

| Représentation | Ce que fait la méthode | Ce qu'il faut contrôler |
|---|---|---|
| Affectations partielles | Explorer les candidats, abandonner une branche incompatible, revenir sur une décision. | Respect des indices et des règles ; exhaustivité de la recherche si l'on conclut à l'absence de solution. |
| Variables et contraintes | Réduire les domaines puis brancher lorsque la propagation ne suffit plus. | Fidélité du modèle aux règles du Sudoku et statut retourné par le solveur. |
| Grille candidate et conflits | Modifier une configuration pour améliorer son score. | Zéro conflit, conservation des indices et taux de réussite sur plusieurs essais. |
| Distributions ou prédictions | Proposer des valeurs à partir d'un modèle probabiliste ou de données. | Validité de la grille entière, au-delà de la confiance ou de la précision par case. |

## Objectifs d'apprentissage

À l'issue de la série, vous saurez (le carnet qui enseigne chaque objectif est indiqué dans la table de la série ci-dessous) :

**Techniques** — implémenter un solveur exact par retour arrière et l'accélérer par des structures dédiées (Dancing Links) ; déclarer les règles du Sudoku à des solveurs de contraintes (Choco, OR-Tools, Z3) et à des encodages logiques (BDD, automates symboliques) ; piloter des métaheuristiques (algorithme génétique, recuit simulé, essaims particulaires) sur une grille candidate ; instrumenter des approches prédictives — réseau de neurones, modèle de langage, programmation probabiliste — et mesurer ce qu'une prédiction par case vaut pour résoudre une grille entière ; construire un corpus de grilles certifié par une chaîne d'organes existants — générer une solution complète, retirer des indices, prouver l'unicité par dénombrement (arrêt « exhausted » sur une seule solution, jamais un plafond atteint), classer la difficulté par les décisions de recherche mesurées, puis vérifier la minimalité des indices restants (section 8 de [20](Sudoku-20-CorpusAudit-Python.ipynb)).

**Méthodologiques** — choisir une représentation (affectations partielles, domaines et contraintes, configuration et conflits, distributions) en connaissance de ce qu'elle rend possible et de ce qu'elle exige de contrôler ; définir le critère de réussite d'une méthode avant de la comparer — validité de la grille entière, taux de réussite sur plusieurs essais, temps de résolution — puis comparer statistiquement des solveurs sur un corpus de grilles plutôt que sur une instance isolée ; distinguer une solution vérifiée d'une sortie plausible, jusqu'à la vérification formelle en Lean ; séparer les quatre gestes que l'on confond souvent — propagation, recherche, génération, certification —, dont l'article de Norvig ne pose que les deux premiers, et ne pas confondre unicité et minimalité : une grille peut n'avoir qu'une solution tout en portant des indices redondants (section 8 de [20](Sudoku-20-CorpusAudit-Python.ipynb)).

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue parcours, approfondissements et recherche.

- **Vous découvrez** : commencez par 01, ou par 00 pour le socle, en C# ou en Rust. La table principale suit les numéros nus ; chaque paire de langages partage une ligne.
- **Vous creusez un palier** : 12b étudie l'interface LINQ de Z3 ; 18b développe la méthode statistique du benchmark.
- **Vous cherchez des prolongements** : les résultats neuronaux, l'audit des corpus et les preuves de propagation se trouvent dans « Pour aller plus loin ».

Les premiers paliers conduisent de l'exploration exacte aux recherches approchées. Les contraintes ramènent ensuite la question à la représentation des règles ; les modèles appris posent celle de la généralisation. La comparaison expérimentale et la formalisation donnent enfin des moyens différents de justifier une conclusion.

```mermaid
flowchart LR
    A["Retour arrière et couverture exacte"] --> B["Métaheuristiques"]
    B --> C["Propagation et solveurs de contraintes"]
    C --> D["Représentations symboliques"]
    D --> E["Inférence et apprentissage"]
    E --> F["Comparer, prouver, auditer"]
```

### Une grille, trois vérifications à faire dans l’ordre

Conservez une copie des indices de départ. Sur une même grille, le [retour arrière](Sudoku-01-Backtracking-Python.ipynb), [Dancing Links](Sudoku-02-DancingLinks-Python.ipynb) et le [réseau de neurones](Sudoku-16-NeuralNetwork-Python.ipynb) produisent des objets que l’on peut soumettre au même premier contrôle.

1. **La grille proposée est-elle valide ?** Vérifiez chaque indice, puis chaque ligne, colonne et bloc. Une seule case erronée peut invalider une prédiction presque parfaite. Notez séparément les cases dont la valeur était déjà donnée.
2. **La solution est-elle unique ?** Repartez des seuls indices et poursuivez la recherche après la première solution, jusqu’à en trouver une seconde ou à épuiser les possibilités. Dans [l’étude de la difficulté](Sudoku-21-DifficultyMeasures-Python.ipynb), la recherche qui choisit la case au plus petit domaine et la couverture exacte donnent le même verdict d’unicité sur les 18 grilles de l’échantillon.
3. **Pourquoi cette grille coûte-t-elle plus cher à résoudre ?** Dans [l’audit des corpus](Sudoku-20-CorpusAudit-Python.ipynb), relevez d’abord les cases remplies par propagation, puis les décisions prises pour continuer. La [preuve Lean](Sudoku-19-Lean-Propagation-Lean.ipynb) explique pourquoi une élimination justifiée conserve les solutions. Une grille peut encore exiger un choix une fois ces éliminations épuisées.

## Parcours principal — Découverte, Licence et lectures avancées

Le public indiqué reprend la profondeur des contenus : les preuves du palier 19 et la méthodologie du 20 demandent une lecture avancée. Les bases de récursion de 01 préparent 02 et 06 ; les contraintes de 06–07 préparent les solveurs et la preuve de propagation. Les paliers 15–16 supposent probabilités et apprentissage, 19 une initiation à Lean.

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 00 | Environment — [C#](Sudoku-00-Environment-CSharp.ipynb) · [Rust](Sudoku-00-Environment-Rust.ipynb) | Préparer les grilles, interfaces de solveur et outils de mesure utilisés dans les carnets C# et Rust. | Découverte | — |
| 01 | Backtracking — [C#](Sudoku-01-Backtracking-CSharp.ipynb) · [Python](Sudoku-01-Backtracking-Python.ipynb) · [Rust](Sudoku-01-Backtracking-Rust.ipynb) | Explorer une grille par retour arrière ; relier ordre des choix, validité et coût de recherche. | Découverte | — |
| 02 | Dancing Links — [C#](Sudoku-02-DancingLinks-CSharp.ipynb) · [Python](Sudoku-02-DancingLinks-Python.ipynb) · [Rust](Sudoku-02-DancingLinks-Rust.ipynb) | Traduire le Sudoku en couverture exacte et organiser la recherche avec les Dancing Links de Knuth. | Découverte | — |
| 03 | Genetic — [C#](Sudoku-03-Genetic-CSharp.ipynb) · [Python](Sudoku-03-Genetic-Python.ipynb) · [Rust](Sudoku-03-Genetic-Rust.ipynb) | Faire évoluer une population de grilles ; comparer les effets du codage, du croisement et de la mutation. | Découverte | — |
| 04 | Simulated Annealing — [C#](Sudoku-04-SimulatedAnnealing-CSharp.ipynb) · [Python](Sudoku-04-SimulatedAnnealing-Python.ipynb) · [Rust](Sudoku-04-SimulatedAnnealing-Rust.ipynb) | Explorer un paysage de conflits par recuit simulé : voisinage, température et acceptation de dégradations. | Découverte | — |
| 05 | PSO — [C#](Sudoku-05-PSO-CSharp.ipynb) · [Python](Sudoku-05-PSO-Python.ipynb) · [Rust](Sudoku-05-PSO-Rust.ipynb) | Adapter l'essaim de particules à un problème discret et étudier ses paramètres. | Découverte | — |
| 06 | AIMA CSP — [C#](Sudoku-06-AIMA-CSP-CSharp.ipynb) · [Python](Sudoku-06-AIMA-CSP-Python.ipynb) · [Rust](Sudoku-06-AIMA-CSP-Rust.ipynb) | Définir variables, domaines et contraintes ; combiner choix de variable, propagation et retour arrière. | Licence | — |
| 07 | Norvig — [C#](Sudoku-07-Norvig-CSharp.ipynb) · [Python](Sudoku-07-Norvig-Python.ipynb) · [Rust](Sudoku-07-Norvig-Rust.ipynb) | Construire la propagation de Norvig par élimination des candidats, puis rechercher lorsque les déductions ne suffisent plus. | Licence | — |
| 08 | Human Stratégies — [C#](Sudoku-08-HumanStrategies-CSharp.ipynb) · [Python](Sudoku-08-HumanStrategies-Python.ipynb) · [Rust](Sudoku-08-HumanStrategies-Rust.ipynb) | Exprimer des stratégies humaines sur les candidats : singles, paires et interactions entre lignes, colonnes et blocs. | Licence | — |
| 09 | Graph Coloring — [C#](Sudoku-09-GraphColoring-CSharp.ipynb) · [Python](Sudoku-09-GraphColoring-Python.ipynb) · [Rust](Sudoku-09-GraphColoring-Rust.ipynb) | Représenter les conflits entre cases par un graphe et résoudre une coloration sous contraintes. | Licence | — |
| 10 | OR-Tools — [C#](Sudoku-10-ORTools-CSharp.ipynb) · [Python](Sudoku-10-ORTools-Python.ipynb) · [Rust](Sudoku-10-CP-SAT-Rust.ipynb) | Modéliser avec OR-Tools ; passer de la satisfaction des règles à l'optimisation d'un carré latin pondéré. | Licence | — |
| 11 | Choco / Pumpkin — [C#](Sudoku-11-Choco-CSharp.ipynb) · [Python](Sudoku-11-Choco-Python.ipynb) · [Rust](Sudoku-11-Choco-Rust.ipynb) | Comparer Choco via IKVM en C#, Choco via JPype en Python et le modèle CSP transposé vers Pumpkin natif en Rust, sans JVM. | Licence | — |
| 12 | Z3 SMT — [C#](Sudoku-12-Z3-CSharp.ipynb) · [Python](Sudoku-12-Z3-Python.ipynb) · [Rust](Sudoku-12-Z3-Rust.ipynb) | Exprimer les contraintes avec Z3, combiner arithmétique et logique, puis utiliser une fonction objectif. | Licence | [12b](#autour-de-12--une-interface-linq-licence). |
| 13 | Symbolic Automata — [C#](Sudoku-13-SymbolicAutomata-CSharp.ipynb) · [Python](Sudoku-13-SymbolicAutomata-Python.ipynb) · [Rust](Sudoku-13-SymbolicAutomata-Rust.ipynb) | Distinguer reconnaissance d'une grille remplie et recherche d'une solution avec expressions régulières, automates et Z3. | Licence | — |
| 14 | BDD/MDD — [C#](Sudoku-14-BDD-CSharp.ipynb) · [Python](Sudoku-14-BDD-Python.ipynb) · [Rust](Sudoku-14-BDD-Rust.ipynb) | Construire des diagrammes de décision binaires et multi-valués pour représenter des contraintes symboliquement. | Licence | — |
| 15 | Infer ↔ NumPyro — [C#](Sudoku-15-Infer-CSharp.ipynb) · [Python](Sudoku-15-Infer-Python.ipynb) · [Rust](Sudoku-15-Infer-Rust.ipynb) | Modéliser une distribution sur les cases avec Infer.NET en C# ou NumPyro/JAX en Python ; examiner sa relation à la validité. | Licence | — |
| 16 | Neural Network — [Python](Sudoku-16-NeuralNetwork-Python.ipynb) | Comparer réseaux directs et itératifs ; distinguer précision par case et résolution complète d'une grille. | Licence | — |
| 17 | LLM — [Python](Sudoku-17-LLM-Python.ipynb) | Comparer résolution par prompt et utilisation de code ; vérifier les grilles produites par un modèle de langage. | Licence | — |
| 18 | Comparison — [C#](Sudoku-18-Comparison-CSharp.ipynb) · [Python](Sudoku-18-Comparison-Python.ipynb) · [Rust](Sudoku-18-Comparison-Rust.ipynb) | Construire un protocole comparatif de solveurs et interpréter temps, succès et coût de recherche. | Licence | [18b](#autour-de-18--comparer-statistiquement-recherche). |
| 19 | Lean Propagation — [Lean](Sudoku-19-Lean-Propagation-Lean.ipynb) | Lire des preuves Lean de correction de la propagation : une élimination justifiée conserve les solutions possibles. | Recherche | — |
| 20 | Corpus Audit — [Python](Sudoku-20-CorpusAudit-Python.ipynb) · [C#](Sudoku-20-CorpusAudit-CSharp.ipynb) · [Rust](Sudoku-20-CorpusAudit-Rust.ipynb) | Auditer un corpus de puzzles : validité, unicité, propagation seule, effort de recherche et indices redondants. | Recherche | — |
| 21 | Difficulty Measures — [Python](Sudoku-21-DifficultyMeasures-Python.ipynb) · [C#](Sudoku-21-DifficultyMeasures-CSharp.ipynb) · [Rust](Sudoku-21-DifficultyMeasures-Rust.ipynb) | Mesurer la difficulté par quatre axes distincts (propagation, recherche, indices, répartition) sur les six corpus et comparer les échelles héritées et générées. | Recherche | — |
| 22 | Distribution symétrique — [C#](Sudoku-22-SymmetryDistribution-CSharp.ipynb) · [Python](Sudoku-22-SymmetryDistribution-Python.ipynb) · [Rust](Sudoku-22-SymmetryDistribution-Rust.ipynb) | Mesurer la distribution du corpus : classes d'équivalence sous les huit symétries du carré, doublons exacts et part de grilles invariantes. | Recherche | — |
| 23 | AlexNot — [Python](Sudoku-23-AlexNot-ProgramSearch-Python.ipynb) | Exécuter le solveur symbolique AlexNot sur un exemple ARC borné, puis cartographier son langage de programmes face à celui des recettes Sudoku. | Recherche | — |
| 24 | AlexNot, comparaison — [Python](Sudoku-24-AlexNot-BudgetComparison-Python.ipynb) | Comparer l'énumération exhaustive et une recherche guidée inspirée d'AlexNot sous une borne de grammaire commune (motif ≤ 3), puis distinguer cette comparaison d'une expérience à nombre égal de présentations à l'écran ; rapporter diversité et généralisation sur un jeu d'évaluation séparé. | Recherche | — |
| 25 | AlexNot, budget d'audits égal — [Python](Sudoku-25-AlexNot-EqualOracleBudget-Python.ipynb) | Donner à l'énumération et à la recherche évolutive le même nombre d'audits de recettes, sous une grammaire commune, puis comparer ce que leurs recettes font sur 48 grilles d'évaluation. | Recherche | — |
| 26 | Deux lectures de la difficulté — [Python](Sudoku-26-DifficultyCalibration-Python.ipynb) | Confronter deux classificateurs de difficulté construits par des étudiants — une échelle à cinq niveaux et un score pondéré, trois niveaux et un nombre de nœuds de recherche — sur les mêmes 187 grilles des six corpus, toutes certifiées à solution unique par un oracle commun ; rapporter leurs accords de rang et leurs désaccords. | Recherche | — |

## Approfondissements — Licence et Recherche

### Autour de 12 — une interface LINQ (Licence)

[12b — Z3.Linq](Sudoku-12b-Z3-Linq2Z3-CSharp.ipynb) reprend la modélisation de 12 côté C# avec une interface déclarative : propriétés, collections et tableaux. Il permet de comparer l'expressivité du langage d'accès à Z3 avec l'API native, sur les exemples du carnet. Prérequis supplémentaires : C#, LINQ et lecture des contraintes de 12.

### Autour de 18 — comparer statistiquement (Recherche)

[18b — Comparaison statistique](Sudoku-18b-Statistical-Comparison-Python.ipynb) distingue bruit de chronométrage et variation entre puzzles. Il utilise médianes par puzzle, intervalles bootstrap, test apparié de Wilcoxon, taille d'effet et correction de comparaisons multiples. Prérequis : protocole de 18 et statistiques inférentielles élémentaires. Dans le banc facile affiché, le retour arrière naïf est plus rapide que MRV : le coût d'une heuristique peut dépasser son bénéfice sur les instances choisies.

## Ce que les représentations permettent — Licence

### Explorer ou propager

Le retour arrière de [01](Sudoku-01-Backtracking-Python.ipynb) choisit une case vide, essaie un candidat légal et poursuit sur la grille ainsi complétée. Si aucun candidat ne permet de continuer, il annule la dernière décision. Le résultat final ne montre pas les branches abandonnées : compter les appels récursifs rend ce travail visible et permet de comparer les ordres de choix sur une même grille.

[![Grille résolue par retour arrière, avec distinction des indices et des valeurs trouvées](assets/readme/sudoku1-backtracking.png)](Sudoku-01-Backtracking-Python.ipynb)

La couverture exacte de [02](Sudoku-02-DancingLinks-Python.ipynb) change l'objet exploré. Avant de tenir compte des indices, les **729 affectations** possibles « chiffre dans une case » forment les lignes d'une matrice. Ses **324 colonnes** expriment quatre familles d'exigences : un chiffre par case, une occurrence de chaque chiffre par ligne, par colonne et par bloc. Choisir une affectation couvre quatre exigences ; une solution couvre chaque colonne exactement une fois. Algorithm X organise ces choix et Dancing Links permet de retirer puis de restaurer les éléments de la matrice lors du retour arrière.

Les paliers [06](Sudoku-06-AIMA-CSP-Python.ipynb) et [07](Sudoku-07-Norvig-Python.ipynb) ajoutent des déductions avant de poursuivre la recherche. **MRV**, pour *minimum remaining values*, choisit une variable dont le domaine restant est le plus petit. Le *forward checking* retire immédiatement chez ses voisins les valeurs devenues incompatibles avec une affectation. La propagation de Norvig enchaîne notamment l'élimination d'un chiffre chez les pairs et l'affectation forcée lorsqu'une unité n'offre plus qu'une place pour ce chiffre. Une case appartient à trois unités et possède vingt pairs : ces relations donnent une structure précise aux déductions.

Les stratégies humaines de [08](Sudoku-08-HumanStrategies-Python.ipynb) rendent ces conséquences lisibles sous forme de singles, de paires et d'interactions entre unités. La coloration de [09](Sudoku-09-GraphColoring-Python.ipynb) les regarde autrement : les cases deviennent des sommets, les conflits des arêtes et les chiffres des couleurs. Ces formulations permettent de comparer des mécanismes de raisonnement sur un même problème.

**À expérimenter :** partir d'une grille de 01, mesurer les appels du retour arrière simple, ajouter MRV, puis observer ce que la propagation résout avant tout branchement. Vérifier chaque grille obtenue et conserver le même puzzle pour cette comparaison. Les exercices de 01, 06 et 07 préparent cette démarche ; le benchmark 18b montrera pourquoi son résultat ne se généralise pas à tout corpus.

### Déclarer les règles à un solveur

Dans le carnet [Python](Sudoku-11-Choco-Python.ipynb), Choco modélise le Sudoku avec **81 variables de domaine 1 à 9**, 27 contraintes `allDifferent` (lignes, colonnes et blocs) et des égalités pour les indices. Le jumeau [C#](Sudoku-11-Choco-CSharp.ipynb) appelle le même moteur Choco via IKVM ; le jumeau [Rust](Sudoku-11-Choco-Rust.ipynb) transpose ce CSP vers Pumpkin 0.5.0, sans JVM. Les trois renvoient la même grille, puis le carnet Rust vérifie séparément bornes, lignes, colonnes, blocs et indices initiaux. OR-Tools et Z3 proposent d'autres moteurs et interfaces pour exprimer ces conditions.

[![Grille résolue par le modèle de contraintes Choco](assets/readme/sudoku11-choco.png)](Sudoku-11-Choco-Python.ipynb)

La figure montre une solution du modèle, pas les étapes internes communes à tous les moteurs. Un modèle incomplet peut accepter une grille qui viole une règle oubliée ; un modèle trop contraint peut exclure une solution légitime. Les exercices de 10 et 11 invitent à examiner les contraintes et les stratégies de recherche : la vérification du résultat reste utile même lorsque l'exploration est confiée à une bibliothèque.

### Changer l'encodage d'une recherche approchée

Les métaheuristiques de 03–05 cherchent à réduire les conflits sans garantie de trouver une solution. Une grille peut être presque correcte tout en restant inutilisable. Le choix du génome, du voisinage et de la fonction de score détermine les configurations accessibles et les améliorations que l'algorithme peut détecter.

[![Évolution des conflits pour deux représentations génétiques, par cases et par permutations](assets/readme/sudoku3-genetic.png)](Sudoku-03-Genetic-Python.ipynb)

Dans cette figure de [03](Sudoku-03-Genetic-Python.ipynb), le codage par cases conserve 19 erreurs après 300 générations, tandis que celui par permutations atteint zéro erreur autour de la trentième génération. Le codage par permutations de lignes respecte d'emblée les contraintes de ligne ; les conflits de colonnes et de blocs restent à réparer. Ce résultat concerne cet essai : il ne compare pas le coût d'une génération et n'établit pas une supériorité générale. Un autre essai conservé dans le carnet termine encore avec des conflits.

Le recuit de [04](Sudoku-04-SimulatedAnnealing-Python.ipynb) autorise parfois une dégradation du score suivant une probabilité liée à la température : cette possibilité aide à quitter un minimum local, puis diminue avec le refroidissement. Le PSO de [05](Sudoku-05-PSO-Python.ipynb) adapte des notions de position, de déplacement et de mémoire collective à des grilles discrètes ; sa représentation demande autant d'attention que ses paramètres.

**À expérimenter :** garder la grille et le budget fixés, puis changer une seule dimension — encodage, voisinage, température ou population. Rapporter les conflits restants et la proportion de grilles valides sur plusieurs essais. La meilleure courbe isolée ne décrit pas la fiabilité d'un solveur.

### Vérifier, résoudre et optimiser

En [13](Sudoku-13-SymbolicAutomata-Python.ipynb), un motif peut vérifier une ligne entièrement remplie ; des expressions régulières et des automates permettent ensuite de reconnaître des grilles satisfaisant les conditions encodées. Lorsqu'il reste des cases vides, chercher leurs valeurs exige une procédure supplémentaire. Le carnet utilise Z3 pour cette résolution. Demander ce que peut répondre chaque vérificateur à une grille partielle rend concrète la différence entre reconnaître et résoudre.

Les diagrammes de décision de [14](Sudoku-14-BDD-Python.ipynb) partagent les sous-problèmes identiques : un BDD représente des décisions binaires, un MDD permet plusieurs valeurs par variable. Une formule contradictoire comme `x ∧ ¬x` se réduit à faux ; des sous-graphes communs évitent de répéter certaines décisions. Cette compression dépend de la formule et de l'ordre des variables. Les exercices proposent notamment de construire une contrainte « exactement une valeur parmi N » et de comparer les représentations obtenues.

Les paliers [10](Sudoku-10-ORTools-Python.ipynb) et [12](Sudoku-12-Z3-Python.ipynb) ajoutent un objectif aux contraintes. Une solution faisable satisfait les règles ; une fonction pondérée permet ensuite de préférer certaines solutions. CP-SAT exprime cette préférence avec `Maximize` ou `Minimize`, Z3 avec son interface `Optimize`. Un statut `OPTIMAL` de CP-SAT certifie qu'aucune solution admissible n'améliore l'objectif du modèle ; une simple solution faisable ne fournit pas ce certificat.

Sur leur même instance Python de carré latin pondéré, CP-SAT et Z3 obtiennent une récompense maximale de **178**. Le carnet 10 trouve aussi **73** en minimisation. La variante C# de 12 obtient **192** sur une autre instance : les valeurs ne se comparent donc pas comme des réponses au même problème. Pour prolonger l'expérience, modifier un poids, prédire si la grille optimale ou seulement sa valeur changera, puis vérifier avec le solveur.

### Prédire une case ou résoudre une grille

L'inférence probabiliste de 15 attribue des distributions aux cases, avec Infer.NET en C# et NumPyro/JAX en Python. Une distribution peut guider l'ordre des candidats ; sa combinaison avec une validation déterministe donne un principe de solveur hybride. Une confiance élevée pour chaque case ne garantit pas que les valeurs retenues ensemble respectent toutes les contraintes.

Le réseau de [16](Sudoku-16-NeuralNetwork-Python.ipynb) apprend ses prédictions à partir de données. Un MLP traite une représentation vectorielle de la grille ; les convolutions du CNN exploitent une structure spatiale ; les variantes itératives réinjectent des informations au fil des prédictions. Dans la figure du MLP, les pertes diminuent et la précision des cases vides progresse vers 0,53, mais la précision par grille reste à zéro. Réussir toutes les cases simultanément impose une exigence bien plus forte que réussir une case moyenne.

[![Perte et précision du MLP pendant l'entraînement, mesurées par case et par grille](assets/readme/sudoku16-nn-training.png)](Sudoku-16-NeuralNetwork-Python.ipynb)

| Expérience CPU conservée dans 16 | Grilles entièrement résolues | Lecture du résultat |
|---|---|---|
| MLP, CNN et ResCNN en prédiction directe | 0 sur 10 000 pour chaque modèle. | Une précision partielle ne suffit pas à résoudre la grille. |
| ResCNN itératif | 31 sur 200. | L'itération réussit certaines grilles ; l'échantillon diffère de celui de l'évaluation directe. |

Ces sorties décrivent les modèles et protocoles du carnet, sans donner un plafond général à l'apprentissage du Sudoku. L'exercice « réseau + contraintes explicites » invite à construire une validation ou une recherche autour des prédictions.

La carte des erreurs du CNN itératif montre où les erreurs se répartissent sur le jeu évalué. Elle compte des erreurs par position ; sans rapporter ces comptes au nombre de cases à prédire, elle ne mesure pas à elle seule une difficulté intrinsèque de chaque position.

[![Comptes d'erreurs par position de la grille pour le CNN itératif](assets/readme/sudoku16-nn-errors.png)](Sudoku-16-NeuralNetwork-Python.ipynb)

En [17](Sudoku-17-LLM-Python.ipynb), la comparaison porte sur le rôle du modèle de langage : proposer directement des chiffres ou produire du code qui les recherche. La vérification doit contrôler le format de la grille, la conservation des indices et l'unicité des chiffres dans chaque unité. La sortie conservée porte sur **deux puzzles** : zéro réussite pour les prompts directs et avec exemples, deux réussites avec l'approche utilisant du code. Ce petit banc illustre un protocole et ne donne pas un taux général de réussite des LLM. L'exercice de prompt gagne à formuler une hypothèse d'amélioration puis à l'éprouver sur plusieurs puzzles avec le même validateur.

### Choisir une méthode et définir son critère de réussite

| Objectif | Point de départ | Expérience à mener |
|---|---|---|
| Obtenir une solution respectant toutes les règles | Retour arrière, couverture exacte ou solveur de contraintes. | Valider la grille, vérifier le statut du solveur et observer l'effort de recherche. |
| Comprendre le rôle de la représentation | Comparer les encodages de 02, 03, 06 ou 14. | Garder le problème fixé et mesurer ce que l'encodage élimine ou partage. |
| Comparer des méthodes sur un ensemble de grilles | Protocole de 18, puis analyse de 18b. | Séparer taux de succès, coût par puzzle et bruit de mesure. |
| Apprendre à proposer des valeurs ou guider la recherche | Modèles de 15–17. | Mesurer la validité complète et tester l'apport d'un contrôle sous contraintes. |

Ces choix se retrouvent dans l'ordonnancement et l'allocation sous contraintes, la vérification de règles avec SMT ou la recherche d'une bonne configuration en optimisation. Le Sudoku permet d'en observer les mécanismes sur un problème dont le résultat se vérifie facilement.

### Comparaison statistique en C#

[Sudoku-18b — Comparaison statistique en C#](Sudoku-18b-Statistical-Comparison-CSharp.ipynb) complète la [version Python](Sudoku-18b-Statistical-Comparison-Python.ipynb). Les solveurs et le bootstrap sont natifs C# ; Python.NET donne accès aux tests de référence SciPy et à l'oracle Holm de statsmodels. L'environnement Python doit fournir NumPy, SciPy et statsmodels ; `PYTHONNET_PYDLL` désigne sa bibliothèque partagée, avec `PYTHONHOME` et `PYTHONPATH` si nécessaire.

### Comparaison statistique en Rust

[Sudoku-18b — Comparaison statistique en Rust](Sudoku-18b-Statistical-Comparison-Rust.ipynb) complète la [version Python](Sudoku-18b-Statistical-Comparison-Python.ipynb) et la [version C#](Sudoku-18b-Statistical-Comparison-CSharp.ipynb). Les solveurs, le bootstrap et le test apparié de Wilcoxon sont réimplémentés à la main ; le carnet n'utilise que la bibliothèque standard, et ses figures sont des SVG écrits à la main. Le générateur de NumPy y est réécrit aussi : à graine égale, les trois carnets mesurent les mêmes grilles. Le protocole est le même des trois côtés (huit puzzles, quinze répétitions agrégées, intervalle bootstrap, Wilcoxon apparié, taille d'effet, correction de Bonferroni) ; seuls les temps diffèrent, puisqu'ils dépendent du langage et de la machine. L'organe [`scripts/notebook_tools/check_rust_conformance.py`](../../scripts/notebook_tools/check_rust_conformance.py) compare les grandeurs du protocole et le verdict statistique, mesure par mesure, sur les sorties committées.

## Installation — pratique, tous niveaux

Commencer par le carnet de la méthode choisie dans un clone du dépôt, qui fournit les puzzles, les bibliothèques locales et les ressources voisines.

| Parcours | Préparation |
|---|---|
| Python | Python 3.10 ou ultérieur ; environnement dédié et dépendances de [requirements.txt](requirements.txt). Les expériences classiques utilisent le CPU. |
| C# | SDK .NET 9 et noyau .NET Interactive. Le carnet [00](Sudoku-00-Environment-CSharp.ipynb) définit le socle importé par les suivants ; les directives NuGet installent leurs bibliothèques. |
| Choco en Python | JVM accessible et `jpype1` ; le carnet 11 télécharge le JAR Choco. |
| Choco en C# | Runtime IKVM et DLL Choco partagée sous [Search/Part2-CSP](../Search/Part2-CSP/). Suivre la cellule de préparation de 11. |
| Inférence probabiliste | Infer.NET pour 15 C# ; JAX et NumPyro pour 15 Python. Le carnet 15 C# demande environ 12 Go de mémoire : dans un conteneur, le GC .NET plafonne son tas à 75 % de la mémoire disponible, et la compilation du modèle échoue alors sur `OutOfMemoryException`. Pour lever ce plafond, poser `DOTNET_GCHeapHardLimitPercent` (par exemple `0x5F`) avant de lancer le noyau .NET ; le carnet détaille la manipulation. Un lanceur [`scripts/notebook_tools/execute_sudoku_infer_csharp.py`](../../scripts/notebook_tools/execute_sudoku_infer_csharp.py) automatise cette pose et l'exécution reproductible du carnet. |
| Réseaux | PyTorch pour 16 ; le GPU accélère les entraînements, tandis que les démonstrations CPU et la lecture des résultats restent accessibles. |
| Modèle de langage | Pour rejouer 17, service compatible avec l'API utilisée, endpoint et identifiants configurés dans l'environnement. |
| Lean | Pour 19, noyau Lean et projet [sudoku_lean](sudoku_lean/) construit avec sa toolchain. |

Le paquet Python de Z3 est `z3-solver`. Les approches symboliques utilisent aussi `regex` et `dd` ; 17 utilise `python-dotenv` pour la configuration ; ce paquet doit être ajouté à l’environnement car il est absent du manifeste commun. En cas d'import manquant, vérifier que Jupyter emploie bien l'environnement où les paquets ont été installés. Côté C#, contrôler la présence du noyau avec `jupyter kernelspec list` et les imports du carnet 00.

Pour installer le noyau C# après le SDK .NET et Jupyter :

```bash
dotnet tool install -g Microsoft.dotnet-interactive --version 1.0.712001
dotnet interactive jupyter install
jupyter kernelspec list
```

Si l'outil est déjà installé, le mettre à jour avec `dotnet tool update -g Microsoft.dotnet-interactive --version 1.0.712001`. Choisir `.net-csharp` et exécuter [00](Sudoku-00-Environment-CSharp.ipynb) en premier : les carnets C# suivants importent son socle. Voir les [instructions des noyaux](../../docs/reference/kernels-runtime.md) en cas de difficulté.

Depuis la racine du dépôt, une préparation Python possible est :

```bash
python -m venv .venv-sudoku
source .venv-sudoku/bin/activate
python -m pip install -r MyIA.AI.Notebooks/Sudoku/requirements.txt jupyterlab ipykernel
python -m ipykernel install --user --name coursia-sudoku --display-name "Python — Sudoku"
jupyter lab MyIA.AI.Notebooks/Sudoku/Sudoku-01-Backtracking-Python.ipynb
```

Sous Windows, activer l'environnement avec `.\.venv-sudoku\Scripts\Activate.ps1`. Choisir ensuite le noyau « Python — Sudoku ». Pour le carnet 17, ajouter `python -m pip install python-dotenv` et renseigner la configuration du service avant les appels. Pour une première séance C#, ouvrir 00 puis 01 et conserver les chemins relatifs du dépôt.

### Repères dans les dossiers

- [Puzzles](Puzzles/) : grilles utilisées pour les expériences — corpus hérités (`Easy51`, `hardest`, `top95`) et corpus généré certifié (`Sudoku_gen_facile.txt`, `Sudoku_gen_moyen.txt`, `Sudoku_gen_difficile.txt`).
- [CompiledModels](CompiledModels/) : artefacts compilés pour Infer.NET ; [sudoku_models](sudoku_models/) : checkpoints d'entraînement.
- [scripts](scripts/) : scripts d'entraînement ; [tests](tests/) : tests associés.
- [sudoku_lean](sudoku_lean/) : projet de formalisation Lean.

## Pour aller plus loin — Recherche

### Comparer des solveurs et auditer les puzzles

Les temps dépendent du solveur, de ses paramètres, de la machine et surtout des instances. [18](Sudoku-18-Comparison-Python.ipynb) construit la comparaison ; [18b](Sudoku-18b-Statistical-Comparison-Python.ipynb) en examine la variabilité. Pour ajouter une méthode, conserver les puzzles et le protocole, puis vérifier les solutions produites avant de comparer les temps.

Dans 18b, les répétitions de chronométrage sont regroupées par puzzle : répéter quinze fois une grille ne crée pas quinze problèmes indépendants. Le banc affiché porte sur huit puzzles faciles ; les médianes agrégées sont d'environ 1,21 ms pour le retour arrière naïf et 6,82 ms pour MRV, avec un test apparié de Wilcoxon à `p = 0,00781`. Ce résultat local montre que le coût de sélection d'une variable peut dépasser le travail économisé. L'exercice sur les comparaisons multiples et la correction de Bonferroni aide à interpréter plusieurs comparaisons dans un même banc.

[20 — Audit des corpus](Sudoku-20-CorpusAudit-Python.ipynb) examine les fichiers de [Puzzles](Puzzles/). Les sorties distinguent propagation seule et recherche, testent l'unicité par dénombrement plafonné à deux solutions et repèrent les indices redondants.

| Corpus évalué dans 20 | Résolution par propagation seule | Plus grand effort de recherche observé |
|---|---|---|
| `Easy51` | 41 grilles sur 51. | 7 décisions. |
| `hardest` | 1 grille sur 11. | 21 décisions. |
| `top95` | Aucune grille sur 95. | 446 décisions. |

L'audit ne trouve pas de grille invalide ou non unique dans ces corpus. Leur difficulté dépend ici du solveur et de la mesure retenue : le nom « hardest » ne prédit pas le classement observé. Une expérience utile consiste à supprimer un indice d'une grille, puis à mesurer séparément l'unicité et l'effort de résolution. Une grille encore soluble peut avoir plusieurs solutions ; son nombre d'indices ne constitue pas à lui seul une échelle de difficulté.

La page [Frontière de l'inférence pure](FRONTIERE-INFERENCE.md) prolonge cet audit du côté des règles : pour chaque technique nommée, elle dit si le solveur sans retour arrière la joue ou pourquoi il l'écarte, puis elle publie les grilles que ces règles ne résolvent pas.

Les corpus hérités sont des ensembles reçus, non construits. Le script [`scripts/generate_certified_corpus.py`](scripts/generate_certified_corpus.py) génère à l'inverse un corpus **équilibré par construction** : chaque grille est creusée depuis une solution complète aléatoire, son unicité est **prouvée par dénombrement certifié** (le moteur DLX de la série, arrêt « exhausted » avec exactement une solution — jamais un plafond atteint), et son palier est fixé par la difficulté **mesurée** (décisions de retour arrière, propagation seule), pas par un compte de cases vides. La bande `facile` exige zéro décision, `moyen` se tient entre 1 et 9, `difficile` au-delà — bornes calibrées sur les corpus hérités : le palier `difficile` généré égale la bande de `hardest` (pire observé autour d'une vingtaine de décisions), il ne prétend pas aux sommets de `top95`, corpus trié à la main. La notation est homogène : 81 caractères par ligne, chiffre `0` pour une case vide. Le **cardinal d'irréductibilité** de chaque grille est documenté par le même organe que Sudoku-20 (`minimal_clue_set`, retrait glouton sous unicité) : sur la génération livrée, la médiane est de 25 indices conservés pour `facile` et `moyen`, 26 pour `difficile` — une grille sur trois environ est déjà irrédundante, le reste porte un à cinq indices redondants (le creusage s'arrête à sa cible de difficulté, pas à l'irréductibilité). La génération est déterministe sous sa graine (`--seed`), et rejouer `Sudoku-20` sur ces fichiers en vérifie chaque grille avec les mêmes instruments que le tableau ci-dessus.

[21 — Mesures de difficulté](Sudoku-21-DifficultyMeasures-Python.ipynb) pousse l'audit de [20](Sudoku-20-CorpusAudit-Python.ipynb) à **six corpus** — les trois hérités et les trois générés — et sépare **quatre mesures** que 20 agrégeait : la force de propagation, les décisions de recherche, le nombre d'indices et leur répartition par bloc. Le carnet compare les **échelles héritées** (libellées, « hypothèse non sourcée ») et **générées** (mesurées, bornes et graine citées) et rapporte leurs **désaccords** : le nom « hardest » n'est pas le sommet de l'axe des décisions (max 21 contre 446 pour `top95`), et le nombre d'indices ne prédit pas l'effort (intervalles `[22,45]`, `[22,28]`, `[17,26]` qui se recouvrent). L'unicité y est croisée par **deux organes indépendants** — la recherche MRV de `corpus` et le dénombrement DLX de `dlx_certificates` (18/18 coïncidences) — et un **témoin négatif** (propagation seule ⇒ zéro décision ⇒ 81/81 cases) en atteste le calage.

La page [Dispositions et difficulté](DISPOSITION.md) isole la variable que ces quatre mesures ne séparent pas : **où** sont posés les indices, à nombre d'indices constant. Elle compare un placement réparti, un placement resserré et un placement tiré au hasard sur la même solution, publie l'effort de recherche lu dans l'organe canonique de la série, et montre où la manipulation cesse d'être possible. Elle situe enfin les six corpus de la série : leur entropie des lignes est élevée et rien n'y ressemble au placement resserré ; la description ne contrôle pas le nombre d'indices, et elle y compte des grilles à unité vide, en nombre variable d'un corpus à l'autre.

[22 — Distribution du corpus](Sudoku-22-SymmetryDistribution-Python.ipynb) mesure ce que les deux carnets précédents laissaient hors champ : la **redondance par symétrie**. Un organe dédié, [`scripts/sudoku/core/symmetry.py`](../../scripts/sudoku/core/symmetry.py), partitionne les six corpus en **classes d'équivalence** sous les huit symétries du carré — les quatre rotations et les quatre symétries axiales — en comparant la **forme canonique** de chaque grille, c'est-à-dire la plus petite de ses huit images. Le résultat est net : les cinq corpus autres que `Easy51` ont **autant de classes que de grilles** (aucune rotation, aucune réflexion d'une grille à une autre), et `Easy51` compte **51 grilles pour 50 classes** — une seule redondance, localisée aux lignes 10 et 42, et c'est un **doublon exact** (la même grille écrite deux fois), non une symétrie. Le doublon est confirmé par une **voie indépendante** : l'empreinte `sha256` de la ligne brute.

La question du **biais du générateur** — qu'une grille symétrique soit produite plus souvent qu'attendu — reçoit une réponse qui n'est pas statistique. Une grille tirée au hasard est invariante avec une probabilité de $9^{\text{cycles}-81}$, soit $5{,}6\times10^{-58}$ pour une rotation d'un quart de tour : le seul calcul prédit déjà « zéro » sur 187 grilles. Mais le corpus ne tire pas au hasard, il produit des grilles **valides**. Le carnet démontre alors un **lemme** — toute symétrie non triviale du carré envoie au moins une paire de cases distinctes dans un même bloc, donc **aucune grille complète valide n'est invariante** — et en tire un **corollaire** : un puzzle à solution unique n'est pas symétrique. Le « aucune grille symétrique sur 187 » n'est donc pas un angle mort de l'instrument, c'est une **nécessité**. Le **témoin positif** ferme la démonstration : une grille construite invariante par rotation d'un quart de tour est bien détectée — symétries invariantes `rot90`, `rot180`, `rot270`, orbite de taille 2. Son jumeau .NET, [22 — Distribution symétrique (C#)](Sudoku-22-SymmetryDistribution-CSharp.ipynb), rejoue la mesure en C# BCL et **retrouve les mêmes nombres** — 50 classes sur `Easy51`, plus grande classe de 2, un seul doublon, aucune grille invariante sur 187 ; le doublon y est établi par une voie qui ne touche **aucune matrice** (l'empreinte `sha256` de la ligne brute), et les deux voies y concordent sur `[[10, 42]]`.

[23 — AlexNot : le programme comme objet transférable](Sudoku-23-AlexNot-ProgramSearch-Python.ipynb) ouvre une **tranche de recherche** vers un solveur symbolique d'un autre genre : AlexNot (Nicky Case et Nora Danger, 2026), un solveur **sans LLM** qui cherche, sur des grilles ARC, un petit programme dans un DSL. Le carnet **appelle le vrai outil** — le code amont est récupéré à un commit épinglé, sa licence (CC0 1.0) et celle des niveaux (Apache 2.0) sont vérifiées dans la source, puis le solveur est exécuté sur six niveaux d'un échantillon borné : 4 sont résolus sur leurs démos, en 35,8 s, sans plantage, et les **programmes induits sont lus** (par exemple `for shape in all(type="rect"): shape.move(x=-2)`). Le carnet compare ensuite les deux langages — état, opérateurs, prémisses, conclusions, fonction de coût, stratégie de sélection — et en tire un **témoin de divergence** qui corrige une intuition trompeuse : la série Sudoku **cherche déjà** (énumération exhaustive dans une grammaire bornée, puis écran de soundness contre l'oracle exact), et l'écart avec AlexNot tient à trois points — une grammaire ouverte et guidée contre une grammaire fermée et énumérée, un score unique mêlant erreur et complexité contre deux mesures séparées, et un programme-hypothèse contre un programme-confronté. Ce que le carnet **ne** tranche pas — la comparaison à budget égal, les traces contrôlées, le placement du code — est explicitement renvoyé aux tranches suivantes.

[24 — AlexNot : comparaison et traces](Sudoku-24-AlexNot-BudgetComparison-Python.ipynb) sert le point 3 de #30948 et présente le suivi sur les traces vérifiables. Le protocole utilise trois corpus, un split stratifié disjoint de **77 grilles d'entraînement / 78 d'évaluation**, une borne de grammaire commune (motif ≤ 3) et le même oracle DLX exact. Cette borne n'égalise pas le coût de calcul. Le bras A énumère **423 recettes**, dont 107 passent l'écran comme sonores et utiles, en **25,1 s**. Le bras guidé B effectue **900 évaluations du juge** en **15,9–24,0 s**, explore **292–310 clés** et retient **49–55 candidates distinctes** ; l'écran laisse **11–16 survivantes utiles**. Sur l'évaluation, A résout **23/78** grilles et B varie de **10 à 23/78** selon cinq graines. Une expérience séparée présente 120 candidates par bras et par graine au même écran sur huit grilles ; le juge B ajoute 120 audits hors de ce budget d'écran, donc les appels d'audit totaux restent différents (120 pour A, 240 pour B). Les couvertures de cette expérience — A : 23/78 pour chaque graine ; B : 23, 22, 23, 23 et 23/78 — ne démontrent ni équivalence statistique ni supériorité générale. La recherche évolutive de #30417 existe dans le dépôt mais n'est pas exercée ici ; les différences de biais de langage sont rapportées, pas moyennées.

[25 — AlexNot : budget d'audits égal](Sudoku-25-AlexNot-EqualOracleBudget-Python.ipynb) reprend la comparaison du carnet 24 en égalisant ce qui coûte : le nombre de recettes effectivement auditées. Pour chacune des cinq graines, l'énumération tirée au hasard reçoit exactement autant d'audits que la recherche évolutive en a consommé (de 41 à 66, sous un plafond de 80). Aucun des deux bras ne résout entièrement une seule des 48 grilles d'évaluation. Les recettes issues de l'évolution y font pourtant plus de pas cumulés pour les cinq graines (732 à 1 313, contre 284 à 740), sur un nombre de grilles touchées identique. Aucune recette retenue ne se révèle fausse.

C'est ce carnet 25 qui **tient le sujet de la synthèse de programmes par optimisation** ouvert par [#30417](https://github.com/jsboige/CoursIA/issues/30417) (recherche évolutive de *programmes*, dans l'esprit de FunSearch / AlphaEvolve : un génome-programme, un évaluateur systématique, une correction certifiée par l'oracle exact). Envisagé un temps comme un carnet `MGS-22` de la série Search/Part4-Metaheuristics, le sujet reste ici, dans la série Sudoku : les modules qu'il consomme (`scripts/recipe_kernel.py`, `recipe_search.py`, `recipe_evolution.py`, `recipe_compare.py`) appartiennent à cette série, et aucun carnet MGS supplémentaire n'est créé pour lui. La confrontation à la voie symbolique concurrente n'a pas été conduite contre le carnet SL-06 lui-même — ses moteurs (`janus_swi`, `clingo`, `popper`, `lernd`) ne sont pas des dépendances de la série — mais contre un moteur de programmation logique inductive réel, Aleph 5 sur SWI-Prolog : sur les mêmes grilles et avec le vocabulaire d'atomes du noyau, il retrouve trois des quatre règles visées à l'identique et la quatrième équivalente à une borne près ; la mesure, son protocole et ses limites sont dans `scripts/recipe_ilp.py`, que `scripts/recipe_compare.py` restitue.

**Que signifie un budget commun dans cette comparaison ?** Dans [l’expérience sur les recettes](Sudoku-24-AlexNot-BudgetComparison-Python.ipynb), la taille maximale du motif fixe le langage de recherche. Le nombre d’évaluations et le temps de calcul restent propres à chaque méthode. Sur les 78 grilles réservées à l’évaluation, l’énumération en résout 23. La recherche guidée en résout 23 pour quatre graines et 22 pour la graine 42. Pour aller au-delà du score, comparez les identifiants des grilles résolues. Deux méthodes à égalité peuvent être intéressantes à combiner si elles réussissent sur des grilles différentes.

### Réseaux relationnels récurrents

Le réseau relationnel récurrent (RRN) de Palm et ses coauteurs propage des messages sur le graphe de contraintes : les cases échangent des informations avec leurs voisines au cours d'itérations internes. Le carnet [16](Sudoku-16-NeuralNetwork-Python.ipynb) compare cette approche aux réseaux directs et à des procédures qui réemploient leurs prédictions. Une passe du RRN peut donc déjà contenir plusieurs étapes de propagation apprise.

La sortie de synthèse conservée dans le carnet permet de comparer largeur cachée, nombre d'étapes et phase d'entraînement. La précision par case mesure les prédictions individuelles ; la précision par grille exige que la grille entière soit correcte.

| Phase archivée | Largeur cachée | Étapes internes | Précision par case | Précision par grille |
|---|---|---|---|---|
| Banc initial | 128 | 16 | 62,49 % | 33,50 % |
| Banc initial | 192 | 16 | 62,47 % | 33,50 % |
| Banc initial | 256 | 16 | 62,55 % | 33,52 % |
| Banc initial | 128 | 24 | 62,50 % | 33,50 % |
| Entraînement complémentaire v2 | 192 | 16 | 89,74 % | 83,48 % |
| Entraînement complémentaire v2 | 256 | 16 | 89,81 % | 83,47 % |
| Entraînement complémentaire v2 | 192 | 24 | 89,62 % | 83,51 % |

Les largeurs donnent des résultats proches au sein de chaque phase, tandis que l'écart entre phases est marqué. Comme les expériences changent plusieurs conditions, elles n'isolent pas l'effet causal du volume de données, du curriculum ou de l'architecture. Les fichiers JSON d'entraînement lus pour produire cette synthèse sont absents du dépôt : la sortie conservée documente ces expériences, mais ne suffit pas à les régénérer. Une reproduction devrait conserver les jeux de données, les poids, les paramètres et les définitions des métriques avec chaque résultat.

Un taux élevé reste une mesure sur un jeu d'évaluation. Pour une application exigeant une grille valide, contrôler les contraintes demeure nécessaire après une prédiction neuronale.

### Formalisations Lean

[19 — Propagation en Lean](Sudoku-19-Lean-Propagation-Lean.ipynb) étudie la correction des déductions de type *naked single* et *hidden single*, notamment via `peer_excludes_value`. Le projet [sudoku_lean](sudoku_lean/) fournit les définitions et preuves : on examine ce que les hypothèses permettent de conclure, ainsi que les dépendances affichées par `#print axioms`. La correction d'une règle de propagation ne constitue pas une preuve de complétude d'un solveur entier.

L'inventaire des modules et des toolchains figure dans [LEAN_INVENTORY.md](LEAN_INVENTORY.md).

### Prolonger le problème commun

- La propagation de 06–07 ouvre sur [Search/Part2-CSP](../Search/Part2-CSP/README.md), où variables, domaines et contraintes s'appliquent à d'autres problèmes.
- L'encodage Z3 de 12 prépare la [série SMT](../SymbolicAI/SolveursSMT/README.md), qui utilise la satisfiabilité pour explorer et vérifier d'autres modèles.
- Le palier 15 donne un point de départ vers [Probas/Infer](../Probas/Infer/README.md) pour approfondir la modélisation et l'inférence probabilistes.

Une application possible est de reprendre le benchmark 18 avec un solveur hybride : utiliser un réseau pour proposer un ordre de variables, puis une recherche sous contraintes pour contrôler les solutions.

## Ressources — tous niveaux

### Livres, articles et figures

- [Peter Norvig — Solving Every Sudoku Puzzle](http://norvig.com/sudoku.html).
- [Donald Knuth — Dancing Links](https://arxiv.org/abs/cs/0011047).
- [Russell et Norvig — Artificial Intelligence: A Modern Approach](https://aima.cs.berkeley.edu/), chapitres de recherche et de contraintes.
- Les figures ci-dessus sont liées à leur carnet source ; le [manifeste des figures](assets/readme/MANIFEST.md) en consigne la provenance.

### Bibliothèques

[OR-Tools](https://developers.google.com/optimization) · [Z3](https://z3prover.github.io/api/html/namespacez3py.html) · [NetworkX](https://networkx.org/) · [GeneticSharp](https://github.com/giacomelli/GeneticSharp) · [Choco](https://choco-solver.org/) · [Infer.NET](https://dotnet.github.io/infer/) · [PyTorch](https://pytorch.org/) · [client Python OpenAI](https://github.com/openai/openai-python).

### Provenance pédagogique

Les carnets reprennent notamment des projets étudiants consacrés à Norvig et sa variante BitArray (`Sudoku.Norvig`, `Sudoku.NorvigBitArray`), au recuit (`Sudoku.SimulatedAnnealing`), aux stratégies humaines (`Sudoku.Human`), aux réseaux (`Sudoku.NeuralNetwork`), au PSO (`Sudoku.PSO`), aux CSP (`Sudoku.CspAima`), à la coloration (`Sudoku.GraphColoring`), à Choco (`Sudoku.ChocoSolvers`) et aux LLM (`Sudoku.LLM-ChatGPTenzin`). Les carnets explicitent les adaptations et les outils utilisés.

[Retour aux notebooks](../README.md) · [Catalogue du dépôt](../../COURSE_CATALOG.generated.md) · [Licence](../../LICENSE)

### Audit des corpus en C#

[Sudoku-20 — Audit des corpus en C#](Sudoku-20-CorpusAudit-CSharp.ipynb) accompagne la [version Python](Sudoku-20-CorpusAudit-Python.ipynb) : il porte en BCL la propagation de Norvig et le comptage plafonné, sur les mêmes trois corpus.

### Mesures de difficulté en C#

[Sudoku-21 — Mesures de difficulté en C#](Sudoku-21-DifficultyMeasures-CSharp.ipynb) accompagne la [version Python](Sudoku-21-DifficultyMeasures-Python.ipynb) : il réimplémente en BCL les organes de la série — lecture des corpus, propagation, recherche MRV, algorithme X à liens dansants — sous leurs noms de référence, rejoue les quatre mesures sur les mêmes corpus, et retrouve par une assertion exécutable chaque valeur affichée par la source Python. Les empreintes d'organes y sont des données citées de la source, non recalculées.
