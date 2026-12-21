---
pagetitle: "Search - Algorithmes de Recherche et Programmation par Contraintes"
---

<!-- CATALOG-STATUS
series: Search
pedagogical_count: 238
breakdown: Part1-Foundations=75, Part3-Cas-pratiques=63, Part4-Metaheuristics=44, Part2-CSP=28, Part5-Frontieres=28
maturity: BETA=233, ALPHA=5
-->

# Search — algorithmes de recherche et programmation par contraintes

[← Notebooks](../README.md) | [↑ ..](../README.md) | [→ SymbolicAI](../SymbolicAI/README.md)

La recherche algorithmique consiste à trouver un chemin, une affectation admissible ou une solution de coût minimal dans un espace de possibilités. Du jeu de plateau à la planification logistique, vous apprendrez à formaliser le problème, à guider l’exploration, à réduire les domaines par propagation et à composer des métaheuristiques quand une garantie d’optimalité coûterait trop cher. Vous saurez aussi distinguer ce que le résultat établit sur la solution de ce qu’il établit sur toutes ses concurrentes.

Cette formalisation se voit dans les sorties des carnets. Dans [Search-01-StateSpace](Part1-Foundations/Search-01-StateSpace.ipynb), un aspirateur-robot, un taquin et une recherche d'itinéraire deviennent un seul et même objet mathématique, un espace d'états `(S, s₀, A, T, G)` ; le monde de l'aspirateur y tient en huit états, et sa solution optimale s'affiche sur le graphe d'états. Dans [CSP-01-Fundamentals-Python](Part2-CSP/CSP-01-Fundamentals-Python.ipynb), la carte de l'Australie se résout d'abord par retour arrière, puis par propagation, et les dix-huit solutions se décomposent en six coloriages continentaux, déclinés selon la couleur de la Tasmanie.

La série se lit en cinq parties. Les **fondements** construisent la recherche systématique, locale et évolutive, puis les jeux (Minimax, Monte Carlo Tree Search). La **programmation par contraintes** change de regard : on déclare ce qu'une solution doit respecter, un solveur la trouve. Les **cas pratiques**, pour la plupart adaptés de projets étudiants, mettent ces algorithmes face à des problèmes qui ne se laissent pas faire — gardes d'un service hospitalier, ordonnancement d'atelier, tournée de véhicules. Les **métaheuristiques composables** forment le versant .NET de la série : on y reconstruit des algorithmes publiés à partir de primitives réutilisables. Les **frontières**, enfin — audits de garanties et distillations de preprints — confrontent une affirmation récente à un oracle indépendant.

**À qui s'adresse cette série** : étudiants en informatique (licence 3 à master 2), ingénieurs confrontés à un problème d'optimisation combinatoire, candidats à un entretien technique. Aucun prérequis en algorithmique avancée : les concepts sont introduits depuis les espaces d'états. À l'issue des deux premières étapes, vous savez formaliser un problème, choisir entre exploration et propagation, et lire honnêtement ce qu'un solveur garantit.

## Comment lire ce README — découverte

Un README de série se lit à plusieurs vitesses. Le principe est exposé à la racine du dépôt, dans [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous suivez le cœur de la série** : la table du parcours principal, de haut en bas. Chaque étape est la porte d'entrée d'une partie ; le README de la partie porte la table de ses propres carnets, avec les prérequis et les prolongements lettrés.
- **Vous creusez un palier** : la section [Approfondissements](#approfondissements) — ce qui traverse les cinq parties : les trois familles d'approches et leurs garanties, les lacs Lean, les jumeaux C# et Rust, les ponts vers les autres séries.
- **Vous cherchez la recherche en cours** : la [partie 5](Part5-Frontieres/README.md) et la [campagne comparative MGS vs mealpy](Part4-Metaheuristics/MGS-vs-mealpy/README.md) ; chaque carnet y nomme le travail dont il part.

### Choisir une méthode selon la réponse attendue

Pour tracer un itinéraire, il faut préciser ce qu’un déplacement coûte et comment reconnaître l’arrivée. Pour établir un calendrier, l’ordre dans lequel on a affecté les rencontres importe peu une fois les dates fixées. Cette différence donne deux entrées dans le cours.

- **Vous devez expliquer une suite de choix.** Partez des [espaces d’états](Part1-Foundations/README.md). Sur un même graphe, annotez chaque nœud du coût déjà payé et d’une estimation du coût restant. Que doit garantir cette estimation pour que l’on puisse s’arrêter à la première solution extraite par A* ?
- **Vous devez respecter des règles simultanées.** Partez des [domaines et contraintes](Part2-CSP/README.md). Dans les [cas pratiques](Part3-Cas-pratiques/README.md), cherchez d’abord un calendrier admissible. L’exemple ci-dessous montre pourquoi il faut ensuite examiner la fonction à minimiser.
- **Vous devez rendre une bonne solution à une échéance fixée.** Avec les [métaheuristiques](Part4-Metaheuristics/README.md), gardez la meilleure solution réalisable et son coût au fil des évaluations. Si vous avez aussi besoin d’une garantie, les [frontières de la recherche](Part5-Frontieres/README.md) apprennent à préciser quelle propriété un calcul sur une instance peut établir.

## Parcours principal — cinq étapes, une par partie

Les numéros donnent un ordre de lecture conseillé, pas une chaîne de dépendances : le schéma placé sous le tableau indique ce que chaque étape suppose réellement. Les étapes 1 et 2 suffisent pour comprendre les deux grands moyens de réduire un espace ; les étapes 3 à 5 s'ouvrent ensuite sur les problèmes réels, l'ingénierie .NET et la recherche en cours. Les valeurs citées sont lues dans les sorties enregistrées des carnets.

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|--------------------|--------|------------------|
| 1 | [Search-01-StateSpace](Part1-Foundations/Search-01-StateSpace.ipynb) | Formaliser un problème en espace d'états `(S, s₀, A, T, G)` avant de le résoudre : classe abstraite, monde de l'aspirateur, taquin, itinéraire, puis missionnaires et cannibales en exemple guidé. | Découverte — Python 3.10+ | [Partie 1 — fondements](Part1-Foundations/README.md) : exploration non informée et informée, recherche locale, algorithmes génétiques, jeux, métaheuristiques |
| 2 | [CSP-01-Fundamentals-Python](Part2-CSP/CSP-01-Fundamentals-Python.ipynb) | Écrire un problème comme un triplet `(X, D, C)` et le résoudre par retour arrière, puis ordonner la recherche (MRV, LCV) et déléguer à un solveur (`python-constraint`, Choco). | Découverte — après l'étape 1 | [Partie 2 — programmation par contraintes](Part2-CSP/README.md) : propagation AC-3, contraintes globales, ordonnancement, solveur SMT |
| 3 | [App-12-ConnectFour-Python](Part3-Cas-pratiques/App-12-ConnectFour-Python.ipynb) | Confronter des familles d'algorithmes sur un même problème : au Puissance 4, un joueur aléatoire, Minimax avec élagage alpha-bêta, Monte Carlo Tree Search et un joueur glouton s'affrontent en tournoi ; le framework du livre AIMA sert de référence. | Intermédiaire — après l'étape 1 | [Partie 3 — cas pratiques](Part3-Cas-pratiques/README.md) : jeux combinatoires, CSP appliqués, hybrides |
| 4 | [MGS-01-Introduction](Part4-Metaheuristics/MGS-01-Introduction.ipynb) | Construire un algorithme génétique sans patcher la bibliothèque : la thèse « primitives contre bestiaire », l'interface `IMetaHeuristic`, un premier run sur la fonction de Rastrigin, et l'effet de la probabilité de croisement. | Intermédiaire — .NET 9 | [Partie 4 — métaheuristiques composables](Part4-Metaheuristics/README.md) : composition, îles, paysages de fitness, No-Free-Lunch |
| 5 | [Frontieres-01-EdgeColoring-Tutte-Python](Part5-Frontieres/Frontieres-01-EdgeColoring-Tutte-Python.ipynb) | Auditer une garantie récente : la coloration d'arêtes formulée en CP-SAT, le graphe de Petersen qui refuse trois couleurs et en accepte quatre, un théorème de 2026 éprouvé sur des graphes apex non planaires. | Avancé — après les étapes 1 et 2 | [Partie 5 — frontières](Part5-Frontieres/README.md) : audits de garanties, distillations de preprints |

```mermaid
flowchart LR
    E1["1 — Espaces d'états"] --> E2["2 — Programmation par contraintes"]
    E1 --> E3["3 — Cas pratiques"]
    E2 --> E3
    E1 --> E4["4 — Métaheuristiques composables"]
    E4 --> E5["5 — Frontières"]
    E2 --> E5
```

## Objectifs d'apprentissage — découverte

À l'issue des cinq étapes, vous savez :

1. **Formaliser** un problème réel en espace d'états `(S, s₀, A, T, G)` et choisir l'algorithme de recherche adapté ;
2. **Comparer** recherche systématique (A\*), programmation par contraintes (CP-SAT) et métaheuristiques (GA, SA) sur un même problème — la série le fait plusieurs fois, dont le voyageur de commerce résolu quatre fois dans la partie 3 ;
3. **Modéliser** un problème industriel en CSP — ordonnancement, tournées, emplois du temps — et le confier à OR-Tools CP-SAT, à Choco ou à un solveur SMT ;
4. **Évaluer** les compromis garantie, performance et généralisation, et lire honnêtement ce qu'un solveur garantit ;
5. **Combiner** des approches complémentaires — CP+SAT, LLM+CSP, MCTS avec apprentissage — quand aucune ne suffit seule.

## Par où entrer selon votre profil — découverte

- **Vous découvrez la recherche en IA** : [Search-01-StateSpace](Part1-Foundations/Search-01-StateSpace.ipynb), puis [Search-02-Uninformed](Part1-Foundations/Search-02-Uninformed.ipynb) et [Search-03-Informed](Part1-Foundations/Search-03-Informed.ipynb). C'est le socle commun : formalisation, exploration, A\*.
- **Vous venez de la programmation par contraintes** : [CSP-01-Fundamentals-Python](Part2-CSP/CSP-01-Fundamentals-Python.ipynb) et [CSP-02-Consistency-Python](Part2-CSP/CSP-02-Consistency-Python.ipynb), puis les applications industrielles, [App-03-NurseScheduling-Python](Part3-Cas-pratiques/App-03-NurseScheduling-Python.ipynb) et [App-04-JobShopScheduling-Python](Part3-Cas-pratiques/App-04-JobShopScheduling-Python.ipynb).
- **Vous préparez un entretien technique** : Search-01 à Search-03 (espaces d'états, BFS/DFS, A\*), [Search-06-AdversarialSearch](Part1-Foundations/Search-06-AdversarialSearch.ipynb) (Minimax, Alpha-Beta) et CSP-01 à CSP-02 (retour arrière, propagation) — les algorithmes les plus demandés.
- **Vous voulez résoudre un problème industriel** : allez à l'application de votre domaine — App-03 et App-04 (ordonnancement), [App-13-TSP-Metaheuristics-Python](Part3-Cas-pratiques/App-13-TSP-Metaheuristics-Python.ipynb) et [App-17-VRP-Logistics-Python](Part3-Cas-pratiques/App-17-VRP-Logistics-Python.ipynb) (tournées), [App-05-Timetabling-Python](Part3-Cas-pratiques/App-05-Timetabling-Python.ipynb) (emplois du temps), [App-10-Portfolio-Python](Part3-Cas-pratiques/App-10-Portfolio-Python.ipynb) (allocation de portefeuille). Chaque application est autonome, avec ses prérequis dans le README de la [partie 3](Part3-Cas-pratiques/README.md).

## Approfondissements

### Du plus court chemin à une tournée de livraison

Que faut-il conserver d’une recherche pour résoudre la suivante ? Sur un plan de ville, [A*](Part1-Foundations/Search-03-Informed.ipynb) exploite une estimation du chemin restant. Si cette estimation est une borne inférieure, on peut s’en servir pour justifier l’arrêt du calcul sous les conditions de l’algorithme. Dans la [formalisation en Lean](search_lean/README.md), suivez le cas où l’on découvre une meilleure manière d’arriver à un carrefour déjà visité. Que deviendrait l’argument si le programme refusait de rouvrir ce sommet ?

Une entreprise de livraison interroge la même carte toute la journée. Pour elle, la bonne unité de temps devient la journée de calcul. Préparer les passages entre quartiers ou un [champ de directions](Part1-Foundations/Search-03g-Amortir-La-Planification-Python.ipynb) peut coûter davantage que la première recherche et s’amortir sur les suivantes. Puis une rue ferme. La [réparation du chemin](Part1-Foundations/Search-03f-Reparer-Localement-Sous-Garantie-Python.ipynb) apprend à reconnaître les coûts auxquels on peut encore se fier.

Il reste à décider **dans quel ordre livrer**. Même avec les distances exactes entre tous les clients, les visiter successivement par ordre de proximité peut donner une mauvaise tournée. Les [cas pratiques](Part3-Cas-pratiques/README.md) permettent de reprendre le calcul à cette nouvelle échelle, d’abord avec un véhicule, puis avec une flotte. Les distances calculées à l’étape précédente deviennent des données. Les capacités des véhicules déterminent quelles répartitions sont possibles. L’ordre des visites détermine alors le coût de chaque tournée.

Pour un projet, confiez la même petite instance à deux groupes. L’un établit une borne par relaxation et cherche une solution exacte. L’autre améliore des tournées par échanges jusqu’à une heure convenue. Placez les deux résultats sur un même axe. Pour une distance à minimiser, la meilleure tournée valide ferme l’intervalle par le haut et la borne le ferme par le bas. Si l’intervalle reste ouvert, vous savez encore combien il y aurait à gagner **au plus**.

### Les trois familles d'approches, et leur garantie

La série juxtapose délibérément trois moyens de réduire un espace de recherche. Aucun ne domine les autres : savoir lequel choisir, et quand les combiner, est précisément la compétence que la série construit.

| Aspect | Exploration systématique | Programmation par contraintes | Métaheuristiques |
|--------|--------------------------|-------------------------------|------------------|
| **Philosophie** | Énumérer méthodiquement | Réduire les domaines impossibles | S'inspirer de la nature, composer des primitives |
| **Garantie** | Complétude ou optimalité selon la méthode, les coûts et le critère d’arrêt | Faisabilité, impossibilité ou optimalité selon le modèle et le statut rendu | Qualité observée sur les essais, sauf borne ou certificat supplémentaire |
| **Modélisation** | Espace d'états `(S, s₀, A, T, G)` | Variables, domaines, contraintes `(X, D, C)` | Fonction objectif, voisinage |
| **Complexité** | Exponentielle (mais heuristiques) | Exponentielle (mais propagation) | Polynomiale par itération |
| **Quand l'utiliser** | Problème bien défini, heuristique connue | Contraintes claires, domaine discret | Grands espaces, approximation acceptable |
| **Où la série l'enseigne** | Partie 1 | Partie 2 | Parties 1 et 4 |

Un quatrième cas échappe au tableau : quand un adversaire riposte, la recherche devient un jeu — Minimax et élagage alpha-bêta, puis Monte Carlo Tree Search. La partie 1 les traite, et [App-12](Part3-Cas-pratiques/App-12-ConnectFour-Python.ipynb) les fait s'affronter.

Le choix, en pratique : espace d'états petit et solution optimale requise, A\* avec heuristique admissible ; contraintes complexes sur un domaine discret, CP-SAT ; grands espaces où l'approximation est acceptable, métaheuristiques ; problème NP-difficile sous limite de temps, recherche à grand voisinage dans CP-SAT.

### Un calendrier sportif peut être optimal et mal répartir les déplacements

Dans le [tournoi à six équipes](Part3-Cas-pratiques/App-15-SportsScheduling-Python.ipynb), chaque paire se rencontre une fois. La distance entre les deux villes est la même dans les deux sens. Inverser le terrain change donc **qui voyage**, tout en laissant inchangée la somme des kilomètres. Minimiser cette somme donne la même note à tous les calendriers admissibles.

La correction de l’exercice marque pour chaque équipe les déplacements de plus de 500 km et interdit d’enchaîner deux de ces voyages. Les deux calendriers affichent **7 395 km** et huit longs trajets. Le premier contient un enchaînement interdit, le second aucun. L’écart-type des distances par équipe passe de 268,53 à 257,27 km. C’est une amélioration observée sur ces deux calendriers. Pour établir que la répartition est la meilleure possible, il faudrait optimiser un critère d’équité.

On retrouve les calendriers dans un autre langage avec la [coloration des arêtes](Part5-Frontieres/Frontieres-01-EdgeColoring-Tutte-Python.ipynb). Représentez chaque équipe par un sommet, une rencontre par une arête et une ronde par une couleur. Deux arêtes qui se touchent doivent recevoir des couleurs différentes. Le graphe permet ainsi de contrôler les simultanéités. Quelle donnée faudrait-il lui rendre pour vérifier aussi les voyages ?

### Preuves formelles — les lacs Lean 4

Deux lacs accompagnent la série ; leur inventaire tenu à jour est [LEAN_INVENTORY.md](LEAN_INVENTORY.md).

| Lac | Ce qu'il formalise | Carnet câblé |
|-----|--------------------|--------------|
| [`search_lean`](search_lean/README.md) | Le cœur mathématique de l'optimalité de A\* : la borne en `f` sous heuristique admissible, la consistance et les bornes de complexité, sur des graphes à coût uniforme puis pondéré. | [Search-03e-AStar-Optimality](Part1-Foundations/Search-03e-AStar-Optimality.ipynb) |
| [`discrepancy_lean`](discrepancy_lean/README.md) | La discrépance combinatoire : colorer en ±1 les éléments d'un système d'ensembles en minimisant la pire somme colorée (Beck–Fiala, Komlós, Bansal–Jiang 2025). | [Search-09e-Komlos-Lean](Part1-Foundations/Search-09e-Komlos-Lean.ipynb) |

La double culture, simulation et preuve, se lit ainsi : les carnets Python montrent qu'une heuristique admissible *conduit* à l'optimum sur les instances essayées ; le lac formalise la borne en `f` qui rend cette garantie rigoureuse. [Search-09d-BeckFiala-Lean-Python](Part1-Foundations/Search-09d-BeckFiala-Lean-Python.ipynb) est le pont Python vers `discrepancy_lean`, avec CP-SAT en oracle exact.

La cartographie inter-familles — un théorème-phare par série, avec son lac et le carnet qui l'enseigne — vit au hub central, dans [« Pont vers les Preuves Formelles »](../README.md#lean) ; cette page ne la recopie pas.

### Jumeaux C# et Rust

La série n'est pas mono-langage. La plupart des étapes des parties 1 à 3 existent en version C# sous .NET Interactive, jumelle du carnet Python : même arc, mêmes problèmes, et de chaque côté un solveur reconnu plutôt qu'une réimplémentation simplifiée — OR-Tools CP-SAT, Choco par IKVM, GeneticSharp. Plusieurs étapes ont en outre un jumeau en Rust (kernel evcxr) ; la crate `cp_sat` y lie le moteur natif d'OR-Tools, ce qui suppose Linux ou WSL. La partie 4 est en C# par conception. Lire un carnet et son jumeau côte à côte compare les bibliothèques sur un même problème ; la table de parcours de chaque partie indique, étape par étape, les versions disponibles.

Le levier .NET retenu dépend de la dépendance sous-jacente du carnet source :

| Cible | Dépendance Python | Levier .NET |
|-------|-------------------|-------------|
| CSP-01, 02, 03, 04, 05, 07 | `ortools`, `python-constraint` | Choco-solver via IKVM |
| CSP-06, CSP-08 | `ortools` | Google.OrTools NuGet natif (CP-SAT) |
| CSP-09 (CSP distribués) | aucune | algorithme distribué de Yokoo (1992), écrit de bout en bout |
| Search-09 (programmation linéaire) | `pulp` | Google.OrTools (`LinearSolver`, GLOP/CBC) |
| Search-10 (automates symboliques) | `automata-lib`, z3-solver | `Microsoft.Z3` — union, intersection et complément vérifiés exacts |
| Search-01 à 08 et 11 | stdlib, `networkx` | .NET Interactive pur, structures réécrites sans paquet |

Le portage s'est fait une tranche par contribution — un carnet .NET exécuté de bout en bout avec ses exercices —, jamais en passe monolithique ; le suivi d'ensemble est l'EPIC [#4956](https://github.com/jsboige/CoursIA/issues/4956).

### Ponts vers les autres séries

- **IA symbolique** — [SymbolicAI](../SymbolicAI/README.md) : les CSP y deviennent du *satisfiability solving* (Z3, SMT), et la modélisation par contraintes se généralise en raisonnement logique et en planification. [Search-10-SymbolicAutomata](Part1-Foundations/Search-10-SymbolicAutomata.ipynb) en pose le premier pont, avec des transitions qui sont des prédicats Z3 ; côté contraintes, [CSP-03-Advanced-Python](Part2-CSP/CSP-03-Advanced-Python.ipynb) mène au [cours Z3 et SMT](../SymbolicAI/SMT/Z3-API/README.md), [CSP-04-Scheduling-Python](Part2-CSP/CSP-04-Scheduling-Python.ipynb) aux [planners](../SymbolicAI/Planners/README.md) — PDDL, planification hiérarchique —, et [CSP-08-Temporal-Python](Part2-CSP/CSP-08-Temporal-Python.ipynb) à la planification temporelle.
- **Du fondement à l'application** — [Search-08-DancingLinks](Part1-Foundations/Search-08-DancingLinks.ipynb) mène à [App-11-Picross-Python](Part3-Cas-pratiques/App-11-Picross-Python.ipynb) ; [Search-09-LinearProgramming](Part1-Foundations/Search-09-LinearProgramming.ipynb) à [CSP-05-Optimization-Python](Part2-CSP/CSP-05-Optimization-Python.ipynb), puis à [App-10-Portfolio-Python](Part3-Cas-pratiques/App-10-Portfolio-Python.ipynb).
- **Jeux et apprentissage** — [GameTheory](../GameTheory/README.md) reprend la recherche adversariale sous l'angle de la théorie des jeux ; les carnets de la partie 3 sur le Puissance 4 y renvoient.
- **Apprentissage par renforcement** — [RL](../ML/ApprentissageParRenforcement/README.md) reprend MCTS et l'architecture AlphaGo (MCTS + DQN) sous l'angle de l'apprentissage, là où Search-07 les présente comme recherche.
- **Puzzles combinatoires** — [Sudoku](../Sudoku/README.md) applique les Dancing Links et les automates symboliques à une famille de puzzles concrets ; [Sudoku-02-DancingLinks](../Sudoku/Sudoku-02-DancingLinks-Python.ipynb) est la contrepartie directe de Search-08.
- **Pratique du pont LLM + CSP** — [CSP-06-Hybridization-Python](Part2-CSP/CSP-06-Hybridization-Python.ipynb) : comment un modèle de langage peut amorcer un solveur par contraintes, et où l'hybridation gagne ou perd face au CP-SAT pur.
- **Activité de vulgarisation** — [Exploration : cannibales et missionnaires](../GenAI/activites/Activites-Vulgarisation.md#1-exploration--cannibales-et-missionnaires) met la modélisation d'états et l'arbre d'exploration en situation de jeu d'équipe.

## Sous-séries

Chaque partie a son propre README : ouverture, table de parcours avec prérequis, approfondissements lettrés, ponts. Cette section dit seulement ce que chaque partie ajoute, et par où y entrer.

- **Volumes et maturité** : le compte des carnets par partie et leur maturité sont ceux du bloc `CATALOG-STATUS` en tête de ce fichier, que le catalogue régénère ; ils ne sont pas recopiés dans cette page.

### Partie 1 — fondements de la recherche (`Part1-Foundations/`)

Comment passer d'une énumération exhaustive à une exploration intelligemment guidée ? La partie couvre les trois grands paradigmes de la recherche — systématique, locale, évolutive —, ajoute la recherche dans les jeux, et referme sur les métaheuristiques comparées sur des bancs communs. Trois extensions complètent le panorama : la couverture exacte et les Dancing Links de Knuth, la programmation linéaire avec PuLP, les automates symboliques dont les transitions sont des prédicats Z3. Les extensions lettrées creusent chaque palier : [recherche continue par RRT](Part1-Foundations/Search-02d-RRT-Recherche-Continue.ipynb) et son [jumeau C#](Part1-Foundations/Search-02d-RRT-Recherche-Continue-CSharp.ipynb), bases de motifs, optimalité de A\*, Limited Discrepancy Search, discrépance combinatoire. Entrée : [Search-01-StateSpace](Part1-Foundations/Search-01-StateSpace.ipynb) ; table et prérequis dans le [README de la partie 1](Part1-Foundations/README.md).

Un second parcours relie les problèmes simplifiés du [taquin](Part1-Foundations/Search-03b-PatternDatabases.ipynb) aux [méthodes exactes pour les tournées](Part1-Foundations/Search-05d-TSP-Solveurs-Exacts-Python.ipynb). Dans les deux cas, on simplifie pour borner. Pour le taquin, on peut retenir la distance d’une configuration de quelques pièces en oubliant les autres. Pour une optimisation entière, on peut autoriser des valeurs fractionnaires. Avant de combiner deux estimations, demandez si elles font payer deux fois le même déplacement.

### Partie 2 — programmation par contraintes (`Part2-CSP/`)

Au lieu de concevoir un algorithme d'exploration, on peut déclarer ce qu'une solution doit respecter et laisser un solveur la trouver. Un problème s'écrit comme un triplet `(X, D, C)` — variables, domaines, contraintes — et sa résolution combine une recherche avec retour arrière, héritée de la partie 1, et une propagation qui retire des domaines les valeurs devenues impossibles avant même de les essayer. Le fil rouge des deux premières étapes est la coloration de la carte d'Australie. La suite monte en puissance : contraintes globales, ordonnancement, optimisation combinatoire, fonctionnement interne d'un solveur moderne, puis trois variantes du modèle — contraintes souples, temporelles, distribuées — et un passage au solveur SMT Z3. Entrée : [CSP-01-Fundamentals-Python](Part2-CSP/CSP-01-Fundamentals-Python.ipynb) ; chaque étape existe en version Python et en version C#, plusieurs aussi en version Rust.

Le chemin qui va de la carte à colorier aux [intervalles temporels](Part2-CSP/CSP-08-Temporal-Python.ipynb) montre comment les relations entre variables organisent le travail du solveur. Quand plusieurs services détiennent chacun une partie des contraintes, la [résolution distribuée](Part2-CSP/CSP-09-Distributed-Python.ipynb) rend visibles les informations qu’ils doivent échanger. Avec l’[hybridation LLM et CSP](Part2-CSP/CSP-06-Hybridization-Python.ipynb), on peut examiner séparément la construction du modèle et la validation d’une réponse par le solveur.

### Partie 3 — cas pratiques (`Part3-Cas-pratiques/`)

C'est ici que la série se confronte au réel. Les carnets d'application, pour la plupart adaptés de projets étudiants, prennent les algorithmes des parties 1 et 2 et les mettent face à des problèmes qui ne se laissent pas faire : planifier les gardes d'un service hospitalier, ordonnancer un atelier, construire un calendrier sportif équitable, router une flotte de véhicules. Trois familles les organisent — **Search pur** (jeux combinatoires), **CSP** (satisfaction de contraintes) et **Hybride** (combinaisons de solveurs, modèles exacts et métaheuristiques). Le même problème y est souvent résolu plusieurs fois — le TSP en recuit simulé, en génétique, en colonies de fourmis et en solveur de routage — et la comparaison chiffrée vaut tous les discours. Entrée : [App-12-ConnectFour-Python](Part3-Cas-pratiques/App-12-ConnectFour-Python.ipynb).

Sur le [calendrier sportif](Part3-Cas-pratiques/App-15-SportsScheduling-Python.ipynb), permuter deux journées laisse inchangée la somme des distances si chaque rencontre y contribue une fois pour une valeur fixe. La succession de longs trajets, elle, peut changer. Faites ce test avant de choisir un solveur. Il révèle la différence entre le total inscrit dans le programme et la fatigue que l’on souhaitait réduire.

### Partie 4 — métaheuristiques composables (`Part4-Metaheuristics/`)

Le versant .NET de la série. Elle reconstruit les métaheuristiques publiées — Whale Optimization, Equilibrium Optimizer, Differential Evolution, Bare-Bones PSO, modèle insulaire — à partir de primitives réutilisables, au-dessus de la bibliothèque [MetaGeneticSharp](https://github.com/jsboige/MetaGeneticSharp), plutôt que comme des monolithes opaques. L'arc part de la grammaire fluente, caractérise les biais de l'optimiseur (centrage, rotation, synergie d'îles) et culmine sur le No-Free-Lunch : ses capstones mesurent le paysage, sélectionnent l'algorithme, contrôlent le paramètre pendant la course, puis éprouvent le tout sur le banc CEC. Entrée : [MGS-01-Introduction](Part4-Metaheuristics/MGS-01-Introduction.ipynb). La sous-série comparative [MGS vs mealpy](Part4-Metaheuristics/MGS-vs-mealpy/README.md) oppose ces constructions à une bibliothèque Python de métaheuristiques, sur un même Sudoku, à budget d'évaluations, graines et fonction de coût égaux.

Le [Sudoku](Part4-Metaheuristics/MGS-21-Representation-vs-Algorithme.ipynb) fournit un test de la représentation. Une permutation des chiffres manquants respecte d’emblée la contrainte de ligne. Arrondir des coordonnées continues oblige le moteur à la redécouvrir. Dans les [populations en îles](Part4-Metaheuristics/MGS-14-IslandSynergyFound.ipynb), on peut ensuite faire varier le partage du travail entre exploration et raffinement. Le guide de la partie distingue ce que chaque comparaison tient fixe.

### Partie 5 — frontières (`Part5-Frontieres/`)

La frontière entre le cours et la recherche : des carnets qui ne traitent pas un problème classique pour l'apprendre — ils **auditent une garantie** (vérifier empiriquement ce qu'un solveur ou un théorème récent autorise réellement à affirmer) ou **distillent un preprint** (rendre opérable un résultat publié). Chaque carnet confronte une affirmation récente à un oracle indépendant, un certificat ou un témoin vérifiable à la main, et rapporte un verdict honnête : garantie établie, écart mesuré, ou non comparable. Entrée : [Frontieres-01-EdgeColoring-Tutte-Python](Part5-Frontieres/Frontieres-01-EdgeColoring-Tutte-Python.ipynb).

### Autres fichiers du dossier

Autour des cinq parties, le dossier de la série porte `requirements.txt` (les dépendances des carnets), `search_helpers.py` (les utilitaires partagés, couverts par `tests/`), `index.qmd` (la page d'entrée Quarto), `LEAN_INVENTORY.md` (l'inventaire des lacs) et le sous-module `MetaGeneticSharp/` que consomme la partie 4 ; `assets/` porte les figures des README, et `_archive/` deux carnets racine historiques, remplacés par Search-02/03 et CSP-01.

Le lien avec les premières parties se voit en confiant au modèle appris le [choix d’une branche](Part5-Frontieres/Frontieres-06-LearningToBranch-Generalization-Audit-Python.ipynb). Une mauvaise priorité peut allonger une recherche complète. Éliminer la branche aurait une conséquence autrement grave. Dans les [problèmes de discrépance](discrepancy_lean/README.md), le passage de matrices à coefficients discrets au cas réel donne une autre manière de repérer ce dont dépend la garantie finale.

## Prérequis et installation

### Python

```bash
python -m venv venv
# Ou : conda create -n search python=3.10
pip install -r requirements.txt
```

Python 3.10 ou plus récent. `requirements.txt` porte les bibliothèques des carnets — OR-Tools, Z3, python-constraint, DEAP, PyGAD, MEALPy, NetworkX, automata-lib, PuLP, cvxpy — et le paquet Python `graphviz` suppose l'exécutable Graphviz installé.

Les carnets Python s'exécutent avec le kernel `python3`. MiniZinc, utilisé par les carnets App-08 de la partie 3, demande l'installation de l'IDE [MiniZinc](https://www.minizinc.org/software.html) (le solveur Gecode est inclus) puis `pip install minizinc` ; il n'y a pas de wheel pip sous Windows.

### C# (.NET Interactive)

```bash
dotnet tool install --global Microsoft.dotnet-interactive
dotnet interactive jupyter install
jupyter kernelspec list   # doit afficher .net-csharp
```

Les jumeaux C# et les carnets de la partie 4 s'exécutent avec le kernel `.net-csharp` ; les packages NuGet (GeneticSharp, Google.OrTools, SkiaSharp…) s'installent par `#r nuget` dans les cellules.

### Lean 4

Les deux carnets câblés sur les lacs utilisent le kernel `lean4-wsl` ; chaque lac porte son `lean-toolchain` et son README de prise en main ([search_lean](search_lean/README.md), [discrepancy_lean](discrepancy_lean/README.md)).

### En cas de souci

| Symptôme | Piste |
|----------|-------|
| `import ortools` échoue | Installer `ortools` dans l'environnement du kernel ; vérifier que `jupyter kernelspec list` désigne bien cet interpréteur. Si aucune wheel pip ne s'installe, `conda install -c conda-forge ortools-python`. |
| Le kernel `.net-csharp` est absent | `dotnet tool install --global Microsoft.dotnet-interactive`, puis `dotnet interactive jupyter install`. |
| DEAP ou PyGAD ne s'importent pas | Installer `deap` ou `pygad` dans l'environnement du kernel ; un conflit de NumPy se règle par la mise à jour conjointe. MEALPy (Search-11) tire beaucoup de dépendances : un environnement dédié évite les conflits. |
| CP-SAT est lent | Borner le temps (`max_time_in_seconds`), préférer les contraintes globales aux contraintes binaires équivalentes, laisser plusieurs workers (`num_workers`) ; sur un problème NP-difficile sous limite de temps, la recherche à grand voisinage (LNS) est décrite dans le [CP-SAT Primer](https://d-krupke.github.io/cpsat-primer/). |
| MiniZinc introuvable | Installer l'IDE depuis [minizinc.org](https://www.minizinc.org/software.html), puis `pip install minizinc`. |

## Concepts clés

| Concept | Description |
|---------|-------------|
| **Espace d'états** | Formalisation `(S, s₀, A, T, G)` d'un problème de recherche |
| **BFS/DFS/A\*** | Algorithmes de recherche non informée et informée |
| **Heuristique** | Fonction `h(n)` estimant le coût restant (`f = g + h` pour A\*) |
| **Recherche locale** | Hill Climbing, Simulated Annealing, Tabu Search |
| **Recherche adversariale** | Minimax, élagage alpha-bêta, approfondissement itératif |
| **MCTS** | Monte Carlo Tree Search : sélection, expansion, simulation, rétropropagation |
| **Métaheuristiques** | PSO, ABC, recuit simulé, Bare-Bones PSO : optimisation sans dérivées |
| **CSP** | Constraint Satisfaction Problem : `(X, D, C)` |
| **Backtracking** | Exploration systématique avec retour arrière |
| **MRV/LCV** | Heuristiques de choix de variable et de valeur |
| **Arc Consistency** | Réduction des domaines par propagation (AC-3) |
| **Algorithme génétique** | Évolution de population : sélection, croisement, mutation |
| **Dancing Links (DLX)** | Algorithme X avec listes doublement liées, pour la couverture exacte |
| **Programmation linéaire** | Optimisation linéaire sous contraintes (PuLP, simplexe) |
| **Automates symboliques** | Prédicats Z3 pour des alphabets infinis |
| **OR-Tools CP-SAT** | Solveur de programmation par contraintes de Google |

## Ressources

### Livres de référence

- [AIMA — Russell & Norvig (4e éd.)](http://aima.cs.berkeley.edu/) — chapitres 3 à 6.
- [Convex Optimization — Boyd & Vandenberghe (Cambridge UP, 2004)](https://web.stanford.edu/~boyd/cvxbook/) — cadre unificateur LP/QP/SOCP/SDP ; la programmation linéaire de la partie 1 en est le cas linéaire. Archive : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Search\2004 - Convex Optimisation.pdf`.
- [Heuristic Search: Theory and Applications — Edelkamp & Schrödl (Morgan Kaufmann, 2012)](https://www.elsevier.com/books/heuristic-search-theory-and-applications/edelkamp/978-0-12-372512-7) — le partage de coûts (*cost partitioning*) qui sous-tend les bases de motifs additives. Ancre page mesurée sur l'index du PDF archivé : *action cost partitioning* et *pattern database partitioning*, p. 312 (exemplaire tronqué : seule l'index est lisible ; chapitre 8 *Combining Heuristic Functions* cohérent avec la table des matières de l'édition, à confirmer sur un exemplaire complet).
- [Constraint Processing — Rina Dechter (Morgan Kaufmann, 2003)](https://shop.elsevier.com/books/constraint-processing/dechter/978-1-55860-890-0).
- [Handbook of Constraint Programming (Rossi, van Beek, Walsh, 2006, Elsevier)](https://www.elsevier.com/books/handbook-of-constraint-programming/) — ouvrage d'ancrage de la partie 2 : ch. 1 *Introduction* p. 3, ch. 4 *Backtracking Search* p. 83, ch. 7 *Global Constraints* p. 205, ch. 9 *Soft Constraints* p. 279, ch. 15 *Operations Research Methods in Constraint Programming* p. 525, ch. 19 *Temporal CSPs* (Koubarakis) p. 663. Gisement : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Constraint Programming\2006 - Handbook of Constraint Programming.pdf`.
- [The CP-SAT Primer (Krupke & Schmitt, 2023, CC-BY)](https://d-krupke.github.io/cpsat-primer/) — fonctionnement interne de CP-SAT : préréduction, recherche à grand voisinage, solutions amorces, portfolio de workers.

### Bibliothèques

- [Google OR-Tools](https://developers.google.com/optimization) — solveur CP-SAT.
- [python-constraint](https://pypi.org/project/python-constraint/) — CSP basique.
- [Z3 Theorem Prover](https://github.com/Z3Prover/z3) — solveur SMT.
- [DEAP](https://deap.readthedocs.io/) — framework d'algorithmes évolutionnaires.
- [PyGAD](https://pygad.readthedocs.io/) — algorithmes génétiques simplifiés.
- [MEALPy](https://github.com/thieu1995/mealpy) — bibliothèque de métaheuristiques.
- [PuLP](https://github.com/coin-or/pulp) — programmation linéaire.
- [automata-lib](https://pypi.org/project/automata-lib/) — automates finis.
- [MiniZinc](https://www.minizinc.org/) — modélisation déclarative.
- [GeneticSharp](https://github.com/giacomelli/GeneticSharp) — algorithmes génétiques en C#.
- [MetaGeneticSharp](https://github.com/jsboige/MetaGeneticSharp) — couche de métaheuristiques composables au-dessus de GeneticSharp (sous-module `MetaGeneticSharp/`).
- [OpenSpiel](https://github.com/deepmind/open_spiel) — framework de jeux et d'apprentissage par renforcement.

### Projets étudiants sources

Les applications sont adaptées de projets étudiants ; les références spécifiques sont indiquées dans chaque carnet d'application.

## Le fil rouge

La recherche en IA propose un changement de regard sur la résolution de problèmes : ne plus demander « quel algorithme appliquer ? » mais **« comment réduire l'espace des possibilités jusqu'à ce que la solution devienne inévitable ? »**. La série donne le formalisme (espaces d'états, modèle `(X, D, C)`), les algorithmes (de BFS à MCTS, du backtracking à CP-SAT) et l'intuition des compromis — garantie contre performance, exploration contre réduction, optimalité contre approximation. Aucune stratégie ne domine partout : c'est précisément ce pluralisme qui fait la richesse, et la difficulté, du domaine.

## Licence

Voir la licence du dépôt principal.
