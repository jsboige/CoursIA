# Planification automatique — décider quoi faire

[← Lean](../Lean/README.md) | [↑ SymbolicAI](../README.md) | [SmartContracts →](../SmartContracts/README.md)

<!-- CATALOG-STATUS
series: SymbolicAI-Planners
pedagogical_count: 31
breakdown: Planners=31
maturity: BETA=31
-->

La planification automatique répond à une question différente de celle de l'apprentissage : non pas « que prédire ? » mais « **que faire ?** ». À partir d'un modèle du monde — un état initial, des actions avec leurs préconditions et leurs effets, un but — un planificateur cherche une suite d'actions qui mène au but. C'est une technologie éprouvée : elle pilote des robots, ordonnance la logistique et a dirigé des engins spatiaux autonomes.

La série part du modèle STRIPS et du langage PDDL, puis descend l'arc des paradigmes : recherche heuristique avec Fast Downward, contraintes avec CP-SAT, temps avec PDDL 2.1, hiérarchie avec les réseaux de tâches, et enfin la frontière neuro-symbolique, où un modèle de langage ou une politique apprise remplacent la règle écrite à la main. En chemin, elle prouve en Lean ce que la théorie des heuristiques affirme — la relaxation sans delete ne surestime jamais le coût réel — et consomme ce théorème pour mesurer ce que l'ajout d'une primitive rend atteignable.

**À qui elle s'adresse.** Un lecteur qui sait programmer — Python, ou C# pour les jumeaux, Rust pour le jumeau du palier 5c — et qui n'a jamais fait de planification. Les carnets introduisent le vocabulaire depuis zéro ; le carnet de mise en route installe l'environnement avant le premier concept.

## Ce que la série montre — les idées fortes

Les quatre parties racontent une même histoire, et chacune de ses étapes repose sur une sortie que l'on peut relancer. Les README des parties détaillent les mesures ; voici le fil qui les relie.

1. **Modéliser, c'est déjà la moitié du travail.** Dans la partie 1, une triple boucle génère les opérateurs du monde des blocs, une hiérarchie de types interdit à un camion de voler avant toute recherche, et un nouveau domaine — la livraison `pick → move → drop` — n'est qu'un texte PDDL dès qu'un moteur de production est branché. Le modèle décide de ce que la recherche aura à explorer.
2. **Une heuristique achète de l'effort, pas un meilleur plan.** Sur un même problème, cinq heuristiques rendent le même plan optimal de coût 4 en évaluant de 21 à 10 nœuds (partie 2) ; sur une tour de quatre blocs, quatre recherches A* trouvent le même plan de 6 actions en évaluant de 22 à 121 états (carnet 13). Et ce gain ne se voit qu'au-delà d'une certaine taille : sur une grille 3×3, toutes les variantes se valent, le point de bascule apparaît sur le 5×5.
3. **Le *satisficing* est gratuit jusqu'au moment où il coûte.** Sur la tour de trois blocs, la recherche gloutonne rend le coût optimal ; sur Logistics agrandi, elle rend 7 actions contre 6, puis 11 contre 9, en développant moins de nœuds. Le choix entre plan rapide et plan optimal se mesure.
4. **Un échec de recherche n'est pas une preuve d'impossibilité.** La relaxation sans *delete* en fournit une : un point fixe statique prouve qu'un but est inatteignable là où la recherche se contente de s'arrêter (partie 1), le palier 5b prouve en Lean que cette relaxation ne surestime jamais le coût réel, et le palier 5c mesure que la meilleure heuristique épuise le même espace qu'une recherche aveugle quand le but est inatteignable.
5. **Changer de représentation, c'est changer de solveur.** Contraintes, temps continu, tâches hiérarchiques : la partie 3 contourne l'explosion combinatoire en reformulant le problème, et rencontre au passage des plans **non uniques**, que le moteur HTN `aries` rend dans des ordres différents sur la même instance.
6. **Ce qui s'apprend doit se vérifier.** Dans la partie 4, le domaine PDDL écrit par un LLM passe une validation avant d'être cru, une politique apprise résout 60 % d'instances inédites là où le BFS exact en résout 100 %, et le LLM s'avère surtout utile pour **réduire** l'espace qu'un moteur déterministe explore ensuite.

**Les jumeaux portent la même histoire dans un autre langage.** Chaque jumeau C# se lit en deux tranches : d'abord le mécanisme écrit à la main en C# pur, sans dépendance, puis le même problème confié à un moteur de production (Fast Downward, OR-Tools, `aries`). Le palier 5c a en plus un jumeau Rust, écrit avec la seule bibliothèque standard. Plusieurs **exemples guidés** proviennent de rendus de TP convertis en exemples, crédités dans le carnet et suivis d'un exercice de remplacement : le monde des blocs et l'anomalie de Sussman, A* avec l'heuristique « buts manquants », la preuve statique d'infaisabilité, le domaine Robot-Cuisine, Logistics étendu d'une action `fly`, l'emploi du temps sous CP-SAT.

## Objectifs d'apprentissage

1. **Techniques** : modéliser un domaine et un problème en PDDL ; employer Fast Downward, OR-Tools et `unified-planning` pour calculer et vérifier un plan.
2. **Méthodologiques** : comparer les heuristiques h_add, h_max, h_FF et LM-cut en distinguant admissibilité, coût du plan et effort de recherche.
3. **Applicatifs** : étendre un modèle classique à l'ordonnancement temporel, à la décomposition hiérarchique et aux approches neuro-symboliques, puis en examiner les limites.

## Aperçu en images — découverte

Les figures ci-dessous sont extraites des sorties réelles des carnets, une par concept. Leur provenance exacte — cellule, sortie, poids, texte alternatif — est tenue dans [`assets/readme/MANIFEST.md`](assets/readme/MANIFEST.md).

<p align="center"><a href="01-Foundation/Planners-03-State-Space-Python.ipynb"><img src="assets/readme/planners3-statespace.png" width="540" alt="Espace d'états : explosion combinatoire de la recherche aveugle dans un graphe d'états PDDL, motivant le recours aux heuristiques."></a></p>

<p align="center"><a href="01-Foundation/Planners-03-State-Space-Python.ipynb"><img src="assets/readme/planners3-searchtree.png" width="540" alt="Comparaison sur terrain pondéré : BFS traverse le marais en 10 pas pour un coût de 55 ; A* le contourne en 16 pas pour un coût de 16."></a></p>

<p align="center"><a href="02-Classical/Planners-05-Heuristics-Python.ipynb"><img src="assets/readme/planners5-heuristics.png" width="540" alt="Heuristiques de recherche : comparaison de A* et de ses variantes guidant l'exploration vers le but."></a></p>

<p align="center"><a href="03-Advanced/Planners-07-OR-Tools-Python.ipynb"><img src="assets/readme/planners7-ortools.png" width="540" alt="OR-Tools CP-SAT : diagramme de Gantt d'un ordonnancement job-shop produit par le solveur."></a></p>

<p align="center"><a href="03-Advanced/Planners-08-Temporal-Python.ipynb"><img src="assets/readme/planners8-temporal.png" width="560" alt="Planification temporelle : chronologie d'actions avec durées et contraintes de scheduling sur un réseau temporel."></a></p>

## Comment lire ce README — découverte

Le parcours suit le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) : les numéros nus donnent la progression, les lettres approfondissent un palier.

- **Vous découvrez** : suivez la table du parcours principal, de haut en bas. Les jumeaux Python et C# d'un même numéro partagent une ligne ; le palier 5c a en plus un jumeau Rust, sur sa ligne de la table des approfondissements.
- **Vous creusez un palier** : ouvrez l'approfondissement correspondant — 5b et 5c autour de 05, 10b autour de 10. Chacun dit ce qu'il ajoute et le prérequis qu'il suppose en plus.
- **Vous cherchez la recherche en cours** : « Pour aller plus loin » porte les formalisations Lean, les mesures qui restent ouvertes et les ponts avec les autres séries.

### Comment un plan devient-il une suite d’actions réalisables ?

Décrivez deux blocs posés sur une table et demandez que l’un soit posé sur l’autre. Avant d’ajouter un planificateur, écrivez ce qui doit être vrai pour prendre le premier bloc, ce que l’action rend vrai et ce qu’elle fait cesser d’être vrai. Une main occupée ne peut plus saisir un deuxième objet. Oublier cet effet autorise des plans très courts que personne ne pourra rejouer.

Dans [la description PDDL](01-Foundation/Planners-02-PDDL-Basics-Rust.ipynb), distinguez les actions réutilisables du domaine et les objets propres à l’instance. Le [moteur de recherche](01-Foundation/Planners-03-State-Space-Python.ipynb) rend ensuite visibles les états ouverts, les coûts et les visites déjà enregistrées. Pour préparer [les heuristiques](02-Classical/Planners-05-Heuristics-Python.ipynb), résolvez une version plus facile du problème en relâchant certaines conditions. [Le compagnon Lean](02-Classical/Planners-05b-Lean-Relaxation-Lean.ipynb) précise ce qui justifie la comparaison des coûts.

Le modèle de plan change encore avec le temps et la hiérarchie. Dans [la planification temporelle](03-Advanced/Planners-08-Temporal-Python.ipynb), deux actions dont les effets finaux sont compatibles peuvent se disputer la même ressource pendant leur exécution. Dans les [réseaux hiérarchiques de tâches](03-Advanced/Planners-09-HTN-Python.ipynb), il faut aussi justifier comment la mission a été décomposée.

## Parcours principal — lecture guidée et prérequis

Chaque numéro introduit un concept et ne suppose que ce qui le précède ; lu de haut en bas, il donne le parcours complet de la série. Un jumeau C# se lit seul : sa première tranche est écrite en C# pur, sans service ni Python.

Les durées ci-dessous sont les estimations pédagogiques de l'ancien parcours, par carnet et par langage : elles ne mesurent ni l'installation ni un temps d'exécution. Choisir un jumeau n'impose pas de lire les deux.

| # | Kernel et durée indicative | Notebook | Contenu | Public et prérequis | Pour approfondir |
|---|---|---|---|---|---|
| 00 | Python — 20 min | [Planners-00-Setup](00-Environment/Planners-00-Setup-Python.ipynb) | Vérifier l'environnement avant tout : `unified-planning`, OR-Tools, disponibilité de Fast Downward par le service ou par le plugin local, puis un premier domaine PDDL exécuté | Aucun prérequis de planification ; Python 3.9+ | À exécuter une fois, puis ouvrir 01 |
| 01 | Python / .NET (C#) — 30 min | [Planners-01-Introduction-Python](01-Foundation/Planners-01-Introduction-Python.ipynb) · [C#](01-Foundation/Planners-01-Introduction-CSharp.ipynb) | Le triptyque État-Action-But, les hypothèses de STRIPS — statique, déterministe, observable, discret, instantané — et la taxonomie des paradigmes. Le jumeau C# refait l'introduction en C# pur, puis branche un moteur de production ; ses trois exemples guidés traitent le monde des blocs et l'anomalie de Sussman, A* avec une heuristique admissible passée en paramètre, et la preuve statique d'infaisabilité | Aucun | 02 |
| 02 | Python / .NET (C#) — 40 min | [Planners-02-PDDL-Basics-Python](01-Foundation/Planners-02-PDDL-Basics-Python.ipynb) · [C#](01-Foundation/Planners-02-PDDL-Basics-CSharp.ipynb) | Syntaxe PDDL : domaines, problèmes, types, prédicats, actions, préconditions, effets. Le jumeau C# implémente un STRIPS complet — modèle typé, grounding, BFS forward — sur Logistics et Gripper, puis modélise en exemples guidés Robot-Entrepôt, Robot-Cuisine et Logistics étendu d'une action `fly` | Après 01 ; logique propositionnelle | 03 |
| 03 | Python / .NET (C#) — 35 min | [Planners-03-State-Space-Python](01-Foundation/Planners-03-State-Space-Python.ipynb) · [C#](01-Foundation/Planners-03-State-Space-CSharp.ipynb) | Représenter l'espace d'états et mesurer son explosion combinatoire en $O(2^n)$ : pourquoi la recherche aveugle ne suffit pas. Le jumeau C# oppose BFS, DFS, Greedy et A* sur un terrain uniforme puis pondéré, avec QuikGraph puis Fast Downward. Le carnet Python situe sur quatre grilles le régime où la qualité de l'heuristique commence à compter, puis montre sur un terrain pondéré que BFS, qui minimise le nombre de pas, n'est plus optimal en coût | Après 02 ; graphes et parcours | [Partie 2](02-Classical/README.md) : les heuristiques |
| 04 | Python / .NET (C#) — 45 min | [Planners-04-Fast-Downward-Python](02-Classical/Planners-04-Fast-Downward-Python.ipynb) · [C#](02-Classical/Planners-04-Fast-Downward-CSharp.ipynb) | L'architecture en trois étages de Fast Downward — traduction PDDL vers SAS+, prétraitement, recherche — et A*, GBFS, EHC sur Blocks World et Logistics. Le jumeau C# écrit un planificateur SAS+ complet (prevail/pre/eff, h^max et h^FF par RPG) sur Ferry et Logistics. Le carnet Python mesure l'écart entre plan *satisficing* et plan optimal sur deux instances Logistics dimensionnées pour le faire apparaître, déroule un exemple guidé Ferry, et fait résoudre le même problème par `pyperplan` et Fast Downward sous `unified-planning`, qui rendent tous deux un plan de 4 actions | Après 03 ; A* | 05 |
| 05 | Python / .NET (C#) — 40 min | [Planners-05-Heuristics-Python](02-Classical/Planners-05-Heuristics-Python.ipynb) · [C#](02-Classical/Planners-05-Heuristics-CSharp.ipynb) | Classification admissible ou non — h^add, h^max, h^FF, LM-cut — et comparaison expérimentale du nombre de nœuds expansés. Le jumeau C# dérive ces heuristiques et les landmarks, démontre la non-admissibilité de h^add et valide h\* = 4 sur Blocks World ; chaque leçon s'y termine par la mesure imprimée qui la fonde | Après 04 ; notion d'optimalité | [Paliers 5b et 5c](#autour-de-05--prouver-ladmissibilité-mesurer-une-primitive) |
| 06 | Python — 50 min / .NET (C#) — 45 min | [Planners-06-Domains-Python](02-Classical/Planners-06-Domains-Python.ipynb) · [C#](02-Classical/Planners-06-Domains-CSharp.ipynb) | Les domaines standards de l'IPC — Blocks World, Logistics, Gripper, Ferry, Hanoï — par complexité croissante. Le jumeau C# modélise atomes, actions et états, avec un BFS forward et anti-cycle. Le carnet Python résout Gripper de bout en bout en exemple guidé (3 balles, 2 pinces, 11 actions) | Après 05 | [Partie 3](03-Advanced/README.md) : changer de paradigme |
| 07 | Python / .NET (C#) — 45 min | [Planners-07-OR-Tools-Python](03-Advanced/Planners-07-OR-Tools-Python.ipynb) · [C#](03-Advanced/Planners-07-OR-Tools-CSharp.ipynb) | Programmation par contraintes avec CP-SAT : all-different, cumulative, table, ordonnancement, optimisation multi-objectif. Le jumeau C# écrit d'abord un solveur CP à propagation et backtracking sur un job-shop 3×3, puis le résout par OR-Tools. Le carnet Python ajoute la tournée de véhicules, l'encodage de la planification en contraintes, les N-Reines et un emploi du temps en exemple guidé, que le premier exercice étend avec des indisponibilités | Après 03 ; goût pour les contraintes | 08 |
| 08 | Python / .NET (C#) — 40 min | [Planners-08-Temporal-Python](03-Advanced/Planners-08-Temporal-Python.ipynb) · [C#](03-Advanced/Planners-08-Temporal-CSharp.ipynb) | PDDL 2.1 : actions duratives, parallélisme, contraintes temporelles simples et denses, ordonnancement. Le jumeau C# construit l'algèbre d'Allen, un réseau temporel simple et un RCPSP allégé, puis résout le RCPSP par CP-SAT | Après 07, ou 06 avec PDDL | 09 |
| 09 | Python — 45 min / .NET (C#) — 40 min | [Planners-09-HTN-Python](03-Advanced/Planners-09-HTN-Python.ipynb) · [C#](03-Advanced/Planners-09-HTN-CSharp.ipynb) | Planification hiérarchique : tâches primitives et abstraites, méthodes de décomposition, HDDL, solveur inspiré de SHOP2. Le jumeau C# réécrit SHOP2, puis attaque le même problème par `unified-planning` et `aries` par pont .NET vers CPython : `aries` rend un plan de 7 actions, non unique parce que le réseau de tâches laisse libre l'ordre des deux livraisons | Après 06 ; récursivité | [Partie 4](04-NeuroSymbolic/README.md) |
| 10 | Python — 50 min | [Planners-10-LLM-Planning](04-NeuroSymbolic/Planners-10-LLM-Planning-Python.ipynb) | Le LLM comme planificateur direct : état, actions et prompt ; chaîne de raisonnement ; arbre de pensée, qui retient un plan sur les branches explorées ; traduction du langage naturel vers PDDL et validation du domaine généré ; réparation de plan ; le LLM employé comme heuristique plutôt que comme solveur | Une clé d'API de modèle de langage | [Palier 10b](#autour-de-10--le-llm-réducteur-despace) |
| 11 | Python / .NET (C#) — 40 min | [Planners-11-Unified-Planning](04-NeuroSymbolic/Planners-11-Unified-Planning-Python.ipynb) · [C#](04-NeuroSymbolic/Planners-11-Unified-Planning-CSharp.ipynb) | Un problème décrit une fois, résolu par plusieurs moteurs : sur le même modèle, `pyperplan` et `fast-downward` rendent le même plan à des vitesses différentes. Actions duratives, fluents numériques et coûts — version optimisante contre version satisfaisante —, export et import PDDL. Le jumeau C# pilote la même bibliothèque Python depuis .NET et rejoue le labyrinthe, le graphe de livraison et l'exemple numérique, sur lequel Fast Downward rend `INTERNAL_ERROR` | Après 04 ; `unified-planning` avec au moins deux moteurs | [Partie 3](03-Advanced/README.md) : les paradigmes que ces moteurs implémentent |
| 12 | Python — 45 min | [Planners-12-LOOP](04-NeuroSymbolic/Planners-12-LOOP-Python.ipynb) | *Learning to Plan* : encoder un état PDDL, réseaux de politique et de valeur, boucle d'entraînement, puis un banc jouet mesuré à l'exécution — l'imitation apprise couvre 60,0 % de 15 instances inédites, contre 33,3 % pour une politique aléatoire et 100 % pour le BFS exact. Encodage par graphe (GNN) et fonctions de noyau (KRCL) en complément | Après 05 ; PyTorch et notions de réseau de neurones | [Partie 2](02-Classical/README.md) : les heuristiques que l'on cherche ici à apprendre |
| 13 | Python / .NET (C#) — 40 min | [Planners-13-Mesure-Qualite-Plans](03-Advanced/Planners-13-Mesure-Qualite-Plans-Python.ipynb) · [C#](03-Advanced/Planners-13-Mesure-Qualite-Plans-CSharp.ipynb) | Mesurer ce que la qualité d'un plan doit à son heuristique : sur une tour de quatre blocs, cinq configurations de Fast Downward : quatre recherches A* trouvent le plan optimal de six actions en évaluant de 22 à 121 états selon l'heuristique, et une recherche gloutonne s'en écarte, et un BFS naïf en Python sert de contrepoint. Le jumeau C# appelle le même Fast Downward, par le pilote du paquet `up-fast-downward` ou par le service, et réécrit la recherche naïve en C# | Après 04 et 05 | [Partie 2](02-Classical/README.md) : la théorie des heuristiques |

### Repères PDDL et planification hiérarchique

PDDL sépare le **domaine** (`domain.pddl`), qui décrit les types, prédicats et actions avec leurs préconditions et effets, du **problème** (`problem.pddl`), qui instancie les objets, l'état initial et le but. Pour Blocks World, le domaine définit par exemple prendre et empiler un bloc ; le problème nomme les blocs et demande une tour donnée. Les exemples complets et leur résolution se trouvent dans [Planners-02 — PDDL](01-Foundation/Planners-02-PDDL-Basics-Python.ipynb), avec un [jumeau C#](01-Foundation/Planners-02-PDDL-Basics-CSharp.ipynb).

En **HTN**, une tâche primitive est une action exécutable ; une tâche abstraite se décompose au moyen d'une méthode, avec ses préconditions et ses sous-tâches. HDDL permet de décrire cette hiérarchie. Le schéma de SHOP2 traite la première tâche : appliquer une primitive si ses préconditions sont satisfaites, ou remplacer une tâche abstraite par les sous-tâches d'une méthode applicable ; en cas d'échec, revenir en arrière et essayer une autre méthode. [Planners-09 — HTN](03-Advanced/Planners-09-HTN-Python.ipynb) et son [jumeau C#](03-Advanced/Planners-09-HTN-CSharp.ipynb) développent ces exemples et distinguent le solveur pédagogique du moteur `aries`.

## Approfondissements — Recherche

Chaque palier lettré ajoute une dimension à son numéro porteur et suppose un prérequis de plus que le parcours principal. Les jumeaux C# et Rust ne sont pas des approfondissements : ce sont les mêmes numéros dans un autre langage, et ils figurent sur la ligne de leur numéro.

### Autour de 05 — prouver l'admissibilité, mesurer une primitive

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus |
|---|---|---|---|
| 5b | [Planners-05b-Lean-Relaxation-Lean](02-Classical/Planners-05b-Lean-Relaxation-Lean.ipynb) | Companion natif à noyau Lean 4 : la preuve sans `sorry` de $h^{+} \leq h^{*}$ dans le lake `planning_lean`, vérifiée par `#check` et `#print axioms` dans le noyau, avec les lemmes de monotonie sur un domaine jouet exécutable | Noyau Lean 4 sous WSL, et le lake construit |
| 5c | [Planners-05c-Differentiel-Atteignabilite-Python](02-Classical/Planners-05c-Differentiel-Atteignabilite-Python.ipynb) · [C#](02-Classical/Planners-05c-Differentiel-Atteignabilite-CSharp.ipynb) · [Rust](02-Classical/Planners-05c-Differentiel-Atteignabilite-Rust.ipynb) | Différentiel d'atteignabilité : un protocole en quatre pas — inatteignabilité prouvée par énumération exhaustive, contrôle d'effort, primitive nommée et payante, delta mesuré — qui consomme les théorèmes du lake, dont la chaîne $h_{max} \leq h^{+} \leq h^{*}$. Les jumeaux C# et Rust réécrivent le même moteur STRIPS minimal et déterministe, citent le lake sans l'exécuter et retrouvent les mêmes verdicts d'atteignabilité | Python standard, sans Docker ; pour les jumeaux, .NET Interactive ou le noyau Rust |

### Autour de 10 — le LLM réducteur d'espace

[Planners-10b-LLM-Space-Reducer](04-NeuroSymbolic/Planners-10b-LLM-Space-Reducer-Python.ipynb) prend le contrepied du numéro 10 : le modèle de langage n'y résout rien, il **réduit** l'espace que le solveur déterministe explorera. Sur un mini-langage de huit primitives typées agissant sur des grilles, l'espace des programmes de profondeur au plus quatre se compte en centaines de millions ; trois bras sont mesurés sur les mêmes tâches — recherche exhaustive bornée, LLM direct, LLM réducteur. Le réducteur désigne les primitives à essayer et ramène l'espace de plusieurs ordres de grandeur, avant que le même moteur déterministe n'y trouve les solutions. La correction reste au solveur : c'est la division du travail que la mesure rend visible.

## Sous-séries — découverte

La série est découpée en quatre parties, chacune dans son dossier et chacune avec son propre README au même format que celui-ci. Le parcours principal ci-dessus les traverse dans l'ordre : 01 ouvre la partie 1, 04 la partie 2, 07 la partie 3, 10 la partie 4.

| Dossier | Ce qu'on y apprend | Entrée | README |
|---|---|---|---|
| [00-Environment](00-Environment/) | L'installation et la vérification de l'environnement | [Planners-00-Setup](00-Environment/Planners-00-Setup-Python.ipynb) | — (un seul carnet) |
| [01-Foundation](01-Foundation/) | Le vocabulaire formel : État-Action-But, STRIPS, PDDL, espace d'états | [Planners-01-Introduction](01-Foundation/Planners-01-Introduction-Python.ipynb) | [README](01-Foundation/README.md) |
| [02-Classical](02-Classical/) | Résoudre : Fast Downward et la théorie des heuristiques | [Planners-04-Fast-Downward](02-Classical/Planners-04-Fast-Downward-Python.ipynb) | [README](02-Classical/README.md) |
| [03-Advanced](03-Advanced/) | Contourner l'explosion : contraintes, temps, hiérarchie | [Planners-07-OR-Tools](03-Advanced/Planners-07-OR-Tools-Python.ipynb) | [README](03-Advanced/README.md) |
| [04-NeuroSymbolic](04-NeuroSymbolic/) | Apprendre à chercher : modèle de langage, interface unifiée, *Learning to Plan* | [Planners-10-LLM-Planning](04-NeuroSymbolic/Planners-10-LLM-Planning-Python.ipynb) | [README](04-NeuroSymbolic/README.md) |

### Le générateur et le juge du plan

Faites proposer des actions par [un modèle de langage](04-NeuroSymbolic/Planners-10-LLM-Planning-Python.ipynb), par [des moteurs qui partagent la description](04-NeuroSymbolic/Planners-11-Unified-Planning-Python.ipynb) ou par [une politique apprise](04-NeuroSymbolic/Planners-12-LOOP-Python.ipynb). Rejouez dans tous les cas les actions dans le même état initial. Consignez la première précondition manquante, le but encore faux ou le coût final si le plan réussit. La [mesure de qualité](03-Advanced/Planners-13-Mesure-Qualite-Plans-Python.ipynb) ne devient interprétable qu’une fois ces conventions partagées. Un plan plus long peut utiliser moins de ressources et deux séquences distinctes peuvent avoir exactement le même coût.

## Installation — pratique, tous niveaux

Ouvrir les carnets depuis un clone du dépôt : ils lisent `fast_downward_backend.py` et `requirements.txt` du dossier de la série.

- **Python 3.9+** : `pip install -r requirements.txt` installe `unified-planning`, `up-fast-downward`, `up-pyperplan`, `up-aries`, OR-Tools, NetworkX, Matplotlib, NumPy et PyTorch.
- **Fast Downward** : le paquet `up-fast-downward` embarque un moteur compilé, sans Docker. Le conteneur `jsboige/coursia-fast-downward` sur le port 8200 reste une option, et les carnets le préfèrent quand il répond. Le module `fast_downward_backend.py` choisit entre service et plugin, et sa première ligne de sortie nomme le moteur retenu.
- **Vérification** : `python -c "import unified_planning, up_fast_downward; from ortools.sat.python import cp_model; print('OK')"`.
- **Modèle de langage** : les carnets 10 et 10b interrogent un service externe et demandent une clé d'API dans l'environnement. Sans clé, les cellules d'appel échouent proprement : la lecture du raisonnement reste possible, l'exécution des appels non.
- **Lean** : le palier 5b demande un noyau Lean 4 sous WSL et le lake [`planning_lean`](planning_lean/README.md) construit avec sa toolchain.
- **.NET 9 Interactive** (jumeaux C#) : les tranches from-scratch s'exécutent seules ; les tranches moteur tirent des paquets NuGet — `QuikGraph` pour le jumeau 3, `Google.OrTools` pour 7 et 8, `pythonnet` pour 9 et 11, qui demandent en plus un Python avec `unified-planning` (et `up-aries` pour 9, `up-pyperplan` et `up-fast-downward` pour 11). Le jumeau 13 lit `FastDownwardBackend.cs` et appelle Fast Downward par le pilote de `up-fast-downward` ou par le service du port 8200 ; le jumeau 5c n'a besoin que de la bibliothèque standard.
- **Rust** (jumeau 5c) : le noyau evcxr, installé comme le décrit [la référence des noyaux](../../../docs/reference/kernels-runtime.md#rust-notebooks-rust-via-evcxr) ; le carnet n'emploie que la bibliothèque standard.

## FAQ — installation et diagnostic

### Fast Downward ne répond pas sur le port 8200 : Docker est-il obligatoire ?

Non : `pip install -r requirements.txt` installe aussi `up-fast-downward`. La première ligne du backend indique le moteur retenu. Si vous souhaitez utiliser le conteneur, vérifiez sa présence avec `docker ps` et son état avec `curl http://localhost:8200/health`. En cas de changement de port, adaptez également l'URL du backend Python ou C#.

### Pourquoi `unified-planning` ne parvient-il pas à lancer Fast Downward ?

Vérifiez l'installation de `up-fast-downward` dans l'environnement du noyau. Un statut `INTERNAL_ERROR` peut aussi provenir du modèle : chaque fluent utilisé doit être déclaré avec `problem.add_fluent(...)`. Consultez les messages de `result.log_messages` pour distinguer une erreur de traduction PDDL d'un moteur absent ; le [carnet 04](02-Classical/Planners-04-Fast-Downward-Python.ipynb) détaille cette interface.

### Comment diagnostiquer une erreur de syntaxe ou de type PDDL ?

Contrôlez les paramètres de l'action, les déclarations de types et les noms de prédicats dans le domaine et le problème. Pour `unsupported requirement`, choisissez un moteur prenant en charge les constructions utilisées plutôt que de supprimer une exigence dont le modèle dépend. Les exemples du [carnet 02](01-Foundation/Planners-02-PDDL-Basics-Python.ipynb) séparent ces éléments.

### Pourquoi CP-SAT annonce-t-il `INFEASIBLE` ?

Recherchez des contraintes contradictoires, un domaine de variable vide ou une capacité cumulée inférieure aux demandes. Vérifiez d'abord la validité du modèle et activez le journal de recherche avec `solver.parameters.log_search_progress = True`. Réduisez ensuite l'instance pour isoler les contraintes en cause, sans confondre l'absence de solution avec une limite de temps.

### Que faire si la recherche devient trop longue ?

Fixez un budget au moteur utilisé, réduisez le nombre d'objets pour tester la modélisation, puis comparez les heuristiques. Une recherche gloutonne telle que `eager_greedy([ff()])` peut privilégier la rapidité, mais ne garantit pas le coût minimal ; le [carnet 13](03-Advanced/Planners-13-Mesure-Qualite-Plans-Python.ipynb) mesure ce compromis.

### Que vérifier si Docker ne démarre pas sous Windows ?

Vérifiez que Docker Desktop est lancé et que le terminal atteint son daemon. Une erreur de permission demande un diagnostic de configuration, pas une élévation systématique du terminal. Le plugin local `up-fast-downward` permet aussi d'utiliser le vrai moteur sans Docker ; le [carnet de mise en route](00-Environment/Planners-00-Setup-Python.ipynb) vérifie l'environnement.

## Pour aller plus loin — recherche

### Formalisations Lean

Le lake [`planning_lean`](planning_lean/README.md) formalise l'admissibilité de la relaxation sans-delete : le coût du plan relaxé optimal ne dépasse jamais celui du plan réel optimal (`relaxed_plan_admissible`), avec un témoin associé (`relaxed_plan_witness`). Les paliers 5b et 5c le consomment en partie 2. Modules, pins et mesure des `sorry` vivent dans [`LEAN_INVENTORY.md`](LEAN_INVENTORY.md), qui n'est pas recopié ici.

### Ce que la mesure déplace

Le carnet 13 mesure ce qu'une heuristique achète à plan égal ; le palier 10b mesure ce qu'une réduction apprise apporte à un moteur déterministe, et à quel prix d'espace ; le carnet 12 mesure une couverture apprise contre un BFS exact sur des instances inédites. Ces trois-là laissent ouvertes les questions que la série rend manipulables : à quelle condition un modèle de langage est-il un planificateur plutôt qu'un générateur de texte plausible, que mesure exactement une couverture apprise face à un solveur complet, et où placer la frontière entre ce que l'on apprend et ce que l'on vérifie.

Une version antérieure du carnet 4 est conservée dans [`_archive/`](_archive/Fast-Downward-Legacy.ipynb), hors parcours.

### Ponts avec les autres séries

| Série | Ce que le pont apporte |
|---|---|
| [Search](../../Search/README.md) | BFS, DFS et A* de Search sont les briques des planificateurs classiques ; le CSP de Search est le même moteur que le CP-SAT du carnet 7 |
| [SMT](../SMT/README.md) | Le job-shop du carnet 7 est aussi résolu par Z3, en Python avec ses jumeaux C# et Rust ([Z3-API 08](../SMT/Z3-API/Z3-08-Ordonnancement-Python.ipynb)) et en C# déclaratif ([Z3-Linq2Z3 11](../SMT/Z3-Linq2Z3/11_Job_Shop_Scheduling.ipynb)) : un même problème, deux familles de solveurs |
| [Lean](../Lean/README.md) | La vérification formelle certifie ce que la planification calcule ; le lake `planning_lean` en est l'application intra-série |
| [SmartContracts](../SmartContracts/README.md) | Les liquidations et l'arbitrage sont des problèmes de planification sous contraintes temporelles et de coût |
| [GameTheory](../../GameTheory/README.md) | A* en planification et minimax en jeux partagent la même structure de graphe d'états ; la recherche adverse s'ajoute à la recherche mono-agent |
| [Tweety](../Tweety/README.md) | Les solveurs SAT et CSP de Tweety résolvent des sous-problèmes que la planification pose |

## Ressources — tous niveaux

### Documentation

- [unified-planning](https://github.com/aiplan4eu/unified-planning) — bibliothèque Python multi-moteurs
- [Fast Downward](https://www.fast-downward.org/) — planificateur de référence
- [PDDL Reference](https://planning.wiki/) — documentation du langage
- [OR-Tools CP-SAT](https://developers.google.com/optimization/cp/cp_sat) — solveur de contraintes
- [IPC Benchmarks](https://github.com/aibasel/downward-benchmarks) — problèmes standards

### Cours et tutoriels

- [AI Planning — University of Edinburgh](https://www.coursera.org/learn/ai-planning)
- [Classical Planning — Stanford](https://www.youtube.com/watch?v=WEDagb6TsK8)

### Publications

| Référence | Couverture |
|---|---|
| Ghallab, Nau et Traverso, *Automated Planning: Theory and Practice* (2004) | Ouvrage de référence de la série |
| Russell et Norvig, *AIMA*, 4e édition, chapitres 10 et 11 | Cadre général de la planification |
| Helmert, « The Fast Downward Planning System » (2006) | Carnets 4 à 6 |
| Hoffmann et Nebel, « The FF Planning System » (2001) | Heuristique h-FF, carnet 5 |
| Richter et Westphal, « LAMA: Planner » (2010) | Landmarks, carnet 5 |
| Fox et Long, « PDDL2.1 » (2003) | Carnet 8 |
| Erol, Hendler et Nau, « HTN Planning: Complexity and Expressivity » (1994) | Carnet 9 |
| Valmeekam et al., « On the Planning Abilities of Large Language Models » (2024) | Carnet 10 |

### Dans le dépôt

- [README de la série](../README.md) — l'arc au-dessus de Planners
- [Inventaire Lean de la série](LEAN_INVENTORY.md) — modules, pins et mesure des `sorry`
- [Principe des vitesses de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) — à la racine du dépôt

---

Voir la licence du dépôt principal. [↑ SymbolicAI](../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md)
