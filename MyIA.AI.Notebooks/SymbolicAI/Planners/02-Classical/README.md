# Partie 2 — Planification classique

[← Fondations](../01-Foundation/README.md) · [↑ Planification](../README.md) · [Contraintes, temps et hiérarchie →](../03-Advanced/README.md)

Cette partie résout des problèmes de planification décrits en PDDL, après leur modélisation dans les fondations. Les carnets présentent Fast Downward, les heuristiques et plusieurs domaines classiques, en Python et en C# ; les approfondissements ajoutent une formalisation Lean et une expérience d'atteignabilité en Python, C# et Rust. Le choix de la recherche et de son heuristique distingue le coût du plan de l'effort nécessaire pour le trouver.

## Deux pinces, trois balles et un trajet de trop

Le robot du [carnet 06](Planners-06-Domains-Python.ipynb) a livré toutes les balles. Pourtant, à la lecture des onze actions du plan, un détail surprend. Il n'a utilisé que sa pince gauche. À quel moment aurait-il fallu lui faire prendre la deuxième balle ?

Chaque balle impose une prise et un dépôt. Ces six gestes sont incompressibles. En prenant deux balles au premier voyage, le robot peut se contenter de deux allers et d'un retour. **Neuf actions suffisent, et on vient d'expliquer pourquoi on ne peut pas faire mieux.** Comment demander à une machine de trouver un tel plan et de justifier son coût quand on ne voit plus aussi facilement ce qui est indispensable ?

## Comment lire ce README — Découverte

Après les [fondations de la planification](../01-Foundation/README.md), vous savez décrire un état, les actions possibles et le but. Suivez les [vitesses de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) en partant de **04** pour observer le moteur, puis de **05** pour reconstruire son raisonnement. Revenez en **06** aux deux pinces. Pour explorer une situation où aucun plan n'existe, rejoignez directement [la traversée en radeau](#une-rivière-sans-pont). Les prérequis sont dans [Installation](#installation), et les prolongements dans [Pour aller plus loin](#pour-aller-plus-loin--niveau-recherche).

### Objectifs d'apprentissage

1. **Configurer** une recherche en séparant la stratégie d'exploration de l'estimation du coût restant.
2. **Justifier** une borne inférieure sur le coût et construire un contre-exemple lorsqu'une estimation le dépasse.
3. **Distinguer** une recherche interrompue, un but inaccessible et une solution dont il reste à établir l'optimalité.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 04 | [Fast Downward en Python](Planners-04-Fast-Downward-Python.ipynb) · [C#](Planners-04-Fast-Downward-CSharp.ipynb) | Suivre la traduction du domaine PDDL en variables à domaines finis, puis modifier la recherche à problème constant. Le C# commence par construire un petit modèle SAS+. | Après l'espace d'états | [Coût de la recherche et coût du plan](#deux-coûts-à-lire-séparément) |
| 05 | [Heuristiques en Python](Planners-05-Heuristics-Python.ipynb) · [C#](Planners-05-Heuristics-CSharp.ipynb) | Estimer le travail restant à partir des préconditions, extraire un plan simplifié et repérer les faits par lesquels toute solution doit passer. | Graphes et logique | [05b et 05c · preuve et expérience](#approfondissements-découverte) |
| 06 | [Domaines classiques en Python](Planners-06-Domains-Python.ipynb) · [C#](Planners-06-Domains-CSharp.ipynb) | Lire dans un plan les contraintes d'une tour de blocs, d'une livraison ou d'un transport par ferry. Comparer les capacités des pinces et les déplacements imposés aux disques de Hanoï. | Après 04 et 05 | [Les deux pinces](#changer-une-seule-hypothèse) |

### Deux coûts à lire séparément

Dans **04**, la tour de trois blocs demande quatre actions. Avec la même recherche A*, Fast Downward évalue 21 états sans indication utile sur la distance au but et 10 avec LM-cut. Le robot travaille autant dans les deux cas. C'est le planificateur qui a moins de possibilités à examiner.

Sur un problème de livraison plus grand, la recherche gloutonne choisit d'abord l'état qui semble le plus près du but. Elle développe douze états et propose onze actions. A* avec LM-cut en développe seize et ramène le trajet à neuf actions. Le temps de calcul et le coût d'exécution peuvent donc orienter le choix en sens opposés. Attention aux intitulés des colonnes. Évaluer un état consiste à lui attribuer une estimation. Le développer demande d'en produire les successeurs.

### Une préparation commune

Pour atteindre deux objectifs, il faut préparer un outil, puis s'en servir une fois pour chacun. Toutes les actions coûtent une unité. Dans **05**, l'estimation additive `h_add` additionne deux chemins de coût deux. Elle facture deux fois la préparation et annonce quatre pour un optimum de trois. Un seul tel exemple suffit à réfuter l'admissibilité de cette estimation, c'est-à-dire la garantie de ne jamais dépasser le coût optimal restant.

`h_max` retient le plus cher des deux chemins et donne deux. L'heuristique FF extrait ici un plan de coût trois. Pour savoir ce que cette coïncidence permet de conclure, il faut distinguer le meilleur plan du problème simplifié de celui que l'algorithme y a effectivement trouvé.

### Repères expérimentaux et portée

Les résultats suivants complètent les exemples précédents ; ils portent sur les instances indiquées, pas sur tous les problèmes de planification.

- **Heuristiques sur Blocks World.** Dans le jumeau C# de 05, pour un même coût optimal de 4, LM-cut évalue 10 nœuds, `h_ff` et `h_add` 11, et `h_max` 13. Sur une chaîne de longueur 3 avec seize chaînes leurres, la recherche à coût uniforme développe 172 nœuds, contre 4 pour les variantes guidées.
- **Optimal ou satisfaisant.** Sur la tour de trois blocs, la recherche gloutonne et A* produisent un plan de coût 4. Sur Logistics, le glouton donne 7 actions contre 6 pour A* sur l'instance à 48 états, puis 11 contre 9 sur celle à 500 états, avec moins de nœuds développés. L'Enforced Hill Climbing échoue sur un cas où la recherche gloutonne réussit : il n'est pas complet.
- **But inaccessible.** Dans 05c, BFS et A* épuisent chacun les 36 états accessibles lorsque le but est inatteignable. Augmenter l'effort ou guider la recherche ne crée pas une traversée absente du modèle.

### Compléments sur les carnets

- **04** présente les étapes PDDL → SAS+ → recherche, A*, GBFS et EHC ; son jumeau construit un modèle SAS+ `prevail/pre/eff` et des heuristiques par graphe de planification relaxé (RPG). La distinction satisfaisant / optimal est présentée en §5.5 et la comparaison Logistics en §7.2. Suit un problème Ferry à trois voitures dont le plan optimal compte 11 actions. Sur un même problème `unified-planning`, `pyperplan` et Fast Downward rendent chacun un plan de quatre actions avec le statut `SOLVED_SATISFICING` ; une passe A* avec LM-cut en certifie le coût.
- **05** compare `h_add`, `h_max`, `h_ff` et LM-cut ; LM-cut vise l'optimalité avec une recherche appropriée, tandis que `h_ff` privilégie la vitesse sans garantie générale d'optimalité. Le jumeau C# construit `h_add`, `h_max`, `h_ff` et les landmarks, notamment sur trois interrupteurs indépendants, puis obtient LM-cut par le moteur Fast Downward pour la comparaison ; sur l'instance Blocks World étudiée, $h^*=4$.
- **06** parcourt Blocks World, Logistics, Gripper, Ferry et Hanoï. Les plans illustrent notamment quatre actions pour la tour de blocs, six pour Logistics et $2^n - 1$ mouvements pour Hanoï. Le jumeau C# construit un modèle d'états et une recherche en largeur avant d'appeler le moteur.

Les durées indicatives des versions historiques sont de 45 min pour 04 Python et C#, 40 min pour 05 Python et C#, 45 min pour 05b et 05c, 50 min pour 06 Python et 45 min pour 06 C#.

## Approfondissements (Découverte)

### Autour de 05

| Palier | Notebook | Ce qu'on examine | Prérequis |
|---|---|---|---|
| 05b | [Relaxation en Lean](Planners-05b-Lean-Relaxation-Lean.ipynb) | Suivre un même plan dans deux sémantiques et voir pourquoi les faits utiles restent disponibles dans la plus permissive. | Induction sur une liste, Lean 4 |
| 05c | [Atteignabilité en Python](Planners-05c-Differentiel-Atteignabilite-Python.ipynb) · [C#](Planners-05c-Differentiel-Atteignabilite-CSharp.ipynb) · [Rust](Planners-05c-Differentiel-Atteignabilite-Rust.ipynb) | Épuiser un espace fini, augmenter l'effort de recherche, puis ajouter une traversée déclinée en trois actions et compter les nouveaux états accessibles. | Recherche en largeur |

**Licence avancée.** Dans le modèle de **05b**, la relaxation sans-delete conserve les ajouts de faits et ignore leurs suppressions. Le [théorème de relaxation](../planning_lean/Planning/Admissibility.lean) établit qu'un plan réel qui atteint le but l'atteint encore dans ce modèle simplifié. La même liste d'actions sert de témoin. Lorsqu'un plan réel existe, la longueur minimale dans le modèle relaxé ne peut donc pas dépasser la longueur minimale réelle. Cette borne porte sur les optima. Le choix d'une procédure pour les estimer demande son propre argument.

### Une rivière sans pont

La clé se trouve sur la rive de départ. Le trésor et la balise sont sur l'autre rive. Pour la clé, **05c** compare les 36 états développés par la recherche en largeur exhaustive aux quatre que développe A* guidé par `h_max`. Ces deux comptes ne s'arrêtent pas au même moment : A* s'arrête au but. Une recherche en largeur qui s'arrête elle aussi au but développe huit états. Pour les deux autres buts, l'énumération a une vertu particulière. Elle a visité **tous** les états accessibles et aucun ne permet d'atteindre l'autre rive. Même en conservant les faits que les actions effacent, la propagation ne l'atteint jamais. C'est une seconde façon de certifier l'impasse.

Ce protocole de différentiel d'atteignabilité, situé en strate 7, compare l'effort de recherche à l'effet d'une primitive nommée et payante. Ajoutez la possibilité de franchir la rivière en consommant une planche. Les versions Python, C# et Rust retrouvent 60 états accessibles. Il faut sept actions pour atteindre la balise, six pour prendre le trésor et toujours trois pour obtenir la clé. Cette dernière mesure sert de témoin.

### Changer une seule hypothèse

**Exercice.** La version C# de **06** fait passer deux balles en cinq actions. La version Python en transporte trois. Ramenez les deux modèles au même nombre de balles et vérifiez que les mêmes actions sont permises. Interdisez ensuite la pince droite. Quel terme de la borne calculée en ouverture faut-il modifier ?

## Sous-séries et progression

Cette partie ne contient pas de sous-série : elle est elle-même une étape de la [série Planification](../README.md). Après la modélisation PDDL et les espaces d'états des [fondations](../01-Foundation/README.md), elle étudie les recherches classiques ; la [partie avancée](../03-Advanced/README.md) introduit notamment contraintes, temps et hiérarchie. Les versions C# du parcours principal sont des jumeaux des mêmes numéros, et non des paliers supplémentaires.

### Position dans la série

| Étape | Question |
| --- | --- |
| [01-Foundation](../01-Foundation/README.md) | Comment modéliser un problème en PDDL ? |
| Partie 2 — Classique | Comment le résoudre de façon optimale ou satisfaisante ? |
| [03-Advanced](../03-Advanced/README.md) | Que faire lorsque l'espace d'états devient trop grand ? |

Cet escalier de difficulté mène de la modélisation à la recherche, puis aux contraintes, au temps et à la hiérarchie.

## Installation

- **Python.** Partez du [carnet de configuration](../00-Environment/Planners-00-Setup-Python.ipynb) et des [dépendances de la série](../requirements.txt). Les exemples de 05 et 06 utilisent notamment `pyperplan`. Pour 04, le [module Python](../fast_downward_backend.py) cherche le service Fast Downward sur le port 8200 puis le pilote local fourni par `up-fast-downward`.
- **Service et Docker.** Fast Downward peut être appelé par le service HTTP `jsboige/coursia-fast-downward`, sur le port 8200, ou par le pilote local `up-fast-downward` : Docker n'est donc pas requis si le pilote local est installé. Sans service ni pilote, le carnet Python 04 saute ses exécutions de planification et la seconde tranche des jumeaux C# signale l'installation requise.
- **C#.** Les premières implémentations fonctionnent dans .NET Interactive avec .NET 9, sans service ni Python. Les comparaisons avec le moteur passent par [le composant C# partagé](../FastDownwardBackend.cs). Sans service ni pilote, elles ne peuvent pas aboutir. La version historique du carnet 06 cite Fast Downward 24.06.1 ; les jumeaux C# sont suivis par l'[issue #4956](https://github.com/jsboige/CoursIA/issues/4956).
- **05b et 05c.** Prévoyez le noyau Lean 4 et le [projet de formalisation](../planning_lean/) pour 05b. Les implémentations de 05c utilisent les bibliothèques standard de leurs langages et se lisent sans lancer Lean. Pour Rust, utilisez le noyau `evcxr`. Selon l'environnement, le noyau Lean peut passer par WSL.

## Pour aller plus loin — niveau Recherche

Un fait qui apparaît dans le premier plan trouvé est-il indispensable ? Dans **05**, repérez deux manières de produire le même but. Si une seule passe par ce fait, la seconde fournit un contre-exemple. Si les deux passent par lui, il reste à vérifier que l'on a recensé toutes les possibilités. L'[inventaire Lean](../LEAN_INVENTORY.md) précise les résultats déjà formalisés, les pins et le comptage des `sorry` ; le README antérieur indiquait une preuve 0-sorry pour 05b, affirmation à vérifier sur la version courante. Les statuts de maturité et notes techniques sont suivis dans le [README parent](../README.md). La partie avancée explore notamment CP-SAT / OR-Tools, la planification temporelle et HTN. Le [banc d'essai sur une tour de quatre blocs](../03-Advanced/Planners-13-Mesure-Qualite-Plans-Python.ipynb) permet ensuite de confronter plusieurs estimations à un optimum calculé indépendamment.
