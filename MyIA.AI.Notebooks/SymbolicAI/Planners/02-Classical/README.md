# Partie 2 — Planification Classique

[← Partie 1 — Fondations](../01-Foundation/README.md) | [↑ Planification](../README.md) | [Partie 3 — Avancée →](../03-Advanced/README.md)

## Ouverture — ce que cette partie enseigne (Découverte)

Cette partie est le **cœur technique** de la série : on y résout les problèmes modélisés en PDDL. Le cycle « décrire un problème (partie 1) → trouver un plan » se ferme ici avec un planificateur industriel, **Fast Downward**, et la théorie des heuristiques qui le rend efficace. On y voit qu'un plan n'est pas une prédiction mais une *séquence d'actions justifiée par une structure de coût*, et qu'une bonne heuristique fait la différence entre un solveur qui termine et un solveur qui explose.

Le fil conducteur : le notebook 3 (partie 1) a montré que la recherche aveugle explose ; cette partie introduit les deux réponses classiques — un planificateur de référence (Fast Downward) et des heuristiques admissibles (A*, LM-cut) qui guident la recherche vers le but.

**À qui elle s'adresse.** Un lecteur qui a suivi la partie 1 — modélisation PDDL, espace d'états — et qui veut comprendre *comment* un planificateur industriel résout ces problèmes de façon (sous-)optimale. Les prérequis exacts sont en [Installation](#installation).

## Les idées fortes de la partie (Découverte)

Chaque leçon de la partie est adossée à une sortie imprimée par un carnet ; les quatre qui portent l'arc :

- **L'heuristique se paie en nœuds, pas en longueur de plan.** Sur le même petit problème de Blocks World, A* avec `blind`, `hmax`, `ff`, `add` et `lmcut` rendent tous le plan optimal de coût 4 ; ce qui change est le nombre de nœuds évalués, de 21 sans guidage à 10 avec LM-cut. Le jumeau C# 5 le confirme sur le moteur de production : `lmcut` évalue 10 nœuds, `h^FF` et `h^add` 11, `h^max` 13, pour le même coût 4. Sur une chaîne semée de leurres (but de longueur 3, seize chaînes leurres), la recherche à coût uniforme développe 172 nœuds contre 4 pour les variantes guidées.
- **Admissible ou non, la différence se démontre sur un contre-exemple.** Avec une précondition partagée, `h^add` compte deux fois le coût d'une action de préparation qui ne s'exécute qu'une fois : il rend 4 quand le coût optimal vaut 3, alors que `h^max` reste à 2. C'est la frontière entre une heuristique qui garantit l'optimalité et une heuristique qui accélère.
- **Le *satisficing* ne coûte rien sur les petites instances, puis il coûte.** Sur la tour de trois blocs, la recherche gloutonne rend le même coût 4 qu'A*. Sur Logistics agrandi, l'écart apparaît et grandit : 7 actions contre 6 sur l'instance à 48 états, 11 contre 9 sur celle à 500 états, avec moins de nœuds développés côté glouton. Choisir entre les deux régimes est une décision d'ingénierie (temps réel ou coût du plan), pas une question de goût. L'*Enforced Hill Climbing*, lui, est incomplet : il échoue là où la recherche gloutonne réussit.
- **Prouver qu'un but est inatteignable n'est pas chercher plus fort.** Le palier 5c le mesure : sur un but atteignable, A* avec `h^max` ne développe que 4 états là où BFS en énumère 36 ; sur un but inatteignable, BFS et A* épuisent le même espace de 36 états. Aucune heuristique n'indique un chemin qui n'existe pas ; seule une nouvelle primitive, nommée et mesurée, change le verdict.

## Comment lire ce README (Découverte)

Un README de série se lit à plusieurs vitesses : le parcours principal par les numéros nus, l'approfondissement par les lettres, la recherche en cours par la section « Pour aller plus loin ». Le principe est exposé à la racine du dépôt, dans [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous suivez le cœur de la partie** : la table du parcours principal, de haut en bas (les numéros 4, 5, 6).
- **Vous creusez un palier** : la section [Approfondissements](#approfondissements-découverte) porte les lettres 5b et 5c, qui accrochent au numéro 5 un cas formel en Lean et un protocole de mesure.
- **Vous cherchez la recherche en cours** : allez directement à [« Pour aller plus loin »](#pour-aller-plus-loin--niveau-recherche) et aux formalisations Lean.

## Parcours principal (Découverte)

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 4 | [Planners-04-Fast-Downward-Python](Planners-04-Fast-Downward-Python.ipynb) — jumeau [C#](Planners-04-Fast-Downward-CSharp.ipynb) | Architecture 3 étapes (translator PDDL→SAS+, preprocessor, search) ; A*, GBFS, EHC sur Blocks World et Logistics, par le service Docker ou le plugin local. Le jumeau C# refait un planificateur SAS+ *from-scratch* (prevail/pre/eff, h^max/h^FF par RPG, domaines Ferry + Logistics) puis branche Fast Downward par [`FastDownwardBackend.cs`](../FastDownwardBackend.cs). Le carnet Python pose la distinction *satisficing* / optimal (§5.5), la mesure sur deux instances Logistics dimensionnées pour faire apparaître l'écart (§7.2), puis déroule le flux complet sur un exemple guidé Ferry (3 voitures, plan optimal de 11 actions). L'interface `unified-planning` y est testée sur un même problème : `pyperplan` et Fast Downward rendent tous deux un plan de 4 actions (`SOLVED_SATISFICING`), et c'est la passe A* + LM-cut qui en certifie le coût | Découverte | — |
| 5 | [Planners-05-Heuristics-Python](Planners-05-Heuristics-Python.ipynb) — jumeau [C#](Planners-05-Heuristics-CSharp.ipynb) | Classification admissible/non-admissible ($h^{add}$, $h^{max}$, $h^{FF}$, LM-cut) ; comparaison expérimentale du nombre de nœuds expansés. Le jumeau C# dérive h-max/h-add/h-FF/landmarks *from-scratch* (démo de non-admissibilité de h^add) puis valide h* = 4 sur Blocks World par Fast Downward, port 8200, avec la comparaison LM-cut. Chaque leçon du jumeau se termine par la mesure qui la fonde : h^max et h^add qui divergent sur trois interrupteurs indépendants, le contre-exemple d'inadmissibilité de h^add, le plan relaxé compté par FF, les landmarks vérifiés par garde, l'ordre `lmcut` < `h^FF` = `h^add` < `h^max` en nœuds évalués | Découverte | [Paliers 5b / 5c](#approfondissements-découverte) |
| 6 | [Planners-06-Domains-Python](Planners-06-Domains-Python.ipynb) — jumeau [C#](Planners-06-Domains-CSharp.ipynb) | Domaines IPC standards (Blocks World, Logistics, Gripper, Ferry, Hanoï) de complexité croissante. Le jumeau C# modélise Atom/Action/State et un BFS forward + anti-cycle *from-scratch* sur Block World, Hanoï et Gripper, puis branche Fast Downward par [`FastDownwardBackend.cs`](../FastDownwardBackend.cs). Le carnet Python lit la structure de chaque domaine dans la forme de son plan (4 actions pour la tour de Blocks World, 6 pour Logistics, $2^n - 1$ mouvements pour Hanoï) et résout Gripper de bout en bout en exemple guidé : 3 balles, 2 pinces, 11 actions | Découverte | [Partie 3 — Avancée](../03-Advanced/README.md) |

Les jumeaux partagent la ligne de leur numéro : même arc, deux langages. Le C# se lit seul — sa première tranche (from-scratch, .NET 9) ne demande ni service ni Python — et sa seconde tranche suppose l'environnement décrit en [Installation](#installation).

**Ce que vous saurez faire à l'issue de cette partie :**

1. **Configurer** un planificateur optimal (Fast Downward, service Docker ou plugin local, + unified-planning) ;
2. **Choisir** l'heuristique adéquate (LM-cut pour l'optimalité, h-FF pour la vitesse) ;
3. **Modéliser** n'importe quel domaine IPC classique en PDDL ;
4. **Distinguer** heuristiques admissibles (garantie d'optimalité) et non-admissibles (rapidité) ;
5. **Arbitrer** entre plan optimal et plan *satisficing* selon la taille de l'instance et la contrainte de temps, en mesurant l'écart plutôt qu'en le supposant ;
6. **Mesurer** ce qu'une nouvelle primitive rend possible — différentiel d'atteignabilité vs approfondissement de recherche (palier [5c](#approfondissements-découverte)).

## Approfondissements (Découverte)

### Autour de 05

Cette partie porte **deux paliers lettrés**, tous deux accrochés au numéro 5. Chaque lettre ajoute une dimension au notebook 5 et suppose un prérequis en plus du parcours principal :

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus |
|---|---|---|---|
| 5b | [Planners-05b-Lean-Relaxation-Lean](Planners-05b-Lean-Relaxation-Lean.ipynb) | Companion **natif** kernel Lean 4 : preuve formelle 0-sorry de $h^{+} \leq h^{*}$ dans le lake `planning_lean` | kernel Lean 4 (via WSL) |
| 5c | [Planners-05c-Differentiel-Atteignabilite-Python](Planners-05c-Differentiel-Atteignabilite-Python.ipynb) · [jumeau C#](Planners-05c-Differentiel-Atteignabilite-CSharp.ipynb) · [jumeau Rust](Planners-05c-Differentiel-Atteignabilite-Rust.ipynb) | Différentiel d'atteignabilité (strate 7) : protocole 4 pas — inatteignabilité prouvée, contrôle d'effort, primitive nommée et payante, delta mesuré ; consomme les théorèmes du lake `planning_lean`. Les jumeaux C# et Rust rejouent les quatre pas sur le même espace d'états, le Rust avec la seule bibliothèque standard ; leurs comptes d'états coïncident avec ceux du carnet Python | Python stdlib pur (sans Docker) ; .NET 9 ou noyau Rust pour les jumeaux |

Les jumeaux C# ne sont pas des approfondissements : ce sont les mêmes numéros dans un autre langage, ils figurent donc sur la ligne de leur numéro dans la table du parcours principal. Le détail de leurs deux tranches (from-scratch, puis moteur SOTA) est décrit dans la colonne « Ce qu'on y apprend ».

## Sous-séries (Découverte)

Cette partie n'en contient pas. Elle est elle-même une **sous-série** de [Planification](../README.md), dont le README porte la vue d'ensemble de l'arc et l'escalier entre les parties.

## Installation

- **Partie 1** maîtrisée : modélisation PDDL, espace d'états (notebooks 1-3).
- **Fast Downward** : le notebook 4 et les jumeaux C# 4-6 l'appellent par le serveur HTTP (`jsboige/coursia-fast-downward`, port 8200) s'il répond, sinon par le pilote local du paquet `up-fast-downward` de `requirements.txt` — le module `fast_downward_backend.py` côté Python, `FastDownwardBackend.cs` côté C#. Docker n'est donc pas requis. Les notebooks 5 et 6 passent par pyperplan, 5b et 5c n'appellent pas de moteur (5b : kernel Lean via WSL ; 5c : stdlib pur). La tranche 1 des jumeaux C# est from-scratch (.NET 9).
- **Algorithmique** : A*, recherche heuristique dans les graphes.
- **.NET 9 (jumeaux C# uniquement)** : les notebooks `-Csharp` s'exécutent sous .NET Interactive ; leur première tranche ne demande ni service ni Python.

Sans service Docker ni paquet `up-fast-downward`, le notebook 4 saute ses exécutions de planification, et la cellule de tranche 2 des jumeaux C# échoue en nommant la commande d'installation ; la tranche 1 reste exécutable.

## Pour aller plus loin — niveau Recherche

**Formalisations Lean.** La série porte un lake, `planning_lean`, qui formalise l'admissibilité de la relaxation sans-delete. Les paliers 5b et 5c **le consomment** : 5b y dépose la preuve 0-sorry de $h^{+} \leq h^{*}$, et 5c y consomme les théorèmes pour mesurer un différentiel d'atteignabilité. Modules, pins et mesure de `sorry` vivent dans l'inventaire de la série, [`LEAN_INVENTORY.md`](../LEAN_INVENTORY.md), qui n'est pas recopié ici.

**Le fil de recherche.** La limite que cette partie révèle — l'explosion combinatoire sur les grands domaines — est précisément ce que la partie 3 contourne en changeant de paradigme (contraintes, temporel, hiérarchie). Les statuts de maturité et les notes techniques de la série sont tenus dans le README parent.

## Ressources

- [Partie 1 — Fondations](../01-Foundation/README.md) : le vocabulaire formel, PDDL, espace d'états.
- [Planification — README de la série](../README.md) : l'arc complet, l'inventaire Lean.
- [Partie 3 — Approches avancées](../03-Advanced/README.md) : CP-SAT (OR-Tools), planification temporelle, HTN.
- [Choisir sa vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) : le principe des parcours à plusieurs vitesses, à la racine du dépôt.
