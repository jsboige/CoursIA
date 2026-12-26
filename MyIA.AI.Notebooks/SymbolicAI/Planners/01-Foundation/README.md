# Partie 1 — Fondations de la planification

[← Setup (00-Environment)](../00-Environment/Planners-00-Setup-Python.ipynb) | [↑ Planification](../README.md) | [Partie 2 — Classique →](../02-Classical/README.md)

## Ouverture — ce que cette partie enseigne (Découverte)

Cette partie pose le **vocabulaire formel** de la planification automatique. Avant de résoudre un problème, il faut savoir le *décrire* : qu'est-ce qu'un état, une action, un but ? Comment représenter un monde assez précisément pour qu'une machine puisse y chercher une suite d'actions ? Les notebooks de cette partie construisent progressivement ce cadre conceptuel, du triptyque État-Action-But jusqu'à la constatation qui motive toute la suite de la série : la recherche aveugle dans l'espace d'états explose combinatoirement.

Le fil conducteur est le passage du problème *informel* (« je veux empiler ces blocs ») au modèle *formel* (un domaine PDDL, un état initial, un but). C'est cette traduction qui rend le problème soluble par un algorithme — et qui révèle, au dernier notebook, pourquoi un algorithme naïf ne suffit pas.

**À qui elle s'adresse.** Un lecteur qui sait programmer (Python, ou C# pour les jumeaux) et qui n'a jamais fait de planification. Les concepts sont introduits depuis zéro ; les prérequis exacts sont en [Installation](#installation).

## Les idées fortes de la partie (Découverte)

Quatre idées traversent les trois notebooks et leurs jumeaux ; chacune s'appuie sur une sortie que l'on peut relancer.

- **Modéliser, c'est déjà résoudre la moitié du problème.** Le monde des blocs du jumeau C# 1 ne s'écrit pas opérateur par opérateur : une triple boucle **génère** les dix-huit actions `deplacer(x, depuis, vers)` avec leurs préconditions. Le même modèle traite l'**anomalie de Sussman**, où satisfaire les sous-buts l'un après l'autre échoue, alors que la recherche en largeur trouve le plan optimal de 3 actions. Dans le jumeau C# 2, une hiérarchie de types (`airplane - vehicle`) suffit à interdire `fly` à un camion : le tri se fait **au grounding**, avant toute recherche.
- **Un nouveau domaine est un texte, pas un programme.** Le problème de livraison (`pick → move → drop`, 3 actions), absent de la tranche *from-scratch*, n'exige aucune classe C# une fois branché un moteur de production : il suffit d'écrire son PDDL. C'est la ligne de partage entre les deux tranches de chaque jumeau.
- **Un échec de recherche n'est pas une preuve, une analyse statique peut l'être.** Sur un problème cassé (la lampe ne fonctionne plus à l'état initial), la recherche s'arrête après un seul état développé ; la vérification naïve (« un fait du but n'est produit par aucune action ») ne voit rien, parce que le fautif est une **précondition**. Le point fixe de la relaxation sans *delete* prouve, lui, que le but est inatteignable.
- **La qualité d'une heuristique ne se paie qu'au-delà d'une certaine taille.** Le notebook 3 rejoue le même classement — BFS, A* avec Manhattan, avec l'heuristique nulle et avec le double de Manhattan — sur quatre grilles de taille croissante. Sur la grille 3×3, toutes les variantes rendent le coût optimal et l'heuristique non admissible explore même moins : le guidage y est gratuit. Le point de bascule se lit sur le 5×5, où le double de Manhattan rend un chemin de coût 10 au lieu de 8 ; sur le 8×8, il rend 16 au lieu de 14, et Manhattan développe 36 nœuds contre 43 pour BFS.

## Comment lire ce README (Découverte)

Un README de série se lit à plusieurs vitesses : le parcours principal par les numéros nus, l'approfondissement par les lettres, la recherche en cours dans la section « Pour aller plus loin ». Les sous-séries ne sont pas une vitesse de lecture : chacune est un espace à part entière, soit un sous-domaine aussi accessible que la série mère, soit un banc de recherche en extension du parcours principal. Le principe est exposé à la racine du dépôt, dans [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous découvrez la planification** : suivez la table du parcours principal, de haut en bas.
- **Vous creusez un palier** : cette partie n'en porte aucun (voir [Approfondissements](#approfondissements-découverte)) ; les paliers commencent à la partie 2.
- **Vous cherchez la recherche en cours** : allez directement à [« Pour aller plus loin »](#pour-aller-plus-loin--niveau-recherche) et aux formalisations Lean.

## Parcours principal (Découverte)

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 1 | [Planners-01-Introduction-Python](Planners-01-Introduction-Python.ipynb) — jumeau [C#](Planners-01-Introduction-CSharp.ipynb) · [Rust](Planners-01-Introduction-Rust.ipynb) | Triptyque État-Action-But, hypothèses STRIPS (1971), taxonomie des paradigmes de planification. Le jumeau C# refait la même introduction *from-scratch* (BFS et états STRIPS en C# pur, sans dépendance), puis branche un moteur de production (Fast Downward, service Docker ou plugin local). Trois exemples guidés, issus d'un rendu de TP crédité dans le carnet : le monde des blocs à opérateurs générés et l'anomalie de Sussman ; A* avec l'heuristique « buts manquants », passée en paramètre pour comparer à la recherche aveugle à moteur constant, et dont l'admissibilité se démontre (chaque action rend vrai au plus un fait du but) ; la preuve statique d'infaisabilité par point fixe sans *delete*. Le problème de livraison du jumeau Python y est rejoué en miroir | Découverte | — |
| 2 | [Planners-02-PDDL-Basics-Python](Planners-02-PDDL-Basics-Python.ipynb) — jumeau [C#](Planners-02-PDDL-Basics-CSharp.ipynb) · jumeau [Rust](Planners-02-PDDL-Basics-Rust.ipynb) | Syntaxe PDDL : domaines, problèmes, types, prédicats, actions, préconditions, effets. Le jumeau C# implémente un planificateur STRIPS complet (modèle typé, grounding, BFS forward) sur Logistics et Gripper, puis compare au même moteur industriel. Le jumeau Rust lit le même PDDL avec la crate `pddl` (arbre syntaxique typé, sans réécrire le parseur) et résout avec `miniplan` (grounding, puis BFS, A* et GBFS comparés) : mêmes plans optimaux (Logistics coût 7, Gripper coût 5). Exemples guidés de modélisation : Robot-Entrepôt (proche de Gripper), Robot-Cuisine (trois types, issu d'un rendu de TP crédité dans le carnet) et Logistics étendu d'une action `fly`, où la hiérarchie de types écarte les actions mal typées dès le grounding | Découverte | — |
| 3 | [Planners-03-State-Space-Python](Planners-03-State-Space-Python.ipynb) — jumeau [C#](Planners-03-State-Space-CSharp.ipynb) · [Rust](Planners-03-State-Space-Rust.ipynb) | Recherche dans l'espace d'états, explosion combinatoire en $O(2^n)$, nécessité des heuristiques. Le jumeau C# oppose BFS, DFS, Greedy et A* sur un terrain uniforme puis pondéré, avec QuikGraph puis Fast Downward en processus local. Le carnet Python rejoue le classement des heuristiques sur quatre grilles de taille croissante (§5.4) pour situer le régime où la qualité de l'heuristique commence à compter, puis traite en exemple guidé un terrain pondéré (§7.4 : grille 11×11 à marais central, où BFS, qui minimise le nombre de pas, traverse le marais (coût 55) quand A* le contourne (coût 16) ; la recherche gloutonne, guidée par la seule distance, s'y laisse prendre comme BFS). Cinq exercices suivent, de la grille à obstacles à la pertinence d'une action pour un but par régression | Découverte | [Partie 2 — Planification classique](../02-Classical/README.md) |

Les jumeaux partagent la ligne de leur numéro : même arc, d'un langage à l'autre. Le C# se lit seul — sa première tranche ne demande ni service ni Python — et sa seconde tranche suppose l'environnement décrit en [Installation](#installation). Le jumeau Rust du numéro 2 suppose le noyau `evcxr` (voir [Installation](#installation)).

**Ce que vous saurez faire à l'issue de cette partie :**

1. **Définir** ce qu'est la planification automatique et la distinguer de l'apprentissage supervisé ;
2. **Modéliser** un problème en PDDL — domaine, problème, actions avec préconditions et effets ;
3. **Représenter** l'espace d'états d'un problème et mesurer son explosion combinatoire ;
4. **Justifier** pourquoi la recherche aveugle ne suffit pas — et donc pourquoi les heuristiques de la partie 2 sont indispensables.
5. **Distinguer** un échec de recherche d'une preuve d'infaisabilité, et situer la taille d'instance à partir de laquelle la qualité d'une heuristique se mesure.

## Approfondissements (Découverte)

Cette partie **ne porte aucun approfondissement lettré** : la gradation de la série ouvre les paliers à partir de la partie 2, où chaque lettre ajoute un cas ou une variante à son numéro porteur. Rien n'est donc perdu ici — il n'y a rien à replier.

Les jumeaux C# ne sont pas des approfondissements : ce sont les mêmes numéros dans un autre langage, ils figurent donc sur la ligne de leur numéro dans la table du parcours principal. Le détail de leurs deux tranches (from-scratch, puis moteur SOTA) est décrit dans la colonne « Ce qu'on y apprend ».

## Sous-séries (Découverte)

Cette partie n'en contient pas. Elle est elle-même une **sous-série** de [Planification](../README.md), dont le README porte la vue d'ensemble de l'arc et l'escalier entre les parties.

## Installation

- **Python 3.9+** : programmation orientée objet, types, dataclasses. Le notebook de setup de la partie précédente ([`00-Environment`](../00-Environment/Planners-00-Setup-Python.ipynb)) installe `unified-planning` et vérifie l'environnement ; il s'exécute une fois avant d'attaquer cette partie.
- **Algorithmique de base** : graphes, parcours en largeur et en profondeur.
- **Logique propositionnelle** : prédicats, connecteurs.
- **.NET 9 (jumeaux C# uniquement)** : les notebooks `-Csharp` s'exécutent sous .NET Interactive. Leur première tranche ne demande ni service ni Python.
- **Rust 1.88+ et noyau `evcxr` (jumeau Rust du numéro 2 uniquement)** : les crates `pddl` 0.5.0 et `miniplan` 0.5.0 sont déclarées dans la première cellule de code (`:dep`) et téléchargées par `evcxr` à l'exécution ; aucune installation manuelle.
- **Services et paquets de la seconde tranche des jumeaux** : Fast Downward pour les jumeaux 1 à 3, par [`FastDownwardBackend.cs`](../FastDownwardBackend.cs) : le service Docker (port 8200) s'il répond, sinon le paquet Python `up-fast-downward` de `requirements.txt` ; sans l'un ni l'autre, la cellule échoue et nomme la commande d'installation. Le jumeau 3 tire en plus le paquet NuGet `QuikGraph` 2.5.0.

## Pour aller plus loin — niveau Recherche

**Formalisations Lean.** La série porte un lake, `planning_lean`, qui formalise l'admissibilité de la relaxation sans-delete : le coût du plan relaxé optimal ne dépasse jamais celui du plan réel optimal (théorèmes `relaxed_plan_admissible` et `relaxed_plan_witness`, sur les sémantiques réelle et relaxée). Les notebooks de cette partie **ne le consomment pas** : la formalisation éclaire ce que les notebooks 2 et 3 manipulent, elle ne s'exécute pas avec eux. Modules, pins et mesure de `sorry` vivent dans l'inventaire de la série, [`LEAN_INVENTORY.md`](../LEAN_INVENTORY.md), qui n'est pas recopié ici.

**Le fil de recherche.** Le dernier notebook conclut que la recherche dans l'espace d'états est nécessaire mais coûteuse ; la partie 2 montre comment un planificateur industriel et de bonnes heuristiques la rendent praticable. Les statuts de maturité et les notes techniques de la série sont tenus dans le README parent, avec les sous-séries.

## Ressources

- [Planification — README de la série](../README.md) : l'arc complet, les parties suivantes, l'inventaire Lean.
- [Setup de l'environnement](../00-Environment/Planners-00-Setup-Python.ipynb) : installation et vérification.
- [Partie 2 — Planification classique](../02-Classical/README.md) : Fast Downward, heuristiques A*, h-FF, LM-cut, domaines IPC.
- [Choisir sa vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) : le principe des parcours à plusieurs vitesses, à la racine du dépôt.
