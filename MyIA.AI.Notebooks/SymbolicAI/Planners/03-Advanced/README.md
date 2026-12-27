# Planification avancée — quels choix peut-on laisser au solveur ?

[← Planification classique](../02-Classical/README.md) · [↑ Planification](../README.md) · [Planification neuro-symbolique →](../04-NeuroSymbolic/README.md)

Deux colis attendent à des adresses différentes. Un camion part du dépôt avec le premier. Doit-il le livrer tout de suite ou passer chercher le second en chemin ? Dans le [carnet Python](Planners-09-HTN-Python.ipynb), le premier colis arrive d'abord. Dans la [version C#](Planners-09-HTN-CSharp.ipynb), c'est le second. Le même moteur a pourtant reçu les deux mêmes missions et chaque plan tient en sept actions.

La différence se joue dans ce que l'énoncé laisse ouvert. Il faut charger un colis avant de le décharger. Rien n'impose de terminer une livraison avant de commencer l'autre. Dans un atelier, cette liberté porte sur l'ordre des opérations. Dans une flotte de drones, elle porte aussi sur les tâches que l'on peut mener en parallèle. Apprendre à planifier consiste ici à dire exactement quelles décisions sont déjà prises.

## Comment lire ce README — Découverte

Les [vitesses de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) permettent deux entrées. Pour construire un modèle, partez de **07** avec les graphes de précédence et les notions d'état et d'action des [fondations](../01-Foundation/README.md). Pour comparer des plans déjà produits, partez du **13** avec les [heuristiques de la partie classique](../02-Classical/README.md). Les carnets supposent les parties 1 et 2, c'est-à-dire la modélisation PDDL et la planification classique (carnets 1 à 6).

### Objectifs d'apprentissage

1. **Traduire** des contraintes de capacité et de précédence en variables et intervalles.
2. **Reconnaître** ce qui relève de la durée d'une action, de la disponibilité d'une ressource ou d'une méthode de décomposition.
3. **Vérifier** la faisabilité d'un plan et déterminer quelle mesure permet de juger sa qualité.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 07 | [Contraintes et OR-Tools en Python](Planners-07-OR-Tools-Python.ipynb) · [C#](Planners-07-OR-Tools-CSharp.ipynb) | Affecter des opérations à des machines sans chevauchement. Le C# permet de suivre la propagation et le retour arrière avant de confier l'atelier à CP-SAT. | Variables et domaines | [Deux horaires optimaux](#la-dernière-machine-à-sarrêter) |
| 08 | [Temps et ressources en Python](Planners-08-Temporal-Python.ipynb) · [C#](Planners-08-Temporal-CSharp.ipynb) | Décrire une action qui dure, placer des intervalles sur un calendrier et repérer des contraintes de dates incompatibles. | Après 07, bases de PDDL | [Deux drones](#ce-qui-peut-se-chevaucher) |
| 09 | [Réseaux de tâches hiérarchiques en Python](Planners-09-HTN-Python.ipynb) · [C#](Planners-09-HTN-CSharp.ipynb) | Décomposer une mission en tâches plus simples avec un solveur inspiré de SHOP2, puis revenir sur le choix d'une méthode quand une liaison manque. | Modélisation par actions | [Ordre des livraisons](#qui-décide-de-lordre) |
| 13 | [Qualité des plans en Python](Planners-13-Mesure-Qualite-Plans-Python.ipynb) · [C#](Planners-13-Mesure-Qualite-Plans-CSharp.ipynb) | Comparer cinq configurations de Fast Downward à un calcul indépendant de la distance minimale. | Recherche heuristique | [Effort et longueur](#cinq-recherches-pour-une-tour) |

## Approfondissements — Licence avancée

### La dernière machine à s'arrêter

Dans l'atelier de **07**, chaque pièce visite plusieurs machines dans un ordre imposé. Entre deux pièces qui attendent la même machine, il reste à décider laquelle passe d'abord. La contrainte `NoOverlap` interdit de les traiter simultanément. Elle laisse le solveur choisir leur ordre. Le critère à minimiser est la date de fin de la dernière opération, appelée *makespan*.

L'énumération exhaustive en C# et CP-SAT obtiennent tous deux une durée minimale de onze unités. Les horaires peuvent différer sans que cette durée change. Dans la version Python, la tournée de véhicules relève d'un autre solveur. Sa sortie donne un coût de 96. Pour revendiquer l'optimalité de cette tournée, il manquerait une borne qui exclue toute tournée moins chère.

**Exercice.** Dans l'emploi du temps proposé en Python, les quatre cours tiennent dans deux salles sans laisser de trou dans la journée des enseignants. Rendez une salle indisponible sur un créneau. Peut-on encore éviter les trous ? Si la réponse est négative, distinguez un horaire impossible d'un horaire qui oblige à laisser une pause.

Le carnet Python traite aussi une tournée de véhicules, un encodage de la planification en contraintes et une comparaison avec PDDL, puis deux exemples guidés, les N-Reines et l'emploi du temps. Ce dernier vient d'un rendu de travaux pratiques, crédité dans le carnet. Les trois exercices s'intitulent « Emploi du temps avec indisponibilités », « Variante Job Shop » et « VRP avec flotte hétérogène ».

### Ce qui peut se chevaucher

Une livraison de **08** commence à une date, mobilise un drone pendant le trajet et se termine à une autre date. En PDDL 2.1, une condition peut devoir tenir au départ, à l'arrivée ou tout au long de l'action. Le carnet Python construit de telles actions avec `unified-planning`. Pour obtenir les horaires affichés, il passe à un modèle CP-SAT où les dates sont entières.

Lisez le calendrier des drones ligne à ligne. Le premier rejoint A en cinq minutes, puis livre D3 de 5 à 12. Le second livre D2 de 0 à 6, revient de C vers A en sept minutes à vide, puis livre D1 de 13 à 17. La dernière livraison se termine au bout de 17 minutes, contre 28 avec un seul drone, soit un gain de 1,65 et non de 2 : les vols à vide consomment une partie du bénéfice. Plusieurs affectations optimales peuvent exister et le solveur en retourne une.

Le C# explore une difficulté antérieure à l'affectation des ressources. Il implémente l'algèbre d'intervalles d'Allen, qui nomme les treize relations possibles entre deux intervalles. Dans un réseau temporel simple, on borne la différence entre deux dates. Additionnez ces bornes le long d'un cycle. Si le total est négatif, la même date devrait précéder strictement sa propre valeur. Le carnet fait détecter cette contradiction, puis étudie séparément un ordonnancement sous contrainte de capacité (RCPSP), qu'il confie ensuite à CP-SAT.

### Qui décide de l'ordre

Le réseau de tâches hiérarchiques de **09** décrit les manières autorisées d'accomplir une mission. À chaque tâche abstraite correspondent des méthodes qui produisent des sous-tâches. Les actions primitives finissent par modifier l'état du monde. Le langage HDDL permet d'écrire ces choix et les contraintes qui les relient.

Reprenez les deux livraisons de l'ouverture. Tracez une flèche du chargement au déchargement pour chaque colis. Ajoutez maintenant une seule contrainte, terminer la première livraison avant de charger le second colis. Lequel des deux plans enregistrés demeure valide ? Le statut `SOLVED_SATISFICING` d'Aries indique qu'il a trouvé une solution. Il laisse ouverte la question de sa longueur minimale. Le moteur n'est pas initialisé avec une graine : une nouvelle exécution peut rendre un autre plan valide de même longueur.

### Cinq recherches pour une tour

En **13**, chaque action coûte une unité. Un parcours en largeur indépendant établit qu'il faut au moins six actions pour empiler les quatre blocs. Les sorties de Fast Downward permettent alors de lire séparément le coût du plan et le travail de recherche.

| Stratégie et estimation | Actions du plan | États évalués | États développés en C# |
|---|---:|---:|---:|
| A* sans guidage | 6 | 121 | 98 |
| A* et `h_max` | 6 | 56 | 27 |
| A* et LM-cut | 6 | 22 | 10 |
| A* et FF | 6 | 26 | 13 |
| Recherche gloutonne et FF | 10 | 20 | 19 |

La dernière ligne est séduisante si l'on s'arrête aux vingt évaluations. En développant dix-neuf états, elle en développe pourtant davantage que la variante guidée par LM-cut et elle ajoute quatre gestes au plan. La comparaison entre les deux dernières lignes isole un autre effet. À estimation FF identique, la manière de choisir le prochain état change le plan obtenu. Le succès d'A* avec FF sur cette tour ne constitue aucune garantie sur une autre instance.

## Installation

- **Python.** Retrouvez les paquets dans les [dépendances de la série](../requirements.txt). Les modèles de 07 et 08 emploient `ortools`. Pour les actions duratives de 08 et les tâches de 09, prévoyez `unified-planning`, avec le moteur `up-aries` pour 09.
- **C#.** Les premières implémentations de 07 à 09 fonctionnent sous .NET Interactive avec .NET 9. Les comparaisons de 07 et 08 chargent OR-Tools via NuGet. La fin de 09 appelle Aries avec `pythonnet` 3.1.0 et le [chargeur de Python](../../../Config/PythonNetLoader.cs). Vérifiez que l'interpréteur choisi a accès à `up-aries`. Aucun des carnets C# 07 à 09 n'utilise Docker.
- **Carnet 13.** Les mesures demandent Fast Downward, par le pilote `up-fast-downward` ou le service sur le port 8200. Les interfaces [Python](../fast_downward_backend.py) et [C#](../FastDownwardBackend.cs) sont dans le répertoire parent. Les sorties publiées utilisent des versions différentes du moteur. Pour une comparaison de durée, fixez aussi la version et la machine.

## Pour aller plus loin — niveau Recherche

À partir de la tour de **13**, augmentez le nombre de blocs et conservez un témoin exact aussi longtemps que possible. Quand l'énumération devient trop coûteuse, quelle borne pourrait prendre le relais ? La [relaxation étudiée en Lean](../02-Classical/Planners-05b-Lean-Relaxation-Lean.ipynb) et l'[inventaire des preuves](../LEAN_INVENTORY.md) précisent ce qu'on peut garantir. La [partie neuro-symbolique](../04-NeuroSymbolic/README.md) reprend la question avec un guide appris sur des exemples.

Cette partie ne porte pas de formalisation propre. La référence de la série est le lake [`planning_lean`](../planning_lean/), utilisé par les paliers [05b et 05c](../02-Classical/README.md#approfondissements-découverte) de la partie classique.
