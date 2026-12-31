# Planification neuro-symbolique — qui vérifie le plan proposé ?

[← Contraintes, temps et hiérarchie](../03-Advanced/README.md) · [↑ Planification](../README.md) · [Retour aux heuristiques](../02-Classical/README.md)

Le robot va de A à B, saisit un objet, revient en A et le dépose. Le trajet paraît raisonnable. Pourtant, à la fin de la [simulation du carnet 10](Planners-10-LLM-Planning-Python.ipynb), l'objet est encore en B. Le plan proposé appelle l'objet `objet1`. Le monde dans lequel il doit s'exécuter connaît seulement `obj1`.

Deux lettres de trop suffisent à faire échouer la prise. Le robot peut revenir à vide. Au moment de déposer l'objet, il lui manque une seconde précondition, le tenir. Cette trace fournit au lecteur une question pour toute la suite. **Quelle partie du travail peut-on confier à un modèle appris, et comment reconnaître le moment où sa proposition cesse de correspondre au monde ?**

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour suivre le robot, partez de **10** avec les notions d'état, d'action et de but. Pour comparer des solveurs sans interroger de modèle de langue, ouvrez **11**. Si vous connaissez déjà les réseaux de neurones, **12** permet d'étudier ce qu'une politique apprend en imitant un planificateur. Le [détour par les grilles](#approfondissements-découverte) relie ces trois questions. La partie vient après les parties 1 à 3 de la série (carnets 1 à 9). Les carnets eux-mêmes demandent les bases de la planification et du PDDL (01 et 02) pour 10 et 11, et les heuristiques du 05 avec PyTorch pour 12.

### Objectifs d'apprentissage

1. **Rejouer** les actions proposées et localiser la première précondition en défaut.
2. **Comparer** des moteurs sur le même problème en précisant l'objectif et les limites de chaque moteur.
3. **Mesurer** la part des problèmes résolus et le travail de recherche restant après une intervention du modèle.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 10 | [Un modèle de langue propose un plan](Planners-10-LLM-Planning-Python.ipynb) | Comparer une réponse directe à plusieurs propositions, traduire un énoncé en PDDL, vérifier les transitions d'état puis employer le modèle comme heuristique. | Bases de planification | [10b · choisir les opérations à essayer](#approfondissements-découverte) |
| 11 | [Unified Planning en Python](Planners-11-Unified-Planning-Python.ipynb) · [C#](Planners-11-Unified-Planning-CSharp.ipynb) | Décrire un problème une fois, comparer plusieurs moteurs puis changer le critère de coût. | Modélisation PDDL | [Une route plus longue et moins chère](#une-route-plus-longue-et-moins-chère) |
| 12 | [Apprendre à planifier en Python](Planners-12-LOOP-Python.ipynb) | Suivre le cadre LOOP : encoder un état, entraîner des réseaux de politique et de valeur, puis faire agir une politique sur des départs inédits. | PyTorch et descente de gradient | [Les cases manquantes](#les-cases-manquantes) |

### Le premier écart

Dans **10**, on peut solliciter plusieurs raisonnements et retenir l'une des trois branches explorées. Une version Chain-of-Thought y est aussi définie, sans être exécutée. Le choix d'une branche ne dispense jamais du contrôle que révèle le trajet du robot. Pour chaque action, partez de l'état effectivement obtenu à la fin de la précédente. Le premier refus explique souvent les suivants.

La même précaution s'applique au domaine PDDL produit à partir d'une description. Les quatre contrôles de structure affichés comme réussis s'appliquent au petit domaine `test_domain`. Il reste à les appliquer au domaine généré puis à vérifier qu'il traduit bien l'énoncé. La fonction `repair_plan` prépare une demande de correction et renvoie actuellement une liste vide, même après un appel. Pour terminer l'exercice, commencez par reproduire le préfixe valide du plan et précisez l'état à partir duquel il faut reprendre.

### Une route plus longue et moins chère

Dans **11**, `pyperplan` et Fast Downward trouvent chacun un trajet de six actions sur le même graphe de navigation. Un second exemple met en évidence ce que cette comparaison laissait de côté. Relier A à D directement coûte dix unités. En passant par B et C, trois déplacements coûtent une unité chacun. Le moteur chargé de minimiser le coût choisit le détour. La configuration chargée de trouver un plan acceptable propose ici le trajet direct. Le carnet définit aussi une action avec durée, qu'il ne résout pas.

Regardez aussi le problème du robot sur batterie. Le moteur renvoie `INTERNAL_ERROR` sur cette formulation avec une quantité numérique variable. Le trajet de deux actions qui suit est le calcul attendu à la main. Le lecteur peut en vérifier le bilan de batterie et chercher un moteur qui accepte cette représentation. Lors du passage par un fichier PDDL, retrouver les mêmes nombres d'objets et d'actions est un premier contrôle. Un essai plus exigeant consisterait à rejouer le plan après réimportation.

## Approfondissements (Découverte)

### Autour de 10

| Palier | Notebook | Expérience | Prérequis |
|---|---|---|---|
| 10b | [Réduire l'espace de recherche](Planners-10b-LLM-Space-Reducer-Python.ipynb) | Proposer des familles d'opérations et une profondeur, puis laisser un programme déterministe essayer les compositions retenues. | Tableaux NumPy et composition de fonctions |

Le langage du carnet compte huit opérations, qui permettent de retourner une grille, de changer une couleur ou de recadrer une forme. Chaque choix de couleur comptant pour une instruction distincte, il offre 115 instructions possibles à chaque position. Pour une à quatre instructions, cela donne $115 + 115^2 + 115^3 + 115^4$, soit 176 434 840 programmes. La recherche exhaustive bornée résout les deux premières tâches après 400 puis 2 071 nœuds. Sur la troisième tâche, la recherche s'arrête lorsque son compteur passe à 15 001, au-delà du budget de 15 000 essais. L'estimation du temps qu'aurait pris l'énumération entière extrapole le débit observé : elle est de l'ordre d'une demi-heure dans l'exécution enregistrée.

Avec la sélection d'opérations enregistrée pour cette tâche, la recherche ne considère plus que 1 884 programmes possibles et trouve une réponse au 373ᵉ essai. La réduction est de quatre à six ordres de grandeur par rapport à cet espace complet, mais une bonne part vient de la profondeur retenue : à profondeur égale, le choix des primitives divise l'espace par 1,6, 101 et 814 selon la tâche.

Le modèle interrogé directement réussit lui aussi les trois tâches sur les exemples fournis. Le filtre est intéressant parce qu'on peut mesurer le travail laissé au solveur. S'il écarte une opération indispensable, la recherche limitée à ce sous-ensemble peut échouer alors qu'un programme existe.

**Exercice de licence avancée.** Voici les deux réponses à la troisième tâche. Lisez chaque ligne de gauche à droite.

| Origine | Opérations |
|---|---|
| Proposition directe | Garder la couleur 4, recadrer, retourner de haut en bas. |
| Recherche après sélection | Retourner de haut en bas, garder la couleur 4, recadrer. |

Les deux lignes appliquent les trois mêmes opérations dans un ordre différent. Dessinez une grille rectangulaire asymétrique et vérifiez que le masque de couleur et le rectangle qui entoure les cases conservées suivent le retournement. Traitez enfin le cas où la couleur 4 est absente.

<details>
<summary>Vérifier le raisonnement</summary>

Le masque de couleur agit indépendamment sur chaque case : retourner puis masquer revient à masquer puis retourner. Le rectangle minimal d'une grille retournée est le rectangle retourné : le recadrage commute lui aussi avec le retournement. On passe ainsi d'une ligne à l'autre. Si la couleur 4 est absente, le masque ne laisse que des zéros et `crop_content` rend ce tableau sans le modifier. Les deux programmes donnent alors une grille de zéros aux dimensions de départ.

</details>

### Les cases manquantes

Dans **12**, la perte affichée à la dixième époque vaut 14,02 et tombe à 2,12 à la cinquantième. Cette première boucle utilise des données synthétiques aléatoires. Pour savoir si une politique sait conduire un agent au but, passez à l'expérience distincte sur grille.

L'entraînement utilise quatorze cases de départ. Sur les quinze autres, la politique aléatoire arrive au but cinq fois, l'imitation neuf fois et la recherche en largeur quinze fois. Là où elle réussit, la politique apprise suit un chemin aussi court que le chemin optimal. Si l'on ne regarde que la longueur moyenne de ses réussites, les six échecs disparaissent de la comparaison. L'exemple ultérieur des blocs pose une autre limite. Les quatre prédictions correctes portent sur des exemples d'entraînement.

## Installation

- **10 et 10b.** Les sorties enregistrées permettent de suivre les expériences sans clé. Pour relancer les appels, vérifiez le client et la variable d'environnement de chaque section. Les paquets facultatifs figurent dans les [dépendances de la série](../requirements.txt). Le carnet 10b interroge le hub de modèles auto-hébergés du cours et lit `CLAUDISH_PROXY_KEY` ; sans elle, il omet les deux essais qui sollicitent le modèle. L'énumération bornée reste accessible. Le carnet 10 lit `OPENAI_API_KEY`, avec `OPENAI_BASE_URL` pour un point d'accès compatible tel qu'OpenRouter, et `ANTHROPIC_API_KEY` ; la traduction en PDDL et l'heuristique passent par le client Anthropic.
- **11.** Installez `unified-planning` avec `up-pyperplan` et `up-fast-downward`. Le C# appelle les objets Python dans .NET Interactive avec `pythonnet` 3.1.0 et le [chargeur de Python](../../../Config/PythonNetLoader.cs). Vérifiez les moteurs dans l'interpréteur choisi.
- **12.** Prévoyez NumPy, Matplotlib et PyTorch. L'expérience sur grille a été exécutée sur GPU (la sortie enregistrée affiche `Device: cuda`). La lecture suppose les heuristiques du carnet 05 et des notions d'apprentissage profond (réseaux de neurones, descente de gradient). Les sections sur les graphes et les noyaux prolongent la discussion sur la représentation des états.

## Pour aller plus loin — niveau Recherche

À budget égal, que devient le taux de réussite si l'on remet dans la recherche une opération écartée par le modèle ? Pour chaque tâche, conservez la sélection initiale, le nombre d'essais et une grille de contrôle absente des exemples. Un échec peut venir du filtre, de la limite d'essais ou de la manière dont on reconnaît une solution.

Le [cas de la rivière](../02-Classical/Planners-05c-Differentiel-Atteignabilite-Python.ipynb) permet d'étudier séparément les deux premières causes. Cette partie ne porte pas de formalisation propre ; la référence de la série est le lake [`planning_lean`](../planning_lean/), utilisé par les paliers [05b et 05c](../02-Classical/README.md#approfondissements-découverte) de la partie classique. L'[inventaire Lean](../LEAN_INVENTORY.md) conduit à la propriété complémentaire. Quand on élargit l'ensemble des plans admis par une relaxation, dans quelles conditions peut-on garantir que chaque solution d'origine reste disponible ?
