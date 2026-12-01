# Automata — Automates et langages formels

[↑ Hub Information et calcul](../README.md) · [Tous les notebooks](../../README.md) · [Complexity : le coût du calcul](../Complexity/README.md)

Cette série part d'une machine très simple — un nombre fini d'états, aucune autre mémoire
que l'état courant — pour construire ensuite les langages qu'elle reconnaît, les expressions
qui les décrivent et les machines plus générales qui dépassent ses limites. Chaque notion est
**exécutée et confrontée à une référence indépendante**, plutôt que seulement énoncée : un
prédicat écrit sans automate (parité du nombre de `1`, `endswith('abb')`) pour le carnet 01,
le moteur d'expressions régulières du langage pour les conversions du carnet 02.

Le fil rejoint directement les carnets de calculabilité et de complexité du hub : un automate
fini donne un exemple concret de machine dont le comportement peut être énuméré, minimisé et
comparé. Il sert aussi de socle aux automates symboliques, à l'apprentissage actif et aux
expressions régulières manipulées par les solveurs du dépôt.

## Objectifs d'apprentissage

À l'issue de la série, vous serez capable de :

1. **Reconnaître** un mot avec un automate déterministe ou non déterministe, y compris avec
   des epsilon-transitions.
2. **Déterminiser** un AFN par la construction des sous-ensembles de Rabin–Scott et mesurer
   que son langage est préservé.
3. **Minimiser** un AFD par l'algorithme de Hopcroft et relier les classes obtenues à
   l'unicité de Myhill–Nerode.
4. **Passer** entre automates et expressions régulières dans les deux sens (théorème de
   Kleene), mesurer ce que coûte chaque conversion, puis reconnaître les limites des
   langages réguliers avant d'aborder machines de Turing et décidabilité.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture)
permet de choisir sa profondeur de lecture.

- **Vous découvrez** : suivez les numéros dans l'ordre. Le 01 construit la machine et ses
  trois opérations — reconnaître, déterminiser, minimiser ; le 02 montre qu'une expression
  régulière et un automate décrivent la même famille de langages, et ce que coûte le passage
  de l'une à l'autre.
- **Vous préférez C#** : chaque carnet a un jumeau .NET qui parcourt les mêmes exemples avec
  la seule bibliothèque standard (BCL) ; la section « Jumeaux Python et C# » dit ce qui
  coïncide d'un langage à l'autre.
- **Vous creusez** : les exercices de fin de carnet, puis la section « Approfondissements »,
  mènent aux limites des langages réguliers et aux séries du dépôt qui manipulent déjà des
  automates.

## Parcours principal — Découverte

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
| --- | --- | --- | --- | --- |
| 01 | [Automates finis : reconnaître, déterminiser, minimiser](Automata-01-AutomatesFinis-Python.ipynb) · [jumeau C#](Automata-01-AutomatesFinis-CSharp.ipynb) | AFD et AFN, epsilon-clôture, déterminisation de Rabin–Scott, minimisation de Hopcroft ; vérification exhaustive de l'AFD de parité et de l'AFN du suffixe `abb` contre un prédicat écrit sans automate, minimalité mesurée sur une présentation redondante. | Découverte ; Python ou C#, ensembles et dictionnaires. | Les exercices du carnet : écrire un AFD pour un langage donné, déterminiser un AFN avec epsilon-transitions, et montrer par un argument de discernabilité que `aⁿbⁿ` n'est pas régulier. |
| 02 | [Expressions régulières : le théorème de Kleene, dans les deux sens](Automata-02-ExpressionsRegulieres-Python.ipynb) · [jumeau C#](Automata-02-ExpressionsRegulieres-CSharp.ipynb) | Arbre d'expression et construction de Thompson (de l'expression à l'AFN, deux états par nœud), élimination d'états (de l'automate à l'expression), aller-retour vérifié mot par mot contre le moteur d'expressions régulières du langage ; coût mesuré sur deux familles paramétrées, l'explosion de la déterminisation et l'effet de l'ordre d'élimination. | Découverte ; après 01. | Les exercices du carnet : construire l'automate de `(ab\|c)*a`, éliminer les états d'un AFD à la main, et expliquer pourquoi l'ordre d'élimination change la taille de l'expression. |

## Jumeaux Python et C#

Chaque carnet existe en Python et en C# (.NET Interactive, BCL uniquement). Les deux versions
suivent le même plan, les mêmes exemples et les mêmes exercices ; seules les références
externes changent de bibliothèque. L'implémentation pédagogique est écrite à partir de zéro ;
elle ne prétend pas remplacer une bibliothèque d'automates de production.

- **Automata-01** : les deux carnets vérifient 2047 mots sur `{0,1}` pour l'AFD de parité et
  1023 mots sur `{a,b}` pour l'AFN du suffixe `abb`, avec zéro divergence contre les
  références externes. La minimisation du cycle redondant produit deux classes dans les deux
  langages.
- **Automata-02** : les deux carnets construisent et déconstruisent les mêmes automates — 20
  états d'AFN pour `(a|b)*abb` (deux par nœud), 5 états d'AFD après déterminisation et 4
  classes d'états équivalents, 127 mots acceptés sur 1023. Les deux expressions produites par
  élimination d'états (`0*|0*1(0|10*1)*10*` et `1*00*1(0|1)*`) coïncident à l'identique, de
  même que les deux tables de coût : 513 états d'AFD pour `n = 8` dans la famille
  `(a|b)*a(a|b)^n`, dont l'AFD minimal a `2^(n+1)` états, et, pour `n = 6` dans la famille
  « suffixe `aⁿ` », 44 nœuds d'expression quand on élimine dans l'ordre inverse contre 634
  dans l'ordre naturel. L'oracle externe diffère par la bibliothèque (`re.fullmatch` d'un
  côté, `Regex.IsMatch` ancré de l'autre) ; les verdicts, eux, coïncident mot pour mot.

## Approfondissements — Licence et Recherche

La série n'a pas encore de carnets d'approfondissement repérés par une lettre. Les
prolongements passent par les exercices de fin de carnet, puis par les séries du dépôt qui
prennent le même objet sous un autre angle — chaque carnet les présente dans sa
section « Ce que le dépôt fait déjà ».

- **La limite des automates finis** : le dernier exercice d'Automata-01 montre que deux
  préfixes `aⁱ` et `aʲ` de `aⁿbⁿ` sont discernables, donc qu'aucune mémoire finie ne
  reconnaît ce langage. C'est la porte vers les automates à pile, que la progression annonce.
- **Le coût de la conversion** : le dernier exercice d'Automata-02 demande d'expliquer, à
  partir de la règle d'élimination `R(qᵢ, s) R(s, s)* R(s, pⱼ)`, pourquoi la taille de
  l'expression croît linéairement dans un ordre et double à peu près à chaque pas dans
  l'autre.
- **Les routes voisines** : Automata-02 présente trois autres manières de manipuler une
  expression régulière dans le dépôt — comme contrainte décidée par un solveur, comme
  automate symbolique, comme objet algébrique formalisé (voir « Liens avec les séries
  existantes »).

## Progression

La série se lit dans l'ordre numérique. **Automata-01** est autonome : seules les collections
et itérateurs du langage choisi sont nécessaires. **Automata-02** ne suppose que ses
définitions (AFD, AFN, epsilon-transition) et apporte le pont entre les deux notations. Les
positions suivantes traiteront les automates à pile et les grammaires, puis les machines de
Turing et la décidabilité, selon la progression de l'EPIC
[#27158](https://github.com/jsboige/CoursIA/issues/27158) ; c'est là que la série rejoindra
[Complexity-01](../Complexity/Complexity-01-StepCounting-Python.ipynb), qui ajoute une bande
à la machine et compte ses pas.

## Liens avec les séries existantes

- [Complexity](../Complexity/README.md) : machines, coût du calcul et frontières de la
  calculabilité ; les automates finis fournissent ici le premier modèle exécutable.
- [Search-10 — automates symboliques](../../Search/Part1-Foundations/Search-10-SymbolicAutomata.ipynb)
  : généraliser les transitions à des prédicats.
- [SL-10 — apprentissage actif d'automates](../../SymbolicAI/SymbolicLearning/SL-10-ActiveAutomataLearning-Python.ipynb)
  : apprendre un AFD par requêtes plutôt que le donner explicitement.
- [Lean-14 — finitude et dérivées](../../SymbolicAI/Lean/Lean-14-Finiteness-Derivatives.ipynb)
  : la route algébrique des dérivées de Brzozowski et son pendant formel.
- [Z3-04 — chaînes et regex](../../SymbolicAI/SMT/Z3-API/Z3-04-Strings-Regex-Python.ipynb) : le
  même objet, mais comme contrainte que le solveur décide plutôt que comme programme qu'on
  exécute — le pendant symbolique des conversions d'`Automata-02`.

[Retour au hub](../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md)
