# Automata — Automates et langages formels

[↑ Hub Information et calcul](../README.md) · [Tous les notebooks](../../../README.md) · [Complexity : le coût du calcul](../Complexity/README.md)

Cette série part d'une machine très simple — un nombre fini d'états, aucune autre mémoire
que l'état courant — pour construire ensuite les langages qu'elle reconnaît, les expressions
qui les décrivent et les machines plus générales qui dépassent ses limites. Chaque notion est
**exécutée et confrontée à une référence indépendante**, plutôt que seulement énoncée : un
prédicat écrit sans automate (parité du nombre de `1`, `endswith('abb')`) pour le carnet 01,
le moteur d'expressions régulières du langage pour les conversions du carnet 02, et pour le
carnet 03 un prédicat de palindrome et une expansion directe de grammaire, qui vérifient
l'automate à pile du manuel sans partager son code.

Le fil rejoint directement les carnets de calculabilité et de complexité du hub : un automate
fini donne un exemple concret de machine dont le comportement peut être énuméré, minimisé et
comparé. Il sert aussi de socle aux automates symboliques, à l'apprentissage actif et aux
expressions régulières manipulées par les solveurs du dépôt.

La série héberge aussi la **sous-série GOL — Le Jeu de la Vie comme modèle de calcul**
(carnets GOL-01 à GOL-13, leur approfondissement GOL-08b et leur lac `conway_lean/`) : un
second terrain d'automates, cellulaire cette fois, où la règle B3/S23 se prouve en Lean, se
calcule, se synthétise et se mesure. Elle vivait sous `SymbolicAI/Lean/JeuDeLaVie/` et
rejoint Automata avec la réorganisation #29533.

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
5. **Simuler** un automate à pile — configurations `(q, w, γ)`, transitions `ε`, acceptation
   par état final ou par pile vide —, construire le PDA d'une grammaire et vérifier qu'il
   reconnaît exactement son langage, puis mesurer ce que coûte la devinette et ce que le
   déterminisme exige en retour.
6. **Simuler** une machine de Turing et distinguer ses quatre issues — accepter, rejeter,
   se bloquer faute de règle, épuiser un budget — puis expliquer comment une machine dont
   la table est figée peut en exécuter une autre en lisant sa description sur la bande.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture)
permet de choisir sa profondeur de lecture.

- **Vous découvrez** : suivez les numéros dans l'ordre. Le 01 construit la machine et ses
  trois opérations — reconnaître, déterminiser, minimiser ; le 02 montre qu'une expression
  régulière et un automate décrivent la même famille de langages, et ce que coûte le passage
  de l'une à l'autre ; le 03 ajoute la pile, la mémoire qui manquait au 01, et la construction
  qui transforme une grammaire en machine ; le 04 ajoute la bande infinie, les quatre verdicts d'une machine qui
  peut boucler, et la machine universelle qui prend un programme en donnée.
- **Vous préférez C#** : les carnets 01, 02 et 04 ont un jumeau .NET qui parcourt les mêmes
  exemples avec la seule bibliothèque standard (BCL) ; la section « Jumeaux Python et C# »
  dit ce qui coïncide d'un langage à l'autre.
- **Vous creusez** : les exercices de fin de carnet, puis la section « Approfondissements »,
  mènent aux limites des langages réguliers et aux séries du dépôt qui manipulent déjà des
  automates.
- **Vous voulez les automates cellulaires** : la sous-série GOL, plus bas, prend le Jeu de la
  Vie de Conway comme second terrain, de la règle B3/S23 jusqu'à la correction de Hashlife
  prouvée en Lean.

## Parcours principal — Découverte

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
| --- | --- | --- | --- | --- |
| 01 | [Automates finis : reconnaître, déterminiser, minimiser](Automata-01-AutomatesFinis-Python.ipynb) · [jumeau C#](Automata-01-AutomatesFinis-CSharp.ipynb) · [jumeau Rust](Automata-01-AutomatesFinis-Rust.ipynb) | AFD et AFN, epsilon-clôture, déterminisation de Rabin–Scott, minimisation de Hopcroft ; vérification exhaustive de l'AFD de parité et de l'AFN du suffixe `abb` contre un prédicat écrit sans automate, minimalité mesurée sur une présentation redondante. | Découverte ; Python ou C#, ensembles et dictionnaires. | Les exercices du carnet : écrire un AFD pour un langage donné, déterminiser un AFN avec epsilon-transitions, et montrer par un argument de discernabilité que `aⁿbⁿ` n'est pas régulier. |
| 02 | [Expressions régulières : le théorème de Kleene, dans les deux sens](Automata-02-ExpressionsRegulieres-Python.ipynb) · [jumeau C#](Automata-02-ExpressionsRegulieres-CSharp.ipynb) · [jumeau Rust](Automata-02-ExpressionsRegulieres-Rust.ipynb) | Arbre d'expression et construction de Thompson (de l'expression à l'AFN, deux états par nœud), élimination d'états (de l'automate à l'expression), aller-retour vérifié mot par mot contre le moteur d'expressions régulières du langage ; coût mesuré sur deux familles paramétrées, l'explosion de la déterminisation et l'effet de l'ordre d'élimination. | Découverte ; après 01. | Les exercices du carnet : construire l'automate de `(ab\|c)*a`, éliminer les états d'un AFD à la main, et expliquer pourquoi l'ordre d'élimination change la taille de l'expression. |
| 03 | [Automates à pile et langages algébriques : le lien avec l'analyse syntaxique](Automata-03-AutomatesPile-Python.ipynb) · [jumeau Rust](Automata-03-AutomatesPile-Rust.ipynb) · [jumeau C#](Automata-03-AutomatesPile-CSharp.ipynb) | Le PDA du manuel (Hopcroft–Motwani–Ullman, chapitre 6) : configurations `(q, w, γ)` sommet de pile à gauche, transitions `ε`, les deux critères d'acceptation — par état final et par pile vide ; le PDA de `L_wwr` de l'exemple 6.2 vérifié sur 511 mots contre un prédicat de palindrome écrit sans automate (31 acceptés, zéro divergence), et sa variante fautive qui mélange les règles (105 mots acceptés à tort) ; la construction grammaire → PDA du §6.3.1 confrontée à une expansion directe de la grammaire (73 mots testés, 52 mots produits, zéro divergence dans les deux sens) ; les deux conditions du déterminisme mesurées sur le PDA du manuel (6 conflits) et sur un PDA à marqueur central (aucun). | Découverte ; après 01 (aucune dépendance à 02 ni à 04). | Les exercices du carnet : construire le PDA de `aⁿbⁿ`, transformer le PDA de l'exemple 6.2 en un PDA acceptant par pile vide, et mesurer le déterminisme de trois automates. |
| 04 | [Machines de Turing : décider, simuler, et la machine universelle](Automata-04-MachinesDeTuring-Python.ipynb) · [jumeau C#](Automata-04-MachinesDeTuring-CSharp.ipynb) · [jumeau Rust](Automata-04-MachinesDeTuring-Rust.ipynb) | Le modèle de la bande inférieure avec ses **quatre verdicts** — accepté, rejeté, **bloqué** (aucune règle applicable) et budget épuisé, trois choses qu'un booleen de reconnaissance confond ; décision de `aⁿbⁿ` en deux phases, avec la loi de coût `2n² + 6n + 3` établie sur `n ≤ 8` puis vérifiée hors échantillon (`n = 20` : 923 pas prédits, 923 mesurés) ; la **machine universelle**, dont la table est figée et qui lit le programme encodé sur sa bande — accord 15/15 avec le simulateur par une voie de code indépendante ; la réfutation expérimentale d'un décideur borné, qui se trompe dès qu'on lui donne un budget trop court. | Découverte ; après 01 (aucune dépendance à 02 ni à 03). | Les exercices du carnet : décider `#a = #b` quel que soit l'ordre, mesurer le coût d'un rejet qui dépend de l'endroit où la machine abandonne, et constater que la détection de cycle ne décide pas l'arrêt (une machine qui fuit ne répète aucune configuration). |
| 05 | [Transducteurs pondérés : choisir un chemin, pas seulement accepter un mot](Automata-05-TransducteursPonderes-Python.ipynb) · [jumeau Rust](Automata-05-TransducteursPonderes-Rust.ipynb) · [jumeau C#](Automata-05-TransducteursPonderes-CSharp.ipynb) | Transduction pondérée dans le semi-anneau tropical ; composition par raccordement des étiquettes intermédiaires ; rescoring d'un treillis à quatre hypothèses par un modèle de langue, qui change le meilleur chemin de `he red` à `he read`. | Découverte ; après 01, sans dépendance à 02–04. | Les exercices du carnet : construire une variante lexicale, composer deux transducteurs et modifier un coût acoustique pour changer le classement du treillis. |

## Sous-série GOL — Le Jeu de la Vie comme modèle de calcul

Sous-série de la série Automata consacrée au Jeu de la Vie de Conway, dans la filière
« automates cellulaires et calcul » de l'EPIC #1647 (hommages à Conway). Elle regroupe les
carnets qui étaient numérotés `Lean-16b` à `Lean-16j` avant la réorganisation #20204, puis
les deux carnets Life de la série GameTheory (`20d`, `20e` — Loi II et perplexité
structurelle), en une marche d'escalier autonome entre `Lean-16` (l'homme et l'œuvre) et
les ponts vers le libre arbitre et la théorie des nœuds ; FRACTRAN, l'autre invention
computationnelle de Conway, amène la marche à GOL-10, et la face **mesurée** de l'émergence
(« vie dans la vie ») la prolonge en GOL-11 ; GOL-12 ouvre un second terrain, celui des
**règles de réécriture sur hypergraphes**, où l'on mesure l'espace multiway et le graphe
causal ; GOL-13 passe des dépendances causales aux dépendances entre modules et théorèmes
d'un corpus de preuves. Les carnets vivaient sous `SymbolicAI/Lean/JeuDeLaVie/` avec leur
lac `conway_lean/` ; la réorganisation #29533 les a déplacés ici.

**Le geste de la sous-série** : faire gravir au Jeu de la Vie « l'échelle des
témoins » — de la règle elle-même jusqu'à la correction d'un algorithme Hashlife
prouvée en Lean — en gardant chaque barreau exécutable : un carnet, un moteur réel
(kernel natif Lean, Golly, RLE, hashlife Python), zéro substitution dégradée.

### Parcours GOL

| # | Notebook | Ce qu'on y apprend | Outil |
|---|----------|----------------|-------|
| GOL-01 | [GOL-01-Regles-Vie-Lean-Python](GOL-01-Regles-Vie-Lean-Python.ipynb) | La règle B3/S23 comme fonction de la grille, puis sa preuve en Lean — la source unique de vérité de la sous-série | `python3-lean` |
| GOL-02 | [GOL-02-Golly-Python](GOL-02-Golly-Python.ipynb) | Les trois piliers de Conway en images : formats RLE et explorations, avec Golly comme compagnon (HashLife présenté, non exécuté) | `python3` + Golly |
| GOL-03 | [GOL-03-Vie-Lean](GOL-03-Vie-Lean.ipynb) | Le Jeu de la Vie **calculé par le noyau Lean** : représentation de la grille, règle, moteur d'évolution, configurations stables et oscillateurs | `lean4-wsl` |
| GOL-04 | [GOL-04-Canons-Python](GOL-04-Canons-Python.ipynb) | Reconnaître un motif par sa période et son transitoire, puis le générer par recherche bornée — le canon comme témoin vérifié | `python3` |
| GOL-05 | [GOL-05-Pattern-Tour-Lean](GOL-05-Pattern-Tour-Lean.ipynb) | La tournée des motifs : parcourir les déclarations du lake `conway_lean` et les interroger une à une | `lean4-wsl` |
| GOL-06 | [GOL-06-Translateur-Life-Python](GOL-06-Translateur-Life-Python.ipynb) · [jumeau C#](GOL-06-Translateur-Life-CSharp.ipynb) · [jumeau Rust](GOL-06-Translateur-Life-Rust.ipynb) | Synthétiser un translateur de Life sur grille bornée — la construction elle-même, sans son certificat | `python3-lean` |
| GOL-07 | [GOL-07-Hashlife-Correctness-Lean](GOL-07-Hashlife-Correctness-Lean.ipynb) | La correction de Hashlife **comme théorème Lean** : l'algorithme et sa preuve dans le même carnet | `lean4-wsl` |
| GOL-08 | [GOL-08-Loi-II-Translateur-Life-Python](GOL-08-Loi-II-Translateur-Life-Python.ipynb) · [jumeau Rust](GOL-08-Loi-II-Translateur-Life-Rust.ipynb) | La Loi II sur substrat Life : synthétiser un translateur, et scopé son certificat d'impossibilité — [approfondissement GOL-08b](#autour-de-gol-08--formaliser-le-certificat) | `python3` |
| GOL-09 | [GOL-09-Perplexite-Structurelle-Hashlife-Python](GOL-09-Perplexite-Structurelle-Hashlife-Python.ipynb) | La perplexité structurelle Hashlife, mesure de la taille comprimée des trajectoires et du coût en temps (exposant α HashLife) | `python3` |
| GOL-10 | [GOL-10-Fractran-Python](GOL-10-Fractran-Python.ipynb) · [jumeau Rust](GOL-10-Fractran-Rust.ipynb) · [jumeau C#](GOL-10-Fractran-CSharp.ipynb) | Calculer avec des fractions : registres premiers, Fibonacci, Collatz et compilation de machines de Minsky ; **§ 5 bis** : densité positive Collatz en Lean (`AxiomMath/CollatzPositiveDensity`) — *mesure finie* (≈ 1 des `n < 10⁴` convergent) vs *garantie asymptotique* (minorant `⌊N/2^2^2^163⌋` = 0 à toute échelle accessible) | `python3` |
| GOL-11 | [GOL-11-Vie-dans-la-vie-Python](GOL-11-Vie-dans-la-vie-Python.ipynb) · [jumeau Rust](GOL-11-Vie-dans-la-vie-Rust.ipynb) | L'émergence **mesurée** : la chute du bruit d'un champ aléatoire vers un régime vivant persistant et reproductible | `python3` |
| GOL-12 | [GOL-12-Hypergraphe-Physique-Python](GOL-12-Hypergraphe-Physique-Python.ipynb) | Le **modèle de physique** sur un second terrain : la réécriture d'hypergraphes, l'espace multiway mesuré comme non réductible, et le graphe causal reconstruit depuis le registre de jetons | `python3` |
| GOL-13 | [GOL-13-Metamathematique-Empirique-Python](GOL-13-Metamathematique-Empirique-Python.ipynb) | Le réseau de preuves comme objet d'étude : imports du lac Conway, petit graphe de théorèmes, frontière entre mesure et intelligibilité | `python3` |

### Comment lire la sous-série GOL

La marche est une **échelle des témoins** : GOL-01 pose la règle, GOL-02 et GOL-03 la font tourner (en images d'un côté, au noyau Lean de l'autre), GOL-04 à GOL-06 montrent ce que l'on sait reconnaître, générer et translater, GOL-07 monte d'un cran en prouvant la correction de l'algorithme, GOL-08 et son approfondissement scellent l'impossibilité, GOL-09 mesure le coût, GOL-10 change de formalisme (FRACTRAN), GOL-11 mesure
l'émergence, GOL-12 change de **substrat** : de la grille à l'hypergraphe, pour y
mesurer le multiway et la causalité ; GOL-13 observe le corpus de preuves lui-même,
sans confondre imports de fichiers et dépendances de théorèmes.

Trois portes d'entrée :

- **l'image** — GOL-02 seul, avec Golly, pour voir les trois piliers ;
- **le noyau** — GOL-03 puis GOL-05, pour qui veut la règle et les motifs *résolus* par Lean ;
- **la preuve d'algorithme** — GOL-07 (correction de Hashlife) est le sommet de l'échelle, et se lit après GOL-01 et GOL-03.

GOL-08 s'adresse à qui veut la Loi II ; son prolongement GOL-08b (le certificat d'impossibilité en théorèmes du lac) est listé plus bas, sous « Autour de GOL-08 ».

Les voisins hors sous-série : [Lean-16](../../../SymbolicAI/Lean/Lean-16-Conway-Homme-et-Oeuvre-Lean-Python.ipynb)
(l'homme et l'œuvre, en amont), [Lean-16b](../../../SymbolicAI/Lean/Lean-16b-Conway-FRACTRAN-Lean.ipynb)
(FRACTRAN sur kernel Lean natif, dont GOL-10 est le compagnon Python) et [Lean-13e](../../Physique/InformationQuantique/Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python.ipynb) (libre arbitre),
puis [Lean-17](../../../SymbolicAI/Lean/Lean-17-Conway-Bridge-to-Knots-Python.ipynb) (pont vers les nœuds).
Côté GameTheory, le chemin minimal (escalier Metajeux) précède GOL-08 :
[Metajeux-04](../../../GameTheory/Metajeux/Metajeux-04-Chemin-Minimal-Robinson-Goforth-Python.ipynb).
Le carnet d'escalier qui survole la sous-série est
[Lean-39-Capstone-GOL-Python](../../../SymbolicAI/Lean/Lean-39-Capstone-GOL-Python.ipynb).

### Autour de GOL-08 — formaliser le certificat

| Extension | Notebook | Ce qu'elle ajoute | Prérequis en plus | Outil |
|-----------|----------|------------------|-------------------|-------|
| GOL-08b | [GOL-08b-Certificat-Translateur-Lean](GOL-08b-Certificat-Translateur-Lean.ipynb) | Le variant `-b` annoncé par GOL-08 : témoin, impossibilité et frontière de famille en théorèmes du lake (`Conway.Life.Translateur`) | [GOL-08](GOL-08-Loi-II-Translateur-Life-Python.ipynb) : synthèse Python et certificat d'impossibilité scopé à une famille finie | `lean4-wsl` |

### Conventions de la sous-série GOL

- Documentation primaire en **français** ; code en français ou en anglais.
- Chaque carnet porte **au moins trois exercices** non résolus, stubs sans erreur
  volontaire (règle C.1, #2161) : `pass`, `return None` ou message — jamais
  `raise NotImplementedError`.
- Les carnets sont committés **avec leurs sorties** (règle C.2) : une cellule
  modifiée est re-exécutée avant commit.
- Le versant preuves vit dans le lake [`conway_lean`](conway_lean/) — les
  carnets invoquent ses modules, ils ne les réimplémentent pas.

## Jumeaux Python et C#

Chaque carnet de la série Automata existe en Python et en C# (.NET Interactive, BCL uniquement), **à
l'exception d'Automata-03 et d'Automata-05**, dont le jumeau C# reste à écrire. Les carnets 01 à 04
ont aussi un jumeau Rust. Dans la sous-série GOL, seul GOL-10 a un jumeau Rust
([GOL-10-Fractran-Rust.ipynb](GOL-10-Fractran-Rust.ipynb)) : les autres carnets sont Python ou Lean.
Là où les deux versions existent, elles suivent le même
plan, les mêmes exemples et les mêmes exercices ; seules les références externes changent de
bibliothèque. L'implémentation pédagogique est écrite à partir de zéro ; elle ne prétend pas
remplacer une bibliothèque d'automates de production.

Le **jumeau Rust** d'Automata-02 ([Automata-02-ExpressionsRegulieres-Rust.ipynb](Automata-02-ExpressionsRegulieres-Rust.ipynb)) reprend le plan et les exemples du carnet
Python. Au lieu de la bibliothèque `re`, il apporte un mini-moteur d'expressions régulières
écrit dans le carnet, et ses sorties sont confrontées à celles du carnet Python, cellule par
cellule.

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

La série Automata n'a pas encore de carnets d'approfondissement repérés par une lettre. Les
prolongements passent par les exercices de fin de carnet, puis par les séries du dépôt qui
prennent le même objet sous un autre angle — chaque carnet les présente dans sa
section « Ce que le dépôt fait déjà ». La sous-série GOL a, elle, son approfondissement
repéré par une lettre : GOL-08b, sous « Autour de GOL-08 ».

- **La limite des automates finis** : le dernier exercice d'Automata-01 montre que deux
  préfixes `aⁱ` et `aʲ` de `aⁿbⁿ` sont discernables, donc qu'aucune mémoire finie ne
  reconnaît ce langage. Automata-03 prend cette limite à mi-chemin : une pile suffit à
  reconnaître le langage `w wᴿ` que le 01 laisse hors de portée, et la construction
  grammaire → PDA du §6.3.1 du manuel fait le lien avec l'analyse syntaxique. Automata-04
  reprend `aⁿbⁿ` là où la pile s'arrête et le décide avec une bande.
- **Le coût de la conversion** : le dernier exercice d'Automata-02 demande d'expliquer, à
  partir de la règle d'élimination `R(qᵢ, s) R(s, s)* R(s, pⱼ)`, pourquoi la taille de
  l'expression croît linéairement dans un ordre et double à peu près à chaque pas dans
  l'autre.
- **L'indécidabilité, mesurée puis raisonnée** : Automata-04 sépare les deux — la perte
  concrète d'un décideur borné se mesure (un budget de 100 pas rend « ne s'arrête pas » sur
  un mot qui s'arrête au pas 179), tandis que le théorème de l'arrêt se démontre et ne
  s'exécute pas. La série [Complexity](../Complexity/README.md) pousse cette frontière plus
  loin, jusqu'aux machines dont on ne peut pas prouver dans un système donné qu'elles
  s'arrêtent.
- **Les routes voisines** : Automata-02 présente trois autres manières de manipuler une
  expression régulière dans le dépôt — comme contrainte décidée par un solveur, comme
  automate symbolique, comme objet algébrique formalisé (voir « Liens avec les séries
  existantes »).
- **Du fini au cellulaire** : la sous-série GOL passe de l'automate à nombre fini d'états à
  l'automate cellulaire infini ; GOL-07 y prouve en Lean la correction de Hashlife, et
  GOL-12 étend la réécriture aux hypergraphes.

## Progression

La série se lit dans l'ordre numérique. **Automata-01** est autonome : seules les collections
et itérateurs du langage choisi sont nécessaires. **Automata-02** ne suppose que ses
définitions (AFD, AFN, epsilon-transition) et apporte le pont entre les deux notations.
**Automata-03** ne suppose que le 01 : il ajoute la pile, mesure ce qu'elle rend possible
(`L_wwr`, la construction d'une grammaire en PDA) et ce qu'elle coûte (la devinette, donc le
non-déterminisme). **Automata-04** ne dépend que du 01 : il reprend `aⁿbⁿ`, que le 01 laisse
hors de portée d'un automate fini. Restent à écrire les carnets 06 (automates d'arbres) et 07
(synthèse) de la trame de l'EPIC [#27158](https://github.com/jsboige/CoursIA/issues/27158), ainsi
que les jumeaux C# des carnets 03 et 05. De là, la série rejoint
[Complexity-01](../Complexity/Complexity-01-StepCounting-Python.ipynb), qui ajoute une bande
à la machine et compte ses pas.

La sous-série GOL se lit selon sa propre échelle des témoins (voir « Comment lire la
sous-série GOL ») : GOL-01 est la source de vérité de la règle ; GOL-07 se lit après GOL-01
et GOL-03 ; GOL-08 et GOL-08b se lisent ensemble.

## Liens avec les séries existantes

- [Complexity](../Complexity/README.md) : machines, coût du calcul et frontières de la
  calculabilité ; les automates finis fournissent ici le premier modèle exécutable.
- [Search-10 — automates symboliques](../../../Search/Part1-Foundations/Search-10-SymbolicAutomata-Python.ipynb)
  : généraliser les transitions à des prédicats.
- [SL-10 — apprentissage actif d'automates](../../../ML/ApprentissageSymbolique/SL-10-ActiveAutomataLearning-Python.ipynb)
  : apprendre un AFD par requêtes plutôt que le donner explicitement.
- [Lean-14 — finitude et dérivées](../../../SymbolicAI/Lean/Lean-14-Finiteness-Derivatives-Lean-Python.ipynb)
  : la route algébrique des dérivées de Brzozowski et son pendant formel.
- [Z3-04 — chaînes et regex](../../../SymbolicAI/SolveursSMT/Z3/Z3-04-Strings-Regex-Python.ipynb) : le
  même objet, mais comme contrainte que le solveur décide plutôt que comme programme qu'on
  exécute — le pendant symbolique des conversions d'`Automata-02`.
- [Lean-16](../../../SymbolicAI/Lean/Lean-16-Conway-Homme-et-Oeuvre-Lean-Python.ipynb),
  [Lean-16b](../../../SymbolicAI/Lean/Lean-16b-Conway-FRACTRAN-Lean.ipynb),
  [Lean-13e](../../Physique/InformationQuantique/Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python.ipynb),
  [Lean-17](../../../SymbolicAI/Lean/Lean-17-Conway-Bridge-to-Knots-Python.ipynb),
  [Lean-39 — capstone GOL](../../../SymbolicAI/Lean/Lean-39-Capstone-GOL-Python.ipynb) : les carnets
  Lean voisins de la sous-série GOL (l'homme et l'œuvre, FRACTRAN sur kernel Lean, libre
  arbitre, pont vers les nœuds, escalier de survol).
- [Metajeux-04](../../../GameTheory/Metajeux/Metajeux-04-Chemin-Minimal-Robinson-Goforth-Python.ipynb) :
  l'escalier Metajeux (chemin minimal) qui précède GOL-08.

[Retour au hub](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
