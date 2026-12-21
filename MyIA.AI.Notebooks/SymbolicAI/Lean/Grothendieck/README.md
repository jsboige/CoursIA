# Grothendieck dans Lean — comment recoller des données locales ?

[↑ Série Lean](../README.md) · [Parcours de notebooks](../../../README.md) · [Grothendieck en images](../Lean-15-Lean-Grothendieck-Visuel-Python.ipynb)

Deux points isolés, une lampe sur chacun. Depuis le premier point, vous voyez une lampe éteinte. Depuis le second, une lampe allumée. Les observations sont compatibles, puisque les deux observateurs n’ont aucun point en commun. Pourtant, si votre seul moyen de décrire la scène entière consiste à dire « tout est allumé » ou « tout est éteint », vous ne pourrez jamais raconter ce qu’ils ont vu.

**Que faut-il changer pour que les observations locales déterminent une description globale unique ?** On peut enrichir le langage des descriptions, examiner les conditions dans lesquelles deux observations se recoupent, puis se demander ce qui tient lieu de recouvrement quand on ne dispose même plus de points. C’est une manière d’entrer dans la géométrie de Grothendieck. La série fait le trajet dans les deux sens, d’un exemple que l’on peut épuiser sur papier jusqu’à une déclaration de Mathlib, puis de ses hypothèses jusqu’au petit exemple qui les rend nécessaires.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour partir du dessin**, essayez [le problème des deux lampes](#le-problème-des-deux-lampes). Les tables du 09 et du 10 se lisent sans connaître Lean. Une première visite en images est aussi disponible en [Python](../Lean-15-Lean-Grothendieck-Visuel-Python.ipynb) et en [C#](../Lean-15-Lean-Grothendieck-Visuel-CSharp.ipynb).
- **Pour apprendre à lire une preuve formelle**, suivez le [parcours principal](#parcours-principal--master). Une première pratique de Lean et les notions d’objet, de flèche et de fonction suffisent pour commencer. On introduit les schémas à partir des constructions rencontrées.
- **Pour expérimenter en algèbre**, rejoignez [les séries formelles](#des-coefficients-à-une-loi-de-groupe) ou [la croissance des espaces de polynômes](#deux-manières-de-compter). Le calcul de capacité demande de l’algèbre linéaire sur le corps à deux éléments.
- **Pour prolonger une enquête**, suivez [les germes jusqu’au complexe de Godement](#des-germes-au-complexe-de-godement), puis remontez les imports. Vous pourrez comparer le chemin d’une preuve et celui qu’emprunte le lecteur.

## Parcours principal — Master

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Catégories en Mathlib](GROTH-01-Categories-Mathlib-Lean.ipynb) | Construire une catégorie à deux objets. Faire agir sa flèche sur des nombres et vérifier les lois d’un foncteur. | Master | [Lire les axiomes](#le-fil-du-parcours--master) |
| 02 | [Hommage à Grothendieck](GROTH-02-Tribut-Python.ipynb) | Reconnaître la même idée de restriction dans les cribles, les faisceaux et la topologie de Zariski. | Master | [Le problème des deux lampes](#le-problème-des-deux-lampes) |
| 03 | [Atelier sur les sources](GROTH-03-Atelier-Python.ipynb) · [C#](GROTH-03-Atelier-CSharp.ipynb) | Retrouver la déclaration qui justifie un passage du cours, l’interroger depuis un autre langage et interpréter la réponse du compilateur. | Master | [Conditions de rejeu](#installation--pratique-tous-niveaux) |
| 04 | [Les énoncés dans Lean](GROTH-04-Companion-Lean.ipynb) | Passer du recollement à un égaliseur, puis des sections globales à la cohomologie de degré zéro. | Master | [Guide du projet Lean](grothendieck_lean/README.md) |

### Le fil du parcours — Master

Le 01 donne une signification très simple à une flèche. À sa source, placez les entiers naturels. À son but, les deux valeurs de vérité. À la flèche, associez la question « ce nombre est-il pair ? ». Le foncteur `P` répond `false` pour cinq et `true` pour huit. Pour mériter son nom de foncteur, il doit aussi respecter les identités et la composition. Cherchez les preuves de `map_id` et `map_comp` juste sous la définition.

Le carnet interroge ensuite Lean de trois façons. `#eval` calcule sur une entrée, `#check` donne le type d’une expression et `#print axioms` indique de quels axiomes dépend une déclaration. Dans la sortie du 01, la définition de la catégorie `catFleche` n’en demande aucun. Le foncteur `P` utilise `propext` et `Quot.sound`. La transformation naturelle identité `idNatP` fait aussi intervenir `Classical.choice`. Le changement de réponse invite à relire les constructions, y compris celles que l’on croyait immédiates.

La direction de la flèche prend tout son sens au 02. À une inclusion d’un petit ouvert dans un grand, on associe la **restriction** des données du grand ouvert vers le petit. Les flèches ont changé de sens. Cette manière d’attacher des données et des restrictions aux ouverts définit un *préfaisceau*. Aux étapes 03 et 04, gardez côte à côte [CategoryAndSites](grothendieck_lean/Grothendieck/CategoryAndSites.lean), [SchemesTour](grothendieck_lean/Grothendieck/SchemesTour.lean) et [ZariskiSite](grothendieck_lean/Grothendieck/ZariskiSite.lean). La notion abstraite de couverture y retrouve son origine géométrique.

## Approfondissements — Master et recherche

### Le problème des deux lampes

[09 — Sites et topologies](GROTH-09-Sites-Topologies-Python.ipynb) reprend l’espace discret formé par $a$ et $b$. Sur chaque singleton, on peut lire zéro ou un. Sur l’ouvert vide, il n’y a qu’une observation possible. Toute paire de lectures coïncide donc sur l’intersection. Dressez la table en réservant la dernière colonne pour une autre règle de description.

| En $a$ | En $b$ | Une valeur constante sur tout l’espace | Une fonction localement constante |
|---|---|---|---|
| 0 | 0 | 0 | $(0,0)$ |
| 0 | 1 | Impossible | $(0,1)$ |
| 1 | 0 | Impossible | $(1,0)$ |
| 1 | 1 | 1 | $(1,1)$ |

Le préfaisceau constant du carnet perd les deux scènes mixtes. Le faisceau constant les admet toutes, chacune d’une seule manière. Sur cet espace discret, toute fonction est localement constante. Dans cet exemple, la construction $F^+$ suffit déjà à obtenir le faisceau recherché. Pour comprendre pourquoi la construction générale peut exiger deux passages, ouvrez [PlusConstruction](grothendieck_lean/Grothendieck/PlusConstruction.lean) et [Sheafification](grothendieck_lean/Grothendieck/Sheafification.lean).

Le 09 permet aussi de quitter le langage des points. Dessinez une flèche $u\colon a\to b$ et les deux identités. Un *crible* sur $b$ est une famille de flèches d’arrivée $b$ stable par précomposition. Si elle contient l’identité de $b$, elle doit donc contenir $u$. Sur les quatre sous-ensembles possibles, trois seulement survivent. Pour décider ensuite quels cribles couvrent, on exige notamment que la couverture se conserve par image inverse. Le carnet affiche la flèche qui fait échouer une proposition de couverture.

Revenez maintenant à [SheafCondition](grothendieck_lean/Grothendieck/SheafCondition.lean). Dans `sheaf_iff_equalizer_arrows`, les deux flèches parallèles du diagramme indiquent les deux manières de restreindre les observations à un recoupement. L’égaliseur retient les familles pour lesquelles les deux résultats coïncident. Dire que les sections globales s’identifient à cet égaliseur, c’est demander exactement un recollement pour chaque famille compatible.

**Retrouver le passage du livre au code.** Le 09 commence son étude des sites par la définition [00V2](https://stacks.math.columbia.edu/tag/00V2) du chapitre 7 du Stacks Project. Allez jusqu’à [00ZA](https://stacks.math.columbia.edu/tag/00ZA). Pour la topologie canonique, les préfaisceaux représentables sont des faisceaux. Cherchez `subcanonical_canonical` dans [Subcanonical.lean](grothendieck_lean/Grothendieck/Subcanonical.lean), puis revenez à la définition de « sous-canonique ». Quelle partie du résultat cette instance fournit-elle ? Dans la sortie conservée, le carnet retrouve sur disque les dix déclarations de sa table de correspondance. Il affiche la ligne à lire pour chacune. Retrouver un nom est une première vérification, qui laisse encore à comparer les hypothèses et à compiler la preuve.

### Quand les observations ne séparent plus les sections

[10 — Tiges et faisceaux sur les espaces](GROTH-10-SheavesOnSpaces-Python.ipynb) ajoute un point $c$ dont le seul voisinage ouvert est l’espace entier. Un *germe* retient ce qui se passe au voisinage d’un point. La *tige* rassemble les germes en ce point. Le « préfaisceau fantôme » du carnet possède sur $\{a,b\}$ deux sections distinctes qui donnent les mêmes germes. Cette fois, le recollement existe et c’est l’unicité qui manque.

Suivez [la séparation](grothendieck_lean/Grothendieck/StalkSeparated.lean), puis [le recollement des germes](grothendieck_lean/Grothendieck/StalkGluing.lean). Dans [StalkCharacterization](grothendieck_lean/Grothendieck/StalkCharacterization.lean), `isSheaf_iff_germSeparated_and_germGluing` réunit les deux propriétés. Il faut prendre garde aux familles de germes que l’on demande de recoller. Elles doivent pouvoir se représenter localement par des sections.

Le [faisceau gratte-ciel](grothendieck_lean/Grothendieck/Skyscraper.lean) du 10 concentre ses valeurs en $a$. Pourquoi trouve-t-on aussi deux germes en $c$ ? Tout voisinage de $c$ contient $a$. En revanche, $b$ possède un voisinage qui évite $a$, et sa tige ne garde qu’une valeur. On vient de retrouver la clôture de $\{a\}$ en interrogeant les tiges.

Le 10 remonte au chapitre 6, dont les repères vont de [006A](https://stacks.math.columbia.edu/tag/006A) à [0H7I](https://stacks.math.columbia.edu/tag/0H7I). Pour refaire le calcul, partez de la définition [009A](https://stacks.math.columbia.edu/tag/009A), puis comparez le lemme [009B](https://stacks.math.columbia.edu/tag/009B) à `stalkIsoOfMemClosure` et `stalkIsoOfNotMemClosure`. On peut ainsi expliquer les deux valeurs de la table avant d’ouvrir `stalk_dichotomy`. Repérez aussi l’hypothèse qui écarte un objet terminal. Si les deux tiges possibles étaient indiscernables, comment reconnaître la clôture ?

### Des coefficients à une loi de groupe

[05 — Séries formelles multivariées](GROTH-05-MvPowerSeries-Lean.ipynb) propose un autre moyen de comprendre un objet par ses données élémentaires. Une série formelle est déterminée par ses coefficients. Pour calculer celui d’un monôme dans un produit, on somme les contributions des décompositions de son exposant. C’est le produit de Cauchy. Aucune valeur numérique des variables n’est nécessaire.

Dans $3+X_0X_1$, repérez le coefficient constant et celui du terme mixte. Substituez ensuite zéro aux variables. Le lemme `subst_zero_eq_C_constantCoeff` explique pourquoi il reste la constante. [06 — Groupes formels](GROTH-06-FormalGroups-Lean.ipynb) reprend la substitution pour écrire les lois de composition et l’identité. Commencez par [la loi additive](formal_groups_lean/FormalGroups/Additive.lean), puis cherchez dans [les morphismes](formal_groups_lean/FormalGroups/Hom.lean) les hypothèses qui rendent la composition licite. [Les itérés](formal_groups_lean/FormalGroups/Iterates.lean) conduisent à la question de la hauteur.

### Deux manières de compter

[05b — Croissance des algèbres](GROTH-05b-GelfandKirillov-Python.ipynb) · [C#](GROTH-05b-GelfandKirillov-CSharp.ipynb)

Combien d’expressions distinctes peut-on former avec $x$ et $y$ en autorisant les produits de longueur au plus deux, unité comprise ? Dans l’algèbre libre, on obtient sept mots. Dans l’anneau de polynômes, $xy$ et $yx$ se confondent et il reste six monômes. Les deux comptes coïncidaient encore au degré un. [Growth.lean](formal_groups_lean/FormalGroups/Growth.lean) démontre qu’ils restent strictement ordonnés dès le degré deux.

L’écart s’amplifie avec le degré $n$. Les nombres deviennent respectivement $2^{n+1}-1$ et $(n+1)(n+2)/2$. Le second a une croissance quadratique. Pourtant, si l’on estime l’exposant par le quotient des logarithmes de la dimension cumulée et de $n$, on lit encore 1,950 pour un million. La dimension de Gelfand–Kirillov porte sur le régime asymptotique. Cette lente convergence explique le danger d’interpréter une mesure finie comme une valeur interdite par un théorème.

### De la dimension à la capacité

[07 — La capacité](GROTH-07-Capacity-Python.ipynb) · [C#](GROTH-07-Capacity-CSharp.ipynb) · [Lean](GROTH-07-Capacity-Lean.ipynb)

Fixons un sous-espace $S$ contenant l’unité. On mesure ce que le produit par $S$ ajoute à un sous-espace $W$. Dans la pièce finie étudiée, on peut aussi chercher le plus petit défaut obtenu en agrandissant $U$ à l’intérieur de cette pièce.

$$
d_S(W)=\dim(SW)-\dim W,\qquad
\operatorname{cap}_S(U)=\min_{W\supseteq U} d_S(W).
$$

En une variable sur le corps à deux éléments, avec $S$ engendré par $1$ et $x$, tous les sous-espaces non nuls de la pièce de degré au plus trois donnent la même capacité. [07b — La capacité en relief](GROTH-07b-Capacity-Relief-Python.ipynb) et son [jumeau C#](GROTH-07b-Capacity-Relief-CSharp.ipynb) ajoutent une seconde variable. Pour $S$ engendré par $1,x,y$, comparez les espaces engendrés par $1,x,y$ et par $1,x,x^2$ dans la pièce de degré au plus deux. Ils ont même dimension, mais leurs capacités valent respectivement trois et quatre. Les figures permettent de suivre le bord des ensembles de monômes, puis de lire une coupe minimale dans un réseau de chemins.

Le 07b teste la sous-modularité du défaut et de la capacité sur 200 000 paires. Pour le **défaut**, le compagnon Lean du 07 mène à une preuve générale dans [Defect.lean](gkdim_lean/GKdim/Defect.lean). Dans une algèbre commutative sur un corps, pour les sous-espaces de dimension finie considérés et $1\in S$, elle donne

$$
d_S(U\cap V)+d_S(U+V)\leq d_S(U)+d_S(V).
$$

Lisez `defect_inter_add_defect_union_le` en cherchant les deux applications de la formule de Grassmann. Le produit par $S$ d’une intersection est inclus dans l’intersection des produits. C’est là que s’introduit l’inégalité.

### Un produit, deux réponses

[08 — Un énoncé faux dans un texte de référence](GROTH-08-Stacks-Enonce-Faux-Python.ipynb) · [C#](GROTH-08-Stacks-Enonce-Faux-CSharp.ipynb)

L’égalité $xy=yx$ revient avec une conséquence plus sévère. Le 08 reprend la version du lemme [09CF](https://stacks.math.columbia.edu/tag/09CF) étudiée dans le carnet. On prescrit les valeurs zéro sur $x$ et un sur $y$ pour une application soumise à la règle de Leibniz. Dans le bimodule choisi, les actions à gauche et à droite évaluent les polynômes en des points différents. La formule proposée donne alors un pour le mot $xy$ et zéro pour le mot $yx$.

Le système linéaire est compatible au degré un et devient incompatible au degré deux. Cette contradiction isole l’hypothèse à vérifier quand on prescrit les valeurs sur les générateurs. Pour juger une application ultérieure du lemme, il faut encore examiner si ses données particulières satisfont cette compatibilité.

## Installation — pratique, tous niveaux

Les sorties enregistrées permettent de commencer par la lecture. Pour exécuter les calculs, ouvrez les carnets depuis ce répertoire dans une copie du dépôt qui conserve les sous-dossiers Lean.

| Expérience | Environnement et portée |
|---|---|
| 05b, 07, 08, 09, 10 et 11 en Python | Python 3 et sa bibliothèque standard. Le 07 lit une source du projet, les 09 et 10 retrouvent les déclarations sur disque et le 11 appelle [l’analyseur des imports](../../../../scripts/lean/lemma_dependency_graph.py). |
| 07b en Python | NumPy et Matplotlib pour les calculs et les figures. |
| Variantes C# | Noyau `.net-csharp` de .NET Interactive. Les ateliers 03 et 07b utilisent .NET 9 et la bibliothèque standard sans paquet NuGet supplémentaire. Le 03 demande en plus les sources du projet et l’environnement Lean sous WSL. Le 07b dessine directement ses trois figures en SVG. |
| 02 et 03 en Python | Python appelle Lean par sous-processus. Le 02 prévoit aussi une installation native. Le 03 utilise WSL et la distribution Ubuntu. |
| 01, 04, 05, 06 et 07 en Lean | Noyau Lean, ici `lean4-wsl`. Construisez le projet correspondant avec Lake. Le 05 utilise directement Mathlib. |

Les archives locales du Stacks Project peuvent être indiquées par `STACKS_CH7_TEX` et `STACKS_CH6_TEX`. Le 11 cherche aussi les textes de Stephen Wolfram via `WOLFRAM_GISTEMENT`. Les carnets signalent les copies absentes et poursuivent les calculs disponibles.

Choisissez [grothendieck_lean](grothendieck_lean/README.md) pour le début du parcours, [formal_groups_lean](formal_groups_lean/README.md) pour les groupes formels ou [gkdim_lean](gkdim_lean/README.md) pour le 07. Depuis le répertoire du projet choisi, avec Elan installé, récupérez les dépendances compilées de Mathlib puis lancez la construction. Le premier passage demande du réseau et de l’espace disque. Les projets indiquent Lean 4.33.0 dans leurs fichiers `lean-toolchain`.

```bash
lake exe cache get
lake build
```

**Pour comparer les deux versions de l’atelier 03**, regardez le code de retour avant de lire les signatures. Les sorties Python montrent les réponses de Lean. Dans le carnet C# enregistré, Mathlib manque à l’environnement de compilation. Les extraits concernés renvoient le code 1 et les signatures présentées sont celles que l’on attendait. Les exercices laissés à compléter dans les carnets demandent eux aussi une vérification après modification.

## Pour aller plus loin — Recherche

### Des germes au complexe de Godement

Une section de faisceau détermine un germe en chaque point. Que gagne-t-on à autoriser **toutes** les familles de germes, y compris celles qui ne proviennent d’aucune section ? Pour un préfaisceau de groupes abéliens, [Godement.lean](grothendieck_lean/Grothendieck/Godement.lean) forme le produit des tiges sur chaque ouvert. Prolonger une telle famille à un ouvert plus grand devient facile. On attribue zéro aux nouveaux points. C’est la flasquité du faisceau obtenu.

Suivez ensuite deux tentatives. Dans [GodementResolution](grothendieck_lean/Grothendieck/GodementResolution.lean), répéter simplement l’application qui prend les germes donne sur les faisceaux un composé injectif. Pour construire un complexe, il faudrait que deux flèches successives aient un composé nul. [GodementCanonicalDiff](grothendieck_lean/Grothendieck/GodementCanonicalDiff.lean) fait donc passer la flèche suivante par le conoyau de la précédente. Cette opération envoie précisément à zéro ce qui venait d’être produit.

[GodementComplex](grothendieck_lean/Grothendieck/GodementComplex.lean) assemble les degrés et établit l’annulation de l’homologie en chaque tige en degré strictement positif. Prendre les sections sur un ouvert est une autre opération. Dans [SheafCohomology/Godement](grothendieck_lean/Grothendieck/SheafCohomology/Godement.lean), `godementZerothCohomologyIso` identifie la cohomologie de degré zéro sur un ouvert aux sections du faisceau sur cet ouvert. L’exactitude en chaque tige ne permet pas de déduire que toute cohomologie supérieure des sections disparaît. On retrouve ici, sous une forme plus riche, la question des deux lampes.

### Mesurer la structure de dépendance de nos propres lacs

[11 — Métamathématique empirique](GROTH-11-Metamathematique-Empirique-Python.ipynb) suit la chaîne d’imports qui part de l’index du projet, passe par `SheafCohomology.Godement` et se termine au module `Grothendieck.Godement`. Parcourez-la en sens inverse. Partez du produit des tiges, regardez [GodementFunctor](grothendieck_lean/Grothendieck/GodementFunctor.lean) le faire agir sur les morphismes, puis remontez vers la cohomologie. L’ordre dans lequel un auteur doit disposer les définitions se distingue alors de celui dans lequel un lecteur motivé par un résultat voudra les ouvrir.

Dans la sortie enregistrée du 11, la plus longue chaîne du premier projet traverse neuf modules, donc huit arêtes. On peut vérifier cette différence d’une unité en suivant la chaîne imprimée par le carnet. Voici les mesures de cette exécution pour comparer les projets à méthode égale.

| Projet analysé | Modules | Imports internes | Profondeur maximale |
|---|---:|---:|---:|
| [Géométrie de Grothendieck](grothendieck_lean/README.md) | 198 | 183 | 8 |
| [Groupes formels](formal_groups_lean/README.md) | 13 | 16 | 2 |
| [Dimension de Gelfand–Kirillov](gkdim_lean/README.md) | 7 | 4 | 1 |

La ligne `feuilles` de la première sortie vaut 139. Elle recense les modules qui n’importent aucun autre module du projet. Ils peuvent pourtant faire appel à Mathlib. Essayez de retirer l’index qui rassemble les imports et de recalculer la profondeur. Ce simple changement d’organisation peut raccourcir une chaîne sans qu’aucune preuve mathématique ait changé.

Une arête du graphe désigne l’import d’un module. Pour savoir si un théorème précis dépend d’un autre, il reste à examiner sa preuve. Comparez par exemple les hypothèses de `shortExact_godementCanonicalObj` au résultat d’annulation dans les tiges, défini dans le même module. Le premier part d’une suite exacte courte et suppose que l’application vers les familles de germes est un monomorphisme pour son terme de droite.

### Visiter Mathlib sans la réécrire

Le [guide du projet Grothendieck](grothendieck_lean/README.md) ouvre d’autres itinéraires parmi les déclarations de Mathlib et les résultats développés ici. La [correspondance entre topologies](grothendieck_lean/Grothendieck/TopologyDictionary.lean) permet de retrouver les cribles couvrants à partir d’un opérateur de clôture. Sur un autre terrain, [Monodromie](grothendieck_lean/Grothendieck/Monodromie.lean) suit une racine carrée le long d’un tour de l’origine. En partant de $1$, on revient en $-1$. L’exemple donne à voir un obstacle à un choix global continu de la racine.

### Un port assumé

Le [projet des groupes formels](formal_groups_lean/README.md) adapte les énoncés et les preuves de `Def_MvFormalGroup_BasicV2.lean` du dépôt [anthropics/fermats-last-theorem](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Definitions/Def_MvFormalGroup_BasicV2.lean). Le découpage progressif et les commentaires bilingues accompagnent le portage. La [notice](formal_groups_lean/NOTICE.md) et la [licence Apache-2.0](formal_groups_lean/LICENSE-Apache-2.0.txt) en précisent la provenance. Le module de comptage `Growth.lean` est un ajout de CoursIA.

### Un premier jalon, et ce qu’il ne dit pas

Dans [Core.lean](gkdim_lean/GKdim/Core.lean), les polynômes en une variable de degré au plus $n$ ont dimension $n+1$. Deux bornes établissent la croissance linéaire de cette fonction. Le [projet gkdim_lean](gkdim_lean/README.md) et la preuve sur le défaut donnent ainsi des points d’appui pour comprendre le théorème du trou de Smoktunowicz. Sous les hypothèses du 05b, pour une algèbre graduée de type fini sur un corps, sans diviseurs de zéro et de composante de degré zéro de dimension finie, la dimension de Gelfand–Kirillov ne peut être strictement comprise entre deux et trois. La preuve de ce théorème dépasse les résultats formalisés ici.

### Deux repères de provenance Stacks

On peut retrouver un énoncé sous deux noms sans que les déclarations aient la même portée. La source Axiom est épinglée au commit `5ed82d14634e8d9576bb844c7bd4e3da66d450e7`. Comparez [l’extrait conservé](../../../../scripts/lean/fixtures/stacks_adjoint_tags_excerpt.txt) et la [source sous licence Apache-2.0](https://github.com/AxiomMath/Stacks/blob/5ed82d14634e8d9576bb844c7bd4e3da66d450e7/LICENSE).

| Tag Stacks | Déclaration chez Axiom | Déclaration dans le projet | Ce que l’on compare |
|---|---|---|---|
| 0037 | [`Adjunction.mkOfHomEquiv`](https://github.com/AxiomMath/Stacks/blob/5ed82d14634e8d9576bb844c7bd4e3da66d450e7/StacksCore/CategoryTheory/AdjointFunctors.lean#L16) | [`Grothendieck/Adjunction.lean`](grothendieck_lean/Grothendieck/Adjunction.lean) · `homEquiv_family` | Construire l’adjonction depuis les équivalences entre ensembles de morphismes, ou extraire cette famille d’une adjonction donnée. |
| 0039 | [`Adjunction.leftAdjoint_preservesColimits`](https://github.com/AxiomMath/Stacks/blob/5ed82d14634e8d9576bb844c7bd4e3da66d450e7/StacksCore/CategoryTheory/AdjointFunctors.lean#L51) et [`Adjunction.rightAdjoint_preservesLimits`](https://github.com/AxiomMath/Stacks/blob/5ed82d14634e8d9576bb844c7bd4e3da66d450e7/StacksCore/CategoryTheory/AdjointFunctors.lean#L53) | [`Grothendieck/Adjunction.lean`](grothendieck_lean/Grothendieck/Adjunction.lean) · `leftAdjoint_preserves_colimits` et `rightAdjoint_preserves_limits` | Relier la conservation des colimites par un adjoint à gauche et des limites par un adjoint à droite aux cas finis cités par Axiom. |

Le [contrôle de provenance](../../../../scripts/lean/check_stacks_tag_provenance.py) vérifie la révision, les noms et les chemins. La comparaison mathématique des énoncés reste le travail du lecteur.

## Ressources — Tous niveaux

- Mac Lane et Moerdijk, *Sheaves in Geometry and Logic*, pour reprendre la construction d’un site et la condition de faisceau.
- [The Stacks Project](https://stacks.math.columbia.edu/), chapitres sur les faisceaux et les sites, et [documentation de Mathlib](https://leanprover-community.github.io/mathlib4_docs/) pour confronter le texte aux signatures.
- [Série Lean](../README.md) · [Retour aux notebooks](../../../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md).
