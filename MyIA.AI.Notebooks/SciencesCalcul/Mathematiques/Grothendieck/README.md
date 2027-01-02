# Grothendieck dans Lean — catégories, sites, faisceaux et séries formelles

[↑ Série Lean](../../../SymbolicAI/Lean/README.md) · [Parcours de notebooks](../../../README.md)

Que peut-on lire directement dans un noyau de preuve ? Cette sous-série de la série
[Lean](../../../SymbolicAI/Lean/README.md) prend l'appareil catégorique que Mathlib met à disposition et le
parcourt par la source : catégories, foncteurs, transformations naturelles et adjonctions,
puis cribles, topologies, faisceaux et schémas, enfin séries formelles et groupes formels.
Les carnets natifs importent les modules de Mathlib et les lacs du dossier — ils ne les
réimplémentent pas — et livrent leurs résultats sous forme de sorties committées :
`#check`, `#print axioms`, `#eval`. Les carnets Python calculent ce qui se compte et lisent
les sources Lean depuis le disque.

Le parcours ne demande aucune connaissance préalable de géométrie algébrique. GROTH-02
suppose une familiarité avec Lean 4 et Mathlib et les notions de base de la théorie des
catégories (objet, morphisme, foncteur, transformation naturelle) ; GROTH-07 (Python),
seulement l'algèbre linéaire sur le corps à deux éléments et la notion d'anneau commutatif.
Les carnets natifs s'exécutent sous le noyau `lean4-wsl` (Lean 4 ; sous Windows, dans WSL) et supposent
leur lac déjà construit ; GROTH-02 et GROTH-03 (Python), sous noyau Python 3, lisent les sources du
lac sur le disque et en exécutent les extraits par `subprocess`, directement sous Linux et macOS,
par WSL sous Windows. Le jumeau C# de GROTH-03, sous noyau `.net-csharp`, fait les deux mêmes
choses **depuis .NET** : lecture des sources par `File.ReadAllText`, compilation des extraits par
`Process.Start` (direct ou par WSL, selon le système), et
recoupement du compte des `sorry` avec l'organe canonique du dépôt. Une entrée sans
prérequis existe : [Grothendieck en images](../../../SymbolicAI/Lean/Lean-15-Lean-Grothendieck-Visuel-Python.ipynb).

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) permet de choisir sa profondeur de lecture.

- **Vous découvrez** : suivez le parcours principal. GROTH-01 lit les structures de
  Mathlib et construit à la main une catégorie à deux objets, GROTH-02 donne le langage
  grothendieckien, GROTH-03 fait manipuler ce langage sur les sources du lac, GROTH-04 en
  fait lire les énoncés dans le noyau.
- **Vous creusez un palier** : reprenez les exercices et les audits d'axiomes des carnets
  natifs. Les approfondissements leur ajoutent les séries formelles, les groupes formels et
  la dimension de Gelfand–Kirillov.
- **Vous cherchez des prolongements** : « Pour aller plus loin » décrit les trois lacs du
  dossier, ce que chacun formalise et ce qu'il ne formalise pas.

À l'issue du parcours, vous pourrez lire un énoncé catégorique dans Mathlib, distinguer une
construction vérifiée par le noyau d'une affirmation seulement commentée, et lire un
certificat `#print axioms` pour dire de quels axiomes un énoncé dépend.

## Parcours principal — Master

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Catégories en Mathlib](GROTH-01-Categories-Mathlib-Lean.ipynb) | Lire les signatures de `Category`, `Functor` et `NatTrans`, puis construire une catégorie à deux objets, un foncteur et une transformation naturelle, et vérifier leurs lois plutôt que les décréter ; lire une adjonction et les trois axiomes d'une topologie dans le lac | Master | [GROTH-05](GROTH-05-MvPowerSeries-Lean.ipynb) |
| 02 | [Hommage à Grothendieck : le langage grothendieckien](GROTH-02-Tribut-Python.ipynb) | La méthode de la « mer qui monte » et ses limites ; catégories et foncteurs, cribles et topologies, faisceaux et site de Zariski ; distinguer ce que Mathlib donne déjà, ce qu'il ne donne qu'en partie et ce qui lui manque | Master | [GROTH-03](GROTH-03-Atelier-Python.ipynb) · [jumeau Rust](GROTH-03-Atelier-Rust.ipynb) |
| 03 | [Atelier pratique](GROTH-03-Atelier-Python.ipynb) · [jumeau C#](GROTH-03-Atelier-CSharp.ipynb) | Manipuler les modules du lac `grothendieck_lean` : `CategoryAndSites`, `SchemesTour`, `ZariskiSite` ; lire les trois axiomes d'une topologie en Lean et passer du concret à l'abstrait ; se calibrer sur des micro-preuves ; côté C#, piloter le compilateur Lean depuis .NET et recouper le compte des `sorry` avec l'organe canonique du dépôt | Master ; après 02 | [GROTH-04](GROTH-04-Companion-Lean.ipynb) |
| 04 | [Le lac Grothendieck par ses énoncés](GROTH-04-Companion-Lean.ipynb) | Les modules du lac lus par leurs énoncés : catégories comma, monades, cribles et génération, faisceaux et faisceautisation, points et cohomologie, schémas et topologie de Zariski ; le certificat d'axiomes de chaque lemme lu dans le noyau | Master | [GROTH-06](GROTH-06-FormalGroups-Lean.ipynb) |

### Le fil du parcours — Master

Le premier mouvement est le **vocabulaire**. GROTH-01 lit d'abord les signatures de
`Category`, `Functor` et `NatTrans`, puis construit à la main une catégorie à deux objets,
`catFleche`, un foncteur `P : Ob ⥤ Type` et une transformation naturelle `idNatP : P ⟶ P`.
Le noyau répond à l'audit : `'catFleche' does not depend on any axioms`, `'P' depends on
axioms: [propext, Quot.sound]`, `'idNatP' depends on axioms: [propext, Classical.choice,
Quot.sound]`. Les trois lois sont vérifiées, pas décrétées — et le certificat dit
précisément ce que chaque définition emprunte.

Le second mouvement est le **langage**. GROTH-02 raconte la méthode de Grothendieck —
dissoudre un problème dans une structure assez générale pour que sa solution devienne
canonique — et ses fragilités, puis parcourt ce langage dans Mathlib : catégories,
foncteurs, cribles, topologies, faisceaux, site de Zariski. GROTH-03 en fait l'atelier : les
modules `CategoryAndSites`, `SchemesTour` et `ZariskiSite` du lac `grothendieck_lean` sont
lus, exécutés et corrigés à la main.

Le troisième mouvement est la **lecture dans le noyau**. GROTH-04 importe le lac et
interroge ses modules par `#check` et `#print axioms`. Les faisceaux y reçoivent trois
caractérisations — `Grothendieck.sheaf_iff_equalizer_sieve`,
`sheaf_iff_equalizer_arrows` et `sheaf_pretopology_iff` — et le lemme qui relie le `H^0`
d'un faisceau de groupes abéliens à ses sections globales est l'isomorphisme
`F.H 0 ≃+ ↑(F.obj.obj (Opposite.op T))`. Le carnet audite aussi trois énoncés du lac :
`trivial_le_discrete`, `Adjunction.adj_toEquivalence` et
`SheafCohomology.H0_equiv_global_sections` ne dépendent que de
`[propext, Classical.choice, Quot.sound]`.

## Approfondissements — Master et Recherche

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 05 | [Séries formelles multivariées en Mathlib](GROTH-05-MvPowerSeries-Lean.ipynb) | Lire une série multivariée comme sa fonction-coefficients ; construire avec `C`, `X` et `monomial` ; le produit de Cauchy, l'idéal d'augmentation, la substitution, l'inversion par `invOfUnit` ; le lemme `subst_zero_eq_C_constantCoeff`, qui prépare l'axiome d'identité d'une loi de groupe formel | Master | [GROTH-06](GROTH-06-FormalGroups-Lean.ipynb) |
| 05b | [Croissance des algèbres et dimension de Gelfand–Kirillov](GROTH-05b-GelfandKirillov-Python.ipynb) · [jumeau C#](GROTH-05b-GelfandKirillov-CSharp.ipynb) · [jumeau Rust](GROTH-05b-GelfandKirillov-Rust.ipynb) | Calculer la fonction de Hilbert d'une algèbre graduée, mesurer la pente `log a_n / log n` et lire un exposant de croissance ; confronter les familles calculées au théorème du trou et à ses hypothèses | Master ; algèbre linéaire, Python seul | [GROTH-07](GROTH-07-Capacity-Python.ipynb) · [jumeau C#](GROTH-07-Capacity-CSharp.ipynb) · [jumeau Rust](GROTH-07-Capacity-Rust.ipynb) |
| 06 | [Groupes formels multivariés](GROTH-06-FormalGroups-Lean.ipynb) | Lire `MvFormalGroup` comme un uplet de séries formelles ; morphismes et composition, changement d'anneau, loi additive `addMv`, itérés et hauteur | Master | [GROTH-07](GROTH-07-Capacity-Lean.ipynb) |
| 07 | [La capacité : Python](GROTH-07-Capacity-Python.ipynb) · [Lean](GROTH-07-Capacity-Lean.ipynb) | Définir la dimension de Gelfand–Kirillov comme exposant de croissance et la mesurer sur un anneau polynomial ; situer le théorème du trou parmi les exclusions qui le précèdent ; modéliser la capacité sur un cas fini ; côté Lean, les deux bornes de croissance qui caractérisent un exposant | Master ; algèbre linéaire sur F₂ | [GROTH-05b](GROTH-05b-GelfandKirillov-Python.ipynb) |
| 07b | [La capacité en relief : Python](GROTH-07b-Capacity-Relief-Python.ipynb) · [jumeau C#](GROTH-07b-Capacity-Relief-CSharp.ipynb) | Passer à deux variables et voir la capacité séparer des sous-espaces de même dimension ; réduire le calcul à l'ombre d'un ensemble de monômes ; vérifier la sous-modularité et le plateau ; lire la capacité comme un nombre de chemins disjoints (Menger) ; voir la pyramide graduée absorber tout un étage ; lire l'éventail des pentes que le théorème du trou interdit | Master ; algèbre linéaire sur F₂, flot maximal | [GROTH-07](GROTH-07-Capacity-Python.ipynb) |
| 08 | [Un énoncé faux dans un texte de référence](GROTH-08-Stacks-Enonce-Faux-Python.ipynb) · [jumeau C#](GROTH-08-Stacks-Enonce-Faux-CSharp.ipynb) · [jumeau Rust](GROTH-08-Stacks-Enonce-Faux-Rust.ipynb) | Lire l'énoncé d'un lemme du Stacks Project et la formule de sa preuve ; exécuter cette formule sur un bimodule à deux actions différentes et la voir donner deux valeurs au même polynôme ; résoudre le système de Leibniz pour obtenir un contre-exemple ; examiner l'hypothèse manquante sur un balayage fini ; lire le lemme qui en dépend et distinguer ce qui reste à démontrer | Master ; algèbre linéaire, anneau commutatif, Python seul | [GROTH-07](GROTH-07-Capacity-Python.ipynb) |
| 09 | [Sites et topologies : du tag Stacks à la déclaration du lac](GROTH-09-Sites-Topologies-Python.ipynb) · [jumeau C#](GROTH-09-Sites-Topologies-CSharp.ipynb) · [jumeau Rust](GROTH-09-Sites-Topologies-Rust.ipynb) | Lire un préfaisceau, un site et un faisceau dans le chapitre 7 du Stacks Project ; calculer sur un site fini les cribles, l'image inverse et les trois axiomes d'une topologie de Grothendieck, avec un témoin d'échec ; former `H⁰` d'un préfaisceau et distinguer un faisceau du préfaisceau constant homonyme ; comparer deux couvertures raffinées ; construire le faisceau associé `F⁺` et vérifier que c'en est un ; relier chaque énoncé à la déclaration qui l'implémente dans `grothendieck_lean` | Master ; Python seul, théorie des catégories élémentaire | [GROTH-08](GROTH-08-Stacks-Enonce-Faux-Python.ipynb) |
| 10 | [Tiges, faisceaux constants, gratte-ciel : du tag Stacks à la déclaration du lac](GROTH-10-SheavesOnSpaces-Python.ipynb) · [jumeau C#](GROTH-10-SheavesOnSpaces-CSharp.ipynb) | Lire les tags du chapitre 6 du Stacks Project et calculer sur un espace fini à trois points la condition de faisceau, les tiges et la séparation ; distinguer l'échec d'existence du préfaisceau constant de l'échec d'unicité du préfaisceau fantôme ; vérifier la dichotomie des tiges du gratte-ciel sur la clôture de son point d'attache ; appliquer la faisceautisation au préfaisceau constant ; relier chaque énoncé à la déclaration qui l'implémente dans `grothendieck_lean` | Master ; Python seul, topologie élémentaire | [GROTH-09](GROTH-09-Sites-Topologies-Python.ipynb) |
| 11 | [Métamathématique empirique : le graphe de dépendances de nos propres lacs](GROTH-11-Metamathematique-Empirique-Python.ipynb) · [jumeau C#](GROTH-11-Metamathematique-Empirique-CSharp.ipynb) | Mesurer sur les trois lacs de la série le graphe de dépendances des modules — nœuds, arêtes d'import, profondeurs, composantes connexes, frontière Mathlib — puis lire la chaîne la plus longue, de la cohomologie des faisceaux au foncteur de Godement ; dire ce que la mesure ne dit pas : le graphe des modules est une sur-approximation des dépendances possibles entre modules, par accessibilité | Master ; Python seul, aucun paquet | [GROTH-10](GROTH-10-SheavesOnSpaces-Python.ipynb) |
| 12 | [Cohomologie des faisceaux : Čech, Godement, Mayer–Vietoris](GROTH-12-CohomologieDesFaisceaux-Python.ipynb) · [jumeau C#](GROTH-12-CohomologieDesFaisceaux-CSharp.ipynb) · [jumeau Rust](GROTH-12-CohomologieDesFaisceaux-Rust.ipynb) | Lire les tags du chapitre 20 du Stacks Project — complexe de Čech, Mayer–Vietoris, flasque, résolution de Godement — et calculer sur un espace fini à trois points, coefficients Z/2 : `d ∘ d = 0`, `H⁰` des deux couvertures, l'exactitude de la suite de Mayer–Vietoris qui distingue un faisceau d'un préfaisceau, la flasquitude du préfaisceau de Godement ; relier chaque énoncé à la déclaration qui l'implémente dans `grothendieck_lean` | Master ; Python seul, topologie élémentaire | [GROTH-11](GROTH-11-Metamathematique-Empirique-Python.ipynb) |
| 13 | [Objets injectifs et prolongements](GROTH-13-Injectifs-Python.ipynb) · [jumeau C#](GROTH-13-Injectifs-CSharp.ipynb) · [Rust](GROTH-13-Injectifs-Rust.ipynb) | Tester le prolongement de morphismes entre groupes cycliques ; distinguer un contre-exemple d'un test fini sans échec, lire le critère de Baer et les hypothèses d'injectivité utilisées par le lac | Master ; groupes abéliens, Python | [GROTH-12](GROTH-12-CohomologieDesFaisceaux-Python.ipynb) |

**Des familles d'algèbres aux hypothèses du théorème.** GROTH-05b calcule la suite `dim A_n`
des dimensions des espaces engendrés par les monômes de degré au plus `n`. Pour `k[x,y]`, le
carnet rend
`dim A_n = [3, 6, 10, 15, 21, 28, 36, 45, 55, 66]` ; pour `k[x_1..x_3]`,
`dim A_n = [4, 10, 20, 35, 56, 84, 120, 165, 220, 286]`. L'algèbre libre sur deux générateurs
croît en `2^(n+1)-1` : croissance exponentielle, donc dimension de Gelfand–Kirillov infinie.
L'algèbre de Weyl `A_1` et le plan quantique `k_q` comptent `(n+1)(n+2)/2` monômes de poids
au plus `n`, à croissance polynomiale de degré deux. Les pentes mesurées s'en approchent
lentement : pour une cible de deux, la pente vaut `1.950` à `n = 10^6` ; pour une cible de
trois, `2.870` — un tiers de la distance à la cible reste à combler.

Le théorème que le carnet énonce dit qu'une algèbre de type fini sur un corps, graduée par
`N`, sans diviseurs de zéro et dont la composante de degré zéro est de dimension finie, a
une dimension de Gelfand–Kirillov **soit au plus deux, soit au moins trois** : aucune
valeur strictement comprise entre les deux n'est possible. GROTH-05b confronte ensuite
chaque famille calculée aux hypothèses. L'algèbre de Weyl a la bonne dimension mais n'est
pas graduée : le théorème ne s'y applique pas, elle n'est donc pas un contre-exemple. Le plan
quantique, lui, est le seul témoin non commutatif du carnet qui réunit les hypothèses et
atteint la valeur deux — le bord exact de la zone permise. Le carnet précise enfin ce qu'il
calcule et ce qu'il ne calcule pas : il démontre des instances, pas le théorème, dont la
démonstration est ailleurs.

**Le mécanisme de la preuve, sur un cas fini.** GROTH-07 part du même théorème, le situe
parmi les exclusions qui l'ont précédé — `]1, 2[` d'abord, puis `]2, 11/5[` — et modélise
l'idée nouvelle de la preuve formelle, la **capacité**. Sur une pièce `A_N` d'un anneau
gradué `A` sur le corps à deux éléments, on fixe la pièce finie `S = span(1, X)` par
laquelle on fait croître les sous-espaces ; pour un sous-espace `U`, on mesure son défaut de
croissance `dim(S·U) - dim(U)`, et la capacité de `U` est le plus petit de ces défauts parmi
les sous-espaces `W` qui le contiennent. Le carnet rend « pièce A_N sur F_2[X] (N = 3) : dimension
4, 67 sous-espaces », puis « capacité 0 : 1 sous-espaces », « capacité 1 : 66 sous-espaces »
et « monotonie vérifiée sur toutes les paires de sous-espaces : True » : sur cette pièce, la
capacité est calculable et monotone. Le carnet dit aussi ce que le modèle n'établit pas —
que les éléments préservant la capacité forment un corps de division.

Son compagnon natif, dans le lac `gkdim_lean`, ne formalise pas le théorème du trou : il
vérifie le cas de référence, la croissance exactement linéaire de l'anneau de polynômes à
une variable — donc une dimension de Gelfand–Kirillov égale à `1` — par les deux bornes qui
caractérisent un exposant : `growthAtMost hilbert_poly1 1` et `growthAtLeast hilbert_poly1
1`, avec pour seuls axiomes `[propext, Quot.sound]`. `#eval GKdim.hilbert_poly1` rend `1`,
`4` et `11` en `0`, `3` et `10`.

**Des séries formelles aux groupes formels.** GROTH-05 referme, sur `MvPowerSeries`, le
vocabulaire que consomme GROTH-06 : lecture par coefficients, produit de Cauchy,
substitution, inversion. GROTH-06 le met en œuvre dans le lac `formal_groups_lean` :
`addMv`, `Hom.id`, `Hom.comp`, `map`, `subst_X_add_X` et `nthSeries` portent tous le
certificat `[propext, Classical.choice, Quot.sound]`.

**Un énoncé faux, rejoué à petite échelle.** GROTH-08 prend un lemme du Stacks Project
(tag `09CF`) : dans un anneau de polynômes, des valeurs prescrites sur les variables
déterminent une unique biderivation à valeurs dans un bimodule quelconque. Le carnet pose le
cas le plus simple où le bimodule n'est pas symétrique, `k` avec évaluation à gauche en un
point et à droite en un autre. La formule de la preuve, exécutée telle quelle, donne `1` au
mot `x y` et `0` au mot `y x`, qui sont le même monôme ; le système de Leibniz est
`incompatible` dès le degré deux pour les valeurs `λ(x) = 0`, `λ(y) = 1`. La condition que la
formalisation Lean ajoute — les deux lectures de Leibniz sur `X_s X_t = X_t X_s` coïncident —
concorde avec le solveur sur le balayage fini du carnet. Pour les familles et degrés testés,
les systèmes tronqués compatibles ont un noyau nul ; le résultat général est cité de la
formalisation Lean, non démontré par ce calcul. Le carnet lit enfin le lemme suivant du
Stacks Project, qui invoque deux applications nommées, sans établir ici la compatibilité
nécessaire dans ce cas particulier.

**Du chapitre du Stacks Project à la déclaration qui l'implémente.** GROTH-09 prend le
chapitre 7 (topologies de Grothendieck, des tags `00V2` à `00ZA`) et le lit sur trois faces :
le tag cité dans l'archive `.tex`, l'énoncé verbatim, et la déclaration du lac
`grothendieck_lean` qui le porte — `CategoryAndSites.lean` pour `top_covers`,
`pullback_cover` et `transitivity`, `SheafCondition.lean` pour l'égaliseur,
`Sheafification.lean` pour l'universalité du faisceau associé, `Subcanonical.lean` pour `00ZA`.
Le pont n'est pas affirmé, il est résolu sur le disque à l'exécution : `10/10` ponts résolus,
chaque ligne d'où vient la déclaration étant affichée. Côté calcul, un site fini à deux points
montre la mécanique : sur `b`, les quatre sous-ensembles de flèches ne donnent que trois
cribles — `{id_b}` n'en est pas un, `id_b ∘ u = u` y manque — et l'image inverse le long de
`u` écarte cette candidate par un second chemin. Le préfaisceau constant rend `H⁰ = 4` faces
que `F(U) = 2` sections ne recollent pas, là où le faisceau constant recolle ; sur `F⁺`,
`|F(U)| = 2` devient `|F⁺(U)| = 4`, et la construction est vérifiée faisceau. Ce que le carnet
ne fait pas est écrit dans le carnet : il ne démontre aucun théorème du texte et ne recompile
pas le lac — le pont vaut vérification de correspondance, pas preuve.

**Des tiges aux faisceaux constants sur un espace fini.** GROTH-10 prend le chapitre 6
(des tags `006A` à `0H7I`) et calcule sur l'espace fini `X = {a,b,c}` : le préfaisceau
constant échoue à recoller sur `{a,b}`, le préfaisceau fantôme échoue à séparer deux sections
qui ont les mêmes germes, le gratte-ciel en `a` vérifie la dichotomie `009B` sur la clôture
`{a,c}`, et la faisceautisation du préfaisceau constant donne le faisceau constant section
par section. Le pont lit les déclarations du lac `grothendieck_lean` sur le disque à
l'exécution ; ce que le carnet ne démontre pas est écrit dans le carnet.

**De la cascade au graphe.** GROTH-11 ne lit plus un texte : il mesure le lac. L'organe
`scripts/lean/lemma_dependency_graph.py` donne le graphe des modules des trois lacs de la
série — `grothendieck_lean` (le plus vaste, profondeur maximale 8),
`formal_groups_lean` (profondeur 2) et `gkdim_lean` (profondeur 1) —
et la frontière que chaque lac partage avec Mathlib. La chaîne la plus longue du premier lac
descend de la cohomologie des faisceaux au foncteur de Godement, en neuf modules. Ce que la
mesure ne dit pas est écrit dans le carnet : un module n'est pas un théorème, et le graphe
des modules est une **sur-approximation** des dépendances possibles entre modules — par
accessibilité, deux modules peuvent se trouver liés sans qu'aucune citation ne soit visible
au niveau des fichiers. Ce n'est pas une borne sur le graphe nu des théorèmes.

**Prolonger un morphisme.** GROTH-13 examine des inclusions de groupes cycliques et cherche
les prolongements vers une cible donnée. Un diagramme sans prolongement réfute l'injectivité ;
un balayage fini sans échec ne démontre pas la propriété générale. Le carnet situe le critère
de Baer et le théorème d'existence des injectifs pour les faisceaux par rapport aux hypothèses
`EnoughInjectives` et `hInjFlasque` des déclarations du lac, sans prétendre les démontrer par
le calcul fini.

## Installation — pratique, tous niveaux

Les carnets Python utilisent le noyau `python3` ; les carnets natifs utilisent le noyau
`lean4-wsl`. Les besoins dépendent du carnet :

| Usage | Dépendances |
|---|---|
| GROTH-05b, GROTH-07 (Python), GROTH-08, GROTH-09 et GROTH-10 | Python 3 et sa bibliothèque standard seule ; aucun paquet, aucune clé d'API. GROTH-09 et GROTH-10 lisent en plus l'archive `.tex` du Stacks Project quand elle est montée, et le signalent quand elle ne l'est pas |
| GROTH-11 | Python 3 et sa bibliothèque standard seule ; aucun paquet, aucune clé d'API. Le carnet appelle l'organe `scripts/lean/lemma_dependency_graph.py` sur les trois lacs de la série ; il lit les copies archivées des trois sources citées quand le gisement partagé est monté, et le signale quand il ne l'est pas |
| GROTH-13 | Python 3.10+ et sa bibliothèque standard ; sources du lac `grothendieck_lean` présentes dans le dossier pour la lecture des signatures |
| GROTH-07b | Python 3 avec `numpy` et `matplotlib` : le carnet dessine trois figures ; aucun service, aucune clé d'API |
| GROTH-07b (jumeau C#) | .NET 9 et le noyau `.net-csharp` ; BCL seule, aucun paquet NuGet, aucun appel réseau ; les trois figures sont dessinées en SVG par le carnet lui-même |
| GROTH-02 et GROTH-03 | Python 3 ; `lean` et l'environnement Lake du projet (sous Windows, dans WSL) ; sources du lac [`grothendieck_lean`](grothendieck_lean/README.md) présentes sur le disque, le build étant lancé là où `lean` est installé |
| GROTH-03 (jumeau C#) | .NET 9 et le noyau `.net-csharp` ; BCL seule, aucun paquet NuGet, aucun appel réseau ; `lean` pour la compilation des extraits (sous Windows, dans WSL) ; sources du lac [`grothendieck_lean`](grothendieck_lean/README.md) présentes sur le disque |
| GROTH-01 et GROTH-04 | Lean 4 et Mathlib, noyau `lean4-wsl`, lac [`grothendieck_lean`](grothendieck_lean/README.md) construit |
| GROTH-05 | Lean 4 et Mathlib au pin de `formal_groups_lean` ; aucun module hors Mathlib |
| GROTH-06 | Lean 4 et Mathlib, noyau `lean4-wsl`, lac [`formal_groups_lean`](formal_groups_lean/README.md) construit |
| GROTH-07 (Lean) | Lean 4 et Mathlib, noyau `lean4-wsl`, lac [`gkdim_lean`](gkdim_lean/README.md) construit |

Commencer par [GROTH-01](GROTH-01-Categories-Mathlib-Lean.ipynb) : il ne demande que le lac
`grothendieck_lean` construit, et ses sorties committées se lisent sans exécuter.

## Pour aller plus loin — Recherche

### Visiter Mathlib sans la réécrire

Le lac [`grothendieck_lean`](grothendieck_lean/README.md) accompagne GROTH-01, GROTH-02,
GROTH-03 et GROTH-04. C'est une visite guidée : il nomme, dans Mathlib, les organes de la
théorie des catégories, des sites et des faisceaux, et il énonce à leur contact des lemmes
qui compilent. Il ne formalise ni EGA ni SGA — il montre où leur langage vit déjà.

### Un port assumé

Le lac [`formal_groups_lean`](formal_groups_lean/README.md), consommé par GROTH-06, est un
port de `Definitions/Def_MvFormalGroup_BasicV2.lean` depuis le dépôt
`anthropics/fermats-last-theorem` (Apache-2.0, licence et provenance jointes au lac dans
`LICENSE-Apache-2.0.txt` et `NOTICE.md`). GROTH-06 lit ce port par ses énoncés :
`MvFormalGroup`, ses morphismes, le changement d'anneau et la loi additive.

### Un premier jalon, et ce qu'il ne dit pas

Le lac [`gkdim_lean`](gkdim_lean/README.md), consommé par GROTH-07 (Lean), tient le premier
jalon formel de la dimension de Gelfand–Kirillov : les deux bornes de croissance et la
croissance exactement linéaire de l'anneau de polynômes à une variable. Il ne formalise pas
le théorème du trou, et la bibliothèque de Lean ne sait pas encore définir la dimension de
Gelfand–Kirillov elle-même. GROTH-05b, section « Ce que ce carnet calcule, ce qu'il ne
calcule pas », et GROTH-07, section « La frontière de ce que sait faire Lean », nomment
cette limite.

### Mesurer la structure de dépendance de nos propres lacs

La métamathématique empirique — « la structure de dépendance des théorèmes » — se mesure
sur un lac Lean comme sur les *Éléments* d'Euclide. GROTH-11 fait cette mesure sur les
trois lacs de la série, avec l'organe `scripts/lean/lemma_dependency_graph.py` : nœuds,
arêtes d'import internes, profondeurs, composantes connexes, frontière externe. La
frontière est Mathlib, citée 370 fois par le lac `grothendieck_lean` ; la chaîne la plus
longue descend de la cohomologie des faisceaux au foncteur de Godement. La limite est
assumée et écrite dans le carnet : le graphe des modules est une sur-approximation des
dépendances possibles entre modules (par accessibilité), et le raffinement par théorème
n'est pas fait.

### Deux repères de provenance Stacks

Ces lignes relient deux tags présents dans le code Axiom à des déclarations déjà
présentes dans le module GROTH sur les adjonctions. Elles documentent une
provenance déclarative ; elles ne prétendent pas établir une égalité formelle
entre les énoncés. La source Axiom est épinglée au commit
`5ed82d14634e8d9576bb844c7bd4e3da66d450e7` (lecture du 2026-11-08), fichier
[`StacksCore/CategoryTheory/AdjointFunctors.lean`](https://github.com/AxiomMath/Stacks/blob/5ed82d14634e8d9576bb844c7bd4e3da66d450e7/StacksCore/CategoryTheory/AdjointFunctors.lean#L16).
Un extrait partiel, limité aux lignes utiles à ces deux repères, est conservé dans
[`scripts/lean/fixtures/stacks_adjoint_tags_excerpt.txt`](../../../../scripts/lean/fixtures/stacks_adjoint_tags_excerpt.txt) ;
il provient du dépôt sous licence Apache-2.0
([texte de licence](https://github.com/AxiomMath/Stacks/blob/5ed82d14634e8d9576bb844c7bd4e3da66d450e7/LICENSE)).

| Tag Stacks | Déclaration taguée chez Axiom | Déclaration GROTH existante | Portée du rapprochement |
|---|---|---|---|
| 0037 | [`Adjunction.mkOfHomEquiv`](https://github.com/AxiomMath/Stacks/blob/5ed82d14634e8d9576bb844c7bd4e3da66d450e7/StacksCore/CategoryTheory/AdjointFunctors.lean#L16) | [`Grothendieck/Adjunction.lean`](grothendieck_lean/Grothendieck/Adjunction.lean) : `homEquiv_family` | Le commentaire Axiom décrit le constructeur à partir de l'isomorphisme Hom ; GROTH expose la famille des équivalences Hom portée par `Adjunction`. |
| 0039 | [`Adjunction.leftAdjoint_preservesColimits`](https://github.com/AxiomMath/Stacks/blob/5ed82d14634e8d9576bb844c7bd4e3da66d450e7/StacksCore/CategoryTheory/AdjointFunctors.lean#L51) et [`Adjunction.rightAdjoint_preservesLimits`](https://github.com/AxiomMath/Stacks/blob/5ed82d14634e8d9576bb844c7bd4e3da66d450e7/StacksCore/CategoryTheory/AdjointFunctors.lean#L53) | [`Grothendieck/Adjunction.lean`](grothendieck_lean/Grothendieck/Adjunction.lean) : `leftAdjoint_preserves_colimits` et `rightAdjoint_preserves_limits` | Axiom rattache ces déclarations au tag 0039 et précise les cas de préservation finie ; GROTH expose les formes générales de préservation. |

Le contrôle réutilise le parseur de déclarations Lean de
`scripts/lean/lean_material_map.py` et vérifie les deux témoins depuis ce README,
l'extrait amont et les fichiers réellement suivis dans le lake. Il ne lance aucun
build d'AxiomMath/Stacks et ne change pas le périmètre du lake GROTH.

## Ressources — tous niveaux

- [Grothendieck en images](../../../SymbolicAI/Lean/Lean-15-Lean-Grothendieck-Visuel-Python.ipynb) : visite
  visuelle des abstractions grothendieckiennes, sans prérequis.
- [Série Lean](../../../SymbolicAI/Lean/README.md) : le parcours complet de la série et la place de cette
  sous-série dans son fil rouge.
- Les README des lacs : [`grothendieck_lean`](grothendieck_lean/README.md),
  [`formal_groups_lean`](formal_groups_lean/README.md) et [`gkdim_lean`](gkdim_lean/README.md)
  décrivent chacun leur module et sa provenance.

[Retour aux notebooks](../../../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
