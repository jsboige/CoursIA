# Structures — que vaut une forme qui satisfait toutes les contraintes ?

[↑ Biologie](../README.md) · [Séquences](../Sequences/README.md) · [Dynamiques](../Dynamiques/README.md)

Placez une hélice devant un miroir. Les distances qui séparent ses points sont conservées et son sens d'enroulement s'inverse. Si votre programme accepte la première hélice, que dira-t-il de la seconde ?

Dans le premier carnet, les deux passent le contrôle. Sur la carte des angles, les formes retenues se répartissent même en **deux régions symétriques de 77 cases chacune**. Le calcul est assez précis pour retrouver un angle au milliardième de degré près, et pourtant il ne peut pas choisir entre ces deux régions. Ce qui lui manque tient à la définition de la forme recherchée.

Vous retrouverez cette difficulté sur un quadrillage, puis sur un cercle. Une configuration peut avoir la plus basse énergie et rester difficile à atteindre. Plusieurs dessins peuvent réaliser exactement le même score. Pour savoir ce que l'algorithme vous a appris, il faut retrouver la question précise qu'on lui a posée.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Si vous aimez la géométrie, commencez par le miroir. Si vous connaissez les marches aléatoires, cherchez [pourquoi certains sommets sont plus visités](#fréquence-des-visites). Pour entrer par un problème de dénombrement, prenez un crayon et dessinez [huit points sur un cercle](#huit-points-puis-neuf).

## Parcours principal — Licence avancée

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Liaisons hydrogène et géométrie du squelette protéique](Structures-01-Liaisons-Hydrogene-Squelette-Proteique-Python.ipynb) · [jumeau Rust](Structures-01-Liaisons-Hydrogene-Squelette-Proteique-Rust.ipynb) | Décrire un déplacement rigide par une rotation et une translation, puis découvrir une symétrie que le critère local ne distingue pas. | Licence, algèbre linéaire et Python | [Le test du miroir](#autour-de-01--le-test-du-miroir) |
| 02 | Repliement sur réseau en [Python](Structures-02-Repliement-Reseau-Energie-Isoperimetrie-Python.ipynb), en [C#](Structures-02-Repliement-Reseau-Energie-Isoperimetrie-CSharp.ipynb) ou en [Rust](Structures-02-Repliement-Reseau-Energie-Isoperimetrie-Rust.ipynb) | Borner le nombre de contacts sur un quadrillage et distinguer l'optimum d'une énergie de la loi d'une marche. | Licence avancée, graphes et chaînes de Markov | [Deux bornes](#autour-de-02--le-contour-et-le-damier) |
| 03 | [ARN circulaire et appariements sans croisement](Structures-03-ARN-Circulaire-Repliement-Paires-Python.ipynb) · [jumeau Rust](Structures-03-ARN-Circulaire-Repliement-Paires-Rust.ipynb) | Passer d'une ligne à un cercle, démontrer une invariance et compter les solutions qui se partagent le maximum. | Licence, récurrences et combinatoire | [Changer de point de départ](#autour-de-03--la-coupe-du-cercle) |

Les trois modèles construisent leurs exemples à partir de paramètres déclarés. Ils ne chargent aucune structure expérimentale. Leurs contrôles permettent de juger les calculs dans le cadre choisi. La comparaison à des molécules observées demanderait des données supplémentaires.

## Approfondissements — Licence avancée

### Autour de 01 — Le test du miroir

Imaginez un repère attaché à chaque maillon d'une chaîne régulière. Pour passer d'un repère au suivant, il faut tourner autour d'un axe et avancer le long de cet axe. La répétition du même déplacement engendre une hélice. Le carnet compare plusieurs moyens de retrouver les caractéristiques de ce mouvement de vis.

| Contrôle | Ce qu'il vérifie | Limite de la comparaison |
|---|---|---|
| Relever les angles dièdres sur une chaîne construite à partir de ces angles | L'aller-retour donne des écarts de l'ordre de $10^{-13}$ degré. | Les deux sens du calcul partagent une partie du code. |
| Comparer le début et le milieu d'une chaîne régulière | Les mêmes mesures locales se répètent d'un maillon à l'autre. | Une erreur identique à chaque pas pourrait aussi se répéter. |
| Comparer la vis mesurée à sa formule analytique | L'exemple de référence donne environ 99,91° de rotation, 1,53 Å d'avancée et 2,29 Å de rayon. | L'accord porte sur la géométrie idéale choisie. |
| Examiner la rotation entre deux repères | Son déterminant vaut 1 et son axe coïncide avec celui de la vis. | L'angle de rotation pris seul perd le sens d'enroulement. |

Le critère local de liaison hydrogène retient 178 cases sur les 5 184 de la grille avec les seules conditions de distance. Les conditions d'angle en éliminent 24. Les 154 restantes se répartissent également de part et d'autre du miroir. On dit que le critère est **achiral**. La torsion signée, elle, change de signe quand on passe d'une hélice à son image.

Les autres contre-exemples aident à préciser le diagnostic. Une chaîne étendue échoue bien au test. En revanche, une déformation qui rompt la planéité peut satisfaire le critère malgré un conflit géométrique entre deux atomes. La carte montre donc exactement où les conditions choisies sont satisfaites. Elle ne classe pas toutes ces formes comme physiquement réalisables.

### Autour de 02 — Le contour et le damier

Sur un réseau carré, la chaîne devient un chemin qui ne repasse jamais par la même case. On identifie les formes qui se déduisent l'une de l'autre par les symétries retenues dans le carnet. Pour dix positions, l'énumération donne 4 067 configurations. Pour douze, elle en donne déjà 30 073.

Le modèle attribue une énergie favorable à certains contacts entre cases voisines qui ne se suivent pas le long de la chaîne. Deux arguments permettent de limiter le nombre de ces contacts avant même d'explorer les chemins.

- **Le contour.** Chaque côté partagé économise deux côtés de bordure. Or le contour de $N$ cases a une longueur au moins égale à 4√N. Après avoir retiré les $N-1$ liaisons imposées par le chemin, il reste au plus N + 1 − 2√N contacts supplémentaires, même si tous les contacts sont favorables.
- **Le damier.** Une marche change de couleur à chaque pas. Deux cases voisines portent donc toujours des positions de parités opposées. Si les positions susceptibles de former un contact favorable sont toutes de même parité, aucun de ces contacts ne peut exister.

Pour une chaîne mêlant deux types de positions, le carnet affine le premier calcul en appliquant l'argument du contour aux seules cases qui peuvent contribuer. Il en déduit les contacts possibles après avoir retranché les liaisons déjà imposées entre ces cases. La chaîne alternée illustre le second argument. Le premier, lui, limite fortement les chaînes dont toutes les positions peuvent contribuer. L'énumération des 1 024 mots binaires de longueur dix vérifie les deux bornes sur cette taille. Leur justification générale vient du contour et de la coloration.

### Fréquence des visites

Reliez maintenant deux configurations si un déplacement autorisé transforme l'une en l'autre. La marche choisit parmi les voisins en donnant davantage de poids aux états de basse énergie. Pour isoler le rôle du graphe, commencez par attribuer **la même énergie à tous les sommets**.

La marche choisit alors uniformément parmi les voisins disponibles à chaque pas. Sur une composante connexe du graphe non orienté, sa loi stationnaire donne à chaque sommet un poids proportionnel à son nombre de voisins. L'uniformité locale des choix produit un déséquilibre global dès que les degrés diffèrent.

Avec les poids $w(x)=e^{-E(x)}$ du carnet, la loi stationnaire prend la forme

$$\pi(x)\propto w(x)\sum_{z\sim x}w(z).$$

Le second facteur vient de la normalisation sur le voisinage. La résolution du système $\pi P=\pi$ confirme cette formule. Sur l'exemple étudié, la distance en variation totale à la loi de Gibbs, qui ne garde que le premier facteur, atteint 0,2256.

Le temps nécessaire pour **atteindre** une configuration à partir d'une autre et le temps de **retour** quand on en part répondent aussi à deux questions différentes. Sur les 200 trajectoires de l'expérience, la première atteinte a pour médiane 246 pas en Python et 276 en C#. Les tirages diffèrent. Pour la configuration de référence, la loi stationnaire donne un temps moyen de retour d'environ 32 pas. Comparer les trois nombres exige donc de regarder à la fois le point de départ et la statistique employée.

### Combien de mots ont une seule configuration minimale ?

Le carnet compte aussi les chaînes pour lesquelles une seule configuration, à symétrie près, réalise le minimum d'énergie. Il en trouve 7 sur 256 à huit positions, 6 sur 1 024 à dix positions et 87 sur 4 096 à douze positions. La proportion baisse puis remonte. Ces trois recensements finis ne permettent pas de conclure à une loi de décroissance quand la longueur augmente.

### Autour de 03 — La coupe du cercle

Disposez des positions sur un cercle et représentez chaque paire par une corde. Une position ne peut appartenir qu'à une paire et deux cordes ne doivent pas se croiser. Le carnet impose aussi un espace minimal entre les extrémités d'une corde. Sur le cercle, cette condition porte sur les deux arcs qui les séparent.

Choisir une première position revient à couper le cercle pour écrire une liste. Les cordes autorisées et leurs croisements restent les mêmes. La récurrence de Nussinov peut alors travailler sur la liste en conservant les contraintes du cercle. Le maximum circulaire est invariant par rotation et il ne dépasse jamais le maximum linéaire de la coupe choisie. Les 3 840 rotations examinées respectent ces deux propriétés.

Le carnet calcule le maximum de deux façons à partir de la même récurrence. Pour disposer de contrôles indépendants, il énumère aussi les petits cas et formule un programme en nombres entiers. Ce dernier révèle une omission facile à commettre. Deux cordes peuvent partager une extrémité sans se croiser. Si l'on retire la contrainte qui limite le degré de chaque position à un, le programme peut compter une même position plusieurs fois.

### Huit points, puis neuf

Sur huit points, la séparation minimale du carnet ne laisse que les diamètres. Deux diamètres se croisent. Dès qu'un diamètre est compatible avec les lettres placées sur le cercle, le score maximal vaut donc un. Il y a autant de solutions optimales que de diamètres compatibles.

À neuf points, les cordes de distance circulaire quatre forment un cycle quand on les suit de sommet en sommet. Sur un alphabet de deux lettres, le nombre de changements de lettre le long d'un tour complet est pair. Les cordes compatibles viennent donc au moins par deux dès qu'il en existe une. Deux de ces cordes se croisent ou partagent une extrémité. Une seule peut être retenue à la fois. Parmi les 512 mots examinés, 510 ont un score positif et **aucun de ces 510 n'a de solution unique**.

## Installation — Pratique

Pour les versions Python, utilisez un noyau `python3` et une version de SciPy qui propose `scipy.optimize.milp` pour le contrôle en nombres entiers. Depuis la racine du dépôt, ouvrez le dossier des carnets.

```bash
python -m pip install jupyterlab ipykernel numpy scipy matplotlib
python -m jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Structures
```

Le deuxième carnet existe aussi en C# avec la bibliothèque standard de .NET. Préparez [.NET Interactive](../../../../docs/reference/kernels-runtime.md) et choisissez `.net-csharp`. Vérifiez d'abord les dénombrements exacts avant de comparer les résumés des trajectoires aléatoires.

## Pour aller plus loin — Recherche

Les exercices proposent de changer une seule hypothèse à la fois. Que reste-t-il de la symétrie du premier carnet si l'on affine la grille ? Dans le deuxième, le graphe reste-t-il connexe si l'on retire les déplacements d'extrémité ? Dans le troisième, comment distinguer la conservation du score et celle de l'ensemble des solutions quand on tourne le cercle ?

Ces expériences séparent trois objets mathématiques. Le premier est une région définie par des inégalités, le deuxième un graphe muni d'une énergie, le troisième un ensemble d'appariements dont on maximise la taille. Pour passer du comptage des paires à une description énergétique, il faudrait définir et contrôler une nouvelle fonction objectif.

## Ressources

- Les références du premier carnet situent la représentation des liaisons par des rotations dans le groupe $SO(3)$. La statistique sur les structures expérimentales y est citée.
- *Crystals, Proteins, Stability and Isoperimetry* (2010), discuté dans le deuxième carnet, motive la comparaison entre minimum d'énergie et marche aléatoire.
- *The simplest RNA replicons, viroids* (2023), cité dans le troisième carnet, donne le contexte de la géométrie circulaire. Les exemples du calcul sont synthétiques.
- [Méthodes numériques en physique](../../Physique/Numerique/README.md), [recherche](../../../Search/README.md) et [intelligence artificielle symbolique](../../../SymbolicAI/README.md) prolongent le travail sur les invariants et les contraintes.
- [Biologie](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
