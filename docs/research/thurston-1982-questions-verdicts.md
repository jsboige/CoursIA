# Les vingt-quatre questions de Thurston (1982) — inventaire, verdict par verdict

Issue : [#29238](https://github.com/jsboige/CoursIA/issues/29238) — pli 7 de l'EPIC Origami [#20404](https://github.com/jsboige/CoursIA/issues/20404). Ce document est l'inventaire demandé par ce pli. L'artefact exécutable qu'il désigne (la question 20) est livré par une PR séparée de la même issue.

## En-tête de comptage

**Nombre de questions recensées : 24.** Ce sont les questions numérotées de 1 à 24 à la fin du §6 de l'article (« Some open questions »), pages 379 et 380 de la copie archivée. Une section de ce document correspond à une question, dans l'ordre de l'article.

Commande de recomptage, depuis la racine du dépôt :

```bash
grep -c '^### Q' docs/research/thurston-1982-questions-verdicts.md
```

Sortie attendue : `24`.

## 1. Sources, verdicts et réserves de méthode

### 1.1 Les copies archivées

Deux publications servent de source, toutes deux lues sur leur copie du gisement partagé.

**[A82]** — W. P. Thurston, *Three dimensional manifolds, Kleinian groups and hyperbolic geometry*, Bulletin (New Series) of the American Mathematical Society 6, n° 3, mai 1982, pp. 357–381. Copie archivée : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Symbolic\Topology, Knots and Algebraic Geometry\1982 - Thurston - Three dimensional manifolds, Kleinian groups and hyperbolic geometry (Bull AMS 6(3)).pdf`. Toutes les pages citées dans ce document sont des pages de [A82], sauf mention contraire.

**[A98]** — W. P. Thurston, *Hyperbolic Structures on 3-Manifolds, I: Deformation of Acylindrical Manifolds*, eprint arXiv:math/9801019v1 (6 janvier 1998). Copie archivée : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Symbolic\Topology, Knots and Algebraic Geometry\1998 - Thurston - Hyperbolic Structures on 3-manifolds I - Deformation of acylindrical manifolds (arXiv math 9801019).pdf`. La bibliographie de [A82] (p. 381) porte cette référence sous l'étiquette [Th 2] : « Hyperbolic structures on 3-manifolds, I: deformations of acylindrical manifolds, preprint ». L'eprint se présente lui-même comme « an eprint approximation to [Thu86], which is the definitive form of this paper » et demande qu'« any reference or quotation should refer to the published form » ([A98], p. 1) : la forme publiée n'est pas au gisement, et [A98] n'est cité ici que pour ses deux premières pages.

Le gisement contient aussi deux textes de Thurston sur l'enseignement des mathématiques (1990 et 1994, rayon `Pedagogie-Proves\Thurston-1994`). Ils ne traitent pas des questions de 1982 et ne sont pas cités.

### 1.2 Les quatre verdicts

Chaque question reçoit exactement l'un des quatre verdicts suivants.

| Verdict | Sens |
|---|---|
| **établi hors du dépôt** | La question est tranchée, et la réponse se lit sur une copie archivée, citée avec sa page. |
| **établi dans le dépôt** | Un artefact du dépôt montre la réponse ; l'artefact et la commande qui le montrent sont cités. |
| **calculable en un carnet** | Un carnet peut rendre la question calculable avec un outil réel ; l'outil et le verdict SOTA sont écrits. |
| **hors de portée** | Ni le dépôt ni un carnet ne peuvent trancher la question ; la raison est écrite. |

Le marqueur **source non archivée** s'ajoute à un verdict chaque fois que la publication qui trancherait la question, ou qui définit une notion qu'elle emploie, n'est pas au gisement. Une question ainsi marquée n'est ni rédigée ni résumée au-delà de ce que [A82] en dit : son état après 1982 n'est écrit nulle part dans ce document.

Ces verdicts portent sur ce que le dépôt et un carnet peuvent montrer. Ils ne disent pas si une question est ouverte ou fermée aujourd'hui : cela s'écrirait depuis des sources que le gisement ne contient pas.

### 1.3 Réserves de méthode

- **Lecture page par page.** [A82] est lu sur sa couche texte, découpage par découpage, chaque page étant identifiée par son numéro imprimé en tête ou en pied de page. Aucune affirmation sur le contenu de l'article ne vient d'une autre source.
- **Défauts de la couche texte.** La reconnaissance de caractères défigure certaines notations : $\pi_1$, $\partial M$, $\mathrm{Teich}(S)$, $\mathcal{ML}_0(S)$ et $P\mathcal{ML}_0(S)$ y apparaissent sous des formes sans rapport avec l'imprimé (par exemple « Pt0(S) » pour $P\mathcal{ML}_0(S)$, question 20 et p. 374 ; « ?T(5) » pour $\mathrm{Teich}(S)$, p. 375). Ces notations sont rétablies d'après le contexte mathématique de la phrase, et signalées à chaque fois. Un signe de comparaison reste illisible (note 1, p. 362) : il n'est pas restitué. Les deux matrices de la p. 377 sont illisibles de la même façon. La couche écrit « geodesies » là où l'imprimé porte « geodesics » (p. 379).
- **Numérotation de l'article.** [A82] porte deux théorèmes numérotés 3.4 (p. 364 et p. 366) et deux énoncés numérotés 2.5 (un corollaire p. 360, un théorème p. 361). Ils sont distingués par leur page et par leur nature.
- **Mesures.** Les valeurs numériques sont celles mesurées dans l'environnement noyau du dépôt (Python 3.13.16, `flipper` 0.15.6, `snappy` 3.3.2) au jour de la rédaction, par les commandes citées.

## 2. Tableau de synthèse

| Question | Page | Verdict | Fondement |
|---|---|---|---|
| Q1 | 379 | hors de portée | conjecture 1.1 (p. 357) ; cas particuliers pp. 359–362 ; source non archivée après 1982 |
| Q2 | 379 | établi hors du dépôt | note 3 (p. 379), note 2 (p. 366), théorème de Smith (p. 366) ; source non archivée pour la preuve |
| Q3 | 379 | établi hors du dépôt | note 3 (p. 379), sous une condition ; source non archivée pour la preuve |
| Q4 | 379 | hors de portée | théorème 2.6 (p. 362) ; cas calculés dans KNOTS-04 |
| Q5 | 379 | hors de portée | définition renvoyée à [Th 1], source non archivée |
| Q6 | 379 | hors de portée | implique la question 5 dans beaucoup de cas ; source non archivée |
| Q7 | 379 | hors de portée | théorie de référence développée dans [Th 1], source non archivée |
| Q8 | 379 | hors de portée | question 6, 7 et 8 réunies prouveraient la question 5 ; source non archivée |
| Q9 | 379 | hors de portée | cas particuliers ([Th 1]), source non archivée |
| Q10 | 379 | hors de portée | cas particuliers ([Th 1]), source non archivée |
| Q11 | 379 | hors de portée | notions du §5 (pp. 371, 378) ; source non archivée |
| Q12 | 379 | hors de portée | l'énoncé dit l'information connue « not yet complete » ; source non archivée |
| Q13 | 379 | hors de portée | conséquence probable de la question 5 ; source non archivée |
| Q14 | 379 | hors de portée | théorème 5.7 (p. 376) comme cas particulier ; source non archivée ([Can, Th]) |
| Q15 | 380 | hors de portée | théorème 3.3 (p. 364) ; source non archivée |
| Q16 | 380 | hors de portée | théorème 2.5 (p. 361), théorème de Mostow (p. 363) ; source non archivée |
| Q17 | 380 | hors de portée | plus fort que la question 16 ; source non archivée |
| Q18 | 380 | hors de portée | construction du tore de mapping (p. 375) ; source non archivée |
| Q19 | 380 | hors de portée | programme de recherche ; source non archivée |
| Q20 | 380 | calculable en un carnet | théorème 5.5 (p. 375) ; `flipper` 0.15.6, SOTA-OK ; carnet KNOTS-08 |
| Q21 | 380 | établi dans le dépôt | KNOTS-04, cellules 3 et 12 ; `snappy` 3.3.2 |
| Q22 | 380 | calculable en un carnet | théorèmes 3.6 et 3.7 (p. 365) ; `snappy` 3.3.2, SOTA-OK ; second candidat |
| Q23 | 380 | hors de portée | source non archivée ([Mil 2]) |
| Q24 | 380 | hors de portée | par analogie avec le théorème 2.6 (p. 362) ; le dépôt ne contient que l'homologie de Heegaard-Floer |

Répartition : 2 questions établies hors du dépôt, 1 établie dans le dépôt, 2 calculables en un carnet, 19 hors de portée.

## 3. Les questions, dans l'ordre de l'article

Le §6 de [A82] s'ouvre par une phrase qui fixe le statut de la liste : « Here are a few questions and projects concerning 3-manifolds and Kleinian groups which I find fascinating. » (p. 379).

### Q1 — Les 3-variétés ont-elles toutes une décomposition géométrique ?

**Page de la copie archivée** : p. 379.

**Énoncé**. Toute 3-variété admet-elle une décomposition en morceaux géométriques ?

**Verdict : hors de portée.** La question reprend la conjecture 1.1 de l'article : « The interior of every compact [3]-manifold has a canonical decomposition into pieces which have geometric structures » (p. 357). L'article y voit un guide de recherche et non un résultat prochain : la conjecture « subsumes the Poincaré conjecture » et « is likely not to be resolved quickly » (p. 358). Aucun carnet ne la tranche.

**Ce que l'article démontre**. Le §2 donne des cas particuliers, tous antérieurs à la question :

- théorème 2.3 [Th 2] (p. 359) : l'intérieur d'une 3-variété compacte à bord non vide porte une structure hyperbolique si et seulement si elle est première, homotopiquement atoroïdale et non homéomorphe à l'exemple 2.2 ; une structure hyperbolique y est de volume fini si et seulement si le bord est réunion de tores, « with the single exception of Example 2.1, which has no hyperbolic structure of finite volume » ;
- corollaire 2.4 (p. 359) : « Conjecture 1.1 is true for all compact, prime 3-manifolds with nonempty boundary » ;
- corollaire 2.5 (p. 360) : le complément d'un nœud a une structure géométrique si et seulement si le nœud n'est pas un satellite, et une structure hyperbolique si, de plus, il n'est pas un nœud torique — « It has a hyperbolic structure iff, in addition, K is not a torus knot ». L'article précise que ce corollaire « was first conjectured by R. Riley » sur la base d'exemples construits « with the aid of the computer » (p. 360) ;
- théorème 2.5 [Th 2] (p. 361) : « Conjecture 1.1 is true for Haken manifolds. A closed Haken manifold has a hyperbolic structure iff it is homotopically atoroidal. » ;
- théorème 2.6 [Th 1] (p. 362) et note 1 (p. 362), qui annonce pouvoir prouver la conjecture pour les variétés premières munies d'une symétrie dont l'ensemble des points fixes est de dimension [signe illisible] 1.

L'article énumère aussi les huit géométries dont la conjecture a besoin, « precisely eight homogeneous spaces (X, G) » (p. 358), dont le §4 (pp. 368–371) fait la description.

**Dans [A98]**. La série dont fait partie [A98] est présentée comme traitant de la conjecture qu'« all compact 3-manifolds admit canonical decompositions into geometric pieces » ([A98], p. 1). Le cas particulier y porte un nom : conjecture 0.1 (« Indecomposable Implies Geometric »), dont le théorème 0.2 (« Atoroidal Haken Is Hyperbolic ») est le résultat principal annoncé, et il est écrit que « Conjecture 0.1 is far from being proven in general » ([A98], p. 1).

**Source non archivée.** [Th 1] (« The geometry and topology of 3-manifolds », preprint, p. 381) et la forme publiée de [Th 2] ne sont pas au gisement. L'état de la question après ces textes n'est pas écrit ici.

### Q2 — Actions de groupes finis et points fixes

**Page de la copie archivée** : p. 379.

**Énoncé**. Toute action d'un groupe fini sur une 3-variété est-elle équivalente à une action respectant la géométrie ? En particulier : pour un difféomorphisme $\varphi$ d'ordre fini d'une variété hyperbolique, existe-t-il une isotopie équivariante de $\varphi$ à une isométrie ? En particulier encore : l'ensemble de ses points fixes est-il isotopique à une réunion de géodésiques ?

**Verdict : établi hors du dépôt.** La question porte une note ajoutée lors de la correction des épreuves, la note 3 (p. 379) : « Added in proof. This is now proven, provided, for (3), the complement of the singular locus is irreducible. »

Deux passages de l'article vont dans le même sens :

- note 2 (p. 366), qui renvoie à la note 1 : « The result alluded to in the previous footnote generalizes this and gives a new, purely geometric proof. It implies for instance, that a diffeomorphism of finite order of a hyperbolic manifold has a fixed point set isotopic to a finite union of geodesics. » ;
- le théorème sur la conjecture de Smith (p. 366, numéroté 3.4 dans l'article) : si $\varphi: S^3 \to S^3$ est un difféomorphisme préservant l'orientation, d'ordre fini et admettant un point fixe, alors son ensemble de points fixes est un cercle non noué et $\varphi$ est conjugué à une isométrie. L'article renvoie aux actes du congrès sur la conjecture de Smith [Smi].

**Réserves.** La note 3 est une assertion de l'auteur : sa preuve n'est pas dans l'article. La note est appelée deux fois, à la fin de la question 2 et à la fin de la question 3 ; la condition qu'elle énonce vise la question 3. L'article ne dit pas laquelle des trois phrases de la question 2 elle couvre.

**Source non archivée.** Les actes du congrès [Smi] (« Proceedings of the Smith Conjecture Conference at Columbia University », p. 381) et la publication de la preuve annoncée par la note 3 ne sont pas au gisement.

### Q3 — Décomposition géométrique des orbifolds

**Page de la copie archivée** : p. 379.

**Énoncé**. Tout orbifold de dimension 3 qui ne contient pas de sous-orbifold de dimension 2 « mauvais » admet-il une décomposition géométrique ? L'article note que cette question contient la question 2 et renvoie à [Th 1] pour la terminologie.

**Verdict : établi hors du dépôt.** La question porte la même note 3 (p. 379) que la question 2, et c'est à elle que s'applique la condition : le résultat est annoncé comme prouvé, « provided, for (3), the complement of the singular locus is irreducible ». Le verdict vaut donc sous cette condition, qui est écrite dans l'article.

**Réserves.** La preuve n'est pas dans l'article. [A98] annonce une partie de la série consacrée aux orbifolds : « Part VII will deal with orbifolds », partie qui établirait que « the geometrization conjecture holds for orbifolds with nonempty singular locus » ([A98], p. 2) ; cette partie VII n'est pas au gisement, et l'énoncé de [A98] est un programme, non une démonstration.

**Source non archivée.** [Th 1], qui définit la terminologie, et la partie VII de la série ne sont pas au gisement.

### Q4 — Théorie globale de la chirurgie de Dehn hyperbolique

**Page de la copie archivée** : p. 379.

**Énoncé**. Développer une théorie globale de la chirurgie de Dehn hyperbolique ; donner des bornes supérieures générales et explicites sur les chirurgies non hyperboliques ; décrire la géométrie limite qui apparaît quand la chirurgie de Dehn hyperbolique cesse de fonctionner. L'article ajoute que le comportement à la limite peut être très beau sur un certain nombre d'exemples, qu'il n'existe pas de théorie générale, et que c'est une approche possible des questions 1 et 3.

**Verdict : hors de portée.** La question demande une théorie, non un calcul. Le théorème 2.6 [Th 1] (p. 362) dit que, si le complément d'un entrelacs $L$ porte une structure hyperbolique, la plupart des chirurgies de Dehn le long de $L$ donnent des variétés hyperboliques, et l'article juge la voie la plus prometteuse pour la question 1 être de « try to eliminate the vagueness from Theorem 2.6, and analyze exactly what happens under all Dehn surgeries » (p. 362).

**Le calcul que l'article raconte**. L'article décrit son propre programme (p. 362) : les exemples étudiés sont des fibrés en tores sur le cercle, avec une chirurgie de Dehn le long d'une section ; « I wrote a computer program which found hyperbolic structures for particular Dehn surgeries on particular torus bundles over the circle ». La sortie du programme est décrite p. 362 : « the output from my computer program which performs Dehn surgery on torus bundles over the circle is a tesselation of the plane minus the origin by triangles », le motif combinatoire étant fixé et certains triangles devant être semblables.

**Ce que le dépôt calcule déjà**. `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-04-Geometrie-Hyperbolique-Python.ipynb`, cellule 15, remplit le complément du nœud de huit selon neuf pentes et affiche volume et type de solution. Les pentes 2/1 et 3/1 rendent un volume nul et le type « contains flat tetrahedra » ; les sept autres rendent des volumes strictement croissants avec la pente, de 0.9813688288922321 (5/1) à 2.02653772044226 (101/1), sous le volume 2.029883212819307 du complément.

**Source non archivée.** [Th 1], auquel la question renvoie, n'est pas au gisement.

### Q5 — Les groupes kleinien sont-ils tous géométriquement apprivoisés ?

**Page de la copie archivée** : p. 379.

**Énoncé**. Tous les groupes kleinien sont-ils géométriquement apprivoisés ? La définition est renvoyée à [Th 1], et l'article précise qu'elle « should be extended appropriately to the general case ».

**Verdict : hors de portée.** La notion elle-même n'est définie que dans [Th 1], qui n'est pas au gisement : on ne peut donc ni la formuler ici, ni écrire quoi que ce soit de son état après 1982.

**Le cadre que l'article pose au §5** (pp. 371–378), où se logent les questions 5 à 13 :

- p. 371 : un groupe kleinien est un sous-groupe discret de $\mathrm{PGL}_2(\mathbb{C})$ ; l'ensemble des points d'accumulation des orbites est l'ensemble limite $L_\Gamma$, son complément le domaine de discontinuité $D_\Gamma$ ; le théorème 5.1 (« Ahlfors finite area theorem ») énonce que « The total hyperbolic area of $D_\Gamma/\Gamma$ is finite » ;
- p. 371 : le théorème de déformation de base, « developed by Ahlfors, Bers, Mostow, Sullivan and others », et l'espace de Teichmüller comme lieu des géométries ;
- pp. 372–373 : des ensembles limites qui sont des courbes, figurés p. 372 ; « Poincaré was taken by the nondifferentiable nature of the curves which even have Hausdorff dimension > 1, as described in Sullivan's article [Sul 1] » (p. 373) ; un groupe dont l'ensemble limite est un cercle est un groupe fuchsien, un groupe dont l'ensemble limite est une courbe de Jordan est quasi-fuchsien (p. 373) ;
- p. 373 : lamination géodésique, mesure transverse invariante, lamination mesurée ;
- p. 374 : l'espace des laminations mesurées $\mathcal{ML}_0(S)$ est « homeomorphic to Euclidean space of the same dimension as the Teichmüller space for S » (théorème 5.2 [Th 1]) ; les espaces projetivisés $P\mathcal{ML}(S)$ et $P\mathcal{ML}_0(S)$ (théorème 5.3) ; le théorème 5.4, « double limit theorem [Th 3] », sur une paire de laminations projetives qui remplissent $S$ ;
- p. 378 : le théorème 5.8 [Th 2] et la « ending lamination » attachée à chaque composante du bord.

**Dans [A98]**. La partie VI est annoncée comme la partie qui développera « some necessary theory of geometrically tame hyperbolic manifolds », théorie « first developed in Ref. Thu86 », avec un résultat plus fort dû à Francis Bonahon ([Bon86]) ([A98], p. 2). Aucun de ces textes n'est au gisement, hormis l'eprint lui-même.

**Source non archivée.** [Th 1], [Bon86], et la forme publiée [Thu86] de [Th 2].

### Q6 — Tout groupe kleinien est-il limite de groupes géométriquement finis ?

**Page de la copie archivée** : p. 379.

**Énoncé**. Tout groupe kleinien est-il une limite de groupes géométriquement finis ? L'article ajoute que, dans beaucoup de cas, cela impliquerait la question 5.

**Verdict : hors de portée.** La question est un programme de théorie des limites ; aucune source archivée ne la tranche, et l'article lui-même ne l'aborde pas autrement que par cette remarque de dépendance.

**Ancrages dans l'article**. Le paragraphe qui précède les questions (p. 378) annonce les « significant theorems which back up the double limit theorem by deriving information about the geometry of the quotient manifolds in the limits which the double limit theorem produces », et cite [Th 1] et [Th 2] à ce propos.

**Source non archivée.** [Th 1] et [Th 2], cités par l'article pour la théorie des limites.

### Q7 — Théorie des groupes de Schottky et de leurs limites

**Page de la copie archivée** : p. 379.

**Énoncé**. Développer une théorie des groupes de Schottky et de leurs limites, analogue à la théorie des groupes quasi-fuchsiens et de leurs limites développée dans [Th 1].

**Verdict : hors de portée.** La question demande une construction ; la théorie à laquelle elle secompare est dans [Th 1], non archivée.

**Ancrages dans l'article**. Le double limit theorem 5.4 (p. 374) est l'exemple de référence du genre de théorie demandé : à partir d'une paire de laminations projetives remplissant $S$, il donne une sous-suite de groupes quasi-fuchsiens qui converge algébriquement vers un groupe kleinien isomorphe à $\pi_1(S)$.

**Source non archivée.** [Th 1] et [Th 3] (le théorème 5.4 y renvoie).

### Q8 — Limites des groupes quasi-fuchsiens avec paraboliques accidentels

**Page de la copie archivée** : p. 379.

**Énoncé**. Analyser les limites des groupes quasi-fuchsiens présentant des paraboliques accidentels. L'article souligne que les questions 6, 7 et 8 réunies prouveraient la question 5 « in a very satisfying way ».

**Verdict : hors de portée.** Aucun artefact du dépôt ni carnet ne produit ces limites ; l'article ne donne pas d'argument pour elles.

**Ancrages dans l'article**. Les laminations de remplissage qui servent d'hypothèses au double limit theorem (p. 374) et la notion de lamination arationnelle (p. 374) sont le matériau de cette question ; le théorème 5.4 [Th 3] en est le résultat voisin.

**Source non archivée.** [Th 1], [Th 3].

### Q9 — $\mathbb{H}^3/\Gamma$ est-il toujours l'intérieur d'une variété compacte ?

**Page de la copie archivée** : p. 379.

**Énoncé**. Pour un groupe kleinien $\Gamma$ de type fini, $\mathbb{H}^3/\Gamma$ est-il toujours homeomorphe à l'intérieur d'une variété compacte ? L'article note que c'est établi dans beaucoup de cas pour les groupes géométriquement apprivoisés, dans [Th 1].

**Verdict : hors de portée.** Les cas établis sont ceux de [Th 1], non archivée ; le cas général n'est traité par aucun artefact du dépôt.

**Ancrages dans l'article**. La question est l'expression topologique d'une condition déjà rencontrée p. 359 (théorème 2.3 : l'intérieur d'une 3-variété compacte à bord non vide porte une structure hyperbolique sous trois conditions) et p. 361 (définition des variétés de Haken, obtenues en coupant suivant des surfaces incompressibles).

**Source non archivée.** [Th 1].

### Q10 — Problème de la mesure de Ahlfors

**Page de la copie archivée** : p. 379.

**Énoncé**. L'ensemble limite d'un groupe kleinien de type fini a-t-il toujours soit la mesure pleine, soit la mesure nulle ? Dans le premier cas, $\Gamma$ agit-il ergodiquement ? L'article note que c'est établi dans beaucoup de cas pour les groupes géométriquement apprivoisés, dans [Th 1].

**Verdict : hors de portée.** Même raison que pour la question 9 : les cas établis sont dans [Th 1], non archivée.

**Ancrages dans l'article**. Les ensembles limites qui sont des courbes sont figureés p. 372 et décrits p. 373 : « Here are some computer sketches of examples in which the limit set is a curve », et la mention des courbes « which even have Hausdorff dimension > 1, as described in Sullivan's article [Sul 1] » (p. 373). Ces exemples sont l'objet même de la question : un ensemble limite peut être de dimension 1, donc de mesure nulle en dimension 3, ce que la question demande de généraliser.

**Source non archivée.** [Th 1] et l'article de Sullivan cité par l'article sous [Sul 1].

### Q11 — Classification des représentations géométriquement apprivoisées

**Page de la copie archivée** : p. 379.

**Énoncé**. Classifier les représentations géométriquement apprivoisées d'un groupe donné. Sont-elles paramétrées par leurs laminations terminales, leurs paraboliques et la structure conforme du domaine de discontinuité ?

**Verdict : hors de portée.** Le programme est vaste et ses briques (notion de lamination terminale, structures sur le domaine de discontinuité) renvoient à [Th 1] et [Th 2] pour leurs définitions précises ; aucun artefact du dépôt ne les calcule.

**Ancrages dans l'article**. La « ending lamination » est introduite p. 378, à la suite du théorème 5.8 : dans les limites produites par 5.8, « there is an "ending lamination" associated to each component of ∂M such that the associated components of D_Γ collapse in the limit ». Le domaine de discontinuité et les espaces de laminations projetivisées sont définis p. 371 et p. 374.

**Dans [A98]**. La partie II est annoncée comme construisant « hyperbolic structures on atoroidal 3-manifolds which fiber over a circle » ([A98], p. 2).

**Source non archivée.** [Th 1], [Th 2].

### Q12 — Type de quasi-isométrie d'un groupe kleinien

**Page de la copie archivée** : p. 379.

**Énoncé**. Décrire le type de quasi-isométrie d'un groupe kleinien quelconque ; autrement dit, donner une formule pour une variété riemannienne qui admette un difféomorphisme vers $\mathbb{H}^3/\Gamma$ avec des métriques de rapport borné. L'article note qu'« A good deal of information about the quasi-isometry types is already known, but it is not yet complete ».

**Verdict : hors de portée.** L'article qualifie lui-même l'information connue d'incomplète et ne donne pas de méthode ; aucune source archivée ne fournit la formule demandée.

**Ancrages dans l'article**. La rigidity de Mostow (p. 363) donne le principe voisin : « any invariant of the geometry of a hyperbolic manifold is actually an invariant of its homotopy type », et le volume est de ce fait un invariant topologique (p. 364, théorème 3.4).

**Source non archivée.** Le corpus qui traiterait de cette question n'est pas au gisement.

### Q13 — Dimension de Hausdorff inférieure à 2 et finitude géométrique

**Page de la copie archivée** : p. 379.

**Énoncé**. Si l'ensemble limite d'un groupe kleinien de type fini a une dimension de Hausdorff inférieure à 2, le groupe est-il géométriquement fini ? L'article note que « This would probably be a consequence of 5 ».

**Verdict : hors de portée.** La question est conditionnée à la question 5, dont la notion de base n'est pas archivée ; aucun calcul du dépôt ne produit un ensemble limite de dimension de Hausdorff.

**Ancrages dans l'article**. Les seuls ensembles limites dont la dimension est discutée sont les courbes de dimension > 1 (p. 373), et le théorème 5.1 d'Ahlfors borne l'aire du domaine de discontinuité (p. 371) : l'argument qui relierait les deux est précisément celui que l'article renvoie à [Th 1].

**Source non archivée.** [Th 1] et l'article de Sullivan cité sous [Sul 1].

### Q14 — Ensembles limites de deux groupes isomorphes

**Page de la copie archivée** : p. 379 pour l'énoncé, qui se poursuit p. 380.

**Énoncé**. Soit $\Gamma$ tel que $(\mathbb{H}^3 \cup D_\Gamma)/\Gamma$ soit compact. L'ensemble limite de tout autre groupe kleinien $\Gamma'$ isomorphe à $\Gamma$ est-il l'image par un homéomorphisme de l'ensemble limite de $\Gamma$, l'homéomorphisme envoyant le point fixe d'un élément $\gamma$ sur les points fixes de l'élément correspondant $\gamma'$ ? L'article ajoute que le théorème 5.7 est un cas particulier, qu'il existe des exemples qui montrent qu'il n'y a pas de carte continue $L_\Gamma \times X \to S^2$ paramétrant les ensembles limites, et qu'il peut-être y ait une paramétrisation continue séparément dans les deux facteurs.

**Verdict : hors de portée.** L'article annonce un programme (la paramétration) plutôt qu'un résultat, et le cas particulier qu'il cite ne constitue pas une preuve du cas général.

**Ancrages dans l'article**. Le théorème 5.7 [Can-Th] (p. 376) : la courbe de remplissage de la sphère obtenue par la construction du tore de mapping s'étend continûment du cercle à l'infini de la couverture universelle de la fibre à la sphère à l'infini de $\mathbb{H}^3$. L'article note que « continuity is not known in the general case » (p. 376) et que le quotient obtenu est un modèle topologique de courbe remplissante (p. 376).

**Source non archivée.** [Can, Th] (« Sphere-filling curves and limit sets of Kleinian groups », p. 381) et la partie de la série qui traite des limites.

### Q15 — Séparation résiduelle des sous-groupes

**Page de la copie archivée** : p. 380.

**Énoncé**. Les sous-groupes de type fini d'un groupe kleinien de type fini peuvent-ils être séparés résiduellement du groupe ? Autrement dit, étant donné un sous-groupe $H$ de $\Gamma$ et un élément $\gamma \notin H$, existe-t-il un quotient fini de $\Gamma$ dans lequel l'image de $\gamma$ n'est pas dans l'image de $H$ ? L'article note que Peter Scott a établi cette propriété pour les groupes de surface, et qu'elle est utile à un certain nombre d'arguments topologiques, même pour des sous-groupes particuliers.

**Verdict : hors de portée.** Le cas général n'est établi par aucune source archivée, et le dépôt ne comporte pas d'outil de séparation résiduelle.

**Ancrages dans l'article**. La notion de finitude résiduelle est définie p. 364 : « A group G is called residually finite if for each $g \in G$ there is some finite quotient map $f: G \to F$ such that $f(g) \neq 1$ ». Le théorème 3.3 (p. 364) énonce que « The fundamental group of a Haken manifold, or of any manifold for which Conjecture 1.1 holds, is residually finite », et l'article ajoute que « It is a standard fact that a finitely generated subgroup of $\mathrm{GL}_n(\mathbb{Q})$ is residually finite », d'où la finitude résiduelle du groupe fondamental de toute 3-variété géométrique (p. 364). Le passage du groupe au sous-groupe est précisément l'objet de la question.

**Source non archivée.** La publication de Peter Scott citée par l'article n'est pas au gisement ; [A98] p. 2 mentionne un article expositif de Scott ([Sco83]) sur les structures géométriques, lui aussi absent.

### Q16 — Revêtement fini de Haken

**Page de la copie archivée** : p. 380.

**Énoncé**. Toute 3-variété asphérique, ou toute 3-variété hyperbolique, admet-elle un revêtement fini qui soit de Haken ? L'article rattache la question à la question 15.

**Verdict : hors de portée.** La question demande l'existence d'unCovering, non un calcul ; aucune source archivée ne la tranche.

**Ancrages dans l'article**. L'article donne lui-même l'argument qui fonctionne dans un sens : « By applying Mostow's theorem, and (2.5), it is easy to see that a homotopically atoroidal manifold with a finite-sheeted cover which is Haken is homotopy equivalent to a hyperbolic manifold » — le théorème 2.5 est celui de la p. 361 (« Conjecture 1.1 is true for Haken manifolds… »), le théorème de Mostow celui de la p. 363. L'article ajoute la raison de son doute : « Unfortunately, there seems to be little prospect of finding such finite-sheeted coverings without first knowing the manifold is hyperbolic ».

**Source non archivée.** [Th 2], qui porte le théorème 2.5.

### Q17 — Revêtement fini de premier nombre de Betti strictement positif

**Page de la copie archivée** : p. 380.

**Énoncé**. Toute 3-variété asphérique admet-elle un revêtement fini dont le premier nombre de Betti est strictement positif ? L'article précise que c'est plus fort que la question 16.

**Verdict : hors de portée.** Aucun artefact du dépôt ni carnet ne construit de coverings ; la question reste entière.

**Ancrages dans l'article**. Le lien avec les variétés de Haken passe par la p. 361 : « Any prime 3-manifold whose first homology has positive rank is Haken ». Un revêtement de premier nombre de Betti non nul est donc, dans la situation de l'article, un chemin vers une variété de Haken, c'est-à-dire vers la question 16.

**Source non archivée.** [Th 1], [Th 2], qui portent les résultats d'algèbre topologique et de hyperbolicité cités par l'article.

### Q18 — Revêtement fini fibré sur le cercle

**Page de la copie archivée** : p. 380.

**Énoncé**. Toute 3-variété hyperbolique admet-elle un revêtement fini qui fibré sur le cercle ? L'article écrit que cette question, « dubious-sounding », semble avoir « a definite chance for a positive answer ».

**Verdict : hors de portée.** La construction demandée (un fibré sur le cercle comme quotient d'une fibration de surface) n'est pas dans le dépôt, et l'article ne fournit pas de démonstration.

**Ancrages dans l'article**. La construction du tore de mapping est décrite p. 375 : « One simply forms the product $S \times I$ and identifies each point $(x, 1)$ to $(\varphi(x), 0)$ » ; le théorème 5.6 [Th 3] (p. 375) donne le critère d'hyperbolicité d'un tel tore de mapping ; le corollaire 3.2 (p. 363) donne la rigidité du nombre de classes d'homotopie de Diff$(M)$.

**Dans [A98]**. La partie II est annoncée comme construisant « hyperbolic structures on atoroidal 3-manifolds which fiber over a circle » ([A98], p. 2).

**Source non archivée.** [Th 3], [Th 1].

### Q19 — Propriétés des quotients de sous-groupes arithmétiques

**Page de la copie archivée** : p. 380.

**Énoncé**. Trouver des propriétés topologiques et géométriques des espaces quotients de sous-groupes arithmétiques de $\mathrm{PSL}_2(\mathbb{C})$. L'article ajoute que ces variétés « often seem to have special beauty ».

**Verdict : hors de portée.** C'est un programme de recherche ouvert ; l'article ne le traite nulle part ailleurs, et aucune source archivée ne donne de réponse.

**Ancrages dans l'article**. Les seules propriétés géométriques générales données par l'article pour les variétés hyperboliques sont topologiques : le volume est un invariant topologique (p. 364) et il est bien ordonné (p. 365). L'espace des représentations discrètes et fidèles, up to conjugaison, est l'espace de déformation algébrique, compact sous les hypothèses du théorème 5.8 (p. 378).

**Source non archivée.** Le corpus arithmétique correspondant n'est pas au gisement.

### Q20 — Forme canonique, action sur les laminations projetées, problème du mot et problème de conjugaison

**Page de la copie archivée** : p. 380.

**Énoncé**. Développer un programme qui calcule la forme canonique d'un difféomorphisme général d'une surface, et qui calcule l'action du groupe des difféomorphismes sur $P\mathcal{ML}_0(S)$. S'en servir pour implémenter un algorithme du problème du mot et du problème de conjugaison dans le groupe des classes d'isotopie des difféomorphismes d'une surface.

**Verdict : calculable en un carnet.** Outil réel : `flipper` 0.15.6, installé et invoqué dans l'environnement noyau du dépôt ; verdict SOTA **SOTA-OK** (le vrai outil est proprement installé et invoqué, les sorties committées sont ses vraies sorties). Le carnet désigné est `KNOTS-08-Trichotomie-Diffeomorphismes-Surfaces-Python.ipynb`, livré par une PR distincte de la présente issue.

**Ce que le carnet calcule, et qui est mesuré aujourd'hui dans l'environnement noyau** (Python 3.13.16) :

- *la forme canonique* au sens du théorème 5.5 (p. 375) — les trois alternatives — obtenue par `nielsen_thurston_type()`, qui rend `Pseudo-Anosov`, `Periodic` ou `Reducible` ;
- *la dilatation*, exacte, avec son polynôme minimal : sur $S_{1,1}$ (tore une fois percé), le mot `aB` a pour dilatation 2.618033988, de polynôme minimal $x^2 - 3x + 1$, et le mot `aBB` 3.732050807, de polynôme minimal $x^2 - 4x + 1$ ; sur $S_{1,2}$, `aaBBcc` a pour dilatation 9.898979485, de polynôme minimal $x^2 - 10x + 1$ ; sur $S_{2,1}$, `aBcD` a pour dilatation 4.390256884, de polynôme minimal de degré 4 ($x^4 - 7x^3 + 13x^2 - 7x + 1$) ;
- *l'action sur l'espace des laminations projetées* : pour `aB`, la lamination invariante est $(2.618033988,\ 1.618033988,\ 1.000000000)$ et l'image par `h` est exactement $\lambda$ fois cette lamination sur chacun des trois poids ; la lamination instable est $(0.381966011,\ 0.618033988,\ 1.000000000)$, non projectivement égale à la stable : ce sont les deux points fixes du cas (c) du théorème 5.5, les poids instables étant les inverses exacts des poids stables ;
- *le problème du mot* : `is_identity()` rend `True` pour `aA`, `aaAA`, `abababababab`, et `False` pour `a`, `aa`, `ab`, `abAB`, `aB`, `aBB` ;
- *le problème de conjugaison* : `is_conjugate_to` rend `True` pour (`aB`, `Ba`), (`aB`, `bA`), (`aB`, `Ab`), (`aBB`, `BBa`), et `False` pour (`aB`, `aBB`) ;
- *le lien avec la question 21*, par le théorème 5.6 (p. 375) : le tore de mapping de `aB` a pour volume 2.02988321282 et est identifié par SnapPy au complément du nœud de huit, ce que la p. 377 confirme en décrivant le nœud de huit comme le tore de mapping du difféomorphisme du tore percé.

La commande qui produit les premiers résultats, exécutée depuis la racine du dépôt :

```bash
python -c "import flipper
T = flipper.load('S_1_1')
for w in ['a', 'ab', 'aB', 'aBB']:
    h = T.mapping_class(w)
    print(w, h.nielsen_thurston_type(), h.dilatation())"
```

sa sortie :

```text
a Reducible 1
ab Periodic 1
aB Pseudo-Anosov 2.618033988
aBB Pseudo-Anosov 3.732050807
```

**Ce que le carnet ne calcule pas**, et qui est écrit pour rester exact : l'action du groupe sur une lamination *arbitraire* n'est mesurée que sur les laminations fixes du cas (c) ; le système de courbes invariantes du cas (b) n'est pas exposé par l'outil dans ce qui a été mesuré ; l'outil refuse les opérations réservées au cas pseudo-Anosov (`is_conjugate_to`, `bundle`) hors de ce cas, ce qui est cohérent avec le fait que la condition (c) du théorème 5.5 est une précondition de ces opérations.

**Ancrages dans l'article**. Théorème 5.5 (p. 375) pour les trois alternatives et pour la lecture de la classification : « Theorem 5.5 is part of the classification of conjugacy classes of diffeomorphisms of surfaces up to isotopy [Th 4] or [F, L, P], analogous to Jordan form » ; p. 374 pour $P\mathcal{ML}_0(S)$, l'espace des laminations projetivisées que l'action considère ; p. 375 pour le nom de l'alternative (c), « a pseudo-Anosov homeomorphism » ; p. 376 pour le théorème 5.7 et la courbe remplissante associée.

**Source non archivée.** [Th 4] (« On the geometry and dynamics of diffeomorphisms of surfaces, I », p. 381) et [F, L, P] (« Travaux de Thurston sur les surfaces », p. 381) ne sont pas au gisement : la classification complète et sa référence bibliographique ne peuvent donc être citées qu'à travers le texte de 1982. [A98] p. 2 annonce pour sa partie V « some material on homeomorphisms of surfaces », en renvoyant à « my preprint Ref. Thud » et à « Ref. Fet al.79 » (notations de l'eprint pour [Th 4] et [F, L, P]) ; cette partie n'est pas au gisement non plus. La documentation algorithmique de l'outil n'est pas archivée : seules les mesures ci-dessus sont affirmées.

### Q21 — Programme de calcul des structures hyperboliques

**Page de la copie archivée** : p. 380.

**Énoncé**. Développer un programme qui calcule des structures hyperboliques sur les 3-variétés.

**Verdict : établi dans le dépôt.** Un artefact du dépôt met la question en œuvre et le montre ; l'artefact et la commande qui le montre sont cités.

**L'artefact**. `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-04-Geometrie-Hyperbolique-Python.ipynb`, cellule 3 (triangulation du complément du nœud de huit en deux tétraèdres idéaux, volume par tétraèdre) et cellule 12 (total $2 \cdot D(z)$ comparé au volume rapporté par SnapPy). La commande qui lit la cellule 12 et sa sortie committée :

```bash
python -c "import json;p='MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-04-Geometrie-Hyperbolique-Python.ipynb';nb=json.load(open(p,encoding='utf-8'));c=nb['cells'][12];print(''.join(c['source']));print('--- sortie commitee ---');print(''.join(c['outputs'][0]['text']))"
```

sa sortie :

```text
Volume total (somme 2 * D(z)) : 2.0298832128193074
Volume total (Manifold)       : 2.029883212819307
Écart                        : 4.440892098500626e-16
OK : 2 . D(z) = volume Manifold à 1e-10 près.
```

**Ce que cela ne couvre pas.** Le dépôt calcule une structure hyperbolique sur des exemples donnés par leur nom dans le catalogue de SnapPy ; il ne contient pas le programme décrit par l'article, qui doit opérer sur une description quelconque d'une 3-variété. La troisième étape du raisonnement de l'article (p. 367–368) — vérifier que la variété obtenue est homeomorphe à celle de départ — n'est pas couverte non plus : l'article y écrit « there is no known algorithm which will show that the two manifolds are not homeomorphic » (p. 368).

**Ancrages dans l'article**. L'article décrit en détail la voie qu'il appelle de ses vœux (pp. 366–367) : calculer les représentations de $\pi_1(M)$ dans $\mathrm{PSL}_2(\mathbb{C})$, puis vérifier qu'une représentation est discrète et fidèle, ce qu'il décrit comme « the part which at first sounds dubious », avec le programme de Robert Riley ; « Riley's work makes it clear that there is a rigorous, but not generally practical, algorithm for computing hyperbolic structures » (p. 366). La première étape se fait par résolution d'un système de polynômes, dont l'article note le coût exponentiel (p. 366). La figure 6 (p. 367) montre « A fundamental domain for a discrete group of hyperbolic motions with compact quotient, generated by R. Riley's computer program ».

**Source non archivée.** [Th 1], qui porte le théorème 2.6 et la théorie de la chirurgie hyperbolique.

### Q22 — Tables de volumes et d'invariants de Chern-Simons

**Page de la copie archivée** : p. 380.

**Énoncé**. Tabuler les volumes et les invariants de Chern-Simons, et d'autres informations simples, pour un ensemble de 3-variétés : par exemple les nœuds des tables de nœuds. Se donner le sentiment pratique du bon ordre.

**Verdict : calculable en un carnet.** Outil réel : `snappy` 3.3.2, installé et invoqué dans l'environnement noyau du dépôt ; verdict SOTA **SOTA-OK**. C'est le second candidat de cet inventaire : la question 20 est celle que ce pli désigne pour l'artefact exécutable, la question 22 est la suivante, qu'un pli ultérieur pourrait traiter.

**Ce qui est mesuré aujourd'hui** (Python 3.13.16, `snappy` 3.3.2) :

- le complément du nœud de huit a pour volume 2.029883212819307 et pour invariant de Chern-Simons $-5.6244555 \times 10^{-17}$, soit zéro à la précision numérique ;
- une autre variété du même catalogue, `m003`, a pour volume 2.029883212819308 — le même volume à $10^{-15}$ près — et pour invariant de Chern-Simons 0.25000000 ; les listes d'identification des deux sont disjointes, `m003` n'étant pas le nœud de huit : ce sont deux variétés distinctes de volume égal, ce que le théorème 3.6 (p. 365) permet (« The set of manifolds with any given volume is finite ») ;
- le carnet `KNOTS-04-Geometrie-Hyperbolique-Python.ipynb` tabule déjà huit nœuds avec leur volume et leur type de solution, et les neuf remplissages de Dehn du complément du nœud de huit (cellule 22 et cellule 15).

**La correspondance avec les deux candidats de l'article**. L'article propose en 1982 deux valeurs candidates : « Is $v_\omega = 2.029883 \dots$ the volume of $S^3 - $ [figure eight] ? » et « The best candidate for $v_1$, so far is the volume of a manifold obtained by Dehn surgery along the figure eight knot; its volume is about .98 » (p. 365). Les deux nombres se retrouvent dans les mesures du dépôt : le volume du nœud de huit vaut 2.029883212819307, et le remplissage 5/1 de son complément vaut 0.9813688288922321. Cette correspondance est un fait numérique, pas une démonstration : le bon ordre lui-même (théorèmes 3.6 et 3.7, p. 365) est un théorème, non un calcul.

**Ce que le carnet ne calcule pas**. L'invariant de Chern-Simons lui-même n'est pas l'objet de la question 22 que le dépôt sait produire : les valeurs ci-dessus viennent de SnapPy, dont l'algorithme n'est pas documenté dans le gisement. La densité des valeurs de l'invariant est due à Meyerhoff (p. 366) et son article [Mey] n'est pas archivé.

**Ancrages dans l'article**. Théorèmes 3.6 et 3.7 (p. 365) sur le bon ordre des volumes et le type d'ordre $\omega^\omega$, avec la note qui en précise la lecture (premier volume $v_1$, second $v_2$, troisième $v_3$, puis le premier point d'accumulation $v_\omega$, plus petit volume d'une variété à une cuspide, puis $v_{\omega^2}$, plus petit volume à deux cuspsides) ; le caractère topologique du volume (p. 364) ; l'invariant d'eta et l'invariant de Chern-Simons pensés comme la partie imaginaire d'une constante complexe dont le volume est la partie réelle (p. 365).

**Source non archivée.** [Mey] (« The Chern-Simons invariant for hyperbolic 3-manifolds », thèse, Princeton University, 1981, p. 381) et [Mil 2] (« Hyperbolic geometry: the first 150 years », proceedings, p. 381).

### Q23 — Les volumes ne sont pas tous rationnellement liés

**Page de la copie archivée** : p. 380.

**Énoncé**. Montrer que les volumes des 3-variétés hyperboliques ne sont pas tous rationnellement liés entre eux. L'article renvoie à [Mil 2].

**Verdict : hors de portée.** L'argument attendu repose sur la référence citée par l'article, qui n'est pas au gisement ; la question porte de plus sur une propriété d'un ensemble infini de volumes, qu'aucun carnet ne peut trancher par calcul.

**Ancrages dans l'article**. La structure de l'ensemble des volumes est donnée par les théorèmes 3.6 et 3.7 (p. 365) : un sous-ensemble bien ordonné de $\mathbb{R}$, de type d'ordre $\omega^\omega$.

**Source non archivée.** [Mil 2] (« Hyperbolic geometry: the first 150 years », proceedings, p. 381).

### Q24 — La plupart des variétés de genre donné sont hyperboliques

**Page de la copie archivée** : p. 380.

**Énoncé**. Montrer que la plupart des 3-variétés munies de diagrammes de Heegaard d'un genre donné portent des structures hyperboliques, par analogie avec le théorème de la chirurgie de Dehn hyperbolique. L'article ajoute : « This would be the next step after 7 ».

**Verdict : hors de portée.** L-analogie visée n'est pas une démonstration, et le dépôt ne fournit ni les diagrammes de Heegaard de genre fixé que la question demande de tabuler, ni une théorie qui s'y applique : les seules mentions de Heegaard dans la série `Noeuds` concernent l'homologie de Heegaard-Floer (carnet `KNOTS-01`), qui n'est pas l'objet de la question.

**Ancrages dans l'article**. Le théorème 2.6 [Th 1] (p. 362) est le modèle de l'analogie : « Then most manifolds obtained from $M$ by Dehn surgery along $L$ have hyperbolic structures », avec la réserve que « most » y est l'objet d'une élimination de l'imprécision (p. 362). La référence « 7 » est le renvoi de l'article à une autre question de sa liste.

**Source non archivée.** [Th 1].

## 4. Ce que le gisement ne contient pas

La bibliographie de l'article (p. 381) cite des références qui ne sont pas au gisement. Aucune n'est résumée ici, et aucun résultat postérieur à 1982 n'est nommé dans ce document : le tableau liste ce que l'article cite, pas ce que la recherche a produit depuis.

| Référence de l'article | Entrée telle qu'imprimée p. 381 | Questions concernées |
|---|---|---|
| [Th 1] | « W. Thurston, The geometry and topology of 3-manifolds, preprint, Princeton Univ. Press (to appear). » | 1, 3, 4, 5, 7, 9, 10, 13, 16, 21, 24 |
| [Th 2] | « Hyperbolic structures on 3-manifolds, I: deformations of acylindrical manifolds, preprint. » | 1, 9, 10, 11, 16, 17, 18 (forme archivée : [A98], eprint) |
| [Th 3] | « Hyperbolic structures on 3-manifolds, II: surface groups and 3-manifolds which fiber over the circle. » | 7, 8, 18 |
| [Th 4] | « On the geometry and dynamics of diffeomorphisms of surfaces, I, preprint. » | 20 |
| [F, L, P] | « A. Fathi, F. Laudenbach, V. Poénaru et al., Travaux de Thurston sur les surfaces, Astérisque 66-67, Société Mathématique de France, 1979. » | 20 |
| [Mil 2] | « J. Milnor, Hyperbolic geometry: the first 150 years, proceedings. » | 23 |
| [Smi] | « Proceedings of the Smith Conjecture Conference at Columbia University, (to appear). » | 2 |
| [Mey] | « R. Meyerhoff, The Chern-Simons invariant for hyperbolic 3-manifolds, thesis, Princeton University, 1981. » | 22 |
| [Can, Th] | « J. Cannon and W. Thurston, Sphere-filling curves and limit sets of Kleinian groups (to appear). » | 14 |

S'y ajoutent :

- la forme publiée de [Th 2], que l'eprint archivé désigne comme la version définitive et à laquelle il renvoie pour toute citation ([A98], p. 1) ;
- les parties II à VII de la série, dont [A98] (partie I) annonce le programme ([A98], p. 2) ;
- les publications qui tranchent les questions 1, 4 à 19 et 23 après 1982, qu'aucune source archivée ne permet de nommer ici.

Une demande de dépôt de ces sources est enregistrée au registre des questions user de la machine.

## 5. L'artefact désigné par cet inventaire

Cet inventaire désigne **la question 20** comme celle qui se rend calculable dans un carnet, et désigne le carnet qui la rend calculable :

`MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-08-Trichotomie-Diffeomorphismes-Surfaces-Python.ipynb`

Le carnet doit, sur le modèle du théorème 5.5 (p. 375) :

1. placer un difféomorphisme de surface dans l'une des trois alternatives, par le calcul de son type et de sa dilatation exacte ;
2. calculer les deux points fixes du cas (c) dans l'espace des laminations projetivisées $P\mathcal{ML}_0(S)$ (p. 374), et vérifier sur ces points que l'action est la multiplication par la dilatation ;
3. résoudre le problème du mot et le problème de conjugaison dans le groupe des classes d'isotopie ;
4. calculer le tore de mapping du cas (c) (théorème 5.6, p. 375) et le relier au carnet `KNOTS-04-Geometrie-Hyperbolique-Python.ipynb`, dont il donne le volume.

Outil : `flipper` 0.15.6, avec `snappy` 3.3.2 pour le tore de mapping. Verdict SOTA : **SOTA-OK** — l'outil réel est installé et invoqué, et les sorties committées sont ses vraies sorties.

La question 22, également calculable, est le candidat suivant pour un pli ultérieur ; l'inventaire la désigne sans lui destiner un carnet dans ce pli.
