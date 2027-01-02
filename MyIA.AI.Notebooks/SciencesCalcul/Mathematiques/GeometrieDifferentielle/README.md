# GEODIFF — géométrie différentielle : de Rham, Morse et Bonnet-Myers, lus dans l'amont Lean

[SciencesCalcul/Mathematiques](../README.md) · [Note de conception du Pli 3](../../../../docs/lean/origami-pli3-note-conception.md) · [Série Lean](../../../SymbolicAI/Lean/README.md)

Sous-série de [SciencesCalcul/Mathematiques](../README.md), ouverte par le Pli 3 de l'EPIC Origami [#18205](https://github.com/jsboige/CoursIA/issues/18205) (issue [#35947](https://github.com/jsboige/CoursIA/issues/35947)). Elle lit trois pièces de la géométrie différentielle dans un **amont Lean** — [`qinz1yang/differential-geometry`](https://github.com/qinz1yang/differential-geometry), épinglé sur le tag `v0.1.3`, licence Apache-2.0 — et elle les **mesure** avant de les commenter : chaque carnet commence par la mathématique, fait le calcul à la main, contrôle ce calcul par un contre-témoin qui doit échouer, puis lit l'énoncé formel mot à mot et le confronte à son manuel.

L'amont est une **dépendance** : le lac [`differential_lean`](../../../SymbolicAI/Lean/differential_lean/README.md) reste où il est, le tag est épinglé, et **aucune source amont n'est recopiée** dans ce dépôt. Ce que le dépôt garde, ce sont les carnets et les relevés de mesure — [`temoin-pli3.json`](temoin-pli3.json) pour les carnets 01 et 02, [`temoin-pli3-bonnet-myers.json`](temoin-pli3-bonnet-myers.json) pour le carnet 03.

## Comment lire ce README

- **Vous découvrez** : ouvrez [GEODIFF-01](GEODIFF-01-Cohomologie-DeRham-Lean-Python.ipynb), puis [GEODIFF-02](GEODIFF-02-Lemme-De-Morse-Lean-Python.ipynb), puis [GEODIFF-03](GEODIFF-03-Bonnet-Myers-Lean-Python.ipynb). Chacun est autonome ; le second suppose seulement la notion de carte locale, installée par le premier, et le troisième seulement la notion de courbure de Gauss, qu'il calcule lui-même.
- **Vous creusez** : chaque carnet sépare ce qu'il **calcule**, ce qu'il **lit** (l'énoncé amont, mot à mot) et ce qu'il **cite** (le manuel, avec sa page).
- **Vous vérifiez** : le [témoin](#le-témoin-lean) dit ce qui a été compilé, sur quelle machine, et ce qui ne l'a **pas** été.

## Parcours principal

| # | Carnet | Ce qu'on y apprend | Public |
|---|---|---|---|
| 01 | [Cohomologie de de Rham — une forme fermée qui n'est pas exacte](GEODIFF-01-Cohomologie-DeRham-Lean-Python.ipynb) | La forme d'angle $\omega = \frac{x\,\mathrm{d}y - y\,\mathrm{d}x}{x^2+y^2}$ sur le plan privé de l'origine : fermée, exacte sur le plan fendu, **pas** exacte sur le plan épointé — l'intégrale le long d'un lacet vaut $2\pi$ fois le nombre de tours, mesuré par deux routes indépendantes. Puis l'énoncé amont lu mot à mot : `isClosed`, `isExact`, `exact_closed`, le lemme de Poincaré local, le lemme global sous l'hypothèse de connexité simple, et le complexe de de Rham avec son image réciproque | Licence avancée / Master : intégration, formes différentielles, topologie algébrique. Outil : Python standard, aucune dépendance |
| 02 | [Lemme de Morse — la forme quadratique lue au point critique](GEODIFF-02-Lemme-De-Morse-Lean-Python.ipynb) | La hauteur sur un tore debout : quatre points critiques, tous non dégénérés, d'indices $2$, $1$, $0$, $1$ ; le polynôme de Morse et la relation $n_0 - n_1 + n_2 = 0$. Puis une carte **écrite** sur la sphère où la hauteur est exactement $1 - r^2/2$, à comparer avec la carte du graphique. Puis l'énoncé amont lu mot à mot : `exists_quadratic_chart_of_isLocalMin`, `exists_quadratic_chart_of_isLocalMax`, `morse_lemma`, et l'indice par la signature négative de la hessienne | Licence avancée / Master : matrices symétriques, valeurs propres, coordonnées locales. Outil : Python standard, aucune dépendance |
| 03 | [Théorème de Bonnet-Myers — une borne de diamètre, lue dans l'amont Lean](GEODIFF-03-Bonnet-Myers-Lean-Python.ipynb) | La sphère de rayon $r$, où la borne $\pi/\sqrt{K_{\min}} = \pi r$ est **atteinte** par le diamètre mesuré ; l'ellipsoïde aplati $(2, 2, 1)$, où la courbure de Gauss varie — minimale aux pôles, maximale à l'équateur — et où la borne $\pi/\sqrt{K_{\min}} = 4\pi$ laisse une marge mesurée. Le plus long chemin va pourtant d'un pôle à l'autre : la marge compare une borne issue du minimum uniforme de courbure à la longueur réelle du méridien entier ; le paraboloïde, où la minoration $K > 0$ échoue et où le diamètre est infini. Puis l'énoncé amont lu mot à mot : `bonnet_myers_diameter_le_of_complete_metric`, son hypothèse `RicciBoundedBelow`, et ses conditions de complétude, de type compact et de connexité | Licence avancée / Master : géométrie riemannienne, courbure de Gauss, diamètres intrinsèques. Outil : Python standard, aucune dépendance |

## Objectifs

À la fin de la sous-série, un lecteur sait :

1. distinguer une forme **fermée** d'une forme **exacte**, et dire ce qui les sépare quand on retire un point du domaine ;
2. lire un énoncé Lean de géométrie différentielle en remontant à ses hypothèses, et dire ce que l'amont prouve et ce qu'il ne prouve pas ;
3. lire l'indice d'un point critique sur la seule hessienne, et construire la carte qui rend la fonction exactement quadratique ;
4. **contrôler** un théorème : seul un contre-témoin qui échoue quand on retire une hypothèse prouve que le contrôle mord ;
5. distinguer trois statuts de texte — mesuré, cité, ouvert — et ne pas les confondre ;
6. lire une **borne** géométrique comme une garantie uniforme : dire ce qu'elle garantit, ce qu'elle laisse, et ce qui advient quand l'hypothèse qui la fonde manque.

## Approfondissements

### Carnet 01 — de Rham

- **Calculé** : la fermeture de $\omega$ par ses dérivées partielles exactes ; l'exactitude sur le plan fendu, avec la primitive $\theta = \arctan(y/x)$ et le lieu où elle saute ; l'intégrale le long des lacets, par la route exacte (somme des angles orientés) et par la quadrature, avec leur écart mesuré ; la non-exactitude sur le plan épointé.
- **Contrôlé** : une forme exacte, $\mathrm{d}(xy)$, donne $0$ sur les mêmes lacets ; le contre-témoin est le carré centré sur l'origine, où le théorème de Green ne s'applique plus.
- **Lu** : quatre fichiers amont — `Tensor/Exterior/Exact.lean`, `Tensor/Exterior/Poincare.lean`, `Tensor/Exterior/GlobalPoincare.lean`, `Tensor/Exterior/Cochain.lean` — avec leurs empreintes SHA-256 et leurs blocs d'hypothèses.
- **Cité** : Reyer Sjamaar, *Manifolds and Differential Forms* (Cornell, révision de 2017), notamment p. 23 (toute 1-forme fermée sur $\mathbb{R}^n$ est exacte), p. 40 (naturalité de l'image réciproque), p. 52 (exactitude par le critère des lacets), p. 131 (lemme de Poincaré, 1-formes fermées sur une variété simplement connexe).

### Carnet 02 — Morse

- **Calculé** : la hessienne de la hauteur du tore en ses quatre points critiques, lue en indices ; le polynôme de Morse $t^2 + 2t + 1$ ; la carte explicite de la sphère, vérifiée sur trois propriétés (la sphère, l'application linéaire tangente, l'inversibilité) ; le rapport en $r^4$ par lequel la carte du graphique s'écarte de l'égalité exacte.
- **Contrôlé** : le point dégénéré. En $0$, $x^4$ est un minimum dont la hessienne est nulle ; le seul changement de variable qui rende $x^4 = y^2/2$ a un taux d'accroissement qui diverge comme $h^{-1/2}$, là où celui de $x^2 + x^3$ converge vers $1/\sqrt{2}$. **Le contrôle échoue quand on retire l'hypothèse de non-dégénérescence.**
- **Lu** : trois fichiers amont — `Topology/Morse/ExtremumChart.lean`, `Topology/Morse/ExtremumIndex.lean`, `Topology/Morse/NormalForm/Manifold.lean` — avec leurs empreintes et leurs énoncés.
- **Cité** : Liviu I. Nicolaescu, *An Invitation to Morse Theory* (seconde édition, manuscrit de l'auteur), p. 6 (définition de l'indice, exemple de la sphère), p. 10 (théorème de Morse), p. 14 (corollaire, forme normale dans des coordonnées adaptées).

### Carnet 03 — Bonnet-Myers

- **Calculé** : la courbure de Gauss par les formes fondamentales (différences finies centrées) sur la sphère, l'ellipsoïde aplati et le paraboloïde ; le diamètre intrinsèque par un maillage de surface de révolution et l'algorithme de Dijkstra, à trois résolutions, avec l'écart mesuré à la borne sur la sphère ($+0{,}1175$, $+0{,}0593$, $+0{,}0298$ — l'écart se divise par deux à chaque raffinement) ; la demi-longueur du méridien de l'ellipsoïde, calculée indépendamment par intégration de l'ellipse de demi-axes $2$ et $1$.
- **Contrôlé** : le paraboloïde. La courbure y est strictement positive mais tend vers 0 : aucun $K > 0$ ne convient comme minorant sur toute la surface, et le diamètre est infini — la distance du sommet à un point de rayon $R$ vaut au moins $R^2/2$, par la variation de hauteur. **Le contrôle échoue quand on retire l'hypothèse de minoration.**
- **Lu** : deux fichiers amont — `Geometry/Comparison/BonnetMyers/Diameter.lean` et `Geometry/Comparison/BonnetMyers/RicciBound.lean` — avec leurs empreintes SHA-256, leurs blocs d'hypothèses et la définition de `RicciBoundedBelow`.
- **Cité** : le journal du Pli 1, [`docs/lean/origami-pli1-mesures.md`](../../../../docs/lean/origami-pli1-mesures.md) — le `#print axioms` du théorème, daté du 2026-10-08 et attribué à `myia-po-2025`, avec son compteur de build et ses trois relevés indépendants.

### Ce que les carnets ne font pas

Ils ne compilent rien : ils **lisent** un relevé et en recalculent la cohérence. Ils ne prouvent pas la relation de Morse ni les inégalités de Morse — ils les constatent sur un exemple ; de même, ils ne prouvent pas le théorème de Bonnet-Myers, ils en mesurent les conséquences sur trois surfaces. Ils n'extraient pas la carte construite par la preuve amont : les cartes qu'ils écrivent sont les leurs. Ils ne construisent rien de la fermeture de la conjecture de Poincaré, jamais construite ici : le carnet 01 en mesure seulement l'étendue, depuis le graphe d'imports du clone.

## Le témoin Lean

[`temoin-pli3.json`](temoin-pli3.json) porte la mesure, prise le 2026-12-30 sur la machine `myia-po-2025` (WSL, `lake 5.0.0-src+819816b`, toolchain `leanprover/lean4:v4.33.1`) :

| Mesure | Valeur |
|---|---|
| Builds | deux, `systemd-run` bornés (24 Go de mémoire, 8 Go d'échange, 6 fils ; le second borné dans le temps, le premier **sans** borne de temps) |
| Code retour | 0 pour les deux |
| Modules amont élaborés | tous frais au premier build, quelques modules de plus au second — le compte exact est tenu par le témoin |
| `#print axioms` | 8 déclarations, toutes en `[propext, Classical.choice, Quot.sound]` — aucun `sorryAx` |
| Fermeture de Poincaré | **jamais construite** — la clôture de sa tête couvre la grande majorité du paquet amont (part mesurée par le carnet 01) ; aucun module de la famille `ThreeManifold`, `RicciFlow`, `Surgery` ou `Perelman` dans la clôture des cibles |

Le carnet 01 recalcule les clôtures d'imports depuis le graphe du clone et les compare à la liste des `.olean` produits par Lake : deux voies indépendantes, le même ensemble. C'est cette vérification — et non la lecture du relevé — qui fonde le témoin.

Le carnet 03 a son propre témoin, [`temoin-pli3-bonnet-myers.json`](temoin-pli3-bonnet-myers.json). Celui-ci ne porte pas une compilation nouvelle : il porte la **reprise** du relevé du Pli 1 — l'empreinte SHA-256 du fichier amont lu, la date et la machine de la mesure d'origine, la liste des axiomes et l'absence de `sorryAx` — et il **distingue** ce qui a été mesuré ailleurs de ce qui a été recalculé ici. Le carnet 03 recalcule l'empreinte du fichier amont et la compare à celle du témoin : c'est cette comparaison, et non la reprise du relevé, qui fonde le témoin. Aucun `lake build` n'est lancé sur la machine qui exécute ce carnet.

## Exercices

Les trois exercices de chaque carnet s'exécutent sans erreur tant qu'ils ne sont pas complétés : ils affichent alors ce qui manque au lieu d'échouer.

- Carnet 01 — l'indice de lacet ; les dérivées analytiques exactes de la forme d'angle ; le théorème de Green sur un polygone, et le point où son hypothèse échoue.
- Carnet 02 — l'indice d'une hessienne $2 \times 2$ ; la recherche numérique des points critiques par grille puis Newton ; la carte de Morse de la sphère, écrite et vérifiée.
- Carnet 03 — la borne de Bonnet-Myers d'un ellipsoïde quelconque ; le contrôle négatif du paraboloïde, à formuler ; l'estimation d'un diamètre intrinsèque et son erreur.

## Ressources

- L'amont : [`qinz1yang/differential-geometry`](https://github.com/qinz1yang/differential-geometry), tag `v0.1.3`, commit `7a48598d35109aa99d1cc678e2724c213cdf4ff3`, licence Apache-2.0 — dépendance épinglée, aucune source recopiée.
- Reyer Sjamaar, *Manifolds and Differential Forms*, notes de cours, Cornell University, révision de 2017, vi + 165 p. Copie archivée, lue aux pages citées : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Symbolic\Topology, Knots and Algebraic Geometry\2017 - Sjamaar - Manifolds and Differential Forms (Cornell, revised edition 2017, notes de cours, vi+165 p., copie auteur).pdf`.
- Liviu I. Nicolaescu, *An Invitation to Morse Theory*, manuscrit de la seconde édition, page auteur, Notre Dame (PDF du 6 mai 2016), 291 p. Copie archivée, lue aux pages citées : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Symbolic\Topology, Knots and Algebraic Geometry\2016 - Nicolaescu - An Invitation to Morse Theory (manuscrit de la seconde edition, page auteur Notre Dame, PDF du 6 mai 2016 selon ses metadonnees, 291 p.).pdf`.

## Liens avec les autres séries

- La série [Lean](../../../SymbolicAI/Lean/README.md) porte le lac et les carnets « outil » ; cette sous-série porte les carnets « sujet ».
- Le carnet `Lean-42` du Pli 2 lit la conjecture de Poincaré ; les trois carnets d'ici lisent les pièces **qui se compilent sans elle** — et disent explicitement que la fermeture n'est pas construite.
- La série [Analyse](../Analyse/README.md) et [Geometry](../Geometry/README.md) abordent d'autres faces de l'analyse et de la géométrie.
