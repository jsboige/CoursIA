# Origami — Pli 3 : ouvrir la sous-série de géométrie différentielle (note de conception)

> **Statut** — note de conception du Pli 3 de l'EPIC [#18205](https://github.com/jsboige/CoursIA/issues/18205), rédigée le 2026-12-30 (UTC) pour l'issue [#35947](https://github.com/jsboige/CoursIA/issues/35947). Amont : [`qinz1yang/differential-geometry`](https://github.com/qinz1yang/differential-geometry), tag `v0.1.3`, commit `7a48598d35109aa99d1cc678e2724c213cdf4ff3`, licence Apache-2.0, toolchain `leanprover/lean4:v4.33.1`.
>
> **Ce que cette note n'est pas** : elle ne recopie aucune source de l'amont, ne rouvre pas le lac `differential_lean` (déjà sur `main`, non modifié ici) et ne construit jamais la fermeture de Poincaré.

## 1. Périmètre

Le Pli 1 a livré le lac d'enveloppe et ses mesures ([origami-pli1-mesures.md](origami-pli1-mesures.md)) ; le Pli 2 a livré le carnet `Lean-42` sur la conjecture de Poincaré ([origami-pli2-note-conception.md](origami-pli2-note-conception.md)). Le Pli 3 ouvre la lecture des autres pièces de l'amont, celles qui se compilent sans la fermeture de Poincaré. Cette première tranche porte **deux carnets** :

| Ordre | Matière | Module d'entrée | Fermeture d'imports |
| --- | --- | --- | --- |
| 1 | Cohomologie de de Rham | `DifferentialGeometry.Tensor.Exterior.Cochain` | clôture du complexe de cochaînes, disjointe de celle du carnet 2 |
| 2 | Lemme de Morse | `DifferentialGeometry.Topology.Morse.ExtremumChart` | clôture du lemme de Morse, disjointe de celle du carnet 1 |

Les deux fermetures sont disjointes, et leur taille n'est pas figée ici : le carnet 1 la recalcule depuis le graphe d'imports du clone et la recoupe avec la liste des modules construits que porte le témoin [`temoin-pli3.json`](../../MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/GeometrieDifferentielle/temoin-pli3.json).

Les marches suivantes (Bonnet–Myers, principe du maximum, monotonie de Perelman) ne sont pas ouvertes ici ; leur état mesuré est porté en commentaire de l'issue.

## 2. Destination proposée

**Dossier** : `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/GeometrieDifferentielle/`

**Préfixe de la sous-série** : `GEODIFF-`.

Trois destinations ont été écartées, pour des raisons lues dans le dépôt et non par préférence :

| Candidate | Pourquoi elle est écartée |
| --- | --- |
| `SymbolicAI/Lean/` | Le délestage en deux voies ([#29533](https://github.com/jsboige/CoursIA/issues/29533), tableau `LEAN_REALLOCATION.md`) classe les carnets « sujet » hors de cette racine, qui ne garde que les carnets « outil ». Ces deux carnets parlent de mathématiques. |
| `Mathematiques/Geometry/` | Cette série traduit la géométrie **élémentaire** en algèbre (Gröbner, méthode de Wu, DD + AR) ; son programme est gradué de 00 à 05 autour d'un fil rouge unique. La cohomologie et le lemme de Morse n'y ont pas de marche. |
| `Mathematiques/Riemann200/` | Série hommage : chaque carnet rattache un résultat à Riemann. Le lemme de Morse ne s'y rattache pas. |

Une sous-série neuve est donc ouverte, comme `Nombres` l'a été ([#31296](https://github.com/jsboige/CoursIA/issues/31296)). **Le lac ne bouge pas** : il reste `MyIA.AI.Notebooks/SymbolicAI/Lean/differential_lean/`, où l'issue le laisse.

## 3. Noms proposés

| Fichier | Rôle |
| --- | --- |
| `GEODIFF-01-Cohomologie-DeRham-Lean-Python.ipynb` | forme fermée non exacte sur le plan épointé, lue contre `deRhamCohomology` et `pullbackCohomologyMap` |
| `GEODIFF-02-Lemme-De-Morse-Lean-Python.ipynb` | point critique non dégénéré, lu contre `exists_quadratic_chart_of_isLocalMin` et `morse_lemma` |
| `temoin-pli3.json` | le relevé mesuré du `lake build` et de `#print axioms`, lu par les deux carnets |
| `README.md` | le parcours de la sous-série |

Les deux carnets sont en Python : l'exemple et son contrôle sont numériques, et le témoin Lean est **lu** par le carnet, jamais produit par lui.

## 4. Exemple choisi pour chaque carnet

### Carnet 1 — cohomologie de de Rham

**L'exemple** : la forme $\omega = \dfrac{x\,\mathrm{d}y - y\,\mathrm{d}x}{x^2+y^2}$ sur le plan privé de l'origine. Le carnet montre numériquement qu'elle est fermée, que son intégrale le long du cercle unité vaut $2\pi$, et que la valeur ne change pas quand on déforme le lacet sans traverser l'origine.

**Le contrôle négatif** : une forme exacte, $\mathrm{d}(xy)$, intégrée le long du même cercle, donne $0$. Le contrôle qui doit échouer : retirer l'hypothèse « le domaine ne contient pas l'origine » — sur un lacet qui entoure l'origine, $\omega$ n'a plus de primitive, et le théorème « fermée donc exacte » (Poincaré) ne s'applique plus.

**Ce que l'amont dit** : le complexe de de Rham, sa cohomologie comme homologie de ce complexe, et la fonctorialité de l'image réciproque (`pullbackCohomologyMap_id`, `pullbackCohomologyMap_comp`). **Ce qu'il ne dit pas** : que $H^1$ du plan épointé est $\mathbb{R}$, que $\omega$ est fermée, que son intégrale vaut $2\pi$. Ces trois faits sont **calculés** par le carnet, qui dit lesquels sont mesurés et lesquels sont cités.

### Carnet 2 — lemme de Morse

**L'exemple** : deux surfaces, lues dans cet ordre. D'abord le **tore debout** (rayon principal 2, rayon du tube 1), dont la hauteur $f(\theta, \varphi) = (2 + \cos\varphi)\cos\theta$ possède quatre points critiques : le carnet lit la hessienne en chacun, montre qu'elle est non dégénérée partout, et en déduit les indices $2$, $1$, $0$, $1$ — donc le polynôme de Morse $t^2 + 2t + 1$ et la relation $n_0 - n_1 + n_2 = 0$, la caractéristique d'Euler du tore. Ensuite la **sphère** $S^2$, pour la carte : le carnet y construit une carte explicite $\Phi(y) = \big(y_1\sqrt{1-r^2/4},\ y_2\sqrt{1-r^2/4},\ 1 - r^2/2\big)$ et vérifie qu'elle atterrit sur la sphère, que la hauteur y vaut $1 - r^2/2$ **exactement**, que son application linéaire tangente en $0$ est l'identité, et que la carte du graphique, elle, laisse un écart en $r^4$.

**Le contrôle négatif** : $g(x) = x^4$ en $0$ est un minimum local, mais sa hessienne y est nulle — le point est dégénéré, et l'énoncé amont ne s'y applique pas. Le carnet mesure l'écart : le seul changement de variable qui rende $x^4$ égal à $y^2/2$ est $\varphi(y) = 2^{-1/4}\sqrt{y}$, dont le taux d'accroissement en $0$ diverge comme $h^{-1/2}$, là où celui de $x^2 + x^3$ converge vers $1/\sqrt{2}$.

**Ce que l'amont dit** : `exists_quadratic_chart_of_isLocalMin` donne une carte où $f = f(p) + \lVert y\rVert^2/2$ exactement, sur une boule ; `morse_lemma` donne la forme normale à signes ; `ExtremumIndex` relie l'indice aux deux extrêmes et prouve son indépendance par rapport à la carte. **Ce que l'amont ne dit pas dans ces modules** : rien sur les anses, ni sur les inégalités de Morse.

## 5. Le témoin mesuré

Relevé du 2026-12-30, machine `myia-po-2025`, WSL, deux unités `systemd-run` bornées (`MemoryMax` 24 Go, `MemorySwapMax` 8 Go, 6 fils ; le second build a en outre une borne de temps, le premier n'avait **aucune** borne de temps) :

| Mesure | Valeur |
| --- | --- |
| Commande | `lake build Pli3Visit` (bibliothèque témoin qui importe les deux cibles) |
| Code retour | 0 |
| Début / fin (UTC) | `2026-12-30T21:48:21Z` / `2026-12-30T21:51:53Z` |
| Modules amont élaborés | tous frais : les deux fermetures sont disjointes — le compte exact est tenu par le témoin |
| Lake / toolchain | `5.0.0-src+819816b` / `leanprover/lean4:v4.33.1` |
| `#print axioms` (8 déclarations) | `[propext, Classical.choice, Quot.sound]` — ni `sorryAx`, ni `native_decide` |

Un second build, `Pli3VisitPoincare`, a été ajouté le même jour pour couvrir les lemmes de Poincaré lus par le carnet 1 : code retour 0, `2026-12-30T22:34:24Z` / `2026-12-30T22:35:15Z` ; il n'élabore qu'une poignée de modules, en plus de ceux du premier build — le compte exact et le détail sont dans le témoin. Le message final de Lake mentionne un compteur de « jobs » qui change d'un build à l'autre : ce compteur est cumulatif pour tout le lac et ne compte pas les modules — le nombre de modules se lit dans les fichiers `.olean` et dans les lignes « Built ».

## 6. Ce que les carnets devront prouver

Les carnets lisent `temoin-pli3.json` et vérifient trois choses : le code retour, l'absence d'axiome interdit, et l'identité des fichiers amont, par leurs empreintes (le commit amont est affiché pour être recopié, non comparé). Quand le clone de l'amont est présent sur la machine (`.lake/packages/DifferentialGeometry`), ils recalculent l'empreinte SHA-256 des **sept** fichiers amont qu'ils lisent (quatre pour le carnet 1, trois pour le carnet 2) et la comparent à celle du témoin ; ils relisent ensuite les énoncés et les blocs d'hypothèses dans les fichiers eux-mêmes. Le carnet 1 recalcule en outre les clôtures d'imports depuis le graphe du clone et les compare à la liste des `.olean` produits par Lake. Quand le clone est absent, ils disent qu'ils ne peuvent pas, et la cellule s'exécute quand même.

## 7. Ordre des marches — et la suite

Un lecteur lit le carnet 1 puis le carnet 2 : chacun est autonome, et le second suppose seulement la notion de carte locale, installée par le premier.

## 8. Voir aussi

- [origami-reconnaissance.md](origami-reconnaissance.md) — Pli 1, reconnaissance préalable.
- [origami-pli1-mesures.md](origami-pli1-mesures.md) — Pli 1, journal du build hors CI de l'enveloppe `differential_lean`.
- [origami-pli2-note-conception.md](origami-pli2-note-conception.md) — Pli 2, note de conception du carnet `Lean-42`.
