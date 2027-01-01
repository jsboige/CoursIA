# Série Geometry — la preuve automatique en géométrie, de la figure à la preuve

La série **Geometry** applique le raisonnement symbolique aux théorèmes de géométrie élémentaire : elle ouvre la question — centrale pour l'IA — de **démontrer automatiquement** un énoncé géométrique, et de savoir *exactement* ce que la démonstration garantit. Là où SMT/Z3 **décide** sous contraintes et Lean **vérifie** des preuves formelles, cette série **traduit la géométrie en algèbre** (hypothèses et conclusion deviennent des polynômes) puis fait parler cette algèbre : test probabiliste, bases de Gröbner, méthode de Wu, et enfin pont vers la preuve formelle.

Le programme est **gradué** : chaque notebook principal ne suppose que ce qui le précède, un même théorème fil rouge (le milieu de l'hypoténuse équidistant des trois sommets) est traversé par les méthodes successives, et les résultats de recherche restent dans les accrétions `b` — le chemin principal se lit sans ouvrir de lettre. Cadre complet : Epic #17544.

**Escalier depuis la série principale** : [Lean-38 — Capstone Geometry](Lean-38-Capstone-Geometry-Lean-Python.ipynb) présente la sous-série et en monte une première marche complète — de la figure numérique jusqu'à la preuve formelle du fil rouge dans le lac companion [`geometry_lean`](geometry_lean/) ; jumeau C# : [Lean-38 — Capstone Geometry](Lean-38-Capstone-Geometry-Lean-CSharp.ipynb) · [jumeau Rust](Lean-38-Capstone-Geometry-Lean-Rust.ipynb).

## Le programme

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 00 | [Lean-38 — L'escalier d'entrée](Lean-38-Capstone-Geometry-Lean-Python.ipynb) · [jumeau C#](Lean-38-Capstone-Geometry-Lean-CSharp.ipynb) | De la figure au noyau : la montée Python ⟹ Lean relie les méthodes de la série jusqu'à la preuve formelle du fil rouge dans le lac companion. C'est le carnet de la série parente, livré. | Découverte | — |
| 01 | [Geometry-01-From-Figure-To-Equation-Python.ipynb](Geometry-01-From-Figure-To-Equation-Python.ipynb) | Coordonnées, hypothèses et conclusion en polynômes ; vérification numérique sur des figures aléatoires, ses limites comme preuve, Schwartz–Zippel et la preuve probabiliste. Livré. | Découverte | — |
| 02 | [Geometry-02-From-Equation-To-Proof-Python.ipynb](Geometry-02-From-Equation-To-Proof-Python.ipynb) | Idéal engendré par les hypothèses, appartenance, bases de Gröbner (`sympy.groebner`) et conditions de non-dégénérescence. Livré (#17588). | Licence | [02b](#autour-de-02) |
| 03 | [Geometry-03-Wu-Method-Python.ipynb](Geometry-03-Wu-Method-Python.ipynb) · [jumeau C# BCL-only](Geometry-03-Wu-Method-CSharp.ipynb) | Pseudo-division, ensemble caractéristique (basic-set de Chou), test de Wu, non-dégénérescences auto-générées ; vérification croisée Gröbner (Rabinowitsch), fil rouge (milieu de l'hypoténuse), Ceva et témoin négatif (un énoncé faux rejeté). Le jumeau C# réimplémente ces calculs avec rationnels exacts et polynômes creux BCL, puis exécute les mêmes assertions géométriques. Python livré (#17511) ; jumeau C# ajouté par #30817. | Licence | [03b](#autour-de-03) |
| 04 | [Geometry-04-DD-AR-Python.ipynb](Geometry-04-DD-AR-Python.ipynb) · [jumeau C#](Geometry-04-DD-AR-CSharp.ipynb) | Base de déduction à règles (DD) et raisonnement algébrique (AR), moitié symbolique d'AlphaGeometry : fermeture à point fixe, trace de preuve lisible, limite combinatoire sans construction et AR (`sympy.groebner`) en oracle ; fil rouge et témoin négatif réfuté deux fois. Livré. | Licence | [04b](#autour-de-04) |
| 05 | [Geometry-05-Pont-Formel-Python.ipynb](Geometry-05-Pont-Formel-Python.ipynb) · [jumeau C# (.NET Interactive)](Geometry-05-Pont-Formel-CSharp.ipynb) · [jumeau Rust](Geometry-05-Pont-Formel-Rust.ipynb) | Le fil rouge est énoncé et **prouvé au noyau** dans le lac companion [`geometry_lean`](geometry_lean/), puis confronté au même théorème décidé par Gröbner : reste nul et certificat de cofacteurs d'un côté, terme de preuve de l'autre, et ce que chacun garantit. Livré. | Recherche | — |

## Comment lire ce README

- Vous découvrez la preuve automatique en géométrie : suivez le parcours principal dans l'ordre.
- Vous voulez approfondir une méthode : ouvrez l'accrétion indiquée sous le numéro correspondant.
- Vous creusez les pistes de recherche : consultez l'accrétion autour de 04, puis le pont formel du parcours principal ; l'accrétion autour de 05 ouvre la série vers la géométrie convexe, et les références sont dans « Pourquoi une série de plus ».

Cette navigation par niveaux suit le principe des séries à plusieurs vitesses décrit dans [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Approfondissements

### Autour de 02

[Geometry-02b-Saturation-Nullstellensatz-Python.ipynb](Geometry-02b-Saturation-Nullstellensatz-Python.ipynb) nomme l'astuce de Ritt–Rabinowitsch : saturation $I : g^\infty$ calculée comme idéal du plan par élimination (générateurs exhibés, chaîne $I{:}g^n$ stabilisée), Nullstellensatz faible→fort dérivé avec cofacteurs vérifiés, témoin négatif **non dégénéré** trouvé par l'organe Z3 de la série. Accrétion de 02, public Licence, livrée (#24400).

L'organe Z3 de la série est le module [`real_geometry_bridge.py`](real_geometry_bridge.py). Il interroge le solveur sur les hypothèses jointes à la négation de la conclusion, puis rend l'une des trois réponses — `valid` (aucun contre-exemple réel), `invalid` (contre-exemple réel, avec son témoin), `unknown` (le solveur ne conclut pas, et alors aucun point n'est fabriqué). Pour un témoin rationnel, le champ `exact` du verdict dit si le substitut est exact ; `verify_witness` rejoue alors la substitution indépendamment du solveur. Une coordonnée irrationnelle arrive en encadrement rationnel à `30` chiffres, et le validateur rejette cette approximation : elle laisse un résidu là où l'égalité exige zéro.

### Autour de 03

[Geometry-03b-Ritt-Decomposition-Python.ipynb](Geometry-03b-Ritt-Decomposition-Python.ipynb) prolonge la méthode par le théorème du papillon : la conclusion est un quotient, scission de Ritt, bord dégénéré où l'énoncé est **muet** et non faux, contrôle sur 400 figures. Accrétion de 03, public Licence, livrée (#17511). [Version C#](Geometry-03b-Ritt-Decomposition-CSharp.ipynb) : pont Python.NET vers SymPy. Accrétion C# « from scratch », réécrite sans bibliothèque : [Geometry-03b-Ritt-Decomposition-From-Scratch-CSharp.ipynb](Geometry-03b-Ritt-Decomposition-From-Scratch-CSharp.ipynb).

### Autour de 04

[Geometry-04b-IMO-AG-30-Python.ipynb](Geometry-04b-IMO-AG-30-Python.ipynb) · [jumeau C# BCL-only](Geometry-04b-IMO-AG-30-CSharp.ipynb) confronte DD + AR au benchmark IMO-AG-30 (Sinha et al. 2024), puis prouve en entier **IMO 2008 P1 — un des deux problèmes que seul Wu résout** (six points, cercle centré au circoncentre, 0,3 s). Il réduit le littéral `CYCLIC` du benchmark par la même chaîne, mesure la frontière du langage DD, rejette trois fois un énoncé faux et démontre le proposeur neuronal à échelle de jouet. Accrétion de 04, public Recherche, livrée.

### Autour de 05

[Geometry-05b-Largeur-Moyenne-Python.ipynb](Geometry-05b-Largeur-Moyenne-Python.ipynb) ouvre la série vers la **géométrie convexe** : dans le preprint *Euclidean geometry in the asymptotic spectrum of tensors*, le prix d'un bit partagé par des sites est la **largeur moyenne** de leur enveloppe convexe. Le carnet construit cette longueur par trois routes indépendantes — périmètre exact en radicaux, quadrature sur les directions, échantillonnage gaussien —, mesure leur accord, et montre que la somme directe ne se lit pas comme l'enveloppe de l'union. Il est le pendant géométrique du carnet jumeau [Complexity-03n](../../Informatique/Complexity/Complexity-03n-PrixEuclidiens-Tenseurs-Python.ipynb), qui en mesure le côté spectral, et les deux se renvoient l'un à l'autre. Accrétion de 05, public Licence.

Les notebooks 01, 02 et 03 forment la **première volée** : ils se lisent dans l'ordre — le premier état public de la série est déjà une progression complète.

## Le fil rouge

Le **théorème du milieu de l'hypoténuse** traverse 01, 02 et 03 :

- en 01, on le **vérifie numériquement** sur 10 000 figures, et on mesure ce que cette vérification prouve (preuve probabiliste Schwartz–Zippel) et ne prouve pas ;
- en 02, on le **démontre** : la conclusion appartient à l'idéal des hypothèses, décidée exactement par Gröbner ;
- en 03, on le **redémontre** par la méthode de Wu, avec les conditions de non-dégénérescence explicites ;
- en 02b, l'astuce qui sauve le théorème est **nommée** : l'appartenance du 02 et le test radical du 03 deviennent deux lectures de la saturation $I : g^\infty$, calculée pour de bon comme un idéal du plan — et le Nullstellensatz dit ce que le contrat garantit ;
- en 04, on le regarde par **DD + AR** : la fermeture de règles démontre le combinatoire, s'arrête devant le métrique — et l'algèbre prouve le reste, avec un énoncé faux réfuté deux fois ;
- dans le lac companion [`geometry_lean`](geometry_lean/), il est **prouvé formellement** en Lean/Mathlib — la position 05 du programme ouvre le pont entre « prouvé par Gröbner » et « prouvé au noyau » ;
- en 05, une **fausse parente** est **réfutée** : le carnet énonce l'égalité $MA^2 = MB^2/4$, en tire le reste $\frac{3}{4}(x_M^2 + y_M^2)$, qui ne s'annule sur les réels qu'au point dégénéré $M = B$ ; sur le triangle `3-4-5`, le rayon vaut `5/2` et l'écart `75/16`.

Sept regards sur le même objet — on compare des *méthodes*, pas des exemples.

## Un exemple à la main

Sur une feuille quadrillée, placez $A$ à l'origine, $B$ six carreaux à droite et $C$ huit carreaux plus haut. Le milieu $M$ de $BC$ se trouve à cinq carreaux de distance de chacun des trois sommets : $MA = MB = MC = 5$. Déplacez $C$ d'un carreau vers la droite et replacez le milieu : $MB$ et $MC$ restent égales, $MA$ s'allonge, et l'écart entre les carrés des distances vaut exactement six.

Ce petit entier sert à reconnaître l'hypothèse dont la preuve a besoin. Écrivez $M = (B+C)/2$ : l'égalité $MB = MC$ est acquise quelle que soit la position de $A$, et le rayon qui manque s'obtient en développant les deux carrés avant de donner des valeurs aux coordonnées. Les termes qui restent se reconnaissent à vue :

$$MA^2 - MB^2 = (B - A)\cdot(C - A).$$

Le membre de gauche mesure l'écart que la conclusion veut annuler ; celui de droite est le produit scalaire qui exprime l'orthogonalité. Sur le quadrillage, le déplacement de $C$ donne bien $6\times 1 + 0\times 8 = 6$ ; l'identité, elle, vaut pour tous les points, et c'est l'angle droit qui fait conclure que l'écart vaut zéro. C'est le calcul que le carnet 02 exécute par Gröbner, et que le carnet 05 retrouve au noyau sous une autre forme.

## Prérequis et coût

- **Environnement** : Python 3.10+, `sympy` + `numpy` + `matplotlib` (déjà présents dans le venv projet), kernel `python3`. Aucune API payante, aucun GPU, aucun réseau.
- **Décision réelle et tests** : `z3-solver`, qui porte l'organe `real_geometry_bridge.py`, et `pytest` ne figurent pas dans le `requirements.txt` de la sous-série ; ils s'installent à part.
- **00** (escalier [Lean-38](Lean-38-Capstone-Geometry-Lean-Python.ipynb), série parente) : ~15 s de bout en bout (numpy + sympy exact + lecture du lac), aucune dépendance réseau — reproductibilité HIGH, sorties committées.
- **01** : ~5 s de bout en bout (10 000 tirages vectorisés), générateur semé — reproductibilité HIGH.
- **02b** : ~3 s de bout en bout (élimination 7 variables pour l'idéal saturé, Nullstellensatz à cofacteurs, deux appels Z3 via l'organe `real_geometry_bridge`) — reproductibilité HIGH ; détail coût : bloc `metadata.cost` du notebook.
- **03** : ~3 s de bout en bout (chaînes caractéristiques déterministes, tie-break par expression) — reproductibilité HIGH, sorties committées sur `main`. Détail coût : bloc `metadata.cost` du notebook.
- **03b** : ~4 s de bout en bout (sympy exact + 400 figures évaluées, graine fixe) — reproductibilité HIGH ; détail coût : bloc `metadata.cost` du notebook.
- **04** : ~3 s de bout en bout (fermeture DD déterministe + une base de Gröbner à 5 inconnues) — reproductibilité HIGH, sorties committées.
- **04b** : ~15 s de bout en bout (chaîne Wu 0,08 s, preuve six points 0,31 s, déterminant P1B 2,39 s, proposeur jouet numpy semé) — reproductibilité HIGH, sorties committées ; détail coût : bloc `metadata.cost` du notebook.
- **05** : ~6 s de bout en bout (deux bases de Gröbner à 6 inconnues, plus la lecture du lac) — reproductibilité HIGH, sorties committées. **Aucun `lake build`** : le carnet lit le module Lean comme un **texte** (énoncés, tactiques, comptage des axiomes interdits), il ne le compile pas — c'est ce qui le rend exécutable sur CPU en quelques secondes, et c'est aussi la limite de ce qu'il établit.
- **05b** : ~10 s de bout en bout (enveloppe convexe et fonction de support en arithmétique rationnelle exacte, périmètre `sympy`, quadrature et échantillonnage gaussien semés, lecture d'un fichier Lean comme texte) — reproductibilité HIGH ; détail coût : bloc `metadata.cost` du notebook.
- **Publics** : Découverte (01) suppose la géométrie du lycée ; Licence (02–04, 05b) suppose 01 et une première familiarité avec l'algèbre linéaire ; Recherche (04b, 05) suppose la série ou une maturité en vérification formelle.

### Vérifier par soi-même

Le module de décision réelle se teste depuis ce dossier :

```bash
python -m pytest -q tests/test_real_geometry_bridge.py
```

Les carnets Lean-38 et 05 lisent le module Lean comme un **texte** ; pour vérifier les preuves avec le noyau, il faut le lac companion, avec Elan et la [version de Lean du projet](geometry_lean/lean-toolchain) (`v4.33.0`). Le premier téléchargement du cache Mathlib demande du réseau et de l'espace disque :

```bash
cd geometry_lean
lake exe cache get
lake build
```

## Pourquoi une série de plus

Les systèmes de preuve géométriques automatisés connaissent un regain avec les LLM géométriques : l'étude *Wu's Method can Boost Symbolic AI to Rival Silver Medalists...* (Sinha et al., 2024, arXiv:2404.06405 — PDF archivé dans le gisement commun) montre qu'une méthode symbolique **classique** de 1977 résout encore des problèmes IMO que les moteurs neuronaux seuls ne résolvent pas. Comprendre Gröbner et Wu, c'est comprendre où le symbolique reste indispensable face au neuronal — et le notebook 05 posera la question de ce que ces preuves *garantissent* formellement. Ces résultats vivent dans les accrétions `b` (03b, 04b) : le chemin principal reste un cours progressif.

Les preuves du lac companion se lisent par module : [MidpointHypotenuse.lean](geometry_lean/Geometry/MidpointHypotenuse.lean) pour l'équidistance et le rayon, [GroebnerBridge.lean](geometry_lean/Geometry/GroebnerBridge.lean) pour l'appartenance à l'idéal du fil rouge et son identité de Ritt, [WuMethod.lean](geometry_lean/Geometry/WuMethod.lean) pour les certificats de Wu et l'identité maîtresse de Ceva, [Ritt.lean](geometry_lean/Geometry/Ritt.lean) pour la décomposition de Ritt et ses bords dégénérés, [FromFigureToEquation.lean](geometry_lean/Geometry/FromFigureToEquation.lean) pour le tirage biaisé et l'instance de Schwartz–Zippel. Chaque module donne un sens mathématique aux certificats que les carnets calculent.

## Références

- Wu Wen-tsün, *On the decision problem and the mechanization of theorem proving in elementary geometry* (1978) — l'algorithme des ensembles caractéristiques.
- Shang-Ching Chou, *Mechanical Geometry Theorem Proving* (1988) — recueil des encodages classiques, repris par la basic-set du notebook 03.
- J. F. Ritt, *Differential Algebra* (1950) — théorie des ensembles caractéristiques, base de la décomposition (accrétion 03b).
- Sinha et al., *Wu's Method can Boost Symbolic AI to Rival Silver Medalists and AlphaGeometry to Outperform Gold Medalists at IMO Geometry* (2024), arXiv:2404.06405 — cité en « Pourquoi une série de plus ».
- Cadre de la série : [programme de la série](https://github.com/jsboige/CoursIA/issues/17544) et [épic de la formalisation sous Lean](https://github.com/jsboige/CoursIA/issues/18601).

Série parente : [Lean](../../../SymbolicAI/Lean/README.md) — solveur mathématique et vérification formelle (grand-parente : [SciencesCalcul](../../README.md), le cycle complet du raisonnement vérifiable).
