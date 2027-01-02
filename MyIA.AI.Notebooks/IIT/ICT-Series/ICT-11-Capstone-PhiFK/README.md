# ICT-15 — Complexité intégrée : la convergence Φ / F / K et ses obstructions

Sous-série de la [série ICT](../README.md).

## Ouverture — ce que cette sous-série enseigne

La série ICT défend une thèse : un système qui modélise son monde peut être lu par des grandeurs mesurables sur sa trajectoire. Trois d'entre elles reviennent sans cesse — l'**intégration** Φ, la **surprise** F et la **compression** K. ICT-15 part de la question la plus simple : ces trois scalaires sont-ils trois façons de dire la même chose ?

La réponse est négative, et c'est le point de départ de toute la sous-série. Les trois scalaires ne se réduisent pas l'un à l'autre. Les carnets qui suivent tirent les conséquences de ce verdict, dans trois directions :

- **Stresser le verdict.** La sensibilité mesurée est-elle stable quand on change le bruit d'implémentation ou le recalibrage du substrat ? La borne de Huang, vraie sur l'hypercube booléen, survit-elle aux trajectoires réelles de la série ?
- **Comprendre ce qui ne recolle pas.** Quand plusieurs proxys de complexité se contredisent, le *motif* de leur désaccord porte-t-il une information ? Deux instruments sont construits et éprouvés pour le lire : le méta-proxy d'obstruction et la cochaîne de Čech pondérée.
- **Tester les liens entre grandeurs.** La courbure locale d'un paysage cause-t-elle la récupérabilité d'un état ? La trajectoire de réparation est-elle une signature d'agentivité ? À chaque fois, un pont est posé, puis soumis à un contrôle capable de le casser.

Le fil de méthode est constant d'un bout à l'autre : une hypothèse est écrite **avant** l'expérience, dans un vocabulaire de verdict fermé (`CONFIRMED-NEGATIVE`, `SUBSTRATE-ARTIFACT`, `INCONCLUSIVE`, `TRIVIAL`, `NON_TRIVIAL`…). Un résultat négatif honnête compte autant qu'un résultat positif, et plusieurs carnets de cette sous-série sont de vrais négatifs.

**À qui elle s'adresse.** Un lecteur qui programme en Python, à l'aise avec les tableaux NumPy et les notions de base en probabilités. Aucun préalable en IIT n'est exigé : les trois scalaires sont définis dans le carnet d'entrée. Les prérequis exacts sont en [Installation](#installation) ; la place de la sous-série dans la marche de la série est donnée par le [README de la série](../README.md).

**Les jumeaux.** Plusieurs carnets existent en Python et en C#. Seule la version Python est liée dans les tables ; chaque carnet Python ouvre sur un lien vers son jumeau quand il existe.

## Comment lire ce README

- **Vous découvrez la sous-série** : lisez le [parcours principal](#parcours-principal) (ICT-15), puis les paliers lettrés dans l'ordre — chaque marche ajoute une question et son verdict.
- **Vous cherchez un instrument** : la table des [Approfondissements](#approfondissements) dit ce que chaque lettre construit ou met à l'épreuve.
- **Vous venez pour un résultat précis** : le pont entre courbure et récupérabilité se lit dans ICT-15f, ICT-15h et ICT-15i, dans cet ordre ; le discriminant topologique dans ICT-15j puis ICT-15l.
- **Vous cherchez le contexte scientifique** : la matrice des dissociations et le README de la série, sous [Pour aller plus loin](#pour-aller-plus-loin).

## Parcours principal

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 15 | [ICT-15-IntegratedComplexity-Python](ICT-15-IntegratedComplexity-Python.ipynb) · [C#](ICT-15-IntegratedComplexity-CSharp.ipynb) · [Rust](ICT-15-IntegratedComplexity-Rust.ipynb) | **La convergence des trois scalaires.** Φ, F et K sont mesurés sur la même graine de trois substrats (tri morphogénétique, régime bistable, opinion majoritaire), et contrastés à un contrôle commun : une permutation de la trajectoire. On y apprend à construire un contrôle qui sert aux trois mesures, à lire un verdict de convergence, et à documenter un plafond : la formule intégrale de Φ n'est pas calculée, le carnet dit ce que son proxy préserve et ce qu'il perd. | Recherche | 15b, 15g |

## Approfondissements

| # | Notebook | Ce qu'on y apprend | Public |
|---|---|---|---|
| 15b | [ICT-15b-SensitivityCanonicity-Python](ICT-15b-SensitivityCanonicity-Python.ipynb) | **La canonicité de la sensibilité.** La borne de Huang ($s \ge \sqrt{\deg}$) est transposée hors de l'hypercube booléen, sur les trajectoires de la série. On y apprend à choisir une fonction d'état et à voir pourquoi ce choix décide de la mesure. La jambe formelle du théorème vit dans le lake `sensitivity_lean`. | Recherche |
| 15c | [ICT-15c-MetaProxyObstruction-Python](ICT-15c-MetaProxyObstruction-Python.ipynb) · [C#](ICT-15c-MetaProxyObstruction-CSharp.ipynb) · [Rust](ICT-15c-MetaProxyObstruction-Rust.ipynb) | **Le méta-proxy d'obstruction.** Quand trois proxys (gap spectral, sensibilité moyenne, sensibilité maximale) ne recollent pas d'un substrat à l'autre, le vecteur de leur désaccord est-il un objet ? Le carnet construit le vecteur, le rend invariant à l'échelle, et rend le verdict `NOISE` : le motif ne tient pas. | Recherche |
| 15d | [ICT-15d-CechObstruction-Python](ICT-15d-CechObstruction-Python.ipynb) · [C#](ICT-15d-CechObstruction-CSharp.ipynb) · [Rust](ICT-15d-CechObstruction-Rust.ipynb) | **L'obstruction intra-substrat.** Chaque proxy devient une section locale sur des fenêtres contiguës, et le cocycle de Čech mesure le défaut de recollement. Le contre-exemple d'Axelrod fixe la règle : le rang spectral mesure la forme du nuage, le cocycle mesure le défaut de recollement. | Recherche |
| 15e | [ICT-15e-Bridge2-RecoverabilityAgency-Python](ICT-15e-Bridge2-RecoverabilityAgency-Python.ipynb) · [C#](ICT-15e-Bridge2-RecoverabilityAgency-CSharp.ipynb) | **La recouvrabilité comme agentivité.** Après ablation d'une zone d'un substrat Gray-Scott, la trajectoire de réparation porte-t-elle une signature temporelle qu'un processus de même moyenne et même variance ne reproduit pas ? On y apprend à construire un nul par permutation et à lire une distance de Mahalanobis contre son seuil. | Recherche |
| 15f | [ICT-15f-Bridge1bis-DecoupledFamily-Python](ICT-15f-Bridge1bis-DecoupledFamily-Python.ipynb) · [C#](ICT-15f-Bridge1bis-DecoupledFamily-CSharp.ipynb) · [Rust](ICT-15f-Bridge1bis-DecoupledFamily-Rust.ipynb) | **Le pont courbure-récupérabilité, sur une famille découplée.** Sur une famille de double-puits où courbure et largeur de bassin varient indépendamment, la courbure locale n'a aucun pouvoir prédictif propre une fois la largeur et la barrière contrôlées. On y apprend la corrélation partielle à plusieurs covariables (résidus de Frisch-Waugh-Lovell) et son nul de permutation. | Recherche |
| 15g | [ICT-15g-EmpiricalHuangExploitation-Python](ICT-15g-EmpiricalHuangExploitation-Python.ipynb) | **La borne de Huang sur les trajectoires de la série.** Même question qu'en 15b, autre protocole : un banc hérité sur quatre substrats, puis un banc de petits réseaux appris qui échoue à son critère déclaré. On y apprend à tenir un plan d'analyse déclaré et à écarter des réseaux dégénérés par une garde écrite d'avance. | Recherche |
| 15h | [ICT-15h-Bridge1bis-AsymmetricFamily-Python](ICT-15h-Bridge1bis-AsymmetricFamily-Python.ipynb) · [C#](ICT-15h-Bridge1bis-AsymmetricFamily-CSharp.ipynb) · [Rust](ICT-15h-Bridge1bis-AsymmetricFamily-Rust.ipynb) | **Le même pont, sur une famille asymétrique.** Les deux bassins ne sont plus interchangeables. Le couplage entre courbure et largeur devient structurel, et c'est la corrélation partielle, non le diagnostic de découplage, qui porte le verdict. | Recherche |
| 15i | [ICT-15i-Bridge1bis-2DLandscape-Python](ICT-15i-Bridge1bis-2DLandscape-Python.ipynb) · [C#](ICT-15i-Bridge1bis-2DLandscape-CSharp.ipynb) | **Le même pont, en paysage 2D anisotrope.** La courbure devient un couple de valeurs propres. Le verdict reste négatif, mais il se déduit du potentiel sans simulation : les deux axes n'interagissent pas. Un contrôle positif les relie, et la courbure transverse compte alors ; le protocole, lui, ne le signale pas. | Recherche |
| 15j | [ICT-15j-NerveDiscriminant-Python](ICT-15j-NerveDiscriminant-Python.ipynb) · [C#](ICT-15j-NerveDiscriminant-CSharp.ipynb) · [Rust](ICT-15j-NerveDiscriminant-Rust.ipynb) | **Le nerf simplicial comme discriminant.** Un nerf est construit sur les fenêtres et les proxys, et le nombre de classes persistantes de cohomologie $H^1$ est lu en face du verdict spectral. Le même système, observé de deux façons, rend deux verdicts opposés : le discriminant lit la structure de l'observable. | Recherche |
| 15k | [ICT-15k-RecollementMacroCells-Python](ICT-15k-RecollementMacroCells-Python.ipynb) · [C#](ICT-15k-RecollementMacroCells-CSharp.ipynb) · [Rust](ICT-15k-RecollementMacroCells-Rust.ipynb) | **Le recollement des macrocellules.** Le quadtree de Hashlife est lu comme un espace étalé : un recouvrement imposé par le substrat, des fibres et des transports réels. On y apprend à vérifier une compatibilité contre un moteur certifié, puis à la casser et à convertir l'obstruction en témoin qui paie. | Recherche |
| 15l | [ICT-15l-IndependanceGenerateur-Python](ICT-15l-IndependanceGenerateur-Python.ipynb) · [C#](ICT-15l-IndependanceGenerateur-CSharp.ipynb) · [Rust](ICT-15l-IndependanceGenerateur-Rust.ipynb) | **L'audit du discriminant.** Le relief mesuré en 15j survit-il à un contrôle de dimension ? Le verdict pré-enregistré est `CONFONDU_AVEC_LA_DIMENSION` : le relief accompagne le turnover stochastique d'une population finie, pas l'apparition de comportements nouveaux. On y apprend ce qu'apporte le contrôle négatif le moins flatteur du banc. | Recherche |

## Sous-séries

Cette sous-série n'en contient pas. Elle est elle-même une **sous-série** de la [série ICT](../README.md), dont le README porte la vue d'ensemble de l'arc et l'escalier entre les strates.

## Installation

- **Python 3.9+** et le cœur numérique (`numpy`, `matplotlib`, `pandas`). Aucun GPU n'est requis.
- **Le package `ict/`** porte les calculs : `ict.meta_proxy` (ICT-15c), `ict.cech_obstruction` (ICT-15d), `ict.bridge_testing` (ICT-15e), `ict.basin_family` (ICT-15f, ICT-15i), `ict.sensitivity` (ICT-15b, ICT-15g), `ict.nerve_discriminant` (ICT-15j, ICT-15l). Il s'installe en mode editable depuis la racine du clone : `pip install -e MyIA.AI.Notebooks/IIT/ICT-Series`.
- **GUDHI** est le moteur de persistance des carnets 15j et 15l, appelé depuis `ict.nerve_discriminant`.
- **Les jumeaux C#** s'exécutent avec .NET Interactive ; ils ne sont pas nécessaires pour lire les versions Python.

## Pour aller plus loin

- **La série ICT** — l'arc complet et la marche des strates : [README de la série](../README.md).
- **La surprise et l'énergie libre** — le scalaire F, seul : [ICT-10 — Énergie libre et surprise](../ICT-10-FreeEnergySurprise-Python.ipynb).
- **La compression en code en deux parties** — le scalaire K, seul : [ICT-12 — MDL](../ICT-12-MDLTwoPartCode-Python.ipynb).
- **La matrice des dissociations** — la factorisation qui nomme les grandeurs manipulées ici : [`docs/ict/dissociations-matrix.md`](../../../../docs/ict/dissociations-matrix.md).
- **La jambe formelle de la borne de Huang** — le lake [`sensitivity_lean`](../../../SymbolicAI/Lean/sensitivity_lean/) (Lean 4).
- **L'annexe sur la contextualité du zoo de proxys** — [ICT-Annexe-ProxyContextuality-Python](ICT-Annexe-ProxyContextuality-Python.ipynb) · [C#](ICT-Annexe-ProxyContextuality-CSharp.ipynb) · [Rust](ICT-Annexe-ProxyContextuality-Rust.ipynb) : annexe spéculative de la série ICT, non numérotée — le transfert de la contextualité de Kochen–Specker vers un problème de satisfaction de contraintes, dont le résultat est **négatif** (issue [#7290](https://github.com/jsboige/CoursIA/issues/7290)).
- **Le cadre du pont courbure-récupérabilité** — l'Epic [#9531](https://github.com/jsboige/CoursIA/issues/9531), et le protocole des ponts [#8077](https://github.com/jsboige/CoursIA/issues/8077).
- **Le retour vers la série** — [ICT-0 — Cadrage](../ICT-0-Framing.md).

## Ressources

- [Série ICT — README](../README.md) : l'arc complet, les strates, les sous-séries.
- [ICT-0 — Cadrage de la série](../ICT-0-Framing.md) : le point d'entrée de la série.
- [Epic #4588 — ICT](https://github.com/jsboige/CoursIA/issues/4588) : la provenance de la sous-série.
- Modules consommés : [`ict/meta_proxy.py`](../ict/meta_proxy.py), [`ict/cech_obstruction.py`](../ict/cech_obstruction.py), [`ict/bridge_testing.py`](../ict/bridge_testing.py), [`ict/basin_family.py`](../ict/basin_family.py), [`ict/sensitivity.py`](../ict/sensitivity.py), [`ict/nerve_discriminant.py`](../ict/nerve_discriminant.py) — la lecture du code est possible pour chaque mesure.
