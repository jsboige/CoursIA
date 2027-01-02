# GALOIS — le problème inverse de Galois, M₂₃ refermé

[↑ Mathématiques](../README.md) · [Parcours de notebooks](../../../README.md)

Le problème inverse de Galois demande si un groupe fini donné est le groupe de Galois d'une
extension du corps des rationnels. Parmi les vingt-six groupes sporadiques simples, un seul lui
résistait : le groupe de Mathieu M₂₃. Cette série prend ce cas pour objet et en montre les deux
faces, que le capstone tient à part.

- **Prouvé.** M₂₃ est un groupe simple, d'ordre 10 200 960. Le théorème est établi sous Lean 4
  avec Mathlib : le capstone construit le lake `galois_lean`, interroge les deux énoncés et
  affiche les axiomes dont ils dépendent.
- **Cité.** M₂₃ est un groupe de Galois sur ℚ. Le théorème est un préprint de 2026, que le dépôt
  ne formalise pas. Le capstone manipule le polynôme explicite du préprint (empreinte,
  irréductibilité, discriminant, factorisations modulo p) et dit où s'arrête ce qu'il vérifie.

Le chemin qui mène au capstone construit, un carnet par outil, ce que celui-ci suppose acquis :
calculer l'ordre d'un groupe de permutations sans énumérer ses éléments, sur M₂₃ et le design
de Witt ; traiter les polynômes à coefficients rationnels et compter les automorphismes de leur
corps de rupture ; lire la correspondance de Galois sur des extensions intermédiaires.

GALOIS-00 suppose une théorie des groupes finis de niveau licence (ordre, sous-groupe, orbite,
stabilisateur) ; GALOIS-01, l'algèbre élémentaire des polynômes ; GALOIS-02, les acquis de
GALOIS-01. Aucun des trois ne demande de connaître Lean : GALOIS-00 lit le certificat Lean comme
un fichier de données. Le capstone se lit au niveau recherche, et ses sorties committées
permettent de le lire sans le rejouer. Les carnets Python s'exécutent sous noyau Python 3 avec
`sympy` ; le capstone pilote Lean 4 par WSL, et son jumeau natif s'exécute sous le noyau
`lean4-wsl`. Les comptes sont délégués au catalogue.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture)
permet de choisir sa profondeur de lecture.

- **Vous découvrez** : suivez le parcours principal. GALOIS-00 fait manipuler M₂₃ et le design
  de Witt, GALOIS-01 mesure les automorphismes d'un corps de rupture, GALOIS-02 établit la
  table de correspondance, GALOIS-03 referme le problème.
- **Vous creusez un palier** : reprenez les exercices des carnets. Les approfondissements
  ajoutent la couche M₂₂ et le code de Golay, le cas où la réduction modulo p ne conclut pas,
  l'hypothèse qui répare la correspondance, et les annexes du capstone.
- **Vous cherchez la recherche en cours** : « Pour aller plus loin » sépare ce que le dépôt
  prouve de ce qu'il cite, et dit ce qui reste à formaliser.

À l'issue du parcours, vous pourrez recalculer l'ordre d'un groupe sporadique par une chaîne
de stabilisateurs, dire sur un exemple mesuré pourquoi une extension est ou n'est pas
galoisienne, et lire un certificat `#print axioms` pour dire de quels axiomes un énoncé dépend.

## Parcours principal — Licence et Recherche

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 00 | [M₂₃ et le design de Witt](GALOIS-00-Groupe-M23-Design-Witt-Python.ipynb) | Lire M₂₃ comme groupe de permutations : ses générateurs relus dans le certificat Lean, son ordre recalculé par une chaîne de stabilisateurs ; vérifier que le groupe est primitif et qu'il agit sur les 253 heptades du design de Witt S(4,7,23), dont la propriété définitoire est contrôlée sur tous les quadruplets | Licence | [Autour de 00](#autour-de-00) |
| 01 | [Polynômes, racines, corps de rupture et automorphismes](GALOIS-01-Polynomes-Racines-Automorphismes-Python.ipynb) | Décider l'irréductibilité d'un polynôme sur ℚ par Eisenstein ou par réduction modulo p, et reconnaître le cas où la réduction ne conclut pas ; calculer dans un corps de rupture ; compter les automorphismes d'un corps de nombres par deux voies indépendantes ; mesurer l'inégalité entre ce nombre et le degré de l'extension | Licence | [Autour de 01](#autour-de-01) |
| 02 | [La correspondance de Galois](GALOIS-02-Correspondance-Galois-Extensions-Intermediaires-Python.ipynb) | Lire un groupe fini dans sa table de loi ; énumérer ses sous-groupes et décider lesquels sont distingués ; calculer un corps fixe ; établir la table de correspondance entre sous-groupes et corps intermédiaires ; diagnostiquer l'échec de la correspondance sur une extension non galoisienne | Licence ; après 01 | [Autour de 02](#autour-de-02) |
| 03 | [Le problème inverse de Galois pour M₂₃](GALOIS-03-Probleme-Inverse-M23-Python.ipynb) · [jumeau natif Lean](GALOIS-03-Probleme-Inverse-M23-Lean.ipynb) | Exécuter sous Lean la simplicité de M₂₃ et en auditer les axiomes ; manipuler le polynôme de degré 23 du préprint ; lire la complétion adique et les groupes de ramification inférieure dans un kernel Lean 4 ; distinguer ce que le dépôt prouve de ce qu'il cite | Recherche ; après 00 à 02 | [Autour de 03](#autour-de-03) |

### Le fil du parcours — Licence et Recherche

Le premier mouvement est **le groupe**. GALOIS-00 relit les trois générateurs de M₂₃ dans le
certificat Lean, rattache chaque donnée à sa ligne du fichier et la confronte à son énoncé Lean.
Il recalcule ensuite l'ordre du groupe par la chaîne de stabilisateurs que la preuve met en
œuvre : dans le stabilisateur de 22, les orbites successives ont 22, 21, 20, 16 puis 3 points,
d'où 443 520 éléments ; le degré 23 ramène l'ordre du groupe à 10 200 960, identique au
résultat de Schreier-Sims. Il extrait du même fichier les 253 heptades du design de Witt
S(4,7,23), vérifie que l'orbite d'une heptade sous le groupe est l'ensemble des 253, et que
chacun des 8 855 quadruplets de points tient dans exactement une heptade.

Le deuxième mouvement est **l'anneau des polynômes**. GALOIS-01 compte, sur quatre polynômes,
les automorphismes du corps de rupture `K = Q[X]/(f)` par deux voies indépendantes, qui
concordent, puis compare ce nombre au degré `[K:Q]`. Il y a égalité pour `x² − 2` et pour le
cinquième polynôme cyclotomique `Φ₅` ; inégalité stricte pour `x³ − 2` et `x⁴ − 2`. Le carnet
nomme ce que l'égalité signifie : `K` est alors le corps de décomposition de `f`, et
l'extension est dite galoisienne.

Le troisième mouvement est **la correspondance**. GALOIS-02 lit le groupe `Aut(K/Q)` dans sa
table de loi, énumère ses sous-groupes, calcule les corps fixes et établit, ligne à ligne, la
table qui relie sous-groupes et corps intermédiaires. Sur les trois extensions galoisiennes à
l'étude (`Q(√2, √3)`, le corps de décomposition de `x³ − 2`, `Q(ζ₅)`), les deux identités
`[G:H] = [K^H:Q]` et `[K:K^H] = |H|` sont vérifiées sur chaque ligne ; sur le contre-exemple
`Q(∜2)`, la première échoue, et le carnet nomme l'hypothèse manquante : la normalité.

Le dernier mouvement est **le capstone**. Le jumeau Python de GALOIS-03 construit le lake
`galois_lean`, puis interroge `Sporadic.card_M23` et `Sporadic.simple_M23` : tous deux ne
dépendent que des axiomes `propext`, `Classical.choice` et `Quot.sound`. Il vérifie que les
heptades extraites du certificat concordent avec l'énoncé `heptadList_length`, recalcule de
toutes pièces l'empreinte du polynôme `f₁` du préprint, le trouve irréductible sur ℚ, à
discriminant non nul de 383 chiffres, et affiche les degrés de ses facteurs modulo 2, 3, 5, 7
et 11. Le jumeau natif importe le même lake dans un kernel Lean 4 et interroge chaque énoncé
par `#check`, `#print axioms` et `#eval`.

Les durées de lecture que les carnets annoncent restent dans les carnets, et le catalogue
porte la colonne. Aucune n'est reprise ici.

## Approfondissements — Licence et Recherche

La série Galois n'a ni sous-série ni carnet lettré. Ce qu'un palier laisse de côté, ou renvoie à
un autre carnet, est rassemblé ici, palier par palier.

### Autour de 00

- **Ce que le carnet laisse à la preuve.** GALOIS-00 reconstruit les deux objets du capstone,
  le groupe et le design, avec les mêmes données et la même méthode. Il suit le squelette de la
  preuve de simplicité et dit, étape par étape, ce qui se ferme par le calcul et ce qui relève
  de la preuve formelle ; la simplicité de M₂₃ elle-même reste établie par le capstone.
- **La couche M₂₂.** L'exercice 1 compare le stabilisateur de 22 à M₂₂. Le même fichier Lean
  porte aussi la preuve complète de la simplicité de M₂₂ et de PSL(3,4), que GALOIS-00 laisse
  fermée ; le jumeau natif du capstone en interroge un échantillon, avec `Sporadic.card_M22`,
  qui donne l'ordre 443 520.
- **Le code de Golay.** L'exercice 3 part des heptades pour retrouver le code de Golay binaire
  [23, 12, 7]. La construction inverse, des mots de poids 7 du code vers les heptades, est celle
  du script `build_m23.py` cité en en-tête du fichier
  [`Galois/M23Lean4Web.lean`](galois_lean/Galois/M23Lean4Web.lean) du lake.

### Autour de 01

- **Le cas où la réduction ne conclut pas.** Le polynôme `x⁴ + 1` est réductible modulo 3 : le
  critère de réduction ne dit alors rien sur son irréductibilité sur ℚ. Le carnet le remplace
  par le critère d'Eisenstein, appliqué en 2 au polynôme `(x + 1)⁴ + 1`.
- **Ce que le capstone refait sur un polynôme de recherche.** Le polynôme `f₁` du préprint est
  de degré 23. Sur lui, le capstone retrouve l'irréductibilité sur ℚ et un discriminant non nul
  de 383 chiffres, puis affiche les degrés de ses facteurs modulo quelques nombres premiers.
  Chaque ligne somme à 23, le degré de `f₁`.

| p | Degrés des facteurs de `f₁` modulo p |
|---|---|
| 2 | 3, 4, 16 |
| 3 | 1, 4, 18 |
| 5 | 1, 11, 11 |
| 7 | 1, 2, 4, 8, 8 |
| 11 | 2, 7, 14 |

### Autour de 02

- **L'hypothèse qui répare la correspondance.** Sur `Q(∜2)/Q`, l'inégalité de GALOIS-01 est
  stricte : deux sous-groupes pour trois corps intermédiaires. La correspondance y échoue, le
  corps ℚ n'y est le corps fixe d'aucun sous-groupe, et le carnet isole l'hypothèse manquante :
  la normalité, la séparabilité étant acquise.
- **Le palier suivant.** Calculer le groupe de Galois d'un polynôme sans construire son corps
  de décomposition, par factorisation modulo p et types de cycles de Frobenius, est le sujet
  de [SERRE-17](../Serre100/SERRE-17-chebotarev-frobenius-types-cycles-Python.ipynb), dans la
  série Serre100.

### Autour de 03

- **Le jumeau natif.** Le compagnon Lean de GALOIS-03 importe le lake `galois_lean` dans un
  kernel Lean 4, au lieu de lancer `lake` en sous-processus et d'en lire du texte. Il reprend
  l'ordre, la simplicité et le design de Witt, puis parcourt les deux modules d'arithmétique
  locale du lake : la complétion adique et les groupes de ramification inférieure. Il exige le
  noyau `lean4-wsl` et un lake déjà construit.
- **Les annexes du jumeau Python.** L'annexe A approche un anneau local par ses troncatures,
  avec la complétion adique ; l'annexe B parcourt la tour des groupes de ramification
  inférieure ; l'annexe C recoupe l'ordre et la simplicité de M₂₃ avec le corpus
  [`AxiomMath/CFSG`](https://github.com/AxiomMath/CFSG), à un commit épinglé ; l'annexe D lit
  l'errata de ce corpus, dont l'empreinte du PDF est vérifiée.
- **Ce qu'aucun des deux n'établit.** Que M₂₃ est un groupe de Galois sur ℚ : voir « Pour
  aller plus loin ».

## Installation — pratique, tous niveaux

| Usage | Dépendances |
|---|---|
| GALOIS-00, GALOIS-01, GALOIS-02 | Python 3 avec `sympy`. Aucune clé d'API. Aucune installation de Lean : GALOIS-00 lit le certificat Lean comme un fichier de données. |
| GALOIS-03 (jumeau Python) | WSL avec `elan` et `lake` ; le lake `galois_lean` construit, Mathlib étant récupéré par cache ; Python 3 avec `sympy` et `pypdf` ; un accès réseau pour les annexes C et D. |
| GALOIS-03 (jumeau natif) | Le noyau Jupyter `lean4-wsl` ; le lake `galois_lean` construit. |

Le lake `galois_lean` est un frère des carnets, dans ce dossier. Le jumeau Python le résout par
`find_lean_project`, défini dans
[lean_notebook_utils.py](../../../SymbolicAI/Lean/lean_notebook_utils.py) : aucune
configuration manuelle. Les carnets Python importent `sympy` ; le jumeau Python importe aussi
`pypdf`, pour ses annexes. Le [requirements.txt](requirements.txt) du dossier est hérité de la
série Lean : il décrit l'environnement Lean, pas les imports des carnets, et ne mentionne pas
`pypdf`.

Les quatre carnets Python portent la version de leur exécution dans leurs métadonnées. Trois
d'entre eux l'affichent aussi dans leurs sorties committées, sous la forme d'une fiche
d'exécution : version de Python, version de `sympy`. Pour retrouver une sortie à la lettre,
reprendre la version affichée ; la précaution importe pour GALOIS-01, qui désigne ses racines
par `sympy.CRootOf(f, j)`.

La construction du lake domine le temps de rejeu du capstone. Les durées qu'il mesure
figurent dans ses sorties committées ; elles dépendent de la machine et de l'état du cache de
Mathlib, et aucune n'est reprise ici.

## Pour aller plus loin — Recherche

### Les deux énoncés, et ce qui reste à formaliser

| Énoncé | Statut dans le dépôt | Établi par |
|---|---|---|
| M₂₃ est un groupe simple d'ordre 10 200 960 | Prouvé sous Lean 4 avec Mathlib | le lake `galois_lean`, exécuté par GALOIS-03 |
| M₂₃ est un groupe de Galois sur ℚ | Cité d'un préprint, non formalisé | le préprint ; GALOIS-03 vérifie le polynôme, pas le groupe |

Le second énoncé repose sur une chaîne que le dépôt ne formalise pas. Le capstone en énumère
les marches : l'extension galoisienne régulière de ℚ(t) construite sur une triple de classes
de conjugaison non rigide, par des applications de Belyi calculées numériquement ; l'existence
de Riemann ; la descente du corps des modules ; la spécialisation par l'irréductibilité de
Hilbert. Le lake [`grothendieck_lean`](../Grothendieck/grothendieck_lean/README.md) en porte le
socle géométrique (sites, faisceaux, cohomologie), mais ni le π₁ étale ni l'existence de
Riemann. Identifier le groupe de Galois du polynôme `f₁` à M₂₃ requiert Magma : cette étape
n'est pas reproduite dans le dépôt.

### Formalisations Lean

Le lake [`galois_lean`](galois_lean/README.md) tient en trois modules d'origines différentes.
`Galois.M23Lean4Web` porte M₂₃, son ordre et sa simplicité ; il est vendored de
[`KitaKen1/finite-simple-groups-lean`](https://github.com/KitaKen1/finite-simple-groups-lean),
sous licence Apache-2.0. `Galois.AdicCompletionLocalRing` et `Galois.LowerRamificationGroup`
sont portés de
[`anthropics/fermats-last-theorem`](https://github.com/anthropics/fermats-last-theorem). Le
capstone mesure le fichier vendored : aucun `sorry` en position de preuve, aucun
`native_decide`, aucun `axiom` déclaré. La provenance, la toolchain, la politique d'axiomes et
le job `galois_lean` de
[`lean-ci-matrix.yml`](../../../../.github/workflows/lean-ci-matrix.yml) sont décrits dans le
README du lake. Les énoncés s'interrogent dans le jumeau natif de GALOIS-03.

### Sources et provenance

- **Le préprint.** Xiaoyu Huang, Blake Jackson, Kyu-Hwan Lee, Bjorn Poonen, Rachel Pries et
  Shaowu Zhang, *The Mathieu group M₂₃ is a Galois group over ℚ*,
  [arXiv:2608.08538](https://arxiv.org/abs/2608.08538). Les vingt-cinq autres groupes
  sporadiques simples avaient été réalisés comme groupes de Galois sur ℚ entre 1984 et 1989.
  Le préprint ferme ce programme par un polynôme explicite de degré 23 à coefficients
  rationnels, dont le corps de décomposition a pour groupe de Galois M₂₃ et qui n'est ramifié
  qu'en 2, 3 et 23. La certification du groupe passe par la commande `GaloisProof` de Magma ;
  le calcul des applications de Belyi suit l'algorithme numérique de Costa, Klug, Musty,
  Schiavone, Sijsling et Voight. Le code compagnon est publié dans
  [`shaowuz/m23isgalois`](https://github.com/shaowuz/m23isgalois).
- **La preuve Lean.** L'en-tête de `Galois/M23Lean4Web.lean` conserve son copyright et sa
  mention d'usage de l'IA (« Developed with assistance from Claude Code »), telles qu'elles
  sont arrivées de l'amont.
- **Le témoin croisé.** Le corpus [`AxiomMath/CFSG`](https://github.com/AxiomMath/CFSG) et son
  errata, lus par les annexes C et D du capstone.
- **Un détour élémentaire.** Senia Sheydvasser,
  [*Classifying Groups*](https://derangedmathematician.substack.com/p/classifying-groups),
  parcours que le capstone propose avant d'arriver aux groupes sporadiques.

## Ressources — tous niveaux

- **Pour lire la théorie** : les ouvrages et notes que les carnets proposent eux-mêmes — Serge
  Lang, *Algebra* ; Artin, *Algebra* (Prentice-Hall) ; Emil Artin, *Galois Theory* (Notre Dame
  Mathematical Lectures) ; David Cox, *Galois Theory* ; les notes de Keith Conrad sur
  `keithconrad.org/blurbs`.
- **Entrée et sortie du parcours** : le parcours arrive de
  [MIMO-04 — Capstone](../../../SciencesCalcul/Informatique/InformationTheory/MIMO-04-Capstone-Digestion-Python.ipynb)
  et repart vers
  [VERIF-02 (ERC-20)](../../Informatique/Verification/VERIF-02-ERC20-Invariant-Lean-Python.ipynb).
- **Anciens identifiants** : le capstone s'est d'abord appelé `Lean-22`, puis
  `GALOIS-01-Probleme-Inverse-M23-Python`. Le numéro `GALOIS-01` désigne aujourd'hui le palier
  des polynômes. La table des renommages,
  [rename-ledger.tsv](../../../../docs/reference/rename-ledger.tsv), porte ces deux anciens
  noms, pas la renumérotation.
- **README voisins** : [Mathématiques](../README.md) · [SciencesCalcul](../../README.md) ·
  [la série Lean](../../../SymbolicAI/Lean/README.md), qui liste encore Galois parmi ses
  sous-séries.

[Retour aux notebooks](../../../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
