---
pagetitle: "SymbolicAI - Intelligence Artificielle Symbolique"
---

[← Notebooks](../README.md) | [→ Sudoku](../Sudoku/README.md)

<!-- CATALOG-STATUS
series: SymbolicAI
pedagogical_count: 533
breakdown: Lean=226, SMT=76, ArgumentAnalysis=61, SemanticWeb=47, SmartContracts=41, Tweety=39, Planners=31, SymPy=9, CLIPS=2, root=1
maturity: BETA=506, ALPHA=16, DRAFT=11
-->

# Intelligence artificielle symbolique — représenter, déduire et prouver

Le **raisonnement symbolique** consiste à représenter les connaissances par des propositions, des règles et des structures logiques pour en déduire de nouvelles conclusions. Des systèmes experts des années 1980 aux assistants de preuve comme Lean 4, vous apprendrez à choisir une représentation, à interroger un raisonneur et à préciser la portée de sa réponse. Ces outils permettent aussi d’examiner les arguments et les connaissances mobilisés par un modèle de langage.

Les séries couvrent ensemble le **cycle complet du raisonnement vérifiable** :

- **représenter** la connaissance : Tweety pour les logiques formelles, la satisfiabilité propositionnelle (SAT) et l'argumentation ;
- **décider sous contraintes** : SMT avec le solveur Z3, qui étend SAT aux théories ;
- **calculer exactement** : SymPy, le calcul formel, avec SciPy pour mesurer ce que le numérique en garde ;
- **prouver** quand la certitude est exigée : Lean 4 et Mathlib4, avec ses sous-séries de recherche ;
- **démontrer automatiquement** en géométrie : Geometry, jusqu'à la preuve au noyau Lean ;
- **relier** ce socle aux LLMs : Argumentation, qui repose sur le même Tweety ;
- **agir** dans le monde : Planners pour la planification ;
- **partager** la connaissance à l'échelle du web : SemanticWeb pour le web de données ;
- **exécuter** une logique sur blockchain : SmartContracts, qui branche la cryptographie sur cette pile ;
- **apprendre** à partir de connaissances plutôt que de données : SymbolicLearning, qui couronne le parcours et vit rangée sous [ML](../ML/README.md).

Chaque série est autonome. Un fil rouge les traverse pourtant : du formalisme pur à la vérification certifiée, jusqu'au moment où le symbolique et le neuronal cessent d'être deux camps pour devenir deux couches d'un même système fiable. Ce fil se lit désormais aussi d'un langage à l'autre : un même carnet existe souvent en Python, en C# et en Rust, et un même énoncé passe du raisonneur qui le calcule au noyau Lean qui le prouve.

**Ce que vous y apprenez.** À l'issue d'un parcours sur la famille **SymbolicAI**, le lecteur est capable de :

1. **Représenter** la connaissance sous forme symbolique et la rendre manipulable par une machine — logiques formelles, révision de croyances, argumentation abstraite (Dung, ASPIC+, AGM, Pearl) côté [Tweety](Tweety/README.md) (cell.0 de `Tweety-01-Setup-Python.ipynb`) ; graphes RDF, interrogation SPARQL 1.1, ontologies RDFS/OWL, validation SHACL, JSON-LD et RDF-Star, puis des standards composés — étendre un vocabulaire, greffer un graphe d'argumentation, livrer une inférence avec son certificat — côté [SemanticWeb](SemanticWeb/README.md) (cell.0 de `SW-02-RDFBasics-Python.ipynb`) ; analyse argumentative outillée (Toulmin, sophismes Walton, sémantiques de Dung) et socle ontologique AIF, OWL 2 et SKOS côté [Argumentation](ArgumentAnalysis/README.md) (cell.0 de `Argumentation-00-Setup-Tweety-Python.ipynb`).
2. **Prouver** la correction d'un énoncé par assistant de preuve interactif — types dépendants, isomorphisme de Curry-Howard, tactiques Lean, librairie Mathlib4 côté [Lean](Lean/README.md) (cell.0 de `Lean-01-Setup-Lean-Python.ipynb`), puis lire et interroger des formalisations de recherche dans ses sous-séries et des séries mathématiques associées (analyse, Grothendieck, Langlands, Serre 100, Riemann 200, nœuds, Jeu de la Vie, algèbre linéaire, vérification) ; démonstration automatique en géométrie (vérification probabiliste, bases de Gröbner, méthode de Wu, règles et algèbre) jusqu'au théorème prouvé au noyau Lean côté [Geometry](../SciencesCalcul/Mathematiques/Geometry/README.md) (notebook `Geometry-01-From-Figure-To-Equation-Python`).
3. **Décider** la satisfiabilité et optimiser sous contraintes — encodeur SMT-LIB, preuves par `unsat`, arithmétique linéaire/non-linéaire, cœurs d'insatisfiabilité, optimisation modulo théories et lexicographique côté [SMT](SMT/README.md) (cell.0 de `Z3-API/Z3-01-Introduction-Python.ipynb`) ; planification classique PDDL, recherche dans l'espace d'états, heuristiques et leur admissibilité prouvée, CP-SAT, planification temporelle et hiérarchique, mesure de la qualité d'un plan côté [Planners](Planners/README.md) (cell.0 de `00-Environment/Planners-00-Setup-Python.ipynb`).
4. **Exécuter** dans un monde simulé ou sur blockchain — agents autonomes, recherche heuristique et compromis expressivité/temps de recherche côté Planners (notebooks `Planners-1-*`) ; standards de jetons (ERC-20, ERC-721), DeFi, gouvernance on-chain, ZK, chaînes alternatives, conservation de la valeur observée puis prouvée côté [SmartContracts](SmartContracts/README.md) (cell.0 de `00-Foundations/SC-00-Cypherpunk-Origins-Python.ipynb`).
5. **Apprendre** à partir de connaissances plutôt que de données et **relier** le symbolique au neuronal — version space, explanation-based learning, programmation logique inductive (FOIL), automates, neuro-symbolique, puis portes logiques différentiables, découverte d'équations et conjectures apprises pour un solveur côté [SymbolicLearning](../ML/ApprentissageSymbolique/README.md) (cell.0 de `SL-01-LogicalLearning-Python.ipynb`) ; orchestration d'agents LLM validés par Tweety, détection de sophismes, garde-fous et protocole de débat côté Argumentation (notebooks `Argumentation-07-*` à `Argumentation-11-*`).

Ces outils ne donnent pas tous le même genre de garantie. Un calcul formel transforme une expression ; un solveur répond à un problème encodé ; une preuve Lean est contrôlée par son noyau sous des hypothèses explicites. Le passage de l'un à l'autre est une question pédagogique à part entière : en géométrie, une figure devient équations puis théorème ; en argumentation, une extension calculée devient objet de preuve ; dans le web de données, une inférence peut être accompagnée d'un certificat vérifié séparément. Les traductions Python, C# et Rust permettent aussi de distinguer l'idée de son implémentation.

Chaque verbe se construit par accumulation : un lecteur qui ne suit qu'une série atteint un sous-ensemble, et c'est en croisant les séries qu'il couvre la carte complète. Les **flèches pleines** de la [carte de la famille](#carte-de-la-famille) ci-dessous matérialisent les ponts : une compétence acquise dans Tweety devient argument dans Argumentation, un encodage SMT devient prouveur de borne dans Planners, une ontologie OWL devient garde-fou pour un LLM via GraphRAG. La section [Approfondissements](#approfondissements--les-fils-entre-les-séries) les suit carnet par carnet.

## Comment lire ce README — découverte

**Découverte.** Le dépôt se lit à trois vitesses ([choisir sa vitesse de lecture](../../README.md#choisir-sa-vitesse-de-lecture)), et la famille SymbolicAI aussi :

| Vitesse | Vous voulez… | Lisez… |
|---|---|---|
| **Découverte** | comprendre ce qu'est l'IA symbolique et essayer un outil | le [parcours principal](#parcours-principal--la-carte-et-lordre-proposé), puis **une** série, en suivant ses numéros nus |
| **Licence** | maîtriser un domaine | le parcours principal d'une série (ses numéros nus), puis ses approfondissements quand un palier vous retient |
| **Recherche** | les preuves formelles, les compagnons Lean, les lakes | les [sous-séries Lean](#les-sous-séries-de-lean), les [fils entre les séries](#approfondissements--les-fils-entre-les-séries) et [Pour aller plus loin](#pour-aller-plus-loin--recherche), puis, dans chaque série, les lettres et les lakes |

Ce README ne liste pas les notebooks un par un. Chaque série a son README, qui fait foi pour sa structure ; celui-ci donne la carte, les portes d'entrée, ce que chaque série apporte et ce qui les relie. Les comptes de notebooks et la maturité vivent dans le bloc `CATALOG-STATUS` ci-dessus, régénéré chaque jour par la CI.

Trois mots reviennent dans tout le document :

- un **jumeau** reprend le carnet de même numéro dans un autre langage (C#, Rust). Il figure sur la ligne de son numéro, jamais parmi les approfondissements : choisir un jumeau n'impose pas de lire les deux ;
- un **approfondissement** est une lettre (`05b`, `13c`) : il creuse un palier sans faire avancer le parcours ;
- un **compagnon natif** s'exécute sous un noyau Lean et interroge un **lake**, le projet Lean qui porte les définitions et les preuves (`argumentation_lean`, `planning_lean`, `erc20_lean`, `geometry_lean`…).

### Un premier itinéraire par les systèmes à règles

Le mot « règle » recouvre plusieurs opérations. Pour les distinguer, prenez une alerte de température. Un seuil de 30 °C sépare les mesures en deux classes. Avec [CLIPS](CLIPS/README.md), remplacez ce seuil par un degré d’appartenance à la catégorie « chaud ». Vous venez de changer le sens du prédicat. Si vous conservez le seuil mais doutez de la sonde, la difficulté porte cette fois sur la confiance à accorder à un fait. Le second carnet étudie ce que devient cette confiance quand plusieurs règles contribuent à la même conclusion.

Supposez enfin qu’une autre sonde contredise la première. [Tweety](Tweety/README.md) donne plusieurs manières de raisonner avec des informations qui se contredisent. [L’analyse d’arguments](ArgumentAnalysis/README.md) remonte une étape plus tôt. Dans un rapport, l’objection visait-elle la valeur mesurée, la fiabilité du capteur ou le passage de cette valeur à la décision d’arrêter une machine ? Le choix des propositions et des relations entre elles détermine quelles questions le programme pourra encore poser.

### Lire un nom de fichier

Un nom de notebook suit la forme `<Prefixe>-<NN><lettre?>-<Titre>[-Part<N>]-<Noyau>.ipynb` :

| Élément | Exemple | Ce qu'il vous dit |
|---|---|---|
| numéro nu `<NN>` | `Z3-05-Quantifiers-Proofs-Python` | une marche du parcours principal : on peut s'arrêter là |
| lettre après le numéro | `Tweety-07b-Ranking-Probabilistic-Python` | un approfondissement du palier 07, facultatif |
| `-Part<N>` | — | un notebook découpé en parties à lire dans l'ordre |
| noyau en dernier | `-Python`, `-CSharp`, `-Rust`, `-Lean`, `-Lean-Python` | le kernel à installer ; `-Lean-Python` désigne un notebook Python qui pilote Lean |

Les sous-séries de Lean ont leur propre préfixe (`ANALYSE-01`, `GROTH-02`, `GOL-03`, `KNOTS-02`, `VERIF-05`…), et Z3-Linq2Z3 numérote ses carnets sans préfixe (`01_Linq2Z3_Intro`). La normalisation des noms est en cours (#16231). Beaucoup de fichiers de la famille n'ont pas encore leur padding ou leur suffixe de noyau (`Lean-02-Dependent-Types-Lean`, `SL-04-InductiveLogicProgramming-Python`). En attendant, la colonne Noyau des tables fait foi.

### Trois sens du mot « vérifier »

**Une règle explique-t-elle la conclusion ?** Dans [CLIPS](CLIPS/README.md), les prémisses satisfaites déclenchent des règles. Suivez le diagnostic d’une plante dans les [facteurs de certitude](CLIPS/CLIPS-02-Facteurs-De-Certitude-Python.ipynb). Pour trois indices de force 60, le cumul de WINEX donne 93,60 et le maximum donne 60. Les mêmes observations conduisent à des scores différents selon la règle de combinaison. Pour interpréter un score, remontez aux règles qui ont apporté chaque indice. Si vous voulez savoir quelle conclusion survit à une objection, poursuivez dans [Tweety](Tweety/README.md) et [l’analyse d’arguments](ArgumentAnalysis/README.md).

**Les données respectent-elles le schéma ?** Le [graphe du cursus](SemanticWeb/SW-11d-CurriculumGraph-Python.ipynb) transforme le catalogue de ce dépôt en triplets RDF. Suivez la relation d’appartenance d’un carnet à sa sous-série, puis à sa série. Les formes SHACL acceptent le graphe du catalogue et rejettent la copie volontairement altérée. Elles peuvent exiger une série de rattachement et un niveau autorisé. Un niveau autorisé peut pourtant être mal choisi. Dans [GraphRAG](SemanticWeb/SW-12-GraphRAG-Python.ipynb), gardez donc les passages sources avec les relations traversées pour contrôler la réponse.

**Une propriété vaut-elle pour toute exécution du modèle ?** Dans [l’étude du contrat ERC-20](SmartContracts/02-Solidity-Advanced/SC-07b-ERC20-Invariant-Verification-Python.ipynb), le total des soldes coïncide avec la quantité en circulation sur les transitions simulées. Ouvrez ensuite [la preuve Lean](SmartContracts/02-Solidity-Advanced/SC-07c-ERC20-Lean.ipynb) et repérez l’hypothèse sur le solde de départ. Transférer déplace une quantité, créer ou détruire change aussi le total. La preuve porte sur les opérations formalisées. Il reste à établir que le programme exécuté les réalise fidèlement.

## Parcours principal — la carte et l'ordre proposé

**Découverte.** Le parcours principal de la famille est celui de ses séries : chacune a son README, qui fait foi pour l'ordre de ses carnets, les prérequis et les durées. Cette section donne la carte qui les relie, un ordre de lecture proposé et les piles sur lesquelles chaque série existe.

### Carte de la famille

Les flèches pleines (`-->`) marquent un pont conceptuel direct : la série aval consomme ou généralise l'amont. Les flèches pointillées (`-.->`) marquent un pont par **compagnon**, un notebook d'une série qui formalise la théorie d'une autre, le plus souvent en Lean. Trois couleurs séparent les rôles :

- **Fondations** (bleu) : décider, calculer, prouver — Tweety, SMT, SymPy, Lean.
- **Domaines d'application** (vert) : les séries qui exploitent ces fondations — Argumentation, Planners, SemanticWeb, SmartContracts, et Geometry pour la géométrie.
- **Couronnement** (ambre) : SymbolicLearning, qui apprend à partir des connaissances que les autres séries représentent, résolvent et vérifient.

```mermaid
flowchart TD
    TW["Tweety<br/>Argumentation + logiques<br/>(Dung, ASPIC+, AGM, Pearl)"]
    SW["SemanticWeb<br/>Connaissance du web<br/>(RDF, SPARQL, OWL, SHACL)"]
    LEAN["Lean<br/>Preuve formelle<br/>(Mathlib4, types dependants, sous-series)"]
    SMT["SMT / Z3<br/>Décision sous contraintes<br/>(SAT modulo theories, optimisation)"]
    SYM["SymPy<br/>Calcul formel<br/>(expressions exactes, SciPy)"]
    PL["Planners<br/>Planification<br/>(PDDL, Fast-Downward, CP-SAT)"]
    SC["SmartContracts<br/>Blockchain + crypto<br/>(Solidity, DeFi, ZK)"]
    AA["Argumentation<br/>Pont LLM (sophismes, SK)"]
    SL["SymbolicLearning<br/>Apprentissage symbolique (AIMA 3e éd., ch. 19)"]
    GEO["Geometry<br/>Preuve automatique<br/>(polynomes, Groebner, Wu)"]

    %% Ponts conceptuels (fleches pleines = consommation / generalisation)
    TW -->|"SAT (Tweety-02) etendu aux theories"| SMT
    TW -->|"generalise en representation"| SW
    LEAN -->|"verification de proprietes"| SMT
    SMT -->|"contraintes : du SMT au CP-SAT"| PL
    PL -->|"contraintes executees sur blockchain"| SC
    SW -->|"graphes de connaissances + GraphRAG"| AA
    AA -->|"induction logique + regles LLM"| SL
    SMT -->|"generateur Z3 d'extensions stables (Tweety-5d)"| TW
    SW -->|"regles extraites d'un graphe RDF (SL-08)"| SL

    %% Ponts par compagnon (fleches pointillees = notebook natif en Lean)
    TW -.->|"Tweety-5b (preuve native), labos 02d-02f"| LEAN
    LEAN -.->|"planning_lean (h-add)"| PL
    LEAN -.->|"erc20_lean (conservation)"| SC
    TW -.->|"induction logique (FOIL)"| SL
    LEAN -.->|"SL-01b (PAC en Lean)"| SL
    GEO -.->|"geometry_lean (Geometry-05, Lean-38)"| LEAN
    SYM -.->|"SymPy-05 : enonce Lean de la meme classe d'equations"| LEAN

    %% color: explicite -- sans lui, libelle clair sur fond clair en mode sombre GitHub (#15022) ; ton parfois plus fonce que le stroke (le stroke en couleur de texte rendrait infer illisible) : ne pas harmoniser
    classDef found fill:#e8f0fe,stroke:#1a73e8,color:#174ea6
    classDef app fill:#e6f4ea,stroke:#188038,color:#137333
    classDef bridge fill:#fef7e0,stroke:#f9ab00,color:#856404
    class TW,SMT,SYM,LEAN found
    class AA,PL,SW,SC,GEO app
    class SL bridge
```

On peut lire la carte comme un parcours en trois temps. Les **fondations** d'abord : Tweety pose les logiques formelles et la satisfiabilité propositionnelle (SAT, avec pySAT dans Tweety-02) ; SMT étend ce SAT aux théories — arithmétique, tableaux, vecteurs de bits — dans le même geste de décision ; SymPy prolonge ce geste du côté du calcul exact, avec SciPy pour mesurer ce que le numérique en garde ; Lean vient en troisième temps, quand il faut une preuve contrôlée par un noyau. Viennent ensuite les **domaines d'application** du symbolique : Argumentation, qui s'appuie sur le même Tweety que le socle ; Planners, où un agent agit sur une représentation logique de son monde ; SemanticWeb, qui porte la connaissance à l'échelle du web de données ; SmartContracts, qui branche la cryptographie et l'exécution sur cette pile — un contrat peut être annoté par une ontologie OWL, comme le détaille le README de la série. SymbolicLearning **couronne** le tout : il apprend des règles à partir de connaissances, en mobilisant les graphes RDF, les solveurs et les preuves Lean des séries précédentes. Un chercheur en vérification formelle peut l'inverser : Lean, puis SMT, Planners (compagnon `planning_lean`), SmartContracts (compagnon `erc20_lean`) et Geometry (lake `geometry_lean`), avant de revenir à Tweety pour l'argumentation structurée.

### L'ordre proposé

L'ordre proposé ci-dessous n'est pas une obligation : chaque série se suit seule. Pour chacune, la **porte d'entrée** est le premier notebook du parcours principal. Le **parcours léger** d'une série, ce sont ses numéros nus : on peut les enchaîner sans ouvrir une seule lettre.

| Étape | Série | Ce qu'on y apprend | Porte d'entrée | Public | Noyau |
|---|---|---|---|---|---|
| 1 | [Tweety](Tweety/README.md) | Logiques formelles, satisfiabilité (SAT), révision de croyances, argumentation abstraite et structurée, raisonnement incertain et causal ; des laboratoires où le noyau Lean certifie ce que le raisonneur calcule | [Tweety-01-Setup-Python](Tweety/Tweety-01-Setup-Python.ipynb) | Licence | Python (JPype) · C# · Lean |
| 2 | [SMT / Z3](SMT/README.md) | Satisfiabilité modulo théories : le SAT de Tweety étendu à l'arithmétique, aux tableaux et aux vecteurs de bits, du premier `solve()` aux preuves par `unsat`, à l'optimisation et aux *rewriters* de Z3.Linq | [Z3-01-Introduction-Python](SMT/Z3-API/Z3-01-Introduction-Python.ipynb) · [C#](SMT/Z3-API/Z3-01-Introduction-CSharp.ipynb) | Découverte → Licence | Python · C# · Rust |
| 3 | [SymPy](SymPy/README.md) | Le calcul formel : construire et transformer des expressions exactes, résoudre, dériver et intégrer, traiter une équation différentielle et mesurer contre sa forme close l'écart d'un solveur SciPy, calculer en algèbre linéaire exacte, passer au numérique avec `lambdify`, puis lire ce qu'une preuve Lean ajoute au calcul (suppose Python et le calcul différentiel de base) | [SymPy-01-Expressions-Symboles](SymPy/SymPy-01-Expressions-Symboles-Python.ipynb) · [SymPy-05](SymPy/SymPy-05-Equation-Differentielle-Lineaire-Python.ipynb) | Licence | Python |
| 4 | [Lean](Lean/README.md) | Types dépendants, Curry-Howard, quantificateurs, tactiques, Mathlib4, preuve assistée par LLM ; puis des sous-séries qui lisent des formalisations de recherche | [Lean-01-Setup-Lean-Python](Lean/Lean-01-Setup-Lean-Python.ipynb) | Licence → Recherche | Lean (WSL) · Python · C# · Rust |
| 5 | [Argumentation](ArgumentAnalysis/README.md) | Analyse argumentative outillée sur le Tweety du socle : Toulmin, sophismes, sémantiques de Dung, JTMS, orchestration d'agents LLM validés par Tweety, puis garde-fous, export privé et protocole de débat (suppose les bases de Tweety et une clé d'API) | [Argumentation-00-Setup-Tweety-Python](ArgumentAnalysis/Argumentation-00-Setup-Tweety-Python.ipynb) | Licence | Python · C# · Rust |
| 6 | [Planners](Planners/README.md) | PDDL, recherche dans l'espace d'états, heuristiques et leur admissibilité prouvée en Lean, CP-SAT, planification temporelle et hiérarchique, LLM planificateur, mesure de la qualité des plans | [Planners-00-Setup-Python](Planners/00-Environment/Planners-00-Setup-Python.ipynb) | Licence | Python · C# · Rust |
| 7 | [SemanticWeb](SemanticWeb/README.md) | RDF, SPARQL, données liées, RDFS et OWL, SHACL, JSON-LD, RDF-Star, graphes de connaissances et GraphRAG, puis des standards composés entre eux | [SW-02-RDFBasics-Python](SemanticWeb/SW-02-RDFBasics-Python.ipynb) · [SW-01-Setup-CSharp](SemanticWeb/SW-01-Setup-CSharp.ipynb) | Découverte → Licence | Python · C# · Rust |
| 8 | [SmartContracts](SmartContracts/README.md) | Cryptographie, Solidity, standards de jetons, DeFi, gouvernance, tests et vérification, chaînes alternatives, déploiement réel | [SC-00-Cypherpunk-Origins-Python](SmartContracts/00-Foundations/SC-00-Cypherpunk-Origins-Python.ipynb) | Découverte → Licence | Python (Foundry) · C# · Rust |
| 9 | [SymbolicLearning](../ML/ApprentissageSymbolique/README.md) — série rangée sous ML | Apprentissage à partir de connaissances (AIMA 3e éd., ch. 19) : Version Space, EBL, programmation logique inductive, automates, neuro-symbolique ; puis la recherche récente — portes logiques différentiables, découverte d'équations, conjectures apprises (Python seul suffit pour commencer) | [SL-01-LogicalLearning-Python](../ML/ApprentissageSymbolique/SL-01-LogicalLearning-Python.ipynb) | Licence → Recherche | Python · C# · Lean |

Geometry se prend **à côté** de ce parcours, dès que Lean est abordé :

| Série | Ce qu'on y apprend | Ce qu'elle suppose | Porte d'entrée | Public | Noyau |
|---|---|---|---|---|---|
| [Geometry](../SciencesCalcul/Mathematiques/Geometry/README.md) | Démonstration automatique en géométrie : vérification probabiliste, bases de Gröbner, méthode de Wu, règles et algèbre, jusqu'au théorème prouvé au noyau Lean | la géométrie du lycée | [Geometry-01-From-Figure-To-Equation-Python](../SciencesCalcul/Mathematiques/Geometry/Geometry-01-From-Figure-To-Equation-Python.ipynb) | Découverte → Recherche | Python · C# |

### Les piles : Python, C#, Rust et Lean

La famille est couverte sur plusieurs piles, selon les formalismes. Python reste la pile de référence ; les jumeaux C# servent .NET Interactive, les jumeaux Rust le noyau evcxr, et Lean 4 porte les preuves. La table dit **où** chaque pile est présente ; le catalogue dit combien.

| Série | Python | C# / .NET | Rust | Lean 4 | Ce qui la porte |
|---|:---:|:---:|:---:|:---:|---|
| Tweety | ● | ● | — | ◐ | JPype et IKVM, ou réécritures sur la bibliothèque standard .NET ; laboratoires croisés et compagnon natif de Dung (05b) |
| SMT / Z3 | ● | ● | ◐ | — | z3-py, `Microsoft.Z3`, DSL Z3.Linq, crate `z3` (08, 11, 13, 13b, 17) |
| SymPy | ● | — | — | — | la bibliothèque `sympy` ; l'étape 5 dialogue avec un énoncé Lean lu dans le dépôt |
| Lean | ● | ◐ | ◐ | ● | preuves natives dans WSL et lakes ; compagnons Python ; jumeaux C# de l'annexe MIMO (19) et de Lean-20, Rust de 19c et de Lean-29 |
| Geometry | ● | ◐ | — | ◐ | Gröbner, Wu et Ritt en sympy ; DD-AR en C# (04) ; le fil rouge prouvé au noyau dans `geometry_lean` (05) |
| Argumentation | ● | ● | ◐ | — | pipeline Semantic Kernel multi-agents et Tweety ; jumeaux Rust de Toulmin, Dung, valeurs, classement et richesse formelle |
| Planners | ● | ● | ◐ | ◐ | PDDL et CP-SAT en Python ; jumeaux C# qui branchent les moteurs de production ; différentiel 5c en Rust ; $h^{+} \leq h^{*}$ en Lean (5b) |
| SemanticWeb | ● | ● | ◐ | — | dotNetRDF (C#), rdflib et pySHACL (Python), crates oxigraph (SW-03, SW-10) |
| SmartContracts | ● | ◐ | ◐ | ◐ | Solidity et Foundry pilotés depuis Python ; Nethereum (SC-03, SC-04) ; chaînes alternatives en Rust (SC-21 à SC-23) ; invariant ERC-20 en Lean (7c) |
| SymbolicLearning | ● | ● | — | ◐ | AIMA 3e éd., ch. 19 ; jumeaux C# qui ajoutent un pont vers un moteur de production ; compagnon PAC en Lean (01b) |

Légende : ● couverture large ; ◐ couverture partielle ou compagnon ; — absent.

## Approfondissements — les fils entre les séries

**Licence et recherche.** Un approfondissement de la famille ne se trouve pas dans une seule série : il suit un objet d'une série à l'autre. Les séries partagent des objets : un même énoncé y est calculé, prouvé, réutilisé ou mis en défaut. Les fils ci-dessous se suivent carnet par carnet, d'une série à l'autre.

| Fil | Où il passe | Ce qu'il montre |
|---|---|---|
| Dung, du raisonneur à la preuve | [Tweety-05](Tweety/Tweety-05-Abstract-Argumentation-Python.ipynb) → [Tweety-05b](Tweety/Tweety-05b-Argumentation-Lean.ipynb) → [Tweety-12](Tweety/Tweety-12-Grounded-Via-TweetyProject-Python.ipynb) ; [Argumentation-03](ArgumentAnalysis/Argumentation-03-Dung-AF-Semantics-Python.ipynb) ; [SW-15](SemanticWeb/SW-15-Coup-Argumentatif-Python.ipynb) | La même sémantique calculée par Tweety, prouvée au noyau Lean, rebouclée entre Python et Lean, réutilisée par le pipeline d'analyse, puis greffée dans un graphe RDF |
| Du solveur au certificat | [Tweety-05d](Tweety/Tweety-05d-Stable-Synthesis-Lean-Python.ipynb) ; [Lean-03b](Lean/Lean-03b-Formalized-Formal-Logic-Lean-Python.ipynb) ; [SW-16](SemanticWeb/SW-16-ProofCarryingOntologies-Python.ipynb) | Un résultat produit par Z3 ou par un raisonneur, puis vérifié par un organe indépendant : le noyau Lean, ou un checker découplé |
| Un invariant de conservation | [SC-07](SmartContracts/02-Solidity-Advanced/SC-07-Token-Standards-Python.ipynb) → [SC-07b](SmartContracts/02-Solidity-Advanced/SC-07b-ERC20-Invariant-Verification-Python.ipynb) → [SC-07c](SmartContracts/02-Solidity-Advanced/SC-07c-ERC20-Lean.ipynb) ; [VERIF](Lean/VERIF/README.md) | `Σ balances = totalSupply` observé sur des traces, puis prouvé dans `erc20_lean` et interrogé au noyau |
| Une figure, des garanties croissantes | [Geometry-01](../SciencesCalcul/Mathematiques/Geometry/Geometry-01-From-Figure-To-Equation-Python.ipynb) → [Geometry-05](../SciencesCalcul/Mathematiques/Geometry/Geometry-05-Pont-Formel-Python.ipynb) ; [Lean-38](../SciencesCalcul/Mathematiques/Geometry/Lean-38-Capstone-Geometry-Lean-Python.ipynb) | Le même théorème vérifié numériquement, démontré par l'algèbre, puis prouvé au noyau |
| Les heuristiques prouvées | [Planners-05](Planners/02-Classical/Planners-05-Heuristics-Python.ipynb) → [Planners-05b](Planners/02-Classical/Planners-05b-Lean-Relaxation-Lean.ipynb) ; [Search-03e](../Search/Part1-Foundations/Search-03e-AStar-Optimality.ipynb) | $h^{+} \leq h^{*}$ prouvé dans `planning_lean`, et l'optimalité de A* sous heuristique admissible |
| L'ordonnancement d'atelier | [Z3-08](SMT/Z3-API/Z3-08-Ordonnancement-Python.ipynb) ; [Z3-Linq2Z3 11](SMT/Z3-Linq2Z3/11_Job_Shop_Scheduling.ipynb) ; [Planners-07](Planners/03-Advanced/Planners-07-OR-Tools-Python.ipynb) | Le même problème posé à un solveur SMT, en Python puis en LINQ, et à CP-SAT |
| La révision de croyances | [Tweety-04](Tweety/Tweety-04-Belief-Revision-Python.ipynb) ; [Argumentation-06c](ArgumentAnalysis/Argumentation-06c-Revision-Croyances-Python.ipynb) | AGM dans la bibliothèque Java, puis appliquée par le pipeline d'analyse, avec les écarts réels du portage |
| Le graphe de connaissances | [SW-11](SemanticWeb/SW-11-KnowledgeGraphs-Python.ipynb) → [SW-12](SemanticWeb/SW-12-GraphRAG-Python.ipynb) ; [SL-08](../ML/ApprentissageSymbolique/SL-08-KnowledgeGraphs-ILP-Python.ipynb) ; [Argumentation-Onto-01](ArgumentAnalysis/Argumentation-Onto-01-AIF-OWL2-Python.ipynb) | Construire le graphe, l'interroger avec un LLM, en extraire des règles, y lire une ontologie argumentative |
| Le LLM propose, le symbolique vérifie | [Lean-08](Lean/Lean-08-Agentic-Proving-Python.ipynb) ; [Planners-10b](Planners/04-NeuroSymbolic/Planners-10b-LLM-Space-Reducer-Python.ipynb) ; [SL-09](../ML/ApprentissageSymbolique/SL-09-LLM-SymbolicLearning-Python.ipynb) et [SL-15](../ML/ApprentissageSymbolique/SL-15-LearnedConjectures-Solver-Python.ipynb) ; [Argumentation-08](ArgumentAnalysis/Argumentation-08-Capstone-Python.ipynb) | Le modèle génère une preuve, un espace réduit, une hypothèse ou une synthèse ; un prouveur, un solveur ou un oracle tranche |

### Chercher un contre-exemple avant de prouver

Prenez une règle de conservation et supposez qu’un état initial la respecte. Décrivez une transition autorisée, puis demandez dans [SMT](SMT/README.md) si l’état final peut violer la règle. Un modèle satisfaisant donne des valeurs concrètes à examiner. En cas d’insatisfiabilité, relisez le domaine encodé et vérifiez qu’une transition était bien possible. Avec [Lean](Lean/README.md), la même question devient le pas d’une induction. Pour conclure sur une suite arbitraire d’opérations, il reste à établir la propriété à l’initialisation. Avec les [planificateurs](Planners/README.md), on cherche au contraire une suite d’actions qui mène à un but donné.

### Du texte au raisonneur, où l’information s’est-elle perdue ?

Le [cas de deux débats](ArgumentAnalysis/Argumentation-03e-Perte-Structure-Dung-ASPIC-FOL-Python.ipynb) montre comment des raisonnements distincts peuvent aboutir au même graphe d’attaques. Une fois la distinction effacée, même un calcul exact sur le graphe donnera la même réponse. Pour faire le trajet en sens inverse, rattachez chaque nœud à un passage du texte et relevez les prémisses utilisées pour parvenir à la conclusion.

Le [graphe de connaissances du cursus](SemanticWeb/SW-11d-CurriculumGraph-Python.ipynb) permet un exercice voisin sur des données familières. On peut savoir à quelle série appartient un carnet et quels concepts sont prérequis pour d’autres. Pour répondre à « que devrais-je lire avant ce carnet ? », il faut encore une relation entre le carnet et les concepts qu’il mobilise. Examinez ce que donne la requête sur les faits fournis, puis sur le graphe enrichi par inférence. La validation de la forme des données, l’ajout de conséquences et la recherche d’une justification se laissent ainsi tester séparément.

## Sous-séries — découverte

**Découverte.** Chaque série se présente en trois temps : ce qu'elle apprend, son **parcours léger** (les numéros nus, qu'on peut enchaîner seuls) et ce qui l'**approfondit** (lettres, jumeaux dans un autre langage, compagnons Lean, lakes, sous-séries). Le détail notebook par notebook est dans le README de chaque série.

### Tweety — logiques et argumentation

[TweetyProject](https://tweetyproject.org/) est une bibliothèque Java de référence pour l'IA symbolique. On l'appelle depuis Python par JPype, et depuis C# par IKVM.

- **Parcours léger** — de 01 à 12 : installation (la chaîne JVM, JPype, JARs et solveurs externes), logiques propositionnelle et du premier ordre (02), logiques avancées — ontologies, modale, QBF, conditionnelle (03), révision de croyances avec MUS, MaxSAT et mesures d'incohérence (04), argumentation abstraite de Dung (05) puis structurée — ASPIC+, DeLP, ABA (06), cadres étendus (07), dialogues d'agents (08), préférences et vote (09), réseaux logiques de Markov (10), causalité de Pearl (11), et le bouclage de la sémantique fondée entre Python et Lean (12).
- **Laboratoires croisés Tweety–Lean** — un même énoncé exécuté par le raisonneur et certifié par le noyau : [02d](Tweety/Tweety-02d-FOL-Lab-Lean-Python.ipynb) (un syllogisme du premier ordre), [02e](Tweety/Tweety-02e-Preuves-Hilbert-Gentzen-Lean-Python.ipynb) (les calculs de preuve de Hilbert et de Gentzen), [02f](Tweety/Tweety-02f-Modal-Zoo-Lean-Python.ipynb) (un zoo modal certifié, des systèmes normaux de `K` à `S5`), [03b](Tweety/Tweety-03b-Modal-Lab-Lean-Python.ipynb) (les schémas modaux), [05e](Tweety/Tweety-05e-Propositional-Lab-Lean-Python.ipynb) (des formules-témoins propositionnelles).
- **Pour approfondir** — le compagnon natif [05b](Tweety/Tweety-05b-Argumentation-Lean.ipynb), qui prouve l'argumentation de Dung dans le lake `argumentation_lean` (l'extension fondée comme point fixe de Knaster–Tarski) ; [05d](Tweety/Tweety-05d-Stable-Synthesis-Lean-Python.ipynb), qui synthétise des extensions stables de la spécification à Z3 puis à Lean ; 02b et 02c (sémantique propositionnelle, premier ordre en .NET) ; 07b (sémantiques de classement et argumentation probabiliste).
- **Jumeaux C#** — presque chaque palier : des ports IKVM qui appellent la vraie bibliothèque Java depuis .NET, ou des réécritures sur la bibliothèque standard .NET (Dung, ASPIC+, dialogues, causalité). Quelques modules n'existent qu'en C# : Dung, QBF, logique modale, logiques conditionnelles, ASPIC+.
- [README de la série Tweety](Tweety/README.md)

Pour relier argumentation et contraintes, reprenez la [synthèse d’une extension stable](Tweety/Tweety-05d-Stable-Synthesis-Lean-Python.ipynb). Cherchez un ensemble sans attaque interne qui attaque chaque sommet extérieur. Les mêmes conditions servent à demander une réponse à Z3 et à écrire un vérificateur indépendant. Sur un cycle orienté à trois sommets, essayez de construire l’ensemble à la main. Le cas où il n’existe aucune réponse admissible fait partie du problème.

### SMT / Z3 — décider sous contraintes

Deux séries, deux façons d'utiliser le même solveur, qui traitent en grande partie les mêmes problèmes — ce qui rend la comparaison possible d'un langage à l'autre :

- **[Z3-API](SMT/Z3-API/README.md)** (Python, z3-py, API complète). **Parcours léger** : 01 à 20 (le numéro 07 est vacant), du premier `solve()` aux tactiques, chaînes, quantificateurs et preuves par réfutation, puis l'optimisation, l'ordonnancement d'atelier, les énigmes, l'arithmétique réelle, les cœurs insatisfiables, les tableaux, les vecteurs de bits, la planification de repas, les modes de résolution du sudoku, l'optimisation lexicographique (19) et une machine de Gödel qui ne se réécrit que sur preuve (20). Chaque numéro a son jumeau C# (`Microsoft.Z3`) ; 08, 11, 13, 13b, 17 et 18 ont aussi un jumeau Rust. **Pour approfondir** : 01b (style déclaratif), 13b (énumérer les sous-ensembles minimaux insatisfiables), l'arc 16b à 16e (planification de repas sur données réelles) ; le service HTTP [`gateway/`](SMT/Z3-API/gateway/README.md) sert le sudoku du carnet 02.
- **[Z3-Linq2Z3](SMT/Z3-Linq2Z3/README.md)** (C#, Z3.Linq, style déclaratif). **Parcours** de 01 à 20 : écrire un `Theorem<T>` et lire le verdict, choisir comment une collection est transmise au solveur, poser des grilles avec des tableaux, conduire un planificateur de repas d'une base jouet à un corpus réel, générer des témoins avec une bibliothèque d'automates symboliques (10), traiter les classiques de l'optimisation combinatoire, raisonner sur les entiers machine et les réels exacts, expliquer une contradiction ; enfin régler le solveur (19) et étendre la bibliothèque par des *rewriters* (20). Quand le DSL ne suffit plus, la série descend vers l'API .NET brute et met les deux écritures en regard.
- **Les bibliothèques du dossier** — Z3.Linq et Automata sont des sous-modules Git ; `Resharp/` porte un moteur d'expressions régulières compilé, en attente de son carnet d'accueil.
- [README de la famille SMT](SMT/README.md), qui croise numéro par numéro les sujets communs aux deux séries.

### SymPy — le calcul formel

- **Ce qu'elle apprend** — l'outil, pas un domaine : ce qu'une expression exacte représente, comment la réécrire et la résoudre, comment la dériver et l'intégrer, et comment un résultat exact passe au numérique ou vers une preuve. Les domaines qui s'en servent ont leur entrée sur le hub [Sciences et calcul](../SciencesCalcul/README.md).
- **Parcours** — un plan en huit étapes, dont deux sont écrites. [SymPy-01](SymPy/SymPy-01-Expressions-Symboles-Python.ipynb) pose les symboles et leurs hypothèses, oppose nombres exacts et flottants, substitue, évalue et lit l'arbre d'une expression. [SymPy-05](SymPy/SymPy-05-Equation-Differentielle-Lineaire-Python.ipynb) obtient la forme close d'une équation différentielle linéaire à coefficient périodique, la contrôle, mesure contre elle l'écart d'un solveur numérique, puis lit ce qu'un énoncé Lean certifie de la même classe d'équations.
- [README de la série SymPy](SymPy/README.md)

### Lean — la preuve formelle

- **Parcours léger** — le tutoriel, de 1 à 14. Les fondations (1 à 6) : installation, types dépendants, propositions et preuves (Curry-Howard), quantificateurs, mode tactique, Mathlib4. La preuve à l'ère des LLMs (7 à 10) : intégration LLM, preuve agentique, orchestration multi-agents, LeanDojo. Les premières grandes preuves (11 à 14) : réseaux de neurones vérifiés (TorchLean), théorème de sensibilité de Huang, contextualité de Kochen-Specker, finitude des dérivées de Brzozowski.
- **Pour approfondir le tutoriel** — [3b](Lean/Lean-03b-Formalized-Formal-Logic-Lean-Python.ipynb) (les formules de Tweety exécutées par le raisonneur et certifiées par le noyau, lake `formal_logic_lean`) ; 8b (le programme Erdős et le motif de la conjecture laissée ouverte dans Lean) ; 10b (LeanDojo v2 et le serveur Pantograph) ; 11b et 11c (les algorithmes de vérification en Python, puis l'escalier vers l'algèbre linéaire) ; 12b et 12c (la preuve de Huang et l'algèbre des représentations par produit tensoriel, exécutées au noyau dans `sensitivity_lean`) ; 13b à 13h (la borne de Tsirelson et sa saturation, l'indéterminisme, le théorème du libre arbitre, les corrélations de Bell, les mesures CGLMP, la composition de maps PPT, lake `conway_lean`) ; 14b (le lake `finiteness_lean`).
- **Chapitres** — au-delà de 14, chaque numéro ouvre un chapitre qui suppose le tutoriel : hommages à Grothendieck (15, visite visuelle ; 15b, monodromie et groupe fondamental) et à Conway (16 ; 16b, FRACTRAN au noyau), portail vers les nœuds (17), annexe de concentration pour la détection MIMO (19, puis en 19b à 19d la borne de Chernoff pour le canal binaire symétrique, comparée à Hoeffding et à Bernstein sur les mêmes instances, et l'inférence Beta-Binomial ; chacun a son jumeau C#, et 19c un jumeau Rust), compagnon d'un théorème de coloration d'arêtes de la série Search (27), structure complexe sur S⁶ (28), espaces de distributions (33), structures mathématiques finies (36), indépendance arithmétique certifiée par un paquet Lean externe consommé tel quel (42), puis la borne inférieure C(24,14,4) ≥ 20 sur un nombre de couverture, lue dans un lake consommateur épinglé sur son paquet amont et confrontée à son audit d'axiomes : une borne prouvée n'est pas un nombre de couverture déterminé ([43](Lean/Lean-43-Borne-Couverture-C24-14-4-Lean-Python.ipynb), lake [`covering_lean`](Lean/covering_lean/README.md)). Le numéro 18 vit dans la série Search : l'optimalité de A* sous heuristique admissible ([Search-03e](../Search/Part1-Foundations/Search-03e-AStar-Optimality.ipynb)).
- **Escaliers et sous-séries** — certains numéros sont des **escaliers** : un carnet du parcours principal qui survole une sous-série en une marche, puis y renvoie. La table ci-dessous les rassemble.
- **Contre-exemple** — [GROTH-08](Lean/Grothendieck/GROTH-08-Stacks-Enonce-Faux-Python.ipynb) construit un exemple en fractions exactes pour examiner les hypothèses d'un énoncé et distinguer calcul fini et question ouverte.
- **Fil transversal** — le README de la série propose aussi un itinéraire, [« Le charme et la marée »](Lean/README.md#fil-de-lecture---le-charme-et-la-marée-), qui traverse Geometry, Grothendieck, Serre 100 et Langlands.
- [README de la série Lean](Lean/README.md)

#### Les sous-séries de Lean

Chaque sous-série a son dossier, son README et son lake ; son arc interne va de l'énoncé lisible au lake interrogé par ses déclarations.

| Sous-série | Ce qu'on y apprend | Escalier depuis le parcours | Lake |
|---|---|---|---|
| [ANALYSE](Lean/Analyse/README.md) | Des formalisations de recherche en analyse : Sendov, *Analysis I*, PFR et ses primitives, KLS, pavage apériodique, Euler et Navier–Stokes | [Lean-20](Lean/Lean-20-Capstone-Digestions-Tao-Python.ipynb) · [C#](Lean/Lean-20-Capstone-Digestions-Tao-CSharp.ipynb) | `kls_lean` et lakes externes cités |
| [MIMO](Lean/MIMO/README.md) | La détection MIMO par flips de coordonnées : budget de descente, seuil `2·log N`, frontière de ce que le lake établit | [Lean-21](Lean/Lean-21-Capstone-MIMO-Python.ipynb) | `mimo_lean` |
| [Galois](../SciencesCalcul/Mathematiques/Galois/README.md) | Le problème inverse de Galois pour le groupe de Mathieu M₂₃, exposé avec son lake en entier | îlot à une entrée : [GALOIS-03](../SciencesCalcul/Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb) | `galois_lean` |
| [Grothendieck](Lean/Grothendieck/README.md) | Le langage grothendieckien dans Mathlib — catégories, cribles, topologies, faisceaux, schémas —, un atelier, un compagnon natif, les groupes formels, puis la capacité : la dimension de Gelfand-Kirillov mesurée comme exposant de croissance, le théorème du trou, et la quantité que sa preuve formelle introduit, avec ses deux bornes de croissance sous le noyau ([GROTH-07](Lean/Grothendieck/GROTH-07-Capacity-Python.ipynb) et son [compagnon Lean](Lean/Grothendieck/GROTH-07-Capacity-Lean.ipynb)) | [Lean-15](Lean/Lean-15-Lean-Grothendieck-Visuel-Python.ipynb) (visite visuelle) | `grothendieck_lean`, `formal_groups_lean`, `gkdim_lean` |
| [Langlands](../SciencesCalcul/Mathematiques/Langlands/README.md) | Formes modulaires, Moonshine et invariant j, opérateurs de Hecke : chaque identité calculée dans une sortie | [Lean-29](Lean/Lean-29-Capstone-Langlands-Python.ipynb) · [Rust](Lean/Lean-29-Capstone-Langlands-Rust.ipynb) | `hecke_lean` |
| [Serre 100](Lean/Serre100/README.md) | La distillation : un énoncé de Serre rendu calculé dans une sortie, prouvé en Lean quand Mathlib le permet, et exerçable | [Lean-37](Lean/Lean-37-Capstone-Serre100.ipynb) | `serre100_lean` |
| [Riemann 200](../SciencesCalcul/Mathematiques/Riemann200/README.md) | Le même geste sur les textes fondateurs de Riemann, pour son bicentenaire | pas d'escalier dédié | `riemann200_lean` |
| [Nœuds](Lean/Noeuds/README.md) | Le nœud de Conway et la question de sa sliceness, les invariants calculés puis le lake interrogé par ses déclarations ; enfin des descentes vers la géométrie hyperbolique des complémentaires, la dynamique des tresses (avec un jumeau C#), les empilements de cercles et leur convergence vers la carte conforme, mise en regard de la carte de Riemann 200 (en Python et en C#), et les feuilletages | [Lean-16](Lean/Lean-16-Conway-Homme-et-Oeuvre-Lean-Python.ipynb), puis le portail [Lean-17](Lean/Lean-17-Conway-Bridge-to-Knots-Python.ipynb) | `knot_lean` |
| [Jeu de la Vie](Lean/JeuDeLaVie/README.md) | La règle B3/S23 au noyau Lean, les motifs et les canons, un translateur synthétisé par énumération SAT, la correction de Hashlife | [Lean-39](Lean/Lean-39-Capstone-GOL.ipynb) | `conway_lean` |
| [VERIF](Lean/VERIF/README.md) | Des propriétés exhibées plutôt que déclarées : invariant de conservation ERC-20, cibles de calibration du prouveur, fiabilité d'un certificat formel, cohérence et témoin de Dutch book, calculabilité et diagonalisation, FairBot et théorème de Löb | îlots sans escalier commun | `erc20_lean`, `calibration_lean`… |
| [LINEAR](../SciencesCalcul/Mathematiques/AlgebreLineaire/README.md) | L'algèbre linéaire marche par marche en carnets natifs : espaces vectoriels, applications linéaires, noyau, image et théorème du rang | [Lean-11c](Lean/Lean-11c-Escalier-Algebre-Lineaire.ipynb) | `linear_lean` (noyau `lean4-wsl-linear`) |
| [Geometry](../SciencesCalcul/Mathematiques/Geometry/README.md) | La série Geometry, décrite juste après | [Lean-38](../SciencesCalcul/Mathematiques/Geometry/Lean-38-Capstone-Geometry-Lean-Python.ipynb) | `geometry_lean` |

### Geometry — démontrer en géométrie

Rangée dans `SciencesCalcul/Mathematiques/Geometry/`, la série se lit seule. Un même théorème, le milieu de l'hypoténuse équidistant des trois sommets, traverse des méthodes de plus en plus fortes.

- **Parcours léger** — 01 à 05 :
  - [01](../SciencesCalcul/Mathematiques/Geometry/Geometry-01-From-Figure-To-Equation-Python.ipynb) (Découverte) : on vérifie le théorème numériquement (Schwartz–Zippel) ;
  - [02](../SciencesCalcul/Mathematiques/Geometry/Geometry-02-From-Equation-To-Proof-Python.ipynb) (Licence) : on le démontre exactement par bases de Gröbner, en traitant les non-dégénérescences par saturation ;
  - [03](../SciencesCalcul/Mathematiques/Geometry/Geometry-03-Wu-Method-Python.ipynb) (Licence) : on le redémontre par la méthode de Wu, qui fait apparaître ces conditions explicitement ;
  - [04](../SciencesCalcul/Mathematiques/Geometry/Geometry-04-DD-AR-Python.ipynb) · [jumeau C#](../SciencesCalcul/Mathematiques/Geometry/Geometry-04-DD-AR-CSharp.ipynb) (Licence) : on le prouve par règles (DD) puis par l'algèbre (AR), le duo symbolique des prouveurs géométriques récents — et un énoncé faux y est réfuté deux fois ;
  - [05](../SciencesCalcul/Mathematiques/Geometry/Geometry-05-Pont-Formel-Python.ipynb) (Recherche) : le pont formel — le fil rouge prouvé au noyau dans le lake `geometry_lean`, confronté au même théorème décidé par Gröbner, et ce que chacune des deux méthodes garantit réellement.
- **Pour approfondir** — les accrétions : [02b](../SciencesCalcul/Mathematiques/Geometry/Geometry-02b-Saturation-Nullstellensatz-Python.ipynb) (saturation $I{:}g^\infty$ et Nullstellensatz à cofacteurs vérifiés), [03b](../SciencesCalcul/Mathematiques/Geometry/Geometry-03b-Ritt-Decomposition-Python.ipynb) (le théorème du papillon et la décomposition de Ritt, avec le bord dégénéré où l'énoncé est muet et non faux) et [04b](../SciencesCalcul/Mathematiques/Geometry/Geometry-04b-IMO-AG-30-Python.ipynb) (IMO-AG-30, la revanche de la méthode de Wu).
- **Escalier** — [Lean-38](../SciencesCalcul/Mathematiques/Geometry/Lean-38-Capstone-Geometry-Lean-Python.ipynb), dans la série Geometry, monte le même fil rouge par marches de garantie croissante et lit `geometry_lean` en consommateur.
- [README de la série Geometry](../SciencesCalcul/Mathematiques/Geometry/README.md) : programme gradué (Epic #17544) et état.

### Argumentation — le pont avec les LLMs

Le dossier s'appelle encore `ArgumentAnalysis/`, mais la série s'appelle Argumentation.

- **Parcours léger** — 00 à 11 : installation de Tweety, modèle de Toulmin, détection de sophismes, sémantiques de Dung, dialogues protocolisés, vérification formelle, JTMS, orchestration d'agents, capstone (une baseline LLM seule comparée au pipeline complet), puis garde-fous (09), export privé (10) et protocole de débat sous l'angle de la sécurité (11). Jumeaux C# pour 01, 03, 04 et 06 ; jumeaux Rust pour 01 et 03.
- **Pour approfondir** — les lettres, rangées sous le numéro qu'elles prolongent : schémas de Walton (01b), cartes Argumentum (02b), argumentation par valeurs (03b), sémantiques de classement (03c), cadres dialectiques abstraits à trois valeurs (03d), base de connaissances d'un débat (04b), routage multi-backend (05b), matrice de richesse formelle (05c), ATMS et conflits (06b), révision de croyances AGM (06c), complaisance auditée d'un modèle servi (06d), canaux de communication et modes d'orchestration (07b, 07c), exécution en batch, interface, restitution en trois actes, profil d'argument et synthèse multidimensionnelle (08b à 08f).
- **Sous-séries** — l'**Observatoire** (Obs-01 à Obs-04) transforme un corpus daté en graphe AIF puis en cadre de Dung, et le réutilise dans une étude pré-inscrite ; le **socle ontologique** (Onto-01 à Onto-03) lit l'ontologie Argumentum en OWL 2, la compare à son CSV canonique et explore le thésaurus SKOS des vertus argumentatives. S'y ajoutent la gouvernance multi-agents, les règles symboliques de sophismes et un travail de groupe sur les contre-arguments ASPIC.
- La démonstration agentique d'origine est conservée dans [`_archive/`](ArgumentAnalysis/_archive/README.md) ; elle ne fait plus partie du parcours actif.
- [README de la série Argumentation](ArgumentAnalysis/README.md)

Dans le [calcul formel](SymPy/README.md), simplifier une fraction peut faire disparaître de l’écriture la valeur où le dénominateur s’annulait. Dans la [preuve formelle](Lean/README.md), cette condition revient comme hypothèse d’un énoncé. Ce passage de l’exemple à l’énoncé explique la place de la [géométrie](../SciencesCalcul/Mathematiques/README.md) et de l’algèbre dans les deux parcours. Le guide de mathématiques organise les problèmes par objet étudié. Celui de Lean apprend à construire et à inspecter la démonstration, jusqu’à retrouver les hypothèses admises par les théorèmes qu’elle utilise.

### Planners — planification automatique

- **Parcours léger** — 00 (installation), puis 01 à 13 par parties : fondations (introduction, PDDL, espace d'états), planification classique (Fast Downward, heuristiques, domaines de l'IPC), approches avancées (CP-SAT, planification temporelle, HTN, et la mesure de ce que la qualité d'un plan doit à son heuristique en 13), neuro-symbolique (LLM planificateur, Unified Planning, *Learning to Plan*). Les sous-dossiers `00-Environment` à `04-NeuroSymbolic` suivent ce découpage, chacun avec son README.
- **Jumeaux C#** — de 01 à 09, puis 11 et 13 : chaque jumeau refait d'abord la notion en C# pur, puis branche un moteur de production (Fast Downward, OR-Tools, `unified-planning` par pont vers CPython).
- **Pour approfondir** — [5b](Planners/02-Classical/Planners-05b-Lean-Relaxation-Lean.ipynb) (la preuve de $h^{+} \leq h^{*}$ dans le lake `planning_lean`, vérifiée au noyau), [5c](Planners/02-Classical/Planners-05c-Differentiel-Atteignabilite-Python.ipynb) (différentiel d'atteignabilité, en Python, C# et Rust), [10b](Planners/04-NeuroSymbolic/Planners-10b-LLM-Space-Reducer-Python.ipynb) (le LLM ne résout rien : il réduit l'espace que le solveur explorera).
- [README de la série Planners](Planners/README.md)

### SemanticWeb — le web de données

- **Parcours léger** — SW-01 à SW-13 : installation et RDF, opérations sur les graphes, SPARQL, données liées (DBpedia, Wikidata, requêtes fédérées), RDFS, OWL 2 et ses profils, puis SHACL, JSON-LD, RDF-Star, graphes de connaissances, GraphRAG et comparatif de raisonneurs OWL. Les fondations SW-01 à SW-07 sont écrites en C# (dotNetRDF), avec un miroir Python (rdflib, owlready2) au même numéro ; à partir de SW-08, la série passe en Python, avec un jumeau C# au même numéro. Un lecteur Python-only suit donc les miroirs, puis la suite.
- **Extensions** — SW-14 à SW-16 composent les standards : [SW-14](SemanticWeb/SW-14-Coup-Ontologique-Python.ipynb) étend un vocabulaire comme un diff de graphe jugé par SHACL, [SW-15](SemanticWeb/SW-15-Coup-Argumentatif-Python.ipynb) greffe un graphe d'argumentation AIF qui fait basculer l'extension fondée de Dung, [SW-16](SemanticWeb/SW-16-ProofCarryingOntologies-Python.ipynb) livre une inférence avec un certificat qu'un checker indépendant vérifie. Chacune a son jumeau C#.
- **Analyser le graphe** — [SW-11b](SemanticWeb/SW-11b-Analyse-Graphe-Python.ipynb) transforme une vue RDF en graphe NetworkX, extrait un sous-graphe par SPARQL et compare degré, PageRank et centralité d'intermédiarité : une conversion donne une autre vue des données, avec ses gains et ses pertes.
- **Mesurer la qualité d'un graphe** — [SW-11c](SemanticWeb/SW-11c-GraphQuality-Python.ipynb) mesure la complétude propriété par propriété, les contrôles de cohérence et les statistiques structurelles d'un Knowledge Graph — sur un graphe de référence, puis sur un graphe volontairement amputé et corrompu.
- **Le cursus comme graphe** — [SW-11d](SemanticWeb/SW-11d-CurriculumGraph-Python.ipynb) projette le catalogue du dépôt en RDF et interroge en SPARQL la hiérarchie des sous-séries et les prérequis entre concepts ; la qualification des carnets sur deux axes passe un contrat SHACL, qu'un graphe volontairement cassé fait refuser, et le graphe s'expose comme un service de consultation.
- **L'atelier du Knowledge Graph** — [SW-11e](SemanticWeb/SW-11e-KGWorkshop-Python.ipynb) construit un graphe complet sur les jeux vidéo, pose kglab au-dessus d'un graphe rdflib pour lire les résultats SPARQL en DataFrame, enrichit un graphe étudiants/cours sans le reconstruire et repart d'un domaine libre avec un graphe musical.
- **Jumeaux Rust** — [SW-03](SemanticWeb/SW-03-GraphOperations-Rust.ipynb) (opérations de graphes) et [SW-10](SemanticWeb/SW-10-RDFStar-Rust.ipynb) (RDF-Star, avec un moteur SPARQL en mémoire), sur les crates oxigraph.
- [SW-08](SemanticWeb/SW-08-SHACL-Rust.ipynb) valide un contrat SHACL ; [SW-13](SemanticWeb/SW-13-Reasoners-Rust.ipynb) compare les raisonneurs disponibles et leurs limites ; [SW-14](SemanticWeb/SW-14-Coup-Ontologique-Rust.ipynb) compose validation SHACL, inférence OWL et provenance RDF pour une extension d'ontologie.
- [README de la série SemanticWeb](SemanticWeb/README.md)

### SmartContracts — logique exécutable sur blockchain

- **Parcours léger** — de SC-00 à SC-27 par parties : origines et installation, Solidity fondamental, Solidity avancé (standards de jetons, DeFi, DAO, abstraction de compte, assistance LLM), tests Foundry, fuzzing et vérification formelle, cryptographie (preuves à divulgation nulle, chiffrement homomorphe, vote vérifiable), chaînes alternatives (Vyper, XRP, Bitcoin Script, Move sur Sui, Solana avec Anchor), déploiement réel, projet final et un épilogue sur la dette et l'irréversibilité (SC-27). Le README de la série propose des parcours plus courts : Solidity intensif, cryptographie, chaînes alternatives, sécurité d'abord.
- **Pour approfondir** — 2b (bac à sable institutionnel), 7b et 7c (l'invariant de conservation ERC-20 observé sur des traces, puis prouvé au noyau dans le lake `erc20_lean`), 8b (le MEV et les fournisseurs de liquidité hors chaîne : frais, perte non permanente, sandwich, backrun).
- **Jumeaux** — en C# pour [SC-03](SmartContracts/01-Solidity-Foundation/SC-03-Solidity-Basics-CSharp.ipynb) et [SC-04](SmartContracts/01-Solidity-Foundation/SC-04-Functions-State-CSharp.ipynb) (Nethereum, `solc`, chaîne Anvil locale) ; en Rust pour [SC-21](SmartContracts/05-Alternative-Chains/SC-21-Move-Sui-Rust.ipynb), [SC-22](SmartContracts/05-Alternative-Chains/SC-22-Solana-Anchor-Rust.ipynb) et [SC-23](SmartContracts/06-Real-World/SC-23-Cross-Chain-Rust.ipynb), dont les sorties sont calées sur celles du carnet Python.
- [README de la série SmartContracts](SmartContracts/README.md)

Un [planificateur](Planners/README.md) et un [contrat exécutable](SmartContracts/README.md) décrivent tous deux des changements d’état. Dans le premier, rejouez les actions proposées par une politique ou un modèle de langage et vérifiez les préconditions avant chaque transition. Dans le second, tenez le livre des soldes et de la quantité de jetons en circulation. Un transfert qui conserve le total peut encore être effectué par la mauvaise personne. La conservation et l’autorisation requièrent deux propriétés distinctes.

### SymbolicLearning — apprendre à partir de connaissances

Rangée dans `ML/ApprentissageSymbolique/`, la série se lit seule ; elle reste l'étape 9 du parcours de la famille.

- **Parcours léger** — SL-01 à SL-11 suivent le chapitre 19 d'AIMA (3e éd.) jusqu'au capstone : Version Space, apprentissage guidé par la connaissance (EBL, RBL), apprentissage par la pertinence, programmation logique inductive (FOIL), résolution inverse et Progol, moteurs ILP modernes (Aleph, Metagol, Popper, ∂ILP), logique différentiable, ILP sur un graphe de connaissances RDF, LLM proposeur d'hypothèses vérifiées, apprentissage actif d'automates (L* d'Angluin), pipeline neuro-symbolique de bout en bout. SL-12 à SL-15 prolongent vers la recherche : portes logiques différentiables, diagnostic DISCOVER de structures TPR émergentes, découverte d'équations avec AI Feynman, conjectures apprises qu'un solveur CP-SAT prend comme point de départ.
- **Pour approfondir** — 01b (l'apprentissage PAC formellement, lake `learning_theory_lean` exécuté au noyau), 12b (synthèse logique spectrale : Fourier booléen, poids ternaires, routage par Sinkhorn), 12c (une reproduction qui ne confirme pas le gain mesuré pour Sinkhorn), 13b (les mêmes états cachés relus par un auto-encodeur à dictionnaire creux). Le README de la série ajoute une note de lecture du chapitre 19 et une séance de restitution qui rassemble les exercices par question de discussion.
- **Jumeaux C#** — de SL-01 à SL-06, puis SL-08, SL-10 et 12b : chacun reprend les algorithmes de son carnet Python et ajoute un pont vers un moteur de production ou un solveur de référence.
- [README de la série SymbolicLearning](../ML/ApprentissageSymbolique/README.md)

### Hors série

- [OR-tools-Stiegler](OR-tools-Stiegler.ipynb) (C#) : le problème du régime de Stigler, programmation linéaire avec OR-Tools.

### Organisation du dossier

```
SymbolicAI/
├── Tweety/              # TweetyProject (Python/JPype, C#/IKVM, labos Lean), lake argumentation_lean
├── SemanticWeb/         # RDF, SPARQL, OWL, SHACL, graphes de connaissances (C#, Python, Rust)
├── Lean/                # tutoriel, chapitres et escaliers ; lakes *_lean
│   ├── Analyse/  Galois/  Geometry/  Grothendieck/  JeuDeLaVie/  LINEAR/
│   └── Langlands/  MIMO/  Noeuds/  Riemann200/  Serre100/  VERIF/
├── SMT/
│   ├── Z3-API/          # z3-py, jumeaux C# et Rust, service gateway/
│   ├── Z3-Linq2Z3/      # Z3.Linq (C#)
│   ├── Z3.Linq/  Automata/   # sous-modules Git
│   └── Resharp/         # moteur d'expressions régulières compilé
├── Planners/            # 00-Environment … 04-NeuroSymbolic, lake planning_lean
├── SmartContracts/      # 00-Foundations … 06-Real-World, lake erc20_lean
├── ArgumentAnalysis/    # série Argumentation ; Observatoire, socle ontologique, _archive/
└── OR-tools-Stiegler.ipynb
```

La série Geometry vit dans `SciencesCalcul/Mathematiques/Geometry/`, à côté de son lake `geometry_lean`.

La série SymbolicLearning vit dans `ML/ApprentissageSymbolique/` : l'apprentissage à partir de connaissances est rangé sous la série ML. Elle reste l'étape 9 du parcours ci-dessus, et ses carnets gardent leur préfixe `SL-`.

## Installation — pratique, tous niveaux

**Pratique.** Chaque série décrit son installation complète ; cette section donne ce qui est commun et ce que chaque noyau exige.

### Python — toutes les séries

```bash
# Python 3.10+
pip install jupyter ipykernel
```

| Série | Paquets principaux |
|---|---|
| Tweety | `jpype1 python-sat clingo z3-solver` |
| SemanticWeb | `rdflib pyshacl owlready2 kglab` |
| SMT / Z3 | `z3-solver` |
| Planners | `ortools unified_planning` |
| SmartContracts | `py-solc-x web3` (solc est installé par py-solc-x) |
| Argumentation | `semantic-kernel jpype1` |
| SymbolicLearning | bibliothèque standard pour l'essentiel ; dépendances par notebook listées dans le README de la série |
| Geometry | `sympy numpy matplotlib` |
| SymPy | `sympy numpy scipy matplotlib` |

### Java — Tweety et Argumentation

Aucune installation système : `Tweety-01-Setup-Python` télécharge un JDK 17 portable dans `Tweety/jdk-17-portable/` (sans droits administrateur) et les JARs TweetyProject depuis Maven Central dans `Tweety/libs/`. Les outils externes (Clingo, SPASS, EProver) vont dans `Tweety/ext_tools/`, non versionné. En ligne de commande : `python Tweety/scripts/download_tweety_tools.py --all`. Argumentation réutilise ce même JDK.

Deux points d'attention :

- `asp-1.30.jar` et `rpcl-1.30.jar` sont absents de Maven Central pour la version 1.30. Ce n'est pas bloquant : les notebooks gèrent leur absence.
- Un JAR de 0 octet ou d'environ 554 octets est un téléchargement raté : le récupérer à la main depuis `https://repo1.maven.org/maven2/org/tweetyproject/`.

### .NET — les jumeaux C#

```bash
dotnet tool install -g Microsoft.dotnet-interactive --version 1.0.712001
dotnet interactive jupyter install
```

> **Windows** : si `dotnet-interactive.exe` est bloqué (Win32Exception 4551), exécuter `Set-ExecutionPolicy -Scope CurrentUser RemoteSigned` dans PowerShell, puis relancer.
>
> **macOS / Linux** : la politique d'exécution ne s'applique pas. Installation complète du poste : [setup-linux-macos.md](../../docs/reference/setup-linux-macos.md).

Les dépendances viennent par NuGet dans les carnets eux-mêmes : `Microsoft.Z3` pour les jumeaux de Z3-API, Nethereum pour ceux de SmartContracts (avec `solc` et une chaîne Anvil locale), dotNetRDF pour SemanticWeb, IKVM pour les ports Tweety. Z3-Linq2Z3 référence les bibliothèques déployées des sous-modules de `SMT/` : les initialiser avec `git submodule update --init`.

### Rust — les jumeaux Rust

Les jumeaux Rust s'exécutent sous le noyau evcxr (`rust`) ; installation et dépendances système dans [kernels-runtime.md](../../docs/reference/kernels-runtime.md#rust-notebooks-rust-via-evcxr). Ceux de SMT s'appuient sur la bibliothèque Z3 du poste (crate `z3`), ceux de SemanticWeb sur les crates oxigraph.

### WSL — Lean, et quelques outils

- **Lean** : WSL est obligatoire, les notebooks Lean ne fonctionnent pas sous Windows natif (SIGPIPE, chemins). `Lean-01-Setup-Lean-Python` installe elan, Lean 4 et `lean4_jupyter` dans WSL. Les preuves natives tournent sur les kernels `lean4` / `lean4-wsl` (et `lean4-wsl-linear` pour la sous-série LINEAR), certains compagnons Python sur `python3-wsl`, les autres sur un noyau Python natif. Le noyau exact de chaque notebook est dans le README de la série.
- **Planners** : Fast Downward s'installe dans WSL ou par Docker.
- **SymbolicLearning** : Popper et SWI-Prolog (SL-04, SL-06) demandent un noyau Linux ou WSL.

### Foundry — SmartContracts

Foundry s'installe dans WSL (`curl -L https://foundry.paradigm.xyz | bash`, puis `foundryup`). Avant d'exécuter SC-3 à SC-10, lancer la chaîne locale `anvil --host 0.0.0.0`. Le fichier `SmartContracts/.env` porte `ANVIL_RPC`, la clé LLM de SC-11 et, pour SC-24 et SC-25, une clé de testnet dans `DEPLOYER_PRIVATE_KEY` : un texte d'exemple non hexadécimal y fait échouer `hexstr_to_bytes`.

### Clés d'API

Elles vivent dans un fichier `.env` non versionné, jamais dans un notebook.

| Série | Notebooks | Variable |
|---|---|---|
| Lean | 7 à 10 | `OPENAI_API_KEY` (OpenRouter) |
| Argumentation | la plupart | `OPENAI_API_KEY`, et `OPENAI_BASE_URL` pour OpenRouter ; configuration complète dans le README de la série |
| Planners | 10, 10b | une clé d'API de modèle de langage ; sans elle, le raisonnement se lit mais les appels n'aboutissent pas |
| SmartContracts | SC-11 | `LLM_API_KEY` |
| SymbolicLearning | SL-09, SL-11 | clé OpenRouter facultative ; un simulateur déterministe prend le relais sans elle |
| SemanticWeb | SW-12 | facultative |

### Outils externes

| Outil | Usage | Séries |
|---|---|---|
| **JPype** | pont Java/Python | Tweety, Argumentation |
| **IKVM** | bibliothèques Java appelées depuis .NET | Tweety (C#) |
| **PySAT** | solveurs SAT natifs | Tweety |
| **Clingo** | Answer Set Programming | Tweety, SymbolicLearning |
| **SPASS / EProver** | prouveurs de théorèmes | Tweety, Argumentation |
| **Z3** | solveur SMT | SMT, Tweety |
| **Z3.Linq** | contraintes écrites comme des requêtes LINQ | SMT |
| **elan / Lean 4** | assistant de preuve | Lean, et les compagnons des autres séries |
| **Mathlib4** | bibliothèque mathématique Lean | Lean |
| **Semantic Kernel** | orchestration LLM | Argumentation, Lean |
| **OR-Tools** | optimisation, CP-SAT | Planners, SymbolicLearning, OR-tools-Stiegler |
| **Fast Downward** | planification PDDL | Planners |
| **dotNetRDF** | RDF/SPARQL .NET | SemanticWeb |
| **rdflib / pySHACL** | RDF/SPARQL et validation SHACL en Python | SemanticWeb |
| **oxigraph** | RDF et SPARQL en Rust | SemanticWeb |
| **sympy** | calcul formel, bases de Gröbner | Geometry |
| **Solidity / solc** | contrats intelligents | SmartContracts |
| **Foundry** | tests Solidity, chaîne locale anvil | SmartContracts |
| **Nethereum** | Ethereum depuis C# | SmartContracts |
| **evcxr** | noyau Jupyter Rust | les jumeaux Rust |

## Pour aller plus loin — recherche

**Recherche.** Deux lectures restent quand les séries sont connues : ce que la famille dessine une fois ses séries mises bout à bout, et les familles voisines qui reprennent ses outils.

### Ce que la famille dessine

Les séries ne sont pas des sujets indépendants : elles forment un **pipeline du raisonnement symbolique**, du représentationnel au certifié. On représente la connaissance (Tweety, SemanticWeb), on raisonne dessus (argumentation, révision de croyances, décision par Z3), on prouve quand la certitude est exigée (Lean), on décide et on agit (Planners, SmartContracts), on apprend à partir de connaissances (SymbolicLearning), et on relie le tout aux LLMs (Argumentation).

On peut réunir ces savoir-faire dans un même projet. Par exemple, demander à un modèle de relever les objections d’un débat, les formaliser dans Tweety, puis vérifier un ensemble d’arguments proposé par un solveur. Les compagnons Lean (Tweety-05b et laboratoires croisés, Planners-5b, SC-07c, SL-01b, Geometry-05) montrent comment énoncer et prouver une propriété du modèle retenu. Les branches de Lean et les séries mathématiques associées prolongent cette démarche jusqu’à des résultats de recherche, dont on peut examiner les dépendances dans les projets sources.

À l'ère des modèles statistiques opaques, l'IA symbolique apporte ce que les LLMs ne garantissent pas : un raisonnement vérifiable, explicable et certifié. Chaque série montre un point de jonction concret avec le neuronal : GraphRAG dans SemanticWeb, les prouveurs assistés par LLM dans Lean, le LLM réducteur d'espace dans Planners, le capstone et les conjectures apprises de SymbolicLearning, le pipeline d'Argumentation et ses garde-fous.

Dans [l’interpréteur de Lean-45](Lean/Lean-45-Specification-Executable-Interpreteur-Certifie-Lean-Python.ipynb), deux descriptions d’un calcul sont reliées par une preuve. Les exécutions comparées sur des programmes concrets permettent de tester le raccord avec une implémentation. Pour lire la conclusion, retrouvez de quel côté intervient la limite du nombre de pas. Un calcul interrompu faute de budget laisse ouverte la question de sa terminaison.

### Vers les autres familles

- [Search](../Search/README.md) et [Sudoku](../Sudoku/README.md) : résolution par contraintes et SAT ; plusieurs carnets y appellent Z3 ou les automates symboliques, et l'optimalité de A* y est prouvée en Lean.
- [GameTheory](../GameTheory/README.md) : choix social, théorie des jeux, formalisations Lean.
- [Probas](../Probas/README.md) : programmation probabiliste avec Infer.NET.
- La [lecture transversale](../../docs/cadrage/grothendieckian-lens.md) relie ces séries par une même grille : changement de représentation et niveaux de certification.

## Ressources — tous niveaux

**Tous niveaux.**

### Références académiques

| Domaine | Référence | Où dans la famille |
|---|---|---|
| IA symbolique (général) | Russell & Norvig, *AIMA* 4e éd., ch. 7-12 | recherche, logique, planification |
| Apprentissage symbolique | Russell & Norvig, *AIMA* 3e éd., ch. 19 (*Knowledge in Learning*) ; la 4e éd. ne reprend pas ce chapitre — son ch. 19 est *Learning from Examples* | SymbolicLearning (série rangée sous `ML/ApprentissageSymbolique/`) |
| Théorie des jeux, choix social | Osborne & Rubinstein, *A Course in Game Theory* (1994) | GameTheory, formalisations Lean |
| Logiques formelles | Enderton, *A Mathematical Introduction to Logic* (2001) | Tweety, Lean |
| Argumentation | Dung, « On the Acceptability of Arguments » (1995) | Tweety-5, Argumentation |
| Argumentation structurée | Modgil & Prakken, « The ASPIC+ Framework » (2014) | Tweety-06 |
| Révision de croyances | Alchourrón, Gärdenfors & Makinson, « On the Logic of Theory Change » (1985) | Tweety-4 |
| Web sémantique | Berners-Lee et al., « The Semantic Web », *Scientific American* (2001) | SemanticWeb |
| RDF/SPARQL | W3C, *RDF 1.1 Primer* | SemanticWeb |
| Planification automatique | Ghallab, Nau & Traverso, *Automated Planning: Theory and Practice* (2004) | Planners |
| Planification PDDL | Helmert, « The Fast Downward Planning System » (2006) | Planners-4 |
| Lean 4 | de Moura & Ullrich, « The Lean 4 Theorem Prover » (2021) | Lean |
| Mathlib | The Mathlib Community, « The Lean Mathematical Library » (2020) | Lean-6 |
| Contrats intelligents | Buterin, *Ethereum White Paper* (2014) | SmartContracts |
| Vérification formelle | Appel, « Verification of a Cryptographic Primitive: SHA-256 » (2015) | SC-14 |
| Divulgation nulle | Ben-Sasson et al., « Scalable Zero Knowledge » (2014) | SC-15 |

### Ressources en ligne

| Ressource | URL |
|---|---|
| TweetyProject | https://tweetyproject.org/ |
| Theorem Proving in Lean 4 | https://leanprover.github.io/theorem_proving_in_lean4/ |
| Documentation Mathlib4 | https://leanprover-community.github.io/mathlib4_docs/ |
| LeanDojo | https://leandojo.readthedocs.io/ |
| OR-Tools | https://developers.google.com/optimization |
| Z3 Prover | https://github.com/Z3Prover/z3 |
| dotNetRDF | https://dotnetrdf.org/ |
| Fast Downward | https://www.fast-downward.org/ |
| Documentation Solidity | https://docs.soliditylang.org/ |
| W3C RDF 1.1 Primer | https://www.w3.org/TR/rdf11-primer/ |
| Foundry Book | https://book.getfoundry.sh/ |

### Activités associées

Les activités [Heuristiques de la satisfaction de contraintes](../GenAI/activites/Activites-Vulgarisation.md#2-heuristiques-de-la-satisfaction-de-contraintes) et [Heuristiques de la planification](../GenAI/activites/Activites-Vulgarisation.md#5-heuristiques-de-la-planification) renvoient directement aux solveurs de cette série (Z3, Choco, Tweety, planificateurs).

### Questions fréquentes

#### Qu'est-ce que l'IA symbolique et pourquoi l'étudier à l'ère des LLMs ?

L'IA symbolique repose sur la **manipulation explicite de symboles et de règles** (logique, ontologies, planification, contrats) plutôt que sur l'apprentissage statistique. Les LLMs sont puissants mais opaques : ils ne garantissent pas la correction logique, ne peuvent pas vérifier formellement un résultat, et hallucinent. L'IA symbolique apporte ce que les modèles statistiques ne fournissent pas : un raisonnement **vérifiable, explicable et certifié**. Les deux paradigmes sont complémentaires, et l'avenir est neuro-symbolique.

#### Quelle est la différence entre Tweety et Z3 ?

**TweetyProject** est une bibliothèque Java de logique formelle (propositionnelle, premier ordre, modale, argumentation, révision de croyances), utilisée depuis Python par JPype. **Z3** est un solveur SMT qui automatise la résolution de problèmes logiques sous contraintes. Tweety sert à comprendre les sémantiques, Z3 à prouver ou infirmer des propriétés. Les deux se rencontrent dans [Tweety-05d](Tweety/Tweety-05d-Stable-Synthesis-Lean-Python.ipynb), où Z3 génère des extensions stables que Lean certifie.

#### Comment installer l'environnement Tweety ?

Ouvrez `Tweety-01-Setup-Python.ipynb` : il télécharge le JDK 17 portable et les JARs TweetyProject. En ligne de commande : `python Tweety/scripts/download_tweety_tools.py --all`. Les dépendances Python sont `jpype1 requests tqdm clingo z3-solver python-sat`.

#### Par quelle série commencer si je n'ai pas de JDK ?

SemanticWeb (en Python), SMT, Planners, SymbolicLearning, Geometry et Lean n'utilisent pas Java. Tweety et Argumentation passent par JPype, mais avec un JDK portable téléchargé par le notebook d'installation, sans installation système ni droits administrateur. En évitant les notebooks C#, on peut suivre toute la famille en Python.

#### Pourquoi Tweety utilise-t-il JPype plutôt que des implémentations Python natives ?

TweetyProject couvre des domaines où il n'existe pas d'équivalent Python mature : argumentation structurée, dialogues d'agents, logiques épistémiques, révision de croyances. JPype appelle directement les JARs Java depuis Python, sans réimplémentation ; les notebooks gèrent le pont de façon transparente via `tweety_init.py`.

#### Quelle est la différence entre les notebooks C# et Python de SemanticWeb ?

Les paliers SW-01 à SW-07 sont écrits en C# avec dotNetRDF ; leurs miroirs Python, au même numéro (`SW-02-RDFBasics-Python` à `SW-07-OWL-Python`), couvrent les mêmes notions avec rdflib et owlready2. À partir de SW-08, la série passe en Python (pySHACL, kglab), avec un jumeau C# au même numéro. Les concepts (RDF, SPARQL, OWL, SHACL) sont les mêmes dans les deux piles : si vous n'avez pas besoin de .NET, le chemin Python suffit.

#### Que sont les jumeaux C# et Rust ?

Un jumeau reprend le carnet de même numéro dans un autre langage ; il figure sur la même ligne des tables, jamais parmi les approfondissements. Les jumeaux C# s'exécutent sous .NET Interactive ; beaucoup réécrivent d'abord l'algorithme en C# pur avant d'appeler le moteur de production. Les jumeaux Rust s'exécutent sous evcxr ; pour plusieurs d'entre eux, un registre de conformité (`scripts/notebook_tools/rust_conformance.d/`) cale leurs sorties sur celles du carnet Python.

#### Qu'est-ce qu'un lake, et qu'est-ce qu'un compagnon natif ?

Un **lake** est un projet Lean 4 construit par `lake` : il porte les définitions et les preuves d'un sujet. Un **compagnon natif** est un carnet exécuté sous un noyau Lean (`lean4-wsl`) qui importe le lake et interroge ses déclarations, par `#check` et `#print axioms` : le noyau vérifie ce que le carnet principal raconte. Un compagnon `-Lean-Python` pilote Lean depuis Python, ou illustre la théorie sans la prouver.

#### Comment exécuter les notebooks Lean sans GPU ni installation système ?

Les notebooks Lean tournent dans WSL, sans GPU. `Lean-01-Setup-Lean-Python.ipynb` installe elan (le gestionnaire de toolchains Lean) et `lean4_jupyter`. Les preuves natives utilisent les kernels Lean 4 ; les notebooks LLM et prouveur (7 à 10) tournent sur `Python 3 (WSL)` et demandent une clé d'API.

#### Peut-on étudier les SmartContracts sans blockchain réelle ?

Oui, c'est l'approche de la série. **Anvil** (Foundry) simule une chaîne Ethereum locale en une commande (`anvil --host 0.0.0.0`, sous WSL). Les notebooks SC-3 à SC-10 y déploient et testent leurs contrats, sans ether réel ni testnet. Les notebooks plus théoriques explorent leurs concepts (preuves à divulgation nulle, DeFi, DAO, cross-chain) en Python et Solidity, sans déploiement. Seuls SC-24 et SC-25 (déploiement réel) demandent une clé de testnet.

### Les comptes

Nombre de notebooks par série, noyaux et maturité : le bloc `CATALOG-STATUS` en tête de ce fichier, et le [catalogue du dépôt](../../COURSE_CATALOG.generated.md). Ils sont régénérés par la CI ; aucune prose de ce README ne les recopie.

## Licence

**Tous niveaux.** Les notebooks sont distribués sous licence MIT, comme le précise [LICENSE](../../LICENSE) à la racine du dépôt ; les bibliothèques et outils tiers (TweetyProject, Z3, Mathlib, OR-Tools, Fast Downward…) gardent la licence de leur projet d'origine.

---

*Version 1.6.0 — Décembre 2026*

**Dernière mise à jour** : 2026-12-01
