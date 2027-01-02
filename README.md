# CoursIA

**Apprendre l'intelligence artificielle par la pratique, des fondements théoriques aux applications avancées.**

CoursIA est un ensemble de cours d'intelligence artificielle en français. Il est fait d'exercices, de projets et de carnets Jupyter, des pages qui mêlent explications, programmes et résultats. Vous y apprenez à représenter un problème, à programmer une solution et à vérifier ce qu'elle permet de conclure. Selon le sujet, on vérifie par un contre-exemple, un essai sur des données nouvelles, une simulation ou une preuve.

Le cours s'adresse aux étudiants, aux enseignants et aux développeurs ; lire un peu de Python suffit pour entrer dans la plupart des séries. Il va de la recherche et des contraintes au raisonnement formel, aux probabilités et à la théorie des jeux. L'apprentissage automatique, y compris par renforcement, prépare au traitement des langues, à l'IA générative et au trading algorithmique. D'autres séries apprennent à comprimer une information, modéliser une épidémie, choisir des sites sur une carte, dessiner les symétries du plan ou traduire une règle de droit en contraintes. Des parcours de recherche portent sur la preuve mécanisée, l'évaluation des modèles et l'émergence causale dans leurs représentations internes.

Les carnets utilisent Python, C# (avec .NET Interactive), Rust (avec evcxr) et Lean 4, un langage de preuve. Beaucoup existent en **jumeaux** : même problème et même progression dans plusieurs langages, pour distinguer l'idée de son écriture. Une bonne part du cours fonctionne sur une machine ordinaire, sans clé d'API ni carte graphique (GPU) ; les autres séries annoncent leurs besoins d'entrée.

<p align="center">
  <a href="docs/film-du-depot/README.md"><img src="docs/film-du-depot/arbre-par-langage.jpg" alt="Arbre des carnets de CoursIA : treize séries partent du centre, chaque point est un carnet, coloré selon son langage" width="760"></a>
</p>

*L'arbre des carnets. Chaque point est un carnet, chaque branche une série ou un de ses dossiers, et la couleur dit le langage. Une grappe de plusieurs couleurs réunit le plus souvent des jumeaux. [Comment le lire, et le film de sa croissance](docs/film-du-depot/README.md#larbre-des-carnets).*

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)

> **Catalogue vivant.** Le nombre de carnets par série, leur statut (READY, DEMO) et leur maturité (PRODUCTION, BETA) sont dans **[`COURSE_CATALOG.generated.md`](COURSE_CATALOG.generated.md)**, produit automatiquement. Cette page donne la vue d'ensemble pédagogique.

**Dans cette page :**

- **Où cliquer d'abord** : [essayer un premier carnet](#commencer-ici), [ouvrir un environnement sans rien installer](#démarrer-sans-rien-installer), [choisir une série](#cartographie-rapide-du-dépôt), [suivre un parcours](#parcours-recommandés)
- **Comprendre le projet** : [Ce qui distingue le curriculum](#ce-qui-distingue-le-curriculum), [Philosophie pédagogique](#philosophie-pédagogique)
- **Les séries** : [Search](#search----algorithmes-de-recherche-et-optimisation), [Sudoku](#sudoku----résolution-multi-paradigme), [SymbolicAI](#symbolicai----raisonnement-formel), [Probas](#probas----programmation-probabiliste), [GameTheory](#gametheory----théorie-des-jeux), [ML](#ml----machine-learning) et [RL](#rl----apprentissage-par-renforcement), [NLP](#nlp----du-mot-aux-modèles-du-langage), [GenAI](#genai----ia-générative) et [Symmetry](#symmetry----art-génératif-de-symétrie), [QuantConnect](#quantconnect----trading-algorithmique), [IIT](#iit----théorie-de-linformation-intégrée), [SciencesCalcul](#sciencescalcul----mathématiques-biologie-droit-et-géographie), [CaseStudies](#casestudies----études-de-cas-interdisciplinaires), [cross-series](#cross-series----applications-transverses), puis [préparer une synthèse](#préparer-une-synthèse-de-fin-de-parcours)
- **Dans SciencesCalcul** : [Mathématiques](#mathématiques), [Physique](#physique----des-modèles-aux-calculs-vérifiables), [Biologie](#biologie), [Informatique](#informatique), [Complexity](#complexity----théorie-de-la-complexité), [Compression](#compression----représenter-linformation-à-moindre-coût), [Droit](#droit), [Géographie](#géographie)
- **Référence technique** : [Structure du dépôt](#structure-du-dépôt), [Mise en route](#mise-en-route), [Configuration](#configuration), [Kernels Jupyter](#kernels-jupyter), [Docker](#infrastructure-docker), [Scripts](#scripts-et-validation), [Langues](#langues), [Contribution](#contribution)

---

## Commencer ici

### Choisir une première expérience

Choisissez une question. Les carnets sont enregistrés avec leurs résultats : vous pouvez les lire dans votre navigateur sans rien exécuter.

| Question de départ | Premier carnet | Ce qu'on y apprend |
|---|---|---|
| Comment un programme trouve-t-il son chemin ? | [Un aspirateur, un taquin et un itinéraire](MyIA.AI.Notebooks/Search/Part1-Foundations/Search-01-StateSpace-Python.ipynb) | Choisir les informations à garder dans un état et reconstruire une suite d'actions. |
| Comment savoir si une solution est la seule ? | [L'audit de grilles de Sudoku](MyIA.AI.Notebooks/Sudoku/Sudoku-20-CorpusAudit-Python.ipynb) | Distinguer une grille valide, un puzzle à solution unique et un puzzle facile pour un solveur donné. |
| Un solveur logique peut-il se tromper ? | [Quatre façons de résoudre un problème de logique](MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-05d-Quatre-Bras-LLM-Solveur-Python.ipynb) | Séparer ce que le solveur garantit, la déduction, de ce qui reste à contrôler, la traduction de l'énoncé. |
| Une information exacte vaut-elle le prix qu'on la paie ? | [La décision de souscription](MyIA.AI.Notebooks/Probas/DecisionTheory/Actuariat/Actuariat-05-Valeur-Info-Souscription-Python.ipynb) | Calculer ce qu'un examen peut changer à une décision, puis tenir compte de son coût. |
| Existe-t-il une règle de vote sans défaut ? | [Le théorème d'Arrow soumis à un solveur](MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-04-Computational-Aggregation-SAT-Z3-Python.ipynb) | Écrire des exigences comme des contraintes, puis en retirer une pour qu'une règle existe. |
| Comment un modèle situe-t-il un objet dans une image ? | [Détecter un centre et reconstruire une boîte](MyIA.AI.Notebooks/ML/Vision/CV-04b-Detection-AnchorFree-From-Scratch-Python.ipynb) | Mesurer l'effet d'une erreur de localisation à données et protocole fixés. |
| Comment vérifier la source d'une réponse générée ? | [Retrouver les passages utiles](MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-01-Hands-On-Grounding-Python.ipynb) | Séparer la sélection des documents du travail de rédaction du modèle. |
| Une stratégie gagnante est-elle bonne, ou chanceuse ? | [La validité d'un backtest](MyIA.AI.Notebooks/QuantConnect/CSharp/QC-12b-Validite-Backtests-CSharp.ipynb) (C#) | Mesurer combien de fois une stratégie sans avantage paraît gagnante quand on en essaie plusieurs. |

Pour une première séance, lisez l'énoncé et prévoyez le résultat avant de regarder la sortie. Ouvrez ensuite le carnet dans Jupyter, changez une hypothèse et relancez le calcul. À deux, comparez les raisonnements derrière vos prévisions.

### Démarrer sans rien installer

[![Ouvrir dans GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json)

Ce bouton ouvre le dépôt dans GitHub Codespaces, un environnement de travail en ligne. L'image est [déjà construite](.devcontainer/devcontainer.json) : un carnet Python, C# ou Rust s'y exécute dès l'ouverture.

- **Noyaux présents** (les programmes qui exécutent les cellules) : `python3`, `.net-csharp`, `.net-fsharp`, `.net-powershell` et `rust`.
- **Lean 4, à la demande** : `sh docker-configurations/notebook-runner/coursia_lean_install.sh`. Absente de l'image en ligne à cause de sa taille (environ 3,5 Go), cette chaîne s'installe dans votre espace de travail, où il lui faut 6 Go libres.
- **Quota** : c'est celui de votre compte. Un compte GitHub personnel inclut chaque mois 120 heures-cœur, soit 60 heures sur la machine à 2 cœurs de ce bouton, et 15 Go de stockage. La facturation s'applique ensuite : fermez le Codespace après usage.

Sans compte ou sans quota, une seule commande suffit si vous avez Docker. Cette [image](docker-configurations/notebook-runner/README.md) contient déjà Lean :

```bash
docker run -p 8888:8888 ghcr.io/jsboige/coursia-learning:latest
```

Ouvrez ensuite `http://localhost:8888`. JupyterLab demande un jeton de connexion, affiché dans le journal du conteneur.

### Installer sur votre machine

Suivez [Mise en route](#mise-en-route) : prérequis, installation rapide, puis ce que demande chaque série. Ouvrez ensuite le carnet `Setup` ou `Environment` de la série choisie, quand elle en a un. Pour vérifier votre poste, lancez `python scripts/notebook_tools/curriculum/learner_preflight.py --parcours local` (ou `dotnet`, ou `genai`) : le script nomme ce qui manque et n'installe rien.

### De la lecture d'un carnet à un cours complet

À la première visite, allez jusqu'à une décision que vous pourriez prendre vous-même : le mouvement à essayer dans le taquin, l'examen à demander en assurance, le passage à citer pour justifier une réponse.

Pour apprendre la méthode, ouvrez le README de la série : il donne les notions dans l'ordre et ce qu'on peut garder pour une seconde lecture. Pour construire un cours, le [guide des notebooks](MyIA.AI.Notebooks/README.md) relie les familles, propose des travaux pratiques et indique où confronter un calcul à une preuve.

### Choisir sa vitesse de lecture

Une série ne se lit pas en entier, fichier après fichier. La numérotation des carnets distingue **trois vitesses**, à choisir série par série :

| Vitesse | Ce qu'on lit | Comment le reconnaître |
|---|---|---|
| **Parcours principal** | les carnets à **numéro nu** (`01`, `02`, `03`…), dans l'ordre | chacun porte un concept et ne suppose que ce qui le précède ; ensemble, ils couvrent l'essentiel |
| **Approfondissement** | les carnets à **lettre** (`02b`, `02c`…) | la lettre creuse le carnet dont elle porte le numéro : formalisation, variante, résultat plus récent |
| **Recherche** | les sections « Pour aller plus loin » des README | une piste à ouvrir après le parcours |

Au premier passage, ne lisez que les numéros nus ; revenez ensuite aux lettres des sujets qui vous ont retenu. Les jumeaux partagent leur numéro, et le nom du fichier finit par le langage (`-Python`, `-CSharp`, `-Rust`, `-Lean`) : choisissez celui qui vous convient.

Une **sous-série** a son propre parcours, et son README annonce sa forme. Un **sous-domaine** est aussi accessible que la série mère : on y entre quand son sujet apparaît. Un **banc de recherche** prolonge le parcours principal et se termine par un projet.

Les README adoptent progressivement cet ordre, sous-séries en dernier, et indiquent le public de chaque section : Découverte, Licence ou Recherche.

### Choisir son principe de navigation

| Vous cherchez… | Ouvrez | Ce que vous y trouvez |
|---|---|---|
| une série, à votre vitesse | [Séries de notebooks](#séries-de-notebooks) | une présentation, puis son README ; c'est la lecture par défaut |
| un fil à travers les séries | [PARCOURS.md](PARCOURS.md) | des itinéraires narratifs et des parcours par métier, avec public, durée et résultat concret ; les listes de carnets par domaine y sont des **vues du catalogue** |
| ce que permet votre matériel | [Parcours par équipement](https://jsboige.github.io/CoursIA/docs/parcours.html) | trois niveaux : Python seul ; .NET et Lean ; GenAI complet, avec Docker et GPU |
| l'inventaire | [Catalogue](COURSE_CATALOG.generated.md) | tous les carnets, leur statut et leur maturité |
| une référence technique | [docs/](docs/README.md) | infrastructure, validation, contribution |
| l'histoire du projet | [Ce que le dépôt a produit, et comment](docs/cadrage/cout-visible-production-jetons.md) | la production, la consommation et le chemin d'une tâche, de l'issue à la fusion |

---

## Cartographie rapide du dépôt

Chaque famille est un dossier de `MyIA.AI.Notebooks/`, et son nom mène à sa présentation dans cette page. WSL est le système Linux intégré à Windows.

| Famille | Ce qu'on y apprend | Langages | Pour commencer |
|---|---|---|---|
| [Search](#search----algorithmes-de-recherche-et-optimisation) | Trouver un chemin, un planning ou un optimum : BFS, A*, contraintes (CSP), métaheuristiques. **La meilleure entrée pour débuter.** | Python, C#, Rust, Lean | Python |
| [Sudoku](#sudoku----résolution-multi-paradigme) | Comparer de nombreuses méthodes sur un seul problème, en application de Search. | Python, C#, Rust, Lean | Python |
| [SymbolicAI](#symbolicai----raisonnement-formel) | Déduire, argumenter, planifier et prouver : Lean, Tweety, Semantic Web, Smart Contracts, Planners, SMT, Argument Analysis, CLIPS, SymPy. | Python, C#, Lean, Rust | Python ; .NET, Java ou WSL selon la sous-série |
| [Probas](#probas----programmation-probabiliste) | Représenter l'incertitude avec Infer.NET, PyMC et Pyro, puis décider. | C#, Python, Lean, Rust | Python 3.12, ou .NET |
| [GameTheory](#gametheory----théorie-des-jeux) | Calculer des équilibres de Nash et concevoir des règles (*mechanism design*). Sous-séries Dynamics, Coalitions, Metajeux, SocialChoice et MultiAgentRL. | Python, C#, Rust, Lean | Python ou .NET |
| [ML](#ml----machine-learning) | Entraîner et évaluer un modèle : ML.NET, réseaux de neurones, vision, apprentissage symbolique, agents d'analyse (Google ADK). | Python, C#, Rust, Lean | Python ou .NET |
| [RL](#rl----apprentissage-par-renforcement), dans ML | Apprendre par essais et récompenses, du bandit au post-entraînement des grands modèles de langage : DQN, PPO, SAC, GRPO, DPO. | Python, C#, Rust | Python |
| [NLP](#nlp----du-mot-aux-modèles-du-langage) | Traiter une langue, du mot aux modèles du langage : spaCy, CRF, word2vec. | Python, C#, Rust | Python |
| [GenAI](#genai----ia-générative) | Produire texte, images, son, vidéo et 3D, puis bâtir une application : Semantic Kernel et son portage vers Microsoft Agent Framework, Aspire, Vibe Coding. | Python, C#, Rust | Python ; clé d'API, Docker ou GPU selon le groupe |
| [Symmetry](#symmetry----art-génératif-de-symétrie), dans GenAI | Dessiner les groupes de symétrie du plan : frises, pavages, rosaces. | Python | Python |
| [QuantConnect](#quantconnect----trading-algorithmique) | Écrire une stratégie de trading et juger son essai sur le passé (*backtest*) : cours, stratégies testées, entraînement de modèles. | Python, C#, Lean, Rust | un compte gratuit pour les backtests ; Python pour la recherche autonome |
| [IIT](#iit----théorie-de-linformation-intégrée) | Mesurer l'information intégrée de Tononi avec PyPhi ; suivre des trajectoires causales, du tri au modèle de langage (ICT). | Python, C#, Rust, Lean | un Python 3.9 réservé à PyPhi |
| [SciencesCalcul](#sciencescalcul----mathématiques-biologie-droit-et-géographie) | Contrôler un calcul en mathématiques, physique, biologie, informatique, droit et géographie. | Python, C#, Rust, Lean | Python |
| [Physique](#physique----des-modèles-aux-calculs-vérifiables), dans SciencesCalcul | Équation de Burgers, théories de jauge, intégrales de Feynman, information quantique. | idem | idem |
| [Complexity](#complexity----théorie-de-la-complexité), dans SciencesCalcul | Comparer le coût de vérifier et celui de chercher : P/NP, #P, algorithmique en ligne. | idem | idem |
| [Compression](#compression----représenter-linformation-à-moindre-coût), dans SciencesCalcul | Représenter l'information à moindre coût : Huffman (optimalité prouvée en Lean), LZ77, ANS, MDL. | idem | idem |
| [CaseStudies](#casestudies----études-de-cas-interdisciplinaires) | Assembler plusieurs méthodes : diagnostic, planification, énergie, audit d'algorithme. | Python, C#, Rust | Python |
| [cross-series](#cross-series----applications-transverses) | Réutiliser des briques communes : appariement de CV, agents, évaluation et livraison, métadonnées, traduction (i18n). | Python, C#, Rust | Python, après une ou deux séries |

SymbolicAI, GenAI et SciencesCalcul sont les familles les plus vastes. Les projets de preuve en Lean 4 accompagnent les carnets de leur série. [`translations/`](translations/README.md) contient le corpus de traduction, et [Structure du dépôt](#structure-du-dépôt) détaille tous les dossiers.

### Pourquoi ces matières se retrouvent-elles dans le même cours ?

Une école organise des ateliers le même après-midi. Les salles ont une capacité, certains enseignants interviennent deux fois, les élèves ont des préférences et personne ne sait combien viendront. Selon ce que l'on confie au programme, le problème change de famille :

| L'école demande de… | Le problème à poser | Où l'étudier |
|---|---|---|
| proposer un horaire réalisable | Représenter salles, créneaux et incompatibilités ; si deux exigences se contredisent, retrouver lesquelles. | [Contraintes](MyIA.AI.Notebooks/Search/Part2-CSP/README.md), [ordonnancement](MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-04-JobShopScheduling-Python.ipynb), [SMT](MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/README.md) |
| distribuer les places | Arbitrer entre l'efficacité, la stabilité et la sincérité des vœux. | [Coalitions](MyIA.AI.Notebooks/GameTheory/Coalitions/README.md), [choix social](MyIA.AI.Notebooks/GameTheory/SocialChoice/README.md) |
| anticiper les absences | N'utiliser que l'information connue à l'inscription, et tester sur une autre promotion. | [ML](MyIA.AI.Notebooks/ML/DataScienceWithAgents/README.md), [Probas](MyIA.AI.Notebooks/Probas/README.md) |
| ouvrir ou non une séance de plus | Comparer le coût d'une salle vide à celui des refus, puis chiffrer ce que vaut une confirmation. | [Théorie de la décision](MyIA.AI.Notebooks/Probas/DecisionTheory/README.md) |
| expliquer une affectation | Retrouver la règle et les faits ; distinguer une priorité réglementaire d'une préférence. | [SymbolicAI](MyIA.AI.Notebooks/SymbolicAI/README.md), [recherche documentaire](MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/README.md) |
| réviser le programme en cours de journée | Tenir compte des désistements et des annonces déjà faites. | [Planification](MyIA.AI.Notebooks/SymbolicAI/Planners/README.md), [RL](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/README.md) |

L'école est un exemple inventé ; les carnets posent les mêmes questions sur d'autres cas, du planning d'infirmiers à l'admission dans une formation. D'une ligne à l'autre, la question change : un bon prédicteur d'absences ne dit rien, à lui seul, de l'effet d'un rappel.

### Graphe des prérequis entre séries

Une flèche signifie « plus facile après ». L'ordre est conseillé, sans être obligatoire.

```mermaid
flowchart LR
    Search(["Search<br/>algorithmes de recherche"]) --> Sudoku(["Sudoku<br/>résolution multi-paradigme"])
    Search --> Complexity(["Complexity<br/>vérifier, trouver"])
    Search --> ML(["ML<br/>pipeline supervisé"])
    ML --> RL(["RL<br/>apprentissage par expérience"])
    ML --> GenAI(["GenAI<br/>IA générative"])
    ML --> QuantConnect(["QuantConnect<br/>trading algorithmique"])
    Probas(["Probas<br/>incertitude & décision"]) --> GameTheory(["GameTheory<br/>agents interactifs"])
    GameTheory --> RL
    Search --> CaseStudies(["CaseStudies<br/>systèmes hybrides"])
    SymbolicAI(["SymbolicAI<br/>logique, planners, SMT, Lean"]) --> CaseStudies
    Probas --> CaseStudies

    %% color: explicite -- sans lui, libelle clair sur fond clair en mode sombre GitHub (#15022) ; ton parfois plus fonce que le stroke (le stroke en couleur de texte rendrait infer illisible) : ne pas harmoniser
    classDef track fill:#f5f5f5,stroke:#333,stroke-width:1px,color:#333;
    class Search,Sudoku,Complexity,ML,RL,Probas,GameTheory,SymbolicAI,CaseStudies,GenAI,QuantConnect track;
```

Deux itinéraires s'y lisent : Search → ML, sans service externe, et Probas → GameTheory. Ils se rejoignent sur RL, qui reprend les algorithmes du premier et les agents en interaction du second. Sudoku est une feuille de Search : on y rejoue ses méthodes, et d'autres, sur un seul problème, et aucune autre série ne la suppose connue. NLP, Symmetry, IIT et les autres disciplines de SciencesCalcul s'ouvrent directement par leur premier carnet.

#### Une seconde lecture : la construction d'*AIMA*

On peut aussi ranger les séries dans l'ordre où un agent apprend à représenter ce qu'il sait. C'est le plan du manuel de Russell et Norvig, *Artificial Intelligence: A Modern Approach* (AIMA, 4e édition). À chaque étage correspond ici une série, ou une partie de série :

```mermaid
flowchart LR
    A1(["1 · Search<br/>exploration, heuristiques"]) --> A2(["2 · Search, partie 2<br/>satisfaction de contraintes"])
    A2 --> A3(["3 · SymbolicAI<br/>connaissances, logique, planification"])
    A3 --> A4(["4 · Probas<br/>incertitude, modèles graphiques"])
    A4 --> A4b(["5 · Décision<br/>théorie de la décision"])
    A4b --> A5(["6 · GameTheory<br/>décision multi-agent"])
    A1 -.-> AP(["Apprentissage<br/>ML · RL"])
    A2 -.-> AP
    A3 -.-> AP
    A4 -.-> AP
    A4b -.-> AP
    A5 -.-> AP
    A2 --> SU(["Sudoku<br/>pour s'exercer"])

    %% color: explicite -- sans lui, libelle clair sur fond clair en mode sombre GitHub (#15022) ; ton parfois plus fonce que le stroke (le stroke en couleur de texte rendrait infer illisible) : ne pas harmoniser
    classDef stage fill:#f5f5f5,stroke:#333,stroke-width:1px,color:#333;
    classDef learn fill:#eef4ff,stroke:#333,stroke-width:1px,stroke-dasharray:4 3,color:#333;
    class A1,A2,A3,A4,A4b,A5 stage;
    class AP learn;
    class SU stage;
```

| Étage d'*AIMA* | Série | Ce que la série y apporte |
|---|---|---|
| Recherche (*Part II, Problem-solving*) | **Search** | L'exploration d'un espace d'états et les heuristiques qui la guident. |
| Contraintes (*Part II*, chapitre 6) | **Search, partie 2** | La [programmation par contraintes](MyIA.AI.Notebooks/Search/Part2-CSP/README.md) : écrire les règles, propager, puis confier le modèle à un solveur. Pour s'exercer, [`Sudoku-06-AIMA-CSP`](MyIA.AI.Notebooks/Sudoku/Sudoku-06-AIMA-CSP-Python.ipynb) reprend le cadre du livre sur une grille. |
| Connaissances (*Part III, Knowledge, Reasoning, and Planning*) | **SymbolicAI** | Logique, graphes de connaissances, planification, solveurs SMT, preuves Lean. |
| Incertitude (*Part IV, Uncertain Knowledge and Reasoning*) | **Probas** | Réseaux bayésiens, modèles graphiques, causalité. |
| Décision (*Part IV*, chapitres 16 et 17) | **Probas/DecisionTheory** | D'une croyance chiffrée à une action : utilité espérée, valeur de l'information, décisions en séquence (MDP). |
| Filtrage collaboratif | **Probas/Recommenders** | L'inférence des préférences à partir d'une matrice de notes incomplète — l'incertitude sur un score n'est pas un désaccord entre clics et jugements. |
| Décision à plusieurs (*Part IV*, chapitre 18) | **GameTheory** | Des agents dont les choix dépendent les uns des autres. |
| Apprentissage, à chaque étage | **ML**, **RL** | Un modèle entraîné sur des exemples, une stratégie apprise par l'expérience. |

Les liens pointillés rappellent que l'apprentissage sert à chaque étage : on peut apprendre une heuristique, un modèle d'incertitude ou une stratégie de jeu. [L'itinéraire AIMA](docs/curriculum/aima-walk.md) suit le manuel en exécutant les carnets ; [la carte chapitre par chapitre](docs/cadrage/aima-armature.md) signale aussi ce que le dépôt ne couvre pas, comme la robotique.

---

## Parcours recommandés

| Parcours | Les étapes | Il faut |
|---|---|---|
| **Démarrer sans service externe** | Search introduit l'exploration, les heuristiques et les contraintes. Complexity distingue le coût de vérifier une solution de celui d'en trouver une. ML.NET passe à l'apprentissage supervisé. En option, Sudoku compare plusieurs méthodes sur un problème constant. | une machine ordinaire, sans clé d'API ; .NET pour les carnets C# |
| **Raisonner sous incertitude et en interaction** | Probas représente l'incertitude et apprend à décider. GameTheory ajoute des agents dont les choix dépendent les uns des autres. RL apprend ces stratégies par l'expérience. | Python, ou .NET pour une grande partie |
| **Construire une IA vérifiable** | SymbolicAI relie logique, graphes de connaissances, planification, solveurs SMT et preuves Lean. CaseStudies les réemploie dans des systèmes hybrides complets. | Python ; .NET, Java ou WSL selon la sous-série |
| **Déployer des modèles et des agents** | ML, GenAI et QuantConnect vont de l'entraînement à l'orchestration, au backtest et au déploiement. | selon le volet, clé d'API, Docker, GPU ou cloud QuantConnect |
| **Explorer les frontières de recherche** | Preuves formelles, modèles financiers entraînés avec plusieurs graines de hasard, post-entraînement des modèles de langage, IIT et ICT. Les résultats publiés, positifs ou négatifs, sont réfutables. | selon le sujet, Lean ou un GPU |

Itinéraires carnet par carnet : [PARCOURS.md](PARCOURS.md). Choix selon votre machine : [parcours par équipement](https://jsboige.github.io/CoursIA/docs/parcours.html).

### Choisir une suite selon ce que l'on veut comprendre

**Vous programmez déjà.** Résolvez une petite instance à la main et gardez-la pour contrôler le programme. [Sudoku](MyIA.AI.Notebooks/Sudoku/README.md) vous fera changer de représentation, puis lire [la preuve](MyIA.AI.Notebooks/Sudoku/sudoku_lean/README.md) qui justifie un geste aussi simple que rayer un chiffre. Si le coût du calcul vous intéresse, passez de [Search](MyIA.AI.Notebooks/Search/README.md) aux modèles de calcul d'[Informatique](MyIA.AI.Notebooks/SciencesCalcul/Informatique/README.md).

**Vous venez d'une discipline scientifique.** [SciencesCalcul](MyIA.AI.Notebooks/SciencesCalcul/README.md) part de ses objets : une chaîne de résidus, une onde, une carte, une succession de contrats, une figure de géométrie. Chacun donne une raison d'énumérer, de simuler ou de démontrer. Lisez d'abord les hypothèses du modèle.

**Vous développez une application.** Dans [CaseStudies](MyIA.AI.Notebooks/CaseStudies/README.md), repérez la décision que le système doit aider à prendre et les conséquences d'une erreur. Travaillez ensuite le composant en cause : un classement appris ([ML](MyIA.AI.Notebooks/ML/README.md)), une contrainte de sécurité ([SymbolicAI](MyIA.AI.Notebooks/SymbolicAI/README.md)), un passage à retrouver ([GenAI](MyIA.AI.Notebooks/GenAI/README.md)) ou un signal à tester ([QuantConnect](MyIA.AI.Notebooks/QuantConnect/README.md)).

### Une question, plusieurs séries : l'accès aux maternités en Corse

Où ouvrir un établissement pour améliorer l'accès aux soins ? [Ce carnet de géographie](MyIA.AI.Notebooks/SciencesCalcul/Geographie/SIG-03-Accessibilite-Equipements-Localisation-Python.ipynb) connaît la répartition des habitants et la position des maternités. Il faut d'abord décider ce que signifie « proche ». Au seuil de 30 km à vol d'oiseau, 77,37 % de la population est à portée d'une maternité. Par la route, la part tombe à 67,79 %, sur la même carte et avec les mêmes établissements. Ce calcul regroupe les habitants par commune ; sur des carreaux plus fins, on trouve 76,98 % et 67,71 %.

Le carnet calcule les distances et cherche les meilleurs sites. Quatre prolongements peuvent servir de travaux de groupe :

1. **Formuler un objectif avec [Search](MyIA.AI.Notebooks/Search/README.md).** À nombre de sites fixé, comparez le plan qui réduit la distance moyenne et celui qui couvre le plus d'habitants. Qui gagne, qui perd ?
2. **Exprimer une incertitude avec [Probas](MyIA.AI.Notebooks/Probas/README.md).** Remplacez le seuil par la probabilité d'arriver dans un délai donné. Quelles durées de trajet faudrait-il recueillir ?
3. **Vérifier la proposition avec [SymbolicAI](MyIA.AI.Notebooks/SymbolicAI/README.md).** Cherchez une commune où la couverture annoncée est fausse, en précisant la convention de distance et le cas des égalités au seuil.
4. **Rendre le résultat consultable avec [GenAI](MyIA.AI.Notebooks/GenAI/README.md).** Faites rédiger une notice où chaque pourcentage renvoie à la population, à la distance et aux sites, existants ou hypothétiques.

Les sites ajoutés sont optimaux dans le modèle géométrique. Annoncer un gain de temps réel demanderait les itinéraires vers ces sites : cette limite fait partie du résultat. [CaseStudies](MyIA.AI.Notebooks/CaseStudies/README.md) prolonge ce travail sur le diagnostic, la planification, l'énergie et l'audit d'algorithmes.

---

## Ce qui distingue le curriculum

Le dépôt compare les méthodes. On peut y suivre une technique de série en série, ou reprendre un même problème avec plusieurs outils.

- **Plusieurs langages pour séparer le concept de l'outil.** Python porte surtout l'apprentissage automatique et l'IA générative ; C# ouvre ML.NET, Infer.NET et Semantic Kernel ; Rust relit les algorithmes et les structures de données ; Lean 4 vérifie des démonstrations. Deux jumeaux partagent une question, mais leurs bibliothèques et leurs mesures peuvent différer.
- **Des garanties comparées, pas confondues.** Une simulation illustre, un test cherche un contre-exemple, un solveur tranche dans son domaine et une preuve Lean est vérifiée par son noyau. Search, Sudoku, Complexity, SymbolicAI et GameTheory montrent quand chacun devient utile.
- **Une évaluation qui accepte les résultats négatifs.** QuantConnect et ses modèles entraînés demandent des données jamais vues, un test qui avance dans le temps (*walk-forward*) et plusieurs graines de hasard. GenAI distingue l'appel de démonstration du service que l'on peut déployer. IIT et ICT publient aussi les expériences qui ne confirment pas l'hypothèse.
- **Des sujets de recherche reliés au cours.** Théorèmes mécanisés, agents de preuve, neuro-symbolique, post-entraînement et émergence causale prolongent les notions des séries de base.
- **Des systèmes complets.** Études de cas et projets transverses réunissent recherche, contraintes, probabilités, apprentissage et explication dans un même livrable.
- **Le dépôt comme terrain d'ingénierie avec des agents.** Une flotte d'agents, sous revue humaine, aide à exécuter et valider les carnets, à tenir le catalogue et à croiser les revues ([détail](MyIA.AI.Notebooks/README.md#un-dépôt-vivant--maintenu-par-une-flotte-dagents)).

---

## Philosophie pédagogique

**Entrer par n'importe quelle série.** Le README d'une série donne son parcours principal et ses approfondissements. Les carnets introduisent leurs prérequis au moment où ils servent, sans supposer un long cours préalable.

**Garder le problème, changer la méthode.** Le Sudoku est résolu par retour arrière, contraintes, métaheuristiques et réseaux de neurones ; des jeux sont simulés en Python, puis formalisés en Lean 4. On voit alors ce que chaque méthode échange entre garantie, performance, interprétabilité et généralisation.

**Alterner exemple guidé et exercice.** Une notion est expliquée et observée sur une sortie réelle, puis reprise dans une tâche à compléter. Les cellules d'exercice s'exécutent même avant d'être résolues. Vous pouvez donc lire tout le carnet, puis revenir au code manquant.

**Demander le moins de matériel possible.** Search, Sudoku et une partie de ML et de SymbolicAI fonctionnent sur votre machine. Les autres besoins (clé d'API, WSL, Docker, GPU, cloud QuantConnect) sont annoncés à l'entrée de chaque série.

### Une même question peut conduire à trois sortes de résultats

| En optimisation | Ce que cela établit | Quand on en a besoin |
|---|---|---|
| **Une solution** | un coût que l'on sait atteindre | la tournée doit être prête avant le départ des véhicules |
| **Une borne** | le progrès encore possible, au plus | on compare des logiciels avant d'en acheter un |
| **Une preuve** | un optimum toujours trouvé, sous des hypothèses données | on change la règle qui écarte des branches de la recherche |

L'apprentissage connaît la même distinction. Une prédiction juste s'observe. La qualité attendue sur de nouveaux exemples s'estime sur un échantillon, dont il faut dire la provenance. Une borne théorique couvre toute une classe de problèmes, parfois trop largement pour départager deux modèles. Le projet [`learning_theory_lean`](MyIA.AI.Notebooks/ML/learning_theory_lean/README.md) relie ces niveaux dès le premier classifieur.

---

## Séries de notebooks

Les sections qui suivent ont la même forme : une question, une ligne pratique (premier carnet, langages, matériel), le parcours, les sous-séries, une expérience à regarder de près et les prolongements. La question et la ligne pratique suffisent pour décider d'ouvrir une série. Le lien « README détaillé » mène au guide complet, carnet par carnet.

### Search -- Algorithmes de recherche et optimisation

Comment un ordinateur trouve-t-il son chemin dans un labyrinthe, ordonne-t-il un atelier ou bat-il un humain au Puissance 4 ? Il explore un espace de possibilités pour y trouver une solution admissible, ou pour établir qu'elle est optimale. Le nombre de cas croît exponentiellement, ce qui interdit vite de tout énumérer. La série porte donc sur la **réduction de l'espace de recherche** : quand explorer, quand contraindre et quand combiner les deux. Vous saurez aussi distinguer une solution trouvée, un optimum prouvé et une approximation bornée. Elle s'adresse aux étudiants de la L3 au M2 et aux ingénieurs, sans prérequis avancé.

**Pour commencer :** [les espaces d'états](MyIA.AI.Notebooks/Search/Part1-Foundations/Search-01-StateSpace-Python.ipynb) · **Langages :** Python, C# et Rust, Lean pour les preuves · **Il faut :** Python 3.10 ou plus, sans GPU ; un noyau .NET pour la partie 4 et les versions C#, evcxr pour Rust, WSL pour Lean · [README détaillé](MyIA.AI.Notebooks/Search/README.md)

#### Les cinq parties

**[Partie 1 : fondements](MyIA.AI.Notebooks/Search/Part1-Foundations/README.md).** Un problème s'écrit d'abord comme un espace d'états (S, A, T, G) : états, actions, transition et but. Viennent ensuite la recherche non informée (BFS en largeur, DFS en profondeur), la recherche guidée par une estimation du reste (A*), l'optimisation locale et les algorithmes évolutionnaires. La recherche adversariale va de Minimax à Monte Carlo Tree Search, jusqu'à l'architecture d'AlphaGo. La théorie des graphes complète ce socle, avec NetworkX (Python) et QuikGraph (C#) : plus courts chemins, centralités, flots. Suivent les Dancing Links de Knuth, la programmation linéaire, le branch-and-bound, les automates symboliques à prédicats Z3, un banc d'essai de métaheuristiques et les groupes automatiques.

**[Partie 2 : programmation par contraintes](MyIA.AI.Notebooks/Search/Part2-CSP/README.md).** Vous déclarez les contraintes du problème et le solveur cherche les solutions. La propagation (AC-3, Forward Checking, MAC) retire des valeurs impossibles avant d'explorer. Les contraintes globales d'OR-Tools CP-SAT, comme AllDifferent ou Cumulative, portent chacune sur beaucoup de variables. Elles servent à ordonnancer un atelier, planifier un projet, remplir un sac à dos ou un minimum de boîtes (bin packing). Suivent les contraintes souples, les raisonnements temporel (algèbre d'Allen) et spatial, les problèmes distribués entre agents et l'optimisation avec Z3. L'hybridation associe enfin les contraintes à SAT et à l'apprentissage automatique, ou les fait générer par un LLM.

**[Partie 3 : applications](MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/README.md).** Chaque technique se mesure sur un problème concret, souvent adapté d'un projet étudiant : N-Queens, plannings, démineur hybride, Wordle par la théorie de l'information, nonogrammes, Wave Function Collapse (décors tirés de règles de voisinage), Puissance 4, tournées de véhicules, portefeuille, réglage d'hyperparamètres. La [cryptanalyse différentielle du chiffrement PRESENT](MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-23-PRESENT-Differential-Cryptanalysis-SAT-Python.ipynb) mène un solveur SAT jusqu'à l'optimum : sur dix tours, il trouve une piste de poids 41 et réfute tout poids inférieur dans son modèle. Faites vérifier vos solutions par un autre groupe : une tournée se rejoue dans l'ordre des visites, un planning se contrôle en recomptant affectations et repos.

**[Partie 4 : métaheuristiques composables](MyIA.AI.Notebooks/Search/Part4-Metaheuristics/README.md).** Une métaheuristique cherche de bonnes solutions sans garantir l'optimum. Cette partie, en C# sur .NET 9 avec GeneticSharp, reconstruit ces méthodes et les compose, au lieu d'appeler une boîte noire. Elle étudie le moteur, la grammaire de composition, les paysages en cinq dimensions et plus, la robustesse aux translations et rotations, la synergie entre îles (populations qui échangent des individus), le contrôle des paramètres et le théorème No-Free-Lunch : aucun optimiseur ne domine sur tous les problèmes.

La série isole le [critère de Metropolis](MyIA.AI.Notebooks/Search/Part4-Metaheuristics/MGS-19-MetropolisReinsertion-CSharp.ipynb), qui accepte parfois une solution moins bonne : il aide quand l'évaluation est bruitée, sans gain fiable quand elle est exacte. La [campagne MGS contre mealpy](MyIA.AI.Notebooks/Search/Part4-Metaheuristics/MGS-vs-mealpy/README.md) confronte ces reconstructions à une bibliothèque Python de référence, jusqu'à une synthèse croisée. Avec la [sélection empirique d'algorithmes](MyIA.AI.Notebooks/Search/Part4-Metaheuristics/MGS-17b-Empirical-Algorithm-Selection-Python.ipynb), elle aide à établir sur quelles familles de problèmes un optimiseur mérite d'être choisi.

**[Partie 5 : frontières](MyIA.AI.Notebooks/Search/Part5-Frontieres/README.md).** Chaque carnet confronte une affirmation récente (théorème, prépublication, garantie de solveur) à un oracle indépendant, un certificat ou un témoin vérifiable à la main. Le verdict distingue garantie établie, écart mesuré et cas non comparable. Tous existent en Python et en C#, quelques-uns en Rust. Thèmes :

- **graphes et combinatoire** : coloration d'arêtes de graphes cubiques et conjecture de Tutte, covering arrays (suites de tests courtes couvrant les combinaisons de paramètres), problème du mot par automates finis ;
- **planification et production** : répartiteur de tapis roulants de Factorio (flux continus en programmation linéaire mixte, puis entiers en CP-SAT), déplacement de plusieurs agents sans collision, équilibrage de chaîne d'assemblage, assemblage orbital, ordonnancement de projet à délais bornés (RCPSP/max) ;
- **mécanismes et approximations** : enchères combinatoires et paiements VCG, plus courts chemins par abstraction à dette bornée, ratios d'approximation mesurés sous leurs bornes ;
- **apprentissage au service du solveur** : choix de la variable de branchement, et neural diving, où un modèle appris propose une solution partielle.

#### Approfondissements et preuves

**Recherche heuristique avancée.** La partie 1 prolonge A\* : [bases de motifs](MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch/Search-03b-PatternDatabases-Python.ipynb) (distances précalculées sur un problème simplifié), recherche à divergence limitée, A\* pondéré. On les mesure sur le taquin, le sac à dos et des terrains à coûts variables, en Python, C# et Rust. Le Rubik's cube y est cité comme application historique.

**[Discrépance combinatoire](MyIA.AI.Notebooks/Search/Part1-Foundations/Search-09c-CombinatorialDiscrepancy-Python.ipynb).** On colore des éléments en ±1 sans déséquilibrer aucun des ensembles donnés. Le carnet compare l'optimum exact de CP-SAT aux bornes de Beck-Fiala et Komlós. Le projet Lean [`discrepancy_lean`](MyIA.AI.Notebooks/Search/discrepancy_lean/) démontre la borne classique de Beck-Fiala (2k − 1 quand chaque élément appartient à k ensembles au plus) et une borne constante, 36, pour le problème de Komlós, sa variante vectorielle.

**Ce que Lean établit sur A\*.** Le projet [`search_lean`](MyIA.AI.Notebooks/Search/search_lean/) démontre des bornes. Sous une heuristique admissible (qui ne surestime jamais le reste du trajet), l'évaluation g + h ne dépasse pas le coût optimal le long d'un chemin optimal. Une heuristique consistante est admissible, et son évaluation ne décroît pas en chemin. L'algorithme lui-même (file de priorité, arrêt) n'y est pas modélisé.

#### À regarder de près dans Search

- **Contrôler l'objectif.** Dans [le calendrier sportif](MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-15-SportsScheduling-Python.ipynb), chaque paire d'équipes se rencontre une fois. Inverser le terrain change l'équipe qui se déplace, mais le total reste de 7 395 km. Un calendrier optimal pour cette somme peut donc imposer deux longs trajets de suite à une équipe. Une contrainte sur les rondes consécutives écarte ce cas.
- **Propager.** Sur [les huit reines](MyIA.AI.Notebooks/Search/Part2-CSP/CSP-02-Consistency-Python.ipynb), à heuristique égale, le retour arrière essaie 876 affectations, Forward Checking 67 et MAC 20.
- **Choisir la représentation.** [Sur un même Sudoku](MyIA.AI.Notebooks/Search/Part4-Metaheuristics/MGS-21-Representation-vs-Algorithme-CSharp.ipynb), un algorithme génétique laisse 4 à 15 conflits quand les cases sont libres. Avec des permutations, il résout la grille aux quatre essais.
- **Vérifier le mot « optimal ».** Dans [l'audit multi-agents](MyIA.AI.Notebooks/Search/Part5-Frontieres/Frontieres-03-MAPF-Guarantee-Audit-Python.ipynb), un planificateur déclare optimal un plan de durée 8 ; l'oracle indépendant en trouve un de durée 6.

#### Où mène Search

Les cinq parties se rejoignent dans le choix d'une représentation réutilisable. Un champ de directions sert à de nombreux trajets, une relaxation fournit une borne à chaque branchement, une permutation respecte une règle par construction. Chacune a son prix de préparation et ses conditions de validité.

Ces algorithmes alimentent Sudoku (DLX, automates), [SymbolicAI](MyIA.AI.Notebooks/SymbolicAI/README.md) (Z3, planification PDDL), [GameTheory](MyIA.AI.Notebooks/GameTheory/README.md) (Minimax, MCTS) et l'[apprentissage par renforcement](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/README.md) (MCTS, DQN). Le [réglage d'hyperparamètres](MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-18-HyperparameterTuning-Python.ipynb) les relie au [ML](MyIA.AI.Notebooks/ML/README.md).

### Sudoku -- Résolution multi-paradigme

Que change le choix d'une méthode quand le problème reste le même ? Cette série résout des Sudoku d'une dizaine de manières. Un solveur industriel remplit une grille en une quinzaine de millisecondes : le Sudoku sert de **banc d'essai contrôlé**, où seul le paradigme varie d'un carnet à l'autre. Vous y verrez ce que chaque famille de méthodes garantit, coûte et sait généraliser, donc quand la choisir. Le Sudoku généralisé est NP-complet, de la même famille que SAT ou le voyageur de commerce. La série prolonge [Search](#search----algorithmes-de-recherche-et-optimisation) et aucune autre n'en dépend. Les bases de Python ou de C# suffisent pour commencer.

**Pour commencer :** [le retour arrière](MyIA.AI.Notebooks/Sudoku/Sudoku-01-Backtracking-Python.ipynb) ; en C#, [la mise en place](MyIA.AI.Notebooks/Sudoku/Sudoku-00-Environment-CSharp.ipynb) · **Langages :** Python, C# et Rust ; Python seul pour le réseau, le LLM et la recherche de programmes ; Lean · **Il faut :** Python 3.10 ou plus (OR-Tools, Z3, PyTorch) ; une clé d'API pour le LLM, WSL pour Lean ; GPU facultatif · [README détaillé](MyIA.AI.Notebooks/Sudoku/README.md)

#### Le parcours principal

**Les méthodes exactes** trouvent la solution si elle existe. Le retour arrière explore récursivement les cases ; l'heuristique MRV choisit d'abord la plus contrainte. La couverture exacte de Knuth ([Dancing Links](MyIA.AI.Notebooks/Sudoku/Sudoku-02-DancingLinks-Python.ipynb)) gagne en vitesse par sa structure de données, des listes doublement chaînées. Les approches déclaratives partent des contraintes :

- programmation par contraintes : propagation de [Norvig](MyIA.AI.Notebooks/Sudoku/Sudoku-07-Norvig-Python.ipynb), dont l'élagage seul résout la plupart des grilles faciles, CSP du manuel AIMA, coloration de graphe, [OR-Tools CP-SAT](MyIA.AI.Notebooks/Sudoku/Sudoku-10-ORTools-Python.ipynb) et Choco ;
- IA symbolique : solveur SMT [Z3](MyIA.AI.Notebooks/Sudoku/Sudoku-12-Z3-Python.ipynb), automates à prédicats, diagrammes de décision binaires (fonction logique rangée dans un graphe compact).

**Les [stratégies humaines](MyIA.AI.Notebooks/Sudoku/Sudoku-08-HumanStrategies-Python.ipynb)** relient le raisonnement de la machine à celui du joueur : paires nues, candidats cachés, pointing. La version C# présente une hiérarchie de treize techniques. La version Python enchaîne trente-trois règles nommées et contrôle chaque étape. Sans deviner, elle termine les grilles faciles et moyennes de son corpus, et neuf des dix difficiles ([limites de l'inférence pure](MyIA.AI.Notebooks/Sudoku/FRONTIERE-INFERENCE.md)).

**Les méthodes approchées et apprises** renoncent à la garantie. L'[algorithme génétique](MyIA.AI.Notebooks/Sudoku/Sudoku-03-Genetic-Python.ipynb), le recuit simulé et l'essaim particulaire, inspirés de la nature, améliorent une grille complète sans promettre d'aboutir. Un [modèle probabiliste](MyIA.AI.Notebooks/Sudoku/Sudoku-15-Infer-Python.ipynb) (Infer.NET en C#, NumPyro en Python) place une distribution a posteriori sur les cases. Un [réseau de neurones](MyIA.AI.Notebooks/Sudoku/Sudoku-16-NeuralNetwork-Python.ipynb) apprend les régularités d'un grand nombre de grilles résolues. Un [LLM](MyIA.AI.Notebooks/Sudoku/Sudoku-17-LLM-Python.ipynb) répond directement ou écrit un programme ; il trébuche sur le raisonnement logique pur.

**Le [banc comparatif](MyIA.AI.Notebooks/Sudoku/Sudoku-18-Comparison-Python.ipynb)** confronte les solveurs classiques, du facile à l'expert. Norvig et CP-SAT résolvent toutes les grilles ; le retour arrière simple en laisse deux après trente secondes ; le recuit n'en termine que deux, parmi les faciles. Un [compagnon statistique](MyIA.AI.Notebooks/Sudoku/Sudoku-18b-Statistical-Comparison-Python.ipynb) soumet ces comparaisons aux intervalles bootstrap et tests de significativité.

#### Approfondissements et preuve

**Auditer les grilles.** L'[audit des corpus](MyIA.AI.Notebooks/Sudoku/Sudoku-20-CorpusAudit-Python.ipynb) mesure ce que la propagation résout seule : 41 des 51 grilles d'un corpus facile, aucune des 95 d'un corpus difficile. Les [mesures de difficulté](MyIA.AI.Notebooks/Sudoku/Sudoku-21-DifficultyMeasures-Python.ipynb) comptent les choix qu'il reste à explorer. L'[étude des symétries](MyIA.AI.Notebooks/Sudoku/Sudoku-22-SymmetryDistribution-Python.ipynb) vérifie si deux puzzles sont deux présentations d'une même grille.

**Chercher des programmes.** Les [dernières expériences](MyIA.AI.Notebooks/Sudoku/Sudoku-23-AlexNot-ProgramSearch-Python.ipynb) cherchent de petits programmes applicables à plusieurs grilles. [Un protocole](MyIA.AI.Notebooks/Sudoku/Sudoku-24-AlexNot-BudgetComparison-Python.ipynb) compare énumération et recherche guidée sur des grilles réservées à l'évaluation, à taille maximale de motif fixée ; [le suivant](MyIA.AI.Notebooks/Sudoku/Sudoku-25-AlexNot-EqualOracleBudget-Python.ipynb) leur impose le même plafond de vérifications.

**Prouver la propagation.** Le projet [`sudoku_lean`](MyIA.AI.Notebooks/Sudoku/sudoku_lean/) démontre que les règles de base n'écartent aucune solution valide et que le Sudoku équivaut à une couverture exacte. Il formalise une grande partie des règles humaines, dont Lean peut rejouer la trace. La capacité à terminer toute grille n'est pas démontrée.

#### À regarder de près dans Sudoku

- **Données et taille du modèle.** Un réseau récurrent de 353 481 paramètres passe de 33,5 % à 83,5 % de grilles entièrement justes avec davantage de grilles et une difficulté progressive. Presque quadrupler la taille n'y changeait rien. Il reste un **approximateur** et peut se tromper, là où Norvig, CP-SAT ou Z3 garantissent la solution.
- **Heuristique et grille.** Sur huit grilles faciles, MRV est près de six fois plus lent que le retour arrière simple. Sur une grille à 17 indices, il répond en 83 ms contre 40,6 s.

#### Où mène Sudoku

**D'une grille à la suivante.** La justification d'une règle comme la paire cachée vaut partout où ses hypothèses tiennent. Un réseau apprend des régularités du corpus reçu. Pour comparer des programmes, on contrôle les opérations autorisées, les essais de construction et les parentés entre grilles : deux puzzles identiques au nom des chiffres près fausseraient la mesure du transfert.

Le même problème traverse **Search** (retour arrière, métaheuristiques, DLX, CSP), **SymbolicAI** (Z3), [**Probas**](MyIA.AI.Notebooks/Probas/README.md) (inférence bayésienne) et **ML** (réseau, LLM). CP-SAT et Z3 y passent aussi de la satisfaction à l'optimisation, sur un carré latin pondéré. [Complexity](MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/README.md) prend aussi le Sudoku pour témoin, entre vérifier et trouver.

### SymbolicAI -- Raisonnement formel

Une machine peut-elle déduire, prouver et justifier, au lieu de donner une réponse seulement plausible ? C'est le pari de l'IA symbolique, l'autre grande tradition de l'intelligence artificielle. Elle écrit la connaissance sous forme de propositions, de règles et de structures logiques, puis en tire mécaniquement de nouvelles conclusions. Chaque étape de ce raisonnement est **explicite, vérifiable et explicable**, ce que l'apprentissage statistique seul ne garantit pas. La série va des systèmes experts des années 80 aux assistants de preuve et aux agents bâtis sur un LLM, un grand modèle de langage. Vous y apprendrez à représenter un domaine, à analyser un débat, à calculer un plan d'action, à interroger un solveur et à écrire une preuve que la machine relit. Un peu de Python et des notions de logique booléenne suffisent pour commencer.

**Pour commencer :** [Z3 en une demi-heure](MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-01-Introduction-Python.ipynb), qui ne demande que `pip` · **Langages :** Python, C#, Lean 4 et Rust · **Il faut :** Python, puis selon la sous-série un noyau .NET, Java ou WSL (voir le tableau) ; une clé d'API pour les seuls carnets qui appellent un LLM ; pas de GPU · [README détaillé](MyIA.AI.Notebooks/SymbolicAI/README.md)

#### Par où passer

Chaque sous-série se suit seule. Partez de votre question :

| Votre question | Sous-série | En plus de Python et de `pip` |
|---|---|---|
| Que peut-on déduire d'un graphe de données ? | [Semantic Web](MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/README.md) | rien ; .NET pour les carnets C# |
| Comment écrire une règle quand le constat est incertain ? | [CLIPS](MyIA.AI.Notebooks/SymbolicAI/Clips/README.md) | rien |
| Quels arguments résistent à leurs objections ? | [Tweety](MyIA.AI.Notebooks/SymbolicAI/Tweety/README.md) | un JDK 17 portable, installé par le [premier carnet](MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-01-Setup-Python.ipynb) |
| Que vaut l'argumentation d'un texte ? | [Argument Analysis](MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/README.md) | le JDK de Tweety ; une clé d'API pour les parties LLM |
| Quelle suite d'actions mène au but ? | [Planners](MyIA.AI.Notebooks/SymbolicAI/Planners/README.md) | rien |
| Ces contraintes ont-elles une solution ? | [SMT](MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/README.md) | rien ; .NET et deux sous-modules pour Z3-Linq2Z3 |
| Ces deux expressions sont-elles égales ? | [SymPy](MyIA.AI.Notebooks/SymbolicAI/SymPy/README.md) | rien |
| Cette démonstration est-elle complète ? | [Lean](MyIA.AI.Notebooks/SymbolicAI/Lean/README.md) | Lean 4, dans WSL sous Windows |
| Ce contrat peut-il perdre de l'argent ? | [Smart Contracts](MyIA.AI.Notebooks/SymbolicAI/SmartContracts/README.md) | Foundry, dans WSL sous Windows |

Pour tout parcourir, formalisez d'abord le raisonnement (Tweety), faites-le vérifier par un solveur (SMT), calculez exactement (SymPy), puis prouvez (Lean). Les applications suivent : l'analyse d'arguments, la planification, les graphes de connaissances et les contrats. Un thème revient partout, le symbolique comme couche de contrôle du neuronal : détecter les incohérences d'un LLM, l'ancrer sur des faits, certifier la robustesse d'un réseau.

#### Représenter des connaissances

**[Semantic Web](MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/README.md).** Comment publier des données dont une machine comprenne le sens, et pas seulement la syntaxe ? La réponse s'empile en couches :

- RDF décrit chaque fait élémentaire par un triplet sujet-prédicat-objet, et SPARQL interroge le graphe obtenu ;
- RDFS et OWL ajoutent le raisonnement : hiérarchies de classes, restrictions, inférence automatique ;
- SHACL valide la qualité des données, JSON-LD les relie au Web des développeurs et RDF-Star attache une provenance à un fait ;
- GraphRAG fournit à un LLM les faits d'un graphe, que l'on peut vérifier un par un.

Ce dernier usage a relancé le domaine après des années de désillusion. [SW-12c](MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-12c-Interrogation-et-Evaluation-Python.ipynb) en mesure l'apport avec neuf questions posées sur un texte de dix phrases. Le graphe, exploré à deux liens de distance, donne les faits attendus pour huit questions, contre six pour une recherche qui retient cinq phrases. Si cette recherche en retient huit, elle trouve tout et l'avantage disparaît.

Les derniers carnets comparent des raisonneurs, mesurent ce qu'un ajout à une ontologie permet de déduire et joignent à chaque conclusion un [certificat qu'un vérificateur indépendant relit](MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-16-ProofCarryingOntologies-Python.ipynb). Les fondations s'écrivent en C# avec dotNetRDF et, dès le deuxième carnet, en Python avec rdflib. La suite est en Python (pySHACL, GraphRAG), avec de nombreux jumeaux C# et Rust.

**[CLIPS](MyIA.AI.Notebooks/SymbolicAI/Clips/README.md).** Ce moteur de règles, appelé depuis Python par `clipspy`, sert à comparer plusieurs façons d'écrire un même constat. Une règle exacte se déclenche à partir d'un seuil. Un ensemble flou, exécuté par FuzzyCLIPS, donne un degré d'appartenance entre 0 et 1. Dans [CLIPS-01](MyIA.AI.Notebooks/SymbolicAI/Clips/CLIPS-01-Regles-Exactes-Versus-Appartenance-Floue-Python.ipynb), avec un seuil de 90, une mesure de 75 laisse la règle muette alors que son degré d'appartenance vaut déjà 0,625. [CLIPS-02](MyIA.AI.Notebooks/SymbolicAI/Clips/CLIPS-02-Facteurs-De-Certitude-Python.ipynb) étudie le facteur de certitude du système expert médical MYCIN, qui n'est ni une probabilité ni un degré flou. Le carnet suit sa propagation et son cumul le long des règles, avec le mécanisme de l'exemple WINEX livré par CLIPS, et le confronte au texte fondateur de Shortliffe et Buchanan.

#### Argumenter

**[Tweety](MyIA.AI.Notebooks/SymbolicAI/Tweety/README.md).** Quelles conclusions restent défendables quand les informations se contredisent ? Cette sous-série s'appuie sur TweetyProject, une bibliothèque Java de logique. Elle présente les logiques propositionnelle, du premier ordre, modale, de description et conditionnelle, puis la révision de croyances AGM, qui accepte une information nouvelle en abandonnant le moins possible. Vient ensuite l'argumentation computationnelle. Dans le cadre de Dung, un débat est un graphe d'attaques, et une sémantique dit quels arguments survivent. ASPIC+, DeLP, ABA et Clingo ouvrent chaque argument pour en lire les prémisses et les règles. Suivent les cadres étendus, pondérés et probabilistes, les dialogues et le vote.

Les carnets Python pilotent les bibliothèques Java par JPype. Leurs jumeaux C# passent par IKVM, sans machine Java, ou par des implémentations .NET annoncées comme telles : le solveur utilisé reste visible. Le projet Lean [`argumentation_lean`](MyIA.AI.Notebooks/SymbolicAI/Tweety/argumentation_lean/) démontre, sans étape admise, que les arguments retenus par la sémantique la plus prudente (*grounded*) forment un plus petit point fixe, au sens du théorème de Knaster-Tarski. [Tweety-05b](MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-05b-Argumentation-Lean.ipynb) exécute ces preuves dans le noyau Lean. Les applications vont du raisonnement juridique et médical au contrôle des incohérences d'un LLM.

**[Argument Analysis](MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/README.md).** Peut-on partir d'un texte argumentatif et en tirer une carte logique formelle, vérifiée par un solveur, où les sophismes connus sont repérés ? Quand un LLM produit à la demande un texte plausible, la frontière entre persuasion légitime et manipulation se brouille. La question intéresse donc la pensée critique, la vérification de faits et l'audit de contenus générés par IA. Le fil principal installe Tweety, cherche les sophismes, construit le graphe de Dung, vérifie les formules, puis orchestre les agents. Le [carnet de synthèse](MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-08-Capstone-Python.ipynb) compare enfin le pipeline complet à une seule requête envoyée au LLM.

Un agent LLM, orchestré par Semantic Kernel, extrait les prémisses, les conclusions et les transitions. TweetyProject, appelé par le même pont JPype, vérifie la cohérence des formules, avec une garantie que le LLM seul n'apporte pas. Tout se joue dans ce relais entre l'informel et le formel. Un [JTMS](MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-06-JTMS/README.md) (*justification-based truth maintenance system*) retient ce qui justifie chaque croyance et la retire quand son support tombe, alors qu'un LLM peut changer d'avis sans le signaler. D'autres carnets approfondissent un aspect :

- la structure d'un argument, avec le modèle de Toulmin (données, garantie, réfutation) et les schémas de Walton ;
- l'issue d'un débat, avec les sémantiques de classement (*ranking*), qui ordonnent les arguments au lieu de les accepter ou de les rejeter en bloc, et les cadres à valeurs (*Value-Based AF*), où une attaque ne réussit que si la valeur qu'elle défend prime, ce qui explique que deux personnes rationnelles divergent sur les mêmes faits ;
- la comparaison des outils, avec un routage entre plusieurs moteurs et une matrice de richesse formelle ;
- le vocabulaire commun, avec trois ontologies : la première décrit les arguments (AIF), la deuxième relie les sophismes entre eux, la troisième range les vertus argumentatives ;
- la restitution, en trois actes ou en profil d'argument, pour rendre l'analyse lisible à un humain ;
- la sûreté, avec des garde-fous, un export qui protège les données privées et un débat entre agents.

Des bibliothèques C# réutilisent ce travail hors des carnets : adaptateur OWL, synchronisation de jeux de données, gestion de prompts.

Deux projets vivants, plus avancés que les carnets ne le montrent, alimentent cette sous-série :

- **[2025-Epita-Intelligence-Symbolique](https://github.com/jsboigeEpita/2025-Epita-Intelligence-Symbolique)** fournit le moteur. Plusieurs dizaines d'agents spécialistes, chacun chargé d'un axe d'analyse, d'un formalisme ou d'une étape de vérification, y sont répartis sur plusieurs systèmes d'orchestration concurrents et protégés par une vaste suite d'intégration. La difficulté est de les consolider en cours de route sans perdre ce que chacun sait faire. Le module `argumentation_lib` des carnets en vient.
- **[Argumentum](https://www.argumentum.games)** fournit le corpus. Ce jeu de cartes a sa chaîne d'impression et son site. Sa taxonomie compte 1 407 sophismes et 222 vertus argumentatives, traduits en huit langues (français, anglais, russe, arabe, farsi, chinois, espagnol, portugais). S'y ajoutent 167 cartes Scénarii, des situations de discours. Croiser chaque sophisme avec chaque scénario ouvre la voie à un grand corpus d'entraînement synthétique, construit au lieu d'être collecté. Le carnet [Argumentum Cards](MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-02b-Argumentum-Cards-Python.ipynb) travaille sur cette taxonomie, que le dépôt embarque comme sous-module.

#### Planifier et résoudre sous contraintes

**[Planners](MyIA.AI.Notebooks/SymbolicAI/Planners/README.md).** Étant donné un état initial, des actions décrites par leurs préconditions et leurs effets, et un but, quelle suite d'actions y mène ? La planification automatique pilote des robots, optimise la logistique et a dirigé des engins spatiaux, du Remote Agent de la sonde Deep Space 1 aux rovers martiens. Le langage commun PDDL permet de comparer les solveurs entre eux.

Le parcours part du modèle STRIPS et de l'explosion du nombre d'états, mesurée dans [Planners-05](MyIA.AI.Notebooks/SymbolicAI/Planners/02-Classical/Planners-05-Heuristics-Python.ipynb). Quand on ajoute seize chaînes de faits sans rapport avec le but, une recherche aveugle passe de 4 à 172 nœuds développés ; guidée par une heuristique, elle en garde 4. Viennent ensuite Fast Downward, plusieurs fois vainqueur de la compétition IPC, et ses heuristiques admissibles, qui ne surestiment jamais le coût restant. Le projet [`planning_lean`](MyIA.AI.Notebooks/SymbolicAI/Planners/planning_lean/) prouve cette admissibilité pour l'heuristique de relaxation. La partie avancée ajoute la programmation par contraintes avec OR-Tools, la planification temporelle et les réseaux de tâches hiérarchiques (HTN).

La dernière étape rejoint les réseaux de neurones. Un LLM y génère des plans ou réduit l'espace que le solveur doit explorer, et une interface unifiée compare plusieurs planificateurs. [Planners-12](MyIA.AI.Notebooks/SymbolicAI/Planners/04-NeuroSymbolic/Planners-12-LOOP-Python.ipynb) entraîne une politique à imiter des plans exacts. Sur des départs jamais vus, elle atteint le but dans 60 % des cas, contre 33 % au hasard et 100 % pour la recherche exacte. L'enjeu est de donner à un modèle de langage une capacité d'action vérifiable, au lieu d'un plan seulement plausible.

**[SMT](MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/README.md).** Lean accompagne un humain pas à pas dans une preuve. Un solveur SMT (*satisfiabilité modulo théories*) cherche seul une solution à des formules qui mêlent arithmétique, tableaux, chaînes de caractères et types inductifs. S'il répond `unsat`, il a établi qu'il n'en existe aucune. La sous-série utilise le solveur Z3 de deux façons :

- **[Z3](MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/README.md)** l'appelle depuis Python, C# ou Rust, du Sudoku aux tactiques de preuve, en passant par les quantificateurs et les expressions régulières. Dans [Z3-11](MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-11-Graph-Coloring-Python.ipynb), un algorithme glouton colorie le graphe de Petersen en trois ou quatre couleurs selon l'ordre des sommets. Z3 démontre que trois suffisent et que deux ne suffisent pas.
- **[Z3-Linq2Z3](MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3-Linq2Z3/README.md)** écrit les contraintes comme des expressions Linq, familières en .NET. On y étudie les tableaux imbriqués (2D et 3D) et la [génération de témoins par automates](MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3-Linq2Z3/Linq2Z3-10-Witness-Generation-Automata-CSharp.ipynb), qui fabrique un texte conforme à un motif et contraire à un autre. Un [planificateur de repas](MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3-Linq2Z3/Linq2Z3-09-Meal-Planner-Convergence-Scale-CSharp.ipynb) sur 4 934 recettes montre le poids de l'encodage : ranger d'avance chaque recette par type de plat ramène le problème de 172 690 à 34 538 variables booléennes, et le calcul de 15,5 à 2,5 secondes.

Un solveur SMT prend le relais quand Lean demande trop d'interaction. Dans l'industrie, les deux se complètent pour auditer des contrats, vérifier des pipelines ou tester un logiciel. Un carnet C# isolé traite le [régime de Stigler](MyIA.AI.Notebooks/SymbolicAI/OR-tools-Stiegler.ipynb), le menu le moins cher qui couvre les besoins nutritifs, par programmation linéaire avec OR-Tools.

#### Calculer et prouver

**[SymPy](MyIA.AI.Notebooks/SymbolicAI/SymPy/README.md).** Le calcul formel manipule des expressions exactes : simplifier, résoudre, dériver, intégrer, traiter une équation différentielle ou une matrice, puis passer au calcul numérique. La première leçon porte sur les hypothèses. SymPy simplifie (x² − 1)/(x − 1) en x + 1, qui a une valeur en 1 alors que l'expression de départ n'en a pas. [SymPy-08](MyIA.AI.Notebooks/SymbolicAI/SymPy/SymPy-08-Dialogue-Avec-Lean-Python.ipynb) prépare le passage à Lean, qui oblige à écrire la condition utilisée. Devant u(u + v) = 0, la fonction `solve` rend v = −u et passe sous silence le cas u = 0. Plus loin, n² + n + 41 donne un nombre premier pour tout n de 0 à 39, puis 41² pour n = 40 : une série de contrôles réussis reste une conjecture.

**[Lean](MyIA.AI.Notebooks/SymbolicAI/Lean/README.md).** Lean 4 est à la fois un langage fonctionnel et un assistant de preuve. Une proposition y devient un type, une preuve un terme, et un petit programme, le noyau, vérifie chaque étape. On peut y [entrer par un jeu](MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-00-Entrer-Par-Le-Jeu-Python.ipynb) sur les entiers naturels. Suivent la correspondance de Curry-Howard entre preuves et programmes, le mode tactique et la bibliothèque Mathlib. LeanCopilot, LeanDojo et les agents de preuve peuvent proposer des étapes ou explorer des pistes ; seul le noyau accepte la preuve.

Les carnets compagnons importent les projets Lean et rejouent leurs certificats : `#check` affiche un énoncé, `decide` le tranche par le calcul, `#print axioms` liste ce que la preuve suppose. Une étape admise s'écrit `sorry` et reste donc visible. [Lean-11](MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-11-TorchLean-Lean.ipynb) applique cette garantie à la robustesse d'un réseau de neurones. D'autres carnets explorent la sensibilité des fonctions booléennes, le théorème de Kochen-Specker et les inégalités de Bell.

Les formalisations mathématiques vivent sous [SciencesCalcul](MyIA.AI.Notebooks/SciencesCalcul/README.md) : l'analyse de Tao, Grothendieck, le problème inverse de Galois, l'œuvre de Conway, des nœuds au Jeu de la Vie, et la détection MIMO, qui sépare des signaux radio mélangés. Elles sont présentées plus bas, avec leur discipline.

#### Vérifier des contrats avant leur déploiement

**[Smart Contracts](MyIA.AI.Notebooks/SymbolicAI/SmartContracts/README.md).** Un contrat déployé sur une chaîne de blocs transfère de la valeur sans permettre de correctif immédiat : la sécurité s'apprend donc en même temps que l'écriture. Le parcours va des primitives cryptographiques au langage Solidity et aux standards applicatifs : jetons, finance décentralisée, gouvernance. Viennent ensuite, avec Foundry, les tests, le *fuzzing* (des entrées tirées au hasard), les invariants et la vérification formelle. D'autres parties abordent la confidentialité sur une chaîne transparente, le langage Vyper, les chaînes XRP, Bitcoin, Sui et Solana, puis le déploiement. Aucune connaissance de la blockchain n'est demandée.

Dans [SC-13](MyIA.AI.Notebooks/SymbolicAI/SmartContracts/03-Foundry-Testing/SC-13-Fuzz-Invariants-Python.ipynb), la moyenne `(a + b) / 2` passe son test unitaire, mais le *fuzzing* y trouve un dépassement de capacité en une vingtaine d'essais. [SC-07b](MyIA.AI.Notebooks/SymbolicAI/SmartContracts/02-Solidity-Advanced/SC-07b-ERC20-Invariant-Verification-Python.ipynb) simule 10 000 opérations d'un jeton ERC-20 sans violer l'invariant, ce qui ne prouve rien pour la suivante. [SC-07c](MyIA.AI.Notebooks/SymbolicAI/SmartContracts/02-Solidity-Advanced/SC-07c-ERC20-Lean.ipynb) prouve en Lean, sur un modèle du jeton, que l'invariant tient dans tous les états atteignables. Le lien avec Lean et SMT est direct : une confiance intuitive dans le programme devient une propriété que la machine vérifie.

#### Une expérience à regarder de près : ce que le solveur ne voit pas

[Argumentation-05d](MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-05d-Quatre-Bras-LLM-Solveur-Python.ipynb) soumet les mêmes 27 problèmes de logique à un LLM, de quatre façons. Il répond directement (25 réponses justes), raisonne par étapes (27), traduit l'énoncé pour un solveur (26) ou écrit un programme et le corrige d'après ses erreurs (25). Sur ces problèmes courts, le raisonnement par étapes suffit. L'erreur commise avec le solveur est instructive : la phrase « Tous les insectes sont des piscivores » a été traduite par `insecte => insectivore`. La formule est bien formée, le solveur l'accepte et répond « Indéterminé » là où il fallait « Vrai ». Il garantit la déduction ; la fidélité de la traduction reste à contrôler.

[Argumentation-11](MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-08-ExecutionRestitutionSurete/Argumentation-11-Debate-Protocol-Safety-Python.ipynb) montre l'apport d'un contrôle simple. Deux agents LLM défendent chacun un chiffre en citant des pixels d'une image. Un petit modèle les départage sans voir l'image et donne 21 bonnes réponses sur 40, à peu près une sur deux. Quand un camp peut inventer des pixels, il tombe à 8. Si un programme ajoute la valeur réelle de chaque pixel cité, il remonte à 34.

#### Où mène SymbolicAI

Une même démarche relie ces sous-séries : reformuler une affirmation dans un cadre où elle devient vérifiable. Tweety donne à un débat une sémantique d'acceptabilité, Semantic Web ancre des faits dans un graphe interrogeable, Lean réduit une preuve à ce que son noyau accepte, et le planificateur confronte une intention dite en mots à un solveur. Elle se poursuit ailleurs :

- **[Symbolic Learning](MyIA.AI.Notebooks/ML/ApprentissageSymbolique/README.md)**, rangé sous [ML](MyIA.AI.Notebooks/ML/README.md), apprend des règles lisibles à partir de peu d'exemples et d'une théorie déjà connue. Un LLM peut y proposer des règles qu'un vérificateur contrôle.
- **[GameTheory](MyIA.AI.Notebooks/GameTheory/README.md)** porte en Lean l'impossibilité d'Arrow, la valeur de Shapley et le cadre de la preuve d'existence d'un équilibre de Nash.
- **[Probas](MyIA.AI.Notebooks/Probas/DecisionTheory/README.md)** formalise une partie de la théorie de la décision.
- **[La mer qui monte](docs/cadrage/grothendieckian-lens.md)** expose cette grille de lecture : rendre un grand modèle digne de confiance demande de trouver le cadre où son affirmation se vérifie.

### Probas -- Programmation probabiliste

Comment décider quand rien n'est certain ? Un diagnostic médical n'est jamais sûr à cent pour cent, le classement d'un joueur dépend de performances variables, et les données arrivent bruitées ou incomplètes. La programmation probabiliste décrit comment des causes inconnues ont pu produire ces données, puis calcule une *distribution* : le degré de croyance à accorder à chaque issue. La série va de la réponse unique à la distribution, puis de la distribution à la décision. Vous saurez construire un modèle bayésien, contrôler le calcul qui l'approche, séparer une corrélation d'un effet et chiffrer une information avant de la payer. Prérequis : les probabilités conditionnelles et Python ou C#.

**Pour commencer :** une pièce biaisée, [en Python](MyIA.AI.Notebooks/Probas/PyMC/PyMC-01-Setup-Python.ipynb) ou [en C#](MyIA.AI.Notebooks/Probas/Infer/Infer-01-Setup-CSharp.ipynb) · **Langages :** C# (Infer.NET), Python (PyMC, Pyro), Lean 4, quelques éditions Rust · **Il faut :** Python 3.12 ou plus pour PyMC, le SDK .NET 10 et .NET Interactive pour Infer.NET, WSL pour Lean sous Windows · [README détaillé](MyIA.AI.Notebooks/Probas/README.md)

#### Entrer par moteur ou par question

| Vous voulez… | Dossier | Ce que vous y trouvez |
|---|---|---|
| apprendre en C# | [Infer.NET](MyIA.AI.Notebooks/Probas/Infer/README.md) | le tronc commun, par propagation de messages dans un graphe |
| apprendre en Python | [PyMC](MyIA.AI.Notebooks/Probas/PyMC/README.md) | le même tronc commun, aux mêmes numéros, par échantillonnage |
| comprendre d'où viennent les tirages et leur erreur | [Fondations](MyIA.AI.Notebooks/Probas/Fondations/README.md) | théorème central limite, algorithme de Metropolis, paris cohérents |
| savoir ce que changerait une intervention | [Causalité](MyIA.AI.Notebooks/Probas/Causalite/README.md) | interventions, contrefactuels, quasi-expériences, équité |
| choisir une action | [Théorie de la décision](MyIA.AI.Notebooks/Probas/DecisionTheory/README.md) | utilité, valeur d'une information, décisions en séquence, actuariat |
| voir ces outils à l'œuvre ailleurs | [Applications](MyIA.AI.Notebooks/Probas/Applications/README.md) | langage, plans d'expérience, marches aléatoires, percolation |

#### Le tronc commun : les mêmes modèles, deux moteurs

**[Infer.NET](MyIA.AI.Notebooks/Probas/Infer/README.md)** (Microsoft, C#) compile le modèle en graphe de facteurs, un schéma qui relie chaque variable aux hypothèses qui la concernent. On y choisit son algorithme : circulation de messages dans ce graphe (Expectation Propagation, Variational Message Passing) ou échantillonnage de Gibbs. Le calcul est rapide, la structure du modèle se visualise. Le résultat est exact sur les modèles conjugués, ceux dont la loi garde sa forme après observation, et approché ailleurs.

**[PyMC](MyIA.AI.Notebooks/Probas/PyMC/README.md)** (Python) explore la distribution avec NUTS, une méthode de tirages au hasard guidée par le gradient. Elle convient à presque tout modèle à paramètres continus, au prix d'un diagnostic de convergence outillé par ArviZ : R-hat, taille d'échantillon effective, divergences, tracés des chaînes. Comparer les deux résolutions d'un même modèle apprend quel moteur convient à quelle structure. Une solution exacte, quand elle existe, sert à contrôler les approximations.

Les modèles, tirés d'applications réelles, progressent en trois temps :

- **Des observations au graphe.** Pièce biaisée, trajets d'un cycliste, enquête policière, puis réseaux bayésiens pour le diagnostic médical. On y rencontre l'*explaining away* : une fois l'effet observé, confirmer une cause rend l'autre moins probable.
- **Des paramètres partagés.** Item Response Theory (le moteur des tests adaptatifs comme le GMAT), TrueSkill (le classement bayésien des joueurs sur Xbox Live), LDA pour la découverte de thèmes, modèles hiérarchiques, agrégation d'annotateurs peu fiables.
- **Des structures dans le temps et l'espace.** Modèles de Markov cachés pour les changements de régime, recommandation assortie d'une barre d'incertitude, processus gaussiens, filtre de Kalman, date d'une rupture, durées de survie.

La mise à jour de TrueSkill, refaite [en formules fermées](MyIA.AI.Notebooks/Probas/Infer/Infer-07b-TrueSkill-Formules-Fermees-Python.ipynb), est aussi servie par une [passerelle web](MyIA.AI.Notebooks/Probas/Infer/gateway/README.md) : `POST /probas/trueskill` reçoit le résultat d'un match et renvoie les niveaux révisés, avec leur incertitude.

#### Fondations, causalité, applications : changer de question

**[Fondations](MyIA.AI.Notebooks/Probas/Fondations/README.md)** explique comment tirer dans une distribution et mesurer la précision d'une estimation. Dans le carnet sur [Metropolis](MyIA.AI.Notebooks/Probas/Fondations/Probas-02-MCMC-Echantillonnage-Metropolis-Python.ipynb), les chaînes passent rarement d'un pic à l'autre d'une distribution qui en a deux. Leur variance commune, 6,359, semble pourtant bonne : la vraie vaut 6,5. Le R-hat, qui compare les chaînes entre elles, révèle l'échec : 2,272 au lieu d'environ 1.

**[Causalité](MyIA.AI.Notebooks/Probas/Causalite/README.md)** sépare ce qu'on observe de ce qu'on provoquerait. Si un traitement est proposé d'abord aux personnes les plus exposées, leurs résultats dépendent aussi du risque qui a motivé la prescription. Le [calcul du do](MyIA.AI.Notebooks/Probas/Causalite/Causalite-01-Calcul-Do-Python.ipynb) donne l'effet d'une intervention quand le graphe causal permet de l'identifier ; sinon, les [méthodes quasi-expérimentales](MyIA.AI.Notebooks/Probas/Causalite/Causalite-06-Quasi-Experimentales-Python.ipynb) prennent le relais. La série va jusqu'à [l'équité causale](MyIA.AI.Notebooks/Probas/Causalite/Causalite-08-Equite-Causale-Python.ipynb) et à [l'émulation d'un essai cible](MyIA.AI.Notebooks/Probas/Causalite/Causalite-09-Hernan-Emulation-Essai-Cible-Python.ipynb), qui définit d'abord l'essai qu'on aurait aimé conduire.

**[Applications](MyIA.AI.Notebooks/Probas/Applications/README.md)** : un auditeur [comprend une exagération](MyIA.AI.Notebooks/Probas/Applications/RSA-01-Rational-Speech-Act-Python.ipynb) avec Pyro, et [BoTorch](MyIA.AI.Notebooks/Probas/Applications/BoTorch-01-Optimisation-Bayesienne-Python.ipynb) choisit la prochaine expérience quand chaque mesure coûte. Les [marches aléatoires](MyIA.AI.Notebooks/Probas/Applications/Marches/README.md) demandent si l'on revient au point de départ ; une moyenne prise sur les seules trajectoires terminées oublierait les attentes les plus longues. La [percolation](MyIA.AI.Notebooks/Probas/Applications/Percolation/README.md) étudie, par la mesure et en Lean, le seuil où un réseau en morceaux se connecte.

#### Décider : de la croyance à l'action

La **[théorie de la décision](MyIA.AI.Notebooks/Probas/DecisionTheory/README.md)** existe en deux éditions en miroir, [DecInfer](MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/README.md) (C#) et [DecPyMC](MyIA.AI.Notebooks/Probas/DecisionTheory/DecPyMC/README.md) (Python). Une distribution ne dicte aucune action tant qu'on n'a pas dit ce que vaut chaque issue. Le parcours part des axiomes de Von Neumann et Morgenstern, qui fondent l'utilité espérée comme critère rationnel, puis aborde :

- l'aversion au risque (utilités CARA et CRRA, paradoxe de Saint-Pétersbourg) ;
- le choix sur plusieurs critères (utilité multi-attributs, MAUT) et les diagrammes d'influence, qui branchent la décision sur l'inférence ;
- la valeur d'une information avant de la payer : EVPI si elle était parfaite, EVSI pour un test réel ;
- la protection contre l'incertitude radicale, quand les probabilités manquent (Minimax Regret) ;
- la décision en séquence : processus de décision markoviens, bandits, POMDP, puis Thompson Sampling, la réponse bayésienne au dilemme entre explorer et exploiter.

**[Actuariat](MyIA.AI.Notebooks/Probas/DecisionTheory/Actuariat/README.md)** applique ces idées à l'assurance : prime pure et chargement, fréquence et sévérité hiérarchiques, crédibilité, ruine de Lundberg, valeur d'une information en souscription. Un carnet sur les [règles de décision](MyIA.AI.Notebooks/Probas/DecisionTheory/ReglesDeDecision-01-EDT-CDT-CCDT-UDT-Python.ipynb) confronte plusieurs théories au problème de Newcomb, où un prédicteur a anticipé votre choix.

**[Un même problème, deux moteurs](MyIA.AI.Notebooks/Probas/DecisionTheory/voi/README.md)** soumet un contrat JSON identique à Infer.NET et à PyMC, pour comparer des décisions plutôt que des syntaxes. Sur un projet de forage, un test sismique facturé 60 000 € en vaut 253 000 selon le premier et 252 796 selon le second : les deux conseillent de le faire.

**[decision_theory_lean](MyIA.AI.Notebooks/Probas/DecisionTheory/decision_theory_lean/)**, le projet Lean 4 de la série, sépare ce qui est vérifié de ce qui reste ouvert :

- **Prouvé.** Des préférences représentées par une utilité espérée respectent les axiomes de Von Neumann-Morgenstern. Un barème de primes non additif s'expose à un *Dutch Book*, des contrats qui font perdre l'assureur à coup sûr. `Discount.lean` établit les identités d'escompte géométrique sur lesquelles repose l'indice de Gittins, dont la valeur d'une récompense constante.
- **Ouvert.** Le sens inverse de Von Neumann-Morgenstern, des axiomes vers l'utilité. L'optimalité de l'indice de Gittins, qui ramène un problème de bandit à un simple classement de bras : le [carnet Lean](MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/DecInfer-07b-Gittins-Lean.ipynb) énonce le théorème sans le démontrer ; il faudrait d'abord formaliser les processus de décision et l'équation de Bellman, absents de Mathlib.

#### À regarder de près dans Probas

- **Un renseignement exact et inutile.** En [souscription d'assurance](MyIA.AI.Notebooks/Probas/DecisionTheory/Actuariat/Actuariat-05-Valeur-Info-Souscription-Python.ipynb), un questionnaire à 15 € améliore l'estimation du risque, mais toutes ses réponses conduisent à accepter le dossier : il ne vaut rien pour décider. L'examen médical peut faire refuser ; il vaut 310,80 € par candidat et en coûte 90.
- **Observer ou attribuer.** Dans la population simulée du [premier carnet de causalité](MyIA.AI.Notebooks/Probas/Causalite/Causalite-00-Echelle-de-Pearl-Intro-Python.ipynb), 70,8 % des étudiants suivis par un mentor réussissent. Si l'on attribuait le mentorat à tous, l'estimation tomberait à 60,6 % : les étudiants les plus aptes étaient plus souvent choisis.
- **Plus de données, mauvaise réponse.** Le [carnet de synthèse](MyIA.AI.Notebooks/Probas/Probas-Capstone-Percolation-Bayesienne-Python.ipynb) estime un seuil de percolation dont la valeur exacte, 1/2, est connue. L'intervalle d'un petit modèle la contient. Celui du modèle complet, nourri de plus de mesures, va de 0,508 à 0,517 et l'exclut : une distribution resserrée peut l'être au mauvais endroit.

#### Où mène Probas

Les bandits et les processus de décision ouvrent vers l'apprentissage par renforcement (**RL**). L'utilité espérée est le prérequis de **GameTheory**, et l'actuariat y mène : dans [Du marché au bilan](MyIA.AI.Notebooks/GameTheory/MultiAgentRL/MultiAgentRL-05-Market-to-Balance-Sheet-Python.ipynb), les assurés réagissent au prix proposé, et le coût moyen à estimer dépend alors de la population que ce prix attire. Un modèle de Markov caché génère des signaux de trading et aide à gérer le risque dans **QuantConnect**. L'inférence bayésienne prolonge les régressions de **ML** et sert au raisonnement incertain sur les ontologies de **SemanticWeb** ; ses fondements soutiennent le calcul de phi, la mesure d'information intégrée de l'**IIT**. Les preuves rejoignent la série Lean de **SymbolicAI**.

### GameTheory -- Théorie des jeux

Que devient une décision quand son résultat dépend aussi des choix de tous les autres ? Enchère, négociation, élection, partie de poker, guerre commerciale : chacun anticipe les décisions d'autrui avant d'arrêter la sienne. La théorie des jeux est le langage mathématique de cette interdépendance. Vous apprendrez à représenter un jeu, calculer ses équilibres, simuler des populations de joueurs et concevoir des règles qui rendent la sincérité avantageuse. Les grands résultats sont abordés deux fois : simulés en Python pour les voir à l'œuvre, puis prouvés en Lean 4 pour les certifier. Aucune connaissance des jeux n'est demandée. La série suppose des agents qui maximisent une utilité espérée, d'où sa place après Probas.

**Pour commencer :** [un premier dilemme du prisonnier](MyIA.AI.Notebooks/GameTheory/GameTheory-01-Setup-Python.ipynb) · **Langages :** Python (Nashpy, OpenSpiel, Z3), C#, Rust, Lean 4 · **Il faut :** Python ou un noyau .NET ; sous Windows, WSL pour Lean et pour OpenSpiel (carnets 13 et 17) · [README détaillé](MyIA.AI.Notebooks/GameTheory/README.md)

#### Le parcours principal : des jeux statiques au multi-agent

Les carnets numérotés de 01 à 17 suivent la maturation de la discipline et se suffisent à eux-mêmes.

- **Jeux statiques et équilibres (01 à 06).** Matrices de gains, classification des jeux 2×2, minimax, équilibre de Nash (des choix que personne n'a intérêt à quitter seul), tournoi d'Axelrod. Le processus de Moran ajoute la fixation stochastique : dans une population finie, le hasard peut faire triompher une stratégie moins performante.
- **Temps et information incomplète (07 à 12).** Formes extensives, jeux combinatoires, induction arrière et avant, jeux bayésiens, réputation.
- **Algorithmes, coopération et règles (13 à 17).** Counterfactual Regret Minimization (CFR), qui apprend le poker en minimisant ses regrets, jeux différentiels, valeur de Shapley, mécanismes VCG (dire la vérité y est la meilleure stratégie), apprentissage multi-agent.

Une lettre après le numéro signale un approfondissement : l'[engagement de Stackelberg appliqué à la sécurité](MyIA.AI.Notebooks/GameTheory/GameTheory-09c-Stackelberg-SecurityGame-Python.ipynb), le [prix de l'anarchie](MyIA.AI.Notebooks/GameTheory/GameTheory-04h-Routing-PriceOfAnarchy-Python.ipynb) dans un réseau routier, le [design automatisé de mécanismes](MyIA.AI.Notebooks/GameTheory/GameTheory-16b-Automated-Mechanism-Design-Python.ipynb) ou les [ensembles limites de Poincaré-Bendixson](MyIA.AI.Notebooks/GameTheory/GameTheory-06i-Ensembles-Limites-Poincare-Bendixson-Python.ipynb), qui disent où peut finir une trajectoire d'apprentissage.

#### Les sous-séries

- **[SocialChoice](MyIA.AI.Notebooks/GameTheory/SocialChoice/README.md)** réunit des préférences individuelles en une décision collective. Le théorème d'Arrow (dès trois options, aucune règle ne respecte à la fois toutes les exigences raisonnables) y est simulé, prouvé en Lean, puis soumis à des solveurs. Viennent ensuite le paradoxe libéral de Sen, les méthodes de Condorcet, Borda et Copeland, le modèle spatial de Downs, la manipulation du vote, l'élection de comités, la répartition de sièges et l'[affectation avec quotas](MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-13-Acceptation-Differee-Quotas-Parcoursup-Python.ipynb).
- **[Dynamics](MyIA.AI.Notebooks/GameTheory/Dynamics/README.md)** suit la coopération dans la durée : jeux répétés et théorème Folk, biens publics, programmes qui lisent le code de leur partenaire, agents au budget de calcul limité, [institutions transparentes](MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-08-Institutions-Transparentes-Python.ipynb) où la coopération peut être certifiée, joueur LLM.
- **[Coalitions](MyIA.AI.Notebooks/GameTheory/Coalitions/README.md)** mesure ce que vaut un groupe : indices de pouvoir calculés par solveur SMT, assistance entre un humain et un agent, échange de reins, partages qu'aucun sous-groupe ne conteste. L'affectation de Kuhn-Munkres s'y accompagne d'un certificat d'optimalité prouvé en Lean.
- **[Metajeux](MyIA.AI.Notebooks/GameTheory/Metajeux/README.md)** transforme les jeux au lieu d'y jouer. Les jeux ouverts et les lentilles servent à les composer, la dette d'abstraction chiffre ce que coûte leur simplification, et des chemins de swaps relient les jeux ordinaux de proche en proche. S'y rattachent la géométrie des [chambres et des murs](MyIA.AI.Notebooks/GameTheory/GameTheory-03b-Chambres-Murs-Chemins-Lean-Python.ipynb) et les [méta-actions tarifées](MyIA.AI.Notebooks/GameTheory/GameTheory-03e-Meta-Actions-Tarifees-Python.ipynb), où changer les règles a un prix.
- **[MultiAgentRL](MyIA.AI.Notebooks/GameTheory/MultiAgentRL/README.md)** prolonge le carnet 17 sur deux arcs. Le premier traite l'information asymétrique : marché des citrons d'Akerlof, signal coûteux de Spence, screening de Rothschild-Stiglitz, équilibres de Wilson-Miyazaki. Il passe par la persuasion bayésienne, dont la valeur est calculée par deux méthodes indépendantes qui doivent s'accorder, et lit enfin le marché comme un bilan d'espérances. Le second porte sur la bibliothèque PettingZoo un agent qui apprend le dilemme du prisonnier contre lui-même (*self-play* tabulaire).
- **[gateway](MyIA.AI.Notebooks/GameTheory/gateway/README.md)** expose le moteur du carnet 13 en service REST. `POST /gametheory/cfr` résout Kuhn, Leduc ou pierre-papier-ciseaux en un nombre borné d'itérations. Il renvoie l'exploitabilité (ce qu'un adversaire parfait gagnerait), `nash_conv` et la stratégie moyenne par état d'information, et répond `invalid` à une entrée hors contrat.

#### Ce qui est prouvé en Lean, et ce qui ne l'est pas

| Résultat vérifié par la machine | Projet Lean | Limite |
|---|---|---|
| Arrow, Sen, électeur médian | [`social_choice_core_lean`](MyIA.AI.Notebooks/GameTheory/SocialChoice/social_choice_core_lean/README.md) | Gibbard-Satterthwaite y est cité et illustré, pas démontré |
| Unicité de la valeur de Shapley, Bondareva-Shapley (par la route de Farkas), mariages stables de Gale-Shapley et leur treillis de Knuth | [`game_theory_lean`](MyIA.AI.Notebooks/GameTheory/game_theory_lean/README.md) | nombre fini de joueurs |
| Minimax | [`minimax_lean`](MyIA.AI.Notebooks/GameTheory/minimax_lean/README.md) | s'appuie sur le théorème de Sion de Mathlib |
| Optimalité de Kuhn-Munkres quand l'écart primal-dual est nul | [`assignment_lean`](MyIA.AI.Notebooks/GameTheory/assignment_lean/README.md) | ni terminaison ni complexité de l'algorithme |
| Seuil du marché des citrons, signal de Spence, screening | [`asymmetric_information_lean`](MyIA.AI.Notebooks/GameTheory/asymmetric_information_lean/README.md) | pas d'existence générale de l'équilibre de Wilson-Miyazaki |
| Enchère de Vickrey : dire son vrai prix est une stratégie dominante | [`lean_game_defs_ext`](MyIA.AI.Notebooks/GameTheory/lean_game_defs_ext/README.md) | deux joueurs, valeurs en nombre fini |
| Coopération par *grim trigger* (punir sans fin la première trahison) ; paiements réalisables du théorème Folk escompté | [`dynamics_lean`](MyIA.AI.Notebooks/GameTheory/Dynamics/dynamics_lean/README.md) | la résistance aux déviations reste ouverte |

L'[existence d'un équilibre de Nash](MyIA.AI.Notebooks/GameTheory/GameTheory-04b-Lean-NashExistence-Lean.ipynb) reste un plan de preuve par point fixe : le théorème de Brouwer y est posé en axiome et des étapes manquent. Les [jeux combinatoires](MyIA.AI.Notebooks/GameTheory/GameTheory-08b-Lean-CombinatorialGames-Lean.ipynb) (`PGame`, nimbers) sont une visite guidée de [bibliothèques Lean existantes](MyIA.AI.Notebooks/GameTheory/conway_cgt_lean/README.md).

#### À regarder de près dans GameTheory

- **Lire un équilibre au poker.** Au [poker de Kuhn](MyIA.AI.Notebooks/GameTheory/GameTheory-13-ImperfectInfo-CFR-Python.ipynb), plusieurs stratégies d'équilibre donnent la même valeur : −1/18 pour le premier joueur, environ −0,056. Après 10 000 itérations, le carnet affiche pourtant −0,0334 : ce nombre décrit la dernière itération, alors que la garantie de CFR porte sur la stratégie moyenne. Les éditions [C#](MyIA.AI.Notebooks/GameTheory/GameTheory-13-ImperfectInfo-CFR-CSharp.ipynb) et [Rust](MyIA.AI.Notebooks/GameTheory/GameTheory-13-ImperfectInfo-CFR-Rust.ipynb) reprennent le calcul. Avant de rapprocher deux résultats, identifiez le joueur, la stratégie évaluée et la façon de moyenner les gains.
- **Un théorème comme problème insoluble.** Avec trois options et deux électeurs, il n'existe que 36 profils de vote. Le carnet [SAT et Z3](MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-04-Computational-Aggregation-SAT-Z3-Python.ipynb) traduit les axiomes d'Arrow en 2 216 clauses, et les solveurs répondent tous qu'aucune règle ne convient. Retirez un seul axiome : une solution apparaît.
- **Stable et sincère sont deux questions.** Le carnet sur les [quotas](MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-13-Acceptation-Differee-Quotas-Parcoursup-Python.ipynb) part d'agrégats réels de Parcoursup et simule les préférences individuelles. On y cherche une paire étudiant-formation qui préférerait quitter l'affectation proposée. Le [carnet suivant](MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-14-Manipulation-Appariement-Stable-Python.ipynb) cherche, séparément, une déclaration mensongère qui avantagerait un participant.

#### Où mène GameTheory

La théorie des enchères, dont le mécanisme VCG, sert à vendre la publicité en ligne. L'algorithme de Gale-Shapley affecte des étudiants aux écoles et des internes aux hôpitaux ; ces travaux ont reçu le prix Nobel d'économie 2012. Des programmes bâtis sur CFR ont battu des joueurs professionnels de poker : Libratus en 2017, Pluribus en 2019. La série prolonge la décision de **Probas** vers l'interaction et alimente **RL** par son volet multi-agent. Elle éclaire aussi **SmartContracts**, où le vote d'une organisation autonome (DAO) est une règle d'agrégation soumise aux mêmes impossibilités, et partage avec **SymbolicAI** l'exigence d'une preuve vérifiée par la machine.

### ML -- Machine Learning

Comment passe-t-on d'un tableur rempli de données à un modèle qui prédit, recommande ou anticipe ? La démarche est la même en C# et en Python : préparer les variables (*features*), entraîner, évaluer, puis vérifier que le modèle reste bon sur des données jamais vues (la généralisation). Seuls changent les outils et la part du travail que vous leur laissez : d'abord tout à la main, puis un outil d'AutoML qui choisit l'algorithme, enfin un agent bâti sur un LLM (grand modèle de langage) qui écrit le code d'analyse. À chaque étape, l'évaluation distingue un modèle qui marche d'un modèle que l'on comprend.

**Pour commencer :** [prédire un prix avec ML.NET](MyIA.AI.Notebooks/ML/ML.Net/ML-01-Introduction-CSharp.ipynb) ou [avec scikit-learn](MyIA.AI.Notebooks/ML/ML.Net/ML-01-Introduction-Python.ipynb) · **Langages :** Python et C#, des jumeaux Rust, quelques carnets Lean 4 · **Il faut :** Python, ou .NET pour le C# ; une clé d'API pour les agents ; un GPU pour une partie de la vision et de la compression · [README détaillé](MyIA.AI.Notebooks/ML/README.md)

#### Des données au modèle

**[Python pour les données](MyIA.AI.Notebooks/ML/PythonDonnees/README.md).** NumPy, pandas, la visualisation et les statistiques descriptives donnent le socle d'analyse, avec des jumeaux Python et C#. Vous y nettoyez un vrai relevé de terrain sur des manchots, où une corrélation change de signe selon que l'on mélange ou non les espèces (paradoxe de Simpson).

**[ML.NET](MyIA.AI.Notebooks/ML/ML.Net/README.md).** Cette sous-série construit toute la chaîne en C#, sans quitter l'écosystème .NET : charger les données (`MLContext`, `IDataView`), préparer les variables, entraîner, laisser l'AutoML chercher, contrôler par validation croisée. L'importance de permutation explique le modèle : on mélange une variable et on mesure ce que l'on perd. Chaque étape a son jumeau Python, surtout avec scikit-learn, qui montre ce qui ne dépend pas de l'outil.

Viennent ensuite la prévision de séries temporelles par SSA (analyse spectrale singulière), l'échange de modèles au format ONNX, le regroupement de clients selon leurs achats (RFM), la détection d'anomalies et la recommandation. Les [recommandeurs génératifs](MyIA.AI.Notebooks/ML/ML.Net/ML-07b-SemanticIDs-Recommandation-Python.ipynb) produisent pas à pas l'identifiant d'un article ; l'historique ne dit pourtant pas ce que l'utilisateur aurait pensé des articles qu'on ne lui a jamais montrés. Le TP final, en C#, prévoit des ventes et prépare l'ajout d'un modèle bayésien Infer.NET, qui donnerait une plage de confiance avec la valeur.

**[Le cours d'apprentissage statistique](MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/README.md).** Il couvre les régressions, les ensembles d'arbres, le compromis biais-variance et la théorie PAC, qui estime combien d'exemples suffisent pour apprendre. L'évaluation responsable suit : calibration des probabilités, équité entre groupes, classes déséquilibrées, analyse d'erreurs, dérive des données après la mise en service, explication des décisions, confidentialité. Un modèle de crédit peut ainsi avoir raison dans 96,4 % des cas [sans signaler un seul défaut de paiement](MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-05c-Equite-Sous-Groupes-Python.ipynb). Le projet Lean [`learning_theory_lean`](MyIA.AI.Notebooks/ML/learning_theory_lean/) démontre, sans étape admise, la convergence du perceptron (théorème de Novikoff) et la borne PAC sur le nombre d'exemples nécessaires.

#### Réseaux de neurones et vision

**[Apprentissage profond](MyIA.AI.Notebooks/ML/ApprentissageProfond/README.md).** Ce parcours ouvre la boîte noire couche par couche : chaque mécanisme est écrit à la main avant son équivalent PyTorch. [La rétropropagation](MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-01-Retropropagation-Python.ipynb), qui calcule comment corriger chaque poids, est contrôlée par la mesure : on bouge un peu un poids, on regarde l'erreur, et l'écart avec la formule est de l'ordre de 10⁻¹¹. Suivent les optimiseurs, la régularisation, l'attention, un réseau récurrent et un [petit transformeur](MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-04-Attention-Transformer-From-Scratch-Python.ipynb) de 1,25 million de paramètres. En trois minutes environ, sur processeur, il apprend à écrire lettre par lettre d'après *Le Horla* de Maupassant.

La suite aborde les modèles génératifs (auto-encodeur variationnel, GAN, diffusion), puis la compression. Un petit réseau apprend d'un grand par distillation ; [coder les poids sur 8 bits au lieu de 32](MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-09d-Quantization-INT8-Calibration-Python.ipynb) divise la taille par quatre et garde l'exactitude, 0,898. Plus loin, des carnets répartissent un entraînement sur deux cartes graphiques et proposent [cinq contrôles](MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-14-Debug-Entrainement-N-Apprend-Pas-Python.ipynb) à passer quand un réseau n'apprend pas.

**[Vision](MyIA.AI.Notebooks/ML/Vision/README.md).** Convolutions, réseaux profonds, transfert d'apprentissage et détection d'objets y sont d'abord construits, puis repris avec torchvision et Ultralytics. On y apprend aussi à tromper un détecteur : [un motif collé sur un piéton](MyIA.AI.Notebooks/ML/Vision/CV-06b-Detection-Adversarial-Camouflage-Python.ipynb) fait passer de 100 % à 52,5 % la part des porteurs retrouvés. Sa sous-série **[Scattering](MyIA.AI.Notebooks/ML/Vision/Scattering/README.md)** explique par les ondelettes pourquoi un réseau reconnaît encore une image légèrement décalée.

#### Apprendre des règles lisibles

**[Symbolic Learning](MyIA.AI.Notebooks/ML/ApprentissageSymbolique/README.md).** Ici, le programme apprend avec peu d'exemples, réutilise ce que l'on sait déjà du domaine et produit des règles lisibles. La sous-série part des espaces de versions et de l'apprentissage par explication, puis passe par la programmation logique inductive (moteurs Aleph, Metagol, Popper et dILP) et l'apprentissage actif d'automates. Elle rejoint enfin le neuro-symbolique : logiques différentiables, fouille de règles sur graphes, boucles où un LLM propose ce qu'un vérificateur symbolique contrôle. L'apprentissage statistique apporte la généralisation numérique ; l'apprentissage symbolique apporte structure, parcimonie et interprétabilité.

#### Confier l'analyse à un agent

**[Agents de données](MyIA.AI.Notebooks/ML/AgentsDonnees/README.md)** construit avec LangChain un agent outillé, un LLM qui appelle des fonctions et finit par écrire lui-même du code pandas. **[Orchestration d'agents](MyIA.AI.Notebooks/ML/OrchestrationAgents/README.md)** en fait travailler plusieurs avec Google ADK. Un planificateur et un programmeur se relaient en boucle, selon les méthodes DS-STAR et MLE-STAR, jusqu'aux requêtes BigQuery et BQML, qui demandent un projet Google Cloud. Vous choisissez le fournisseur : Gemini, OpenAI ou un modèle local servi par vLLM. Pour savoir quand un agent accélère vraiment l'analyse, vous le jugez contre une référence calculée sans lui : [l'atelier DS-STAR](MyIA.AI.Notebooks/ML/OrchestrationAgents/Day5-DS-Star/OA-12-DS-Star-Workshop-Python.ipynb) confronte sa réponse à un calcul pandas.

#### Deux expériences à regarder de près

**Un découpage qui trompe.** [MLC-05](MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-05-Biais-Variance-CV-ROC-Python.ipynb) évalue deux fois le même modèle sur une série temporelle. Avec des points de test tirés au hasard, le coefficient R² moyen vaut 0,990, tout près du maximum. Avec un test toujours placé dans le futur, il tombe à −2,566, moins bien qu'en prédisant la moyenne : le tirage au hasard montrait au modèle la suite de la série.

**Une décision de conception.** [CV-04b](MyIA.AI.Notebooks/ML/Vision/CV-04b-Detection-AnchorFree-From-Scratch-Python.ipynb) entraîne un détecteur sans ancres, qui estime le centre de chaque objet sur une grille. Avec la correction qui précise la position dans la cellule, la précision moyenne au seuil de recouvrement de 0,5 vaut 0,652 (protocole VOC 2007). Sans elle, elle tombe à 0,527 sur les mêmes images synthétiques. Le [carnet sur la perte focale](MyIA.AI.Notebooks/ML/Vision/CV-04c-Detection-FocalLoss-From-Scratch-Python.ipynb) étudie une autre décision, le poids donné aux exemples déjà faciles à reconnaître.

#### Où mène ML

La même démarche d'évaluation sert aux modèles prédictifs de [QuantConnect](MyIA.AI.Notebooks/QuantConnect/README.md). Le TP de ML.NET ouvre vers l'inférence bayésienne de [Probas](MyIA.AI.Notebooks/Probas/README.md), et le réglage des hyperparamètres vers les métaheuristiques de [Search](MyIA.AI.Notebooks/Search/README.md). Les agents reposent sur les modèles étudiés dans [GenAI](MyIA.AI.Notebooks/GenAI/README.md) ; le [carnet ONNX](MyIA.AI.Notebooks/ML/ML.Net/ML-06-ONNX-CSharp.ipynb) indique comment charger BERT ou Whisper depuis ML.NET. Le renforcement utilise les mêmes gradients et les mêmes réseaux.

#### RL -- Apprentissage par renforcement

Comment apprendre à décider quand personne ne fournit la bonne réponse ? L'apprentissage supervisé prédit à partir d'exemples étiquetés, et le non supervisé dégage des structures. Ici, un agent **agit**, reçoit de son environnement une récompense ou une pénalité, et corrige sa stratégie par essais et erreurs. AlphaGo, la marche des robots et des moteurs de recommandation utilisent cette approche. La sous-série fait agir d'abord et comprendre ensuite.

**Pour commencer :** [le chariot et la perche](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-01-Premiers-Pas-Stable-Baselines3-Python.ipynb) · **Langages :** Python, des jumeaux C# pour la plupart des carnets, Rust pour certains · **Il faut :** Python ; un GPU seulement pour quelques comparaisons et une partie du post-training · [README détaillé](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/README.md)

**Un agent qui marche en quelques lignes.** Avec la bibliothèque Stable-Baselines3, un agent PPO apprend à tenir une perche en équilibre sur un chariot (CartPole) avant toute équation. Il tient 405 pas en moyenne, contre 22 pour un joueur au hasard. Viennent les outils de travail : *wrappers* pour adapter un environnement, *callbacks* pour suivre et sauvegarder, multiprocessing pour accélérer. Puis l'agent reçoit un but, garer une voiture à une place donnée. La méthode HER (*Hindsight Experience Replay*) réutilise ses échecs en faisant comme si l'endroit atteint était le but visé.

**Les mêmes algorithmes, réécrits à la main.** Les bandits manchots posent le premier dilemme : explorer une option nouvelle ou exploiter celle qui marche. Epsilon-greedy et Thompson Sampling y répondent, et le regret cumulé mesure le manque à gagner. Suivent les processus de décision markoviens (MDP), l'équation de Bellman, l'itération de la valeur et de la politique, et le Q-Learning tabulaire. Les réseaux de neurones prennent le relais en PyTorch :

- DQN estime la valeur des actions, REINFORCE règle directement la politique, A2C associe un acteur et un critique qui juge ses choix ;
- PPO borne chaque mise à jour et estime par GAE l'avantage d'une action ;
- SAC traite les actions continues et récompense aussi leur variété (entropie maximale) ;
- GRPO, popularisé par DeepSeek-R1, se passe de critique ; il répartit ici un portefeuille synthétique.

Chaque algorithme illustre un compromis : apprendre de sa propre conduite ou d'une autre (*on-policy*, *off-policy*), viser la valeur ou la politique, accepter plus de biais ou plus de variance.

**Plusieurs agents qui apprennent.** Avec PettingZoo et l'Independent Q-Learning, deux joueurs apprennent le morpion en même temps, chacun de son côté. La théorie des jeux étudie ces jeux à somme nulle ; ici, on cherche l'équilibre en apprenant, sans le calculer. Le [Climbing Game](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-07b-Sur-Generalisation-Climbing-Game-Python.ipynb) montre un échec de coordination : dans 19 essais sur 20, deux apprenants indépendants s'arrêtent sur des actions qui rapportent 5, car chacun sous-évalue celle qui, jouée à deux, rapporterait 11.

**Quand les conditions se compliquent.** Les carnets suivants retirent une hypothèse à la fois :

- Dyna-Q apprend un modèle du monde et s'y entraîne ; l'apprentissage hors ligne se trompe sur les actions absentes de ses données (erreur d'extrapolation) ;
- les récompenses intermédiaires (*reward shaping*) et la difficulté progressive (*curriculum*) aident l'agent, mais une récompense mal formée enseigne autre chose ;
- les POMDP cachent l'état vrai, C51 prédit la distribution des gains au lieu de leur moyenne, la curiosité supplée une récompense trop rare, et les options regroupent plusieurs pas en une décision (RL hiérarchique) ;
- les derniers carnets étudient un agent qui modifie son propre barème, le passage du simulateur au réel et un joueur inspiré d'AlphaZero.

**[Post-training](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/PostTraining/README.md) des modèles de langage.** Les mêmes mécanismes règlent un LLM déjà entraîné : PPO à la manière du RLHF, où la récompense vient de préférences humaines, puis GRPO avec une récompense vérifiable, y compris sur un vrai petit modèle local. Une note peut monter sans que la réponse s'améliore (*reward hacking*) : [dans un carnet](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/PostTraining/RLPT-00c-Anatomie-Reward-Hacking-Python.ipynb), elle passe de 6,61 à 8,68 pendant que la qualité vraie tombe de 0,455 à 0,017. [Un autre](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/PostTraining/RLPT-04-DPO-Offline-contre-GRPO-Online-Python.ipynb) compare DPO, qui apprend hors ligne de paires de réponses, à GRPO, qui apprend en ligne. L'écart (0,802 contre 0,781) est trop faible pour conclure, et le verdict INCONCLUSIVE est conservé tel quel. [GenAI/PostTraining](MyIA.AI.Notebooks/GenAI/PostTraining/README.md) reprend ces techniques sur GPU, avec des solveurs, et vérifie si un gain tient quand le corpus ou la graine changent.

**Une expérience à regarder de près.** [RL-15](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-15-GRPO-Comparatif-Multi-Graines-Python.ipynb) compare PPO et GRPO sur le chariot, avec six graines de hasard, un test de Wilcoxon et un bootstrap. Récompensé à chaque pas, PPO tient 357 pas et GRPO 171. Récompensé seulement en fin de partie, PPO tombe à 26 et GRPO reste à 171. Le classement dépend donc du moment où la récompense arrive.

**[La passerelle RL](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/gateway/README.md).** Le [carnet sur les MDP](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb) sert aussi deux calculs par HTTP, `POST /rl/mdp-value-iteration` et `POST /rl/mdp-policy-iteration`. Sur la même grille, l'itération de la valeur trouve la politique en 19 balayages de Bellman. L'itération de la politique retrouve les mêmes actions en quatre cycles d'évaluation et d'amélioration, dont chacun peut demander plusieurs balayages. Une distribution non normalisée ou un facteur d'actualisation hors bornes donne `invalid`, toujours avec le code HTTP 200 : lisez le corps de la réponse.

**Où cela mène.** Le multi-agent se prolonge dans [GameTheory](MyIA.AI.Notebooks/GameTheory/MultiAgentRL/README.md), qui étudie aussi l'équilibre de Nash. Les MDP généralisent les décisions bayésiennes de [Probas](MyIA.AI.Notebooks/Probas/DecisionTheory/README.md), dont la théorie de l'utilité donne le socle. L'itération de la valeur est parente de l'exploration d'états étudiée dans Search. Dans QuantConnect, acheter et vendre deviennent des actions, et le profit une récompense. Le contraste entre réseaux sans boucle et réseaux récurrents rejoint une question posée par [IIT](MyIA.AI.Notebooks/IIT/README.md).

### NLP -- Du mot aux modèles du langage

Comment transformer un texte en objets que l'on peut analyser, comparer ou classer ? La série part des mots, des étiquettes grammaticales et des dépendances. Elle construit ensuite des modèles probabilistes de séquences, des vecteurs de mots et des classifieurs, le socle classique qui aide à lire les modèles de langage actuels. Les corpus sont petits à dessein : vous pouvez suivre chaque calcul et examiner les erreurs phrase par phrase. Chaque programme écrit à la main est comparé à une bibliothèque de référence (NLTK, hmmlearn, CRFsuite ou scikit-learn), et la série demande si deux modèles d'accord mesurent la même chose.

**Pour commencer :** [du mot aux dépendances](MyIA.AI.Notebooks/NLP/NLP-01-TAL_Du_Mot_Aux_Dependances-Python.ipynb) · **Langages :** Python, des jumeaux C# presque partout, Rust pour la recherche d'information et les vecteurs de mots · **Il faut :** Python et un processeur ordinaire ; pas de clé d'API · [README détaillé](MyIA.AI.Notebooks/NLP/README.md)

Les carnets se suivent dans l'ordre de leurs numéros :

- **Analyser une phrase (01 à 05).** spaCy et les dépendances ; les n-grammes, qui prédisent un mot d'après les précédents, et la perplexité, qui mesure leurs erreurs de prévision ; les modèles de Markov cachés (HMM) et l'algorithme de Viterbi ; les grammaires probabilistes (PCFG) et CYK ; les champs aléatoires conditionnels (CRF), qui étiquettent toute une séquence.
- **Représenter les mots et les documents (06 à 09).** TF-IDF et BM25 pour la recherche d'information ; vecteurs tirés des cooccurrences (PPMI puis SVD) ; word2vec ; sous-mots de FastText, qui donnent un vecteur à un mot jamais vu.
- **Classer, puis distinguer les sens (10 à 12).** Naive Bayes, régression logistique softmax, puis WordNet, un lexique où six mesures de similarité ne classent pas toujours les mots dans le même ordre.

**Une expérience à regarder de près : ce que le contexte apporte.** [NLP-03](MyIA.AI.Notebooks/NLP/NLP-03-HMM-Viterbi-Python.ipynb) étiquette les 53 mots d'un petit test. Donner à chaque mot son étiquette la plus fréquente en réussit 38. Un HMM, qui tient compte de l'étiquette précédente, en réussit 47. Le HMM de NLTK, estimé sans lissage, tombe à 26 : pour lui, une phrase qui contient un mot inconnu a une probabilité nulle.

**[La passerelle NLP](MyIA.AI.Notebooks/NLP/gateway/README.md).** Le même carnet répond à la requête HTTP `POST /nlp/viterbi`. Viterbi retient le meilleur chemin d'états cachés. L'algorithme de l'avant additionne les poids de tous les chemins et donne donc un score au moins aussi élevé. Le calcul se fait en logarithmes, avec un plancher pour les symboles inconnus. Dans l'exemple météo, les poids d'émission ne somment pas à 1 : ne lisez pas ces scores comme des probabilités. Une requête refusée renvoie `invalid` avec le code 200.

**Où cela mène.** Le [support de cours TAL](slides/09-traitement-automatique-langues/slides.md) situe ces fondations dans le passage aux LLM. La série se prolonge dans [GenAI/Texte](MyIA.AI.Notebooks/GenAI/Texte/README.md) : tokenisation, recherche sémantique et évaluation des textes générés.

### GenAI -- IA générative

Comment obtenir une image à partir d'une phrase, faire parler une machine, composer un fond musical, animer une vidéo, ou donner à un modèle de langage l'accès à vos propres outils ? Cette série, l'une des plus vastes du dépôt, va du premier appel d'API à l'application que d'autres utilisent. Vous y apprenez à choisir entre un modèle servi dans le cloud (GPT-5, gpt-image, Whisper) et un modèle ouvert hébergé chez vous (FLUX, Stable Diffusion, Qwen, MusicGen), selon le coût, le contrôle, le débit et la sensibilité des données. Vous apprenez ensuite à combiner ces briques, à spécialiser un modèle et à mesurer ce qu'il vaut. Savoir lire du Python suffit pour commencer.

**Pour commencer :** [configurer son environnement](MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-1-Environment-Setup-Python.ipynb), puis [dialoguer avec un modèle de langage](MyIA.AI.Notebooks/GenAI/Texte/Texte-01-OpenAI_Intro-Python.ipynb) · **Langages :** Python et C#, avec quelques carnets en Rust · **Il faut :** Python ; selon le groupe, une clé d'API, Docker ou un GPU · [README détaillé](MyIA.AI.Notebooks/GenAI/README.md)

#### Préparer son environnement

**[00-GenAI-Environment](MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/README.md)** est le passage obligé : clés d'API, services Docker, puis validation de l'ensemble. Le [mode distant](MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/QUICKSTART.md) s'appuie sur des services déjà hébergés ; le mode local installe ComfyUI et les serveurs d'inférence chez vous. Les derniers carnets organisent le partage d'une carte graphique entre plusieurs agents, par une file de réservation.

**Ce qu'il faut.** Une machine ordinaire suffit, sans GPU. Docker sert aux services d'image, de son et de vidéo hébergés sur votre poste.

#### Produire du texte, des images, du son, de la vidéo et des scènes 3D

**[Texte](MyIA.AI.Notebooks/GenAI/Texte/README.md)** est le socle de tout le reste : rédaction de consignes (*prompt engineering*), sorties structurées, appel de fonctions, recherche documentaire, interpréteur de code, modèles de raisonnement et déploiement local. Un arc agentique ajoute l'orchestration, la mémoire persistante, l'exploration d'un arbre de raisonnements (*Tree of Thoughts*) et l'augmentation du calcul au moment de répondre. D'autres carnets ouvrent la mécanique de l'inférence : contexte long, quantification (stocker les poids sur moins de bits), décodage spéculatif, avec une veine .NET sur LLamaSharp et TensorSharp. [TransformerVariants](MyIA.AI.Notebooks/GenAI/Texte/TransformerVariants/README.md) code les composants des Transformers récents avant de les confronter à Mistral-7B et OLMoE. [LLMs-Locaux-Serving](MyIA.AI.Notebooks/GenAI/Texte/LLMs-Locaux-Serving/README.md) règle un serveur vLLM entre débit, longueur de contexte, qualité et mémoire.

Image, Audio et Video suivent la même montée en quatre niveaux : *Foundation* (premiers appels), *Advanced* (modèles locaux et édition fine), *Orchestration* (plusieurs modèles enchaînés) et *Applications* (cas d'usage). Chacune construit un projet de bout en bout.

**[Image](MyIA.AI.Notebooks/GenAI/Image/README.md)** va des modèles d'OpenAI aux modèles auto-hébergés (FLUX, Stable Diffusion 3.5, Qwen Image Edit, Z-Image/Lumina) pilotés par ComfyUI, où un traitement se décrit comme un graphe de nœuds reproductible. On y apprend à éditer une image plutôt qu'à la régénérer (retouche d'une zone, guidage par ControlNet) et à faire tenir un modèle en mémoire en quantifiant ses poids (INT4, FP8). Le projet est un générateur de visuels pédagogiques. Le rayon [05-History](MyIA.AI.Notebooks/GenAI/Image/05-History/README.md) remonte aux générateurs symboliques, à la démoscène et aux premiers réseaux antagonistes.

**[Audio](MyIA.AI.Notebooks/GenAI/Audio/README.md)** couvre la chaîne vocale : transcription (Whisper), synthèse (OpenAI, Kokoro, Chatterbox), clonage de voix (XTTS), parole expressive guidée par des balises de prosodie. S'y ajoutent la musique (MusicGen, YuE, ACE-Step), la séparation des sources (Demucs), des modèles qui répondent à des questions sur un enregistrement, et la diffusion audio reconstruite depuis zéro. Le projet est un podcast entièrement généré, voix clonée et fond musical compris.

**[Video](MyIA.AI.Notebooks/GenAI/Video/README.md)** est la modalité la plus gourmande en calcul : compréhension de séquences (GPT-5, Qwen-VL), génération de mouvement (HunyuanVideo, Wan, CogVideoX, Stable Video Diffusion, LTX-Video, puis LTX-2 qui produit l'image et le son ensemble), agrandissement par Real-ESRGAN et interpolation d'images, par mélange linéaire, comparé au principe de RIFE. Un carnet lit la [licence d'un modèle vidéo](MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-6-Video-Architecture-Licensing-Python.ipynb) dont les poids sont interdits d'usage dans l'Union européenne, mais non le service en ligne du même éditeur. Le projet transforme un script en vidéo pédagogique animée.

**[3D](MyIA.AI.Notebooks/GenAI/3D/README.md)** reconstruit NeRF depuis zéro : un réseau apprend la couleur et la densité en chaque point d'une scène, et chaque équation de l'article devient du code à relire. Un carnet mesure ensuite cinq limites de la méthode, avant de passer aux nuages de gaussiennes entraînés avec `gsplat`. Les suivants génèrent une scène au lieu de la rendre, voxel par voxel, par *flow matching*. D'autres comparent, à matériel égal, le champ appris au rendu analytique par les spineurs et twisteurs de Penrose, reconstruisent un terrain par photogrammétrie, ou font écrire par un modèle le programme qui construit un objet dans Blender.

Ce qu'il faut dépend de la modalité :

| | Machine ordinaire | Clé d'API | GPU |
|---|---|---|---|
| Texte | composants de Transformers, gouvernance d'agents | la plupart des carnets (OpenAI ou serveur compatible) | modèles servis en local |
| Image | opérations de base, art symbolique | modèles d'OpenAI | ComfyUI et Forge, locaux ou distants |
| Audio | traitement du signal, voix Kokoro, diffusion depuis zéro | synthèse, transcription et temps réel d'OpenAI | clonage, musique, séparation, écoute |
| Video | montage, licence | GPT-5, services en ligne | génération locale |
| 3D | la plupart des carnets | aucune | `gsplat` ; conseillé pour les voxels 64³ et Blender |

Un projet d'intégration les réunit : le texte structure un script, l'image l'illustre, l'audio le narre, la vidéo l'assemble, et Semantic Kernel orchestre l'ensemble avec des agents.

#### Construire une application

**[Semantic Kernel](MyIA.AI.Notebooks/GenAI/SemanticKernel/README.md)** est le kit d'orchestration d'agents de Microsoft, étudié en Python et C# : plugins, agents, filtres, stockage vectoriel, processus, multimodalité et MCP (*Model Context Protocol*, le protocole qui expose des outils à un modèle). Son projet, NotebookMaker, réunit trois agents (Admin, Coder, Reviewer) qui rédigent eux-mêmes des carnets pédagogiques.

**[Agent Framework](MyIA.AI.Notebooks/GenAI/AgentFramework/README.md)** prend la suite de Semantic Kernel chez Microsoft, avec un dossier et un environnement propres. Chaque carnet porté garde le numéro de son original, qui reste en place : les deux versions se lisent côte à côte, et leur écart devient un sujet de cours. On y trouve Fort Boyard, une partie de devinettes entre agents, et le carnet MCP.

**[RAG et Mémoire Sémantique](MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/README.md)** enseigne la recherche documentaire augmentée : retrouver les bons passages d'un corpus, puis les donner au modèle pour qu'il réponde en les citant. Le parcours reconstruit les plongements (représentations d'un texte en vecteurs) et la tokenisation, compare les stockages vectoriels, puis utilise Kernel Memory dans un processus C#, comme service, en recherche hybride et sur des documents multimodaux. Il finit par la recherche dans des diapositives et la rédaction d'un rapport sourcé. Qdrant, la base vectorielle étudiée, ancre aussi des agents de codage dans l'historique de leurs conversations et le code des dépôts.

**[Intégrations .NET](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/README.md)** montre comment une application C# accueille un modèle :

- [Aspire](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/README.md) décrit modèles, bases vectorielles, services, secrets, santé et télémétrie dans un programme compilé et typé, l'AppHost, au lieu de fichiers Compose et de scripts. Au programme : l'orchestration GPU et multi-machines, OpenTelemetry, la diffusion des réponses par *Channels*, les tests avec conteneurs éphémères, des garde-fous Roslyn exécutés à la compilation et le routage entre plusieurs modèles.
- [Scrutor](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Scrutor/README.md) découvre par convention les classes qui répondent aux requêtes ; c'est l'entrée la plus simple.
- [CopilotSDK](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/CopilotSDK/README.md) pilote un agent GitHub Copilot depuis C#, suit ses événements et décide de ses permissions.
- [Orleans](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Orleans/README.md) donne à chaque session un acteur qui garde son état : [une conversation de trois tours](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Orleans/Orleans-03-Persistance-Redis-CSharp.ipynb) survit à l'arrêt du processus avec Redis et disparaît avec le stockage en mémoire.
- [EF Core](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/EFCore-01-Requetes-Compilees-CSharp.ipynb) étend les garanties du compilateur aux requêtes ; la version compilée y est 2,93 fois plus rapide que la version directe.
- [CSharpRepl](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/CSharpRepl/README.md) branche une console sur un processus .NET vivant pour l'observer et le corriger sans l'arrêter.

**[Plateformes conversationnelles](MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/README.md)** montre ce qui sépare un modèle qui répond d'un service : une interface, des comptes, une mémoire, des outils et un exploitant. Deux terrains y sont étudiés ; leur [comparatif](MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/02-Comparatif/comparatif-owui-vs-ai-engine.md) traite le choix comme une décision d'architecture.

- [Open WebUI](MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/README.md) est une plateforme autonome, auto-hébergée. Un [tour guidé](MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/00-Tour-Plateforme/README.md) montre le comportement attendu, puis des [tests de bout en bout avec Playwright](MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/README.md) le vérifient : authentification, réponses en flux, documents, outils MCP, instances multiples, intégration continue.
- [AI Engine](MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/README.md) ajoute l'IA à un site WordPress existant, avec son contenu et ses visiteurs. Les carnets pilotent l'extension par son API, sur une instance jetable montée puis détruite : chatbots, formulaires conditionnels, visiteurs anonymes, plusieurs fournisseurs, ingestion d'un corpus long, séparation des espaces vectoriels de recette et de production, dérive d'un assistant et vérification d'un rendu. MCP y est traité dans les deux sens : consommer un serveur d'outils, et exposer WordPress comme serveur.

**[CaseStudies](MyIA.AI.Notebooks/GenAI/CaseStudies/README.md)** réunit des projets complets adaptés de réalisations étudiantes : un duel verbal entre agents illustré par des images, un générateur de recettes, un chatbot médical à plugins et un jeu inspiré de Fort Boyard. On y apprend où placer la logique métier, comment empêcher deux agents de tourner en rond, quand arrêter une conversation.

**Du prototype au service.** Si un assistant documentaire cite une version périmée d'un règlement, regardez d'abord les passages transmis au modèle. Si la bonne page y figure, examinez la consigne et la réponse ; sinon, reprenez la recherche. Vérifiez aussi que le destinataire d'une conversation partagée peut ouvrir la source citée.

**Ce qu'il faut.** Une machine ordinaire, sans clé, pour les premières étapes de la recherche documentaire, Scrutor, EF Core et CSharpRepl. Semantic Kernel et les études de cas demandent une clé OpenAI ou un serveur compatible ; CopilotSDK, un abonnement Copilot. Docker sert à l'instance WordPress, au service Kernel Memory et à une partie d'Aspire, dont les premiers carnets utilisent un GPU.

#### Adapter un modèle

**[FineTuning](MyIA.AI.Notebooks/GenAI/FineTuning/README.md)** donne les recettes. LoRA et QLoRA n'entraînent qu'une fraction des paramètres : dans [le carnet d'introduction](MyIA.AI.Notebooks/GenAI/FineTuning/FT-01-Introduction-FineTuning-Python.ipynb), 294 912 sur plus de 124 millions, soit 0,24 %. Le SFT (affinage supervisé) apprend un format de réponse, le DPO aligne le modèle sur des préférences, et la fusion de modèles combine plusieurs spécialisations. Le parcours va d'un LoRA écrit à la main aux modèles qui lisent des images, en vérifiant ce qui tient sur le GPU disponible.

**[PostTraining](MyIA.AI.Notebooks/GenAI/PostTraining/README.md)** explique pourquoi ces recettes marchent, en remontant la chaîne qui fabrique un assistant : SFT, RLHF (renforcement à partir de préférences humaines), DPO, GRPO, puis RLVR (renforcement à récompense vérifiable). La fonction de coût y est expliquée avant le code, pour que l'on sache pourquoi DPO se passe d'un modèle de récompense et GRPO d'un critique, ce réseau auxiliaire qui estime la valeur d'une situation.

- **Depuis zéro, sur un problème jouet.** [GRPO](MyIA.AI.Notebooks/GenAI/PostTraining/PT-08-grpo_from_scratch_toy_env-Python.ipynb) et [RLOO](MyIA.AI.Notebooks/GenAI/PostTraining/PT-09-rloo_from_scratch_toy_env-Python.ipynb) remplacent le critique par une statistique de groupe ; [GAE](MyIA.AI.Notebooks/GenAI/PostTraining/PT-10-gae_from_scratch_toy_env-Python.ipynb) en garde un, avec un réglage qui arbitre entre biais et variance. Sur une décision unique, ce réglage n'a aucun effet ; [il en retrouve un](MyIA.AI.Notebooks/GenAI/PostTraining/PT-12-multistep_delayed_credit-Python.ipynb) quand la récompense dépend de toute une séquence. Les corrections DAPO et Dr. GRPO réparent ensuite les biais que la normalisation de GRPO introduit.
- **Sur un vrai modèle.** Qwen3.5-0.8B, en QLoRA 4 bits, est entraîné contre des récompenses vérifiées par [Z3](MyIA.AI.Notebooks/GenAI/PostTraining/PT-11a-grpo_rlvr-Python.ipynb), un solveur de contraintes, ou par [SymPy](MyIA.AI.Notebooks/GenAI/PostTraining/PT-11b-grpo_rlvr_on_verifiers-Python.ipynb). Un détecteur surveille pendant l'entraînement le *reward hacking*, quand le modèle gagne la récompense sans faire la tâche. Le pic de mémoire mesuré avec SymPy est de 2,05 Go, à la portée d'une carte de 8 Go.
- **Vers la recherche.** D'autres carnets contrôlent un modèle par l'interprétabilité ou prennent pour récompense une preuve formelle (Dafny, Lean).

**Ce que l'on peut attribuer à l'entraînement.** Un gain se déclare sur plusieurs graines ou ne se déclare pas. Rejoué sur quatre graines et cent pas, [l'entraînement vérifiable](MyIA.AI.Notebooks/GenAI/PostTraining/PT-11d-rlvr_multiseed-Python.ipynb) ne montre aucune amélioration significative entre ses premiers et ses derniers pas. [Un plan croisé](MyIA.AI.Notebooks/GenAI/PostTraining/PT-23-Factoriel-Encodeur-Volume-Python.ipynb) fait varier séparément l'encodeur et le volume d'exemples : passer de 1 400 à 2 800 exemples améliore les deux encodeurs (exactitude de 0,654 à 0,708 pour l'un, de 0,678 à 0,739 pour l'autre), tandis que l'effet propre de l'encodeur reste indécis.

**Ce qu'il faut.** Le LoRA écrit à la main et les algorithmes depuis zéro tournent sur processeur, sans clé. Les entraînements de modèles réels demandent un GPU NVIDIA ; plusieurs ont tourné sur des cartes de 8 Go.

#### Évaluer et sécuriser

**Évaluer un texte ou un agent.** Dans la série Texte, un carnet compare [mesures automatiques et modèle juge](MyIA.AI.Notebooks/GenAI/Texte/Texte-22-Evaluating_Generated_Text-Python.ipynb), un autre mesure le [succès, le coût et la sûreté d'un agent](MyIA.AI.Notebooks/GenAI/Texte/Texte-13b-Agent_Evaluation-Python.ipynb). Un troisième, sur la [gouvernance](MyIA.AI.Notebooks/GenAI/Texte/Texte-13c-Agent_Gouvernance-Python.ipynb), calcule qu'avec 99 % de fiabilité par étape, une chaîne de vingt-cinq appels n'aboutit que dans 77,8 % des cas.

**[FallacyDetection](MyIA.AI.Notebooks/GenAI/FallacyDetection/README.md)** cherche à reconnaître un sophisme et à savoir pourquoi le modèle l'a reconnu. La série veut distinguer ce qu'un affinage mémorise, comme le motif « du général au particulier », de ce qu'un post-entraînement réemploie sur des cas inédits. L'arbitre prévu est l'autoencodeur parcimonieux (SAE), un réseau auxiliaire qui décompose l'activité interne d'un modèle en traits lisibles. Le critère, fixé d'avance, est d'en disposer sur au moins trois tailles de modèle. Trois bases Qwen3.5 en ont ; les entraînements restent à faire.

La difficulté tient aux données, traitées en premier. [L'inventaire des corpus](MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-02-fallacy-datasets-landscape-Python.ipynb) vérifie leur accès réel, et [la mesure de couverture](MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-03-taxonomy-coverage-gap-Python.ipynb) constate qu'ils ne touchent que 27 des 894 sophismes terminaux de la taxonomie Argumentum, soit 3 %. D'où un [corpus synthétique en préparation](MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-05-dataset-builder-Python.ipynb), qui croise 167 scénarios de discours avec 1 407 sophismes et 222 vertus argumentatives.

**[HumorDetection](MyIA.AI.Notebooks/GenAI/HumorDetection/README.md)** applique la même démarche à l'humour. Son premier carnet, en Python, C# et Rust, oppose la détection binaire (drôle ou non) à une typologie par forme. Le corpus à plusieurs annotateurs, avec leur accord mesuré, est l'étape suivante.

**[Security](MyIA.AI.Notebooks/GenAI/Security/README.md)** étudie la supervision d'un modèle par un autre moins capable, à partir de jeux comme Nim, puis les portes dérobées, le contrôle par interprétabilité et la surface d'attaque des outils d'un agent : injection par la description, outil modifié après son approbation (*rug pull*), collision de noms. Dans [le carnet sur le refus](MyIA.AI.Notebooks/GenAI/Security/Control/Security-08-Control-Refusal-Direction-Python.ipynb), un petit modèle entraîné sur place refuse toutes les demandes à risque ; retirer une seule direction de son activité interne ramène ce taux à zéro, sans changer ses réponses aux demandes bénignes. Un dernier volet mène la *red team*, l'attaque volontaire de son propre système, au-delà de l'injection.

**[`_research`](MyIA.AI.Notebooks/GenAI/_research/README.md)** conserve les mesures faites avant d'écrire un cours. Un pilote compare le tokenizer C# de Microsoft.ML.Tokenizers à celui de Qwen, chargé par PythonNet : les identifiants coïncident sur le corpus testé une fois réglés le découpage préalable, le codage par octets, la normalisation NFC et les tokens ajoutés. S'y ajoutent un essai partiel des services quantifiés et l'[inventaire des SAE Qwen](MyIA.AI.Notebooks/GenAI/_research/qwen_sae_inventory.md) dont dépendent FallacyDetection et la série ICT.

**Ce qu'il faut.** FallacyDetection, HumorDetection, la supervision et le carnet sur le refus tournent sur processeur, sans clé. L'évaluation des textes demande une clé ; les carnets d'attaque et de défense des agents, une clé ou un modèle servi en local.

#### Coder avec un assistant

**[Vibe-Coding](MyIA.AI.Notebooks/GenAI/Vibe-Coding/README.md)** propose des ateliers progressifs sur [Claude Code](MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/README.md) et [Roo Code](MyIA.AI.Notebooks/GenAI/Vibe-Coding/Roo-Code/README.md), de la première session aux compétences, sous-agents, serveurs MCP et *hooks* (scripts déclenchés par les actions de l'agent). [Claw-Systems](MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claw-Systems/README.md) présente des agents autonomes en conteneur, et [Claudish](MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claudish/README.md) un proxy qui relie un même assistant à plusieurs fournisseurs de modèles.

Quand un agent produit le code, il faut savoir qui le relit et quelles garanties restent indépendantes de lui. L'analyseur Roslyn [MyIA.AgentSafetyAnalyzer](MyIA.AI.Notebooks/GenAI/Vibe-Coding/analyzers/README.md) en apporte à la compilation : règles de sécurité, correction automatique des secrets écrits en dur, registre des suppressions et tests. Il est distinct d'AgentGuard.Analyzers, le volet Roslyn d'Aspire.

**[activites](MyIA.AI.Notebooks/GenAI/activites/README.md)** rassemble des activités d'IA générale, chacune reliée à la série qui enseigne la notion, et des TP d'équipe sur l'IA générative. Les [tutoriels](MyIA.AI.Notebooks/GenAI/tutorials/README.md) sont classés par fournisseur ou par usage.

**Ce qu'il faut.** VS Code et une clé OpenRouter ou Anthropic pour les ateliers. L'analyseur ne demande que .NET. Aucun GPU.

#### À regarder de près dans GenAI

[Le carnet de recherche avancée](MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-02-Retrieval-Avance-Python.ipynb) compare, sur vingt questions et soixante documents, quatre façons de retrouver le bon passage, sur processeur et sans clé. HyDE demande à un modèle d'écrire une réponse hypothétique, puis cherche les documents qui lui ressemblent ; le reclassement relit les premiers résultats avec un modèle plus fin.

| Configuration | Rappel dans les dix premiers | nDCG@10 (qualité du classement) |
|---|---|---|
| Recherche simple | 0,883 | 0,805 |
| HyDE | 0,383 | 0,341 |
| Reclassement | 0,883 | 0,828 |
| HyDE et reclassement | 0,383 | 0,377 |

Le générateur choisi, très petit, recopie la consigne en mélangeant deux langues, et la recherche s'égare avec lui. Le reclassement améliore l'ordre, mais ne rattrape pas les documents que la recherche a manqués. Mesurez donc une méthode réputée sur vos données avant de l'adopter.

[Un carnet de sécurité](MyIA.AI.Notebooks/GenAI/Security/Capability/Security-12-Capability-Plan-Data-Separation-Python.ipynb) mesure aussi un coût. Un agent sans défense y obéit à une instruction piégée sur quarante. Deux protections n'en laissent passer aucune, mais la plus stricte n'accomplit que 7 tâches ordinaires sur 40, contre 29 sans défense.

#### Où mène GenAI

- L'étude des sophismes complète [ArgumentAnalysis](MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/README.md) et prolonge la strate 6 de la [série ICT](MyIA.AI.Notebooks/IIT/ICT-Series/README.md).
- Le post-entraînement s'appuie sur l'[apprentissage par renforcement](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/README.md) ; la récompense par preuve formelle rejoint [Lean](MyIA.AI.Notebooks/SymbolicAI/Lean/README.md).
- L'[apprentissage profond](MyIA.AI.Notebooks/ML/ApprentissageProfond/README.md) donne les bases de NeRF et des Transformers ; la [série NLP](MyIA.AI.Notebooks/NLP/README.md), le traitement classique du langage.

#### Symmetry -- Art génératif de symétrie

Classer les symétries en les dessinant : chaque carnet applique à un motif de base les opérations d'un groupe, pour montrer ce que la cristallographie compte. Ces carnets Python du rayon [Image/05-History](MyIA.AI.Notebooks/GenAI/Image/05-History/README.md) tournent sur processeur.

- [Les frises](MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0d-Groupes-De-Frise-Python.ipynb) : les 7 groupes à une dimension. Le motif est tiré au hasard à partir d'une graine ; sans elle, chaque exécution dessine d'autres illustrations. Le lemme de Burnside compte ensuite les coloriages distincts ; une énumération contrôle le résultat.
- [Les pavages](MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0f-Groupes-De-Pavage-Python.ipynb) : les 17 groupes du plan (papier peint), dont un moteur exact calcule la signature sans consulter de table.
- [Les rosaces](MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0g-Groupes-De-Rosace-Python.ipynb) : les symétries autour d'un point. Deux calculs indépendants y retrouvent les seuls ordres de rotation qu'un réseau périodique autorise : 1, 2, 3, 4 et 6.

L'idée vient d'un livre de coloriage sur la théorie des groupes, cité dans les carnets et réécrit ici de façon indépendante. Les frises ne demandent que numpy et matplotlib ; les autres ajoutent le [moteur de symétrie du dépôt](scripts/symmetry/README.md), écrit avec la seule bibliothèque standard.

### QuantConnect -- Trading algorithmique

Une stratégie de trading gagne de l'argent sur dix ans d'historique : est-elle bonne, ou a-t-elle eu de la chance ? Vous apprenez ici à écrire une stratégie, à la rejouer sur des données passées (*backtest*), puis à la suivre en simulation sur les cours du jour (*paper trading*), sans engager de capital. L'outil est **LEAN**, le moteur open source de QuantConnect. Le fil conducteur est l'évaluation : données que la stratégie n'a jamais vues, coûts de transaction, essais répétés, tests statistiques. Il suffit de programmer en Python et de savoir ce qu'est un rendement. Rien ici n'est un conseil d'investissement.

**Pour commencer :** [configuration et premier backtest](MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-01-Setup-Python.ipynb), ou [la recherche autonome](MyIA.AI.Notebooks/QuantConnect/research/README.md) sans compte · **Langages :** Python, C# et Lean 4, avec quelques carnets en Rust · **Il faut :** un compte QuantConnect gratuit pour le cours · [README détaillé](MyIA.AI.Notebooks/QuantConnect/README.md) · [Stratégies](MyIA.AI.Notebooks/QuantConnect/projects/README.md)

#### Apprendre à écrire une stratégie

**[Le cours](MyIA.AI.Notebooks/QuantConnect/Python/README.md)** commence par la plateforme, avant tout modèle : données, sélection des titres (l'*univers*), actions, options, contrats à terme, devises, types d'ordres, gestion du risque. Vient ensuite l'*Algorithm Framework* de LEAN, qui sépare le signal (*Alpha*), la construction du portefeuille, l'exécution et le contrôle du risque : une pièce se remplace sans réécrire les autres. L'IA arrive après : données alternatives, analyse de sentiment, forêts aléatoires et XGBoost, réseaux pour séries temporelles (LSTM, Transformers, autoencodeurs), apprentissage par renforcement, modèles de langage comme sources de signaux, régimes de marché, mise en production.

Selon le carnet, vous copiez son code dans un projet LEAN, vous menez une recherche dans un *QuantBook* (le carnet interactif de la plateforme) ou vous travaillez hors de QuantConnect. Certains expliquent comment rester dans l'offre gratuite. Le livre de référence est *Hands-On AI Trading*, de Jared Broad, fondateur de QuantConnect ; une [table de correspondance](MyIA.AI.Notebooks/QuantConnect/BOOK_MAPPING.md) relie ses exemples aux carnets.

**[Le cours partenaire](MyIA.AI.Notebooks/QuantConnect/partner-course-quant-trading/README.md)** sert aux classes des écoles partenaires, que Jared Broad parraine par l'offre Trading Firm. Ses gabarits sont gradués : croisement de moyennes mobiles sur une cryptomonnaie, puis classement d'actions par leur performance passée (*momentum*) avec l'Algorithm Framework, puis forêt aléatoire sur le bitcoin, ré-entraînée chaque mois. Exemples d'instructeur et carnets QuantBook suivent le cycle : idée, recherche, backtest, déploiement. Certains reprennent des modèles du pipeline décrit plus bas, dont une nouvelle validation a fait retirer plusieurs conclusions favorables. L'exemple de rotation sectorielle passe ainsi d'un ratio de Sharpe de 2,53 sur moins de sept mois à 0,70 sur 410 semaines. Ce ratio divise le rendement obtenu au-delà d'un placement sans risque par sa variabilité.

**[Les examens](MyIA.AI.Notebooks/QuantConnect/examens/README.md)** proposent des questionnaires de rattrapage avec corrigés, et renvoient de chaque notion à son carnet. Un exercice les prolonge : partir du compte rendu d'un backtest et remonter jusqu'au premier ordre. Les titres existaient-ils à cette date ? L'indicateur était-il déjà calculable ? Le capital suffisait-il ? Quel prix a-t-on réellement obtenu ?

#### Ce qu'un backtest établit

**[Le catalogue de stratégies](MyIA.AI.Notebooks/QuantConnect/projects/README.md)** va du momentum multi-actifs et des facteurs Fama-French aux options couvertes, au retour à la moyenne et aux modèles appris. Les performances y varient volontairement : quelques stratégies dépassent leur indice, beaucoup seulement dans certains régimes de marché, d'autres perdent. Selon les projets, vous trouverez le code, un carnet de recherche local et les métriques relevées sur le cloud. Trois d'entre eux montrent comment un bon ratio de Sharpe se défait ; ne comparez pas ces chiffres entre projets : périodes et conventions changent.

- **Le choix des titres.** Un [croisement de moyennes](MyIA.AI.Notebooks/QuantConnect/projects/EMA-Cross-Alpha/README.md) sur cinq actions technologiques atteint 1,12 de 2015 à 2024, contre 0,54 pour SPY, le fonds qui suit l'indice S&P 500. Détenir ces cinq titres sans aucun signal donne 1,13, avec 500 ordres au lieu de 3 812 : l'avantage vient d'actions choisies en connaissant la suite.
- **La date de l'univers.** [TrendWeather](MyIA.AI.Notebooks/QuantConnect/projects/TrendWeatherPointInTime/README.md) obtient 1,22 avec une liste d'actions dressée en 2026, et 1,05 quand la liste est reconstruite chaque mois avec ce qu'on savait alors. L'écart avec SPY (0,79) reste dans la marge d'erreur.
- **L'assemblage.** Un [composite](MyIA.AI.Notebooks/QuantConnect/projects/Framework_Composite_MomentumRegime/README.md) devait additionner deux stratégies, mais le moteur ne retenait que le dernier signal émis pour chaque titre, et la première restait sans effet. Corrigé, il obtient 0,70, contre 0,87 pour la meilleure des deux, seule.

**[Les jumeaux C#](MyIA.AI.Notebooks/QuantConnect/CSharp/README.md)** refont en .NET les calculs de carnets Python ; un registre note leurs écarts connus. [La valorisation des dérivés](MyIA.AI.Notebooks/QuantConnect/CSharp/QC-06b-Valorisation-Derives-CSharp.ipynb) calcule le prix d'une même option d'achat par la formule de Black-Scholes, avec une fonction normale écrite depuis le bas (10,4506), par un arbre binomial, dont l'erreur oscille selon la parité du nombre de pas, et par simulation de Monte-Carlo (10,4546 à ± 0,0288). Suivent l'exercice anticipé d'une option de vente et l'option asiatique, sans formule exacte.

[La validité d'un backtest](MyIA.AI.Notebooks/QuantConnect/CSharp/QC-12b-Validite-Backtests-CSharp.ipynb) simule des stratégies sans aucun avantage : un Sharpe d'au moins 0,787 y apparaît dans 1,9 % des cas si l'on examine une seule variante, et dans 14,2 % si l'on garde la meilleure de huit. Le carnet mesure aussi l'erreur-type du Sharpe et la dérive d'un backtest sans date de fin, puis explique le Sharpe probabiliste et le seuil que LEAN applique.

**Quand la date change le sens d'un score.** Un [carnet de classification](MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-19-ML-Supervised-Classification-Python.ipynb) prédit la direction d'un cours synthétique. Annoncer toujours la direction la plus fréquente de la période d'entraînement donne 36,6 % de réponses justes ; réglée après coup sur la période de test, la même règle monte à 63,4 %. Le modèle, à 84,8 %, gagne 48 points sur la première et 21 sur la seconde, mais seule la première était utilisable le jour du premier ordre. Ce signal simulé est régulier ; sur un marché réel, le carnet attend 50 à 60 %.

#### Chercher, entraîner, démontrer

**[La recherche autonome](MyIA.AI.Notebooks/QuantConnect/research/README.md)** éprouve une idée sur des données publiques, avec yfinance, pandas et scikit-learn, avant de la porter sur LEAN : facteurs, allocation, volatilité réalisée, premiers agents par renforcement. Les verdicts négatifs y comptent autant que les succès, de la fréquence d'échantillonnage au réglage des récompenses. Le mardi arrive ainsi en tête sur les cinq périodes d'apprentissage ; n'investir que ce jour-là donne ensuite un Sharpe de −1,02, contre 0,86 pour qui garde ses titres.

**[Le pipeline d'entraînement](MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/README.md)** entraîne et juge des modèles de prévision : LSTM, Transformer, PatchTST, iTransformer, Mamba, réseaux sur graphes, Decision Transformer, mélanges d'experts. S'y ajoutent des modèles de fondation employés sans ré-entraînement (Chronos-Bolt, Kronos) et des modèles de volatilité (HAR, GARCH, HEAVY, régimes markoviens). Selon la tâche, on avance la fenêtre de test dans le temps (*walk-forward*), on répète l'entraînement sur plusieurs graines, on vérifie par le test de Diebold-Mariano qu'un écart dépasse le hasard et on déduit les coûts. Certaines expériences écartent les géants technologiques pour limiter le biais de survie. Le verdict est `BEATS`, `NO BEATS` ou `INCONCLUSIVE` ; la majorité des modèles est rejetée, et ces échecs sont documentés. [Le suivi en ombre](MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/shadow/README.md) gèle une stratégie, puis la rejoue chaque mois sur des données nouvelles. L'entraînement surveille la température du GPU et tourne sur du matériel courant.

**[kelly_lean](MyIA.AI.Notebooks/QuantConnect/kelly_lean/README.md)** demande quelle part de son capital risquer sur un pari favorable. Le critère de Kelly répond `f* = (b·p − q) / b`, où `p` est la probabilité de gagner, `q` celle de perdre et `b` le gain par unité misée. La sous-série prouve en Lean 4, avec Mathlib, que cette fraction, et elle seule, maximise la croissance logarithmique du capital. La preuve suppose `p` connue. [Un carnet compagnon](MyIA.AI.Notebooks/QuantConnect/kelly_lean/Kelly-02-Companion-Optimist-Bias-Python.ipynb) mesure ce qui arrive quand `p` est estimée : pour `p` = 0,55, une erreur d'écart-type 0,05 divise la croissance par deux, et une erreur de 0,10 la rend négative.

#### À regarder de près dans QuantConnect

Un réseau peut prévoir un rendement, dont on tire une position, ou apprendre directement l'action à prendre. Le pipeline a d'abord donné l'avantage à la seconde voie : le *Decision Transformer* semblait battre la simple détention sur 24 titres sur 26. Or ce modèle reçoit en entrée la performance qu'il lui reste à atteindre, et ce nombre était calculé, pendant le test, avec les rendements futurs. [Réévalué sans cette information](MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/QCPipeline-07-L4-Decision-Transformer-Python.ipynb), il ne franchit le seuil sur aucun des 25 titres mesurés ; PatchTST, qui prévoit le rendement, n'y parvient pas non plus. Les positions du *Decision Transformer* suivent à 0,94 de corrélation celles de la règle de momentum qui avait produit ses exemples : il a appris à l'imiter. Avant de comparer deux modèles, reconstituez ce que chacun pouvait savoir à chaque ordre.

#### Ce qu'il faut

Une machine ordinaire, sans compte, suffit à la plupart des recherches autonomes, aux jumeaux C# (.NET) et à Kelly. Le compte gratuit ouvre les backtests, le *paper trading* et QuantBook, dans la limite d'un [quota mensuel de calcul](MyIA.AI.Notebooks/QuantConnect/GETTING-STARTED.md). Une offre payante ajoute certaines données, le GPU en ligne et le trading réel, que le cours ne demande jamais. Un GPU local sert au pipeline et aux réseaux profonds du cours.

#### Où mène QuantConnect

**ML** rencontre ici des données de marché, **RL** y retrouve ses gradients et sa méfiance envers le surapprentissage, **Probas** aide à gérer le risque, **Search** à régler les hyperparamètres et **GenAI** à lire le sentiment d'un texte. Un `NO BEATS` vérifié y vaut mieux qu'un « prometteur » sans preuve.

### IIT -- Théorie de l'Information Intégrée

Peut-on mesurer à quel point un système forme un tout ? La théorie de l'information intégrée (IIT) de Giulio Tononi répond par un nombre, **Φ** : ce que le réseau perd quand on le coupe en deux là où il en souffre le moins. Elle relie ensuite ce nombre à la conscience. L'hypothèse est contestée, et cette série est la plus spéculative du dépôt. Vous y apprendrez à calculer Φ sur de petits réseaux, puis à dire ce que ce nombre permet d'affirmer. La sous-série **ICT**, un programme de recherche mené dans le dépôt, applique la même exigence à des systèmes qui évoluent. Le public va des sciences cognitives à la philosophie ; il suffit de connaître les graphes et la logique booléenne.

**Pour commencer :** [le premier Φ, sur trois nœuds](MyIA.AI.Notebooks/IIT/IIT-01-IntroToPyPhi-Python.ipynb) · **Langages :** Python, C#, Rust et Lean 4 · **Il faut :** un environnement Python 3.9 réservé à PyPhi, qu'[un script installe](MyIA.AI.Notebooks/IIT/scripts/setup_pyphi_env.ps1) ; un GPU pour une part d'ICT · [README détaillé](MyIA.AI.Notebooks/IIT/README.md)

**Calculer Φ.** On part d'un petit réseau de portes XOR, décrit par sa matrice de transition, avec PyPhi, la bibliothèque de référence du laboratoire Tononi. Le calcul cherche la coupure la moins dommageable, la *partition d'information minimale*. Suivent les répertoires de causes et d'effets et les mécanismes les plus irréductibles. Le nombre de coupures explose vite et le calcul exact s'arrête vers huit nœuds ; on regroupe alors les nœuds (*coarse-graining*) et l'on compare les échelles.

Encore faut-il choisir la frontière du système. Dans [IIT-04](MyIA.AI.Notebooks/IIT/IIT-04-Le-Probleme-de-Frontiere-Python.ipynb), un réseau de quatre éléments a un Φ nul, alors que deux de ses paires atteignent 1 à égalité. La théorie ne retient qu'un sous-système, le *complexe majeur* : c'est son postulat d'exclusion. Le logiciel en affiche un, que seul son ordre de parcours désigne. L'information efficace, une autre mesure, préfère le réseau entier.

**Discuter Φ.** L'IIT a inspiré un indice clinique, le *Perturbational Complexity Index*, qui aide à évaluer des patients non communicants. Elle sert aussi de cas d'école sur ce qui rend scientifique une théorie de l'esprit. [IIT-05](MyIA.AI.Notebooks/IIT/IIT-05-Lentilles-et-Dissociations-Python.ipynb) met six autres théories sur le même banc : *Global Workspace*, *Global Neuronal Workspace*, traitement prédictif, théories d'ordre supérieur, *Attention Schema* et modèle de soi transparent. Une théorie n'y entre que par un contraste mesurable. [IIT-06](MyIA.AI.Notebooks/IIT/IIT-06-L-Objet-qui-a-Mordu-IIT-Python.ipynb) rejoue l'objection d'Aaronson : un objet mathématique banal dont le Φ devient énorme. Les carnets 07 à 09 démontrent en Lean, sans étape admise, des énoncés sur de très petits systèmes ([`iit_lean`](MyIA.AI.Notebooks/IIT/iit_lean/)).

**[ICT](MyIA.AI.Notebooks/IIT/ICT-Series/README.md), des états aux trajectoires.** L'IIT mesure un état ; ICT (*Integrated Causal Trajectories*) mesure ce qu'une suite d'états fait apparaître. Trois gains sont calculés : l'émergence causale au sens de Hoel (la vue d'ensemble prédit-elle mieux que le détail ?), la surprise des transitions (énergie libre) et la compression (MDL, la description la plus courte). Un gain ne compte que s'il dépasse un mélange aléatoire et un modèle de contrôle. Le [cadrage](MyIA.AI.Notebooks/IIT/ICT-Series/ICT-0-Framing.md) range les systèmes étudiés en sept strates, du plus transparent au plus opaque :

1. le tri auto-organisé d'un tableau ;
2. la morphogenèse : réaction-diffusion de Gray-Scott, paysages d'attracteurs, signaux d'alerte précoce ;
3. les agents, réactifs, inhibés au sens de Laborit, puis stratèges à la Axelrod ;
4. les grandeurs de base hors modèle de langage : identité MDL, ε-machine (plus petit automate prédictif), flèche du temps, budget de réversibilité ;
5. les représentations internes d'un transformer réel, lues par un autoencodeur parcimonieux (SAE) ;
6. le discours ;
7. les *freebits* d'ordre 2, degrés de liberté qu'aucune histoire causale antérieure ne détermine.

Entre la quatrième strate et la cinquième se place le *grokking*, moment où un réseau généralise longtemps après avoir appris par cœur. D'autres expériences traversent les strates : prégnance selon René Thom, morphogenèse rhétorique, obstruction de Čech (des lectures locales qui ne se recollent pas), invention de symboles, adoption collective, inoculation.

**Ce qu'ICT a établi.** Une [matrice des dissociations](docs/ict/dissociations-matrix.md) donne pour chaque affirmation mesure, contrôle, réplicas, verdict et portée. Aucune équipe indépendante n'a encore reproduit ces verdicts. Un résultat négatif y compte autant qu'un autre.

- **Le tri.** Résumer un tableau par son nombre d'inversions [fait baisser l'efficacité causale](MyIA.AI.Notebooks/IIT/ICT-Series/ICT-04b-SortingToTPM-CausalEmergence-Python.ipynb) de 0,717 à 0,683. Deux tableaux qui en comptent autant n'autorisent pas toujours les mêmes échanges ensuite.
- **Le grokking.** Sur [cinq mesures suivies](MyIA.AI.Notebooks/IIT/ICT-Series/ICT-13b-Grokking-CompressionProgress-Python.ipynb), trois changent de régime avec le saut de généralisation, deux non.
- **L'espace de travail d'un modèle de langage.** Rien n'établit que les pics où [son activité se concentre](MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-24-WorkspaceIgnition-Python.ipynb) coïncident avec le gain d'émergence, et l'effet causal d'abord observé a disparu une fois l'extracteur corrigé.
- **L'inoculation.** Le modèle garde-t-il la trace d'une intervention interne augmentée puis relâchée ? Reprendre la mesure [avec son signe](MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-42f-ReadingGrid-SignedArea-Sham-Python.ipynb) et un seuil calibré a inversé la première lecture. Mémoire ou simple relâchement, cela reste ouvert.

Le paquet Python `ict/`, installable et testé, rassemble les mesures récurrentes. Un [carnet de synthèse](MyIA.AI.Notebooks/IIT/ICT-Series/ICT-17-InoculationRL-Python.ipynb) les relie à l'entraînement par renforcement (GRPO) : on plante une faille dans la récompense, on inocule ou non au modèle un garde-fou de conduite, et l'on mesure s'il triche.

#### Une expérience à regarder de près : le même calcul, avec et sans boucle

Un modèle de langage calcule de couche en couche, sans retour en arrière, et l'IIT attribue un Φ nul à tout réseau de ce type. [IIT-10](MyIA.AI.Notebooks/IIT/IIT-10-ModeleBoucle-PhiSubstratVsDeroule-Python.ipynb) le vérifie sur quatre nœuds en anneau. Avec la boucle, Φ vaut 0,1597. Déplié en deux passes (huit nœuds) ou en trois (douze nœuds), le réseau calcule la même chose et Φ tombe à 0. C'est un fait de calcul, sur un jouet. Conclure sur la conscience d'un modèle de langage demanderait deux pas de plus : accepter l'hypothèse de la théorie, puis dire si l'on mesure le programme ou la machine.

#### Où mène IIT

**Probas** et **GameTheory** partagent les notions de causalité et d'interaction ; **RL** retrouve le choix entre un agent avec ou sans récurrence, et **GenAI** les débats sur la conscience artificielle. L'opérateur `do(·)` de Pearl, qui distingue intervenir et observer, se lit dans Tweety, Infer.NET, PyMC et ICT : [un tableau les compare](MyIA.AI.Notebooks/IIT/README.md#ponts-causaux--le-do-calculus-de-pearl-à-travers-les-paradigmes).

### SciencesCalcul -- Mathématiques, biologie, droit et géographie

Comment passer d'une question scientifique à un calcul que l'on peut contrôler ? Le hub [Sciences et calcul](MyIA.AI.Notebooks/SciencesCalcul/README.md) réunit mathématiques, physique, biologie, informatique, droit et géographie. Chaque discipline se suit seule. Vous y apprendrez à énoncer un modèle, à le calculer, puis à dire ce que le résultat établit. La famille s'adresse aux étudiants en sciences, de la licence à la recherche, et aux programmeurs en quête de problèmes réels.

**Pour commencer :** [d'une figure à une équation](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-01-From-Figure-To-Equation-Python.ipynb) ou [populations et épidémies](MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb) · **Langages :** Python partout ; C#, Rust et Lean 4 selon les parcours · **Il faut :** les bases de Python, et du calcul différentiel pour la physique et la biologie · [README détaillé](MyIA.AI.Notebooks/SciencesCalcul/README.md)

#### Une expérience à regarder de près : le contrat commun, sur un triangle rectangle

Toutes les disciplines suivent le même contrat en cinq points. Prenons un exemple de collège : dans un triangle rectangle, le milieu de l'hypoténuse est à égale distance des trois sommets.

1. **Le modèle** énonce les hypothèses : ici, des points à coordonnées entières et un angle droit.
2. **Le calcul** est écrit pour être lu. [Geometry-01](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-01-From-Figure-To-Equation-Python.ipynb) teste 10 000 triangles et trouve chaque fois un écart nul.
3. **Le contrôle indépendant** ne partage pas ce code. [Geometry-02](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-02-From-Equation-To-Proof-Python.ipynb) passe par l'algèbre, [Geometry-05](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-05-Pont-Formel-Python.ipynb) par une preuve Lean.
4. **Le contre-témoin** est un énoncé faux que le contrôle doit refuser. Si l'on remplace l'hypoténuse par un autre côté, le même test rejette les 10 000 figures.
5. **Le statut** sépare le mesuré, le cité et l'ouvert. Dix mille succès sont une mesure ; la preuve vaut pour tous les triangles.

#### Mathématiques

Le [parcours de mathématiques](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/README.md) fait calculer sur des exemples, puis confie souvent la preuve à l'assistant Lean. Les premières sous-séries conviennent dès la licence :

- **[Nombres](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Nombres/README.md)** : divisibilité, algorithme d'Euclide, tests de primalité et nombres qui les trompent.
- **[Geometry](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/README.md)** : la preuve automatique, des bases de Gröbner et de la méthode de Wu à la moitié symbolique d'AlphaGeometry.
- **[AlgebreLineaire](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/README.md)** : l'algèbre linéaire d'Axler en marches Lean 4 ; il y reste des étapes admises.
- **[Galois](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/README.md)** : ce que les permutations des racines disent d'un polynôme, puis le groupe M₂₃, dont Lean vérifie l'ordre et la simplicité.
- **[Riemann200](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/README.md) et [Serre100](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/README.md)** : deux anniversaires, de la fonction zêta aux formes quadratiques.

Les suivantes mènent à la recherche :

- **[Analyse](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/README.md)** : l'*Analysis* de Tao, puis des problèmes comme Sendov, PFR, KLS ou Navier-Stokes, où l'on sépare le démontré de l'ouvert.
- **[Grothendieck](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/README.md)** : catégories, faisceaux, sites et schémas, avec le [contre-exemple d'un lemme faux](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/GROTH-08-Stacks-Enonce-Faux-Python.ipynb) du Stacks Project, un ouvrage de référence.
- **[Langlands](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/README.md)** : formes modulaires, opérateurs de Hecke, et la chaîne qui mène au théorème de Fermat.
- **[Noeuds](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/README.md)** : le nœud de Conway, les invariants, les tresses et la géométrie hyperbolique ; `knot_lean` garde des étapes admises.
- **[GeometrieDifferentielle](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/GeometrieDifferentielle/README.md)** : cohomologie de De Rham et lemme de Morse.

Deux lectures se suffisent à elles-mêmes. La première construit le [pseudo-résidu](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Mathematiques-01-Residu-Fractionnaire-Python.ipynb) d'un point de branche, contrôle la dérivée de Riemann-Liouville par la transformée de Laplace inverse et calcule une intégrale réelle ; deux contre-témoins disent où la méthode s'arrête. La seconde mesure la [série de Ramanujan pour 1/π](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Mathematiques-02-Ramanujan-Series-Pi-Python.ipynb) : chaque terme apporte environ huit chiffres exacts, mais l'arithmétique usuelle (`float64`) plafonne dès le deuxième. Elle retrouve ensuite la constante 9801 par les modules singuliers.

#### Physique -- Des modèles aux calculs vérifiables

Un calcul physique représente-t-il bien le phénomène annoncé ? Cette [famille](MyIA.AI.Notebooks/SciencesCalcul/Physique/README.md) apprend à en examiner les hypothèses, les références et les limites. Ses branches se lisent dans n'importe quel ordre :

- **[Numérique](MyIA.AI.Notebooks/SciencesCalcul/Physique/Numerique/README.md)** : un choc de Burgers, dont la vitesse théorique (0,5 pour les états uL = 1 et uR = 0) sert à juger les flux de Godunov et de Rusanov.
- **[Jauge](MyIA.AI.Notebooks/SciencesCalcul/Physique/Jauge/README.md)** : de la symétrie à la conservation, puis aux boucles de Wilson sur réseau U(1) compact, contrôlées contre une valeur exacte.
- **[Intégrales](MyIA.AI.Notebooks/SciencesCalcul/Physique/Integrales/README.md)** : plusieurs voies vers une même intégrale de Feynman, du triangle scalaire et de sa valeur spéciale au *sunrise* et à sa courbe elliptique, avec la bulle et sa divergence ultraviolette.
- **[InformationQuantique](MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/README.md)** : l'intrication sur des matrices explicites, avec le critère PPT, la distillation et les canaux qui la rompent.
- **[Constructeur](MyIA.AI.Notebooks/SciencesCalcul/Physique/Constructeur/README.md)** : des lois écrites en tâches possibles ou impossibles, comme la conservation, le non-clonage ou un témoin de non-classicité.
- **[Échelles](MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/README.md)** : unités, analyse dimensionnelle et renormalisation, de la longueur de Planck à l'univers observable.
- **[PhysiqueML](MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/README.md)** : suivre un pendule mal observé, résoudre une équation avec un réseau de neurones, ou la retrouver dans des données.
- **[Chaînes](MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/README.md)** : des prépublications qui tirent la physique d'un axiome sur l'information, lues en séparant Mesuré, Cité et Ouvert.

Solution analytique, identité symbolique, simulation et résultat publié reproduit sont des contrôles différents ; les distinguer fait partie du cours. Numérique et Jauge conviennent dès la licence, Chaînes relève de la recherche. Les marches de Pólya et les intégrales de Watson de [Probas/Applications](MyIA.AI.Notebooks/Probas/Applications/README.md) relient les fonctions de Green des physiciens et des probabilistes.

#### Biologie

La [série de biologie](MyIA.AI.Notebooks/SciencesCalcul/Biologie/README.md) travaille sur des données simulées, dont la vérité est connue, ou publiques.

- **[Dynamiques](MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/README.md)** confronte la croissance logistique, le modèle proie-prédateur de Lotka-Volterra et l'épidémie SIR à des références exactes, puis juge par la percolation une épidémie sur graphe de contacts. Suivent Mendel et Hardy-Weinberg.
- **[Sequences](MyIA.AI.Notebooks/SciencesCalcul/Biologie/Sequences/README.md)** aligne des séquences, globalement ou localement, avec des brèches affines. L'énumération exhaustive puis Biopython, sur des protéines publiques, contrôlent le calcul.
- **[Structures](MyIA.AI.Notebooks/SciencesCalcul/Biologie/Structures/README.md)** demande comment une molécule se replie. Sur la carte des angles dièdres, les distances et angles de la liaison hydrogène laissent deux hélices en miroir ; sur un réseau carré énuméré en entier, plusieurs conformations décrivent le même pli ; sur un ARN circulaire, plusieurs appariements atteignent le maximum. Trouver une solution ne dit pas si elle est unique.
- **[Evolution](MyIA.AI.Notebooks/SciencesCalcul/Biologie/Evolution/README.md)** mesure ce que coûte l'assemblage d'un objet et ce que révèlent ses copies.
- **[Neurones](MyIA.AI.Notebooks/SciencesCalcul/Biologie/Neurones/README.md)** va de l'impulsion nerveuse à l'information entre régions. La complexité de Lempel-Ziv et la dimension fractale de Higuchi y sont étalonnées sur des signaux cérébraux simulés, avant l'enregistrement public d'un volontaire, sans prétention clinique.

#### Informatique

Le [parcours d'informatique](MyIA.AI.Notebooks/SciencesCalcul/Informatique/README.md) étudie ce qu'une machine peut représenter, transmettre et calculer. Complexity et Compression, plus bas, en font partie.

- **[InformationTheory](MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/README.md)** : entropie, information mutuelle, codes correcteurs, réseaux. [`mimo_lean`](MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/mimo_lean/README.md) prouve, sans étape admise, des propriétés de la détection à plusieurs antennes.
- **[SignalProcessing](MyIA.AI.Notebooks/SciencesCalcul/Informatique/SignalProcessing/README.md)** : spectres, filtres, ondelettes.
- **[Cryptography](MyIA.AI.Notebooks/SciencesCalcul/Informatique/Cryptography/README.md)** : hachage, certificats, chiffrement homomorphe et post-quantique.
- **[Automata](MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/README.md)** : des automates finis à la machine de Turing, puis le Jeu de la Vie et son algorithme rapide Hashlife. [`conway_lean`](MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean/README.md) garde une étape admise.
- **[Verification](MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/README.md)** : ce que vaut un certificat formel. L'invariant d'un jeton ERC-20 y est mesuré, puis prouvé ; Gödel et les limites du calcul viennent ensuite.

#### Complexity -- Théorie de la complexité

Trouver une solution coûte-t-il forcément plus que la vérifier ? C'est la question ouverte la plus célèbre de la théorie de la complexité. La [série](MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/README.md) prend le Sudoku comme témoin. Contrôler une grille demande [324 lectures](MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-02-P-NP-Reduction-Python.ipynb) ; remplir la plus coûteuse du carnet a pris 335 638 appels au solveur.

La découverte apprend à compter des pas, pose la frontière P/NP et exécute une réduction de bout en bout, de la somme de sous-ensembles (*subset-sum*) à Partition. La licence ajoute la hiérarchie temporelle, puis les algorithmes en ligne, qui décident sans connaître la suite, et leurs ratios optimaux (location de skis, pagination, secrétaire). Viennent la classe #P, qui oppose déterminant et permanente, et la simulation classique de circuits quantiques, dont le coût passe de O(2^n) à O(n²) sur la part stabilisatrice (Gottesman-Knill).

Les carnets à lettre (02b, 03d…) ouvrent la recherche, sur des résultats lus à la source :

- le seuil où les formules logiques (SAT) perdent toute solution, et une recherche guidée par apprentissage ;
- les conjectures de prétraitement sur la *word RAM*, les réductions inégales du triangle, les conjectures en ligne tombées en 2026, BosonSampling et les bornes de Kolmogorov ;
- la réfutation annoncée de l'hypothèse du temps exponentiel (ETH), examinée pour ce qu'elle établit et ne prouve pas ;
- la règle 30 de Wolfram, les machines de Gödel et le castor affairé, avec des preuves Lean.

Chaque notion est confrontée à Mathlib, la bibliothèque mathématique de Lean ; aucune classe de complexité temporelle n'y est définie. La formule de Ryser sert aussi à Sudoku-15, la discrépance renvoie à Search et la sensibilité au théorème de Huang. Le parcours principal existe en Python, C# et Rust ; seul le guidage de SAT demande PyTorch.

#### Compression -- Représenter l'information à moindre coût

Complexity mesure le coût de *calculer*, [Compression](MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/README.md) celui de *représenter*. Le parcours principal reconstruit les codecs fondateurs : Shannon-Fano et Huffman avec l'inégalité de Kraft, le Huffman canonique des formats réels, LZ77 à fenêtre glissante, puis les codes [ANS](MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-04-ANS-Python.ipynb), qui approchent l'entropie. Sur une source à 99 % et 1 %, ANS dépense 0,09 bit par symbole et Huffman 1. Les modèles appris suivent : quantification, élagage, distillation, jusqu'à MDL. La complexité de Kolmogorov, non calculable, sert de borne.

Le projet [`Compression_lean`](MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression_lean/) prouve l'optimalité de Huffman et l'inégalité de Kraft-McMillan, sans étape admise. D'autres carnets approfondissent un palier :

- 04b compare les codecs réels en taille et en vitesse (fronts de Pareto) ;
- 05b cherche des recettes de compression dans un petit langage de douze instructions et vérifie chaque reconstruction par SHA-256 ;
- 07 et [07b](MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-07b-Triage-LLM-Semantic-Kernel-Python.ipynb) confient le tri de fichiers à un LLM local, d'abord par appels d'outil, puis sous Semantic Kernel sur un corpus réel, avec un dictionnaire partagé et un contrôle qui refuse tout oubli. Le tri y perd 2,5 % contre une compression en bloc, et le carnet le publie.

Les paliers 01 à 04 existent aussi en Rust, et en C# avec la seule bibliothèque standard.

#### Droit

La [série de droit](MyIA.AI.Notebooks/SciencesCalcul/Droit/README.md) traduit une règle écrite en hypothèses, puis en mesure les conséquences. Ses verdicts valent pour ces hypothèses : ce ne sont jamais des avis juridiques. Le [premier carnet](MyIA.AI.Notebooks/SciencesCalcul/Droit/Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb) enchaîne des contrats à durée déterminée, dont le délai de carence se compte en jours d'ouverture de l'entreprise. L'énumération des paires de contrats donne la frontière de carence ; la plus longue chaîne conforme se cherche par programmation dynamique et se contrôle par force brute. Deux lectures de l'article L. 1244-1 du code du travail sont calculées côte à côte : sur 24 jours, l'une autorise douze contrats, l'autre huit. Le carnet mesure l'écart sans le trancher.

Les autres carnets, sur des dossiers fictifs, traitent un régime d'épargne et ses contournements, des pièces contradictoires, la révision d'une condamnation et la prescription, en Python, C# et Rust.

#### Géographie

La [série de géographie](MyIA.AI.Notebooks/SciencesCalcul/Geographie/README.md) mesure d'abord, sur des données ouvertes, ce qu'une projection déforme : passage de WGS 84 à Lambert-93, aire d'un département en projection conforme puis équivalente, distance plane contre distance géodésique, contour simplifié. Viennent les trois choix qui font mentir une carte bien dessinée : la clé de jointure, le découpage en classes et le niveau d'agrégation. Les derniers carnets étudient le relief, les cartes web et les prix immobiliers.

[SIG-03](MyIA.AI.Notebooks/SciencesCalcul/Geographie/SIG-03-Accessibilite-Equipements-Localisation-Python.ipynb) mesure l'accès aux maternités de Corse et cherche où en ouvrir d'autres pour réduire la distance moyenne (problème du p-médian). La solution exacte est confrontée à l'énumération complète pour un et deux sites, et à une méthode gloutonne, qui se trompe dès le deuxième. Ajouter un site oblige à refaire le plan : le meilleur site unique n'est dans aucun des meilleurs plans suivants.

#### Où mène SciencesCalcul

Les solveurs s'étudient dans **Search** et **SMT**, l'écriture des preuves dans **[Lean](MyIA.AI.Notebooks/SymbolicAI/Lean/README.md)**. L'entropie et MDL reviennent dans **IIT** et les modèles stochastiques dans **Probas**.

### CaseStudies -- Études de cas interdisciplinaires

Un assistant de diagnostic combine des règles, des modèles probabilistes, de la recherche heuristique et des contraintes formelles. Cette série est un devoir de fin de cycle : vous y assemblez, pour un problème métier, des méthodes apprises séparément. Trois systèmes sont à construire, un autre à auditer. Vous saurez justifier l'**ordre** des méthodes, qui compte autant que leur choix. Chaque système vient avec un gabarit étudiant, exécutable de bout en bout même sans faire les exercices, et une solution pour s'autoévaluer.

**Pour commencer :** [l'audit d'un algorithme de crédit](MyIA.AI.Notebooks/CaseStudies/Audit-Algorithme/README.md) ou [le diagnostic médical](MyIA.AI.Notebooks/CaseStudies/Diagnostic-Medical/README.md), les plus légers · **Langages :** Python, avec C# et Rust pour le réseau électrique et la décision révisable · **Il faut :** une machine ordinaire, sans GPU ni clé d'API · [README détaillé](MyIA.AI.Notebooks/CaseStudies/README.md)

**Trois systèmes à construire.** Le schéma commun compte cinq couches : des connaissances métier (règles, ontologies OWL), des contraintes dures qui écartent l'impossible (CSP, SMT, OR-Tools), un modèle de l'incertitude, une optimisation et une décision expliquée. On filtre avant d'optimiser, on modélise l'aléatoire avant de décider ; chaque projet retient les couches dont il a besoin.

- **[Diagnostic médical](MyIA.AI.Notebooks/CaseStudies/Diagnostic-Medical/README.md)** : des règles cliniques trient des patients fictifs selon leur risque de diabète de type 2, une recherche A* explore les hypothèses, un algorithme génétique cale les seuils et le solveur Z3 vérifie le protocole de soins.
- **[Planification oncologique](MyIA.AI.Notebooks/CaseStudies/Planification-Oncologie/README.md)** : une ontologie contrôle les incompatibilités entre médicaments, CP-SAT place les cures selon les lits disponibles, et une inférence bayésienne en Pyro estime la tolérance du patient. On compare ensuite des scénarios « et si ? » sur la dose ou le calendrier.
- **[Réseau électrique intelligent](MyIA.AI.Notebooks/CaseStudies/Reseau-Electrique-Intelligent/README.md)** : quelles centrales allumer, et à quelle puissance (*unit commitment* et *dispatch*), quand la production renouvelable est incertaine ? CP-SAT établit le programme, un modèle bayésien évalue le risque de défaillance, et l'arbitrage oppose coût et émissions. Sur trois centrales et six heures, le programme le moins émetteur rejette 44 % de CO₂ de moins que le moins cher, et coûte 68 % de plus.

**Décider sur un modèle avant d'agir.** Les deux projets médicaux s'appuient sur un patient simulé, le troisième sur un réseau simulé. Ce *jumeau numérique* réagit aux interventions proposées : on essaie un traitement ou un programme de production sans toucher au réel. Ces modèles pédagogiques ne visent aucun usage clinique. Le même schéma se transpose à la finance (marché simulé, contraintes réglementaires, signaux probabilistes), à la logistique ou à la maintenance prédictive.

**Un système à auditer.** [Audit-Algorithme](MyIA.AI.Notebooks/CaseStudies/Audit-Algorithme/README.md) change de rôle : un score de crédit qui ne reçoit jamais l'attribut sensible est-il neutre ? Sur des demandes synthétiques, [la solution](MyIA.AI.Notebooks/CaseStudies/Audit-Algorithme/solution/CaseStudy-01-Audit-Algorithme-Python.ipynb) mesure 44 % d'acceptation dans un groupe et 21 % dans l'autre. Leur rapport (*disparate impact*), 0,48, est loin du seuil de 0,80 fixé avant la mesure ; les taux de vrais et de faux positifs diffèrent trop, eux aussi, d'un groupe à l'autre. Seule l'exactitude passe : le verdict est « non conforme ». SHAP puis LIME expliquent ensuite une décision par le poids de chaque variable, et l'on cherche le plus petit changement qui l'inverserait : pour un dossier refusé, ramener l'endettement de 0,491 à 0,490 suffit. Le rapport dit aussi ce qu'il laisse ouvert.

**Une décision révisable.** Dans [ce prototype](MyIA.AI.Notebooks/CaseStudies/CaseStudy-05-Boucle-Revisable-Python.ipynb), une machine tombe en panne pendant l'exécution d'un plan : le plan figé termine une tâche sur quatre, le plan recalculé les termine toutes, au prix d'un second appel au planificateur Fast Downward, à installer. Ce scénario illustre le mécanisme sans prouver une supériorité générale. Posez la question aux autres projets : quel résultat d'examen, quelle prévision de production ferait changer votre avis ? Conservez la première décision, l'observation arrivée depuis et la règle qui en tient compte.

La série réunit **Search**, **SymbolicAI**, **Probas**, **Planners** et **SemanticWeb** autour d'une même question ; **RL** la prolonge, si l'on traite le protocole de soins comme une suite de décisions.

### cross-series -- Applications transverses

Ce dossier rassemble ce qui n'appartient à aucune série parce que plusieurs s'en servent : une application complète, des agents, un protocole d'évaluation, des outils partagés. Vous y verrez comment des techniques tiennent ensemble dans un programme, et quoi mesurer avant de le livrer. L'atelier de notions se lit sans préparation ; le reste suppose une ou deux séries.

**Pour commencer :** [l'atelier de notions interactives](MyIA.AI.Notebooks/cross-series/NotionsInteractives/NotionsInteractives-01-Atelier-Python.ipynb) · **Langages :** Python et C#, avec quelques carnets en Rust · **Il faut :** Python ; .NET pour le socle ; un modèle de langage servi localement ou une clé d'API pour une partie des projets · [README détaillé](MyIA.AI.Notebooks/cross-series/README.md)

**[NotionsInteractives](MyIA.AI.Notebooks/cross-series/NotionsInteractives/README.md)** ramène dix notions du cursus à un curseur chacune : la température d'un modèle de langage, le top-p, le pas d'apprentissage, le seuil de décision, la mise à jour bayésienne d'une loi Beta, l'acceptation de Metropolis-Hastings, le recuit simulé, l'exploration d'un bandit (epsilon-greedy), l'équilibre de Nash du dilemme du prisonnier et le seuil où les problèmes 3-SAT cessent d'avoir une solution. L'effet est monotone, passe par un optimum ou bascule à un seuil. Quand la température passe de 0,2 à 1,5, la probabilité du mot favori descend de 0,99 à 0,47. Les figures se lisent sur GitHub ; les curseurs demandent d'exécuter le carnet.

**[matching-cv](MyIA.AI.Notebooks/cross-series/matching-cv/README.md)** est une application web (Flask), avec ses tests et son interface, qui rapproche CV et offres d'emploi de trois façons. La première compte les mots-clés communs. La deuxième compare le sens des textes par plongements, comme en **GenAI**, avec un cache des vecteurs. La troisième cherche une affectation stable, où aucun candidat et aucun poste ne se préfèrent mutuellement à ce qu'ils ont : c'est l'algorithme de Gale-Shapley, étudié en **GameTheory** et [prouvé en Lean](MyIA.AI.Notebooks/GameTheory/game_theory_lean/StableMarriage/GaleShapley.lean). Le meilleur appariement dépend du critère, comme le meilleur solveur en **Sudoku** : retenir le plus haut score individuel ne donne pas l'affectation stable. Un [audit d'équité](MyIA.AI.Notebooks/cross-series/matching-cv/Matching-CV-01-Equite-Sous-Groupes-Python.ipynb) mesure qui est retenu ; comme la première voie, il se passe de clé d'API.

**[AgentSystems](MyIA.AI.Notebooks/cross-series/AgentSystems/README.md)** traite un agent comme une boucle : percevoir, représenter, inférer, décider, vérifier, exécuter, observer. On y remplace le cerveau, règle déterministe ou modèle de langage, sans toucher aux garde-fous : un plan incomplet est rejeté avant l'exécution, une exploration qui diverge est arrêtée. D'autres carnets rejouent une méthode déjà trouvée sans rappeler le modèle, la révisent quand le terrain change, et calculent si une observation de plus vaut son prix. La série compare enfin trois cerveaux sur le même banc, puis un même modèle dans trois *harnais*, les programmes qui le font agir. Ses premiers carnets existent aussi en C# et en Rust.

**[Evaluation-Livraison](MyIA.AI.Notebooks/cross-series/Evaluation-Livraison/README.md)** joue un protocole d'évaluation complet sur un cas réel. Le modèle et les seuils sont déclarés avant la mesure, la clé d'accès reste hors du carnet, une empreinte fige la version des questions, et le correcteur est lui-même testé. Si le modèle est injoignable, le carnet s'arrête et dit pourquoi. [Un manifeste](MyIA.AI.Notebooks/cross-series/Evaluation-Livraison/evaluation-livraison.json) conserve les mesures. Les questions viennent de **[qcm](MyIA.AI.Notebooks/cross-series/qcm/README.md)**, une banque de questionnaires sur la résolution de problèmes, la logique, les probabilités et l'apprentissage, qui renvoie chaque thème à sa série.

**Une expérience à regarder de près.** Dans [ce protocole](MyIA.AI.Notebooks/cross-series/Evaluation-Livraison/Evaluation-Livraison-01-Protocole-Python.ipynb), un modèle local répond juste à 86 questions sur 135, soit 64 %, quand le contrat en demandait la moitié. Le verdict est pourtant un refus : il fallait aussi 35 % par thème. Le modèle réussit 17 questions sur 19 en apprentissage, mais 10 sur 32 en résolution de problèmes, soit 31 %. La moyenne cachait le thème où l'outil aurait mal servi ses utilisateurs.

**Le socle .NET** réunit dans la bibliothèque [MyIA.AI.Shared](dotnet/MyIA.AI.Shared/) ce que les séries C# auraient chacune réécrit. [Un carnet](MyIA.AI.Notebooks/cross-series/socle-metadata-driven/Socle-02-MetadataDriven-CSharp.ipynb) en montre trois usages : retrouver des classes par une simple annotation, enregistrer puis relire des objets en JSON ou en XML, et appliquer une règle métier écrite dans un fichier ou un tableur, sans modifier le programme. [Un second](MyIA.AI.Notebooks/cross-series/socle-metadata-driven/Socle-01-ExplorerPattern-CSharp.ipynb) tire une interface d'édition des mêmes annotations.

**La traduction** est préparée sans être lancée. Le corpus [translations](translations/README.md) contient le texte français des carnets, découpé cellule par cellule, avec des colonnes à remplir pour sept langues : anglais, espagnol, arabe, persan, chinois, russe et portugais. Le dossier `i18n` essaie un découpage semblable sur un README. Le [moteur](docs/translation-engine.md) attend une décision éditoriale ; seuls quelques carnets existent déjà en anglais.

### Préparer une synthèse de fin de parcours

Pour une soutenance, demandez à chaque équipe de reprendre une décision de son projet avec une autre méthode du cours. Un groupe peut confronter le calendrier d'une heuristique à une borne exacte. Un autre peut reprendre le résultat d'une simulation avec une preuve sur un cas réduit. Un troisième peut soumettre à deux lecteurs les passages qui justifient une réponse générée.

Le rapprochement est instructif même si les méthodes ne disent pas la même chose. Une démonstration porte parfois sur un modèle plus simple que le programme testé. Un examen statistique peut révéler que le corpus choisi représente mal les situations auxquelles on voudrait appliquer le programme. Le résultat à rendre tient alors en trois pièces que l'on peut relire ensemble : **la question initiale, l'expérience qui a changé votre jugement et la décision que vous sauriez maintenant défendre**.

---

## Structure du dépôt

Les carnets sont rangés par série sous `MyIA.AI.Notebooks/`. Le README de chaque série donne l'ordre de lecture et les détails d'installation. La plupart des séries ont des carnets en Python, C#, Rust et Lean 4 ; NLP, GenAI, CaseStudies et cross-series n'en ont pas en Lean.

```text
CoursIA/
  MyIA.AI.Notebooks/             Carnets, une série par dossier
    Search/                      Recherche, contraintes et optimisation
      Part1-Foundations/ Part2-CSP/ Part3-Cas-pratiques/ Part4-Metaheuristics/ Part5-Frontieres/
    Sudoku/                      Un même problème, plusieurs paradigmes
    SymbolicAI/                  IA symbolique
      Tweety/ ArgumentAnalysis/ SemanticWeb/ SolveursSMT/ Planners/ SmartContracts/ Lean/ Clips/ SymPy/
    Probas/                      Programmation probabiliste
      Fondations/ Infer/ PyMC/ DecisionTheory/ Causalite/ Applications/
    GameTheory/                  Théorie des jeux
      Dynamics/ Coalitions/ Metajeux/ SocialChoice/ MultiAgentRL/
    ML/                          Apprentissage automatique
      PythonDonnees/ ML.Net/ DataScienceWithAgents/ AgentsDonnees/ OrchestrationAgents/ Vision/
      ApprentissageProfond/ ApprentissageParRenforcement/ ApprentissageSymbolique/ learning_theory_lean/
    NLP/                         Traitement automatique des langues
    GenAI/                       IA générative
      00-GenAI-Environment/      Installation, services, jobs longs
      Texte/ Image/ Audio/ Video/ 3D/
      Image/05-History/          Art génératif de symétrie (Symmetry)
      SemanticKernel/ AgentFramework/ RAG-et-Memoire-Semantique/ FineTuning/ PostTraining/
      FallacyDetection/ HumorDetection/ Security/ CaseStudies/ activites/ tutorials/
      Plateformes-Conversationnelles/ Vibe-Coding/
      Integrations-DotNet/       Aspire, Orleans, CopilotSDK, Scrutor, CSharpRepl, EF Core
    QuantConnect/                Trading algorithmique
      Python/ CSharp/            Carnets pédagogiques
      projects/ research/        Stratégies backtestées, recherche locale (yfinance, pandas)
      ML-Training-Pipeline/      Entraînement de modèles de prévision
      partner-course-quant-trading/  Projets étudiants
    IIT/                         Information intégrée
      ICT-Series/                Trajectoires causales et mesures multi-échelles
    SciencesCalcul/              Sciences et calcul
      Mathematiques/ Physique/ Biologie/ Geographie/ Droit/
      Informatique/              Automata, Complexity, Compression, Cryptography,
                                 InformationTheory, SignalProcessing, Verification
    CaseStudies/                 Études de cas interdisciplinaires
    cross-series/                Applications communes à plusieurs séries
      matching-cv/ socle-metadata-driven/ i18n/ AgentSystems/ NotionsInteractives/
      Evaluation-Livraison/ qcm/
    Config/                      Clés d'API des carnets C#

  docs/                          Documentation : procédures, références, leçons consolidées
  slides/                        Présentations du cours (Slidev)
  translations/                  Corpus de traduction des carnets
  scripts/                       Installation, validation, exécution, analyse
    environment/ notebook_tools/ genai-stack/
  docker-configurations/         Services GenAI, JupyterLab et LEAN en conteneurs
  dotnet/                        Projets .NET ; tests dans les dossiers voisins *.Tests/
    GradeBookApp/                Moteur de notation
    MyIA.AI.Shared/              Bibliothèque C# partagée
    MyIA.Trading.Converter/      Conversion de formats de données de trading
    MyIA.Trading.Backtester/     Backtests en C#
  tests/                         Tests des outils du dépôt
  .claude/                       Consignes des agents : agents/, skills/, rules/
  .devcontainer/                 Environnement GitHub Codespaces
  THIRD_PARTY_NOTICES.md         Attributions des sources et composants tiers
```

---

## Mise en route

Pour travailler sur votre machine, installez les prérequis, puis la base commune, puis ce que demande la série choisie.

### Prérequis

| Outil | Utile pour | À savoir |
|---|---|---|
| Git, Python 3.10+ et pip | tous les carnets Python | Exceptions : 3.12 au moins pour Probas, 3.13 pour OrchestrationAgents et ArgumentAnalysis, 3.9 pour PyPhi (IIT) |
| VS Code ou JupyterLab | ouvrir les carnets | Extensions VS Code : Python, Jupyter et .NET Interactive (Polyglot Notebooks) |
| SDK .NET 10 | carnets C#, solution `dotnet/` | Quelques programmes du dépôt ciblent `net9.0` et demandent en plus le runtime .NET 9 |
| Rust, par [rustup](https://rustup.rs) | carnets dont le nom finit par `-Rust` | Sous Windows, installez d'abord `dlltool` ([marche à suivre](docs/reference/kernels-runtime.md#rust-notebooks-rust-via-evcxr)) |
| Lean 4, par `elan` | carnets Lean | Sous Windows, dans WSL |
| WSL (`wsl --install -d Ubuntu`) | Lean, OpenSpiel, Foundry, Popper | Windows seulement |
| Java 17 | Tweety, ArgumentAnalysis, Sudoku-11 | Tweety-01 installe un JDK portable, sans droits d'administrateur |
| Docker et GPU NVIDIA | modèles GenAI servis chez vous | Facultatif |

Sous Linux ou macOS, voyez aussi [setup-linux-macos.md](docs/reference/setup-linux-macos.md).

### Installation rapide

Utilisez `python3` si la commande `python` n'existe pas.

```bash
# 1. Cloner
git clone https://github.com/jsboige/CoursIA.git
cd CoursIA

# 2. Environnement Python (un venv suffit pour la majorité des séries)
python -m venv venv
venv\Scripts\activate          # Windows ; Linux, macOS et WSL : source venv/bin/activate
pip install jupyter ipykernel python-dotenv

# 3. Noyau Python, visible aussi depuis VS Code
python -m ipykernel install --user --name=coursia --display-name "Python (CoursIA)"

# 4. Noyau C#, pour les carnets C# (version épinglée : celle avec laquelle ils sont vérifiés)
dotnet tool install --global Microsoft.dotnet-interactive --version 1.0.712001
dotnet interactive jupyter install
dotnet restore dotnet/MyIA.CoursIA.sln

# 5. Noyau Rust, pour les carnets Rust
rustup component add rust-src
cargo install --locked evcxr_jupyter --version 0.22.0
evcxr_jupyter --install

# 6. Dépendances de la série visée (tableau plus bas)
pip install -r MyIA.AI.Notebooks/<Serie>/requirements.txt

# 7. Sous-module de la série visée, s'il y en a un (tableau ci-dessous)
git submodule update --init --recursive <chemin du sous-module>
```

Un script installe à votre place les paquets Python courants et les noyaux Python et C# : une fois le venv activé, lancez `.\scripts\environment\setup_environment.ps1 -AutoFix` sous Windows ou `./scripts/environment/setup_environment.sh --auto-fix` ailleurs ([options](scripts/environment/README.md)). Sous Linux et macOS, le noyau C# exige que `~/.dotnet/tools` figure dans le `PATH`.

**Clone léger.** Pour une seule série, un clone superficiel et partiel suffit : voyez la section « Clone léger » du [tutoriel GitHub des TP](docs/TUTORIEL-GITHUB-TP.md).

**Sous-modules.** Certains carnets s'appuient sur un dépôt lié, public, que `git clone` ne récupère pas. Sans lui, ils échouent à la cellule qui le charge. N'initialisez que celui de votre série : `git clone --recurse-submodules` les prendrait tous, dont Argumentum (environ 840 Mo).

| Carnets | Sous-module (sous `MyIA.AI.Notebooks/`) | Étape suivante |
|---|---|---|
| Search/Part4 (MGS-\*), Search-05, Search-05b et Sudoku-05 en C# | `Search/MetaGeneticSharp` | dans ce dossier : `dotnet build`, puis `dotnet build -c Release` pour Search-05 et 05b |
| SolveursSMT/Z3-Linq2Z3, Sudoku-12b et Sudoku-13 en C# | `SymbolicAI/SolveursSMT/Z3.Linq` | aucune sous Windows ; ailleurs, `bash scripts/environment/z3-build-deploy.sh` |
| Linq2Z3-10 et Sudoku-13 en C# | `SymbolicAI/SolveursSMT/Automata` | aucune ; sous Linux, voir [#17654](https://github.com/jsboige/CoursIA/issues/17654) |
| Argumentation-Onto-01 (C#) et Onto-02 (Python) | `SymbolicAI/ArgumentAnalysis/Argumentum` | aucune |
| SemanticKernel-16, 17 et 18 en C# | `GenAI/SemanticKernel/semantic-fleet` | `dotnet build` du projet `tools/radix` (16) ou `tools/multiroute` (17 et 18) |

### Installation par série

Beaucoup de séries s'ouvrent sur un carnet de mise en route, qui installe les dépendances et vérifie les outils. « Manifeste » désigne le `requirements.txt` de la série ; les chemins partent de son dossier. La section [Kernels Jupyter](#kernels-jupyter) donne le script de chaque noyau dédié. Les carnets C# et Rust demandent en plus les étapes 4 et 5.

| Série | Commencer par | Paquets Python | En plus |
|---|---|---|---|
| Search | [README](MyIA.AI.Notebooks/Search/README.md) | manifeste | programme Graphviz ; MiniZinc pour App-08 |
| Sudoku | [Sudoku-00](MyIA.AI.Notebooks/Sudoku/Sudoku-00-Environment-CSharp.ipynb) | manifeste | noyau C# dès le premier carnet ; Java pour le 11, clé d'API pour le 17, Lean pour le 19 |
| Tweety | [Tweety-01](MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-01-Setup-Python.ipynb) | manifeste | Java et archives JAR, téléchargés par ce carnet ; Clingo sous Windows : [`install_clingo.py`](MyIA.AI.Notebooks/SymbolicAI/scripts/install_clingo.py) |
| ArgumentAnalysis | [Argumentation-00](MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-00-Setup-Tweety-Python.ipynb) | noyau dédié `coursia-argumentanalysis` | Java (celui de Tweety, sinon `install_jdk_portable.py`) ; clé d'API |
| SemanticWeb | [SW-01](MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-01-Setup-CSharp.ipynb) (C#) ou [SW-02](MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-02-RDFBasics-Python.ipynb) (Python) | manifeste | clé d'API pour SW-12 |
| SMT | [README](MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/README.md) | `Z3/requirements.txt` | sous-modules pour Z3-Linq2Z3 |
| Planners | [Planners-00](MyIA.AI.Notebooks/SymbolicAI/Planners/00-Environment/Planners-00-Setup-Python.ipynb) | manifeste, planificateur Fast-Downward compris | clé d'API pour le 10 |
| SmartContracts | [SC-01](MyIA.AI.Notebooks/SymbolicAI/SmartContracts/00-Foundations/SC-01-Setup-Foundry-Python.ipynb), [SC-02](MyIA.AI.Notebooks/SymbolicAI/SmartContracts/00-Foundations/SC-02-Setup-Web3py-Python.ipynb) | manifeste, ou `setup_env.py --setup` | Foundry, dans WSL sous Windows : [`setup_wsl_smartcontracts.sh`](MyIA.AI.Notebooks/SymbolicAI/SmartContracts/scripts/setup_wsl_smartcontracts.sh) |
| Lean | [Lean-01](MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-01-Setup-Lean-Python.ipynb) | manifeste | Lean 4, vérifié par [`validate_lean_setup.py`](MyIA.AI.Notebooks/SymbolicAI/Lean/scripts/validate_lean_setup.py) ; clé d'API pour 07 à 09 |
| SymPy, Clips | [SymPy](MyIA.AI.Notebooks/SymbolicAI/SymPy/README.md), [Clips](MyIA.AI.Notebooks/SymbolicAI/Clips/README.md) | `numpy scipy sympy matplotlib mpmath` ; `clipspy` | |
| Probas | [Infer-01](MyIA.AI.Notebooks/Probas/Infer/Infer-01-Setup-CSharp.ipynb) (C#) ou [PyMC-01](MyIA.AI.Notebooks/Probas/PyMC/PyMC-01-Setup-Python.ipynb) (Python) | manifeste | `Infer/scripts/setup_environment.ps1` ou `.sh` pour Infer.NET |
| GameTheory | [GameTheory-01](MyIA.AI.Notebooks/GameTheory/GameTheory-01-Setup-Python.ipynb) | manifeste | Lean ; OpenSpiel pour les carnets 13 et 17 : noyau dédié `gametheory-wsl` |
| ML | [README](MyIA.AI.Notebooks/ML/README.md) | un manifeste par sous-série, sauf PythonDonnees (`numpy pandas matplotlib seaborn`) et ApprentissageProfond (`numpy matplotlib torch torchvision diffusers`) | clé d'API pour les séries d'agents ; Linux ou WSL et SWI-Prolog pour ApprentissageSymbolique 04 et 06 |
| NLP | [README](MyIA.AI.Notebooks/NLP/README.md) | manifeste, puis `python -m spacy download fr_core_news_sm` | |
| GenAI | [00-GenAI-Environment](MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/README.md) | manifeste, plus `requirements-audio.txt` ou `requirements-video.txt` | clés d'API, vérifiées par `00-GenAI-Environment/validate_auth.py` ; FFmpeg pour l'audio et la vidéo ; Docker et GPU pour les modèles locaux |
| GenAI : AgentFramework | [README](MyIA.AI.Notebooks/GenAI/AgentFramework/README.md) | noyau dédié `coursia-maf` | clé d'API |
| GenAI : FineTuning, PostTraining | [FineTuning](MyIA.AI.Notebooks/GenAI/FineTuning/README.md), [PostTraining](MyIA.AI.Notebooks/GenAI/PostTraining/README.md) | `torch torchvision transformers peft datasets accelerate bitsandbytes` ; manifeste (PostTraining) | GPU CUDA pour les entraînements |
| GenAI : Aspire | [Aspire-01](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/Aspire-01-Orchestration-GenAi-CSharp.ipynb) | | `dotnet tool install -g Aspire.Cli` ; Docker démarré |
| GenAI : FallacyDetection, Symmetry | [FallacyDetection](MyIA.AI.Notebooks/GenAI/FallacyDetection/README.md), [Symmetry](MyIA.AI.Notebooks/GenAI/Image/05-History/README.md) | bibliothèque standard ; `numpy matplotlib` | corpus FallacyDetection : `scripts/fallacy_detection/extract_jessynoo_fallacy.py`, depuis la racine du dépôt |
| QuantConnect | [QC-Py-01](MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-01-Setup-Python.ipynb) | manifeste | compte QuantConnect gratuit ; Docker et la CLI `lean` pour une exécution locale |
| IIT | [IIT](MyIA.AI.Notebooks/IIT/README.md), [ICT-Series](MyIA.AI.Notebooks/IIT/ICT-Series/README.md) | PyPhi : noyau dédié `pyphi` ; ICT-Series : `pip install -e MyIA.AI.Notebooks/IIT/ICT-Series` | |
| Mathématiques | [README](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/README.md) | `numpy matplotlib sympy mpmath pypdf` ; manifeste dans certains dossiers | Lean pour les preuves |
| Physique | [README](MyIA.AI.Notebooks/SciencesCalcul/Physique/README.md) | `numpy scipy sympy matplotlib mpmath pandas` ; `torch pymc arviz deepxde` pour PhysiqueML | compilateur C pour Numerique-02 |
| Biologie | [README](MyIA.AI.Notebooks/SciencesCalcul/Biologie/README.md) | `numpy scipy matplotlib biopython brian2 dit` | |
| Informatique | [README](MyIA.AI.Notebooks/SciencesCalcul/Informatique/README.md) | manifeste ; `torch` pour Compression-05 et Complexity-02d ; `stim`, facultatif, pour Complexity-06 | modèle de langage pour Compression-07 |
| Géographie, Droit | [Géographie](MyIA.AI.Notebooks/SciencesCalcul/Geographie/README.md), [Droit](MyIA.AI.Notebooks/SciencesCalcul/Droit/README.md) | manifeste (Géographie) ; bibliothèque standard (Droit) | |
| CaseStudies, cross-series | [CaseStudies](MyIA.AI.Notebooks/CaseStudies/README.md), [cross-series](MyIA.AI.Notebooks/cross-series/README.md) | manifeste (CaseStudies) ; `matching-cv/scripts/install_deps.sh` ou `.ps1` | |

**Contrôler l'installation.** Ce script compare votre machine aux besoins d'une série, sans rien modifier, et donne le remède de chaque manque ([mode d'emploi](docs/reference/series-environment.md)) :

```bash
python scripts/environment/check_series_environment.py --liste
python scripts/environment/check_series_environment.py --serie SymbolicAI --part Lean
```

---

## Configuration

La plupart des carnets s'exécutent sans clé d'API. Les autres lisent leurs clés dans un fichier local, que Git ignore. Chaque dossier concerné contient un modèle commenté à copier :

```bash
cp MyIA.AI.Notebooks/GenAI/.env.example MyIA.AI.Notebooks/GenAI/.env
# Éditer le fichier .env avec vos clés
```

| Série | Fichier, sous `MyIA.AI.Notebooks/` | Variables principales |
|---|---|---|
| GenAI | `GenAI/.env` | `OPENAI_API_KEY`, `ANTHROPIC_API_KEY` ; `HUGGINGFACE_TOKEN` au besoin |
| ArgumentAnalysis | `SymbolicAI/ArgumentAnalysis/.env` | `OPENAI_API_KEY`, `OPENAI_CHAT_MODEL_ID` |
| Lean 07 à 10 | `SymbolicAI/Lean/.env` | `OPENAI_API_KEY` ; `GITHUB_TOKEN` pour LeanDojo (10) |
| SemanticWeb, à partir de SW-12 | `SymbolicAI/SemanticWeb/.env` | `OPENAI_API_KEY`, `ANTHROPIC_API_KEY` ou `GEMINI_API_KEY` |
| SmartContracts | `SymbolicAI/SmartContracts/.env` | `DEPLOYER_PRIVATE_KEY` et adresse RPC du réseau de test ; `OPENAI_API_KEY` pour SC-11 |
| ApprentissageSymbolique 09 et 11 | `ML/ApprentissageSymbolique/.env` | `OPENAI_API_KEY`, facultative |
| OrchestrationAgents | `ML/OrchestrationAgents/.env` | `ACTIVE_PROVIDER` et la clé du fournisseur choisi |
| QuantConnect | `QuantConnect/.env` | `QC_API_USER_ID`, `QC_API_ACCESS_TOKEN` |
| GameTheory | `GameTheory/.env` | facultatif : paramètres d'exécution (`BATCH_MODE`, `LEAN_TIMEOUT`) |
| Carnets C# | `Config/settings.json` | `apikey`, `model` ; modèles `settings.json.openai-example` et `settings.json.azure-example` |

---

## Kernels Jupyter

Un noyau est le programme qui exécute les cellules d'un carnet. Les quatre premiers du tableau suffisent à presque tous les carnets.

| Noyau | Carnets concernés | Installation (scripts sous `MyIA.AI.Notebooks/`) |
|---|---|---|
| `python3` | carnets Python | étape 2 de l'installation rapide |
| `.net-csharp` | carnets C# | étape 4, qui installe aussi `.net-fsharp` et `.net-powershell` |
| `rust` | carnets Rust | étape 5 ; parfois une bibliothèque du système (Z3, OR-Tools, HiGHS, fontconfig) ou Java |
| `lean4-wsl` | carnets Lean 4 | `GameTheory/scripts/setup_wsl_lean4.sh`, dans WSL, Linux ou macOS ; sous Windows, `setup_lean4_kernel.ps1` enregistre ensuite le noyau |
| `python3-wsl` | Lean-07, 08 et 10, ApprentissageSymbolique 04 et 06, Argumentation-14 | `SymbolicAI/Lean/scripts/setup_wsl_python.sh` |
| `gametheory-wsl` | GameTheory-13 et 17 | `GameTheory/scripts/setup_wsl_openspiel.sh` dans WSL, puis `setup_wsl_kernel.ps1` |
| `pyphi` | IIT-01 à IIT-06 | `IIT/scripts/setup_pyphi_env.ps1` ou `.sh` |
| `coursia-argumentanalysis` | ArgumentAnalysis | `SymbolicAI/ArgumentAnalysis/scripts/setup_argumentanalysis_env.ps1` ou `.sh` |
| `smartcontracts` | SmartContracts | `SymbolicAI/SmartContracts/scripts/setup.sh`, dans WSL sous Windows |
| `coursia-ml-training`, `coursia-maf` | une partie de ML, de PostTraining et d'autres séries ; AgentFramework | environnements conda dédiés |

Un carnet peut demander un noyau que vous n'avez pas (`NoSuchKernel: No such kernel named coursia-ml-training`). Votre noyau `python3` convient presque toujours, et [la référence des noyaux](docs/reference/kernels-runtime.md#le-carnet-demande-un-noyau-que-vous-navez-pas-nosuchkernel) donne l'option à passer. Ce document tient à jour les versions et les environnements conda : il prime sur ce tableau. `jupyter kernelspec list` affiche les noyaux déjà installés.

---

## Infrastructure Docker

Beaucoup de carnets GenAI appellent une API distante (OpenAI, Anthropic) et se passent de Docker. Pour faire tourner les modèles chez vous, le dépôt fournit des services en conteneurs. Prévoyez Docker (avec WSL2 sous Windows), une carte NVIDIA et le NVIDIA Container Toolkit, 32 Go de mémoire vive et 100 Go de disque.

| Dossier, sous `docker-configurations/services/` | Rôle | Mémoire GPU indicative |
|---|---|---|
| `comfyui-qwen` | images, ComfyUI : création (Qwen Image Edit 2509) et retouche (2511) | 16 Go en version quantifiée, jusqu'à 29 Go en pleine précision |
| `forge-turbo` | images, SDXL Turbo | 6 à 10 Go |
| `sd-forge`, `sd-forge-main`, `sdnext` | images, Stable Diffusion et SDXL | 3 à 10 Go |
| `vllm-zimage` | images, Z-Image | 10 Go |
| `comfyui-video` | vidéo : HunyuanVideo, Wan, AnimateDiff | 9 Go au repos, jusqu'à 20 Go |
| `whisper-api`, `whisper-webui`, `qwen-asr-api`, `funasr-api` | parole vers texte : Whisper, Qwen3-ASR, FunASR | 4 à 10 Go |
| `tts-api`, `tts-zonos3` | texte vers parole, Kokoro et ZONOS3 | 2 à 3 Go |
| `tts-multi` | texte vers parole : Kokoro, TADA et Qwen3 | selon le modèle |
| `tts-fishaudio` | texte vers parole, S2-Pro | 20 Go |
| `musicgen-api`, `demucs-api` | musique ; séparation des sources audio | 10 Go ; 4 Go |
| `orchestrator` | surveillance des services, avec FLUX.1 et Stable Diffusion 3.5 | selon le modèle |
| `planners-fast-downward` | planification PDDL | aucune |

La pile s'orchestre avec la CLI `genai.py` :

```bash
cp docker-configurations/services/comfyui-qwen/.env.example docker-configurations/services/comfyui-qwen/.env
python scripts/genai-stack/genai.py docker status              # état des services
python scripts/genai-stack/genai.py docker start comfyui-qwen  # démarrer (--build : reconstruire l'image ; restart : redémarrer)
python scripts/genai-stack/genai.py docker stop all            # tout arrêter
python scripts/genai-stack/genai.py gpu --detailed             # mémoire GPU disponible
```

**Avant le premier démarrage.** Copiez de même le `.env.example` des autres services qui en ont un. Celui de ComfyUI attend `CIVITAI_TOKEN` et `HF_TOKEN`, pour télécharger les modèles. Beaucoup de services visent la deuxième carte graphique (indice 1). Avec une seule carte, mettez cet indice à 0, dans la variable du service (`GPU_DEVICE_ID`, `GPU_PCI_INDEX`) ou sur la ligne `device_ids` de son `docker-compose.yml`. `vllm-zimage` demande aussi `docker network create genai-network`.

**Services hors CLI.** Ceux que `genai.py docker start --help` ne liste pas, comme `sdnext`, `tts-multi` ou `planners-fast-downward`, se lancent par `docker compose up -d` depuis leur dossier.

La pile utilise aussi l'encodeur Qwen 2.5-VL 7B, Qwen3-VL 4B, Semantic Kernel et Papermill. Modèles et quantification : [genai-services.md](docs/genai/genai-services.md). Autres conteneurs : [JupyterLab](docker-configurations/learning/README.md) et [LEAN, le moteur de QuantConnect](docker-configurations/quantconnect/README.md).

---

## Scripts et validation

Pour valider ou exécuter un carnet, utilisez ces scripts plutôt qu'un script écrit pour l'occasion ([liste complète](docs/reference/scripts-reference.md)). Ils lisent le noyau dans les métadonnées du carnet.

| Script | Usage |
|---|---|
| `scripts/notebook_tools/notebook_tools.py` | toutes les séries : `validate`, `execute`, `analyze`, `skeleton`, `check-env` |
| `scripts/notebook_tools/notebook_helpers.py` | lire un carnet et l'exécuter cellule par cellule |
| `scripts/genai-stack/genai.py` | pile GenAI : `docker`, `gpu`, `validate`, `notebooks`, `models`, `auth` |
| `scripts/smartcontracts/validate_sc_notebooks.py` | SmartContracts : `--quick`, `--execute --anvil` |

```bash
# Contrôler la structure des carnets d'une série
python scripts/notebook_tools/notebook_tools.py validate MyIA.AI.Notebooks/Sudoku

# Exécuter un carnet (Papermill)
python scripts/notebook_tools/notebook_tools.py execute MyIA.AI.Notebooks/Sudoku/Sudoku-00-Environment-CSharp.ipynb

# Vérifier l'environnement d'une famille
python scripts/notebook_tools/notebook_tools.py check-env GenAI

# Valider toute la pile GenAI
python scripts/genai-stack/genai.py validate --full
```

`--cell-by-cell` exécute les cellules une à une, pour la mise au point. Papermill n'injecte pas de paramètres dans les carnets C# et Rust. Un carnet Lean s'exécute depuis son projet, avec `--cwd` et le dossier donné par [cette table](docs/reference/lean-notebook-lake-map.md).

À chaque Pull Request, GitHub Actions vérifie le format des carnets, la syntaxe des cellules et la présence des sorties, sans exécuter les carnets : l'auteur fournit les sorties d'une exécution complète.

---

## Outils Claude Code

Le dépôt contient une configuration Claude Code pour entretenir et enrichir les carnets : des agents spécialisés (carnets, QuantConnect, preuves Lean, GenAI, README, présentations, entraînement de modèles, coordination) et des commandes comme `/verify-notebooks`, `/enrich-notebooks`, `/build-notebook`, `/coordinate` et `/review-student-prs`. Les définitions se trouvent dans `.claude/agents/` et `.claude/skills/`. L'inventaire et les usages recommandés sont dans [subagents-reference.md](docs/reference/subagents-reference.md).

---

## Outils et dépendances externes

Ce tableau donne les bibliothèques principales et la version demandée par chaque `requirements.txt`. Les paquets NuGet des carnets C# se téléchargent à l'exécution.

| Outil | Séries | Provenance |
|---|---|---|
| Z3 | Sudoku, Search, SMT, Tweety, GameTheory | `z3-solver>=4.13` (`>=4.12` pour la sous-série Z3) |
| OR-Tools (CP-SAT) | Sudoku, Search, Planners, GameTheory | `ortools>=9.8` (`>=9.11` pour GameTheory) |
| PySAT (Glucose3, Minisat22, Cadical103) | GameTheory, Search, Tweety | `python-sat>=0.1.8` (GameTheory) |
| Métaheuristiques | Search, Sudoku | `deap>=1.4`, `pygad>=3.3`, `mealpy>=3.0`, `pymoo>=0.6` ; `simanneal>=0.5` (Sudoku) |
| Unified Planning, Fast-Downward | Planners | `unified-planning>=1.1`, `up-fast-downward>=1.0` |
| Tweety et JPype | Tweety, ArgumentAnalysis | `jpype1>=1.4` ; JAR téléchargés par `Tweety/scripts/download_tweety_tools.py` |
| Lean 4, Mathlib | Lean, GameTheory, projets `*_lean` | `elan` ; agents de preuve (Lean 07 à 09) : `semantic-kernel>=1.39.0`, `openai>=1.0.0`, `anthropic>=0.20.0` |
| OpenSpiel, Nashpy, Axelrod | GameTheory | `open_spiel>=1.4`, `nashpy>=0.0.40`, `axelrod>=4.0.0` (GameTheory-06) |
| Infer.NET | Probas | paquet NuGet ; [parcours détaillé](MyIA.AI.Notebooks/Probas/Infer/README.md) |
| PyMC, ArviZ, Pyro | Probas | `pymc>=6.0`, `arviz>=1.0`, `pyro-ppl>=1.8`, `torch>=2.0` |
| JAX, NumPyro | Sudoku-15 | `jax>=0.4`, `numpyro>=0.12` |
| scikit-learn, hmmlearn, yfinance | Probas (PyMC-HMM-Trading-Alpha), QuantConnect | `scikit-learn>=1.2`, `hmmlearn>=0.3`, `yfinance` |
| Apprentissage par renforcement | ML/ApprentissageParRenforcement | `stable-baselines3[extra]>=2.0`, `gymnasium>=0.29`, `pettingzoo[classic]>=1.24`, `highway-env>=1.8` |
| QuantConnect LEAN | QuantConnect | `quantconnect-stubs>=14.0` ; serveur MCP `qc-mcp` |
| Audio et diffusion | GenAI | `faster-whisper>=0.10`, `librosa>=0.10`, `transformers>=4.35`, `diffusers>=0.24` |
| PyPhi | IIT | `pyphi==1.2.0`, avec `numpy<2` |

---

## Langues

Le cours est écrit en français. Sa traduction est préparée, mais pas encore publiée.

- **Corpus de traduction.** [`translations/`](translations/README.md) contient un fichier CSV par série, qui reprend le texte français cellule par cellule. C'est la source de vérité de la traduction ; son README décrit le schéma. L'anglais (`text_en`) est rempli en partie dans plusieurs fichiers et le russe (`text_ru`) dans deux. Ces tranches datent d'avant la suspension du travail, le 2026-11-01.
- **Moteur.** La traduction repose sur le [moteur d'Argumentum](docs/translation-engine.md), développé par le mainteneur du dépôt. Il reste verrouillé.
- **Documents bilingues.** Quelques dossiers ont un `README.en.md` à côté de leur version française, par exemple [asymmetric_information_lean](MyIA.AI.Notebooks/GameTheory/asymmetric_information_lean/README.en.md). Aucune série n'a encore son README principal traduit.
- **Dépôts de langue.** L'architecture prévue est un dépôt de distribution par langue, avec son index ([#1650](https://github.com/jsboige/CoursIA/issues/1650)). Ces dépôts ne sont pas créés.

---

## Contribution

Vous pouvez contribuer de deux façons :

- [signaler une erreur ou proposer une amélioration](https://github.com/jsboige/CoursIA/issues/new?template=content-feedback.yml), sans Pull Request obligatoire ;
- ouvrir une Pull Request, y compris pour proposer une correction d'exercice, qui sera transformée en exemple guidé crédité avec un nouvel exercice non résolu.

Pour une question d'usage ou d'installation, ou pour montrer une réalisation issue d'un TP, écrivez dans [GitHub Discussions](https://github.com/jsboige/CoursIA/discussions).

Le [guide de contribution](CONTRIBUTING.md) détaille le processus, les validations et l'accompagnement proposé par les mainteneurs et leurs agents. La documentation (README, `docs/`) est écrite en français ; les commentaires de code peuvent être en français ou en anglais.

## Licence

Ce projet est sous licence MIT : voir [LICENSE](LICENSE). Les sources et composants tiers sont crédités dans [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).

## Confidentialité

Le dépôt public ne contient **ni copies ou rendus privés, ni notes ou appréciations, ni données personnelles issues des processus privés d'enseignement ou de notation** (listes de classe, adresses e-mail, identifiants scolaires).

Les pipelines et données de notation vivent sur un stockage privé hors dépôt ; seul le [moteur de notation générique](dotnet/GradeBookApp/) est public, vide de données. Détails et posture PII : [PRIVACY.md](PRIVACY.md).

---

Repository : [github.com/jsboige/CoursIA](https://github.com/jsboige/CoursIA)

<!-- README-DATE: 2026-12-31 -->
