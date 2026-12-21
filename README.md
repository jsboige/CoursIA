# CoursIA

**Apprendre l'intelligence artificielle par la pratique, des fondements théoriques aux applications avancées.**

CoursIA est un ensemble de cours d’intelligence artificielle en français, construits autour de carnets Jupyter, d’exercices et de projets. Vous apprendrez à représenter un problème, à programmer une solution et à vérifier ce qu’elle permet de conclure. Selon le sujet, cette vérification prend la forme d’un contre-exemple, d’une comparaison sur des données nouvelles, d’une simulation ou d’une preuve.

Le parcours va de la recherche et des contraintes au raisonnement formel, aux probabilités et à la théorie des jeux. L’apprentissage automatique, y compris l’apprentissage par renforcement, prépare aux applications en traitement des langues, en IA générative et en trading algorithmique. Les sciences du calcul y apportent d’autres façons de poser les questions, de la compression de l’information et de la complexité à la modélisation en physique et en biologie. On peut aussi étudier les symétries du plan en dessinant des motifs, choisir des sites sur une carte ou traduire des règles de droit en contraintes. Les parcours de recherche abordent notamment la preuve mécanisée, l’évaluation des modèles et l’émergence causale dans leurs représentations internes.

Les carnets utilisent principalement Python, C# avec .NET Interactive et Lean 4. Des parcours en Rust complètent plusieurs séries, notamment en recherche, Sudoku et théorie des jeux. De nombreux concepts existent en **jumeaux C#/Python** : même problème et même progression, dans deux écosystèmes, afin de distinguer les idées de leur implémentation. Les parcours locaux sans clé ni GPU offrent une entrée immédiate ; les séries qui requièrent une API, le cloud, WSL ou une infrastructure GPU documentent leur environnement dès la mise en route.

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)

---

> **Catalogue vivant** -- Pour l'inventaire exhaustif (comptes par série, statut READY/DEMO, maturité PRODUCTION/BETA), consultez **[`COURSE_CATALOG.generated.md`](COURSE_CATALOG.generated.md)**. Généré par l'automatisation, ce catalogue porte les chiffres et les statuts ; ce README en donne la vue d'ensemble pédagogique.

## Commencer ici

### Comment lire ce README — choisir une première expérience

Le [guide des notebooks](MyIA.AI.Notebooks/README.md) relie les familles du cours et propose des séances de travaux pratiques. Pour entrer directement dans un carnet, choisissez une question de la table. Chaque ligne mène à un exemple que vous pouvez examiner à partir de ses sorties enregistrées.

| Question de départ | Premier carnet | Ce qu'on y apprend |
|---|---|---|
| Comment un programme trouve-t-il son chemin ? | [Un aspirateur, un taquin et un itinéraire](MyIA.AI.Notebooks/Search/Part1-Foundations/Search-01-StateSpace.ipynb) | Choisir les informations à garder dans un état et reconstruire une suite d’actions. |
| Comment savoir si une solution est la seule ? | [L’audit de grilles de Sudoku](MyIA.AI.Notebooks/Sudoku/Sudoku-20-CorpusAudit-Python.ipynb) | Distinguer une grille valide, un puzzle à solution unique et un puzzle facile pour un solveur donné. |
| Une information exacte vaut-elle le prix qu’on la paie ? | [La décision de souscription](MyIA.AI.Notebooks/Probas/DecisionTheory/Actuariat/Actuariat-05-Valeur-Info-Souscription-Python.ipynb) | Calculer ce qu’un examen peut changer à une décision, puis tenir compte de son coût. |
| Comment un modèle situe-t-il un objet dans une image ? | [Détecter un centre et reconstruire une boîte](MyIA.AI.Notebooks/ML/DataScienceWithAgents/04-Vision/CV-04b-Detection-AnchorFree-From-Scratch-Python.ipynb) | Mesurer l’effet d’une erreur de localisation à données et protocole fixés. |
| Comment vérifier la source d’une réponse générée ? | [Retrouver les passages utiles](MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/01-Hands-On-Grounding.ipynb) | Séparer la sélection des documents du travail de rédaction du modèle. |

Pour une première séance, lisez l’énoncé et anticipez le résultat avant de regarder la sortie. Une fois le carnet ouvert dans Jupyter, modifiez une hypothèse et relancez le calcul. En binôme, comparez les raisonnements qui vous ont conduits à prévoir un changement ou une invariance.

### Démarrer sans rien installer

[![Ouvrir dans GitHub Codespaces](https://github.com/codespaces/badge/svg)](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json)

Le bouton ci-dessus ouvre un Codespace déjà porteur des **sept noyaux canoniques** du dépôt (`python3`, `global-3.13`, `.net-csharp`, `.net-fsharp`, `.net-powershell`, `lean4`, `rust`) : le [`devcontainer`](.devcontainer/devcontainer.json) utilise l'image d'apprentissage publiée sur GHCR — l’image est préconstruite. Vérifiez le noyau demandé par le carnet et les services éventuels avant l’exécution. **Le quota Codespaces consommé est celui de votre compte** (les heures gratuites du plan GitHub personnel, puis facturation) — fermez le Codespace quand vous ne l'utilisez plus. Sans compte ou sans quota, le repli local est une seule commande ([sous-issue 1.3](docker-configurations/notebook-runner/README.md)) :

```bash
docker run -p 8888:8888 ghcr.io/jsboige/coursia-learning:latest
```

### De la lecture d’un carnet à un cours complet

Un carnet de CoursIA réunit une question, le programme qui la traite et les résultats d’une expérience. Pour une première visite, choisissez une question de la table précédente et allez jusqu’à la première décision que vous pourriez prendre vous-même. Dans le taquin, c’est le choix du mouvement à essayer. En assurance, c’est celui de demander ou non un examen complémentaire. Dans une application documentaire, c’est le passage que vous donneriez au lecteur pour justifier une réponse.

Pour apprendre la méthode, ouvrez le guide de la sous-série. Vous y trouverez les notions à acquérir dans l’ordre, les variantes proposées dans d’autres langages et les expériences que l’on peut laisser pour une seconde lecture. Pour construire un cours, le [guide des notebooks](MyIA.AI.Notebooks/README.md) relie ces progressions, propose des travaux pratiques et indique où le calcul peut être confronté à une preuve.

### Choisir sa vitesse de lecture

Une série ne se lit pas comme une liste de fichiers à parcourir en entier. La numérotation de ses notebooks distingue **trois vitesses de lecture**, et chacun choisit la sienne, série par série :

| Vitesse | Ce qu'on lit | Comment le reconnaître |
|---|---|---|
| **Parcours principal** | les notebooks à **numéro nu** (`01`, `02`, `03`…), dans l'ordre | chacun porte un concept et ne suppose que ce qui le précède ; mis bout à bout, ils couvrent l'essentiel de la série |
| **Approfondissement** | les notebooks à **lettre** d'un palier (`02b`, `02c`…) | une lettre creuse le palier dont elle porte le numéro : formalisation, variante, résultat plus récent. On l'ouvre pour aller plus loin sur ce palier, pas pour avancer dans la série |
| **Recherche** | les sections « Pour aller plus loin » des READMEs | une piste en extension du parcours, à ouvrir après lui |

Pour un premier passage, lisez les numéros nus d'une série sans ouvrir une seule lettre. Revenez ensuite aux lettres des paliers qui vous ont retenu. Les jumeaux Python, C# et Lean d'un même notebook partagent son numéro : choisissez l'implémentation, pas le contenu.

Les **sous-séries** ne sont pas une vitesse de lecture : chacune est un espace à part entière. Deux formes se distinguent. Une sous-série de **sous-domaine** est aussi accessible que la série mère : son escalier monte tôt, au palier où son sujet entre, et son parcours se suit au même niveau que le parcours principal. Un **banc de recherche** s'ouvre en extension du parcours principal : son capstone se situe à la fin de la série. Le README de chaque sous-série annonce sa forme.

Les READMEs de série adoptent progressivement cette organisation. D'abord la table du parcours principal, où chaque palier renvoie à ses approfondissements ; puis les approfondissements, décrits palier par palier ; enfin les sections « Pour aller plus loin » ; les sous-séries, elles, sont présentées à part, chacune annoncée par sa forme. Chaque section y annonce son public : Découverte, Licence ou Recherche.

### Choisir son principe de navigation

Quatre façons d'entrer dans le dépôt, sans parcourir tout le catalogue :

1. **Par série, à sa vitesse** : ouvrir le README d'une série (voir [Séries de notebooks](#séries-de-notebooks)) et suivre son parcours principal. C'est le mode de lecture par défaut.
2. **Par itinéraire narratif** : [PARCOURS.md](PARCOURS.md) présente trois itinéraires certifiés qui traversent plusieurs séries (accéléré GenAI, IA symbolique, lecture AIMA), avec leur public, leur durée et leur sortie concrète. Les cinq pages du catalogue qui listent les notebooks par domaine y sont présentées comme des **vues du catalogue**, pas comme des parcours.
3. **Par contrainte d'infrastructure** : [`parcours.qmd`](https://jsboige.github.io/CoursIA/docs/parcours.html) propose trois niveaux d'équipement : local sobre (Python seul), .NET et Lean, puis GenAI complet (Docker et GPU).
4. **Par inventaire** : le [catalogue](COURSE_CATALOG.generated.md) liste tout, avec les statuts et la maturité.

Pour exécuter immédiatement, commencer par [Mise en route](#mise-en-route), puis ouvrir le notebook `Setup` ou `Environment` de la série choisie.

Le répertoire [docs/](docs/README.md) rassemble ensuite les références d'infrastructure, de validation et de contribution.

## Cartographie rapide du dépôt

```text
MyIA.AI.Notebooks/
  Search/          -> Algorithmes de recherche (BFS, A*, Métaheuristiques, CSPs) -- point d'entrée idéal pour débutants
  Sudoku/          -> Résolution multi-paradigme -- plusieurs approches pour un seul problème (C#, Python, Rust)
  SciencesCalcul/  -> Mathématiques, physique, biologie, informatique, droit et géographie
    Informatique/Complexity/  -> Théorie de la complexité, coût de la vérification et de la recherche (P/NP, #P, algorithmique en ligne)
    Informatique/Compression/ -> Représenter l’information à moindre coût (Huffman, LZ77, ANS, MDL), optimalité prouvée en Lean
  SymbolicAI/      -> Raisonnement formel (Lean 4, Tweety, Semantic Web, Smart Contracts, Planners, SMT, Argument Analysis, CLIPS, SymPy) -- la plus vaste série du dépôt
  Probas/          -> Programmation probabiliste (Infer.NET, PyMC, Pyro) + théorie de la décision
  GameTheory/      -> Théorie des jeux, équilibres de Nash, mechanism design (sous-séries Dynamics, Coalitions, Metajeux, SocialChoice)
  ML/              -> Machine Learning (ML.NET, apprentissage symbolique, agents ADK, apprentissage par renforcement : du bandit au post-training des LLMs, DQN, PPO, SAC, GRPO, DPO)
  NLP/             -> Traitement automatique des langues -- du mot aux modèles du langage (spaCy, CRF, word2vec)
  IIT/             -> Information intégrée (Tononi, PyPhi) + banc ICT : trajectoires causales, du tri au LLM
  SciencesCalcul/Physique/ -> Des modèles aux calculs vérifiables (Burgers, théories de jauge, intégrales de Feynman, information quantique)
  CaseStudies/     -> Études de cas interdisciplinaires
  GenAI/Image/05-History/ -> Art génératif sur les groupes de symétrie du plan (frieze, wallpaper, rosettes)
  GenAI/           -> IA générative (Image, Audio, Video, 3D, Texte, Semantic Kernel, Aspire, Vibe Coding) -- l'une des plus vastes séries
  QuantConnect/    -> Trading algorithmique (notebooks pédagogiques + stratégies backtestées + pipeline ML)
  cross-series/    -> Applications transversales (matching-cv, métadonnées, i18n, systèmes multi-agents, évaluation et livraison)
```

Le dépôt rassemble les notebooks pédagogiques, leurs projets Lean 4 compagnons et un corpus de traduction structuré sous `MyIA.AI.Notebooks/`. Le [catalogue généré](COURSE_CATALOG.generated.md) fait foi sur les comptes et statuts par série ; les références Lean et de traduction documentent leurs propres mesures à jour.

### Pourquoi ces matières se retrouvent-elles dans le même cours ?

Prenons une décision familière à une école. Plusieurs ateliers doivent avoir lieu le même après-midi. Chaque salle a une capacité, certains enseignants interviennent dans deux ateliers, les élèves ont des préférences et personne ne sait encore combien d’inscrits se présenteront. Selon la responsabilité que l’on confie au programme, ce projet emprunte des chemins différents dans le dépôt.

| Ce que l’école demande | Le problème que vous apprenez à poser | Où l’étudier |
|---|---|---|
| Proposer un horaire réalisable | Représenter les salles, les créneaux et les incompatibilités. Quand deux exigences se contredisent, retrouver celles qu’il faudrait revoir. | [Recherche et contraintes](MyIA.AI.Notebooks/Search/Part2-CSP/README.md) puis [ordonnancement](MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-04-JobShopScheduling-Python.ipynb) |
| Distribuer les places | Choisir entre l’efficacité de l’affectation, la stabilité des appariements et les incitations que crée la règle d’inscription. | [Coalitions](MyIA.AI.Notebooks/GameTheory/Coalitions/README.md) et [choix social](MyIA.AI.Notebooks/GameTheory/SocialChoice/README.md) |
| Anticiper les absences | Définir l’information disponible à la date d’inscription et tester la prévision sur une autre promotion. | [Analyse de données](MyIA.AI.Notebooks/ML/DataScienceWithAgents/README.md) et [modèles probabilistes](MyIA.AI.Notebooks/Probas/README.md) |
| Décider s’il faut ouvrir une séance supplémentaire | Comparer le coût d’une salle vide à celui des refus, puis évaluer ce qu’apporterait une confirmation de présence. | [Théorie de la décision](MyIA.AI.Notebooks/Probas/DecisionTheory/README.md) |
| Expliquer une affectation | Retrouver la règle, les faits et la capacité qui ont conduit à la décision. Distinguer une priorité réglementaire d’une préférence. | [Raisonnement symbolique](MyIA.AI.Notebooks/SymbolicAI/README.md) et [recherche documentaire](MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/README.md) |
| Réviser le programme en cours de journée | Tenir compte des désistements, des décisions déjà annoncées et de ce qu’on apprendra en attendant. | [Planification](MyIA.AI.Notebooks/SymbolicAI/Planners/README.md) et [apprentissage par renforcement](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/README.md) |

Ce scénario est une proposition de travail commun. Les carnets l’abordent par des problèmes différents, du planning de garde au marché d’admission. L’intérêt de les rapprocher est de repérer le moment où la question change. Un calendrier réalisable peut laisser les ateliers les plus demandés hors de portée d’un groupe. Un excellent prédicteur d’absences ne donne aucune indication, à lui seul, sur l’effet d’un rappel. Et quand les élèves apprennent la règle d’affectation, ils peuvent modifier la liste qu’ils déclarent.

### Graphe des prérequis entre séries

Le diagramme ci-dessous encode les liens de prérequis explicites énoncés dans [Parcours recommandés](#parcours-recommandés) — chaque arête y est justifiable par une phrase existante de cette section, aucune relation n'est inventée. IIT et `cross-series` ne figurent pas comme nœuds : la section *Explorer les frontières de recherche* les mentionne sans leur assigner de position de prérequis. Compression, NLP, Physique et Symmetry non plus : chacune s'ouvre par ses propres portes d'entrée, décrites dans son README, sans position de prérequis dans les parcours.

```mermaid
flowchart LR
    Search(["Search<br/>algorithmes de recherche"]) --> Sudoku(["Sudoku<br/>résolution multi-paradigme"])
    Sudoku --> Complexity(["Complexity<br/>vérifier, trouver"])
    Sudoku --> ML(["ML<br/>pipeline supervisé"])
    ML --> RL(["RL<br/>apprentissage par expérience"])
    ML --> GenAI(["GenAI<br/>IA générative"])
    ML --> QuantConnect(["QuantConnect<br/>trading algorithmique"])
    Probas(["Probas<br/>incertitude & décision"]) --> GameTheory(["GameTheory<br/>agents interactifs"])
    GameTheory --> RL
    SymbolicAI(["SymbolicAI<br/>logique, planners, SMT, Lean"]) --> CaseStudies(["CaseStudies<br/>systèmes hybrides"])

    %% color: explicite -- sans lui, libelle clair sur fond clair en mode sombre GitHub (#15022) ; ton parfois plus fonce que le stroke (le stroke en couleur de texte rendrait infer illisible) : ne pas harmoniser
    classDef track fill:#f5f5f5,stroke:#333,stroke-width:1px,color:#333;
    class Search,Sudoku,Complexity,ML,RL,Probas,GameTheory,SymbolicAI,CaseStudies,GenAI,QuantConnect track;
```

Les deux grands itinéraires du dépôt — *« Démarrer sans service externe »* (Search → Sudoku → Complexity → ML) et *« Raisonner sous incertitude et en interaction »* (Probas → GameTheory → RL) — se rejoignent sur RL, qui hérite des bases algorithmiques (Search) et stratégiques (GameTheory) pour apprendre par expérience. ML se prolonge naturellement vers GenAI et QuantConnect pour le déploiement, tandis que SymbolicAI alimente CaseStudies en briques vérifiables.

#### Une seconde lecture : la construction d'*AIMA*

Le graphe ci-dessus lit le dépôt par **objectif** — ce qu'on veut construire, et sous quelles contraintes d'accès. Il en existe une seconde, par **construction épistémique** : dans quel ordre un agent apprend à représenter ce qu'il sait. C'est celle de Russell & Norvig, *Artificial Intelligence: A Modern Approach*, et le dépôt l'instancie en entier — chaque étage y est une série. L'enchaînement n'apparaissait pas dans la carte parce que les itinéraires ci-dessus sont organisés par but, non par progression conceptuelle.

```mermaid
flowchart LR
    A1(["1 · Search<br/>exploration, heuristiques"]) --> A2(["2 · Sudoku<br/>satisfaction de contraintes"])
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

    %% color: explicite -- sans lui, libelle clair sur fond clair en mode sombre GitHub (#15022) ; ton parfois plus fonce que le stroke (le stroke en couleur de texte rendrait infer illisible) : ne pas harmoniser
    classDef stage fill:#f5f5f5,stroke:#333,stroke-width:1px,color:#333;
    classDef learn fill:#eef4ff,stroke:#333,stroke-width:1px,stroke-dasharray:4 3,color:#333;
    class A1,A2,A3,A4,A4b,A5 stage;
    class AP learn;
```

| Étage *AIMA* | Série | Ce qui l'ancre dans ce dépôt |
|---|---|---|
| Recherche (*Part II — Problem-solving*) | **Search** | « introduit l'exploration et les heuristiques » |
| Satisfaction de contraintes (*Part II*, chapitre 6) | **Sudoku** | [`Sudoku-06-AIMA-CSP`](MyIA.AI.Notebooks/Sudoku/Sudoku-06-AIMA-CSP-Python.ipynb) porte le nom du cadre ; la série « compare plusieurs paradigmes sur un problème constant » |
| Connaissances et raisonnement (*Part III — Knowledge, Reasoning, and Planning*) | **SymbolicAI** | « relie logique, graphes de connaissances, planification, solveurs SMT et preuves Lean » |
| Raisonnement dans l'incertain (*Part IV — Uncertain Knowledge and Reasoning*) | **Probas** | « apprend à représenter l'incertitude — réseaux bayésiens, modèles graphiques, causalité » |
| Théorie de la décision (*Part IV*, chapitres 16-17) | **Probas/DecisionTheory** | « transforme un posterior quantifié en la meilleure action — utilité espérée, valeur de l'information, MDP » |
| Décision multi-agent (*Part IV*, chapitre 18) | **GameTheory** | « ajoute des agents dont les choix dépendent les uns des autres » |
| Apprentissage, à chaque étage | **ML**, **RL** | « transforme ces bases en pipeline d'apprentissage supervisé » ; « ces stratégies peuvent être apprises par l'expérience » |

L'apprentissage n'est pas une septième étape : c'est une **couche disponible à chaque étage** — d'où les liens pointillés. On apprend une heuristique de recherche, un modèle d'incertitude ou une stratégie de jeu sans changer d'étage. Les deux lectures ne se concurrencent pas : la première répond à « par où commencer, avec les moyens dont je dispose », la seconde à « comment ces séries s'emboîtent conceptuellement ».

---

## Parcours recommandés

**Démarrer sans service externe** -- Search introduit l'exploration et les heuristiques ; Sudoku permet ensuite de comparer plusieurs paradigmes sur un problème constant ; Complexity sépare sur ce même problème les deux gestes dont l'écart fonde la théorie de la complexité -- vérifier une grille remplie et en produire une ; ML.NET transforme ces bases en pipeline d'apprentissage supervisé. Ce parcours fonctionne localement, sans clé API.

**Raisonner sous incertitude et en interaction** -- Probas apprend à représenter l'incertitude et à décider ; GameTheory ajoute des agents dont les choix dépendent les uns des autres ; RL montre comment ces stratégies peuvent être apprises par l'expérience.

**Construire une IA vérifiable** -- SymbolicAI relie logique, graphes de connaissances, planification, solveurs SMT et preuves Lean. Les études de cas réemploient ensuite ces briques dans des systèmes hybrides complets.

**Déployer des modèles et des agents** -- ML, GenAI et QuantConnect passent de l'entraînement à l'orchestration, au backtest et au déploiement. Selon le volet, une clé API, Docker, un GPU ou le cloud QuantConnect peut être nécessaire.

**Explorer les frontières de recherche** -- Les preuves formelles, le pipeline ML multi-seed, le post-training des LLMs et IIT/ICT proposent des résultats falsifiables, y compris des résultats négatifs documentés.

### Choisir une suite selon ce que l’on veut comprendre

**Vous connaissez déjà la programmation.** Essayez de résoudre une petite instance à la main et gardez-la pour contrôler le programme. Avec le [Sudoku](MyIA.AI.Notebooks/Sudoku/README.md), vous pourrez changer entièrement de représentation, puis retrouver dans une [preuve de propagation](MyIA.AI.Notebooks/Sudoku/sudoku_lean/README.md) la justification d’un geste aussi simple que rayer un chiffre. Si c’est le coût du calcul qui vous intéresse, suivez plutôt le passage des algorithmes de [recherche](MyIA.AI.Notebooks/Search/README.md) aux modèles de calcul étudiés dans [Informatique](MyIA.AI.Notebooks/SciencesCalcul/Informatique/README.md).

**Vous venez d’une discipline scientifique.** Les [six parcours de sciences et calcul](MyIA.AI.Notebooks/SciencesCalcul/README.md) entrent par les objets de la discipline. Une chaîne de résidus, une onde, une carte, une règle de succession de contrats ou une transformation géométrique donnent une raison d’apprendre à énumérer, à simuler ou à démontrer. Lisez d’abord les hypothèses du modèle. La section consacrée à votre discipline indique quand revenir aux outils généraux.

**Vous développez une application.** Dans les [études de cas](MyIA.AI.Notebooks/CaseStudies/README.md), cherchez la décision que le système doit aider à prendre et les conséquences d’une erreur. Remontez ensuite vers le composant à travailler. Il peut s’agir d’un classement appris, d’une contrainte de sécurité, d’un passage à retrouver dans un document ou du partage d’un état entre plusieurs services. Les parcours [ML](MyIA.AI.Notebooks/ML/README.md), [GenAI](MyIA.AI.Notebooks/GenAI/README.md) et [QuantConnect](MyIA.AI.Notebooks/QuantConnect/README.md) montrent comment éprouver chacun de ces composants dans son contexte.

### Approfondissements — où installer un équipement pour améliorer l’accès aux soins ?

Dans le [cas géographique de l’accès aux maternités en Corse](MyIA.AI.Notebooks/SciencesCalcul/Geographie/SIG-03-Accessibilite-Equipements-Localisation-Python.ipynb), on connaît la répartition des habitants et la position des établissements. Il faut d’abord décider ce que signifie « proche ». Au seuil de 30 km, la distance à vol d’oiseau place 77,37 % de la population à portée d’une maternité existante. Avec les distances routières disponibles, la part tombe à 67,79 %. La carte et les établissements sont restés les mêmes. Ces deux valeurs sont celles du calcul de localisation après regroupement par commune. Sur les carreaux habités, les courbes d’accès donnent respectivement 76,98 % et 67,71 %. Le niveau auquel on regroupe les habitants change lui aussi la réponse.

Ce cas fournit un fil de travail pour passer d’une famille à l’autre. Le carnet de géographie réalise les calculs de distance et de localisation. Les questions qui suivent sont des prolongements à construire en cours.

1. **Formuler un objectif avec [Search](MyIA.AI.Notebooks/Search/README.md).** À nombre de sites fixé, comparez la minimisation de la distance moyenne et la maximisation de la population couverte. Repérez sur la carte qui gagne et qui perd quand vous changez de critère.
2. **Exprimer une incertitude avec [Probas](MyIA.AI.Notebooks/Probas/README.md).** Si l’on disposait de durées de trajet répétées, comment remplacer le seuil kilométrique par la probabilité d’arriver dans un délai donné ? Distinguez les observations disponibles des données qu’il faudrait recueillir.
3. **Vérifier la proposition avec [SymbolicAI](MyIA.AI.Notebooks/SymbolicAI/README.md).** Donnez le choix des sites à un autre groupe et demandez-lui de chercher une commune pour laquelle la couverture annoncée est fausse. Indiquez la convention de distance et le traitement des égalités au seuil.
4. **Rendre le résultat consultable avec [GenAI](MyIA.AI.Notebooks/GenAI/README.md).** Faites produire une courte notice à partir du tableau et de la carte. Pour chaque pourcentage, le lecteur doit pouvoir retrouver la population concernée, la distance utilisée et les sites existants ou hypothétiques.

Le scénario d’ajout de sites du carnet donne un optimum dans le modèle géométrique. Pour annoncer un gain en temps de trajet réel, il manquerait encore les itinéraires vers ces sites. Cette limite est une partie du résultat. Les [études de cas interdisciplinaires](MyIA.AI.Notebooks/CaseStudies/README.md) prolongent cette manière de travailler sur le diagnostic, la planification, l’énergie et l’audit d’algorithmes.

Pour les itinéraires notebook par notebook, leur maturité et leurs prérequis, voir [PARCOURS.md](PARCOURS.md) (parcours narratifs) et [`parcours.qmd`](https://jsboige.github.io/CoursIA/docs/parcours.html) (choix par contraintes d'infrastructure).

---

## Ce qui distingue le curriculum

Le dépôt ne juxtapose pas seulement des technologies : il organise des comparaisons et des passages d'un paradigme à l'autre.

- **Plusieurs langages pour un même problème.** Python porte notamment les modèles d’apprentissage. C# permet de retrouver les concepts avec ML.NET, Infer.NET et Semantic Kernel. Rust fournit une autre lecture des algorithmes et des structures de données. Le projet Lean associé précise quelles propriétés ont été formalisées. Un carnet jumeau partage une question pédagogique. Les bibliothèques et les expériences peuvent différer.
- **Des garanties comparées, pas confondues** : une simulation illustre, un test cherche un contre-exemple, un solveur tranche dans son domaine et une preuve Lean est vérifiée par le noyau. Les séries Search, Sudoku, Complexity, SymbolicAI et GameTheory montrent où chaque niveau de garantie devient pertinent.
- **Une évaluation qui accepte les résultats négatifs** : QuantConnect et le pipeline ML imposent validation hors échantillon, walk-forward et répétition multi-seed ; GenAI distingue l'appel de démonstration du service réellement déployable ; IIT/ICT publie aussi les expériences qui ne confirment pas l'hypothèse.
- **Des sujets de recherche reliés au cours** : théorèmes mécanisés, agents de preuve, neuro-symbolique, post-training et émergence causale prolongent directement les notions introduites dans les séries fondamentales.
- **Des systèmes complets** : études de cas et projets transverses recomposent recherche, contraintes, probabilités, apprentissage et explication dans un même livrable.
- **Le dépôt lui-même comme terrain d'ingénierie agentique** : exécution des notebooks, validation, catalogue et revues croisées sont assistés par une flotte d'agents sous revue humaine ([détail](MyIA.AI.Notebooks/README.md#un-dépôt-vivant--maintenu-par-une-flotte-dagents)).

Cette cohérence permet de lire le dépôt horizontalement — suivre une technique — ou verticalement — reprendre un même problème avec plusieurs familles d'outils.

---

## Philosophie pédagogique

Chaque série fournit son propre point d'entrée : son README donne le parcours principal et ses approfondissements (voir [Choisir sa vitesse de lecture](#choisir-sa-vitesse-de-lecture)), et le notebook de mise en route prépare l'environnement. Les notebooks introduisent leurs prérequis au moment où ils deviennent utiles, plutôt que de supposer un long cours préalable.

Les approches **multi-paradigmes** sont privilégiées. Le Sudoku est résolu par backtracking, contraintes, métaheuristiques et réseaux de neurones ; les jeux sont simulés en Python puis formalisés en Lean 4. Garder le problème fixe rend visibles les compromis entre garantie, performance, interprétabilité et généralisation.

La progression alterne **exemple guidé et exercice** : une notion est d'abord expliquée et observée sur une sortie réelle, puis reprise dans une tâche à compléter. Les cellules d'exercice restent exécutables même avant leur résolution, afin que le lecteur puisse parcourir tout le notebook, comparer les résultats et revenir ensuite sur le code manquant.

Enfin, le dépôt privilégie le chemin d'exécution le plus direct. Search, Sudoku et plusieurs séries ML ou symboliques fonctionnent en local ; les besoins supplémentaires — clé API, WSL, Docker, GPU ou cloud QuantConnect — sont annoncés dans le README et le notebook de mise en route de la série concernée.

---

### Une même question peut conduire à trois sortes de résultats

En optimisation, une solution donne un coût que l’on sait atteindre. Une borne limite le progrès encore possible. Une preuve peut établir que la méthode trouvera toujours un optimum sous des hypothèses données. Les trois résultats ont leur utilité. Pour répartir des livraisons avant le départ des véhicules, il faut une tournée disponible à temps. Pour acheter un logiciel d’optimisation, il faut pouvoir comparer ses résultats à ceux d’autres méthodes. Pour changer la règle qui permet d’écarter toute une branche de la recherche, il faut savoir quelles solutions pourraient disparaître.

Cette distinction accompagne aussi les apprentissages. Une prédiction juste est observable. La qualité attendue sur de nouveaux exemples s’estime à partir d’un échantillon dont il faut expliquer la provenance. Une borne théorique porte sur une classe de problèmes et peut être trop large pour départager deux modèles en pratique. Le [parcours de théorie de l’apprentissage](MyIA.AI.Notebooks/ML/learning_theory_lean/README.md) relie ces niveaux à des questions que l’on rencontre dès le premier classifieur.

## Séries de notebooks

### Search -- Algorithmes de recherche et optimisation

Comment un ordinateur trouve-t-il son chemin dans un labyrinthe, ordonne-t-il un atelier, ou bat-il un humain au Puissance 4 ? Du jeu de plateau à la planification logistique, ces problèmes exigent d’explorer un espace de possibilités pour trouver une solution admissible ou établir qu’elle est optimale. Le fil conducteur de la série n'est pas l'accumulation d'algorithmes mais une seule compétence -- savoir **quand explorer, quand contraindre, et quand combiner les deux** -- construite autour de l'idée de **réduction de l'espace de recherche** : comment passer d'une énumération aveugle exponentielle à une résolution intelligemment guidée.

**[Fondements](MyIA.AI.Notebooks/Search/Part1-Foundations/README.md)** -- La progression part de la formalisation d'un problème en espace d'états (S, A, T, G), puis déroule les grands paradigmes : recherche non informée (BFS, DFS), recherche guidée par heuristique (A*), optimisation locale, évolution, recherche adversariale et Monte Carlo Tree Search jusqu'à l'architecture AlphaGo. La théorie des graphes complète ce socle en jumeaux NetworkX/QuikGraph -- plus courts chemins, centralités, flots -- avant les extensions de pointe : Dancing Links de Knuth, programmation linéaire, automates symboliques à prédicats Z3 et banc d'essai de métaheuristiques. La garantie d'A* n'est pas seulement observée : le lake compagnon [`search_lean`](MyIA.AI.Notebooks/Search/search_lean/) prouve en Lean 4 que l'admissibilité entraîne l'optimalité et que la consistance autorise l'arrêt au premier but extrait.

**[Programmation par contraintes](MyIA.AI.Notebooks/Search/Part2-CSP/README.md)** -- Un changement de paradigme : au lieu de concevoir un algorithme d'exploration, on déclare les contraintes du problème et le solveur trouve les solutions. On y apprend la propagation (AC-3, Forward Checking, MAC) qui élague l'espace avant même de chercher, les contraintes globales d'OR-Tools CP-SAT (AllDifferent, Cumulative), puis les usages industriels -- ordonnancement d'atelier, planification de projet, optimisation combinatoire (sac à dos, bin packing) -- et les frontières du domaine : contraintes souples, raisonnement temporel par algèbre d'Allen, CSP distribués entre agents, et surtout l'hybridation (CP+SAT, CP+ML, et génération de contraintes par LLM). C'est le pont vers SymbolicAI.

**[Recherche heuristique avancée](MyIA.AI.Notebooks/Search/Part1-Foundations/README.md)** -- La montée en gamme sur la recherche informée : bases de données de motifs, recherche à divergence limitée et A* pondéré, mesurés en jumeaux Python/C# sur le taquin et le Rubik's cube. La discrépance combinatoire ouvre ensuite une frontière théorique vivante : colorer en ±1 sans déséquilibrer, comparer un oracle exact CP-SAT aux bornes de Beck-Fiala et Komlós, puis porter ces bornes dans le lake [`discrepancy_lean`](MyIA.AI.Notebooks/Search/discrepancy_lean/).

**[Métaheuristiques composables](MyIA.AI.Notebooks/Search/Part4-Metaheuristics/README.md)** -- Un side-track .NET 9 (GeneticSharp) qui **reconstruit et compose** les métaheuristiques plutôt que d'importer une boîte noire : moteur, grammaire de composition, paysages en dimension N≥5, robustesse aux translations et rotations, synergie d'îles, contrôle de paramètres et No-Free-Lunch. Après avoir isolé l'opérateur de Metropolis, la série confronte ses reconstructions aux implémentations de référence de `mealpy`, puis referme l'expérience par une sélection empirique d'algorithme et une synthèse croisée. On apprend ainsi non seulement à programmer un optimiseur, mais à établir sur quelles familles de problèmes il mérite d'être choisi.

**[Applications](MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/README.md)** -- Chaque concept se mesure sur un problème réel, souvent adapté d'un projet étudiant : N-Queens, plannings, démineur hybride, Wordle par théorie de l'information, nonogrammes, Wave Function Collapse, Puissance 4, tournées de véhicules, portefeuille ou réglage d'hyperparamètres. Une fois le modèle écrit, essayez de faire vérifier la solution par un autre groupe. Une tournée se rejoue dans l’ordre des visites. Un planning se contrôle en recomptant les affectations et les périodes de repos.

**[Frontières](MyIA.AI.Notebooks/Search/Part5-Frontieres/README.md) -- auditer une garantie, distiller un preprint** -- La cinquième partie ne traite pas un problème classique pour l'apprendre : chaque carnet confronte une affirmation récente -- théorème arXiv, preprint de conception de solveurs, garantie d'un mécanisme d'enchères -- à un oracle indépendant, un certificat ou un témoin vérifiable à la main. On y vérifie la coloration d'arêtes cubiques, on modélise un belt balancer Factorio en MIP continu puis en CP-SAT, on audite un planificateur multi-agents, des enchères combinatoires et leurs paiements VCG, des covering arrays, l'apprentissage du branchement, l'équilibre de chaîne d'assemblage, l'assemblage orbital et le RCPSP/max ; viennent ensuite le neural diving, l'abstraction à dette bornée, le problème du mot par automates finis et les ratios d'approximation mesurés sous leurs bornes. Le verdict honnête -- garantie établie, écart mesuré, non comparable -- y compte autant que le résultat, et plusieurs carnets existent en jumeaux Python, C# et Rust.

Cette série est aussi un carrefour : ses algorithmes irriguent Sudoku (DLX, automates), SymbolicAI (Z3, planification PDDL), GameTheory (Minimax, MCTS) et RL (MCTS et DQN), et ses métaheuristiques reviennent régler les hyperparamètres du Machine Learning.

**Pourquoi contrôler l’objectif avant de lancer le solveur ?** Dans [le calendrier sportif](MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-15-SportsScheduling-Python.ipynb), chaque paire d’équipes se rencontre une fois. Inverser le terrain change l’équipe qui se déplace et laisse la distance totale inchangée. Un calendrier peut donc être optimal pour cette somme et imposer deux longs trajets de suite à la même équipe. Une contrainte sur les rondes consécutives écarte précisément ce cas.

Python, C# et Rust | [README détaillé](MyIA.AI.Notebooks/Search/README.md)

Les cinq parties se rejoignent dans le choix d’une **représentation réutilisable**. Un champ de directions peut servir pour de nombreux trajets. Une relaxation donne une borne que l’on recalculera après chaque branchement. Dans une population de solutions, une permutation peut respecter par construction une règle qu’il aurait fallu vérifier à chaque essai. Ces économies ont un prix de préparation et des conditions de validité. Pour étudier les deux, suivez [les cartes et les chemins](MyIA.AI.Notebooks/Search/Part1-Foundations/README.md), puis [les opérateurs de recherche](MyIA.AI.Notebooks/Search/Part4-Metaheuristics/README.md). Les [frontières](MyIA.AI.Notebooks/Search/Part5-Frontieres/README.md) demandent enfin quelle partie de la garantie demeure lorsqu’un modèle appris guide le solveur.

### Sudoku -- Résolution multi-paradigme

Et si l'on prenait un seul problème -- une grille de Sudoku -- pour le résoudre d'une dizaine de manières radicalement différentes ? L'objectif n'est pas de remplir des grilles (un solveur industriel le fait en quelques millisecondes) mais de transformer ce casse-tête en **banc d'essai contrôlé** : parce que le problème reste constant, on isole la seule variable qui change d'un notebook à l'autre -- le paradigme algorithmique -- et l'on rend visible l'arbitrage qui traverse toute l'IA, **garantie de solution contre performance contre généralisation**. Le Sudoku généralisé est NP-complet, de la même famille que SAT ou le voyageur de commerce. Et chaque technique existe en miroir C# et Python, pour comparer un paradigme sans changer de langage.

**Les méthodes exactes -- la garantie pour boussole** -- La première moitié de la série réunit les approches qui trouvent toujours la solution si elle existe. On part du backtracking, l'exploration récursive fondamentale, accéléré par l'heuristique MRV (choisir d'abord la case la plus contrainte) ; puis la couverture exacte de Knuth (Dancing Links), où une représentation de données astucieuse -- des listes doublement chaînées -- transforme les performances sans changer l'algorithme. Vient ensuite le grand basculement vers le déclaratif : au lieu de programmer l'exploration, on déclare les contraintes et le solveur cherche. C'est la programmation par contraintes -- propagation de Norvig (l'élagage seul suffit déjà à résoudre les grilles simples), CSP académique à la AIMA, coloration de graphe, et les solveurs industriels OR-Tools CP-SAT et Choco -- prolongée par l'IA symbolique : le solveur SMT Z3, les automates symboliques à prédicats, les diagrammes de décision binaires. Une étape singulière code treize techniques de déduction humaine (paires nues, candidats cachés, pointing) : le pont entre le raisonnement de la machine et celui du joueur.

**Les méthodes approchées -- échanger la garantie contre autre chose** -- L'autre moitié renonce délibérément à la garantie. Les métaheuristiques inspirées de la nature -- algorithme génétique, recuit simulé, essaim particulaire -- explorent l'espace intelligemment sans jamais promettre d'aboutir, mais souvent très vite. Puis le data-driven inverse la logique : au lieu de programmer la résolution, on l'apprend. Un modèle probabiliste (Infer.NET, NumPyro) place une distribution à posteriori sur les cases ; un réseau de neurones apprend, sur un très grand nombre de grilles résolues, les régularités qui mènent à une solution ; un LLM tente de raisonner sans algorithme explicite. Chacun illustre une limite autant qu'une force : le réseau a besoin d'énormément de données, le LLM trébuche sur le raisonnement logique pur.

**Le banc d'essai comparatif** -- Le notebook de synthèse confronte toutes les approches sur une échelle de difficulté croissante, du facile à l'expert, et c'est là que l'arbitrage paie. Deux enseignements ressortent, contre-intuitifs. D'abord, sur les modèles appris, le volume de données pèse plus lourd que la taille du modèle : un petit réseau bien nourri devance un gros réseau affamé. Ensuite -- et c'est le cœur de la série -- même entraîné jusqu'à une précision quasi parfaite, le réseau de neurones reste un **approximateur** : il peut se tromper, là où les solveurs exacts (Norvig, OR-Tools, Z3) garantissent la solution et sont souvent plus rapides en inference. La leçon n'est pas qu'une approche l'emporte, mais que le bon choix dépend du contexte -- garantie, vitesse, ou capacité à généraliser.

Sudoku est ainsi un point de rencontre des méthodes du dépôt : un seul problème traverse **Search** (backtracking, métaheuristiques, DLX et CSP), **SymbolicAI** (Z3), **Probas** (inférence bayésienne) et **ML** (solveur neuronal et LLM). Les solveurs CP-SAT et MaxSMT y passent aussi de la satisfaction à l'optimisation, tandis qu'un companion statistique soumet leurs benchmarks aux intervalles bootstrap et aux tests de significativité. Enfin, le lake [`sudoku_lean`](MyIA.AI.Notebooks/Sudoku/sudoku_lean/) prouve la correction des règles de propagation : la technique centrale des méthodes exactes est rejouée puis certifiée par le noyau Lean.

**Comparer les solveurs et les grilles.** Les [mesures de difficulté](MyIA.AI.Notebooks/Sudoku/Sudoku-21-DifficultyMeasures-Python.ipynb) séparent les déductions obtenues par propagation des choix qu’il reste à explorer. L’[étude des symétries](MyIA.AI.Notebooks/Sudoku/Sudoku-22-SymmetryDistribution-Python.ipynb) vérifie si deux puzzles ne sont que deux présentations d’une même grille. Enfin, la [recherche de programmes](MyIA.AI.Notebooks/Sudoku/Sudoku-24-AlexNot-BudgetComparison-Python.ipynb) déplace l’apprentissage du côté des règles de résolution. On compare les recettes sur des grilles réservées à l’évaluation, à taille maximale de motif fixée.

C# et Python (OR-Tools, Z3, PyTorch) | [README détaillé](MyIA.AI.Notebooks/Sudoku/README.md)

**Que réutilise-t-on d’une grille à la suivante ?** Une règle comme la paire cachée dispose d’une justification qui s’applique à toute ligne satisfaisant ses hypothèses. Un réseau apprend des régularités du corpus qu’il a reçu. Les [dernières expériences de la série](MyIA.AI.Notebooks/Sudoku/Sudoku-23-AlexNot-ProgramSearch-Python.ipynb) recherchent un troisième objet, un petit programme applicable à plusieurs grilles. Pour comparer les programmes, il faut contrôler les opérations autorisées, les essais consacrés à leur construction et les parentés entre grilles. Deux problèmes qui diffèrent seulement par le nom des chiffres risquent de donner une idée trop généreuse du transfert.

### Complexity -- Théorie de la complexité

Vérifier qu'une solution est correcte, et en trouver une : la théorie de la complexité montre que ces deux gestes peuvent coûter des mondes différents -- c'est même sa question ouverte la plus célèbre. La série prend le Sudoku comme témoin, exactement comme la série précédente : contrôler une grille remplie se lit en 324 lectures, la produire peut demander des centaines de milliers d'appels à un solveur. De cette observation partent les deux étages du parcours. La découverte apprend à compter des pas, pose la frontière P/NP et la réduit en pratique (subset-sum vers Partition, exécutée de bout en bout). La licence monte d'un cran : hiérarchie temporelle, algorithmique online et ses ratios optimaux (ski-rental, paging, secrétaire), la classe #P opposée via déterminant et permanente, et la simulation classique de circuits quantiques -- O(2^n) rattrapée par Gottesman-Knill en O(n²) sur la part stabilisatrice.

Les lettres ouvrent la recherche, chacune sur un résultat lu à la source : transition de phase de SAT, word RAM et conjectures de prétraitement, réductions lopsided du triangle, conjectures online tombées en 2026, BosonSampling, bornes de Kolmogorov, la réfutation annoncée d'ETH examinée pour ce qu'elle établit et ne prouve pas, jusqu'à la règle 30 de Wolfram et aux machines de Gödel. Chaque notion est confrontée au state de Mathlib -- aucune classe de complexité temporelle n'y est définie, et le dépôt l'écrit plutôt que de le contourner. La série tient ses ponts : Ryser réutilisé par Sudoku-15, la discrepancy de Search, la sensibilité reliée au théorème de Huang. Aucune dépendance externe : chaque objet est construit dans le carnet, et les paliers principaux existent en jumeaux C#/Python.

Python et C# | [README détaillé](MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/README.md)

### Compression -- Représenter l'information à moindre coût

Le pendant exact de la question précédente : là où Complexity mesure le coût de *calculer*, Compression mesure le coût de *représenter*. Le parcours principal reconstruit dans le carnet chaque codec fondateur -- Shannon-Fano et Huffman avec l'inégalité de Kraft, le Huffman canonique des formats réels, LZ77 à fenêtre glissante, puis les codes ANS modernes qui approchent l'entropie (environ 0,09 bit par symbole là où Huffman en consomme 1 sur une distribution 99 %/1 %). Le volet appris montre ensuite ce que la compression dit des modèles : quantification, élagage et distillation des poids, jusqu'à MDL -- et l'incompressibilité de Kolmogorov, non calculable, comme borne naturelle.

La série va plus loin que les codecs. Le lake [`Compression_lean`](MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression_lean/) prouve l'optimalité de Huffman et l'inégalité de Kraft-McMillan en Lean 4 ; 04b trace les fronts de Pareto des codecs réels ; 05b construit un découvreur DSL neuro-symbolique de douze opcodes vérifié par SHA-256 ; 07 et 07b font trier des fichiers par un LLM local -- d'abord par appels d'outil opératoires, puis sous Semantic Kernel sur un corpus réel, avec un codec à dictionnaire partagé et son invariant de couverture prouvé, la comparaison publiée y compris quand elle est défavorable. Les paliers 01-04 existent en jumeaux C# en BCL pure.

Python, C# et Lean 4 | [README détaillé](MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/README.md)

### SymbolicAI -- Raisonnement formel

Une machine peut-elle raisonner -- non pas approximer une réponse plausible, mais déduire, prouver, justifier ? C'est le pari de l'IA symbolique, l'autre grande tradition de l'intelligence artificielle : représenter la connaissance sous forme de propositions, de règles et de structures logiques, puis en dériver mécaniquement de nouvelles conclusions. La plus vaste série du dépôt l'explore — des systèmes experts des années 80 jusqu'aux assistants de preuve et aux agents LLM d'aujourd'hui. Le fil conducteur n'est pas une technologie mais une promesse : ce raisonnement est **explicite, vérifiable et explicable** -- exactement ce que l'apprentissage statistique seul ne garantit pas. Et là où les deux paradigmes se rencontrent se trouve le front actif de la recherche : le symbolique devient la couche de contrôle du neuronal -- détecter les incohérences d'un LLM, l'ancrer sur des faits, certifier la robustesse d'un réseau.

La progression suit cette logique : formaliser le raisonnement (Tweety), représenter la connaissance (Semantic Web), la prouver mécaniquement (Lean) ou la vérifier automatiquement par solveurs SMT, l'appliquer à des problèmes concrets (Planners, Smart Contracts), puis la ponter vers le neuronal (Argument Analysis, Symbolic Learning). Chaque sous-série est autonome, mais ensemble elles dessinent une vision cohérente de l'IA symbolique moderne.

**[Tweety](MyIA.AI.Notebooks/SymbolicAI/Tweety/README.md) -- logiques formelles et argumentation computationnelle** -- Construite sur TweetyProject, cette sous-série réunit sous un même toit logiques propositionnelle, du premier ordre, modale, de description et conditionnelle, révision de croyances AGM et surtout argumentation computationnelle. Les bibliothèques Java sont pilotées depuis Python via JPype et, dans leurs jumeaux C#, via IKVM ou des implémentations .NET explicites : on expérimente d'un formalisme et d'un écosystème à l'autre sans masquer le solveur. Des cadres abstraits de Dung, on passe à ASPIC+, DeLP, ABA et Clingo, puis aux frameworks étendus, pondérés et probabilistes, aux dialogues et au vote. Le lake compagnon [`argumentation_lean`](MyIA.AI.Notebooks/SymbolicAI/Tweety/argumentation_lean/) referme la boucle en prouvant l'acceptabilité grounded comme point fixe de Knaster-Tarski ; les certificats s'exécutent dans le notebook par le kernel Lean. Les applications vont du raisonnement juridique et médical au contrôle des incohérences d'un LLM.

**[Semantic Web](MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/README.md) -- de RDF aux graphes de connaissances qui ancrent les LLMs** -- Le Web Sémantique est la promesse d'un Web où les machines comprennent le sens des données, pas seulement leur syntaxe. La sous-série en couvre le spectre complet, et la raison de cette complétude est que les briques s'articulent en couches : RDF définit les données (le triplet sujet-prédicat-objet, un fait élémentaire), SPARQL les interroge, RDFS et OWL ajoutent le raisonnement (hiérarchies de classes, restrictions, inférence automatique), SHACL valide leur qualité, JSON-LD ponte vers le Web des développeurs, RDF-Star ajoute la provenance, et les graphes de connaissances couplés aux LLMs ferment la boucle. C'est ce dernier maillon qui a relancé le domaine après des années de désillusion : GraphRAG a montré qu'un graphe RDF pouvait ancrer un LLM sur des faits vérifiables -- le Web Sémantique comme garde-fou de l'IA générative. Le parcours est délibérément bilingue : fondations en .NET avec dotNetRDF, standards modernes et IA en Python (rdflib, pySHACL, GraphRAG), de nombreux notebooks C# disposant d'un miroir Python pour qui préfère un seul écosystème.

**[Lean](MyIA.AI.Notebooks/SymbolicAI/Lean/README.md) -- la preuve mécanique, où le noyau a toujours le dernier mot** -- Lean 4 est à la fois un langage fonctionnel et un assistant de preuve : une proposition devient un type, une preuve un terme, et le noyau vérifie chaque étape. Le parcours part de Curry-Howard, du mode tactique et de Mathlib, puis introduit l'assistance par LLM. LeanCopilot, LeanDojo et les agents de preuve peuvent proposer ou explorer ; ils ne remplacent jamais le verdict du noyau. Les applications relient cette garantie à la robustesse des réseaux et à des formalisations inspirées de Grothendieck et Conway, puis à des résultats vivants : conjecture de Sendov, théorie de l'analyse de Tao, méthode entropique pour PFR, détection MIMO et problème inverse de Galois. Les notebooks companions importent les lakes et rejouent leurs certificats -- `#check`, `decide`, `#print axioms` -- afin que la preuve soit exécutée, pas seulement citée. Sous Windows, cette série nécessite WSL.

**[Calcul formel avec SymPy](MyIA.AI.Notebooks/SymbolicAI/SymPy/README.md).** Une fraction dont on simplifie un facteur commun fournit une première leçon sur les hypothèses. Le résultat peut être défini en un point où l’expression initiale n’avait aucune valeur. Pour comparer les deux expressions, il faut conserver leur domaine. Quand une matrice dépend d’un paramètre, la même difficulté revient au moment de diviser par un pivot. Le passage à Lean oblige à écrire la condition utilisée. Pour poursuivre l’étude des matrices, des corps ou des figures, la porte d’entrée est désormais [Mathématiques](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/README.md). Le parcours Lean reste consacré à l’apprentissage de l’assistant de preuve.

**[Planners](MyIA.AI.Notebooks/SymbolicAI/Planners/README.md) -- non pas "que prédire ?" mais "que faire ?"** -- La planification automatique répond à une question que l'apprentissage ne pose pas : étant donné un état initial, un ensemble d'actions décrites par leurs préconditions et leurs effets, et un but, quelle séquence d'actions y mène ? C'est une technologie éprouvée -- elle pilote des robots, optimise la logistique, et a dirigé des engins spatiaux autonomes (le Remote Agent de Deep Space, les rovers martiens) -- standardisée par le langage PDDL, qui a fait naître tout un écosystème de solveurs comparables. La sous-série suit la montée en puissance habituelle : des fondations STRIPS et de l'explosion combinatoire de l'espace d'états -- celle qui rend les heuristiques indispensables -- on passe à la planification classique avec Fast-Downward, vainqueur des compétitions IPC, et ses heuristiques admissibles ; puis aux approches avancées -- programmation par contraintes avec OR-Tools, planification temporelle, réseaux de tâches hiérarchiques (HTN). La dernière étape ponte vers le neuro-symbolique : faire générer des plans par un LLM, comparer les solveurs derrière une interface unifiée, apprendre les heuristiques par réseaux de neurones. Le fil rouge rejoint celui de la série -- donner à un modèle de langage une capacité d'action vérifiable et orientée vers un but, plutôt qu'une suite d'actions plausible mais non garantie.

**[SMT](MyIA.AI.Notebooks/SymbolicAI/SMT/README.md) -- la vérification automatique par solveurs SMT** -- Là où Lean accompagne un humain pas à pas dans une preuve, les solveurs SMT (Satisfiability Modulo Theories) automatisent la vérification de propriétés sur des formules logiques riches -- arithmétique, tableaux, chaînes de caractères, types inductifs. La sous-série couvre l'écosystème Z3 dans ses deux déclinaisons : [Z3-API](MyIA.AI.Notebooks/SymbolicAI/SMT/Z3-API/README.md) (bindings Python et C#/.NET, du Sudoku aux tactiques de preuve en passant par les solveurs de quantificateurs et les expressions régulières) et [Z3-Linq2Z3](MyIA.AI.Notebooks/SymbolicAI/SMT/Z3-Linq2Z3/README.md) (Linq-to-Z3, où les requêtes Z3 s'écrivent comme des expressions Linq familières du monde .NET). On y voit aussi la théorie des tableaux et des tableaux imbriqués (nested arrays, 2D/3D), la synthèse de programmes par Resharp, et les automates finis comme contre-exemples. L'enjeu pédagogique est de montrer qu'un solveur SMT peut prendre le relais quand Lean devient trop interactif, et qu'en pratique industrielle (audit de smart contracts, vérification de pipelines, test de propriétés logicielles) ces deux familles de vérification sont complémentaires.

**[Smart Contracts](MyIA.AI.Notebooks/SymbolicAI/SmartContracts/README.md) -- quand le code fait foi, le rendre digne de confiance** -- Un contrat déployé transfère de la valeur sans laisser la possibilité d'un correctif immédiat : sécurité et développement doivent donc avancer ensemble. Le parcours remonte des primitives cryptographiques à Solidity et aux standards applicatifs, puis ajoute tests, fuzzing, invariants et vérification formelle avec Foundry. Il aborde aussi la confidentialité sur une chaîne transparente, la gouvernance et plusieurs écosystèmes non-EVM avant le déploiement. Le lien avec Lean et SMT est direct : dans les trois cas, il s'agit de transformer une confiance intuitive dans le programme en propriétés que la machine peut vérifier.

**[Argument Analysis](MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/README.md) -- où s'arrête le LLM, où commence le vérificateur** -- Distinguer un argument valide d'un sophisme devient un acte critique dans une société saturée de discours générés à la chaîne : quand un LLM produit à la demande un texte plausible, la frontière entre persuasion légitime et manipulation rhétorique se brouille. Cette sous-série pose une question concrète : peut-on prendre un texte argumentatif en entrée et en restituer une carte logique formelle, vérifiée par un solveur, avec détection systématique des sophismes connus ?

L'arc principal est un **pipeline agentique en six temps** (`0-init` → `1-informal` → `2-formal` → `3-orchestration` → `4-capstone` → `5-jtms`), chaque étape existant en version pédagogique et en version *agent* exécutable. Un agent LLM orchestré par Semantic Kernel extrait le tissu informel -- prémisses, conclusions, transitions ; un solveur logique (TweetyProject, via le même pont JPype que la sous-série Tweety) vérifie la cohérence des formalisations propositionnelles ; la dernière étape ajoute un **JTMS** (*justification-based truth maintenance system*), qui garde trace de *pourquoi* chaque croyance tient et sait la rétracter quand son support tombe -- exactement ce qui manque à un LLM qui change d'avis sans savoir qu'il l'a fait.

Autour de cet arc, une douzaine de notebooks explorent les **axes formels** de l'argumentation, chacun sur un angle que le pipeline seul n'atteint pas : sémantiques de Dung (quels arguments survivent aux attaques), sémantiques de *ranking* (les classer plutôt que les accepter ou les rejeter en bloc), *Value-Based AF* (une attaque ne l'emporte que si la valeur qu'elle défend prime, ce qui explique deux désaccords rationnels sur les mêmes faits), modèle de Toulmin (données, garantie, réfutation), et une **matrice de richesse formelle** qui met ces cadres en regard. Trois notebooks d'ontologies (AIF, liens croisés, **vertus** argumentatives) donnent au corpus sa colonne vertébrale sémantique ; un routage multi-backend compare les moteurs derrière une interface unique ; la *restitution en trois actes* et l'*ArgumentProfile* traitent la question aval, souvent négligée : une fois l'analyse faite, comment la rendre lisible à un humain. Trois bibliothèques C# compagnes (adaptateur OWL, synchronisation de jeux de données, gestion de prompts) sortent le tout du notebook.

Cette sous-série est le point d'atterrissage de **deux projets vivants**, dont le travail se distille progressivement ici et dont l'état d'avancement dépasse aujourd'hui ce que les notebooks en montrent.

Le plus mûr des deux est [2025-Epita-Intelligence-Symbolique](https://github.com/jsboigeEpita/2025-Epita-Intelligence-Symbolique), le *moteur* : plusieurs dizaines d'agents spécialistes -- chacun tenant un axe d'analyse, un formalisme ou une étape de vérification -- répartis sur plusieurs systèmes d'orchestration concurrents et protégés par une vaste suite d'intégration. La difficulté propre à ce projet n'est pas d'ajouter un agent de plus : c'est de **consolider en vol** cette diversité d'orchestrateurs sans perdre ce que chacun sait faire -- un problème d'architecture agentique à part entière. C'est de là que vient `argumentation_lib`.

L'autre est [Argumentum](https://www.argumentum.games), le *corpus et le produit* : un jeu de cartes dont la taxonomie compte **1 408 sophismes et 223 vertus** argumentatives, déjà traduite en **huit langues** (français, anglais, russe, arabe, farsi, chinois, espagnol, portugais), avec sa chaîne d'impression et son site. À la taxonomie s'ajoutent **167 cartes Scénarii** -- des situations de discours -- et c'est leur produit cartésien avec les sophismes qui ouvre la voie la plus prometteuse : un corpus d'entraînement *synthétique* de grande taille, engendré par construction plutôt que collecté. Le dépôt CoursIA est ce qui relie les deux -- le notebook [Argumentum Cards](MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-02b-Argumentum-Cards-Python.ipynb) travaille directement cette taxonomie, et le sous-module `Argumentum` en embarque la source.

Tout l'enjeu pédagogique tient dans la jointure -- où le LLM, fiable pour extraire mais faible pour prouver, passe la main au vérificateur formel, et comment une boucle informel/formel converge vers un verdict. C'est l'incarnation appliquée du fil de la série : le symbolique comme garde-fou du neuronal, mis au service de la pensée critique, du fact-checking et de l'audit de contenus générés par IA.

**[CLIPS](MyIA.AI.Notebooks/SymbolicAI/CLIPS/README.md) -- règles exactes, appartenance floue et facteurs de certitude** -- La sous-série met le moteur de règles CLIPS au banc de deux façons de formaliser un même constat : d'un côté une règle exacte, un seuil net ; de l'autre un degré d'appartenance floue, une gradation continue exécutée par FuzzyCLIPS. Elle isole ensuite le facteur de certitude de MYCIN, ni probabilité ni degré flou, et rejoue sa propagation et son cumul le long des règles sur l'exemple WINEX livré par CLIPS, confronté au texte de Shortliffe et Buchanan qui l'a fondé. Les règles s'exécutent dans le moteur CLIPS via `clipspy`, sur un exemple synthétique.

**[Symbolic Learning](MyIA.AI.Notebooks/ML/ApprentissageSymbolique/README.md) -- apprendre de la connaissance, pas seulement des données** -- Cette série, rangée sous [ML](MyIA.AI.Notebooks/ML/README.md), demande comment apprendre avec peu d'exemples, produire des règles lisibles et réutiliser une théorie du domaine déjà connue. Elle part des espaces de versions et de l'apprentissage par explication, passe par la programmation logique inductive et l'apprentissage actif d'automates, puis rejoint le neuro-symbolique : logiques différentiables, fouille de règles sur graphes et boucles où un LLM propose ce qu'un vérificateur symbolique contrôle. L'apprentissage statistique apporte la généralisation numérique ; l'apprentissage symbolique apporte structure, parcimonie et interprétabilité.

Vue d'ensemble, la série raconte une seule idée déclinée d'une sous-série à l'autre : reformuler une affirmation dans un cadre où elle devient vérifiable. Tweety formalise un débat en sémantiques d'acceptabilité, le Web Sémantique ancre des faits dans un graphe interrogeable, Lean réduit une preuve à ce que son noyau accepte ligne à ligne, les contrats se relisent à l'aune de leur vérification formelle, le planificateur confronte une intention dite en mots à un solveur qui tranche, l'argumentation et l'apprentissage symbolique rebouclent un LLM sur un vérificateur. Ce geste -- changer de représentation jusqu'à ce que la garantie devienne possible -- déborde SymbolicAI : on le retrouve dans les portages Lean de la théorie des jeux (existence de Nash, impossibilité d'Arrow, valeur de Shapley) et dans la théorie de la décision de Probas, partout où le dépôt fait passer un résultat du plausible au contrôlable. C'est la grille que propose [La mer qui monte](docs/cadrage/grothendieckian-lens.md) : à mesure que l'IA bascule vers les grands modèles, la rendre digne de confiance, ce sera trouver le cadre où son affirmation se vérifie.

Python, Lean 4 et C# | [README détaillé](MyIA.AI.Notebooks/SymbolicAI/README.md)

### Probas -- Programmation probabiliste

Comment raisonner -- et surtout décider -- quand rien n'est certain ? Un diagnostic médical n'est jamais sûr à cent pour cent, un classement de joueurs dépend de performances variables, et les données arrivent toujours bruitées ou incomplètes. La programmation probabiliste refuse de répondre par un seul chiffre : elle calcule une *distribution* qui dit à quel point on croit à chaque issue possible. Mais une croyance ne sert à rien tant qu'on n'agit pas dessus -- et c'est là le fil conducteur de la série : passer d'une réponse unique à une distribution, puis d'une distribution à une décision. La théorie de la décision bayésienne, qui occupe toute la seconde moitié du parcours, est la charnière de ce mouvement, et le socle dont la théorie des jeux a besoin pour modéliser des agents rationnels.

**Deux écosystèmes, les mêmes modèles** -- La série repose sur une juxtaposition délibérée : un ensemble de modèles est étudié dans deux écosystèmes complémentaires qui couvrent, à eux deux, plusieurs familles d'algorithmes d'inférence. [Infer.NET](MyIA.AI.Notebooks/Probas/Infer/README.md) (Microsoft, C#) compile le modèle en graphe de facteurs et laisse choisir son moteur -- passage de messages (Expectation Propagation, Variational Message Passing) ou échantillonnage de Gibbs -- avec des cas où l’on dispose d’une solution exacte pour contrôler l’approximation, le tout rapide et dont la structure se visualise. [PyMC](MyIA.AI.Notebooks/Probas/PyMC/README.md) (Python) reprend le tronc commun avec le MCMC moderne à base de gradient (le sampler NUTS), adapté aux paramètres continus différentiables, au prix d'un diagnostic de convergence outillé par ArviZ (R-hat, taille d'échantillon effective, divergences, trace plots). L'enjeu n'est donc pas de trancher entre exact et approché, ni même entre déterministe et aléatoire -- chaque famille a sa place -- mais d'apprendre, en voyant un même modèle résolu de plusieurs façons, quel moteur convient à quelle structure. Les modèles viennent d'applications réelles : réseaux bayésiens pour le diagnostic médical et l'explaining away, Item Response Theory (le moteur des tests adaptatifs comme le GMAT), TrueSkill (le classement bayésien des joueurs sur Xbox Live), LDA pour la découverte de thèmes, modèles de Markov cachés pour les régimes, agrégation de foules d'annotateurs bruités, recommandation assortie d'une barre d'incertitude.

**Quand la question change, le modèle doit parfois changer lui aussi.** Les [fondations](MyIA.AI.Notebooks/Probas/Fondations/README.md) expliquent comment tirer dans une distribution et mesurer la précision de l’estimation. Les [marches aléatoires](MyIA.AI.Notebooks/Probas/Applications/README.md) offrent un cas où une moyenne calculée sur les seules trajectoires terminées laisse de côté les attentes les plus longues. [Causalité](MyIA.AI.Notebooks/Probas/Causalite/README.md) traite une autre sélection. Si un traitement est proposé d’abord aux personnes les plus exposées, leurs résultats dépendent aussi du risque qui a motivé la prescription. La série va du graphe des dépendances aux quasi-expériences et à la définition de l’essai qu’on aurait aimé conduire.

**[Théorie de la décision](MyIA.AI.Notebooks/Probas/DecisionTheory/README.md)** -- Le parcours de décision porte l'arc décision en miroir dans [DecInfer](MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/README.md) et [PyMC](MyIA.AI.Notebooks/Probas/DecisionTheory/DecPyMC/README.md), prolongé par le lake Lean 4 [`decision_theory_lean`](MyIA.AI.Notebooks/Probas/DecisionTheory/decision_theory_lean/) et par deux notebooks-ponts de causalité : [do-calculus](MyIA.AI.Notebooks/Probas/Causalite/Causalite-01-Calcul-Do-Python.ipynb) quand l'intervention est identifiable, méthodes quasi-expérimentales quand `do()` est impossible. Le versant actuariel traite crédibilité, prime pure et chargement, ruine de Lundberg, valeur de l'information en souscription et fréquence-sévérité hiérarchique. Un banc cross-engine soumet en outre le même contrat JSON à Infer.NET et PyMC, pour comparer des décisions plutôt que juxtaposer des syntaxes. Le lake prouve dans `Discount.lean` les identités d'escompte qui fondent l'indice de Gittins ; la frontière restante du théorème d'optimalité est documentée plutôt que masquée. Il mécanise aussi la cohérence tarifaire : un barème non additif expose un Dutch Book exploitable.

**De l'inférence à la décision -- la théorie de l'utilité** -- À quoi bon une distribution si elle ne dicte aucune action ? La seconde moitié de la série franchit ce pas, et c'est son cœur. On part des axiomes de Von Neumann-Morgenstern qui fondent l'utilité espérée comme critère rationnel, on modélise l'aversion au risque (utilités CARA et CRRA, paradoxe de Saint-Petersbourg), on décide sur plusieurs critères à la fois (utilité multi-attributs, MAUT), on branche la décision sur l'inférence par les diagrammes d'influence, on chiffre la valeur d'une information avant de payer pour l'acquérir (EVPI, EVSI -- quand un test complémentaire est-il rentable ?), on se protège contre l'incertitude radicale (Minimax Regret), et l'on débouche sur la décision *séquentielle* : processus de décision markoviens, bandits, POMDP. Ce dernier maillon est une double passerelle -- vers le reinforcement learning d'un côté, et de l'autre vers la théorie des jeux, qui suppose précisément des agents maximisant leur utilité espérée. C'est pourquoi cette série précède GameTheory : l'utilité en est le prérequis.

**Jusqu'à la preuve formelle -- l'indice de Gittins en Lean** -- Le problème du bandit -- explorer pour apprendre, ou exploiter ce qu'on croit savoir ? -- admet une solution remarquable : l'indice de Gittins, qui ramène un problème séquentiel intimidant à un simple classement de bras. La série ne se contente pas de l'implémenter ; un volet en Lean 4 (avec Mathlib) cherche à le *prouver*. Les identités d'escompte géométrique qui fondent le calcul d'une valeur actualisée -- la somme escomptée d'une récompense constante -- y sont démontrées rigoureusement, vérifiées ligne à ligne par le noyau. Le théorème d'optimalité de Gittins lui-même, en revanche, est *énoncé* mais laissé à la frontière : sa preuve complète exigerait une formalisation des MDP et de l'équation de Bellman qui manque encore à Mathlib, et le notebook le documente comme tel. Cette distinction entre ce qui est prouvé et ce qui ne l'est pas encore est l'enseignement -- elle relie Probas à la série Lean de SymbolicAI, où le noyau a toujours le dernier mot. Le même mouvement ancre le début du parcours : les axiomes de Von Neumann-Morgenstern et leur théorème de représentation par l'utilité espérée sont eux aussi portés en Lean 4 (`decision_theory_lean`), et l'arc décision se clôt sur le Thompson Sampling -- la réponse bayésienne moderne au même dilemme exploration-exploitation, doublée comme le reste en Infer.NET et PyMC.

Probas est un carrefour discret du dépôt. Sa théorie de la décision est le socle de **GameTheory** (jeux bayésiens, agents à utilité espérée) et la passerelle vers **RL** (ses MDP et ses bandits y deviennent apprentissage par renforcement) ; son inférence bayésienne nourrit le TP de régression de **ML** et la gestion du risque de **QuantConnect** (où un modèle de Markov caché génère des signaux de trading) ; ses fondements probabilistes sous-tendent le phi de l'**IIT** et le raisonnement incertain des ontologies de **SemanticWeb** ; et son pont vers Lean prolonge le fil de vérification formelle de **SymbolicAI**. Partout la même exigence : ne pas confondre une croyance avec une certitude, ni une prédiction avec une décision.

**De l’assurance à la théorie des jeux.** [L’actuariat](MyIA.AI.Notebooks/Probas/DecisionTheory/Actuariat/README.md) explique pourquoi un renseignement peut améliorer l’estimation d’un risque sans changer la décision de souscrire. Dans [Du marché au bilan](MyIA.AI.Notebooks/GameTheory/GameTheory-17-MultiAgent-RL/GameTheory-17f-Market-to-Balance-Sheet-Python.ipynb), les assurés peuvent ensuite réagir au prix proposé. Le coût moyen que l’on cherchait à estimer dépend alors de la population que ce prix attire.

C# (Infer.NET), Python (PyMC, Pyro) et Lean 4 | [README détaillé](MyIA.AI.Notebooks/Probas/README.md)

### GameTheory -- Théorie des jeux

Comment des agents rationnels interagissent-ils quand le résultat de chacun dépend des choix de tous les autres ? Enchère, négociation, élection, partie de poker, guerre commerciale : partout des décideurs anticipent les décisions d'autrui avant d'arrêter les leurs. La théorie des jeux est le langage mathématique de cette interdépendance, et elle suppose d'emblée des agents qui maximisent une utilité espérée -- c'est pourquoi elle vient ici juste après Probas, dont la théorie de la décision lui sert de socle. Le fil conducteur de la série n'est pas un thème mais une *méthode* : tout résultat y est abordé deux fois, simulé en Python pour le *voir* à l'œuvre, puis prouvé en Lean 4 pour le *certifier*. Le notebook Python montre qu'un équilibre est plausible ; le notebook Lean montre qu'il est inévitable.

**Des jeux statiques aux frontières -- une montée en stratégie** -- Le fil principal suit la maturation historique de la discipline. On part des jeux statiques, du minimax, de Nash et du tournoi d'Axelrod ; le processus de Moran ajoute ensuite la fixation stochastique dans une population finie. Le temps et l'incertitude introduisent formes extensives, jeux combinatoires, induction, réputation et jeux bayésiens. L'information asymétrique devient un arc propre -- citrons d'Akerlof, signal de Spence, screening de Rothschild-Stiglitz et équilibres Wilson-Miyazaki -- avant les frontières contemporaines : CFR au poker, Stackelberg, coopération, mécanismes VCG et apprentissage multi-agent.

Une strate plus récente étend le vocabulaire stratégique lui-même, dans la sous-série [Metajeux](MyIA.AI.Notebooks/GameTheory/Metajeux/README.md) : les **jeux ouverts et les lentilles** rendent les jeux composables ; la dette d'abstraction et les méta-actions tarifées font de la transformation des règles une décision ; les chemins de swaps, chambres et murs explorent la géométrie ordinale des jeux 2×2 ; Poincaré-Bendixson étudie leurs ensembles limites. Les applications rejoignent les marchés réels par l'échange de reins, les jeux de sécurité Stackelberg, l'affectation de Kuhn-Munkres et le design automatisé de mécanismes. Deux sous-séries dédiées portent les prolongements : [Dynamics](MyIA.AI.Notebooks/GameTheory/Dynamics/README.md) -- coopération, programmes et institutions, des jeux répétés et du théorème de Folk jusqu'aux agents bornés, aux institutions transparentes et au joueur LLM dans les jeux répétés -- et [Coalitions](MyIA.AI.Notebooks/GameTheory/Coalitions/README.md) -- pouvoir, assistance et affectation, des indices de pouvoir coalitionnel calculés par SMT à l'échange de reins, en passant par l'assistance humain-agent et un certificat primal-dual prouvé en Lean.

**Simuler, puis prouver -- la dualité Python/Lean** -- Les grands résultats ne sont pas seulement illustrés : les lakes Lean 4 en rejouent les certificats. Points fixes pour Nash, PGame pour les jeux combinatoires, axiomes de Shapley, condition de Bondareva-Shapley par la route de Farkas et treillis des mariages stables de Knuth forment le socle. Les companions plus récents certifient le seuil du marché des citrons, l'optimalité de Kuhn-Munkres par dualité à gap nul, l'enchère de Vickrey et le grim-trigger. La direction difficile du théorème Folk escompté reste explicitement à la frontière : le dépôt distingue ce qui est vérifié par le noyau de ce qui demeure un programme de preuve.

**L'agrégation des préférences -- choix social et impossibilités** -- Une sous-série dédiée, [SocialChoice](MyIA.AI.Notebooks/GameTheory/SocialChoice/README.md), prolonge le bloc sur l'agrégation collective et l'éclaire sous trois angles à la fois. Le théorème d'impossibilité d'Arrow y apparaît contre-intuitif quand on le simule, inévitable quand on le prouve en Lean, et franchement insatisfiable quand on l'encode en problème SAT résolu par Z3 -- trois façons de saisir un même résultat. S'y ajoutent le paradoxe libéral de Sen, les méthodes de vote classiques (Condorcet, Borda, Copeland) et le modèle spatial de Downs. C'est le pont le plus direct vers la gouvernance on-chain étudiée dans SmartContracts, où un vote de DAO n'est qu'une règle d'agrégation soumise aux mêmes impossibilités.

**Du choix collectif à l’affectation individuelle.** Réunir des préférences dans un ordre, former un comité et attribuer des places conduisent à des règles différentes. [L’acceptation différée avec quotas](MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-13-Acceptation-Differee-Quotas-Parcoursup-Python.ipynb) s’appuie sur des agrégats de Parcoursup et simule les préférences individuelles. On peut alors chercher une paire qui souhaiterait quitter l’affectation proposée et, séparément, une déclaration qui avantagerait un participant. Les [dynamiques de coopération](MyIA.AI.Notebooks/GameTheory/Dynamics/README.md) déplacent la question dans le temps. Une institution peut changer les incitations lors d’une rencontre ou la fréquence avec laquelle certaines stratégies sont rencontrées.

**Prolonger le capstone 17 -- apprentissage multi-agent et information asymétrique** -- La sous-série [GameTheory-17-MultiAgent-RL](MyIA.AI.Notebooks/GameTheory/GameTheory-17-MultiAgent-RL/README.md) reprend le capstone d'apprentissage multi-agent sur deux arcs. Le premier approfondit l'information asymétrique : les modèles fondateurs (marché des citrons d'Akerlof, signal coûteux de Spence, screening de Rothschild-Stiglitz, équilibres de Wilson-Miyazaki), leurs certificats exécutés dans les carnets Lean 4, la persuasion bayésienne dont la concavification est évaluée par deux méthodes indépendantes qui doivent s'accorder, puis l'équilibre de marché lu comme un bilan d'espérances. Le second porte le self-play tabulaire du dilemme du prisonnier sur PettingZoo, où l'organe multi-agent de la série RL rejoint la théorie des jeux.

**Exposer un jeu résolu comme service** -- Le dossier [gateway](MyIA.AI.Notebooks/GameTheory/gateway/README.md) n'ajoute rien au carnet de CFR : il en expose le moteur derrière un microservice REST de Jupyter Kernel Gateway (`POST /gametheory/cfr`) qui résout Kuhn, Leduc et pierre-papier-ciseaux pour un nombre borné d'itérations, renvoie l'exploitabilité, `nash_conv` et la stratégie moyenne par état d'information, et répond `invalid` plutôt que de lever une exception sur une entrée hors contrat.

Au-delà du tableau noir, ces résultats structurent l'économie numérique : les enchères VCG fondent la publicité en ligne, à l'échelle de milliards de transactions par jour, l'algorithme de Gale-Shapley affecte étudiants aux écoles et internes aux hôpitaux -- un mécanisme couronné par le prix Nobel d'économie 2012 -- et la Counterfactual Regret Minimization a permis aux machines de battre les meilleurs joueurs de poker. GameTheory est ainsi un carrefour : elle prolonge la théorie de la décision de **Probas** vers l'interaction stratégique, alimente le **RL** par son volet multi-agent, irrigue **SmartContracts** par le vote vérifiable et la gouvernance, et partage avec **SymbolicAI** l'exigence de la preuve vérifiée par la machine.

**Lire un équilibre dans les sorties.** Au [poker de Kuhn](MyIA.AI.Notebooks/GameTheory/GameTheory-13-ImperfectInfo-CFR-Python.ipynb), plusieurs stratégies d’équilibre donnent la même valeur au jeu. Une estimation sur la dernière itération peut s’écarter de la valeur théorique. Les éditions [C#](MyIA.AI.Notebooks/GameTheory/GameTheory-13-ImperfectInfo-CFR-CSharp.ipynb) et [Rust](MyIA.AI.Notebooks/GameTheory/GameTheory-13-ImperfectInfo-CFR-Rust.ipynb) permettent de reprendre le calcul. Avant de rapprocher deux résultats, identifiez le joueur, la stratégie évaluée et la manière dont on moyenne les gains.

Python (Nashpy, OpenSpiel, Z3), C# et Lean 4 | [README détaillé](MyIA.AI.Notebooks/GameTheory/README.md)

### ML -- Machine Learning

Comment passe-t-on d'un tableur rempli de données à un modèle qui prédit, recommande ou anticipe ? Et ce savoir-faire change-t-il selon qu'on code en C# ou en Python ? La série répond par la négative : les concepts du Machine Learning -- features, entraînement, évaluation, généralisation -- sont **invariants**, seuls les outils et le degré d'automatisation diffèrent. Le fil conducteur est justement ce déplacement : *qui* tient le pipeline ? Vous à la main, puis l'AutoML, puis un agent LLM autonome -- la constante étant, à chaque étage, une évaluation qui distingue un modèle qui marche d'un modèle qu'on comprend.

**[ML.NET](MyIA.AI.Notebooks/ML/ML.Net/README.md) -- le Machine Learning sans quitter l'écosystème .NET** -- Le premier volet construit le pipeline complet en C# : `MLContext`, `IDataView`, feature engineering, entraînement, AutoML, validation croisée et explication par importance de permutation, puis prévision SSA, interopérabilité ONNX et recommandation. Chaque étape a son jumeau scikit-learn : la parité rend visibles les invariants du pipeline jusque dans le non-supervisé, avec clustering RFM et détection d'anomalies. Le capstone marie ML.NET à la régression bayésienne d'Infer.NET pour prédire une valeur et sa plage de confiance -- pont direct vers Probas.

**[Data Science avec agents](MyIA.AI.Notebooks/ML/DataScienceWithAgents/README.md) (Python)** -- Entre les fondations et les agents, deux cursus ont grandi. Le cours canonique couvre régressions, ensembles, biais-variance et PAC, puis l'évaluation responsable : calibration des probabilités, équité par sous-groupe, données déséquilibrées et analyse d'erreurs. Le lake [`learning_theory_lean`](MyIA.AI.Notebooks/ML/learning_theory_lean/) certifie la convergence de Novikoff et la complexité d'échantillon PAC. Le parcours deep learning ouvre ensuite la boîte noire couche par couche : rétropropagation écrite à la main et vérifiée par différence finie, optimiseurs, régularisation, attention, transformer, modèles génératifs et distillation, chaque mécanisme étant construit *from scratch* avant son équivalent PyTorch.

Le dernier volet change enfin qui tient le pipeline : au lieu d'écrire seul le code d'analyse, on orchestre des agents LLM qui le produisent et l'exécutent. LangChain construit l'agent outillé ; Google ADK monte vers les boucles planner-coder, DS-STAR, MLE-STAR et le déploiement BigQuery/BQML. Le support multi-provider -- Gemini, OpenAI ou vLLM local -- permet surtout d'étudier quand un agent accélère réellement l'analyse et comment le juger contre le référent manuel construit auparavant.

**Apprendre une règle ou une conduite.** Deux parcours prolongent maintenant le travail sur les données. [L’apprentissage symbolique](MyIA.AI.Notebooks/ML/ApprentissageSymbolique/README.md), auparavant présenté avec les outils de logique, donne à l’élève des exemples et des connaissances de départ. Quelle relation doit-il ajouter pour expliquer les exemples ? [L’apprentissage par renforcement](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/README.md), autrefois rangé à part, met l’élève devant un environnement qui réagit à ses choix. Quelle action mérite d’être renforcée si le résultat n’arrive que beaucoup plus tard ? Dans les deux cas, on étudie ce que le système peut apprendre de l’information qu’on lui donne. C’est la raison de leur place commune dans ML.

La recommandation d’articles rend le passage visible. Les premières méthodes apprennent à rapprocher utilisateurs et produits. Dans les [recommandeurs génératifs](MyIA.AI.Notebooks/ML/ML.Net/ML-07b-SemanticIDs-Recommandation-Python.ipynb), le programme produit progressivement l’identifiant d’un article. Si l’on veut ensuite savoir comment les propositions modifient les goûts ou les occasions d’achat, il faut modéliser ce qui se passe après la recommandation. Les données de consultation seules n’indiquent pas ce que l’utilisateur aurait choisi parmi les articles qu’on ne lui a jamais montrés.

Cette série irrigue le reste du dépôt par sa démarche d'évaluation : on la retrouve dans QuantConnect (modèles prédictifs de trading), RL (mêmes gradients, mêmes réseaux, même méfiance du surapprentissage) et Probas (l'inférence bayésienne du TP) ; son réglage d'hyperparamètres rejoint les métaheuristiques de Search ; et ses agents LLM reposent sur les modèles couverts par GenAI -- où les modèles ONNX de ML.NET servent justement à déployer BERT et Whisper.

**Mesurer l’effet d’une décision de conception.** En [vision par ordinateur](MyIA.AI.Notebooks/ML/DataScienceWithAgents/04-Vision/README.md), un détecteur sans ancres estime le centre de l’objet sur une grille. Avec la correction qui précise la position à l’intérieur de la cellule, la précision moyenne au seuil de recouvrement de 0,5 vaut 0,652 selon le protocole VOC 2007. Sans elle, le score tombe à 0,527 sur les mêmes images synthétiques. Le [carnet sur la perte focale](MyIA.AI.Notebooks/ML/DataScienceWithAgents/04-Vision/CV-04c-Detection-FocalLoss-From-Scratch-Python.ipynb) permet ensuite d’étudier une autre décision, le poids donné aux exemples que le modèle reconnaît déjà facilement.

C#, Python, Rust et Lean 4 | [README détaillé](MyIA.AI.Notebooks/ML/README.md)

### NLP -- Du mot aux modèles du langage

Comment transformer un texte en objets que l'on peut analyser, comparer ou classer ? La série part des mots, des étiquettes grammaticales et des dépendances, puis construit les modèles probabilistes de séquences, les représentations vectorielles et les classifieurs -- le socle classique sur lequel les modèles de langage modernes se lisent encore. C'est une **série plate**, à numéros nus : un seul arc, du mot aux modèles du langage, avec spaCy et les dépendances, les n-grammes et la perplexité, les CRF et Viterbi, les grammaires PCFG et CYK, les HMM, la recherche d'information TF-IDF et BM25, les vecteurs de mots par cooccurrences-PPMI-SVD, word2vec, les sous-mots de FastText, puis la classification par Naive Bayes et régression logistique softmax. Presque tous les paliers existent en jumeau C#, et tout tourne sur CPU, sans clé d'API.

Les petits corpus y sont un choix délibéré : ils permettent de suivre les calculs et d'examiner les erreurs au niveau d'une phrase ou d'une prédiction, puis de comparer l'implémentation pédagogique à son témoin de bibliothèque -- NLTK, hmmlearn, CRFsuite, scikit-learn -- en posant la question qui traverse la série : deux modèles d'accord mesurent-ils la même chose ? Le [support de cours TAL](slides/09-traitement-automatique-langues/slides.md) situe ces fondations dans le passage aux LLM, et la série se prolonge naturellement dans [GenAI/Texte](MyIA.AI.Notebooks/GenAI/Texte/README.md) : tokenisation, recherche sémantique et évaluation des textes générés.

**[La passerelle NLP](MyIA.AI.Notebooks/NLP/gateway/README.md) — comparer deux calculs sur les mêmes observations.** Le carnet de service déclare la route `POST /nlp/viterbi`. Viterbi retient le meilleur chemin d’états cachés. L’algorithme de l’avant additionne les poids de tous les chemins et fournit donc un score au moins aussi élevé. Le module Python calcule en logarithmes avec un plancher pour les symboles inconnus. Les poids d’émission de l’exemple météo ne sont pas normalisés. Le guide propose aussi un modèle normalisé pour interpréter les scores comme des probabilités. Les erreurs de validation traitées donnent `invalid`. Un entier trop grand dans la distribution initiale peut encore provoquer un dépassement de capacité.

Python et C# | [README détaillé](MyIA.AI.Notebooks/NLP/README.md)

### GenAI -- IA générative

Comment générer une image à partir d'une phrase, faire parler une machine, composer un fond musical, animer une vidéo, ou brancher un LLM sur ses propres outils ? L'une des plus vastes séries du dépôt explore l'IA générative dans toutes ses modalités. Son fil conducteur n'est pas l'accumulation d'APIs : c'est apprendre à **choisir** entre un modèle cloud (gpt-image-1, GPT-5, Whisper) et un modèle open-source auto-hébergé (FLUX, Stable Diffusion, Qwen, MusicGen) selon le coût, le contrôle, le débit et la sensibilité des données, puis à **combiner** ces briques dans des pipelines qui tiennent en production. Tout commence par [`00-GenAI-Environment`](MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/README.md), le passage obligé qui configure clés API, services Docker et validation.

Chaque modalité (Image, Audio, Video) suit la même montée en quatre niveaux -- Foundation (premiers appels d'API), Advanced (modèles locaux sur GPU, édition fine), Orchestration (workflows multi-modèles) et Applications (cas d'usage concrets) -- et chacune se structure autour d'un fil rouge concret à construire de bout en bout.

**[Image](MyIA.AI.Notebooks/GenAI/Image/README.md)** -- De gpt-image-1 et GPT-5 en cloud jusqu'aux modèles auto-hébergés (FLUX, Stable Diffusion 3.5, Qwen Image Edit, Z-Image/Lumina) orchestrés via ComfyUI. On y apprend à éditer plutôt que régénérer (inpainting, ControlNet), à composer des graphes de nœuds reproductibles, et à gérer la VRAM (quantizations INT4/FP8). Fil rouge : un générateur de visuels pédagogiques.

**[Audio](MyIA.AI.Notebooks/GenAI/Audio/README.md)** -- La chaîne vocale complète : transcription (Whisper), synthèse (OpenAI TTS, Kokoro, Chatterbox), clonage de voix (XTTS), génération musicale (MusicGen, YuE, ACE-Step), séparation de sources (Demucs) et TTS expressif à tags prosodiques. Fil rouge : un podcast entièrement généré, voix clonée et fond musical compris.

**[Video](MyIA.AI.Notebooks/GenAI/Video/README.md)** -- La modalité la plus exigeante : compréhension de séquences (GPT-5, Qwen-VL), génération de mouvement (HunyuanVideo, LTX-Video puis LTX-2 pour l'audiovisuel joint, Wan, Stable Video Diffusion), super-résolution par Real-ESRGAN et interpolation linéaire (RIFE en comparaison). Fil rouge : transformer un script texte en vidéo pédagogique animée.

**[3D](MyIA.AI.Notebooks/GenAI/3D/README.md) -- du rendu neuronal à la génération de voxels** -- La série reconstruit **NeRF depuis zéro** -- chaque équation du papier devient du code auditable -- puis mesure les cinq limitations structurelles qui ont motivé le champ suivant, avant de construire le remplaçant : les gaussiennes splatting entraînées sur le moteur CUDA réel `gsplat` (les seuls carnets de la série à requérir un GPU) et leurs leviers d'entraînement. Les derniers plis retournent la question : après avoir appris à *rendre* une scène, comment en *générer* une -- par flow matching de voxels -- et que gagne ou perd le paradigme opposé du rendu **analytique** par spineurs et twisteurs de Penrose, mesuré contre le champ appris à matériel constant.

**[Texte](MyIA.AI.Notebooks/GenAI/Texte/README.md)** -- Le socle de tout le reste : prompt engineering, sorties structurées, function calling, RAG, code interpreter, modèles de raisonnement et déploiement local. L'arc agentique ajoute orchestration, mémoire persistante, Tree-of-Thoughts et scaling du calcul à l'inférence. Autour de ce socle, les garde-fous sont devenus un parcours à part entière : red-team de prompts, mécanique d'inférence, stratégies de long contexte, évaluation systématique des textes et des agents, plus une veine d'inférence .NET avec LLamaSharp et TensorSharp.

**[Semantic Kernel](MyIA.AI.Notebooks/GenAI/SemanticKernel/README.md)** -- Le SDK d'orchestration agentique de Microsoft, en Python et en C#/.NET Interactive : plugins, agents, filtres, vector stores, Process Framework, multimodalité et MCP. Démonstrateur phare : un NotebookMaker à trois agents (Admin, Coder, Reviewer) qui génère lui-même des notebooks pédagogiques.

**[FineTuning](MyIA.AI.Notebooks/GenAI/FineTuning/README.md) -- adapter sans tout ré-entraîner** -- La boîte à outils pratique de la spécialisation : LoRA et QLoRA pour n'entraîner qu'une poignée de paramètres, SFT pour apprendre un format de réponse, DPO pour aligner sur des préférences et *model merging* pour combiner plusieurs spécialisations. Le parcours va désormais jusqu'au LoRA vision-langage et reste orienté vers une question concrète : qu'est-ce qui tient réellement sur le GPU disponible ?

**[PostTraining](MyIA.AI.Notebooks/GenAI/PostTraining/README.md) -- la chaîne complète, du SFT au RL à récompense vérifiable** -- C'est ici que se fabrique concrètement un assistant, et c'est l'une des séries les plus denses du dépôt. Elle remonte toute la chaîne -- SFT, puis RLHF, puis DPO, puis GRPO, puis RLVR -- en expliquant à chaque étape *la formule du loss avant le code*, parce que le point pédagogique n'est pas qu'un `trainer.train()` converge, mais qu'on sache pourquoi DPO se passe d'un reward model et pourquoi GRPO se passe d'un critique. Trois notebooks réimplémentent la famille « sans critique » **depuis zéro** sur un environnement jouet CPU -- GRPO, RLOO et GAE côte à côte, où l'on voit l'arbitrage biais-variance à l'œuvre et où le « collapse » observé à un pas se révèle une propriété du banc d'essai plutôt que de l'algorithme, une fois le crédit rendu véritablement différé. Les corrections DAPO et Dr.GRPO montrent ensuite comment l'objectif GRPO originel se répare quand sa normalisation introduit ses propres biais. Deux autres sortent du jouet et entraînent un **vrai modèle** (Qwen3.5-0.8B en QLoRA 4-bit, sur un GPU de 8 Go) contre des récompenses *vérifiées par un solveur* -- Z3 sur des contraintes arithmétiques, SymPy et un N-reines -- avec un détecteur de *reward hacking* branché en ligne pendant l'entraînement, et une validation multi-seed. La discipline d'évaluation du dépôt s'y applique à la lettre : un gain se déclare sur plusieurs graines ou ne se déclare pas.

**[Plateformes conversationnelles](MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/README.md) -- quand la GenAI devient un produit que quelqu'un utilise** -- Un modèle qui répond n'est pas encore un service : il lui faut une interface, des comptes, une mémoire, des outils et une responsabilité d'exploitation. La sous-série est nommée par sa **fonction** plutôt que par un produit, car elle compare deux terrains complémentaires et fait de leur choix une décision d'architecture.

*Open WebUI*, d'abord : la plateforme auto-hébergée, avec un tour guidé fonctionnalité par fonctionnalité, puis une série d'**assurance qualité automatisée** avec Playwright -- authentification, streaming de réponses, RAG, outils MCP, multi-tenant et intégration continue. *AI-Engine*, ensuite : l'extension GenAI d'un site **WordPress** existant, terrain radicalement différent où l'IA doit s'insérer dans un CMS déjà en production, avec son contenu, ses formulaires et ses visiteurs. Les notebooks explorent la plateforme **par son API** contre une **instance jetable** de WordPress, montée puis détruite : ils restent reproductibles sans risquer un site réel. Le parcours couvre le socle, la présentation, les chatbots, les formulaires, les visiteurs anonymes, les environnements multi-fournisseurs et l'exposition d'un serveur MCP. Il aborde ainsi les questions propres au déploiement : ingérer un corpus long en RAG, **séparer les espaces vectoriels** de recette et de production, mesurer la dérive d'un copilot, tester un formulaire conditionnel et vérifier un rendu. Le MCP est traité dans les deux sens -- consommer un serveur d'outils et exposer WordPress lui-même comme serveur -- avant une comparaison centrée non sur « la meilleure plateforme », mais sur le terrain auquel chacune convient.

Côté **mémoire des agents**, la sous-série [RAG et Mémoire Sémantique](MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/README.md) est devenue un cursus complet : retrieval avancé, embeddings et tokenisation reconstruits depuis zéro, stockage vectoriel, puis Kernel Memory en processus, en Python, en recherche hybride et multimodale. Qdrant en est le backend opérationnel pour ancrer les agents de codage dans l'historique des conversations et le code des dépôts.

**[Aspire](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/README.md) -- la pile IA inattendue : C#/.NET** -- Une sous-série à contre-courant : décrire modèles, bases vectorielles, services, secrets, santé et télémétrie dans un **AppHost** compilé et typé plutôt que dans un assemblage de Compose et de scripts. Partie de l'orchestration GPU et multi-machines, elle couvre désormais observabilité OpenTelemetry, streaming d'agents par Channels, tests d'intégration avec conteneurs éphémères, garde-fous Roslyn exécutés dans le build et flotte sémantique multi-connecteurs. Quatre autres axes .NET vivent dans le hub dédié [Integrations-DotNet](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/) : [EF Core](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/01-EFCore-Requetes-Compilees.ipynb) fait du compilateur un garde-fou jusque dans les requêtes, le [SDK GitHub Copilot](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/CopilotSDK/) pilote depuis C# un agent en streaming avec des endpoints typés, [Orleans](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Orleans/README.md) apporte des grains acteurs stateful pour les workloads IA et [Scrutor](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Scrutor/README.md) découvre des endpoints de minimal API par convention.

**Développer et tester une application en C#.** Les [intégrations .NET](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/README.md) suivent les événements produits par CopilotSDK, les traces d’Aspire et la persistance de l’état avec Orleans. On peut commencer par retrouver avec Scrutor la classe qui répond à une requête locale ou par examiner dans CSharpRepl ce qu’une session conserve. Dans [Open WebUI](MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/README.md), les comptes, les rôles et les documents ajoutent une question à l’évaluation du texte produit. Le destinataire d’une conversation partagée peut-il ouvrir la source citée ? Le [tour guidé](MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/00-Tour-Plateforme/README.md) permet d’observer le comportement attendu avant d’en faire un [test de bout en bout](MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/README.md).

**[Vibe-Coding](MyIA.AI.Notebooks/GenAI/Vibe-Coding/README.md)** -- Le développement assisté par agents IA : ateliers progressifs sur Claude Code et Roo Code, compétences, sous-agents, MCP et hooks, complétés par les agents conteneurisés Claw-Systems et le proxy multi-provider Claudish. La question directrice est celle qui suit naturellement l'écriture assistée : *si un agent produit le code, qui le relit et quelles garanties restent indépendantes de lui ?* L'analyseur Roslyn **MyIA.AgentSafetyAnalyzer** compile ces garde-fous dans le build : règles de sécurité, correction automatique des secrets codés en dur, registre de suppressions et tests. Il est distinct d'**AgentGuard.Analyzers**, le volet Roslyn de la sous-série Aspire. Un second chantier branche un REPL C# sur un processus .NET vivant pour l'observer et le corriger sans l'arrêter.

**Projets étudiants de bout en bout** -- La sous-série [GenAI/CaseStudies](MyIA.AI.Notebooks/GenAI/CaseStudies/README.md) réunit quatre projets complets, adaptés de réalisations étudiantes : duel verbal multi-agent avec génération d'images, générateur de recettes orchestré par agents, chatbot médical multi-agent avec plugins, et jeu interactif inspiré de Fort Boyard. Quatre systèmes complets — où placer la logique métier, comment empêcher deux agents de tourner en rond, quand arrêter une conversation — ce qu'aucun tutoriel ciblé ne montre.

**Le passage du prototype au service.** Un assistant documentaire s’appuie sur un corpus, une méthode de recherche et un modèle de rédaction. Si la réponse cite une version périmée d’un règlement, ouvrez la liste des passages transmis au modèle. Si la bonne page y figure, examinez la consigne et la réponse. Si le lien cité est inaccessible à l’élève, reprenez le [parcours des plateformes](MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/README.md) avec le compte qui doit l’ouvrir. Le [guide des intégrations .NET](MyIA.AI.Notebooks/GenAI/Integrations-DotNet/README.md) apprend à suivre le même échange entre processus et à distinguer le démarrage du service, l’arrivée du premier fragment et l’achèvement d’une tâche.

**Ce que l’on peut attribuer à l’entraînement.** Deux modèles de taille différente ont aussi pu recevoir des volumes d’exemples différents. Dans [le plan croisé du post-entraînement](MyIA.AI.Notebooks/GenAI/PostTraining/PT-23-Factoriel-Encodeur-Volume-Python.ipynb), on fait varier les deux facteurs séparément. L’effet du volume apparaît pour les deux encodeurs étudiés. Le critère conjoint laisse l’effet propre de la taille indécis. C’est un exemple de l’intérêt d’une comparaison construite pour répondre à une question précise, même quand les ressources ne permettent que quelques entraînements.

Tout converge dans un fil rouge transverse : le **Texte** structure un script, l'**Image** l'illustre, l'**Audio** le narre, la **Vidéo** l'assemble, et **Semantic Kernel** orchestre l'ensemble en agents autonomes -- c'est ce parcours d'intégration qui distingue une démonstration d'un produit déployable.

Python, C# et quelques expériences en Rust | [README détaillé](MyIA.AI.Notebooks/GenAI/README.md)

**[FallacyDetection](MyIA.AI.Notebooks/GenAI/FallacyDetection/README.md) -- reconnaître un sophisme, et savoir pourquoi le modèle l'a reconnu** -- Une série jeune, et volontairement exposée : elle prend un problème que le reste du dépôt aborde par le formalisme -- la détection de sophismes -- et l'attaque cette fois par le modèle de langage, en s'imposant de rendre compte de sa décision. La question directrice n'est pas « le modèle classe-t-il bien ? » mais **« qu'a-t-il appris au juste ? »** : distinguer ce qu'un *fine-tuning* mémorise (le motif de raisonnement « du général au particulier ») de ce qu'un *post-training* sait réemployer sur des cas inédits. Le verdict est arbitré par des autoencodeurs parcimonieux entraînés sur le modèle lui-même -- ce qui fait de cette série le prolongement appliqué de la strate 6 du banc **ICT**, et son critère de succès déclaré : sans SAE disponibles sur au moins trois tailles de modèle, le pivot interprétabilité n'est pas tenu, et l'EPIC l'écrit noir sur blanc plutôt que de reformuler le succès après coup. La vraie difficulté est celle des **données**, et la série la traite en premier plutôt qu'en note de bas de page : un petit corpus d'amorçage, puis deux sources d'une autre échelle -- les corpus académiques annotés et surtout un corpus **synthétique** engendré par le produit cartésien des cartes **Argumentum** (167 scénarios de discours croisés avec 1 408 sophismes). Les deux notebooks en ligne publient un résultat négatif : le [paysage des jeux de données](MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-02-fallacy-datasets-landscape-Python.ipynb) confronte les corpus académiques disponibles en accès réel, l'[écart de couverture taxonomique](MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-03-taxonomy-coverage-gap-Python.ipynb) mesure ce qu'ils couvrent effectivement de la taxonomie Argumentum -- et la réponse est : une petite part, très inégalement répartie. Sous-série de GenAI ; le périmètre in-scope est documenté dans `docs/notebook-metadata/production-scope.md`.

**Trois sections plus jeunes complètent la série** -- [HumorDetection](MyIA.AI.Notebooks/GenAI/HumorDetection/README.md), série sœur de FallacyDetection, construit un corpus d'humour annoté par plusieurs annotateurs, avec une typologie par forme et un accord inter-annotateurs mesuré et committé ; [Security](MyIA.AI.Notebooks/GenAI/Security/README.md) distille l'oversight scalable, le contrôle par interprétabilité, la surface d'attaque des outils d'agents (injection par description, rug pull, collision de noms) et la red team au-delà de l'injection ; [activites](MyIA.AI.Notebooks/GenAI/activites/README.md) rassemble les activités de cours -- activités d'IA générale et TP GenAI d'équipe, chacune renvoyant à la série du dépôt qui enseigne la notion.

**`_research` -- les chantiers de mesure avant le carnet** -- Le dossier [`_research`](MyIA.AI.Notebooks/GenAI/_research/) ne porte pas de parcours d'élève : il conserve les artefacts de recherche dont les séries GenAI ont besoin pour trancher une question avant d'en faire un enseignement. On y lit le pilote qui qualifie le tokenizer natif C# de Microsoft.ML.Tokenizers face au tokenizer Qwen réel chargé par PythonNet, mesure la parité des ids terme à terme et montre que le découpage pré-BPE, le mapping byte-level, la normalisation NFC et les tokens ajoutés décident du résultat ; la validation bout-en-bout des services quantifiés après migration, avec latence et VRAM relevées ; et l'inventaire des autoencodeurs parcimonieux Qwen qui sert de gate de faisabilité au banc ICT.

### QuantConnect -- Trading algorithmique

Peut-on appliquer l'IA aux marchés financiers -- et comment savoir si une stratégie *marche* vraiment, plutôt que d'avoir simplement eu de la chance sur un historique ? Le trading algorithmique génère aujourd'hui plus de la moitié des volumes échangés, et cette série apprend à construire, backtester et déployer ses propres stratégies sur le framework open-source **LEAN** de QuantConnect, utilisé par des milliers de quants professionnels. Son fil conducteur n'est pas la course au rendement : c'est la **discipline d'évaluation** qui sépare un edge réel d'un mirage de backtest -- validation hors échantillon, walk-forward, répétition multi-graine, coûts de transaction réels, tests de significativité. Le cours et les stratégies s'exécutent en backtest et paper trading sur le cloud QuantConnect (free tier), sans capital ; un laboratoire standalone permet en parallèle d'éprouver localement les idées sur des données publiques avant de les porter vers LEAN. Le livre de référence est *Hands-On AI Trading*, de Jared Broad, fondateur de QuantConnect.

**[Le cours](MyIA.AI.Notebooks/QuantConnect/Python/README.md) -- des fondations LEAN à l'IA de pointe** -- Le parcours pédagogique monte en huit phases et impose de maîtriser l'écosystème avant tout modèle : architecture LEAN et cycle de vie d'un algorithme, gestion des données, sélection d'univers, classes d'actifs (actions, options, futures, forex), types d'ordres et risk management, puis l'Algorithm Framework modulaire (Alpha, Portfolio Construction, Execution, Risk) qui rend les stratégies scalables. Vient seulement ensuite l'IA : données alternatives et analyse de sentiment, machine learning classique (Random Forest, XGBoost), deep learning pour séries temporelles (LSTM, Transformers, autoencodeurs), et enfin reinforcement learning, LLMs employés comme générateurs de signaux, détection de régime de marché et déploiement live. Selon le carnet, vous disposez d’un support à reprendre dans un projet LEAN, d’une expérience QuantBook sur le cloud ou d’une recherche autonome. Les exemples qui le permettent précisent comment rester dans les limites du compte gratuit.

**[Les stratégies](MyIA.AI.Notebooks/QuantConnect/projects/README.md) -- ce qui survit au backtest réaliste** -- Un large catalogue de stratégies prêtes à backtester accompagne le cours, du momentum multi-actifs et des facteurs Fama-French jusqu'aux options couvertes, au mean reversion et aux approches ML/DL/RL. Le catalogue permet de comprendre pourquoi un croisement de moyennes concluant sur une fenêtre courte peut échouer sur la suivante, ou une stratégie composite faire moins bien que ses composantes. Il indique selon les projets le code, la recherche locale (yfinance et pandas) et les métriques du cloud. Le résultat publié pour TrendFollowing dépend d’un ancien état cloud. Pour TrendWeather, reconstruire l’univers des actions disponibles à chaque date retire l’avantage statistiquement établi que l’on aurait pu prêter à la stratégie sur la foi du classement historique.

**[La recherche standalone](MyIA.AI.Notebooks/QuantConnect/research/README.md) -- l'idéation avant le cloud** -- Ce laboratoire regroupe des notebooks autonomes en yfinance, pandas et scikit-learn, exécutables localement sans compte QuantConnect : facteurs, allocation, volatilité réalisée, prototypes RL. Une idée y est réfutée ou affinée sur données publiques avant le backtest haute fidélité sur LEAN. Les verdicts négatifs y ont la même valeur que les succès, du test de Diebold-Mariano sur la fréquence d'échantillonnage aux leçons de reward shaping.

**[Le pipeline d'entraînement ML](MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/README.md) -- séparer l'edge du hasard** -- Un pipeline complet entraîne et évalue des modèles de forecasting financier : LSTM, Transformer, PatchTST, iTransformer, Mamba, réseaux de neurones sur graphes, Decision Transformer et mélanges d'experts, plus l'évaluation zero-shot de modèles foundation (Chronos-Bolt, Kronos) et une série systématique de modèles de volatilité (HAR, GARCH, HEAVY, Markov-switching). Suivant la tâche, la validation fait avancer la fenêtre de test, répète l’entraînement sur plusieurs graines, compare les erreurs par le test de Diebold-Mariano et déduit les coûts. Certaines expériences écartent les très grandes capitalisations technologiques pour tester leur influence. Les registres distinguent `BEATS`, `NO BEATS` et `INCONCLUSIVE`.

**Une révision qui change la leçon.** Le Decision Transformer apprend directement des actions, alors que PatchTST prévoit une série dont il faut tirer une position. Le premier semblait avoir l’avantage. Or le rendement restant à atteindre, fourni à l’agent pendant le test, avait été calculé avec des prix futurs. Dans la [réévaluation causale](MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/QCPipeline-07-L4-Decision-Transformer-Python.ipynb), l’agent ne dispose plus de cette information. Ni le modèle d’action ni le modèle de prévision ne franchit le seuil du protocole corrigé. Les comparer suppose donc de reconstituer ce qu’on savait à l’instant de chaque ordre.

**Fondations formelles du sizing** -- La sous-série [kelly_lean](MyIA.AI.Notebooks/QuantConnect/kelly_lean/README.md) prouve en Lean 4 avec Mathlib l'optimalité du critère de Kelly pour le *position sizing* — fraction risquée `f* = (b·p − q) / b` qui maximise la log-croissance asymptotique du capital sur un pari de Bernoulli. La preuve suppose une probabilité de gain connue et une fraction admissible. [L’étude du biais d’optimisme](MyIA.AI.Notebooks/QuantConnect/kelly_lean/Kelly-02-Companion-Optimist-Bias-Python.ipynb) examine la mise proposée lorsque cette probabilité a été estimée après sélection entre plusieurs essais.

**[Le cours partenaire](MyIA.AI.Notebooks/QuantConnect/partner-course-quant-trading/README.md) -- de l'exercice au déploiement** -- Un volet dédié, sponsorisé par Jared Broad (fondateur de QuantConnect) via le palier Trading Firm, propose une progression opérationnelle : des templates gradués (débutant : croisement EMA sur crypto ; intermédiaire : ranking momentum avec Algorithm Framework ; avancé : RandomForest sur BTC avec ré-entraînement mensuel), des exemples d'instructeur validés par des backtests réels, et des notebooks de recherche QuantBook qui matérialisent le workflow canonique du quant -- *idée, recherche, backtest, déploiement*. Certains exemples cloud reprennent des modèles du pipeline. Les revalidations ont conduit à retirer plusieurs conclusions favorables. Un résultat de recherche, un gabarit d’algorithme et une stratégie en exploitation ont des statuts distincts.

**[Les jumeaux C#](MyIA.AI.Notebooks/QuantConnect/CSharp/README.md) -- les mêmes carnets, portés en .NET** -- Chaque jumeau reprend le contrat de son homologue Python en **C# / .NET Interactive**, BCL pur et sans package externe ; le registre des parités porte son niveau de parité et ses écarts connus. Le jumeau de la valorisation des dérivés confronte sur un même call européen la forme fermée de Black-Scholes -- fonction normale implémentée depuis le bas --, l'arbre binomial CRR et la simulation Monte-Carlo : convergence oscillante de l'arbre selon la parité des pas, put américain et prime d'exercice anticipé, intervalle de confiance de la simulation, puis le cas asiatique où la forme fermée se tait. Celui de la validité du backtest montre pourquoi un Sharpe positif n'est jamais une preuve d'avantage : erreur-type du Sharpe mesurée par simulation, distribution du pur bruit, PSR et ses deux pièges de saisie, surapprentissage par balayage de paramètres, dérive d'une fenêtre ouverte, et le seuil de référence que le moteur LEAN applique réellement, lu dans sa source.

Cette série est le terrain où convergent les autres : les modèles prédictifs de **ML** s'y appliquent à des données de marché réelles, **RL** y prolonge ses mêmes gradients et sa même méfiance du surapprentissage, **Probas** y nourrit la gestion bayésienne du risque, **Search** y rejoint l'optimisation d'hyperparamètres, et **GenAI** y branche ses LLMs sur l'analyse de sentiment. Surtout, la discipline d'évaluation qu'elle exige -- préférer un "NO BEATS" vérifié à un "prometteur" sans preuve -- est exactement celle que réclame la série ML : ici, elle a le marché pour juge.

**Quand la date change le sens d’un score.** Pour [prédire la direction du marché](MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-19-ML-Supervised-Classification-Python.ipynb), une règle élémentaire consiste à prédire la classe majoritaire. Choisir cette classe sur la période d’entraînement donne une référence utilisable le jour du premier ordre. La choisir après avoir vu toute la période de test donne une référence rétrospective. Le [parcours de validation](MyIA.AI.Notebooks/QuantConnect/CSharp/QC-12b-Validite-Backtests-CSharp.ipynb) prolonge la comparaison jusqu’aux performances du portefeuille.

Python, C# et Lean 4 | [README détaillé](MyIA.AI.Notebooks/QuantConnect/README.md) | [Strategies](MyIA.AI.Notebooks/QuantConnect/projects/README.md)

Une autre façon d’étudier ces résultats consiste à partir du compte rendu final et à **remonter jusqu’au premier ordre**. Retrouve-t-on les titres disponibles à la date annoncée ? L’indicateur était-il déjà calculable ? La stratégie disposait-elle du capital nécessaire ? Quel prix a réellement été obtenu ? Les [exercices d’examen](MyIA.AI.Notebooks/QuantConnect/examens/README.md) donnent des situations courtes où l’on peut isoler chacune de ces questions avant de les réunir dans un backtest.

### RL -- Apprentissage par renforcement

Comment apprendre à décider quand personne ne fournit la bonne réponse ? Là où l'apprentissage supervisé prédit à partir d'exemples étiquetés et l'apprentissage non supervisé dégage des structures, le renforcement **agit** : un agent choisit une action, observe la récompense ou la pénalité que lui renvoie son environnement, et corrige sa stratégie à l'essai et à l'erreur. C'est le paradigme derrière AlphaGo, la marche des robots et les moteurs de recommandation. Le fil conducteur de la série est un pari pédagogique assumé -- *agir d'abord, comprendre ensuite* : on entraîne un agent fonctionnel en quelques lignes avec un framework industriel, puis on réimplémente les mêmes algorithmes à la main pour voir ce qui tourne sous le capot. Cette série est rangée sous [ML](MyIA.AI.Notebooks/ML/README.md) et vit dans `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/`.

**Le framework d'abord -- un agent qui marche en quelques lignes** -- Le point d'entrée est **Stable Baselines3** : on entraîne un agent PPO à équilibrer un bâton (CartPole) et on visualise sa progression avant d'avoir écrit la moindre équation. La prise en main s'enrichit ensuite des outils de production -- wrappers pour reconfigurer un environnement, callbacks pour monitorer et sauvegarder, multiprocessing pour accélérer -- puis franchit un saut qualitatif avec les tâches à objectif (goal-conditioned RL) et l'astuce HER, qui réinterprète les échecs comme des succès : on passe d'équilibrer un bâton à garer une voiture. L'intuition concrète précède la théorie, jamais l'inverse.

**Les maths sous le capot -- réimplémenter pour comprendre** -- Le second temps quitte le framework et reconstruit tout depuis zéro. On commence par la question fondatrice -- explorer de nouvelles options ou exploiter ce qui marche déjà -- sur les bandits manchots (epsilon-greedy, Thompson Sampling, regret cumulé). Vient ensuite la formalisation : processus de décision markovien, équation de Bellman, value et policy iteration, Q-Learning tabulaire. Puis le passage à l'échelle par les réseaux de neurones, en PyTorch pur et par paliers : DQN et REINFORCE, l'architecture acteur-critique (A2C), PPO et son surrogate clippé avec GAE, SAC et le cadre maximum d'entropie pour les actions continues, enfin GRPO -- la variante critic-free popularisée par DeepSeek-R1, appliquée ici à une allocation de portefeuille synthétique, pont direct vers le RLHF. Chaque algorithme éclaire un compromis -- on-policy contre off-policy, value-based contre policy-based, biais contre variance.

**Plusieurs agents qui apprennent -- du jeu solitaire à l'interaction** -- Vient ensuite le multi-agent : plusieurs agents qui apprennent simultanément, coopèrent ou s'affrontent. Avec PettingZoo et l'Independent Q-Learning, un agent affronte sa propre copie en self-play sur un jeu à somme nulle -- la même situation que la théorie des jeux, mais où l'équilibre est *appris* plutôt que calculé.

**Ce que le manuel escamote -- les impasses traitées de front** -- La série ne s'arrête pas au socle. Dyna-Q apprend un modèle du monde ; le RL offline affronte l'erreur d'extrapolation ; reward shaping et curriculum montrent comment une récompense mal formée enseigne autre chose ; POMDP, C51 et curiosité retirent tour à tour l'état vrai, l'espérance unique et la récompense externe. Le RL hiérarchique ajoute l'abstraction temporelle par le framework des options, tandis que le Climbing Game montre l'échec de coordination multi-agent : une excellente action conjointe peut être sous-évaluée par chaque apprenant indépendant.

**Post-training des LLMs -- le RL là où il compte aujourd'hui** -- L'arc `rlpt_*` branche ces mécanismes sur l'alignement des modèles de langage : PPO façon RLHF, GRPO à récompense vérifiable, anatomie du reward hacking et comparaison DPO hors ligne/RL en ligne. Les notebooks partent de boucles transparentes, puis exécutent GRPO sur un vrai modèle local compact avec récompenses vérifiables. GRPO passe aussi au banc face à PPO sur plusieurs graines avec Wilcoxon et bootstrap ; un verdict INCONCLUSIVE est conservé tel quel. Le pont atterrit dans [GenAI / PostTraining](MyIA.AI.Notebooks/GenAI/PostTraining/README.md), qui reprend les mêmes techniques à l'échelle GPU avec solveurs et contrôles de reward hacking.

Ce dernier pas ouvre la porte des séries voisines. Le multi-agent prolonge directement **GameTheory** -- équilibre de Nash appris au lieu d'être démontré -- tandis que les MDP généralisent les processus décisionnels bayésiens de **Probas**, dont la théorie de l'utilité fournit le socle. Le renforcement partage avec **ML** ses outils (PyTorch, gradients) et avec **Search** sa parenté entre value iteration et exploration d'un espace d'états ; il s'incarne enfin sur données réelles en **QuantConnect**, où acheter et vendre deviennent des actions et le profit une récompense. L'arc post-training rejoint frontalement **GenAI/PostTraining**, qui aborde le même sujet par l'ingénierie des modèles plutôt que par l'algorithmique du renforcement -- les deux séries se lisent en vis-à-vis. Le contraste feed-forward contre récurrent qui structure ses architectures rejoint enfin la question soulevée par **IIT**.

**[La passerelle RL](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/gateway/README.md) — comparer deux méthodes de programmation dynamique.** Deux carnets déclarent les routes `POST /rl/mdp-value-iteration` et `POST /rl/mdp-policy-iteration`. Les deux modules Python reçoivent le même processus de décision markovien (MDP). Sur la grille de démonstration, l’itération de valeur trouve la politique en 19 balayages de Bellman. L’itération de politique retrouve les mêmes actions en quatre cycles d’évaluation et d’amélioration gloutonne. Un cycle peut exiger plusieurs balayages. Les distributions non normalisées et les facteurs d’actualisation hors domaine de l’exemple donnent `invalid` sans exception.

Pour les passerelles RL et NLP, les démonstrations Python et les essais HTTP répondent à deux questions distinctes. Lors des essais sous Kernel Gateway 3.0.1, le serveur a répondu avec le code 200 et un message de mode au lieu du résultat JSON attendu. Pour reproduire les calculs, utilisez les modules Python. Pour vérifier le service, examinez aussi le corps de la réponse.

Python et C# | [README détaillé](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/README.md)

Pour rejoindre le post-entraînement des modèles de langage, comparez le [travail sur les préférences](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/PostTraining/RLPT-04-DPO-Offline-contre-GRPO-Online-Python.ipynb) aux [campagnes d’entraînement de GenAI](MyIA.AI.Notebooks/GenAI/PostTraining/README.md). Le premier permet de suivre le calcul d’une mise à jour et l’origine de la récompense. Les secondes demandent ce qu’il reste de l’avantage observé lorsque changent le corpus, l’encodeur, la graine et le budget. Quand la récompense vient d’un autre agent, revenez à [l’apprentissage multi-agent](MyIA.AI.Notebooks/GameTheory/GameTheory-17-MultiAgent-RL/README.md) pour examiner les observations disponibles de chaque côté.

### IIT -- Théorie de l'Information Intégrée

La théorie de l’information intégrée de Giulio Tononi propose de relier la conscience à une mesure d’intégration causale irréductible, **Φ**. Les carnets enseignent le calcul de cette mesure et discutent l’hypothèse qui relie le résultat à la conscience. C'est la série la plus spéculative du dépôt, et l'une de celles qui ont le plus grandi : partie d'un noyau PyPhi (la bibliothèque de référence du laboratoire Tononi), elle s'est prolongée en un véritable programme de recherche interne, la série **ICT**. Son fil conducteur reste le même : calculer rigoureusement des mesures candidates de l'intégration et de l'émergence, tout en gardant un esprit critique sur ce qu'elles signifient vraiment.

**Calculer Phi -- du réseau causal à la géométrie de l'information** -- On part de circuits binaires élémentaires : une matrice de transition décrit les règles d'évolution du système, et le calcul de Phi sur un petit réseau XOR rend concrète la notion d'intégration irréductible. Partition d'information minimale, répertoires cause-effet et mécanismes maximalement irréductibles déconstruisent ensuite la mesure, avant que l'explosion combinatoire n'impose le coarse-graining. Le noyau récent rend aussi le **problème de frontière** mesurable : plusieurs découpages d'un même substrat sont comparés, Phi et information efficace peuvent se dissocier, et le complexe majeur opérationnalise le postulat d'exclusion.

**De la mesure aux débats -- ce que Phi engage** -- L'IIT a inspiré le Perturbational Complexity Index, qui aide à évaluer des patients non communicants à partir de la réponse EEG à une stimulation magnétique et fournit un cas d'école sur les critères de scientificité d'une théorie de l'esprit. Plutôt qu'un duel IIT contre Global Workspace, le parcours confronte désormais six lentilles -- Global Workspace, Global Neuronal Workspace, traitement prédictif, théories d'ordre supérieur, Attention Schema et modèle de soi transparent -- sur des bancs de dissociation exécutés. Une théorie n'y est admise que par le contraste qu'elle rend effectivement mesurable. La question touche directement l'IA : une inférence purement feed-forward peut calculer sans boucle causale intégrée, mais le notebook demande précisément quelles observations permettraient de distinguer cette affirmation d'une simple métaphore.

**ICT -- des états aux trajectoires, jusqu'au LLM** -- L'extension [ICT](MyIA.AI.Notebooks/IIT/ICT-Series/README.md) (*Integrated Causal Trajectories*), développée dans le dépôt même, déplace la question : au lieu de mesurer l'intégration d'un *état*, elle mesure ce qu'une **trajectoire** de système fait émerger causalement au fil du temps. Sa batterie réunit trois gains complémentaires -- émergence causale (le niveau macro prédit-il mieux que le micro, à la Hoel), surprise transitionnelle (énergie libre) et compression (MDL) -- chacun crédité seulement s'il dépasse à la fois un mélange aléatoire et un modèle-contrôle.

La série se lit sur **deux axes**, ce que le [cadrage](MyIA.AI.Notebooks/IIT/ICT-Series/ICT-0-Framing.md) explicite. Un **axe vertical** empile sept strates de substrats, du plus transparent au plus opaque : le tri auto-organisé, la morphogenèse dynamique (Gray-Scott, paysages d'attracteurs, signaux d'alerte précoce), les agents -- réactifs, inhibés au sens de Laborit, puis stratégiques à la Axelrod --, les trois scalaires fondateurs sur substrats non-LLM (identité MDL, ε-machine, flèche du temps, budget de réversibilité), puis les représentations internes d'un **transformer réel** lues à travers un autoencodeur parcimonieux (SAE), le **discours** lui-même comme substrat, et enfin les *freebits d'ordre 2* -- ces degrés de liberté qu'aucune histoire causale antérieure ne détermine. Le **grokking** relie deux échelles de temps. Dans le banc étudié, une sonde linéaire lit déjà une propriété interne avant le saut de généralisation observé sur les réponses. Reste à établir le rôle de cette propriété dans le calcul. Un **axe transverse** tresse par-dessus des expériences qui éclairent un même substrat sous plusieurs angles -- prégnance thomienne, morphogenèse rhétorique, obstruction de Čech, invention de symboles et adoption collective, inoculation. Ce sont *des pattes, pas des barreaux* : en ajouter une ne renumérote aucune strate.

Les claims de ce laboratoire sont suivis dans une [matrice des dissociations](docs/ict/dissociations-matrix.md) : proxy, contrôle, réplicas, verdict sobre et portée explicite. Le package Python `ict/`, installable et couvert par ses suites pytest, transforme les mesures récurrentes en code de recherche validé plutôt qu'en cellules isolées. Un capstone RL relie enfin ICT au post-training : dérive de persona sous récompense hackable, bras inoculé contre non inoculé, GRPO et contrôles falsifiables. Un résultat négatif -- dissociation entre lentilles, échec de recouvrement SAE, absence d'effet -- y vaut autant qu'une convergence : c'est un laboratoire, pas une démonstration.

Avec **Probas** et **GameTheory**, on retrouve les questions de causalité et d’interaction. L’intervention `do(·)` de Pearl se lit à travers Tweety, Infer.NET, PyMC et ICT. En **RL** et en **GenAI**, il faut aussi préciser quel système on modélise. Dans [l’expérience de dépliage](MyIA.AI.Notebooks/IIT/IIT-10-ModeleBoucle-PhiSubstratVsDeroule-Python.ipynb), le substrat booléen récurrent de quatre nœuds donne un Φ positif et le réseau déplié un Φ nul. Attribuer une valeur de Φ à un modèle de langage réel demanderait de définir son substrat et d’en mesurer les dépendances.

**De la frontière à la trajectoire.** Sur le [réseau de quatre éléments](MyIA.AI.Notebooks/IIT/IIT-04-Le-Probleme-de-Frontiere-Python.ipynb), la mesure Φ atteint son maximum sur deux sous-systèmes à égalité. Le nom qu’affiche le logiciel dépend du départage. Dans [ICT](MyIA.AI.Notebooks/IIT/ICT-Series/README.md), on suit les états successifs et l’on examine aussi ce qui change quand on les regroupe. [Le tri auto-organisé](MyIA.AI.Notebooks/IIT/ICT-Series/ICT-04b-SortingToTPM-CausalEmergence-Python.ipynb) en donne un exemple accessible. Deux tableaux qui comptent le même nombre d’inversions n’autorisent pas forcément les mêmes échanges à l’étape suivante.

Python, C#, Rust et Lean 4 | [README détaillé](MyIA.AI.Notebooks/IIT/README.md)

Dans les [expériences sur les lentilles](MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/README.md), le lecteur peut suivre une conclusion jusqu’à sa rectification. On compare deux façons d’intervenir sur une représentation. Accumuler les distances entre deux courbes indique combien elles s’écartent et fait perdre le sens de l’écart. En reprenant la mesure avec son signe et en calibrant le seuil sur un témoin, [ICT-42f](MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-42f-ReadingGrid-SignedArea-Sham-Python.ipynb) inverse la première lecture. Les traces ne permettent pas encore de départager une mémoire et une dynamique de relâchement. Cette réserve précise ce qu’il faudrait mesurer lors d’une expérience suivante.

### Physique -- Des modèles aux calculs vérifiables

Comment savoir si un calcul physique représente bien le phénomène annoncé ? Cette famille part de lois de conservation, de symétries et d'intégrales de Feynman pour construire des calculs dont on peut examiner les hypothèses, les références et les limites. Six branches ouvrent chacune une question : **Numérique** produit un choc de Burgers dont la vitesse théorique (0,5 pour les états uL=1, uR=0) sert de référence aux flux Godunov et Rusanov ; **Jauge** relie symétrie et conservation jusqu'aux boucles de Wilson sur réseau U(1) compact, contrôlées contre une référence exacte ; **Intégrales** compare les voies de calcul d'amplitudes -- triangle scalaire et valeur spéciale, sunrise et sa courbe elliptique, bulle et sa divergence ultraviolette ; **Constructeur** reformule des lois en tâches possibles ou impossibles (conservation, non-clonage, témoin de non-classicité) ; **Chaînes** lit une prépublication informationnelle avec la distinction Mesuré/Cité/Ouvert ; **InformationQuantique** calcule PPT, distillation et canaux à rupture d'intrication sur des matrices explicites.

Une solution analytique, une identité symbolique, une simulation et la reproduction d'un résultat publié apportent des contrôles différents -- apprendre à les distinguer fait partie du cours. Il n'y a pas de séquence unique imposée entre les branches : le public va de la Licence (Numérique, Jauge) à la Recherche (Chaînes), et le pont vers [Probas/Applications](MyIA.AI.Notebooks/Probas/Applications/README.md) -- marches de Pólya et intégrales de Watson -- relie fonctions de Green physiques et probabilistes.

Python, C#, Rust et Lean 4 | [README détaillé](MyIA.AI.Notebooks/SciencesCalcul/Physique/README.md)

La [physique numérique et la physique apprise](MyIA.AI.Notebooks/SciencesCalcul/Physique/README.md) se rencontrent autour des modèles de Burgers. Dans le premier parcours, le calcul suit la propagation d’un choc sans viscosité. Le second introduit une diffusion et examine comment un réseau peut approximer la solution ou retrouver un coefficient à partir d’observations. Pour comparer les erreurs, il faut reprendre dans ce second parcours le calcul de référence avec la même viscosité. En assimilant ensuite les observations successives d’un système dynamique, on retrouve les distributions conditionnelles de Probas.

### SciencesCalcul -- Mathématiques, biologie, droit et géographie

Le hub [Sciences et calcul](MyIA.AI.Notebooks/SciencesCalcul/README.md) réunit mathématiques, physique, biologie, informatique, droit et géographie. Toutes suivent le même contrat : un modèle énoncé avec ses hypothèses, un calcul construit pour être lu, un contrôle indépendant qui ne partage pas son code, un contre-témoin qui doit échouer pour prouver que le contrôle sait échouer, et un statut qui sépare le mesuré du cité et de l'ouvert.

**[Informatique](MyIA.AI.Notebooks/SciencesCalcul/Informatique/README.md) — représenter, transmettre et calculer.** L’entropie et l’information mutuelle donnent un langage commun aux séries sur la compression, le traitement du signal et les communications. Les automates introduisent les modèles de calcul. La complexité demande quelles ressources exige la résolution d’un problème et comment cette dépense évolue avec la taille de l’entrée.

**[Biologie](MyIA.AI.Notebooks/SciencesCalcul/Biologie/README.md) -- les mathématiques et les algorithmes du vivant** -- La série contrôle des modèles du vivant sur des données simulées à vérité connue : croissance logistique, proie-prédateur de Lotka-Volterra et épidémie SIR confrontés à leurs solutions exactes, puis un SIR sur graphe de contacts jugé par la percolation statique ; génétique de Mendel et équilibre de Hardy-Weinberg ; alignement global et local à brèches affines écrits à la main, contrôlés par énumération exhaustive puis par Biopython sur des protéines publiques ; géométrie de la liaison hydrogène et carte des angles dièdres, repliement sur réseau carré énuméré en entier, comptage des paires sur ARN circulaire ; enfin complexité de Lempel-Ziv et dimension fractale de Higuchi calibrées sur des signaux cérébraux simulés. Les carnets sont rangés par pli, dans `Dynamiques/`, `Structures/`, `Sequences/`, `Evolution/` et `Neurones/`.

**Comment une molécule se replie-t-elle ?** Dans [Structures](MyIA.AI.Notebooks/SciencesCalcul/Biologie/Structures/README.md), les distances et les angles d’une hélice laissent subsister deux orientations en miroir. Sur le réseau carré, plusieurs conformations peuvent décrire un même pli. Dans le modèle d’ARN circulaire, plusieurs appariements peuvent atteindre le maximum. Ces exemples ramènent à la question rencontrée en Sudoku et en optimisation. Une fois une solution trouvée, que faudrait-il calculer pour savoir si elle est unique ?

**[Droit](MyIA.AI.Notebooks/SciencesCalcul/Droit/README.md) -- des règles écrites aux calculs contrôlés** -- Le pilote prend l'enchaînement des contrats à durée déterminée du code du travail : le délai de carence s'y compte en jours d'ouverture de l'entreprise, l'énumération exhaustive des paires de contrats donne la table de la frontière de carence, la plus longue chaîne conforme se cherche par programmation dynamique et se contrôle par force brute sans mémoïsation, et deux lectures de l'article L. 1244-1 sont formalisées côte à côte -- l'écart entre elles est mesuré, pas tranché. Le carnet rend des verdicts de conformité relatifs à ses hypothèses et jamais un avis juridique, en jumeaux Python et C#.

**[Géographie](MyIA.AI.Notebooks/SciencesCalcul/Geographie/README.md) -- la carte comme calcul contrôlé** -- La série mesure ce qu'une projection déforme au lieu de le subir : passage entre WGS 84 et Lambert-93, aire d'un département en projection conforme puis en projection équivalente, écart entre distance planaire et distance géodésique, effet de la simplification d'un contour ; puis les trois décisions qui font mentir une carte bien dessinée -- la clé de jointure, le découpage en classes, le niveau d'agrégation -- avant l'accessibilité aux maternités de Corse et un p-médian résolu exactement, confronté à l'énumération exhaustive et à l'heuristique gloutonne.

**[Mathématiques](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/README.md) -- résidu fractionnaire, série de Ramanujan et algèbre linéaire** -- Le premier carnet construit le pseudo-résidu d'un point de branche, contrôle la dérivée de Riemann-Liouville par l'inversion de la transformée de Laplace et applique le théorème à une intégrale réelle, avec deux contre-témoins qui disent où la méthode s'arrête ; le second mesure ce que la série de Ramanujan pour 1/π promet vraiment, montre que l'arithmétique `float64` plafonne avant la formule, puis retrouve le 9801 par les modules singuliers. La sous-série [AlgebreLineaire](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/README.md), anciennement LINEAR, transpose l'algèbre linéaire d'Axler en marches Lean 4.

On peut ainsi lire une même carte de cours par ses **objets** ou par ses **instruments**. Pour comprendre pourquoi les permutations des racines renseignent sur un polynôme, commencez par [les racines et les automorphismes](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/GALOIS-01-Polynomes-Racines-Automorphismes-Python.ipynb), puis [la correspondance entre sous-groupes et extensions](MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/GALOIS-02-Correspondance-Galois-Extensions-Intermediaires-Python.ipynb). Pour apprendre à écrire et faire vérifier un énoncé de ce type, suivez [Lean](MyIA.AI.Notebooks/SymbolicAI/Lean/README.md). Réunir les problèmes mathématiques dans SciencesCalcul permet de faire ce choix dès le départ, y compris lorsque la preuve formelle utilisée dans le cours réside dans une autre série.

### CaseStudies -- Études de cas interdisciplinaires

Que se passe-t-il quand on cesse d'étudier les techniques en silos ? L'IA réelle ne fonctionne presque jamais avec un seul paradigme : un assistant de diagnostic combine des règles symboliques, des modèles probabilistes, de la recherche heuristique et des contraintes formelles. Cette série, conçue comme un devoir intégrateur de fin de cycle, prend trois problèmes métier -- un diagnostic médical, une planification oncologique et un dispatch énergétique -- et y compose plusieurs solveurs en un seul système décisionnel cohérent. Son fil conducteur est l'architecture hybride en couches, et l'idée que l'**ordre de composition** importe autant que les briques elles-mêmes.

**Composer les paradigmes en cascade -- l'architecture hybride** -- Chaque projet empile cinq couches : des connaissances métier (ontologies OWL, règles), un filtre de contraintes dures (CSP, SMT, OR-Tools), une modélisation de l'incertitude (bayésien, Pyro, Infer.NET), une optimisation (recherche A-star, algorithme génétique, et au-delà le renforcement) et une décision finale expliquée. On filtre avant d'optimiser, on modélise l'aléatoire avant de valider sous contraintes : le [Diagnostic Medical](MyIA.AI.Notebooks/CaseStudies/Diagnostic-Medical/README.md) articule recherche informée, algorithme génétique et validation par solveur Z3 ; l'[Planification Oncologie](MyIA.AI.Notebooks/CaseStudies/Planification-Oncologie/README.md) marie ontologie, planification CP-SAT et inférence probabiliste ; le [SmartGrid Energy](MyIA.AI.Notebooks/CaseStudies/Reseau-Electrique-Intelligent/README.md) traite l'*unit commitment / dispatch* (CC3 EPF) en combinant optimisation CP-SAT (centrales pilotables, mix renouvelable incertain), raisonnement bayésien (risque de défaillance) et arbitrage multi-objectif (coût vs émissions). Aucune couche ne suffit seule, et c'est tout l'enseignement.

**Le jumeau numérique -- un patient simulé pour décider sans risque** -- Les deux projets médicaux reposent sur un modèle de patient simulé : un objet logiciel qui représente un état clinique et réagit aux interventions proposées. Ce pattern de jumeau numérique, devenu central en santé numérique comme en industrie, permet de tester des scénarios de traitement sans toucher au patient réel. La pédagogie privilégie l'autonomie : chaque projet fournit un template étudiant exécutable de bout en bout -- y compris lorsque les exercices ne sont pas complétés -- et une solution de référence pour s'autoévaluer.

Le choix du médical est pédagogique, pas exclusif : la même architecture en couches se transpose telle quelle à la finance (jumeau de marché, contraintes réglementaires, signaux probabilistes), à la logistique ou à la maintenance prédictive. C'est le devoir qui ferme la boucle du cursus, en convoquant simultanément **Search**, **SymbolicAI**, **Probas**, **Planners**, **SemanticWeb** et **RL** autour d'une seule question réelle.

**Auditer le système plutôt que le construire** -- La sous-série [Audit-Algorithme](MyIA.AI.Notebooks/CaseStudies/Audit-Algorithme/README.md) inverse la posture des trois projets précédents : un scoring de crédit qui ne reçoit jamais l'attribut sensible est-il neutre pour autant ? Le carnet étudiant, dans `student/`, et sa solution de référence, dans `solution/`, mesurent l'équité de fait par sous-groupe -- taux d'acceptation, TPR, FPR, disparate impact --, expliquent une décision par SHAP puis LIME, éprouvent un refus par contrefactuel, puis rendent un verdict contre des seuils déclarés avant la mesure. Les données sont synthétiques et la leçon est méthodologique : le dossier établit ce qu'il mesure, et dit ce qu'il ne peut pas conclure.

Python et C# selon le projet | [README détaillé](MyIA.AI.Notebooks/CaseStudies/README.md)

Un [prototype de décision révisable](MyIA.AI.Notebooks/CaseStudies/05-Boucle-Revisable-Python.ipynb) prolonge les quatre études. Après avoir présenté un avis, indiquez quelle information nouvelle autoriserait à le reconsidérer. Dans le cas médical, cela peut être le résultat d’un examen. Dans un réseau électrique, ce peut être une prévision de production révisée. Pour expliquer la seconde décision, conservez la première, l’observation arrivée entre les deux et la règle selon laquelle le système en tient compte.

### Symmetry -- Art génératif de symétrie

Classer les groupes de symétrie du plan en les dessinant : chaque carnet de cette série tire un **motif de base au hasard** et l'applique par les opérations d'un groupe pour rendre visible ce que la cristallographie compte -- les 7 groupes de frieze (1D), puis les 17 groupes de wallpaper (2D) et les groupes de rosettes. Le premier carnet couvre les friezes ; le parcours prévu continue vers les wallpapers. L'art génératif n'y est pas une décoration : le motif aléatoire garantit que chaque exécution dessine une classification différente des mêmes symétries, et les illustrations ne se répètent jamais. La série est une ré-implémentation indépendante en Python natif de l'idée d'un coloring book de théorie des groupes -- la classification des groupes est un fait mathématique, le projet d'origine est cité comme inspiration -- et ne dépend que de numpy et matplotlib.

Python | [README détaillé](MyIA.AI.Notebooks/GenAI/Image/05-History/README.md) -- la série vit dans le rayon GenAI/Image/05-History (relogée depuis `MyIA.AI.Notebooks/Symmetry/`, #27140)

### cross-series -- Applications transverses

Et après le notebook ? Le répertoire `cross-series/` rassemble ce qui ne tient dans aucune série parce que cela les traverse toutes -- applications complètes, socle partagé, outillage de la collection elle-même.

**[`matching-cv`](MyIA.AI.Notebooks/cross-series/matching-cv/README.md) -- un problème, trois lectures** -- Une application web Flask qui confronte trois façons d'apparier un CV à une offre d'emploi : le comptage de mots-clés comme référence transparente, la similarité sémantique par plongements avec cache vectoriel (issue de **GenAI**), et l'appariement stable de Gale-Shapley (rencontré en **GameTheory** et prouvé en Lean dans `game_theory_lean`). La leçon n'est pas qu'un algorithme gagne : c'est que **le « meilleur » appariement dépend du critère**, le meilleur score individuel n'étant pas l'affectation globalement stable -- la différence, rendue visible sur les mêmes données, entre optimum local et stabilité collective. La même démarche que le banc d'essai du **Sudoku**, transposée à une application déployable avec ses tests et son interface.

**[`socle-metadata-driven`](MyIA.AI.Notebooks/cross-series/socle-metadata-driven/Socle-02-MetadataDriven-CSharp.ipynb) -- ce que toutes les familles .NET partagent** -- Là où `matching-cv` *combine* des séries, ce notebook C# expose ce qu'elles ont en *commun* : la bibliothèque [`MyIA.AI.Shared`](dotnet/MyIA.AI.Shared/), qui factorise trois besoins qu'autrement chaque série réécrirait -- découverte de types par décoration (des attributs suffisent, aucun enregistrement explicite), sérialisation JSON/XML aller-retour d'un graphe d'entités, et surtout la règle métier *low-code* : un prédicat qui arrive sous forme de chaîne -- d'un fichier, d'un CSV, d'un utilisateur non-développeur -- compilé une fois puis appliqué à N instances. C'est la différence entre coder N branches conditionnelles et piloter la logique par les données.

**`i18n` -- traduire une collection sans la casser** -- Un pilote du mécanisme de traduction appliqué à la documentation : un README découpé en segments repérés par clé stable, colonne source française remplie, colonne cible vide, et le rendu qui reconstruit le document à l'identique. C'est le pendant markdown du corpus `translations/` ; l'un et l'autre attendent le même feu vert éditorial avant de lancer les huit langues. Le mécanisme, lui, est déjà là et vérifiable -- ce qui manque est une décision, pas une technique.

**[`AgentSystems`](MyIA.AI.Notebooks/cross-series/AgentSystems/README.md) -- systèmes d'agents composables** -- Un agent y est un **squelette**, ni un LLM ni un classifieur : la boucle percevoir, représenter, inférer, décider, vérifier, exécuter, observer tourne avec un cerveau déterministe ou un autre sans que ses garde-fous changent. Chaque carnet isole une capacité -- l'inférence comme point de composition où seul le coût change, un invariant de couverture qui rejette un plan incomplet avant exécution, une safety bound qui arrête une découverte divergente, le rejeu d'une politique découverte sans nouvelle inférence, la valeur d'information d'un capteur calculée comme baisse du risque bayésien -- puis compare trois cerveaux sur un même banc et un même modèle sous trois harnais. Les deux premiers carnets existent en Python, C# et Rust.

**[`Evaluation-Livraison`](MyIA.AI.Notebooks/cross-series/Evaluation-Livraison/README.md) -- évaluer avant de livrer** -- Le projet livre un protocole d'évaluation reproductible et le joue sur un cas réel du dépôt : la route du candidat est déclarée avant la mesure et jamais devinée, la clé est lue dans l'environnement et jamais écrite dans le carnet, la référence publiée est épinglée par une empreinte SHA-256 comparée au manifeste, le juge est déterministe et vérifié par auto-tests, les seuils sont écrits avant la mesure, et le verdict compare seuil par seuil. Le manifeste `evaluation-livraison.json` porte la branche et ses mesures ; sans route joignable, le carnet s'arrête en nommant ce qui manque plutôt que de se replier sur une abstention.

**[`NotionsInteractives`](MyIA.AI.Notebooks/cross-series/NotionsInteractives/README.md) -- dix notions, un curseur chacune** -- Un atelier unique met côte à côte des notions prises dans plusieurs séries -- température d'échantillonnage et top-p, pas d'apprentissage, seuil de décision, mise à jour bayésienne Beta, acceptation de Metropolis-Hastings, température du recuit simulé, epsilon-greedy sur bandit, équilibre de Nash du dilemme du prisonnier, seuil de satisfiabilité 3-SAT -- et ramène chaque fois la notion à un paramètre unique dont la figure montre l'effet : monotone, à optimum ou à seuil. Chaque notion est committée en figure statique et proposée en widget pour qui a un noyau vivant ; l'atelier ne remplace pas les séries, il les traverse.

[README détaillé](MyIA.AI.Notebooks/cross-series/README.md)

---

### Préparer une synthèse de fin de parcours

Pour une soutenance, demandez à chaque équipe de reprendre une décision du projet avec une autre méthode du cours. Un groupe peut confronter le calendrier d’une heuristique à une borne exacte. Un autre peut reprendre le résultat d’une simulation avec une preuve sur un cas réduit. Un troisième peut soumettre à deux lecteurs les passages qui justifient une réponse générée.

Le rapprochement est instructif même si les méthodes ne disent pas la même chose. Une démonstration porte parfois sur un modèle plus simple que le programme testé. Un examen statistique peut révéler que le corpus choisi représente mal les situations auxquelles on voudrait appliquer le programme. Le résultat à rendre tient alors en trois pièces que l’on peut relire ensemble, **la question initiale, l’expérience qui a changé votre jugement et la décision que vous sauriez maintenant défendre**.

## Structure du dépôt

```text
CoursIA/
  MyIA.AI.Notebooks/          Notebooks interactifs, organisés par série
    Search/                    Algorithmes de recherche (Python, C#, Rust)
    Sudoku/                    Résolution multi-paradigme (Python, C#, Rust)
    SciencesCalcul/            Sciences et calcul
      Mathematiques/ Biologie/ Droit/ Geographie/
      Physique/                Calculs physiques vérifiables (Python, C#, Rust)
      Informatique/
        Complexity/            Théorie de la complexité (Python, C#)
        Compression/           Compression de l’information (Python, C#, Lean 4)
        InformationTheory/ SignalProcessing/ Automata/ Cryptography/
    SymbolicAI/                IA symbolique (Python, Lean 4, C#)
      Tweety/ SemanticWeb/ Lean/ SMT/ Planners/ SmartContracts/ ArgumentAnalysis/ CLIPS/ SymPy/
    Probas/                    Programmation probabiliste (C#, Python)
    GameTheory/                Théorie des jeux (Python, C#, Rust, Lean 4)
      Dynamics/ Coalitions/ Metajeux/ SocialChoice/ GameTheory-17-MultiAgent-RL/
    ML/                        Machine Learning (C#, Python)
      ML.Net/ DataScienceWithAgents/ learning_theory_lean/
      ApprentissageSymbolique/ Apprentissage à partir de connaissances (Python, C#, Lean 4)
      ApprentissageParRenforcement/ Apprentissage par renforcement (Python, C#)
    NLP/                       Traitement automatique des langues (Python, C#)
    GenAI/                     IA générative (Python, C#)
      00-GenAI-Environment/ Image/ Audio/ Video/ 3D/ Texte/ SemanticKernel/ FineTuning/ PostTraining/
      Plateformes-Conversationnelles/ Vibe-Coding/ RAG-et-Memoire-Semantique/ CaseStudies/ tutorials/
      FallacyDetection/ HumorDetection/ Security/ activites/
      Integrations-DotNet/     Hub des bindings .NET GenAI
        Aspire/ Orleans/ CopilotSDK/ Scrutor/ CSharpRepl/ 01-EFCore-Requetes-Compilees.ipynb
    QuantConnect/              Trading algorithmique (Python, C#)
      Python/                  Notebooks pédagogiques
      CSharp/                  Valorisation et validité des backtests
      research/                Recherche standalone locale (yfinance/pandas)
      projects/                Stratégies backtestées
      ML-Training-Pipeline/    Pipeline DL forecasting
      partner-course-quant-trading/ Projets étudiants
    CaseStudies/               Études de cas interdisciplinaires (Python)
    cross-series/              Applications transverses multi-domaines (Python)
      matching-cv/ socle-metadata-driven/ i18n/ AgentSystems/ NotionsInteractives/ Evaluation-Livraison/ qcm/
    IIT/                       Information intégrée (Python, C#, Lean 4)
      ICT-Series/              Trajectoires causales et mesures multi-échelles
    GenAI/Image/05-History/    Art génératif de symétrie (Python)
    Config/                    Configuration API

  scripts/                     Validation, exécution, analyse
    notebook_tools/            CLI multi-série : validate, execute, analyze, skeleton, check-env
    genai-stack/               Pile GenAI Docker (CLI genai.py) et sa validation
  .claude/                     Harnais des agents : agents/, skills/, rules/
  docs/                        Documentation pérenne (procédures, inventaires, leçons consolidées)
  translations/                Corpus de traduction des notebooks (inventaire et statut dans son README)
  slides/                      Présentations pédagogiques
  docker-configurations/       Infrastructure Docker GPU
  dotnet/                      Projets .NET (moteur de notation, bibliothèque partagée, trading)
    GradeBookApp/              Notation étudiants (pipelines et données privés sur GDrive)
    GradeBookApp.Tests/        Tests du moteur de notation
    MyIA.AI.Shared/            Bibliothèque C# partagée
    MyIA.AI.Shared.Tests/      Tests de la bibliothèque partagée
    MyIA.Trading.Converter/    Conversion de formats de données de trading
  THIRD_PARTY_NOTICES.md       Attributions des sources et composants tiers
```

---

## Mise en route

### Prérequis

- Python 3.10+ avec pip
- .NET 9.0 SDK (notebooks C#) **et** .NET 10 SDK : `dotnet restore dotnet/MyIA.CoursIA.sln` échoue sans le SDK 10, cinq projets de la solution ciblant `net10.0` (Aspire, démo Vibe-Coding)
- VS Code avec extensions Python, Jupyter, .NET Interactive
- WSL sous Windows uniquement (pour Lean et certains outils SymbolicAI) ; sous Linux ou macOS, voir [setup-linux-macos.md](docs/reference/setup-linux-macos.md)
- Docker + GPU (optionnel, pour GenAI avancé)

### Installation rapide

```bash
# 1. Cloner
git clone https://github.com/jsboige/CoursIA.git
cd CoursIA

# 2. Environnement Python (un venv suffit pour la majorité des séries)
python -m venv venv
venv\Scripts\activate          # Windows ; sous Linux/WSL : source venv/bin/activate
pip install jupyter ipykernel python-dotenv

# 3. Kernel Jupyter Python
python -m ipykernel install --user --name=coursia --display-name "Python (CoursIA)"

# 4. Kernel .NET Interactive (notebooks C#)
# Préciser --version : le dépôt épingle un build canon, vérifié sur toute la flotte
# (cf docs/reference/kernels-runtime.md) ; ce build tourne sur .NET 10.
dotnet tool install --global Microsoft.dotnet-interactive --version 1.0.712001
dotnet interactive jupyter install
dotnet restore dotnet/MyIA.CoursIA.sln

# 5. Dépendances de la série visée (chaque série porte son requirements.txt)
pip install -r MyIA.AI.Notebooks/<Serie>/requirements.txt

# 6. Sous-module de la série visée, s'il y en a un (tableau ci-dessous)
git submodule update --init --recursive <chemin du sous-module>
```

Certains notebooks s'appuient sur un **sous-module** que `git clone` ne récupère pas : sans lui, ils échouent à la cellule qui le charge. Tous sont publics, mais `git clone --recurse-submodules` les téléchargerait tous, Argumentum compris (environ 840 Mo) : n'initialiser que celui de la série visée.

| Notebooks | Sous-module à initialiser | Étape suivante |
|---|---|---|
| Search/Part4 (MGS-\*), Search-05 et Sudoku-05 en C# | `MyIA.AI.Notebooks/Search/MetaGeneticSharp` | dans ce dossier : `dotnet build`, puis `dotnet build -c Release` pour Search-05 |
| SMT/Z3-Linq2Z3, Sudoku-12b et Sudoku-13 en C# | `MyIA.AI.Notebooks/SymbolicAI/SMT/Z3.Linq` | `bash scripts/environment/z3-build-deploy.sh` (Windows : le `.ps1` voisin) |
| Z3-Linq2Z3 n° 10, Sudoku-13 en C# | `MyIA.AI.Notebooks/SymbolicAI/SMT/Automata` | `bash scripts/environment/automata-build-deploy.sh` (Windows : le `.ps1` voisin) ; pas encore exécutable sous Linux ([#17654](https://github.com/jsboige/CoursIA/issues/17654)) |
| ArgumentAnalysis (Ontology AIF, Ontology CrossLinks, Agentic-1), GameTheory-24b | `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentum` | aucune |

Les clés API éventuelles se posent via les `.env.example` (section Configuration). Pour valider
ou exécuter un notebook, ne pas écrire de script ad-hoc : le dépôt fournit une CLI dédiée
(section Scripts et validation).

### Installation par série

La plupart des séries sont autonomes et s'ouvrent sur un **notebook de mise en route**
(Setup / Environment) qui installe les dépendances de la série et vérifie la chaîne d'outils :
c'est le point de départ recommandé. Pour les kernels, WSL et toolchains spécifiques, des
scripts de préparation dédiés accompagnent ces notebooks. Les séries sans notebook de setup
s'installent directement via leur `requirements.txt`.

| Série | Notebook de mise en route | Préparation dédiée |
|-------|---------------------------|--------------------|
| GenAI | `GenAI/00-GenAI-Environment/` (carnets : environnement, services Docker, endpoints API, validation, test ComfyUI local, déploiement Docker local, jobs longs, admission, réservation et observabilité) | `requirements.txt`, complété selon le parcours par `requirements-audio.txt` ou `requirements-video.txt` ; `00-GenAI-Environment/validate_auth.py` |
| GameTheory | `GameTheory/GameTheory-01-Setup-Python.ipynb` | `GameTheory/scripts/setup_wsl_openspiel.sh`, `GameTheory/scripts/setup_wsl_lean4.sh`, `GameTheory/scripts/setup_lean4_kernel.ps1` |
| Sudoku | `Sudoku/Sudoku-00-Environment-CSharp.ipynb` | kernel .NET Interactive |
| Probas | `Probas/Infer/Infer-01-Setup.ipynb`, `Probas/PyMC/PyMC-01-Setup.ipynb` | `Probas/Infer/scripts/setup_environment.ps1` |
| QuantConnect | `QuantConnect/Python/QC-Py-01-Setup-Python.ipynb` | `requirements.txt` |
| Lean | `SymbolicAI/Lean/Lean-01-Setup-Lean-Python.ipynb` | `SymbolicAI/Lean/scripts/setup_wsl_python.sh`, `SymbolicAI/Lean/scripts/validate_lean_setup.py` |
| Planners | `SymbolicAI/Planners/00-Environment/Planners-00-Setup-Python.ipynb` | `requirements.txt` ; `SymbolicAI/scripts/install_clingo.py` |
| SemanticWeb | `SymbolicAI/SemanticWeb/SW-01-Setup-CSharp.ipynb` | kernel .NET Interactive |
| SmartContracts | `SymbolicAI/SmartContracts/00-Foundations/SC-01-Setup-Foundry-Python.ipynb`, `SC-02-Setup-Web3py-Python.ipynb` | `SymbolicAI/SmartContracts/setup_env.py`, `SymbolicAI/SmartContracts/scripts/setup_wsl_smartcontracts.sh` |
| Tweety | `SymbolicAI/Tweety/Tweety-01-Setup-Python.ipynb` | `tweety_init.py` (JDK auto-télécharge) |
| Argument Analysis | `SymbolicAI/ArgumentAnalysis/Argumentation-08c-UI-Configuration-Python.ipynb` | `install_jdk_portable.py` |
| IIT | `requirements.txt` | `IIT/scripts/setup_pyphi_env.ps1` |
| GenAI / Aspire | `GenAI/Integrations-DotNet/Aspire/01-Aspire-Orchestration-GenAi.ipynb` | SDK .NET 10 + CLI Aspire (`dotnet tool install -g Aspire.Cli`) ; Docker démarré |
| GenAI / FallacyDetection | -- (kernel Python de base) | `scripts/fallacy_detection/extract_jessynoo_fallacy.py` (stdlib seule) |
| Complexity | -- (kernel Python de base) | socle `numpy`/`matplotlib` ; `scipy`/HiGHS pour 06d, `stim` optionnel |
| Compression | -- (kernel Python de base) | socle `numpy`/`matplotlib` ; `torch`/`pandas` pour 05 ; LLM local (vLLM) pour 07/07b |
| NLP | -- (kernel Python de base) | `spacy` + modèle `fr_core_news_sm`, `nltk`, `hmmlearn`, `sklearn-crfsuite`, `scikit-learn` (table du README de la série) |
| Physique | -- (kernel Python de base) | `numpy scipy sympy matplotlib mpmath` (recette venv dans le README de la série) |
| Symmetry | -- (kernel Python de base) | `numpy`, `matplotlib` |
| Search / CaseStudies | `requirements.txt` | -- |
| RL (sous ML) | `ML/ApprentissageParRenforcement/requirements.txt` | -- |
| cross-series | `requirements.txt` | `cross-series/matching-cv/scripts/install_deps.sh` |

Pour les séries qui exposent un `requirements.txt`, l'installation directe reste possible :

```bash
pip install -r MyIA.AI.Notebooks/<Serie>/requirements.txt
```

Les notebooks C# (ML.NET, Sudoku, SemanticWeb, Probas/Infer.NET) ne passent pas par pip :
ils s'appuient sur le kernel .NET Interactive et `dotnet restore` (section Mise en route).

---

## Configuration

Les séries Search, Sudoku, ML.Net, Probas (Infer.NET), Tweety, SemanticWeb et Planners fonctionnent sans aucune clé API. Les séries suivantes nécessitent une configuration :

| Série | Fichier | Variables requises |
|-------|---------|-------------------|
| GenAI | `GenAI/.env` | `OPENAI_API_KEY`, `ANTHROPIC_API_KEY` |
| GameTheory (optionnel) | `GameTheory/.env` | fournisseurs LLM et paramètres d'exécution documentés dans `.env.example` |
| Lean | `SymbolicAI/Lean/.env` | `OPENAI_API_KEY`, `GITHUB_TOKEN` |
| Argument Analysis | `SymbolicAI/ArgumentAnalysis/.env` | `OPENAI_API_KEY` |
| QuantConnect | `QuantConnect/.env` | `QC_API_USER_ID`, `QC_API_ACCESS_TOKEN` |
| C# Notebooks | `Config/settings.json` (exemples : `settings.json.openai-example`, `settings.json.azure-example`) | `apikey`, `model` |
| Docker ComfyUI | `docker-configurations/services/comfyui-qwen/.env` | `CIVITAI_TOKEN`, `HF_TOKEN` |

Chaque dossier contient un fichier d'exemple documentant les variables (`.env.example`, ou `settings.json.openai-example` / `.azure-example` pour `Config/`). Copier et éditer :

```bash
cp MyIA.AI.Notebooks/GenAI/.env.example MyIA.AI.Notebooks/GenAI/.env
# Éditer le fichier .env avec vos clés
```

---

## Kernels Jupyter

**Critère d'inclusion** : un kernel figure ici s'il est **requis par au moins un notebook du dépôt** (`metadata.kernelspec`). Une partie est **créée par un script de mise en route du dépôt** (`python3-wsl` via `SymbolicAI/Lean/scripts/setup_wsl_python.sh`, `pyphi` via `IIT/scripts/setup_pyphi_env.ps1`, `smartcontracts` via `SymbolicAI/SmartContracts/scripts/setup.sh`, kernel `python3` de base), les autres sont **consommés sans script dédié** (`mcp-jupyter`, `mcp-jupyter-py310`, `coursia-ml-training`, `coursia-sae`, `epita_symbolic_ai`). La colonne « Installation canonique » nomme le script de setup quand il existe, sinon renvoie à `docs/reference/kernels-runtime.md`. Les artefacts d'environnement local (`conda-torch`, `miniconda3-base`, `pymc18-jsboi`, etc.) ne sont pas des prérequis de projet : ils relèvent de `jupyter kernelspec list` sur la machine de développement.

| Famille | Kernels requis par le dépôt | Séries principales | Installation canonique |
|---------|-------------------------------|-------------------|----------------------|
| **Python** | `python3`, `python3-wsl`, `mcp-jupyter`, `mcp-jupyter-py310`, `coursia-ml-training`, `coursia-sae`, `epita_symbolic_ai`, `pyphi`, `smartcontracts` | GenAI, QuantConnect, Search, ML, IIT | `pip install ipykernel` + `python -m ipykernel install --user --name=<kernel>` (kernel de base) ; voir `docs/reference/kernels-runtime.md` pour les envs conda dédiés |
| **.NET Interactive** | `.net-csharp`, `.net-fsharp`, `.net-powershell` | Sudoku, Search, Probas, ML.NET, SemanticWeb | `dotnet tool install --global Microsoft.dotnet-interactive --version 1.0.712001` puis `dotnet interactive jupyter install` |
| **Lean 4** | `lean4`, `lean4-wsl` | Lean, GameTheory (notebooks Lean) | `MyIA.AI.Notebooks/GameTheory/scripts/setup_wsl_lean4.sh` (Linux/macOS natif ou WSL) ; `setup_lean4_kernel.ps1` pour l'enregistrement Windows |
| **Rust** | `rust` | Search, Sudoku, GameTheory, sciences | Vérifier le noyau de la série et la présence de la chaîne de compilation. |
| **Python 3.13** | `global-3.13` | Carnets qui demandent ce noyau | Contrôler l’interpréteur et les bibliothèques indiqués dans la fiche d’environnement. |

Pour la **liste exhaustive et à jour** (versions épinglées, historique, dépendances conda), consulter [`docs/reference/kernels-runtime.md`](docs/reference/kernels-runtime.md), qui prime sur tout inventaire figé. Pour vérifier l'état local à tout moment : `jupyter kernelspec list`.

Limitations connues : les notebooks C# avec `#!import` nécessitent une exécution cellule par cellule (incompatible Papermill). Lean 4 requiert WSL sous Windows. Le détail des versions compatibles (dotnet-interactive, Lean/elan) et leur historique figure dans [docs/reference/kernels-runtime.md](docs/reference/kernels-runtime.md).

---

## Infrastructure Docker

Pour les notebooks GenAI avancés utilisant des modèles locaux (Qwen Image Edit, ComfyUI Video, etc.), une infrastructure Docker avec support GPU est fournie.

La pile applicative des carnets : APIs OpenAI et Anthropic, Qwen Image Edit 2509 (encodeur Qwen 2.5-VL 7B) et Qwen3-VL 4B, Semantic Kernel, Python 3.10+ et .NET 9.0 Interactive, Papermill + MCP Jupyter, ComfyUI GPU (RTX 3080 Ti 16 Go, po-2023). Modèles, quantification et ventilation GPU par service : [docs/genai/genai-services.md](docs/genai/genai-services.md).

Services disponibles (sous `docker-configurations/services/`, 19 dossiers) : Qwen Image Edit (~29 Go VRAM), ComfyUI Video (~12 Go), Stable Diffusion Forge (~10 Go), Whisper (STT, 2 services), MusicGen, TTS (multi-engine : Kokoro, FishAudio, autres, via `tts-api`), Demucs.

La pile s'orchestre via le CLI `genai.py` plutôt que des commandes `docker` lancées à la main :

```bash
cp docker-configurations/services/comfyui-qwen/.env.example docker-configurations/services/comfyui-qwen/.env
python scripts/genai-stack/genai.py docker status [--remote]  # état des services
python scripts/genai-stack/genai.py docker start all [--build] # démarrer (+rebuild images si demandé)
python scripts/genai-stack/genai.py docker stop all           # arrêter
python scripts/genai-stack/genai.py docker restart <service>  # redémarrer un service
python scripts/genai-stack/genai.py gpu [--detailed]          # vérifier la VRAM disponible
```

Configuration détaillée dans `docker-configurations/`.

---

## Scripts et validation

Règle de base : **toujours passer par ces scripts pour valider ou exécuter un notebook,
jamais par un script écrit pour l'occasion**. La CLI détecte le kernel depuis les métadonnées
du notebook (Python, .NET Interactive, Lean sous WSL).

| Script | Usage |
|--------|-------|
| `scripts/notebook_tools/notebook_tools.py` | CLI multi-series : `validate`, `execute`, `analyze`, `skeleton`, `check-env` |
| `scripts/notebook_tools/notebook_helpers.py` | Manipulation de notebooks, itération cellule par cellule |
| `scripts/genai-stack/genai.py` | Pile GenAI : `docker`, `validate`, `notebooks`, `gpu` |
| `scripts/smartcontracts/validate_sc_notebooks.py` | Validation dédiée Smart Contracts (`--quick`, `--execute --anvil`) |

```bash
# Validation de structure
python scripts/notebook_tools/notebook_tools.py validate MyIA.AI.Notebooks/Sudoku

# Exécution (Papermill ; --cell-by-cell pour les notebooks .NET / Lean)
python scripts/notebook_tools/notebook_tools.py execute MyIA.AI.Notebooks/Search --cell-by-cell

# Vérification de l'environnement d'une famille
python scripts/notebook_tools/notebook_tools.py check-env GenAI

# Validation complète de la pile GenAI
python scripts/genai-stack/genai.py validate --full
```

Un workflow GitHub Actions valide automatiquement les notebooks à chaque pull request (format, syntaxe, exécution de base).

---

## Outils Claude Code

Le dépôt embarque une configuration Claude Code complète pour la maintenance et l'enrichissement des notebooks : sous-agents spécialisés (notebooks, QuantConnect, Lean/preuves, GenAI, README/slides, training ML, coordination multi-machines) et commandes slash dédiées (`/verify-notebooks`, `/enrich-notebooks`, `/build-notebook`, `/coordinate`, `/review-student-prs`…).

L'inventaire des agents, compétences et scripts dédiés, ainsi que leurs usages recommandés, est tenu à jour dans [`docs/reference/subagents-reference.md`](docs/reference/subagents-reference.md). Cette référence prime sur une liste figée qui se périmerait à chaque ajout ; les définitions se trouvent dans `.claude/agents/` et `.claude/skills/`.

---

## Outils et dépendances externes

Les dépendances principales par série (vérifiées contre les `requirements.txt` par série — voir `MyIA.AI.Notebooks/<famille>/requirements.txt`) :

| Outil | Séries | Provenance |
|-------|--------|-----------|
| Z3 SMT Solver | Sudoku, Search, SymbolicAI (Tweety, Z3-API, SMT), GameTheory | `z3-solver>=4.13` dans `requirements.txt` |
| OR-Tools (CP-SAT) | Sudoku, Search, Planners | `ortools>=9.8` dans `requirements.txt` |
| Unified Planning | Planners | `unified-planning>=1.1` ; Fast-Downward via WSL/Docker |
| Tweety + JDK | Tweety, ArgumentAnalysis | `jpype1>=1.4` ; JARs auto-téléchargés via `download_tweety_tools.py` |
| Lean 4 + Mathlib | Lean, GameTheory (`game_theory_lean/`) | `elan` (WSL) ; diagnostic via `validate_lean_setup.py` |
| Lean 7-9 multi-agent (Semantic Kernel + LLM) | Lean | `semantic-kernel>=1.39.0`, `openai>=1.0.0`, `anthropic>=0.20.0` |
| OpenSpiel | GameTheory | `open_spiel>=1.4` dans `requirements.txt` GameTheory |
| Nash equilibrium (nashpy) | GameTheory | `nashpy>=0.0.40` |
| Axelrod (IPD tournaments + Moran) | GameTheory | `axelrod>=4.0.0` (GameTheory-6) |
| PySAT | GameTheory, Tweety | `python-sat>=0.1.8` (Glucose3, Minisat22, Cadical103) |
| Metaheuristics (DEAP, PyGAD, Mealpy) | Search, Sudoku | `deap>=1.4`, `pygad>=3.3`, `mealpy>=3.0` ; `simanneal>=0.5` (Sudoku) |
| Infer.NET | Probas | NuGet via le kernel .NET Interactive ; parcours détaillé dans `Probas/Infer/README.md` |
| Pyro-PPL + PyTorch | Probas | `pyro-ppl>=1.8`, `torch>=2.0` (Pyro_RSA_Hyperbole + backends Pyro) |
| PyMC + ArviZ | Probas | `pymc>=5.0`, `arviz>=0.14` (PyMC/ series + HMM Trading Alpha) |
| scikit-learn, hmmlearn, yfinance | Probas (PyMC-HMM-Trading-Alpha), QuantConnect | `scikit-learn>=1.2`, `hmmlearn>=0.3`, `yfinance>=0.2` |
| Probabilistic programming (JAX, NumPyro) | Sudoku (Sudoku-15) | `jax>=0.4`, `numpyro>=0.12` |
| RL (Stable-Baselines3, Gymnasium, PettingZoo) | ML/ApprentissageParRenforcement | `stable-baselines3[extra]>=2.0`, `gymnasium>=0.29`, `pettingzoo[classic]>=1.24`, `highway-env>=1.8` |
| QuantConnect LEAN | QuantConnect | `quantconnect-lean>=2.5.14000` + MCP `qc-mcp` |
| ComfyUI + Stack GenAI (Qwen Image Edit, SD Forge, Video) | GenAI/Image, GenAI/Video | Stack Docker dans `docker-configurations/services/` (Qwen ~29 Go VRAM, ComfyUI Video ~12 Go, SD Forge ~10 Go) |
| Audio GenAI (Whisper, TTS multi-engine, MusicGen, Demucs) | GenAI/Audio | `TTS>=0.22`, `faster-whisper>=0.10`, `librosa>=0.10`, `transformers>=4.35`, `diffusers>=0.24` ; services `whisper-api` + `tts-api` (Kokoro, FishAudio, autres) |
| PyPhi | IIT | `pyphi==1.2.0` (épinglé Python ≤3.9 + NumPy<2) dans `requirements.txt` IIT |

---

## Langues

Le curriculum est écrit en français ; sa mise en plusieurs langues n'est pas
encore produite, et cette section dit ce qui existe plutôt que ce qui est
promis.

- **Corpus de traduction** : [`translations/`](translations/README.md) porte un
  CSV de synchronisation par série pédagogique. Chaque CSV capture le texte
  français cellule par cellule ; les colonnes cibles restent vides tant que le
  moteur de traduction n'est pas branché. Ce corpus est la source de vérité du
  travail de traduction, et son [README](translations/README.md) décrit le
  schéma.
- **Documents déjà bilingues** : des README de sous-série ou de dossier existent
  en anglais à côté de leur version française (`README.en.md`), là où un dossier
  a été traduit — par exemple
  [`GameTheory/asymmetric_information_lean/`](MyIA.AI.Notebooks/GameTheory/asymmetric_information_lean/README.en.md).
  Aucune série pédagogique n'a encore son README racine traduit.
- **Dépôts de langue** : non créés. L'architecture cible — un dépôt de
  distribution par langue — est décrite dans
  [#1650](https://github.com/jsboige/CoursIA/issues/1650), avec un index par
  langue qui n'existe pas encore.

Aucun volume n'est annoncé ici : les décomptes de README et de séries relèvent
de la régénération du catalogue, pas de cette page.

---

## Contribution

Vous pouvez contribuer de deux façons :

- [signaler une erreur ou proposer une amélioration](https://github.com/jsboige/CoursIA/issues/new?template=content-feedback.yml), sans Pull Request obligatoire ;
- ouvrir une Pull Request, y compris pour proposer une correction d'exercice qui sera transformée en exemple guidé crédité avec un nouvel exercice non résolu.

Pour une question d'usage ou d'installation sans défaut identifié, comme pour montrer une réalisation issue d'un TP, l'espace [GitHub Discussions](https://github.com/jsboige/CoursIA/discussions) est le lieu prévu.

Le [guide de contribution](CONTRIBUTING.md) détaille le processus, les validations et l'accompagnement proposé par les mainteneurs et leurs agents.

La documentation (README, `docs/`) est écrite en français ; les commentaires de code peuvent être en français ou en anglais.

## Licence

Ce projet est sous licence MIT - voir [LICENSE](LICENSE).

## Confidentialité

Le dépôt public ne contient **ni copies ou rendus privés, ni notes ou appréciations,
ni données personnelles issues des processus privés d'enseignement ou de notation**
(listes de classe, adresses e-mail, identifiants scolaires).

Les pipelines et données de notation vivent sur un stockage privé hors dépôt ; seul le
[moteur de notation générique](dotnet/GradeBookApp/) est public, vide de données. Détails et
posture PII : [PRIVACY.md](PRIVACY.md).

---

Repository : [github.com/jsboige/CoursIA](https://github.com/jsboige/CoursIA)

<!-- README-DATE: 2026-11-17 -->
