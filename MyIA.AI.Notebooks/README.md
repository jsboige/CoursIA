<a id="myiaainotebooks---ecosysteme-de-notebooks-coursia"></a>

# MyIA.AI.Notebooks — guide des parcours de CoursIA

Ce guide vous aide à choisir une première expérience d’intelligence artificielle et à construire un parcours de cours, des fondations à la recherche. Vous apprendrez à résoudre un problème sous contraintes, à raisonner dans l’incertitude, à entraîner et déployer des modèles, à produire des images et de l’audio ou à tester une stratégie de marché sur des données historiques. Plusieurs parcours prolongent l’expérience par une vérification formelle, du comportement d’un algorithme ou d’un contrat intelligent jusqu’à la preuve d’un théorème en Lean 4.

Deux partis pris structurent l'ensemble. D'abord une **double culture technique** : Python (PyTorch, Diffusers, PyMC, OpenSpiel) et .NET / C# (Semantic Kernel, Infer.NET, ML.NET) cohabitent au sein de notebooks exécutables, parce que l'IA appliquée se pratique dans les deux écosystèmes. Ensuite une **dualité simulation / preuve** : un concept est d'abord illustré numériquement, puis — quand c'est possible — formalisé et vérifié mécaniquement (Lean 4, Z3, vérification formelle). Les carnets en français associent exemples guidés et exercices pour le travail en autonomie. Certaines séries proposent aussi des versions Rust. Les guides indiquent le noyau, les données et les éventuels services nécessaires pour reproduire une expérience.

Le catalogue rassemble **plusieurs centaines de notebooks pédagogiques** répartis sur les familles ci-dessous — le décompte exact par série est tenu à jour automatiquement dans le marqueur de catalogue ci-dessous, régénéré quotidiennement, qui fait foi. Une bonne porte d'entrée : **GenAI** pour la création assistée par IA, **QuantConnect** pour le ML appliqué à un domaine concret, ou **Search / GameTheory / SymbolicAI** pour les fondements algorithmiques et formels.

> **À propos des nombres cités dans ce hub** : les **volumes** (notebooks par série, maturité, breakdown) sont *uniquement* ceux du marqueur `CATALOG-STATUS` ci-dessous — c'est lui qui fait foi, pas la prose (leçon #2572 : un compte en dur qui dérive avec le temps est une source de désalignement silencieux). En revanche, les **claims techniques précis** — exemples du livre *Hands-On AI Trading* implémentés, nombre d'architectures testées dans le Ladder ML-Training-Pipeline, lake phare par famille, volumétrie Lean — restent *dans la prose* parce qu'ils sont **spécifiques et stables**, vérifiés à la main dans les README de série correspondants ; un renvoi explicite est ajouté quand c'est utile.

<a id="catalog-status"></a>

<!-- CATALOG-STATUS
series: ALL
total: 3084
breakdown: SciencesCalcul=718, SymbolicAI=427, GenAI=391, GameTheory=325, ML=306, Search=263, IIT=211, QuantConnect=186, Probas=134, Sudoku=70, NLP=25, cross-series=15, CaseStudies=13
maturity: BETA=2867, DRAFT=107, ALPHA=106, TEMPLATE=4
-->

<sub>*Marqueur auto-régénéré quotidiennement par `.github/workflows/catalog-cron.yml` (file [`COURSE_CATALOG.generated.md`](../COURSE_CATALOG.generated.md) — source de vérité sur les volumes et la maturité). Toute PR qui modifierait ce bloc est signalée par `catalog-drift.yml` (read-only, catalog-pr-hygiene R1).*</sub>

Vous préparez un cours ? Les [travaux pratiques qui relient plusieurs familles](#travaux-pratiques-qui-relient-plusieurs-familles) proposent trois sujets pour un binôme ou un groupe. Vous pouvez faire comparer deux calendriers sportifs, étudier le prix d’un examen médical ou faire vérifier les sources d’une réponse générée.

## Comment lire ce README

Ce hub se lit de trois façons — choisissez celle qui correspond à ce que vous cherchez, les trois mènent aux mêmes carnets.

- **Par famille** — la section [Vue d'ensemble](#vue-densemble) ouvre sur un tableau « Ce qu'on y apprend » : une ligne par famille, ce qu'elle fait apprendre, et sa porte d'entrée. Les paragraphes qui suivent détaillent chaque famille, ses particularités et ses ponts vers les autres.
- **Par niveau** — la section [Parcours recommandé](#parcours-recommandé) ordonne trois niveaux de difficulté croissante (~30 h, ~60 h, ~120 h+), du premier algorithme de recherche jusqu'aux preuves formelles et aux frontières de la recherche. C'est le fil directeur AIMA : **modéliser et chercher**, puis **élargir**, puis **prouver**.
- **Par thème** — les [parcours thématiques](#parcours-thématiques) (IA classique, IA symbolique, trading, GenAI multimodale…) traversent les niveaux pour une entrée par centre d'intérêt.

**Ce que les nombres de ce hub veulent dire.** Les volumes (carnets par série, maturité) viennent **uniquement** du marqueur `CATALOG-STATUS` ci-dessus, régénéré chaque jour — c'est lui qui fait foi, jamais la prose. Les claims techniques précis (exemples du livre *Hands-On AI Trading*, lake Lean phare par famille, substrats de l'ICT) restent dans la prose parce qu'ils sont stables et vérifiés dans le README de série correspondant : un renvoi explicite est ajouté chaque fois.

**Où sont les preuves.** Les sorties committées sont des exécutions réelles (la [galerie de rendus](#galerie-de-rendus--un-aperçu-visuel-du-dépôt) en montre quatre), la [parité Python / .NET / Lean](#parité-python--net--lean--différenciant-structurant) dit ce que chaque famille prouve mécaniquement, et le [pont vers les preuves formelles](#pont-vers-les-preuves-formelles-lean-4--différenciant-coursia) cartographie les lakes Lean 4 branchés sur les carnets.

### Choisir une première séance

Vous pouvez lire les cellules et leurs sorties avant d’installer un noyau. Choisissez ci-dessous un résultat à expliquer. Avant de descendre jusqu’à la sortie, écrivez ce qui devrait changer si vous modifiiez une seule donnée.

| Je veux apprendre à… | Point de départ | Premier essai | Suite du parcours |
|---|---|---|---|
| Trouver une solution sous contraintes | [Les états d’un aspirateur](Search/Part1-Foundations/Search-01-StateSpace-Python.ipynb) | Dessiner les états accessibles en une action, puis chercher un chemin qui nettoie les deux pièces. | [Search](Search/README.md) et [Sudoku](Sudoku/README.md) pour passer du chemin à l’affectation de valeurs. |
| Expliquer une conclusion | [Les facteurs de certitude](SymbolicAI/Clips/CLIPS-02-Facteurs-De-Certitude-Python.ipynb) | Repérer les règles qui utilisent la même observation. Que se passe-t-il si deux règles soutiennent la même conclusion ? | [SymbolicAI](SymbolicAI/README.md) pour les justifications et [Probas](Probas/README.md) pour l’inférence à partir d’un modèle probabiliste. |
| Choisir quand les autres choisissent aussi | [Le dilemme du voyageur](GameTheory/GameTheory-02c-Travelers-Dilemma-Python.ipynb) | Calculer ce que rapporte une déclaration inférieure d’une unité à celle de l’autre joueur. | [GameTheory](GameTheory/README.md), puis [apprentissage par renforcement](ML/ApprentissageParRenforcement/README.md) pour les décisions répétées. |
| Mesurer ce qu’un modèle a appris | [Les données et les modèles](ML/DataScienceWithAgents/02-ML-Cours/README.md) | Fixer les observations réservées au test et la règle simple à battre. | [ML](ML/README.md), puis [QuantConnect](QuantConnect/README.md) pour une prévision où la date de disponibilité de chaque donnée compte. |
| Construire un assistant documentaire | [Recherche de passages](GenAI/RAG-et-Memoire-Semantique/RAG-01-Hands-On-Grounding-Python.ipynb) | Retrouver la phrase qui justifie la réponse et vérifier qu’elle est accessible au lecteur. | [GenAI](GenAI/README.md) pour l’application, [NLP](NLP/README.md) pour les représentations du texte. |
| Confronter un modèle au phénomène décrit | [L’accès aux équipements](SciencesCalcul/Geographie/SIG-03-Accessibilite-Equipements-Localisation-Python.ipynb) | Comparer les distances à vol d’oiseau et par la route avant de proposer un nouveau site. | [Sciences et calcul](SciencesCalcul/README.md) pour choisir un contrôle indépendant dans chaque discipline. |
| Étudier l’organisation causale d’un réseau | [Le problème de frontière](IIT/IIT-04-Le-Probleme-de-Frontiere-Python.ipynb) | Relever tous les sous-systèmes qui maximisent Φ et comparer avec celui qu’affiche le logiciel. | [IIT](IIT/README.md) pour la structure à un instant donné, [ICT](IIT/ICT-Series/README.md) pour son évolution. |

Pour travailler directement sur une application, les [études de cas](CaseStudies/README.md) précisent les acquis nécessaires à chaque projet. Les [ateliers transversaux](cross-series/README.md) permettent de reprendre une même notion dans un exercice interactif, une application à plusieurs agents ou un protocole d’évaluation.

## Vue d'ensemble

| Famille | Ce qu'on y apprend | Porte d'entrée |
|---|---|---|
| **GenAI** | Générer des médias (image, audio, vidéo, texte) avec des modèles hébergés localement ou accessibles par API — donc comprendre leurs coûts et leurs limites — jusqu'à l'orchestration Semantic Kernel et le développement assisté avec [Vibe-Coding](GenAI/Vibe-Coding/README.md). Étudier l’évaluation et la sécurité des agents. | [GenAI](GenAI/README.md) |
| **QuantConnect** | Le ML appliqué aux marchés : du premier backtest à une discipline de validation (walk-forward, multi-seed, coûts) sans laquelle tout résultat est une illusion. | [QuantConnect](QuantConnect/README.md) |
| **SymbolicAI** | Comprendre et **prouver** : preuves Lean 4, smart contracts testés, web sémantique, argumentation, planification. | [SymbolicAI](SymbolicAI/README.md) |
| **Search** | Réduire un espace de recherche exponentiel : algorithmes classiques, contraintes (CP-SAT), métaheuristiques, sur des applications réelles. | [Search](Search/README.md) |
| **Probas** | Raisonner avec l'incertitude : les mêmes modèles bayésiens en Infer.NET **et** en PyMC, puis un arc décision jusqu'aux bandits et à Gittins. | [Probas](Probas/README.md) |
| **Sudoku** | Un seul problème, toutes les méthodes — du backtracking aux réseaux de neurones — mesurées sur le même terrain. | [Sudoku](Sudoku/README.md) |
| **Complexity** | Faire **tourner** les textes fondateurs de la complexité (machines comptées pas à pas, permanente, BosonSampling) et sonder Mathlib. | [Complexity](SciencesCalcul/Informatique/Complexity/README.md) |
| **Information et calcul** | Le socle « mesurer, coder, compresser, protéger » : information, compression, signal, cryptographie. | [Informatique](SciencesCalcul/Informatique/README.md) |
| **Physique** | Des modèles aux **calculs vérifiables** : lois de conservation, symétries, intégrales et information quantique, contrôlés par des voies de calcul indépendantes. | [Physique](SciencesCalcul/Physique/README.md) |
| **NLP** | Du mot aux modèles du langage : étiquetage, n-grammes, CRF, grammaires probabilistes et représentations — sur CPU, sans clé d'API. | [NLP](NLP/README.md) |
| **SciencesCalcul** | Passer d'une question scientifique à un calcul contrôlable : mathématiques, physique, biologie, informatique, droit et géographie. | [SciencesCalcul](SciencesCalcul/README.md) |
| **GameTheory** | L'optimisation quand les autres aussi optimisent : jeux combinatoires et équilibres, choix social porté en Lean 4. | [GameTheory](GameTheory/README.md) |
| **ML** | Le ML classique sans folklore, avec ses **jumeaux de parité** Python (sklearn) ⇄ .NET (ML.NET) ; sous ML, l'apprentissage par renforcement (RL) : Stable-Baselines3, Gym, et un arc *from scratch* en PyTorch jusqu'à GRPO. | [ML](ML/README.md) · [RL](ML/ApprentissageParRenforcement/README.md) |
| **CaseStudies** | Des études de cas interdisciplinaires où plusieurs séries convergent sur un même problème. | [CaseStudies](CaseStudies/README.md) |
| **IIT** | La théorie de l'information intégrée et la mesure Phi, prolongée vers les trajectoires causales et l'émergence — la frontière la plus spéculative. | [IIT](IIT/README.md) · [ICT](IIT/ICT-Series/README.md) |
| **cross-series** | Annexe transversale : des projets capstones qui rejouent plusieurs séries sur une application de bout en bout. | [cross-series](cross-series/README.md) |

### Les familles en détail

**[GenAI](GenAI/README.md)** — Tout ce qui se génère : images (SDXL, Flux, Qwen), audio — du TTS au pipeline complet d'audiobook —, vidéo, et le travail des LLMs (RAG, raisonnement, fine-tuning LoRA). La série a un parti pris d'atelier : on ne se contente pas d'appeler des APIs, on héberge les modèles soi-même sur une stack Docker dédiée ([00-GenAI-Environment](GenAI/00-GenAI-Environment/README.md)), ce qui change tout à ce qu'on comprend de leurs coûts et de leurs limites. Elle culmine avec l'orchestration Semantic Kernel, quatre études de cas étudiantes et les ateliers de vibe-coding (Claude Code, Roo Code).

**[QuantConnect](QuantConnect/README.md)** — Le ML appliqué à un domaine qui ne pardonne pas : les marchés. Un cours Python progressif mène du premier backtest à un portefeuille de stratégies cataloguées (cf. breakdown `QuantConnect` du marqueur et l'inventaire [`docs/qc/qc-strategies-status.md`](../docs/qc/qc-strategies-status.md) pour la classification 4-types + statut best-guess de chaque projet). Les algorithmes emblématiques — GARCH, Kelly, ensembles — y côtoient les exemples du livre *Hands-On AI Trading*, rattachés aux notebooks et aux projets de la série dans l'[inventaire du livre](QuantConnect/BOOK_MAPPING.md), qui donne le statut de chaque exemple. La leçon transversale vaut bien au-delà de la finance : une discipline de validation — walk-forward, multi-seed, coûts de transaction — sans laquelle tout résultat de ML est une illusion d'optique. Le pipeline d'entraînement associé (ML-Training-Pipeline) en est la démonstration grandeur nature : un **Ladder** d'architectures testées (cf. [QC README — section ML-Training-Pipeline](QuantConnect/README.md)) dont seule une fraction bat le baseline après validation multi-seed — un verdict d'honnêteté que la série assume comme résultat pédagogique à part entière.

**[SymbolicAI](SymbolicAI/README.md)** — Le pôle « comprendre et prouver » du dépôt, et sa série la plus vaste : preuves formelles Lean 4 (théorème d'Arrow, Kochen-Specker, hommages à Grothendieck et Conway), smart contracts Solidity testés et déployés sur testnet, Web sémantique RDF/SPARQL, logiques d'argumentation (Tweety), planification PDDL. C'est ici que la dualité simulation / preuve prend sa forme la plus aboutie : ce que les autres séries calculent, celle-ci cherche à le certifier.

**[Search](Search/README.md)** — Comment trouver une aiguille dans une botte de foin exponentielle ? Des algorithmes classiques (BFS, A*, Minimax, MCTS) à la programmation par contraintes (CP-SAT) et aux métaheuristiques, la série déroule un fil unique — réduire l'espace de recherche — et le confronte à des applications réelles adaptées de projets étudiants (cf. [Search/Part3-Cas-pratiques](Search/Part3-Cas-pratiques/) pour l'inventaire à jour — NQueens, planification d'infirmiers, ordonnancement d'atelier, VRP logistique, génération procédurale de niveaux, etc.).

**[Probas](Probas/README.md)** — Raisonner avec l'incertitude plutôt que contre elle. La série a une particularité unique dans le dépôt : les mêmes modèles probabilistes y vivent deux fois, en Infer.NET (graphes de facteurs, C#) et en PyMC (MCMC, Python) — deux langues pour une même théorie bayésienne, dont la comparaison est elle-même instructive. Un **arc décision** de dix notebooks (utilité espérée vNM → bandits → indice de Gittins → Thompson Sampling), lui aussi doublé Infer.NET/PyMC, pousse jusqu'à la preuve avec deux compagnons Lean 4 (axiomes vNM, Gittins). La sous-série [Recommenders](Probas/Recommenders/README.md) y ajoute le filtrage collaboratif : inférer les préférences à partir d'une matrice de notes incomplète, en distinguant l'incertitude sur un score d'un désaccord entre clics et jugements.

**[Sudoku](Sudoku/README.md)** — Et si l'on prenait un seul problème et qu'on lui appliquait toutes les méthodes ? Backtracking, propagation de contraintes, Dancing Links, jusqu'aux réseaux de neurones (CNN et MLP comparés à budget de paramètres comparable) : le Sudoku sert de banc d'essai contrôlé où approches symboliques et neuronales se mesurent sur exactement le même terrain.

**[Complexity](SciencesCalcul/Informatique/Complexity/README.md)** — Série d'hommage aux fondateurs et aux moments fondateurs de la théorie de la complexité : chaque notebook prend un texte fondateur et le **fait tourner** — machines de Turing construites pas à pas avec comptage exact des pas, algorithme online implémenté, permanente confrontée au déterminant en opérations comptées et chronos encadrés (le BosonSampling d'Aaronson–Arkhipov, avec la formule de Ryser réemployée du Sudoku) — puis sonde l'état de Mathlib : ce qui y existe, ce qui manque, et pourquoi.

**[Information et calcul](SciencesCalcul/Informatique/README.md)** — Le hub qui rassemble les séries sœurs qui nourrissent les séries d'IA : théorie de l'information et codage, compression, traitement du signal, cryptographie — et les séries Complexity et Compression, désormais rattachées au hub. C'est le socle théorique « mesurer, coder, compresser, protéger l'information » sur lequel repose le calcul. Modèle : [SymbolicAI](SymbolicAI/README.md).

**[Physique](SciencesCalcul/Physique/README.md)** — Des calculs dont on peut examiner les hypothèses, les références et les limites. La famille part de lois de conservation, de symétries, d'intégrales et d'états quantiques, et distingue explicitement ce qu'établissent une solution analytique, une identité symbolique, une simulation et la reproduction d'un résultat publié. Plusieurs carnets ont un jumeau C# — parfois Rust — qui refait le calcul sans bibliothèque externe : une seconde implémentation sans code commun, donc un contrôle de plus (cf. [SciencesCalcul/Physique/README.md](SciencesCalcul/Physique/README.md), section « Comment lire ce README »).

**[NLP](NLP/README.md)** — Le traitement automatique des langues, du mot aux modèles. La série part des tokens, lemmes, catégories et dépendances, puis construit n-grammes et lissages, CRF, grammaires probabilistes (CYK) et représentations vectorielles — sur de petits corpus où l'on peut suivre les calculs et examiner les erreurs phrase par phrase, sans clé d'API. Série **plate** assumée : la numérotation continue ordonne la progression, les approfondissements vivent dans les carnets.

**[SciencesCalcul](SciencesCalcul/README.md)** — Six portes disciplinaires — mathématiques, physique, biologie, informatique, droit et géographie — réunies par une même exigence : dire ce qu'un calcul établit. Les disciplines restent distinctes (un calcul exact, une simulation et une preuve ne répondent pas à la même question), et les rapprochements entre portes se lisent dans les approfondissements du README de série.

**[GameTheory](GameTheory/README.md)** — Que devient l'optimisation quand les autres aussi optimisent ? Jeux combinatoires avec OpenSpiel, équilibres à la von Neumann, et un volet formel singulier : les théorèmes du choix social (Arrow, Sen, la valeur de Shapley) portés en Lean 4 — démontrés mécaniquement, pas seulement énoncés.

**[ML](ML/README.md)** — Le machine learning classique, sans folklore : tutoriels ML.NET (classification, régression, clustering) côté C#, agents Python pour la data science côté Python — et des **jumeaux de parité** notebook par notebook (évaluation sklearn ⇄ ML.NET, export ONNX skl2onnx ⇄ OnnxTransformer) qui font toucher du doigt ce que les deux écosystèmes partagent et ce qui les distingue. La série [Apprentissage symbolique](ML/ApprentissageSymbolique/README.md) y apprend à partir de connaissances plutôt que de données (ILP, automates, neuro-symbolique). La série [Apprentissage par renforcement](ML/ApprentissageParRenforcement/README.md) y apprend à décider par l'expérience (Stable-Baselines3, Gym, puis un arc *from scratch* jusqu'à GRPO). C'est le socle de méthode sur lequel GenAI et QuantConnect construisent.

**[RL](ML/ApprentissageParRenforcement/README.md)**, rangée sous [ML](ML/README.md) — Apprendre en agissant : Stable-Baselines3, environnements Gym — et un arc *from scratch* en PyTorch pur qui reconstruit DQN, PPO, SAC puis **GRPO**, l'algorithme critic-free de DeepSeek-R1, le tout exécutable sur CPU. Avec, en fil rouge, l'évaluation honnête de ce que valent réellement les politiques apprises.

**[CaseStudies](CaseStudies/README.md)** — Des études de cas interdisciplinaires où plusieurs séries convergent sur un même problème : diagnostic médical assisté par LLM, planification oncologique, analyse de sentiments.

**[IIT](IIT/README.md)** — La plus spéculative : la théorie de l'information intégrée et la mesure Phi (PyPhi) appliquées à des réseaux logiques — où l'on calcule, littéralement, des candidats quantitatifs à une mesure de la conscience. La série prolonge le Phi *statique* vers les **trajectoires** causales avec l'extension **ICT** (*Integrated Causal Trajectories*) : tri auto-organisé comme morphogenèse, émergence causale multi-échelles (Hoel, *Causal Emergence 2.0*). Le banc cross-substrat de l'ICT atteint désormais un **transformer réel** : les activations d'un LLM, lues à travers un autoencodeur parcimonieux (SAE), deviennent un quatrième substrat mesurable aux côtés du tri, de la réaction-diffusion (Gray-Scott) et de la morphodynamique stratégique (Axelrod). Le **Jeu de la Vie** les a rejoints comme cinquième substrat — 2-D discret à information localisée transportée, et le **seul au moteur de calcul prouvé** : le pont Lean `hashlife_correct` (track `conway_lean`, 0 sorry) garantit que l'évaluation Hashlife calcule la même chose que la simulation naïve, avant calibration certifiée, contraste mesuré à trois substrats et stratification causale ([#5726](https://github.com/jsboige/CoursIA/issues/5726)). Un axe *Global Workspace* (broadcast, ignition — module `ict/workspace.py`) confronte désormais empiriquement IIT et GWT sur ces mêmes traces, faisant du pont entre les deux grandes théories de la conscience une question **falsifiable** plutôt qu'un débat d'école. La série rejoint ainsi le fil rouge **causalité** du dépôt, où le même opérateur `do(·)` de Pearl s'instancie à travers quatre paradigmes — symbolique (Tweety), message passing (Infer.NET), MCMC (PyMC) et théorie de l'information (ICT).

**[cross-series](cross-series/README.md)** (projets-capstones) — Annexe transversale, distincte des familles ci-dessus : non pas une famille de notebooks supplémentaire, mais des **projets capstones** qui rejouent plusieurs séries sur une même application de bout en bout (ex. [`matching-cv`](cross-series/matching-cv/) : appariement CV ↔ poste par mots-clés, embeddings sémantiques et appariement stable de Gale-Shapley, mobilisant ML, GenAI et GameTheory).

### Progression pédagogique

```text
GenAI
├── 00-GenAI-Environment/ - Setup Docker, GPU, services
├── Image/ - Génération d'images (SDXL, Qwen, Flux)
├── Audio/ - STT, TTS, music, pipeline audiobook FishAudio S2-Pro
├── Video/ - Génération vidéo, animation
├── Texte/ - LLMs, RAG, reasoning, arc agentique + test-time compute
├── SemanticKernel/ - SDK Microsoft
├── AgentFramework/ - Semantic Kernel porté sur Microsoft Agent Framework
├── FineTuning/ - Fine-tuning LoRA, adapters
├── PostTraining/ - Chaîne SOTA : SFT, DPO, GRPO, RLVR
├── CaseStudies/ - Études de cas étudiants
├── Plateformes-Conversationnelles/ - OWUI (tour + QA Playwright E2E) + AI-Engine WordPress
├── 3D/ - Rendu neuronal et synthèse de vues
├── Security/ - Supervision, contrôle des agents et sécurité des outils
├── Integrations-DotNet/ - Aspire, Orleans, CopilotSDK, Scrutor, CSharpRepl et EF Core
├── FallacyDetection/ et HumorDetection/ - Annotation de corpus et évaluation
├── Vibe-Coding/ - Claude-Code + Roo-Code + Claw-Systems + Claudish
└── RAG-et-Memoire-Semantique/ - Qdrant, embeddings, grounding SDDD

QuantConnect
├── Python/ - Cours progressifs QC-Py (fondamentaux → stratégies)
├── CSharp/ - Valorisation des dérivés et validité des backtests
├── research/ - Expériences sur données locales
├── kelly_lean/ - Dimensionnement de position
├── projects/ - Stratégies backtestées et ML (GARCH, Kelly, ensemble)
├── ML-Training-Pipeline/ - Pipeline training thermal-safe + Ladder #1409 (6 niveaux)
└── partner-course-quant-trading/ - Cours partenaire Hands-On AI Trading

SymbolicAI
├── SmartContracts/ - Solidity, Web3, blockchain (ERC-20, ERC-721)
├── SemanticWeb/ - RDF, SPARQL, OWL, C# + Python
├── Lean/ - Theorem proving, LeanDojo, hommages (Grothendieck, Conway, FWT)
├── Planners/ - PDDL, Fast-Downward, OR-Tools, LLM planning
├── Tweety/ - Logiques classiques, argumentation (Dung, Walton-Krabbe)
├── SMT/ - Z3, Satisfiability Modulo Theories (LINQ C# + Python)
├── Clips/ - Règles et facteurs de certitude
├── SymPy/ - Calcul formel
└── ArgumentAnalysis/ - Analyse d'arguments

Search
├── Part1-Foundations/ - BFS, A*, Minimax, MCTS (agents et espaces d'états)
├── Part2-CSP/ - Propagation de contraintes, CP-SAT
├── Part3-Cas-pratiques/ - Projets réels (planning, routage, niveaux)
├── Part4-Metaheuristics/ - Génétique, recuit, essaims, MGS
├── Part5-Frontieres/ - Mise à l’épreuve des garanties sur des instances concrètes
└── search_lean/ - Lake d'optimalité A* (consistance + heuristique)

Probas
├── Infer/ - notebooks Infer.NET (graphes de facteurs, C#)
├── PyMC/ - notebooks PyMC (MCMC, Python) — miroir Infer
├── Fondations/ - Échantillonnage et diagnostics
├── Applications/ - Modèles probabilistes appliqués
├── Causalite/ - Observation et intervention
└── DecisionTheory/ - Arc décision DecInfer 1-10 (vNM, Gittins, Thompson) + Causalité (do(·) Pearl cross-paradigmes) + lake decision_theory_lean (axiomes VNM + Gittins)

Sudoku
├── Carnets à la racine - Une grille, plusieurs représentations, du retour arrière aux CNN et LLM
├── 01 à 09 - Méthodes de résolution (Python, C# et Rust selon le carnet)
├── 10 à 19 - Spécialisations (Z3, OR-Tools, Choco, Lean, LLM, réseaux de neurones)
└── 20 à 24 - Corpus, difficulté, symétries et recherche de programmes

Complexity (sous SciencesCalcul/Informatique/)
└── (à plat) - hommages fondateurs exécutés : Hartmanis-Stearns (hiérarchie temps, machines comptées), conjectures online (secrétaire matroïdal, k-server), Aaronson-Arkhipov (permanente/BosonSampling, Ryser réemployé de Sudoku-15)

Informatique (sous SciencesCalcul/)
├── InformationTheory/ - Entropie, information mutuelle, codes correcteurs, réseaux
├── Compression/ - Compression sans perte, avec son lake Compression_lean
├── SignalProcessing/ - Domaine fréquentiel, convolution et filtrage, quantification
├── Cryptography/ - Hachage et HMAC, chiffrement homomorphe et preuves ZK, post-quantique
├── Automata/ - Automates finis, expressions régulières, machines de Turing
└── Complexity/ - Machines comptées pas à pas, busybeaver_lean

Physique (sous SciencesCalcul/)
├── Chaines/ - Les axiomes de la mécanique quantique en chaîne : intrication, Born et unitarité, mesure POVM
├── Constructeur/ - Les lois comme tâches (Python, C#, et un carnet Rust)
├── Integrales/ - Triangle scalaire, sunrise, bulle : les intégrales de la théorie des champs
├── Jauge/ - Noether, invariance U(1)/SU(2), action de Wilson et confinement
├── InformationQuantique/ - États de Werner, critère PPT, distillation
└── Numerique/ - Volumes finis, schémas d'ordre deux MUSCL, Burgers et Maxwell

NLP
└── (à plat) - 01..12 : du mot aux dépendances, n-grammes, CRF, PCFG/CYK, HMM-Viterbi, TF-IDF/BM25, PPMI/SVD, word2vec, fastText, classement de texte — la plupart des carnets Python ont leur jumeau C#

SciencesCalcul
├── Mathematiques/ - Calculs exacts et résidus
├── Biologie/ - Structures, séquences, évolution, dynamiques
├── Physique/ - Modélisation et contrôles numériques
├── Informatique/ - Information, calcul et complexité
├── Geographie/ - Projections, accessibilité et localisation
└── Droit/ - Recherche bornée sur un cas juridique

GameTheory
├── (à plat) - Nash, Minimax, Coopétition, MARL, Mechanism Design
├── Coalitions/ et Dynamics/ - Partage des gains et évolution des comportements
├── GameTheory-17-MultiAgent-RL/ - Apprentissage et information privée
├── SocialChoice/ - Arrow, Sen, Condorcet (Lean 4)
└── *_lean/ + lean_game_defs(_ext)/ - 8 lakes (game_theory_lean [Arrow, Shapley, Stable Marriage], conway_cgt_lean, minimax_lean, assignment_lean, asymmetric_information_lean, social_choice_lean_peters [lake de référence externe, sous SocialChoice/], lean_game_defs, lean_game_defs_ext — ces deux derniers en `lakefile.toml`, pas `.lean`)

ML
├── ApprentissageParRenforcement/ - RL-01..20 : DQN, PPO, SAC, GRPO (DeepSeek-R1) from scratch + PostTraining/ (rlpt_*)
├── ApprentissageProfond/ - DL-00..DL-15 : réseaux profonds, backprop, transformers, MoE, diffusion, distillation, compression (Python + jumeaux C#/Rust)
├── ApprentissageSymbolique/ - ILP, neuro-symbolique, KG-LLM, automates (L*)
├── ML.Net/ - Tutoriels ML.NET C# (classification, régression, clustering)
└── DataScienceWithAgents/ - Agents Python sklearn + ONNX jumeaux

CaseStudies
├── Audit-Algorithme/ - Étudier le comportement d’un algorithme
├── Diagnostic-Medical/ - LLM-assisted diagnosis
├── Planification-Oncologie/ - Planification oncologique
└── Reseau-Electrique-Intelligent/ - Optimisation énergétique

IIT
├── ICT-Series/ - Integrated Causal Trajectories (5 substrats : tri, Gray-Scott, Axelrod, transformer+SAE, Jeu de la Vie certifié Lean)
└── (à plat) - notebooks PyPhi : Intro, Advanced, Coarse-Graining Phi

cross-series/
├── AgentSystems/ - Composer des agents
├── Evaluation-Livraison/ - Évaluer une réalisation
├── NotionsInteractives/ - Explorer les effets d’un paramètre
└── (capstones) - Projets transversaux multi-séries (ex. matching-cv : ML + GenAI + GameTheory)
```

## Galerie de rendus — un aperçu visuel du dépôt

Les familles ci-dessus ne sont pas seulement des collections de notebooks : elles produisent des **sorties vérifiables** (figures matplotlib, heatmaps, schémas). Cette galerie en présente quatre emblématiques — choisies pour couvrir quatre paradigmes distincts (choix social formel, morphogenèse, équilibre coopératif, apprentissage multi-agent) et pour montrer ce que la **dualité simulation / preuve** produit concrètement : chaque figure est issue d'un notebook exécuté, et celles qui correspondent à un *théorème-phare* (Arrow, Shapley) ont leur **contrepartie formelle** dans un *lake* Lean 4 de la même famille.

| Famille | Figure | Ce qu'elle montre | Contrepartie formelle |
|---|---|---|---|
| **GameTheory / SocialChoice** | ![Théorème d'Arrow : aucun système ne satisfait Pareto+IIA+Non-dictature simultanément. Grille des verdicts — Borda=Pareto✓+IIA✗+Non-dictature✓, Pluralité=Pareto✓+IIA✗+Non-dictature✓, Dictature=Pareto✓+IIA✓+Non-dictature✗. Vert = SATISFAIT, Rouge = VIOLÉ.](GameTheory/SocialChoice/assets/readme/sc-arrow.png) | **Théorème d'impossibilité d'Arrow** (Arrow 1951) — quand les 3 axiomes (Pareto, IIA, Non-dictature) sont imposés simultanément, *aucun* système de vote ne les satisfait. La figure montre la grille des verdicts (systèmes × axiomes), chaque violation étant marquée en rouge. | [`Arrow.lean`](GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/Arrow.lean) (sibling [`Arrow_en.lean`](GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/Arrow_en.lean)) — 0 `sorry`, énoncé prouvé mécaniquement. |
| **IIT / ICT-Series** | ![Morphogenèse générative par réaction-diffusion Gray-Scott (Pearson 1993) : gauche = germe localisé à t=0, droite = motif auto-entretenu à t=6000 (structure=0.0095, ~25 taches sur fond noir). Heatmap dark-field + colormap hot.](IIT/ICT-Series/assets/readme/ict9-gray-scott.png) | **Morphogenèse Gray-Scott** : à partir d'un germe localisé, la réaction-diffusion engendre spontanément un **attracteur de forme** stable, point de départ de la mesure de *repair_gain* par ablation contrefactuelle `do(·)`. | Pas de lake (résultat numérique), mais ICT-9/ICT-13 utilisent la même instrumentation que les autres strates (le banc cross-substrat d'ICT-15 mesure la même Φ/F/K sur 4 substrats dont celui-ci). |
| **GameTheory (CooperativeGames)** | ![Simplexe triangulaire 3 firmes (A,B,C) avec v(N)=9. Hexagone vert = Core du jeu, étoile rouge = valeur de Shapley au centroïde (3,3,3). Pour un jeu additif, le Core coïncide avec les allocations Pareto-efficientes et englobe Shapley.](GameTheory/assets/readme/gt15-shapley.png) | **Core vs Valeur de Shapley** (Shapley 1953, Gillies 1953) — pour un jeu coopératif à 3 firmes (v(N)=9, additif, v(S)=cardinal de S), le *Core* est l'hexagone des allocations coalitionnellement stables, et la **valeur de Shapley** est l'unique allocation equitable au centre. | [`game_theory_lean/CooperativeGames/Shapley.lean`](GameTheory/game_theory_lean/CooperativeGames/Shapley.lean) (sibling `_en.lean`) — 0 `sorry`, résultat prouvé. |
| **GameTheory (MARL)** | ![CFR (Counterfactual Regret Minimization) sur le poker de Kuhn (K/Q/J) : gauche = convergence de l'utilité espérée vers Nash = −0.0556 sur 10 000 itérations (courbe rouge = moyenne mobile qui s'approche de la ligne verte pointillée Nash), droite = stratégies J1 par carte (étoiles noires = Nash théorique, barres colorées = CFR réel).](GameTheory/assets/readme/gt13-cfr.png) | **CFR sur Kuhn Poker** (Zinkevich et al. 2007) — convergence numérique vers l'équilibre de Nash (valeur du jeu = −0.0556) en 10 000 itérations, avec les fréquences de mise par carte (J/Q/K) rejoignant les étoiles du Nash théorique. | Pas de lake (algo numérique), mais l'**équilibre de Nash** sous-jacent est prouvé formellement dans [`game_theory_lean/`](GameTheory/game_theory_lean/) (cf. branche SocialChoice). |

Les **MANIFEST** correspondants ([GameTheory/assets/readme/MANIFEST.md](GameTheory/assets/readme/MANIFEST.md), [SocialChoice/assets/readme/MANIFEST.md](GameTheory/SocialChoice/assets/readme/MANIFEST.md), [ICT-Series/assets/readme/MANIFEST.md](IIT/ICT-Series/assets/readme/MANIFEST.md)) documentent chaque PNG : *Description visuelle* (audit vision MiniMax M3, juillet 2026), *Alt-text français*, *Contenu réel vérifié* par lecture directe, *Ce qui n'est PAS dans la figure*. La doctrine est connue : une figure README décrit ce qu'on voit réellement, pas ce qu'on voudrait y voir.

## Parité Python / .NET / Lean — différenciant structurant

Le dépôt pratique **explicitement** la double culture IA : Python (PyTorch, Diffusers, PyMC, OpenSpiel) et .NET / C# (Semantic Kernel, Infer.NET, ML.NET) y sont à égalité de traitement, et Lean 4 ancre mathématiquement les résultats phares. Ce tableau reflète l'état réel (langages dominants des notebooks par famille, marqueur `CATALOG-STATUS` source de vérité pour les volumes) :

| Famille | Python | C# / .NET | Lean 4 | Note |
|---------|:---:|:---:|:---:|------|
| GenAI | ● | ◐ | — | Python dominant ; C# pour Semantic Kernel |
| QuantConnect | ● | ◐ | ◐ | Python + LEAN Engine C# + `kelly_lean` |
| SymbolicAI | ● | ◐ | ● | Trilogie complète : Python (Tweety, SemanticWeb, Planners), C# (Tweety/Z3/SW/SC), Lean (Conway/FWT/Grothendieck) |
| Search | ● | ● | ◐ | Parité CSP livrée — marathon jumeaux accompli (EPIC #4956) |
| Probas | ● | ● | ◐ | Infer.NET + PyMC sur mêmes modèles ; `decision_theory_lean` (VNM + Gittins) |
| Sudoku | ● | ● | ◐ | Backtracking/DLX Python + propagation C# + lake exact-cover |
| Complexity | ● | — | — | Machines comptées pas à pas, Ryser réemployé de Sudoku ; verdict Mathlib mesuré par notebook |
| GameTheory | ● | ◐ | ● | OpenSpiel Python + jumeau C# (MARL) ; `game_theory_lean` (Arrow + Bondareva-Shapley) |
| ML | ● | ● | ◐ | ML.NET (tutoriels) + jumeaux Python (sklearn, ONNX) + apprentissage symbolique (ILP, automates ; jumeaux C#) + apprentissage par renforcement (RL-01..20 ; jumeaux C#) + `learning_theory_lean` |
| CaseStudies | ● | — | — | Projets interdisciplinaires |
| IIT / ICT | ● | ◐ | — | PyPhi Python + Tweety C# (causalité commune) |
| Informatique | ● | ● | ◐ | Python et jumeaux C# ; `Compression_lean` et `busybeaver_lean` |
| Physique | ● | ● | — | Python et jumeaux C# ; un carnet Rust (`Constructeur`) |
| NLP | ● | ● | — | La plupart des carnets Python ont leur jumeau C# |
| SciencesCalcul | ● | ◐ | — | Python dominant ; C# sur une porte |

Légende : ● = présent en masse ; ◐ = présent ciblé ; — = absent.

Cette structure permet au lecteur de **basculer d'un écosystème à l'autre** sur un même concept sans repartir de zéro — c'est précisément le pont pédagogique que les parcours recommandés exploitent. La parité n'est pas un vœu : elle a été construite **jumeau par jumeau** — même problème, même pédagogie, deux écosystèmes — au fil de campagnes systématiques (marathon CSP #4956, twins ML, MARL C#), chaque jumeau étant exécuté de bout en bout avant d'entrer au catalogue.

## Un dépôt vivant — maintenu par une flotte d'agents

CoursIA a une particularité assumée, qui fait partie de ce qu'il enseigne : son développement et sa maintenance quotidienne sont assurés par une **flotte d'agents IA coordonnée multi-machines** (Claude Code), sous revue humaine. Concrètement :

- le **catalogue** ([`COURSE_CATALOG.generated.md`](../COURSE_CATALOG.generated.md)) est régénéré chaque jour par l'automatisation — c'est lui qui fait foi sur les volumes et la maturité, jamais la prose ;
- chaque notebook modifié est **ré-exécuté avant merge** (Papermill / nbconvert) : les sorties committées sont des preuves d'exécution réelles, pas des maquettes ;
- les PRs croisent des **revues indépendantes** (humains et bots) avec des critères anti-complaisance écrits — preuves d'exécution exigées, anti-régression sur les preuves formelles, refus des contournements dégradés quand l'outil réel est installable ;
- les leçons d'incidents deviennent des **règles versionnées** (`.claude/rules/`), relues à chaque session par les agents eux-mêmes.

Le dépôt sert ainsi doublement de support de cours : par son contenu, et comme étude de cas grandeur nature d'**ingénierie logicielle agentique** — dont la série [Vibe-Coding](GenAI/Vibe-Coding/README.md) documente les pratiques.

## Technologies principales

### AI/ML
- **OpenAI**: GPT-4o, GPT-5, gpt-image-1
- **Anthropic**: Claude (via API / Claude Code)
- **Hugging Face**: Transformers, Diffusers, TRL
- **Microsoft**: Semantic Kernel, .NET 9
- **Locaux**: vLLM, Ollama, Qwen 2.5/3.5, Chronos

### QuantConnect / Finance
- **LEAN Engine**: Backtesting, live trading, optimisation
- **sklearn / XGBoost / PyTorch**: Modèles ML financiers
- **QuantConnect Cloud**: projets et backtests cloud (volume exact → [catalogue généré](../COURSE_CATALOG.generated.md) + [hub QuantConnect](QuantConnect/README.md))
- **Hands-On AI Trading**: les exemples du livre (chapitres 04 à 08) sont rattachés aux notebooks et aux projets de la série, avec le statut de chaque exemple (couvert, partiel, ébauche, absent) : [inventaire du livre](QuantConnect/BOOK_MAPPING.md)

### Infrastructure
- **Docker**: services GenAI (cf. [00-GenAI-Environment](GenAI/00-GenAI-Environment/README.md) pour la stack complète)
- **MCP**: Jupyter automation, QuantConnect MCP server
- **Papermill**: Exécution batch

### Domaines d'étude
- **Computer Vision**: Image, Video, Animation
- **NLP**: LLMs, RAG, Reasoning, Sentiment
- **Audio**: STT, TTS, Voice Cloning, Music
- **Finance**: Trading algorithmique, ML financier, options
- **Symbolic**: RDF, Z3 SMT, Lean 4, SmartContracts
- **Optimization**: CSP, metaheuristiques, recherche opérationnelle

## Configuration requise

### Environnement
- Python 3.10+ avec venv
- .NET 9.0 SDK
- Docker (services GenAI)
- VRAM : recommandée pour la série GenAI (cf. [00-GenAI-Environment/README.md](GenAI/00-GenAI-Environment/README.md) pour les profils GPU par sous-série) ; non requise pour les séries Search/Sudoku/ML/Probas/QC/SymbolicAI (CPU-only pour la plupart)

### Installation
```bash
# Python
cd MyIA.AI.Notebooks/GenAI
python -m venv venv && venv\Scripts\activate
pip install -r requirements.txt

# C#
dotnet restore dotnet/MyIA.CoursIA.sln
```

### Services Docker
```bash
# Démarrer ComfyUI (nécessaire pour Image/Video)
cd docker-configurations/services/comfyui-qwen
docker-compose up -d
```

## Travaux pratiques qui relient plusieurs familles

### Construire un calendrier et défendre le choix du modèle

Dans [le tournoi sportif](Search/Part3-Cas-pratiques/App-15-SportsScheduling-Python.ipynb), la distance totale reste fixe si chaque paire d’équipes se rencontre une fois. Proposez deux contraintes qui changent la vie des joueurs. Dessinez ensuite le graphe du tournoi comme dans [la coloration des arêtes](Search/Part5-Frontieres/Frontieres-01-EdgeColoring-Tutte-Python.ipynb). Indiquez laquelle de vos contraintes est visible sur le graphe coloré et quelle information supplémentaire il faut pour contrôler l’autre. Le travail à rendre est un calendrier accompagné d’un exemple que votre première modélisation aurait accepté à tort.

### Donner un prix à une mesure puis laisser les acteurs réagir

En [souscription d’assurance](Probas/DecisionTheory/Actuariat/Actuariat-05-Valeur-Info-Souscription-Python.ipynb), calculez le gain moyen d’un examen avant et après son coût. Passez ensuite au [bilan de l’assureur](GameTheory/MultiAgentRL/MultiAgentRL-05-Market-to-Balance-Sheet-Python.ipynb). Lorsque les tarifs changent, qui accepte encore le contrat ? Présentez deux calculs séparés, le premier à population fixée, le second sur la population qui décide de souscrire.

### Faire vérifier une réponse par un autre lecteur

Le [graphe du cursus](SymbolicAI/SemanticWeb/SW-11d-CurriculumGraph-Python.ipynb) permet de retrouver la série à laquelle appartient un carnet. Posez la même question à un [assistant documentaire](GenAI/Plateformes-Conversationnelles/Open-WebUI/00-Tour-Plateforme/README.md). Donnez à un camarade la requête, le chemin dans le graphe et le passage cité. Demandez-lui de reproduire la réponse avec son propre compte, puis de distinguer une erreur dans les données, une erreur de génération et un problème de droits.

## Parcours recommandé

Trois niveaux ordonnés par **difficulté croissante**. Le fil directeur suit l'arc classique de l'intelligence artificielle façon *AIMA* (Russell & Norvig) : on apprend d'abord à **modéliser et chercher** — agents, espaces d'états, contraintes — puis on **élargit** vers les deux écosystèmes applicatifs et les médias génératifs, avant d'atteindre le **cœur formel** où l'on prouve ce qu'on a calculé. Pour une entrée par **centre d'intérêt** plutôt que par niveau, voir les [parcours thématiques](#parcours-thématiques) en fin de section.

```mermaid
flowchart TD
    TH["Fil directeur AIMA :<br/>faire ET comprendre<br/>(dualité simulation / preuve)"]

    subgraph N1["Niveau 1 — Fondations (~30h) : modéliser et chercher"]
        N1a["Search + Sudoku<br/>espaces d'états, contraintes"]
        N1b["ML<br/>modèles supervisés"]
    end

    subgraph N2["Niveau 2 — Application (~60h) : élargir"]
        N2a["GenAI<br/>médias génératifs self-hosted"]
        N2b["QuantConnect<br/>ML appliqué + validation"]
        N2c["SymbolicAI + Probas + RL/GameTheory<br/>premiers ponts symboliques"]
    end

    subgraph N3["Niveau 3 — Cœur formel (~120h+) : prouver"]
        N3a["Lean + SymbolicLearning<br/>prouver ce qu'on a calculé"]
        N3b["GameTheory + Probas (Lean)<br/>choix social, Gittins"]
        N3c["IIT / ICT<br/>frontières de la recherche"]
    end

    TH --> N1
    N1 -->|"élargir"| N2
    N2 -->|"certifier"| N3
```

### Niveau 1 - Fondations (~30h)

Le déclic de ces premières heures n'est pas de générer une image, mais de faire **raisonner** une machine : formaliser un problème en espace d'états, choisir entre explorer et contraindre, mesurer une approche contre une autre sur un même terrain. C'est le socle algorithmique sur lequel tout le reste s'appuie — l'approche promue dans toute la série [Search](Search/README.md).

1. **[Search / Part1-Foundations](Search/Part1-Foundations/README.md)** - agents et espaces d'états ; BFS, A\*, Minimax, MCTS (Search-1 à 7). Le cœur classique de l'IA.
2. **[Sudoku](Sudoku/README.md)** - un seul problème, toutes les méthodes (backtracking, contraintes, Dancing Links, réseaux de neurones) : le banc d'essai où symbolique et neuronal se mesurent à budget égal.
3. **[Search / Part2-CSP](Search/Part2-CSP/README.md)** - CSP-1/2 : le basculement *explorer -> contraindre* (propagation AC-3, forward checking, CP-SAT).
4. **[ML](ML/README.md)** - premiers modèles supervisés (tutoriels ML.NET en C# *ou* agents Python pour la data science) : apprendre depuis les données.

> Mise en route : un `venv` Python et le SDK `.NET 9` suffisent à ce niveau — la stack Docker GenAI n'est requise qu'au Niveau 2. Envie de « faire » tout de suite ? un détour par **[GenAI/Image](GenAI/Image/README.md)** ou les premiers **[QuantConnect/Python](QuantConnect/README.md)** (QC-Py-01 à 05) donne le déclic, mais le fil rouge reste l'algorithmique.

### Niveau 2 - Application et élargissement (~60h)

On ouvre le spectre : les deux écosystèmes (Python *et* .NET), tous les médias génératifs, le raisonnement sous incertitude et les premiers pas symboliques. C'est le moment où les ponts entre séries commencent à apparaître.

1. **[GenAI](GenAI/README.md)** - images, audio, vidéo, texte : on héberge les modèles soi-même ([00-GenAI-Environment](GenAI/00-GenAI-Environment/README.md) requis ici), ce qui change tout à la compréhension de leurs coûts et de leurs limites. (Orchestration -> Niveau 3.)
2. **[QuantConnect / Python](QuantConnect/README.md)** - le cours progressif complet + le partner-course : du premier backtest à la discipline de validation (walk-forward, multi-seed, coûts de transaction) sans laquelle tout résultat ML est une illusion.
3. **[SymbolicAI](SymbolicAI/README.md)** (porte symbolique) - SemanticWeb (RDF/SPARQL), SmartContracts (Solidity testnet), Tweety (logiques et argumentation), Planners (PDDL).
4. **[Probas](Probas/README.md)** - raisonner avec l'incertitude : les mêmes modèles bayésiens en Infer.NET *et* en PyMC.
5. **[RL](ML/ApprentissageParRenforcement/README.md)**, rangée sous [ML](ML/README.md) - apprendre en agissant (PPO, SAC, Gym) ; **[GameTheory](GameTheory/README.md)** - l'optimisation quand les autres aussi optimisent (OpenSpiel, équilibres).

### Niveau 3 - Cœur formel et frontières (~120h+)

Les notebooks les plus exigeants, mais ceux où le dépôt dit ce qu'il a de plus singulier : **prouver** ce qu'on a calculé, et **valider sans complaisance** ce qu'on a appris.

1. **[SymbolicAI / Lean](SymbolicAI/Lean/README.md)** - preuves formelles Lean 4 (théorème d'Arrow, Kochen-Specker, hommages à Grothendieck et Conway) + **[SymbolicLearning](ML/ApprentissageSymbolique/README.md)**, rangée sous [ML](ML/README.md) (ILP, neuro-symbolique, automates L\*).
2. **[GameTheory](GameTheory/README.md)** (volet formel) et **[Probas](Probas/README.md)** (indice de Gittins) - théorèmes du choix social et bandits portés en Lean 4, démontrés mécaniquement.
3. **[Search](Search/README.md) avancé** - métaheuristiques, programmation linéaire, automates symboliques, CSP souples/temporels/distribués, et les applications réelles (planification d'horaires, ordonnancement, routage).
4. **[GenAI / Orchestration + Applications](GenAI/README.md)** - Semantic Kernel, les **[CaseStudies](CaseStudies/README.md)** interdisciplinaires, les ateliers de vibe-coding.
5. **[QuantConnect / projects](QuantConnect/README.md)** - le portefeuille de stratégies ML avancées (GARCH, Kelly, ensembles).
6. **[IIT](IIT/README.md)** - la mesure Phi (PyPhi) sur des réseaux logiques, prolongée vers les trajectoires causales et l'émergence multi-échelles (extension ICT) : la frontière la plus spéculative.

<a id="lean"></a>

#### Pont vers les Preuves Formelles (Lean 4) — différenciant CoursIA

Le Niveau 3 promet de « prouver ce qu'on a calculé » ; le dépôt tient cette promesse par une **couche de lakes Lean 4 / Mathlib** (cf. inventaire à jour dans [SymbolicAI/Lean/README.md](SymbolicAI/Lean/README.md) — la toolchain utilisée est documentée en en-tête de ce README, pas dans ce hub) qui ancre mathématiquement les résultats phares des séries. Pas une anthologie de devoirs formalisés : **un théorème-phare par famille**, validé mécaniquement, et **branché sur les notebooks** qui l'enseignent ou l'utilisent. Cartographie inter-familles :

| Famille | Lake phare | Théorème | Branchement notebook |
|---------|-----------|----------|----------------------|
| **SymbolicAI** (Tweety) | `argumentation_lean` | Théorèmes d'extension (Dung) + pragmatique Walton-Krabbe (cf. `#4046`) | Notebook Tweety + ArgumentAnalysis |
| **SymbolicAI** (Lean) | `knot_lean` (tricolorabilité Fox GF(3) + Piccirillo), `conway_lean` (Free Will Theorem 0 sorry), `grothendieck_lean` | Nœud trinôme / sliceness, théorème du libre arbitre (Kochen-Specker), visite catégorielle | SymbolicAI/Lean-16 (Conway) + KNOTS-01/02 (Nœuds) + 15b (Grothendieck) |
| **SymbolicAI** (SC) | `erc20_lean` | Pas de réentrance ERC-20 (cf. `#4047`) | SmartContracts/Erc20 |
| **Search** | `search_lean` | Consistance + heuristique admissible = optimalité (cf. `#4048`) | Search-3 (A*) + Search-03d, Part1-Foundations |
| **Probas** | `decision_theory_lean/VNM` | Axiomes VNM ⇔ utilité espérée (cf. `#4049`) | DecisionTheory/DecInfer-01..02 (VNM) + DecInfer-07b (Gittins) |
| **QuantConnect** | `kelly_lean` | Kelly `g(f) ≤ g(f*)` + unicité (cf. `#4052`) | QuantConnect QC-Py-10 Risk Management |
| **GameTheory** | `game_theory_lean` (SocialChoice + CooperativeGames, absorption `#4365`) | Impossibilité d'Arrow + Bondareva-Shapley (0 sorry) | GameTheory/16b-* Choix social |

```mermaid
flowchart LR
    subgraph SIM["Notebooks (simulation)"]
        N1[Search A*]
        N2[Tweety argumentation]
        N3[Probas Decision Theory]
        N4[QuantConnect Kelly sizing]
        N5[SmartContracts ERC20]
        N6[GameTheory Vote social]
    end
    subgraph LEAN["Lakes Lean 4 (preuve)"]
        L1["search_lean<br/>optimalité"]
        L2["argumentation_lean<br/>extensions Dung"]
        L3["decision_theory_lean<br/>VNM"]
        L4["kelly_lean<br/>unicité"]
        L5["erc20_lean<br/>no-reentrancy"]
        L6["social_choice_core_lean<br/>Arrow"]
    end
    N1 -. "consistance heuristic" .-> L1
    N2 -. "extension prouvée" .-> L2
    N3 -. "axiomes VNM" .-> L3
    N4 -. "fraction risquée f" .-> L4
    N5 -. "invariant réentrance" .-> L5
    N6 -. "impossibilité" .-> L6
    %% color: explicite -- sans lui, libelle clair sur fond clair en mode sombre GitHub (#15022) ; ton parfois plus fonce que le stroke (le stroke en couleur de texte rendrait infer illisible) : ne pas harmoniser
    style L1 fill:#e8f5e9,color:#1b5e20
    style L2 fill:#e8f5e9,color:#1b5e20
    style L3 fill:#e8f5e9,color:#1b5e20
    style L4 fill:#e8f5e9,color:#1b5e20
    style L5 fill:#e8f5e9,color:#1b5e20
    style L6 fill:#e8f5e9,color:#1b5e20
```

Le pipeline complet relie les **notebooks** (qui motivent) aux **lakes** (qui prouvent) et inversement : un notebook Tweety illustre un AF-Dung et cite `argumentation_lean` comme source de l'extension prouvée ; un cours QuantConnect cite `kelly_lean` comme justification formelle de la fraction risquée optimale. Sans la couche Lean, ces résultats seraient des formules réputées « standard » mais jamais démontrées. Avec elle, la justification est formellement garantie — pas seulement empiriquement ajustée.

Pour aller plus loin : [EPIC #4038](https://github.com/jsboige/CoursIA/issues/4038) (Roadmap Lean — un théorème-phare par série), [hub QuantConnect ↔ `kelly_lean`](QuantConnect/README.md), [hub SymbolicAI Lean](SymbolicAI/Lean/README.md).

## Approfondissements — au-delà du parcours principal

Le parcours en trois niveaux suffit pour traverser le dépôt de bout en bout. Ce qui suit s'adresse à qui veut entrer par un centre d'intérêt plutôt que par la difficulté, ou pousser un sujet jusqu'à ses sources.

### Parcours thématiques

Les trois niveaux ci-dessus ordonnent le parcours par difficulté ; pour une entrée **par centre d'intérêt**, transversale aux niveaux, le dépôt propose cinq parcours thématiques détaillés :

- [IA classique](../docs/curriculum/ia-classique.md) - recherche, CSP, Sudoku, planification
- [IA symbolique](../docs/curriculum/ia-symbolique.md) - Lean, Tweety, SemanticWeb, Planning
- [Recherche avancée](../docs/curriculum/recherche.md) - Infer.NET, Pyro, IIT, RL, GameTheory
- [Trading algorithmique](../docs/curriculum/trading.md) - QuantConnect, ML, Probas
- [GenAI multimodale](../docs/curriculum/genai.md) - Image, Audio, Vidéo, Texte

## Ressources

### Documentation
- [CLAUDE.md](../CLAUDE.md) - Configuration projet
- [GenAI Documentation](GenAI/README.md) - IA Generative
- [QuantConnect Documentation](QuantConnect/README.md) - Trading algorithmique
- [Scripts](../scripts/) - Outils d'automatisation

### Validation

```bash
# Valider les notebooks
python scripts/notebook_tools/notebook_tools.py validate GenAI --quick
python scripts/notebook_tools/notebook_tools.py validate MyIA.AI.Notebooks/ML --quick

# Executer en batch
python scripts/notebook_tools/notebook_tools.py execute GenAI --timeout 300
```

---

Architecture SDDD | Compatible MCP
