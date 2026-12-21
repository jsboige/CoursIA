<a id="myiaainotebooks---ecosysteme-de-notebooks-coursia"></a>

# MyIA.AI.Notebooks — guide des parcours de CoursIA

Ce guide vous aide à choisir une première expérience d’intelligence artificielle et à construire un parcours de cours, des fondations à la recherche. Vous apprendrez à résoudre un problème sous contraintes, à raisonner dans l’incertitude, à entraîner et déployer des modèles, à produire des images et de l’audio ou à tester une stratégie de marché sur des données historiques. Plusieurs parcours prolongent l’expérience par une vérification formelle, du comportement d’un algorithme ou d’un contrat intelligent jusqu’à la preuve d’un théorème en Lean 4.

Deux partis pris structurent l'ensemble. D'abord une **double culture technique** : Python (PyTorch, Diffusers, PyMC, OpenSpiel) et .NET / C# (Semantic Kernel, Infer.NET, ML.NET) cohabitent au sein de notebooks exécutables, parce que l'IA appliquée se pratique dans les deux écosystèmes. Ensuite une **dualité simulation / preuve** : un concept est d'abord illustré numériquement, puis — quand c'est possible — formalisé et vérifié mécaniquement (Lean 4, Z3, vérification formelle). Les carnets en français associent exemples guidés et exercices pour le travail en autonomie. Certaines séries proposent aussi des versions Rust. Les guides indiquent le noyau, les données et les éventuels services nécessaires pour reproduire une expérience.

Le catalogue rassemble **plusieurs centaines de notebooks pédagogiques** répartis sur les familles ci-dessous — le décompte exact par série est tenu à jour automatiquement dans le marqueur de catalogue ci-dessous, régénéré quotidiennement, qui fait foi. Une bonne porte d'entrée : **GenAI** pour la création assistée par IA, **QuantConnect** pour le ML appliqué à un domaine concret, ou **Search / GameTheory / SymbolicAI** pour les fondements algorithmiques et formels.

> **À propos des nombres cités dans ce hub** : les **volumes** (notebooks par série, maturité, breakdown) sont *uniquement* ceux du marqueur `CATALOG-STATUS` ci-dessous — c'est lui qui fait foi, pas la prose (leçon #2572 : un compte en dur qui dérive avec le temps est une source de désalignement silencieux). En revanche, les **claims techniques précis** — exemples du livre *Hands-On AI Trading* implémentés, nombre d'architectures testées dans le Ladder ML-Training-Pipeline, lake phare par famille, volumétrie Lean — restent *dans la prose* parce qu'ils sont **spécifiques et stables**, vérifiés à la main dans les README de série correspondants ; un renvoi explicite est ajouté quand c'est utile.

<a id="catalog-status"></a>

<!-- CATALOG-STATUS
series: ALL
total: 2494
breakdown: SymbolicAI=533, GenAI=366, SciencesCalcul=301, GameTheory=256, Search=238, ML=205, IIT=170, QuantConnect=138, Probas=119, RL=65, Sudoku=60, NLP=22, cross-series=11, CaseStudies=10
maturity: BETA=2308, DRAFT=98, ALPHA=84, TEMPLATE=4
-->

<sub>*Marqueur auto-régénéré quotidiennement par `.github/workflows/catalog-cron.yml` (file [`COURSE_CATALOG.generated.md`](../COURSE_CATALOG.generated.md) — source de vérité sur les volumes et la maturité). Toute PR qui modifierait ce bloc est signalée par `catalog-drift.yml` (read-only, catalog-pr-hygiene R1).*</sub>

Vous préparez un cours ? Les [travaux pratiques qui relient plusieurs familles](#travaux-pratiques-qui-relient-plusieurs-familles) proposent des sujets pour un binôme ou un groupe. Vous pouvez faire comparer deux calendriers sportifs, étudier le prix d’un examen médical ou faire vérifier les sources d’une réponse générée.

## Comment lire ce README

Ce hub se lit de trois façons — choisissez celle qui correspond à ce que vous cherchez, les trois mènent aux mêmes carnets.

- **Par famille** — la section [Vue d'ensemble](#vue-densemble) ouvre sur un tableau « Ce qu'on y apprend » : une ligne par famille, ce qu'elle fait apprendre, et sa porte d'entrée. Les paragraphes qui suivent détaillent chaque famille, ses particularités et ses ponts vers les autres.
- **Par niveau** — la section [Parcours recommandé](#parcours-recommandé) ordonne trois niveaux de difficulté croissante (~30 h, ~60 h, ~120 h+), du premier algorithme de recherche jusqu'aux preuves formelles et aux frontières de la recherche. C'est le fil directeur AIMA : **modéliser et chercher**, puis **élargir**, puis **prouver**.
- **Par thème** — les [parcours thématiques](#parcours-thématiques) (IA classique, IA symbolique, trading, GenAI multimodale…) traversent les niveaux pour une entrée par centre d'intérêt.

**Ce que les nombres de ce hub veulent dire.** Les volumes (carnets par série, maturité) viennent **uniquement** du marqueur `CATALOG-STATUS` ci-dessus, régénéré chaque jour — c'est lui qui fait foi, jamais la prose. Les claims techniques précis (exemples du livre *Hands-On AI Trading*, lake Lean phare par famille, substrats de l'ICT) restent dans la prose parce qu'ils sont stables et vérifiés dans le README de série correspondant : un renvoi explicite est ajouté chaque fois.

**Où sont les preuves.** Les sorties conservées permettent de lire les résultats d’une exécution (la [galerie de rendus](#galerie-de-rendus--un-aperçu-visuel-du-dépôt) en montre quatre), la [parité Python / .NET / Lean](#parité-python--net--lean--différenciant-structurant) indique quels langages on peut rapprocher, et le [pont vers les preuves formelles](#pont-vers-les-preuves-formelles-lean-4--différenciant-coursia) cartographie les lakes Lean 4 branchés sur les carnets.

### Choisir une première séance

Vous pouvez lire les cellules et leurs sorties avant d’installer un noyau. Choisissez ci-dessous un résultat à expliquer. Avant de descendre jusqu’à la sortie, écrivez ce qui devrait changer si vous modifiiez une seule donnée.

| Je veux apprendre à… | Point de départ | Premier essai | Suite du parcours |
|---|---|---|---|
| Trouver une solution sous contraintes | [Les états d’un aspirateur](Search/Part1-Foundations/Search-01-StateSpace.ipynb) | Dessiner les états accessibles en une action, puis chercher un chemin qui nettoie les deux pièces. | [Search](Search/README.md) et [Sudoku](Sudoku/README.md) pour passer du chemin à l’affectation de valeurs. |
| Expliquer une conclusion | [Les facteurs de certitude](SymbolicAI/CLIPS/CLIPS-02-Facteurs-De-Certitude-Python.ipynb) | Repérer les règles qui utilisent la même observation. Que se passe-t-il si deux règles soutiennent la même conclusion ? | [SymbolicAI](SymbolicAI/README.md) pour les justifications et [Probas](Probas/README.md) pour l’inférence à partir d’un modèle probabiliste. |
| Choisir quand les autres choisissent aussi | [Le dilemme du voyageur](GameTheory/GameTheory-02c-Travelers-Dilemma-Python.ipynb) | Calculer ce que rapporte une déclaration inférieure d’une unité à celle de l’autre joueur. | [GameTheory](GameTheory/README.md), puis [apprentissage par renforcement](ML/ApprentissageParRenforcement/README.md) pour les décisions répétées. |
| Mesurer ce qu’un modèle a appris | [Les données et les modèles](ML/DataScienceWithAgents/02-ML-Cours/README.md) | Fixer les observations réservées au test et la règle simple à battre. | [ML](ML/README.md), puis [QuantConnect](QuantConnect/README.md) pour une prévision où la date de disponibilité de chaque donnée compte. |
| Construire un assistant documentaire | [Recherche de passages](GenAI/RAG-et-Memoire-Semantique/01-Hands-On-Grounding.ipynb) | Retrouver la phrase qui justifie la réponse et vérifier qu’elle est accessible au lecteur. | [GenAI](GenAI/README.md) pour l’application, [NLP](NLP/README.md) pour les représentations du texte. |
| Confronter un modèle au phénomène décrit | [L’accès aux équipements](SciencesCalcul/Geographie/SIG-03-Accessibilite-Equipements-Localisation-Python.ipynb) | Comparer les distances à vol d’oiseau et par la route avant de proposer un nouveau site. | [Sciences et calcul](SciencesCalcul/README.md) pour choisir un contrôle indépendant dans chaque discipline. |
| Étudier l’organisation causale d’un réseau | [Le problème de frontière](IIT/IIT-04-Le-Probleme-de-Frontiere-Python.ipynb) | Relever tous les sous-systèmes qui maximisent Φ et comparer avec celui qu’affiche le logiciel. | [IIT](IIT/README.md) pour la structure à un instant donné, [ICT](IIT/ICT-Series/README.md) pour son évolution. |

Pour travailler directement sur une application, les [études de cas](CaseStudies/README.md) précisent les acquis nécessaires à chaque projet. Les [ateliers transversaux](cross-series/README.md) permettent de reprendre une même notion dans un exercice interactif, une application à plusieurs agents ou un protocole d’évaluation.

### De la première lecture au premier résultat

Pour préparer une séance, lisez d’abord la question et la dernière figure du carnet. Essayez de dire à voix haute ce que représente un point de cette figure. Une grille résolue, une case bien prédite et la moyenne des temps sur une famille de grilles peuvent toutes donner lieu à une courbe intitulée « performance ». Chacune appelle une expérience différente.

Revenez ensuite à la cellule qui construit les données. Repérez la partie que vous pouvez changer sans réécrire le programme. Dans un premier travail en binôme, l’un des lecteurs propose ce qui devrait arriver si l’on modifie cette entrée. L’autre cherche dans les sorties une observation qui pourrait lui donner tort. Une fois la prédiction écrite, exécutez la variante si votre environnement le permet. Sinon, cherchez si un autre carnet a déjà fait varier ce paramètre.

| Pour poursuivre la séance | Choix de parcours | Trace à rendre |
|---|---|---|
| Comparer deux implémentations | [Solveurs de Sudoku](Sudoku/README.md) ou [calculs financiers en C#](QuantConnect/CSharp/README.md) | Une entrée commune, les deux résultats et la première étape où leurs représentations diffèrent. |
| Comprendre une approximation | [Marches aléatoires](Probas/Applications/README.md) ou [méthodes numériques en physique](SciencesCalcul/Physique/README.md) | La grandeur de référence, l’erreur observée et ce qui change quand on allonge la simulation ou affine le maillage. |
| Examiner une hypothèse | [Inférence causale](Probas/Causalite/README.md) ou [règles de droit](SciencesCalcul/Droit/README.md) | Deux hypothèses explicites, la conclusion obtenue sous chacune et l’information qui permettrait de choisir. |
| Lire une preuve | [A*](Search/search_lean/README.md), [propagation](Sudoku/sudoku_lean/README.md) ou [Kelly](QuantConnect/kelly_lean/README.md) | L’énoncé, un exemple qui satisfait ses hypothèses et une modification qui sort de son domaine. |

## Vue d'ensemble

| Famille | Ce qu'on y apprend | Porte d'entrée |
|---|---|---|
| **GenAI** | Générer des médias (image, audio, vidéo, texte) avec des modèles hébergés localement ou accessibles par API — donc comprendre leurs coûts et leurs limites — jusqu'à l'orchestration Semantic Kernel et le développement assisté avec [Vibe-Coding](GenAI/Vibe-Coding/README.md). Étudier l’évaluation et la sécurité des agents. | [GenAI](GenAI/README.md) |
| **QuantConnect** | Le ML appliqué aux marchés : du premier backtest à une discipline de validation (walk-forward, multi-seed, coûts) sans laquelle tout résultat est une illusion. | [QuantConnect](QuantConnect/README.md) |
| **SymbolicAI** | Formaliser des règles dans CLIPS, confronter des arguments, interroger un graphe de connaissances, planifier une action et vérifier une propriété avec SMT ou Lean. Applications aux contrats exécutables. | [SymbolicAI](SymbolicAI/README.md) |
| **Search** | Explorer un espace d’états, propager des contraintes avec CP-SAT, combiner des métaheuristiques. Déterminer ce qui garantit le coût d’une solution. | [Search](Search/README.md) |
| **Probas** | Comparer Infer.NET et PyMC sur des modèles communs, identifier un effet causal puis décider sous incertitude, jusqu’aux bandits et à l’indice de Gittins. | [Probas](Probas/README.md) |
| **Sudoku** | Résoudre par retour arrière, contraintes ou réseaux de neurones. Évaluer les règles de propagation, les corpus et le transfert à des grilles inédites. | [Sudoku](Sudoku/README.md) |
| **Complexity** | Faire **tourner** les textes fondateurs de la complexité (machines comptées pas à pas, permanente, BosonSampling) et sonder Mathlib. | [Complexity](SciencesCalcul/Informatique/Complexity/README.md) |
| **Information et calcul** | Le socle « mesurer, coder, compresser, protéger » : information, compression, signal, cryptographie. | [Informatique](SciencesCalcul/Informatique/README.md) |
| **Physique** | Des modèles aux **calculs vérifiables** : lois de conservation, symétries, intégrales et information quantique, contrôlés par des voies de calcul indépendantes. | [Physique](SciencesCalcul/Physique/README.md) |
| **NLP** | Du mot aux modèles du langage : étiquetage, n-grammes, CRF, grammaires probabilistes et représentations — sur CPU, sans clé d'API. | [NLP](NLP/README.md) |
| **SciencesCalcul** | Passer d'une question scientifique à un calcul contrôlable : mathématiques, physique, biologie, informatique, droit et géographie. | [SciencesCalcul](SciencesCalcul/README.md) |
| **GameTheory** | Étudier les équilibres et les jeux combinatoires, puis la coopération, les institutions, le choix social en Lean et l’apprentissage entre agents. | [GameTheory](GameTheory/README.md) |
| **ML** | Le ML classique sans folklore, avec ses **jumeaux de parité** Python (sklearn) ⇄ .NET (ML.NET) ; sous ML, l'apprentissage par renforcement (RL) : Stable-Baselines3, Gym, et un arc *from scratch* en PyTorch jusqu'à GRPO. | [ML](ML/README.md) · [RL](ML/ApprentissageParRenforcement/README.md) |
| **CaseStudies** | Des études de cas interdisciplinaires où plusieurs séries convergent sur un même problème. | [CaseStudies](CaseStudies/README.md) |
| **IIT** | Calculer Φ sur un réseau, en déplacer les frontières, puis comparer les trajectoires et les indicateurs d’émergence causale. | [IIT](IIT/README.md) · [ICT](IIT/ICT-Series/README.md) |
| **cross-series** | Annexe transversale : des projets capstones qui rejouent plusieurs séries sur une application de bout en bout. | [cross-series](cross-series/README.md) |

### Les familles en détail

**[GenAI](GenAI/README.md)** — Produire une leçon permet de parcourir la génération de texte, d’images (SDXL, Flux, Qwen), de voix, de livres audio et de vidéos. Le [guide d’environnement](GenAI/00-GenAI-Environment/README.md) distingue les modèles hébergés sur une infrastructure locale et ceux que l’on interroge par API. Pour un assistant, commencez par la [recherche de passages](GenAI/RAG-et-Memoire-Semantique/README.md). Faites ensuite varier la consigne et les outils avec Semantic Kernel. Si l’erreur persiste alors que le bon passage est fourni, les parcours d’adaptation par LoRA et de post-entraînement donnent des moyens d’étudier ce que changent les paramètres. Les [études de cas étudiantes](GenAI/CaseStudies/README.md) et les ateliers Claude Code et Roo Code remettent ces choix à l’épreuve dans une application.

**[QuantConnect](QuantConnect/README.md)** — Le ML appliqué à un domaine qui ne pardonne pas : les marchés. Un cours Python progressif mène du premier backtest à un portefeuille de stratégies cataloguées (cf. breakdown `QuantConnect` du marqueur et l'inventaire [`docs/qc/qc-strategies-status.md`](../docs/qc/qc-strategies-status.md) pour la classification 4-types + statut best-guess de chaque projet). Les algorithmes emblématiques — GARCH, Kelly, ensembles — y côtoient les exemples du livre *Hands-On AI Trading*, rattachés aux notebooks et aux projets de la série dans l'[inventaire du livre](QuantConnect/BOOK_MAPPING.md), qui donne le statut de chaque exemple. Conservez les fenêtres de validation chronologique, les graines et les coûts avec chaque résultat. Dans le [pipeline d’entraînement](QuantConnect/ML-Training-Pipeline/README.md), le Decision Transformer disposait initialement d’une information sur les rendements futurs. Une fois cette fuite corrigée, les échelons L1 à L5 du protocole causal portent le verdict `NO BEATS`. Les autres tâches, dont la prévision de volatilité, ont leurs propres comparateurs. Les [expériences C#](QuantConnect/CSharp/README.md) donnent des références indépendantes pour la valorisation et la validité des backtests.

**[SymbolicAI](SymbolicAI/README.md)** — Le choix d’une représentation décide de ce que l’on pourra conclure. [CLIPS](SymbolicAI/CLIPS/README.md) distingue le flou d’un prédicat de l’incertitude d’un fait. Tweety traite les objections et [Argument Analysis](SymbolicAI/ArgumentAnalysis/README.md) montre ce qu’une extraction automatique peut oublier du débat initial. Avec RDF et SPARQL, on interroge des relations explicites. Avec PDDL, on décrit des actions possibles. Les solveurs SMT, les essais de contrats Solidity sur réseau de test et les preuves Lean vérifient chacun une propriété à préciser. Pour passer du calcul à la preuve, partez de [SymPy](SymbolicAI/SymPy/README.md), puis choisissez dans [Lean](SymbolicAI/Lean/README.md) une formalisation, du Jeu de la Vie aux questions de Kochen et Specker ou aux travaux de Grothendieck.

**[Search](Search/README.md)** — Comment trouver un trajet sans examiner tous les chemins ? Des algorithmes classiques (BFS, A*, Minimax, MCTS) à la programmation par contraintes (CP-SAT) et aux métaheuristiques, la série déroule un fil unique — réduire l'espace de recherche — et le confronte à des applications réelles adaptées de projets étudiants (cf. [Search/Part3-Cas-pratiques](Search/Part3-Cas-pratiques/) pour l'inventaire à jour — NQueens, planification d'infirmiers, ordonnancement d'atelier, VRP logistique, génération procédurale de niveaux, etc.). Les [frontières de la recherche](Search/Part5-Frontieres/README.md) demandent ensuite si un témoin suffit. Un tableau couvrant prouve qu’une taille est réalisable. Écarter toutes les tailles inférieures demande une borne.

**[Probas](Probas/README.md)** — Sur le trajet d’un cycliste, [Infer.NET](Probas/Infer/README.md) propage des messages dans un graphe de facteurs en C#. [PyMC](Probas/PyMC/README.md) permet d’examiner en Python les tirages d’une chaîne de Monte-Carlo. Les deux parcours partagent des modèles et proposent aussi des détours propres à chaque moteur. Les [fondations](Probas/Fondations/README.md) expliquent la précision de l’approximation. Les [applications](Probas/Applications/README.md) la confrontent à des résultats connus. [Causalité](Probas/Causalite/README.md) étudie les effets d’une intervention. En [théorie de la décision](Probas/DecisionTheory/README.md), l’utilité espérée de von Neumann et Morgenstern conduit à la valeur de l’information, puis aux bandits, à l’indice de Gittins et à l’échantillonnage de Thompson. Les compagnons Lean explicitent les hypothèses des résultats sur l’utilité et l’indice.

**[Sudoku](Sudoku/README.md)** — Les indices restent fixes pendant que changent les représentations. Le retour arrière explore des choix, Dancing Links couvre des obligations, la propagation élimine des candidats. Sur le versant neuronal, les réseaux convolutifs et les perceptrons multicouches se comparent à budget de paramètres voisin. Pour interpréter une réussite, distinguez les chiffres corrects des grilles entièrement résolues. Les [audits de corpus](Sudoku/Sudoku-20-CorpusAudit-Python.ipynb) et la [recherche de programmes](Sudoku/Sudoku-24-AlexNot-BudgetComparison-Python.ipynb) examinent enfin ce qui se transfère à d’autres grilles.

**[Complexity](SciencesCalcul/Informatique/Complexity/README.md)** — Série d'hommage aux fondateurs et aux moments fondateurs de la théorie de la complexité : chaque notebook prend un texte fondateur et le **fait tourner** — machines de Turing construites pas à pas avec comptage exact des pas, algorithme online implémenté, permanente confrontée au déterminant en opérations comptées et chronos encadrés (le BosonSampling d'Aaronson–Arkhipov, avec la formule de Ryser réemployée du Sudoku) — puis sonde l'état de Mathlib : ce qui y existe, ce qui manque, et pourquoi.

**[Information et calcul](SciencesCalcul/Informatique/README.md)** — Le hub qui rassemble les séries sœurs qui nourrissent les séries d'IA : théorie de l'information et codage, compression, traitement du signal, cryptographie — et les séries Complexity et Compression, désormais rattachées au hub. C'est le socle théorique « mesurer, coder, compresser, protéger l'information » sur lequel repose le calcul. Modèle : [SymbolicAI](SymbolicAI/README.md).

**[Physique](SciencesCalcul/Physique/README.md)** — Des calculs dont on peut examiner les hypothèses, les références et les limites. La famille part de lois de conservation, de symétries, d'intégrales et d'états quantiques, et distingue explicitement ce qu'établissent une solution analytique, une identité symbolique, une simulation et la reproduction d'un résultat publié. Plusieurs carnets ont un jumeau C# — parfois Rust — qui refait le calcul sans bibliothèque externe : une seconde implémentation sans code commun, donc un contrôle de plus (cf. [SciencesCalcul/Physique/README.md](SciencesCalcul/Physique/README.md), section « Comment lire ce README »).

**[NLP](NLP/README.md)** — Le traitement automatique des langues, du mot aux modèles. La série part des tokens, lemmes, catégories et dépendances, puis construit n-grammes et lissages, CRF, grammaires probabilistes (CYK) et représentations vectorielles — sur de petits corpus où l'on peut suivre les calculs et examiner les erreurs phrase par phrase, sans clé d'API. Série **plate** assumée : la numérotation continue ordonne la progression, les approfondissements vivent dans les carnets.

**[SciencesCalcul](SciencesCalcul/README.md)** — Six portes disciplinaires — mathématiques, physique, biologie, informatique, droit et géographie — réunies par une même exigence : dire ce qu'un calcul établit. Les disciplines restent distinctes (un calcul exact, une simulation et une preuve ne répondent pas à la même question), et les rapprochements entre portes se lisent dans les approfondissements du README de série.

**[GameTheory](GameTheory/README.md)** — Que devient l’optimisation quand les autres aussi optimisent ? Après les jeux combinatoires, le minimax et les équilibres, les [dynamiques](GameTheory/Dynamics/README.md) étudient comment une conduite se répand. Les [coalitions](GameTheory/Coalitions/README.md) demandent ce qu’un groupe peut obtenir seul, le [choix social](GameTheory/SocialChoice/README.md) comment agréger des préférences ou attribuer des places. Les preuves sur Arrow et Sen et les travaux sur la valeur de Shapley accompagnent deux branches distinctes. Avec OpenSpiel et le [parcours multi-agent](GameTheory/GameTheory-17-MultiAgent-RL/README.md), l’apprentissage dépend de ce que les autres joueurs laissent observer.

**[ML](ML/README.md)** — Le machine learning classique, sans folklore : tutoriels ML.NET (classification, régression, clustering) côté C#, agents Python pour la data science côté Python — et des **jumeaux de parité** notebook par notebook (évaluation sklearn ⇄ ML.NET, export ONNX skl2onnx ⇄ OnnxTransformer) qui font toucher du doigt ce que les deux écosystèmes partagent et ce qui les distingue. La série [Apprentissage symbolique](ML/ApprentissageSymbolique/README.md) y apprend à partir d’exemples et de connaissances de départ (ILP, automates, neuro-symbolique). La série [Apprentissage par renforcement](ML/ApprentissageParRenforcement/README.md) y apprend à décider par l'expérience (Stable-Baselines3, Gym, puis un arc *from scratch* jusqu'à GRPO). C'est le socle de méthode sur lequel GenAI et QuantConnect construisent.

**[RL](ML/ApprentissageParRenforcement/README.md)**, rangée sous [ML](ML/README.md) — Apprendre en agissant : Stable-Baselines3, environnements Gym — et un arc *from scratch* en PyTorch pur qui reconstruit DQN, PPO, SAC puis **GRPO**, l'algorithme critic-free de DeepSeek-R1, avec des expériences pédagogiques sur CPU. Avec, en fil rouge, l'évaluation honnête de ce que valent réellement les politiques apprises.

**[CaseStudies](CaseStudies/README.md)** — Le diagnostic médical, la planification oncologique et le réseau électrique intelligent confrontent plusieurs méthodes dans une même application. Le quatrième cas porte sur l’audit d’un algorithme. Le [prototype de boucle révisable](CaseStudies/05-Boucle-Revisable-Python.ipynb) prolonge le travail en demandant à quelles conditions revenir sur une décision.

**[IIT](IIT/README.md)** — PyPhi calcule l’intégration d’un réseau dont on a fixé la frontière et les transitions. L’interprétation de Φ comme mesure de la conscience reste une hypothèse. [ICT](IIT/ICT-Series/README.md) suit l’évolution des états et compare plusieurs descriptions du même système. Le tri auto-organisé illustre l’émergence causale à plusieurs échelles (Hoel). La réaction-diffusion de Gray–Scott, les stratégies d’Axelrod et le Jeu de la Vie donnent d’autres dynamiques à confronter. Pour ce dernier, distinguez les mesures de calibration ([#5726](https://github.com/jsboige/CoursIA/issues/5726)) des preuves sur le moteur de calcul. Dans GOL-07, le théorème de marge de Hashlife reste à compléter.

Les [lentilles](IIT/ICT-Series/lentilles/README.md) permettent de retrouver dans les activations d’un transformer des caractéristiques extraites par autoencodeur parcimonieux. L’étude de la diffusion et de l’activation d’un espace de travail (`ict/workspace.py`) rapproche les prédictions d’IIT et de la théorie de l’espace de travail global. Suivez la même idée d’intervention, `do(·)` de Pearl, depuis les raisonnements de Tweety jusqu’aux graphes d’Infer.NET, aux modèles PyMC et aux expériences d’ICT. Repérez chaque fois le mécanisme que l’intervention remplace.

**[cross-series](cross-series/README.md)** (projets-capstones) — Annexe transversale, distincte des familles ci-dessus : non pas une famille de notebooks supplémentaire, mais des **projets capstones** qui rejouent plusieurs séries sur une même application de bout en bout (ex. [`matching-cv`](cross-series/matching-cv/) : appariement CV ↔ poste par mots-clés, embeddings sémantiques et appariement stable de Gale-Shapley, mobilisant ML, GenAI et GameTheory).

### Pourquoi une même matière apparaît à plusieurs endroits

Un cursus de recherche opérationnelle peut conduire directement des contraintes aux affectations. Un cursus d’économie peut arriver à la même affectation par la théorie des jeux. Dans [Search](Search/README.md), vous cherchez à minimiser un coût. Dans le [projet sur l’affectation](GameTheory/assignment_lean/README.md), vous vérifiez que deux listes de valeurs suffisent à certifier ce coût. Dans les [appariements sous quotas](GameTheory/SocialChoice/ChoixSocial-13-Acceptation-Differee-Quotas-Parcoursup-Python.ipynb), les candidats et les formations ont des préférences. Une réponse de coût minimal pourrait déplaire à deux partenaires qui préféreraient se retrouver. Le point d’arrivée du premier cours devient ainsi l’exemple de départ du suivant.

La disposition des dossiers suit la question enseignée. [Apprentissage symbolique](ML/ApprentissageSymbolique/README.md) rejoint ML parce qu’on y apprend une hypothèse à partir d’exemples et de connaissances. Pour appliquer une règle déjà écrite, revenez aux [systèmes à règles](SymbolicAI/CLIPS/README.md). [Le renforcement](ML/ApprentissageParRenforcement/README.md) appartient lui aussi à ML. Le choix de l’agent modifie les observations qui serviront à l’entraîner. Quand d’autres agents apprennent en même temps, le passage à [GameTheory](GameTheory/README.md) permet de décrire ce que chacun observe des autres.

De même, [Lean](SymbolicAI/Lean/README.md) est le bon départ pour lire un but, choisir une tactique et examiner les dépendances d’une preuve. Pour étudier les automorphismes, le calcul matriciel ou une construction géométrique, entrez par les [mathématiques](SciencesCalcul/Mathematiques/README.md). Vous y trouverez des calculs préparatoires et les liens vers les projets formels, y compris ceux qui sont restés dans le parcours Lean.

### Progression pédagogique

```text
GenAI
├── 00-GenAI-Environment/ - Setup Docker, GPU, services
├── Image/ - Génération d'images (SDXL, Qwen, Flux)
├── Audio/ - STT, TTS, music, pipeline audiobook FishAudio S2-Pro
├── Video/ - Génération vidéo, animation
├── Texte/ - LLMs, RAG, reasoning, arc agentique + test-time compute
├── SemanticKernel/ - SDK Microsoft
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
├── CLIPS/ - Règles et facteurs de certitude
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
└── DecisionTheory/ - DecInfer et DecPyMC, utilité, Gittins, Thompson et decision_theory_lean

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
├── Coalitions/, Dynamics/ et Metajeux/ - Partage des gains, évolution des comportements et transformations des jeux
├── GameTheory-17-MultiAgent-RL/ - Apprentissage et information privée
├── SocialChoice/ - Arrow, Sen, Condorcet (Lean 4)
├── Metajeux/ et gateway/ - Transformations et service de calcul du regret
└── Projets Lean - game_theory_lean, conway_cgt_lean, minimax_lean, assignment_lean, asymmetric_information_lean, lean_game_defs et lean_game_defs_ext (lakefile.toml), social_choice_core_lean et référence externe social_choice_lean_peters sous SocialChoice/

ML
├── ApprentissageParRenforcement/ - RL-01..20 : DQN, PPO, SAC, GRPO (DeepSeek-R1) from scratch + PostTraining/ (rlpt_*)
├── ApprentissageSymbolique/ - ILP, neuro-symbolique, KG-LLM, automates (L*)
├── ML.Net/ - Tutoriels ML.NET C# (classification, régression, clustering)
└── DataScienceWithAgents/ - Agents Python sklearn + ONNX jumeaux

CaseStudies
├── Audit-Algorithme/ - Étudier le comportement d’un algorithme
├── Diagnostic-Medical/ - LLM-assisted diagnosis
├── Planification-Oncologie/ - Planification oncologique
└── Reseau-Electrique-Intelligent/ - Optimisation énergétique

IIT
├── ICT-Series/ - Trajectoires, animats, complexité intégrée, lentilles, corpus et traces
├── iit_lean/ - Intégration par coupes et diffusion de la parité
└── (à plat) - PyPhi, regroupements, frontières, théories, preuves et substrat récurrent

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
| **GameTheory / SocialChoice** | ![Théorème d’Arrow pour l’agrégation des ordres sur un domaine non restreint avec au moins trois options. Aucun classement social ne satisfait Pareto+IIA+Non-dictature simultanément. Grille des verdicts — Borda=Pareto✓+IIA✗+Non-dictature✓, Pluralité=Pareto✓+IIA✗+Non-dictature✓, Dictature=Pareto✓+IIA✓+Non-dictature✗. Vert = SATISFAIT, Rouge = VIOLÉ.](GameTheory/SocialChoice/assets/readme/sc-arrow.png) | **Théorème d'impossibilité d'Arrow** (Arrow 1951) — pour au moins trois options et un ensemble fini d’électeurs, agréger tous les profils d’ordres en un ordre collectif ne permet pas de satisfaire simultanément Pareto, l’indépendance des options non pertinentes et la non-dictature. La figure montre la grille des verdicts (systèmes × axiomes), chaque violation étant marquée en rouge. | [`Arrow.lean`](GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/Arrow.lean) (sibling [`Arrow_en.lean`](GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/Arrow_en.lean)) — 0 `sorry`, énoncé prouvé mécaniquement. |
| **IIT / ICT-Series** | ![Morphogenèse générative par réaction-diffusion Gray-Scott (Pearson 1993) : gauche = germe localisé à t=0, droite = motif auto-entretenu à t=6000 (structure=0.0095, ~25 taches sur fond noir). Heatmap dark-field + colormap hot.](IIT/ICT-Series/assets/readme/ict9-gray-scott.png) | **Morphogenèse Gray-Scott** : à partir d'un germe localisé, la réaction-diffusion engendre spontanément un **attracteur de forme** stable, point de départ de la mesure de *repair_gain* par ablation contrefactuelle `do(·)`. | Expérience numérique. Pour la comparer à [ICT-15](IIT/ICT-Series/ICT-15-IntegratedComplexity/README.md), vérifiez les paramètres. Le régime de Gray–Scott peut aussi rester plat. |
| **GameTheory (CooperativeGames)** | ![Simplexe triangulaire 3 firmes (A,B,C) avec v(N)=9. Hexagone vert = Core du jeu, étoile rouge = valeur de Shapley au centroïde (3,3,3). Les sommets dépendent des valeurs attribuées aux coalitions.](GameTheory/assets/readme/gt15-shapley.png) | **Core vs Valeur de Shapley** (Shapley 1953, Gillies 1953) — dans [le jeu d’économies d’échelle](GameTheory/GameTheory-15-CooperativeGames-Python.ipynb), la valeur d’un groupe est le carré de sa taille. Chacun doit recevoir au moins 1 et chaque paire au moins 4 sur un total de 9. On obtient l’hexagone du cœur et, par symétrie, le partage de Shapley (3, 3, 3). | [`game_theory_lean/CooperativeGames/Shapley.lean`](GameTheory/game_theory_lean/CooperativeGames/Shapley.lean) (sibling `_en.lean`) — 0 `sorry`, résultat prouvé. |
| **GameTheory (MARL)** | ![CFR (Counterfactual Regret Minimization) sur le poker de Kuhn (K/Q/J) : gauche = convergence de l'utilité espérée vers Nash = −0.0556 sur 10 000 itérations (courbe rouge = moyenne mobile qui s'approche de la ligne verte pointillée Nash), droite = stratégies J1 par carte (étoiles noires = Nash théorique, barres colorées = CFR réel).](GameTheory/assets/readme/gt13-cfr.png) | **CFR sur le poker de Kuhn** (Zinkevich et al., 2007). Les courbes sur 10 000 itérations se rapprochent de la valeur de référence −1/18. | Le [projet sur les jeux](GameTheory/game_theory_lean/) permet d’étudier les définitions de l’équilibre. La figure montre une convergence numérique sur cette exécution. |

Les **MANIFEST** correspondants ([GameTheory/assets/readme/MANIFEST.md](GameTheory/assets/readme/MANIFEST.md), [SocialChoice/assets/readme/MANIFEST.md](GameTheory/SocialChoice/assets/readme/MANIFEST.md), [ICT-Series/assets/readme/MANIFEST.md](IIT/ICT-Series/assets/readme/MANIFEST.md)) documentent chaque PNG : *Description visuelle* (audit vision MiniMax M3, juillet 2026), *Alt-text français*, *Contenu réel vérifié* par lecture directe, *Ce qui n'est PAS dans la figure*. La doctrine est connue : une figure README décrit ce qu'on voit réellement, pas ce qu'on voudrait y voir.

Pour lire la galerie en cours, donnez à chaque groupe une figure sans sa dernière colonne. Demandez quelle affirmation pourrait être prouvée et quelle partie resterait à mesurer. Dans l’exemple du cœur, les six côtés de l’hexagone viennent des contraintes sur les joueurs seuls et sur les paires. Pour le poker, la valeur théorique sert à lire la courbe. Montrer que l’algorithme s’en approche sur une exécution et borner son regret dans le cas général demandent des arguments différents.

## Parité Python / .NET / Lean — différenciant structurant

Python et C# permettent souvent de refaire un raisonnement dans deux écosystèmes. Certains parcours proposent aussi une version Rust. La colonne Lean signale une formalisation à lire avec le carnet. Pour comparer deux implémentations, vérifiez le modèle, les entrées, la règle de mesure et, pour une simulation, le générateur aléatoire.

| Famille | Python | C# / .NET | Rust | Lean 4 | Note |
|---------|:---:|:---:|:---:|:---:|------|
| GenAI | ● | ◐ | ◐ | — | Semantic Kernel, gouvernance des agents, Aspire et intégrations .NET |
| QuantConnect | ● | ◐ | — | ◐ | Moteur LEAN, valorisation et validité des backtests en C#, preuve de Kelly en Lean 4 |
| SymbolicAI | ● | ◐ | ◐ | ● | Tweety, Z3, RDF, contrats, preuves sur Conway et Grothendieck |
| Search | ● | ● | ◐ | ◐ | Contraintes, recherche de chemins et projet de preuve sur A* |
| Probas | ● | ● | — | ◐ | Infer.NET et PyMC, utilité et indice de Gittins |
| Sudoku | ● | ● | ◐ | ◐ | Retour arrière, couverture exacte, propagation et audit des corpus |
| Complexity | ● | ◐ | ◐ | ◐ | Machines, Ryser et busybeaver_lean |
| GameTheory | ● | ◐ | ◐ | ● | OpenSpiel, stratégies multi-agents, choix social et coopération |
| ML | ● | ● | ◐ | ◐ | ML.NET (tutoriels) + jumeaux Python (sklearn, ONNX) + apprentissage symbolique (ILP, automates ; jumeaux C#) + apprentissage par renforcement (RL-01..20 ; jumeaux C#) + `learning_theory_lean` |
| CaseStudies | ● | ◐ | — | — | Version C# du réseau électrique intelligent |
| IIT / ICT | ● | ◐ | ◐ | ◐ | PyPhi, jumeaux C# et preuve relationnelle dans iit_lean |
| Informatique | ● | ● | ◐ | ◐ | Python et jumeaux C# ; `Compression_lean` et `busybeaver_lean` |
| Physique | ● | ● | ◐ | ◐ | Constructeur et formalisation d’énumération dans Chaines |
| NLP | ● | ● | — | — | La plupart des carnets Python ont leur jumeau C# |
| SciencesCalcul | ● | ◐ | ◐ | ◐ | Biologie, mathématiques, physique, informatique et autres applications |

● indique un parcours largement développé dans le langage, ◐ une présence ciblée et — une voie non signalée dans cette carte. Le README de chaque série précise les variantes effectivement disponibles.

Cette structure permet au lecteur de **basculer d'un écosystème à l'autre** sur un même concept sans repartir de zéro — c'est précisément le pont pédagogique que les parcours recommandés exploitent. La parité n'est pas un vœu : elle a été construite **jumeau par jumeau** — même problème, même pédagogie, deux écosystèmes — au fil de campagnes systématiques (marathon CSP #4956, twins ML, MARL C#), chaque jumeau étant exécuté de bout en bout avant d'entrer au catalogue.

## Un dépôt vivant — maintenu par une flotte d'agents

CoursIA a une particularité assumée, qui fait partie de ce qu'il enseigne : son développement et sa maintenance quotidienne sont assurés par une **flotte d'agents IA coordonnée multi-machines** (Claude Code), sous revue humaine. Concrètement :

- le **catalogue** ([`COURSE_CATALOG.generated.md`](../COURSE_CATALOG.generated.md)) est régénéré chaque jour par l'automatisation — c'est lui qui fait foi sur les volumes et la maturité, jamais la prose ;
- les sorties enregistrées, les journaux de rejeu (Papermill ou nbconvert) et les revues permettent de retrouver ce qui a été exécuté et dans quelles conditions,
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

**Deuxième séance.** Reprenez le calendrier comme un problème de [contraintes temporelles](Search/Part2-CSP/CSP-08-Temporal-Python.ipynb). Un groupe soumet une solution. L’autre reçoit uniquement les besoins, les affectations et les règles de repos. Faites-lui retrouver le premier conflit ou recalculer la valeur obtenue. Si les deux groupes sont d’accord, demandez ce qui manque encore pour exclure un meilleur calendrier. Le guide de [recherche](Search/README.md) explique comment lire l’écart entre une solution réalisable et une borne.

### Donner un prix à une mesure puis laisser les acteurs réagir

En [souscription d’assurance](Probas/DecisionTheory/Actuariat/Actuariat-05-Valeur-Info-Souscription-Python.ipynb), calculez le gain moyen d’un examen avant et après son coût. Passez ensuite au [bilan de l’assureur](GameTheory/GameTheory-17-MultiAgent-RL/GameTheory-17f-Market-to-Balance-Sheet-Python.ipynb). Lorsque les tarifs changent, qui accepte encore le contrat ? Présentez deux calculs séparés, le premier à population fixée, le second sur la population qui décide de souscrire.

**Variante séquentielle.** Autorisez une seconde observation, dont le prix et la fiabilité sont connus. Avec [les décisions en information partielle](Probas/DecisionTheory/DecPyMC/DecPyMC-07c-POMDP-Python.ipynb), écrivez ce que l’on sait après chaque réponse du premier test. Une seconde mesure peut être précieuse dans une branche et inutile dans l’autre. Avec [l’information asymétrique](GameTheory/asymmetric_information_lean/README.md), examinez ensuite si l’assuré et l’assureur disposent des mêmes renseignements au moment du choix.

### Faire vérifier une réponse par un autre lecteur

Le [graphe du cursus](SymbolicAI/SemanticWeb/SW-11d-CurriculumGraph-Python.ipynb) permet de retrouver la série à laquelle appartient un carnet. Posez la même question à un [assistant documentaire](GenAI/Plateformes-Conversationnelles/Open-WebUI/00-Tour-Plateforme/README.md). Donnez à un camarade la requête, le chemin dans le graphe et le passage cité. Demandez-lui de reproduire la réponse avec son propre compte, puis de distinguer une erreur dans les données, une erreur de génération et un problème de droits.

**Variante avec droits de lecture.** Faites répondre l’assistant à partir de deux versions d’une fiche puis ouvrez la citation avec le compte de l’élève. Les [plateformes conversationnelles](GenAI/Plateformes-Conversationnelles/README.md) permettent de distinguer la recherche d’un passage, l’autorisation d’y accéder et la restitution de son contenu. Rédigez une vérification qui échouerait si le texte réservé était transmis.

### Étudier le passage d’un signal à une décision

1. Dans [le traitement du signal](SciencesCalcul/Informatique/README.md), choisissez la fréquence d’échantillonnage et montrez ce qui serait perdu si vous la diminuiez.
2. Dans [les modèles du neurone](SciencesCalcul/Biologie/Neurones/Neurones-03-Signaux-et-Complexite-Python.ipynb), comparez deux mesures de la richesse d’une trace sur des signaux simulés. Retrouvez l’essai sur lequel elles se séparent.
3. Dans [les trajectoires causales](IIT/ICT-Series/README.md), conservez le système et changez la manière de décrire son état. Cherchez si l’observation résumée suffit à anticiper la transition suivante.
4. Si vous voulez agir à partir de cette observation, ouvrez [les environnements de renforcement](ML/ApprentissageParRenforcement/README.md). Précisez l’action disponible et le délai qui sépare la décision du retour reçu.

Ces carnets emploient des données différentes. Le travail de synthèse consiste à dessiner pour chaque expérience la suite des opérations allant du phénomène à l’observation, puis à la décision. Indiquez sur les quatre dessins l’endroit où deux situations distinctes peuvent devenir impossibles à distinguer.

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
        N2a["GenAI<br/>médias locaux ou par API"]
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

Ces niveaux décrivent des chemins possibles dans le catalogue. Pour un cours court, choisissez une question de fondations et une seule application. Pour un semestre, revenez plusieurs fois au même cas en changeant le type de réponse attendu. Un solveur qui rend un planning valide en début de semestre peut devenir, à la fin, l’objet d’un audit de coût, de stabilité ou d’équité. La galerie et les tableaux de langages permettent de choisir une extension sans imposer l’installation de tous les outils.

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

1. **[SymbolicAI / Lean](SymbolicAI/Lean/README.md)** - preuves formelles Lean 4 (Kochen-Specker, hommages à Grothendieck et Conway) + **[SymbolicLearning](ML/ApprentissageSymbolique/README.md)**, rangée sous [ML](ML/README.md) (ILP, neuro-symbolique, automates L\*).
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
| **SymbolicAI** (SC) | `erc20_lean` | Préservation de la somme des soldes égale à l’offre totale dans le modèle ERC-20 (cf. `#4047`) | SmartContracts/Erc20 |
| **Search** | `search_lean` | Consistance + heuristique admissible = optimalité (cf. `#4048`) | Search-3 (A*) + Search-03d, Part1-Foundations |
| **Probas** | `decision_theory_lean/VNM` | Axiomes VNM ⇔ utilité espérée (cf. `#4049`) | DecisionTheory/DecInfer-01..02 (VNM) + DecInfer-07b (Gittins) |
| **QuantConnect** | `kelly_lean` | Kelly `g(f) ≤ g(f*)` + unicité (cf. `#4052`) | QuantConnect QC-Py-10 Risk Management |
| **GameTheory** | [social_choice_core_lean](GameTheory/SocialChoice/social_choice_core_lean/) et [game_theory_lean](GameTheory/game_theory_lean/) | Impossibilité d’Arrow et coopération (Bondareva–Shapley, #4365) | [Choix social](GameTheory/SocialChoice/README.md) et [coalitions](GameTheory/Coalitions/README.md) |
| **Sudoku** | [sudoku_lean](Sudoku/sudoku_lean/README.md) | Conservation des solutions lors d’éliminations de candidats | [Propagation](Sudoku/Sudoku-19-Lean-Propagation-Lean.ipynb) |
| **IIT** | [iit_lean](IIT/iit_lean/README.md) | Coupes de l’image, parité, dynamique | [Intégration et simplicité](IIT/IIT-09-Capstone-Integre-et-Trivial-Lean.ipynb) |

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

### Préparer une comparaison entre langages

- **Même problème, deux calculs exacts.** Pour [la programmation par contraintes](Search/Part2-CSP/README.md), comparez d’abord les règles et la valeur de l’objectif. Deux solutions différentes peuvent atteindre le même optimum.
- **Même modèle, deux moteurs d’inférence.** Pour [le trajet du cycliste](Probas/README.md), rapprochez les distributions prédites avant d’aligner les étiquettes des composantes du mélange.
- **Même mesure, deux protocoles.** Pour [l’évaluation d’un classifieur](ML/README.md), vérifiez la partition des exemples, la classe positive et le seuil. Pour les [stratégies de marché](QuantConnect/README.md), ajoutez les dates, les instruments accessibles et les frais.
- **Même idée, un programme et un théorème.** Pour [l’intégration par coupes](IIT/iit_lean/README.md), écrivez la propriété relationnelle étudiée en Lean avant de revenir au nombre calculé dans PyPhi. Les deux approches n’emploient pas la même définition de l’intégration.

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
