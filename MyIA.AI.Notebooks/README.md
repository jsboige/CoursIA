<a id="myiaainotebooks---ecosysteme-de-notebooks-coursia"></a>

# MyIA.AI.Notebooks — guide des parcours de CoursIA

Ce guide sert à ouvrir des carnets : choisir une première séance, suivre une progression, préparer un cours ou des travaux pratiques, comparer des langages, passer d'un calcul à une preuve. La [page d'accueil du dépôt](../README.md) présente chaque série et ses résultats ; elle explique aussi [l'installation, série par série](../README.md#installation-par-série). Ici, vous trouverez ce qu'elle ne dit pas : par quel carnet entrer, quoi faire faire à un groupe, quelle erreur éviter.

Selon votre parcours, vous résoudrez un problème sous contraintes, raisonnerez dans l'incertitude, entraînerez et déploierez des modèles, produirez des images et du son, ou testerez une stratégie de marché sur des données historiques. Deux choix se retrouvent partout :

- **Deux cultures techniques.** L'IA appliquée se pratique en Python (PyTorch, Diffusers, PyMC, OpenSpiel) et en C# sur .NET (Semantic Kernel, Infer.NET, ML.NET). Les deux cohabitent ici ; certaines séries ont aussi des versions Rust.
- **Calculer, puis prouver.** Une idée est d'abord illustrée par un calcul. Quand c'est possible, la machine la vérifie ensuite, avec l'assistant de preuve Lean 4 ou le solveur Z3 : le comportement d'un algorithme, la règle d'un contrat intelligent, un théorème.

Les carnets sont en français. Ils associent des exemples guidés et des exercices, pour que vous puissiez travailler seul. Le README de chaque série indique le noyau, les données et les services nécessaires. Vous hésitez ? Entrez par **GenAI** pour créer avec l'IA, par **QuantConnect** pour appliquer l'apprentissage automatique à un domaine concret, par **Search**, **GameTheory** ou **SymbolicAI** pour les fondements.

<a id="catalog-status"></a>

<!-- CATALOG-STATUS
series: ALL
total: 3084
breakdown: SciencesCalcul=718, SymbolicAI=427, GenAI=391, GameTheory=325, ML=306, Search=263, IIT=211, QuantConnect=186, Probas=134, Sudoku=70, NLP=25, cross-series=15, CaseStudies=13
maturity: BETA=2867, DRAFT=107, ALPHA=106, TEMPLATE=4
-->

Ces nombres viennent d'une régénération automatique quotidienne. Le [catalogue complet](../COURSE_CATALOG.generated.md) les détaille carnet par carnet, avec leur état d'avancement ; le texte de ce guide ne les recopie donc pas.

Vous préparez un cours ? Les [travaux pratiques qui relient plusieurs familles](#travaux-pratiques-qui-relient-plusieurs-familles) proposent quatre sujets pour un binôme ou un groupe : défendre un calendrier sportif, étudier le prix d'un examen médical, faire vérifier les sources d'une réponse générée, suivre un signal jusqu'à une décision.

## Comment lire ce README

Trois entrées mènent aux mêmes carnets.

- **Par famille.** La [vue d'ensemble](#vue-densemble) tient en un tableau : ce qu'on apprend dans chaque famille, et où entrer. Les paragraphes qui suivent disent comment s'en servir en séance. La [progression pédagogique](#progression-pédagogique) donne ensuite l'ordre des dossiers.
- **Par niveau.** Le [parcours recommandé](#parcours-recommandé) compte trois niveaux, d'environ 30, 60 et 120 heures ou plus. Il suit le fil du manuel AIMA (*Artificial Intelligence: A Modern Approach*, de Russell et Norvig) : **modéliser et chercher**, puis **élargir**, puis **prouver**.
- **Par thème.** Les [parcours thématiques](#parcours-thématiques) (IA classique, IA symbolique, trading, GenAI multimodale et d'autres) traversent les niveaux selon votre centre d'intérêt.

**Lire un nom de fichier.** `GameTheory-02c-Travelers-Dilemma-Python.ipynb` donne la série, le numéro, le sujet et le langage. Un numéro seul appartient au parcours principal ; une lettre signale un approfondissement que l'on peut sauter. Quand le même nom se termine par `CSharp` ou `Rust`, c'est un jumeau : le même sujet, traité dans un autre langage.

**Où sont les preuves.** Les sorties enregistrées dans les carnets viennent d'exécutions réelles ; la [galerie de rendus](#galerie-de-rendus--un-aperçu-visuel-du-dépôt) en montre quelques-unes. La section sur la [parité entre langages](#parité-python--net--lean--différenciant-structurant) dit ce que chaque famille refait en Python, en .NET et en Lean. Le [pont vers les preuves formelles](#pont-vers-les-preuves-formelles-lean-4--différenciant-coursia) relie les projets Lean 4 aux carnets.

### Choisir une première séance

Vous pouvez lire les cellules et leurs sorties avant d'installer un noyau. Choisissez ci-dessous un résultat à expliquer. Avant de descendre jusqu'à la sortie, écrivez ce qui devrait changer si vous modifiiez une seule donnée.

| Je veux apprendre à… | Point de départ | Premier essai | Suite du parcours |
|---|---|---|---|
| Trouver une solution sous contraintes | [Les états d'un aspirateur](Search/Part1-Foundations/Search-01-StateSpace-Python.ipynb) | Dessiner les états accessibles en une action, puis chercher un chemin qui nettoie les deux pièces. | [Search](Search/README.md), dont la [partie 2](Search/Part2-CSP/README.md) passe du chemin à l'affectation de valeurs ; [Sudoku](Sudoku/README.md) pour s'y exercer. |
| Expliquer une conclusion | [Les facteurs de certitude](SymbolicAI/Clips/CLIPS-02-Facteurs-De-Certitude-Python.ipynb) | Repérer les règles qui utilisent la même observation. Que se passe-t-il si deux règles soutiennent la même conclusion ? | [SymbolicAI](SymbolicAI/README.md) pour les justifications et [Probas](Probas/README.md) pour l'inférence à partir d'un modèle probabiliste. |
| Choisir quand les autres choisissent aussi | [Le dilemme du voyageur](GameTheory/GameTheory-02c-Travelers-Dilemma-Python.ipynb) | Calculer ce que rapporte une déclaration inférieure d'une unité à celle de l'autre joueur. | [GameTheory](GameTheory/README.md), puis [apprentissage par renforcement](ML/ApprentissageParRenforcement/README.md) pour les décisions répétées. |
| Mesurer ce qu'un modèle a appris | [Les données et les modèles](ML/DataScienceWithAgents/02-ML-Cours/README.md) | Fixer les observations réservées au test et la règle simple à battre. | [ML](ML/README.md), puis [QuantConnect](QuantConnect/README.md) pour une prévision où la date de disponibilité de chaque donnée compte. |
| Construire un assistant documentaire | [Recherche de passages](GenAI/RAG-et-Memoire-Semantique/RAG-01-Hands-On-Grounding-Python.ipynb) | Retrouver la phrase qui justifie la réponse et vérifier qu'elle est accessible au lecteur. | [GenAI](GenAI/README.md) pour l'application, [NLP](NLP/README.md) pour les représentations du texte. |
| Confronter un modèle au phénomène décrit | [L'accès aux équipements](SciencesCalcul/Geographie/SIG-03-Accessibilite-Equipements-Localisation-Python.ipynb) | Comparer les distances à vol d'oiseau et par la route avant de proposer un nouveau site. | [Sciences et calcul](SciencesCalcul/README.md) pour choisir un contrôle indépendant dans chaque discipline. |
| Étudier l'organisation causale d'un réseau | [Le problème de frontière](IIT/IIT-04-Le-Probleme-de-Frontiere-Python.ipynb) | Relever tous les sous-systèmes qui maximisent Φ et comparer avec celui qu'affiche le logiciel. | [IIT](IIT/README.md) pour la structure à un instant donné, [ICT](IIT/ICT-Series/README.md) pour son évolution. |

Pour travailler directement sur une application, les [études de cas](CaseStudies/README.md) précisent les acquis nécessaires à chaque projet. Les [ateliers transversaux](cross-series/README.md) reprennent une même notion dans un exercice interactif, une application à plusieurs agents ou un protocole d'évaluation.

### De la première lecture au premier résultat

Pour préparer une séance, lisez d'abord la question et la dernière figure du carnet. Dites à voix haute ce que représente un point de cette figure. Une grille résolue, une case bien prédite et un temps moyen sur une famille de grilles peuvent tous donner une courbe intitulée « performance ». Chacun appelle une expérience différente.

Revenez ensuite à la cellule qui construit les données, et repérez ce que vous pouvez changer sans réécrire le programme. En binôme, l'un propose ce qui devrait arriver si l'on modifie cette entrée. L'autre cherche dans les sorties une observation qui lui donnerait tort. Une fois la prédiction écrite, exécutez la variante si votre environnement le permet. Sinon, cherchez si un autre carnet a déjà fait varier ce paramètre.

| Pour poursuivre la séance | Choix de parcours | Trace à rendre |
|---|---|---|
| Comparer deux implémentations | [Solveurs de Sudoku](Sudoku/README.md) ou [calculs financiers en C#](QuantConnect/CSharp/README.md) | Une entrée commune, les deux résultats et la première étape où leurs représentations diffèrent. |
| Comprendre une approximation | [Marches aléatoires](Probas/Applications/README.md) ou [méthodes numériques en physique](SciencesCalcul/Physique/README.md) | La grandeur de référence, l'erreur observée et ce qui change quand on allonge la simulation ou affine le maillage. |
| Examiner une hypothèse | [Inférence causale](Probas/Causalite/README.md) ou [règles de droit](SciencesCalcul/Droit/README.md) | Deux hypothèses explicites, la conclusion obtenue sous chacune et l'information qui permettrait de choisir. |
| Lire une preuve | [A*](Search/search_lean/README.md), [propagation](Sudoku/sudoku_lean/README.md) ou [Kelly](QuantConnect/kelly_lean/README.md) | L'énoncé, un exemple qui satisfait ses hypothèses et une modification qui sort de son domaine. |

## Vue d'ensemble

| Famille | Ce qu'on y apprend | Porte d'entrée |
|---|---|---|
| **Search** | Réduire un espace de recherche exponentiel : algorithmes classiques, contraintes (CP-SAT), métaheuristiques, sur des applications réelles. | [Search](Search/README.md) |
| **Sudoku** | Un seul problème, beaucoup de méthodes, du retour arrière aux réseaux de neurones, mesurées sur le même terrain. | [Sudoku](Sudoku/README.md) |
| **SymbolicAI** | Comprendre et prouver : Lean 4, contrats intelligents testés, web sémantique, argumentation, planification. | [SymbolicAI](SymbolicAI/README.md) |
| **Probas** | Raisonner dans l'incertitude : les mêmes modèles bayésiens avec Infer.NET et PyMC, puis la décision, jusqu'aux bandits et à l'indice de Gittins. | [Probas](Probas/README.md) |
| **GameTheory** | Optimiser quand les autres optimisent aussi : équilibres, jeux combinatoires, choix social vérifié en Lean 4. | [GameTheory](GameTheory/README.md) |
| **ML** | Préparer des données, entraîner, évaluer, avec des jumeaux Python (scikit-learn) et .NET (ML.NET) ; puis les réseaux profonds, la vision et les agents de données. | [ML](ML/README.md) |
| **RL** (sous ML) | Apprendre à décider par l'expérience : Stable-Baselines3 et Gym, puis des algorithmes écrits à la main en PyTorch, jusqu'à GRPO. | [RL](ML/ApprentissageParRenforcement/README.md) |
| **NLP** | Aller du mot aux modèles du langage : étiquetage, n-grammes, CRF, grammaires probabilistes, vecteurs de mots. | [NLP](NLP/README.md) |
| **GenAI** | Produire du texte, des images, du son et de la vidéo avec des modèles hébergés chez soi ou appelés par API ; orchestrer, évaluer et sécuriser des agents ; coder avec un assistant ([Vibe-Coding](GenAI/Vibe-Coding/README.md)). | [GenAI](GenAI/README.md) |
| **Symmetry** (sous GenAI) | Classer des symétries en les dessinant : frises, pavages, rosaces. | [Image/05-History](GenAI/Image/05-History/README.md) |
| **QuantConnect** | Appliquer le ML aux marchés : un premier backtest, puis la validation qui dit s'il faut le croire. | [QuantConnect](QuantConnect/README.md) |
| **IIT** et **ICT** | Mesurer l'intégration d'un système par le nombre Φ, puis suivre ses trajectoires causales. C'est la famille la plus spéculative. | [IIT](IIT/README.md) · [ICT](IIT/ICT-Series/README.md) |
| **SciencesCalcul** | Passer d'une question scientifique à un calcul que l'on peut contrôler : mathématiques, physique, biologie, informatique, droit, géographie. | [SciencesCalcul](SciencesCalcul/README.md) |
| Physique (sous SciencesCalcul) | Contrôler des lois de conservation, des symétries, des intégrales et des états quantiques par des voies de calcul indépendantes. | [Physique](SciencesCalcul/Physique/README.md) |
| Informatique (sous SciencesCalcul) | Mesurer, coder, compresser et protéger l'information. | [Informatique](SciencesCalcul/Informatique/README.md) |
| Complexity (sous Informatique) | Exécuter les textes fondateurs de la complexité, et chercher ce qu'en contient Mathlib, la bibliothèque mathématique de Lean. | [Complexity](SciencesCalcul/Informatique/Complexity/README.md) |
| **CaseStudies** | Assembler plusieurs séries sur un même problème métier. | [CaseStudies](CaseStudies/README.md) |
| **cross-series** | Mener une application de bout en bout, l'évaluer, la livrer. | [cross-series](cross-series/README.md) |

### Les familles en détail

Chaque paragraphe dit par où ouvrir une séance, ce qu'un groupe peut y faire et ce qui trompe les débutants. Le premier lien mène au README de la série, le dernier à sa présentation complète.

**[Search](Search/README.md).** Ouvrez avec [l'aspirateur](Search/Part1-Foundations/Search-01-StateSpace-Python.ipynb) : ses huit états tiennent au tableau, et la classe peut chercher le chemin avant de lire la sortie. Enchaînez avec [la carte d'Australie](Search/Part2-CSP/CSP-01-Fundamentals-Python.ipynb) et ses dix-huit coloriages : six pour le continent, multipliés par trois, car la Tasmanie n'a pas de voisine. Pour un groupe, [le Puissance 4](Search/Part3-Cas-pratiques/App-12-ConnectFour-Python.ipynb) organise un tournoi entre algorithmes. Les [applications](Search/Part3-Cas-pratiques/README.md), souvent adaptées de projets étudiants, fournissent d'autres sujets : reines, planning d'infirmiers, atelier, tournées, niveaux de jeu. Aucun acquis avancé n'est demandé. Le piège : à l'écran, une bonne solution ressemble à une solution optimale. Demandez toujours la borne qui le prouve. [Présentation](../README.md#search----algorithmes-de-recherche-et-optimisation).

**[Sudoku](Sudoku/README.md).** Menez la séance en trois questions : la grille est-elle valide, sa solution est-elle unique, pourquoi a-t-elle coûté si cher ? Commencez par [le retour arrière](Sudoku/Sudoku-01-Backtracking-Python.ipynb), puis confiez un solveur à chaque équipe, sur les mêmes grilles. Le [banc comparatif](Sudoku/Sudoku-18-Comparison-Python.ipynb) sert de corrigé. [Le réseau de neurones](Sudoku/Sudoku-16-NeuralNetwork-Python.ipynb) compare deux architectures (CNN et MLP) à nombre de paramètres voisin ; il suppose des bases d'apprentissage. Bon exercice : classer des grilles par difficulté à l'œil, puis confronter ce classement aux [mesures](Sudoku/Sudoku-21-DifficultyMeasures-Python.ipynb). Le piège : bien prédire la plupart des cases ne suffit pas à rendre une grille juste. [Présentation](../README.md#sudoku----résolution-multi-paradigme).

**[SymbolicAI](SymbolicAI/README.md).** Chaque sous-série se suit seule. [Z3-01](SymbolicAI/SolveursSMT/Z3/Z3-01-Introduction-Python.ipynb) tient en une demi-heure et ne demande que `pip`. Pour un débat, prenez [les facteurs de certitude](SymbolicAI/Clips/CLIPS-02-Facteurs-De-Certitude-Python.ipynb) : trois indices de force 60 donnent 93,6 si on les cumule, 60 si l'on garde le plus fort. Quelle règle la classe défend-elle ? Un groupe avancé peut comparer deux contrôles d'un même jeton, [dix mille opérations simulées](SymbolicAI/SmartContracts/02-Solidity-Advanced/SC-07b-ERC20-Invariant-Verification-Python.ipynb) et [une preuve](SymbolicAI/SmartContracts/02-Solidity-Advanced/SC-07c-ERC20-Lean.ipynb). Sous Windows, installez WSL avant une séance sur Lean ou Foundry. Le piège : un solveur garantit la déduction, jamais la traduction de l'énoncé en formules. [Présentation](../README.md#symbolicai----raisonnement-formel).

**[Probas](Probas/README.md).** La moitié de la classe ouvre la pièce biaisée [en Python](Probas/PyMC/PyMC-01-Setup-Python.ipynb), l'autre [en C#](Probas/Infer/Infer-01-Setup-CSharp.ipynb), puis on compare. PyMC tire des échantillons (MCMC), Infer.NET fait circuler des messages dans un graphe de facteurs. Les [trajets du cycliste](Probas/PyMC/PyMC-02-Gaussian-Mixtures-Python.ipynb) donnent un bon exercice : changer le coût du retard sans toucher à la distribution, et voir si la meilleure heure de départ bouge. Il faut connaître les probabilités conditionnelles. Le piège : d'un calcul à l'autre, les composantes d'un mélange peuvent échanger leurs étiquettes ; rapprochez-les par leur moyenne plutôt que par leur rang. Le projet [`decision_theory_lean`](Probas/DecisionTheory/decision_theory_lean/README.md) termine le parcours : il démontre qu'une utilité espérée respecte les axiomes de Von Neumann et Morgenstern, et laisse ouverte l'optimalité de l'indice de Gittins. La sous-série [Recommenders](Probas/Recommenders/README.md) y ajoute le filtrage collaboratif : inférer les préférences à partir d'une matrice de notes incomplète, en distinguant l'incertitude sur un score d'un désaccord entre clics et jugements. [Présentation](../README.md#probas----programmation-probabiliste).

**[GameTheory](GameTheory/README.md).** Faites jouer avant d'expliquer. Au [dilemme du voyageur](GameTheory/GameTheory-02c-Travelers-Dilemma-Python.ipynb), chacun écrit un nombre de 2 à 100 ; face à 100, déclarer 99 rapporte 101. De proche en proche, le raisonnement descend jusqu'à 2, alors que les joueurs réels, rappelle le carnet, annoncent le plus souvent 100 ou presque. Relevez les réponses de la classe : le carnet propose cette expérience. Autre travail de groupe : chaque équipe [retire un axiome d'Arrow](GameTheory/SocialChoice/ChoixSocial-04-Computational-Aggregation-SAT-Z3-Python.ipynb) et regarde quelle règle de vote devient possible. Le README propose de courts itinéraires : Lean, applications, assurance, informatique théorique. Le piège, avec [l'algorithme du poker](GameTheory/GameTheory-13-ImperfectInfo-CFR-Python.ipynb) : la garantie porte sur la stratégie moyenne, pas sur la dernière itération. Côté preuves, Arrow, Sen et l'électeur médian sont dans [`social_choice_core_lean`](GameTheory/SocialChoice/social_choice_core_lean/README.md) ; Shapley et Gale-Shapley dans [`game_theory_lean`](GameTheory/game_theory_lean/README.md). [Présentation](../README.md#gametheory----théorie-des-jeux).

**[ML](ML/README.md).** Pour une première analyse en Python, suivez [NumPy](ML/PythonDonnees/PyDS-02-Manipulation_de_Donnees_avec_NumPy-Python.ipynb), [pandas](ML/PythonDonnees/PyDS-03-Analyse_de_Donnees_avec_Pandas-Python.ipynb), puis [la chaîne complète](ML/DataScienceWithAgents/02-ML-Cours/MLC-01-Workflow-ML-Python.ipynb). En .NET, ouvrez [ML-01](ML/ML.Net/ML-01-Introduction-CSharp.ipynb). Les jumeaux scikit-learn et ML.NET, ou l'export [ONNX](ML/ML.Net/ML-06-ONNX-CSharp.ipynb) écrit d'un côté et relu de l'autre, font un bon travail de comparaison. L'exercice à ne pas manquer est [MLC-05](ML/DataScienceWithAgents/02-ML-Cours/MLC-05-Biais-Variance-CV-ROC-Python.ipynb) : le même modèle paraît excellent ou mauvais selon le découpage du test. Le piège : une exactitude élevée sur une classe rare. [L'apprentissage symbolique](ML/ApprentissageSymbolique/README.md) commence en Python seul et réclame plus loin des moteurs logiques ; les agents de données demandent une clé d'API. [Présentation](../README.md#ml----machine-learning).

**[RL](ML/ApprentissageParRenforcement/README.md).** Lancez [le chariot et la perche](ML/ApprentissageParRenforcement/RL-01-Premiers-Pas-Stable-Baselines3-Python.ipynb) avant toute équation, puis faites calculer une politique à la main sur [une petite grille](ML/ApprentissageParRenforcement/RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb). Viennent ensuite DQN, PPO, SAC et GRPO, écrits à la main en PyTorch. GRPO, popularisé par DeepSeek-R1, se passe du réseau critique qui juge les actions. Un groupe peut modifier la récompense et prédire ce que l'agent apprendra à la place. Le piège : conclure sur une seule graine de hasard ; [RL-15](ML/ApprentissageParRenforcement/RL-15-GRPO-Comparatif-Multi-Graines-Python.ipynb) en utilise plusieurs, et son comparatif complet demande un GPU. [Présentation](../README.md#rl----apprentissage-par-renforcement).

**[NLP](NLP/README.md).** Suivez les numéros, sur processeur et sans clé d'API. Installez le petit modèle français de spaCy, puis ouvrez [NLP-01](NLP/NLP-01-TAL_Du_Mot_Aux_Dependances-Python.ipynb). Avant [Viterbi](NLP/NLP-03-HMM-Viterbi-Python.ipynb), chacun étiquette une phrase à la main et note où il hésite. En exercice, changez le lissage des [n-grammes](NLP/NLP-02-NGrammes_Modeles_De_Langue-Python.ipynb) et prévoyez l'effet sur la perplexité. Mesurez-la sur le texte de test : sur le texte d'entraînement, elle flatte le modèle. [Présentation](../README.md#nlp----du-mot-aux-modèles-du-langage).

**[GenAI](GenAI/README.md).** Sans clé d'API, commencez par [la recherche de passages](GenAI/RAG-et-Memoire-Semantique/RAG-01-Hands-On-Grounding-Python.ipynb) : vous y retrouvez un document sans employer un seul de ses mots, puis vous refaites l'essai dans une autre langue. Avec une clé, prenez [l'introduction au texte](GenAI/Texte/Texte-01-OpenAI_Intro-Python.ipynb). Héberger un modèle avec la [pile Docker](GenAI/00-GenAI-Environment/README.md) apprend ce qu'il coûte et où il s'arrête. Trois projets conviennent à un groupe : un assistant qui cite ses sources, un média contrôlé (la narration confrontée à sa transcription), un agent qui prépare un brouillon et attend votre accord. Les [études de cas](GenAI/CaseStudies/README.md), adaptées de réalisations étudiantes, se terminent par des exercices d'extension ; les [activités](GenAI/activites/README.md) partent d'un travail à rendre. Le piège : retoucher une consigne sans avoir fixé les exemples qui serviront à la juger. [Présentation](../README.md#genai----ia-générative).

**[Symmetry](GenAI/Image/05-History/README.md).** Pour une séance courte de mathématiques, chaque élève dessine une frise et cherche les déplacements qui la laissent inchangée. Il la range ensuite parmi les sept types que dessine [ce carnet](GenAI/Image/05-History/Image-05-0d-Groupes-De-Frise-Python.ipynb). [Présentation](../README.md#symmetry----art-génératif-de-symétrie).

**[QuantConnect](QuantConnect/README.md).** Avec un compte gratuit, ouvrez [QC-Py-01](QuantConnect/Python/QC-Py-01-Setup-Python.ipynb) ; sans compte, [la recherche autonome](QuantConnect/research/README.md). Une séance peut suivre un seul signal : quand a-t-il été observé, publié, transformé en ordre, exécuté ? Les [examens](QuantConnect/examens/README.md) prolongent ce travail. Pour choisir un sujet, l'[inventaire des projets](../docs/qc/qc-strategies-status.md) les classe par type avec un statut estimé, et l'[inventaire du livre](QuantConnect/BOOK_MAPPING.md) *Hands-On AI Trading* donne le statut de chaque exemple. Le piège : croire un backtest flatteur. Avancez la fenêtre de test dans le temps, changez de graine, déduisez les coûts : dans le [pipeline d'entraînement](QuantConnect/ML-Training-Pipeline/README.md), la majorité des modèles est alors rejetée. Cette discipline sert bien au-delà de la finance. [Présentation](../README.md#quantconnect----trading-algorithmique).

**[IIT](IIT/README.md).** Installez l'environnement réservé à PyPhi, puis ouvrez [IIT-01](IIT/IIT-01-IntroToPyPhi-Python.ipynb). Pour un groupe, [le problème de frontière](IIT/IIT-04-Le-Probleme-de-Frontiere-Python.ipynb) propose onze façons de découper quatre nœuds : chacun parie, puis découvre que le réseau entier vaut zéro et que deux paires sont à égalité. Une classe de philosophie préférera [les théories rivales](IIT/IIT-05-Lentilles-et-Dissociations-Python.ipynb). Le piège : lire Φ comme une mesure acquise de la conscience, alors que c'est l'hypothèse discutée. [Présentation](../README.md#iit----théorie-de-linformation-intégrée).

**[ICT](IIT/ICT-Series/README.md)** suit l'intégration dans le temps, avec l'émergence causale de Hoel. Ses terrains sont un tri auto-organisé, la réaction-diffusion de Gray-Scott, les stratégies d'Axelrod, un transformer réel lu par un autoencodeur parcimonieux et le Jeu de la Vie. Sur celui-ci, [ICT-32](IIT/ICT-Series/ICT-32-StratificationCausaleLife-Python.ipynb) montre qu'une bonne grandeur d'ensemble, comme la population, ne fait pas forcément une bonne échelle causale. Pour ce dernier terrain, séparez les mesures de calibration ([#5726](https://github.com/jsboige/CoursIA/issues/5726)) des preuves sur Hashlife, le moteur de calcul rapide : [`conway_lean`](SciencesCalcul/Informatique/Automata/conway_lean/README.md) y garde une étape admise. Le module [`ict/workspace.py`](IIT/ICT-Series/ict/workspace.py) teste sur ces mêmes traces les prédictions de l'espace de travail global, une théorie concurrente. Bon exercice de lecture : suivre l'opérateur `do(·)` de Pearl dans Tweety, Infer.NET, PyMC et ICT, et nommer chaque fois le mécanisme que l'intervention remplace. [Présentation](../README.md#iit----théorie-de-linformation-intégrée).

**[SciencesCalcul](SciencesCalcul/README.md).** Son contrat en cinq points fait une bonne grille de travaux pratiques : le modèle, le calcul, un contrôle indépendant, un contre-témoin, puis ce qui est mesuré, cité ou ouvert. Chaque équipe la remplit pour un carnet de sa discipline. En géographie, [SIG-03](SciencesCalcul/Geographie/SIG-03-Accessibilite-Equipements-Localisation-Python.ipynb) place 77,37 % de la population corse à moins de 30 km d'une maternité à vol d'oiseau, et 67,79 % par la route. En droit, [deux lectures d'un même article](SciencesCalcul/Droit/Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb) autorisent douze contrats ou huit. En [physique](SciencesCalcul/Physique/README.md), des jumeaux C# ou Rust refont le calcul sans bibliothèque externe, ce qui donne un second contrôle. Le piège : confondre calcul exact, simulation et preuve, qui répondent à trois questions différentes. Présentation : [ensemble](../README.md#sciencescalcul----mathématiques-biologie-droit-et-géographie), [Physique](../README.md#physique----des-modèles-aux-calculs-vérifiables), [Complexity](../README.md#complexity----théorie-de-la-complexité), [Compression](../README.md#compression----représenter-linformation-à-moindre-coût).

**[CaseStudies](CaseStudies/README.md).** Ces projets s'adressent à des étudiants de master qui ont déjà suivi plusieurs séries, parmi Search, SymbolicAI, Probas et ML ; le README dit lesquelles pour chaque cas. Comptez trois à quatre heures par projet, du gabarit étudiant à la solution. [L'audit d'un score de crédit](CaseStudies/Audit-Algorithme/README.md) et [le diagnostic médical](CaseStudies/Diagnostic-Medical/README.md) demandent le moins d'acquis. En groupe, donnez un cas par équipe, puis faites comparer l'ordre des méthodes : on écarte l'impossible, on modélise l'incertitude, on optimise. Le piège, dans l'audit : choisir les seuils après avoir vu les résultats. [Présentation](../README.md#casestudies----études-de-cas-interdisciplinaires).

**[cross-series](cross-series/README.md).** [L'atelier de notions](cross-series/NotionsInteractives/NotionsInteractives-01-Atelier-Python.ipynb) ouvre une séance sans préparation : pour chaque curseur, dites si l'effet monte toujours, passe par un optimum ou bascule à un seuil. Pour un projet, [`matching-cv`](cross-series/matching-cv/README.md) rapproche CV et offres par mots-clés, par le sens des textes, puis par un appariement stable de Gale-Shapley ; il réunit ML, GenAI et GameTheory. Le piège, que montre [le protocole d'évaluation](cross-series/Evaluation-Livraison/README.md) : une bonne moyenne peut cacher un thème où l'outil échoue. [Présentation](../README.md#cross-series----applications-transverses).

### Pourquoi une même matière apparaît à plusieurs endroits

Un cours de recherche opérationnelle conduit des contraintes aux affectations. Un cours d'économie arrive à la même affectation par la théorie des jeux. Dans [Search](Search/README.md), vous minimisez un coût. Dans le [projet sur l'affectation](GameTheory/assignment_lean/README.md), vous vérifiez que deux listes de valeurs suffisent à certifier ce coût. Dans les [appariements sous quotas](GameTheory/SocialChoice/ChoixSocial-13-Acceptation-Differee-Quotas-Parcoursup-Python.ipynb), les candidats et les formations ont des préférences : une réponse de coût minimal pourrait déplaire à deux partenaires qui préféreraient se retrouver. Le point d'arrivée du premier cours sert d'exemple de départ au suivant.

Les dossiers suivent la question enseignée. [L'apprentissage symbolique](ML/ApprentissageSymbolique/README.md) est rangé sous ML, parce qu'on y apprend une hypothèse à partir d'exemples et de connaissances. Pour appliquer une règle déjà écrite, voyez les [systèmes à règles](SymbolicAI/Clips/README.md). [Le renforcement](ML/ApprentissageParRenforcement/README.md) est aussi sous ML : le choix de l'agent modifie les observations qui serviront à l'entraîner. Quand d'autres agents apprennent en même temps, passez à [GameTheory](GameTheory/README.md), qui décrit ce que chacun observe des autres.

[Lean](SymbolicAI/Lean/README.md) est le bon départ pour lire un but, choisir une tactique et examiner ce dont une preuve dépend. Pour étudier les automorphismes, le calcul matriciel ou une construction géométrique, entrez par les [mathématiques](SciencesCalcul/Mathematiques/README.md) : vous y trouverez les calculs préparatoires et les liens vers les projets formels.

### Progression pédagogique

L'ordre ci-dessous est celui dans lequel on ouvre les dossiers, avec ce qu'on apprend dans chacun. L'arborescence complète est dans la [structure du dépôt](../README.md#structure-du-dépôt).

**Search**

1. [Fondements](Search/Part1-Foundations/README.md) : agents et espaces d'états, BFS, A*, Minimax, MCTS.
2. [Contraintes](Search/Part2-CSP/README.md) : propager avant d'explorer, puis confier le modèle à CP-SAT.
3. [Cas pratiques](Search/Part3-Cas-pratiques/README.md) : plannings, tournées, génération de niveaux.
4. [Métaheuristiques](Search/Part4-Metaheuristics/README.md) : génétique, recuit, essaims, et leur composition.
5. [Frontières](Search/Part5-Frontieres/README.md) : éprouver une garantie sur des instances concrètes.

**Sudoku**, à la racine de son [dossier](Sudoku/README.md)

1. Carnets 01 à 09 : les méthodes de résolution, du retour arrière à la coloration de graphe.
2. Carnets 10 à 19 : les outils spécialisés (OR-Tools, Choco, Z3, réseau de neurones, LLM), le banc comparatif et la preuve en Lean.
3. Carnets 20 et suivants : corpus, difficulté, symétries, recherche de programmes.

**SymbolicAI**

1. [Tweety](SymbolicAI/Tweety/README.md) : logiques classiques, argumentation de Dung, dialogues entre agents, vote.
2. [SMT](SymbolicAI/SolveursSMT/README.md) : Z3 en Python, puis par LINQ en C#.
3. [SymPy](SymbolicAI/SymPy/README.md) et [CLIPS](SymbolicAI/Clips/README.md) : calcul formel exact ; règles et facteurs de certitude.
4. [Lean](SymbolicAI/Lean/README.md) : types, tactiques, Mathlib, LeanDojo, puis Kochen-Specker et le théorème du libre arbitre de Conway.
5. [ArgumentAnalysis](SymbolicAI/ArgumentAnalysis/README.md) : du texte à la carte logique, puis les dialogues réglés de Walton et Krabbe.
6. [Planners](SymbolicAI/Planners/README.md) : PDDL, Fast Downward, OR-Tools, plans proposés par un LLM.
7. [SemanticWeb](SymbolicAI/SemanticWeb/README.md) : RDF, SPARQL, OWL, en C# et en Python.
8. [SmartContracts](SymbolicAI/SmartContracts/README.md) : Solidity, jetons ERC-20 et ERC-721, tests, déploiement sur réseau d'essai.

**Probas**

1. [PyMC](Probas/PyMC/README.md) ou [Infer.NET](Probas/Infer/README.md) : le même tronc commun, dans le langage de votre choix.
2. [Fondations](Probas/Fondations/README.md) : d'où viennent les tirages, et comment repérer un échantillonnage raté.
3. [Causalité](Probas/Causalite/README.md) : observer ou intervenir, avec l'opérateur `do(·)`.
4. [Décision](Probas/DecisionTheory/README.md) : utilité espérée, bandits, Gittins, Thompson Sampling, en C# et en Python.
5. [Applications](Probas/Applications/README.md) : langage, plans d'expérience, marches aléatoires, percolation.

**GameTheory**

1. Parcours numéroté du [dossier](GameTheory/README.md) : Nash, minimax, information incomplète, enchères, apprentissage à plusieurs.
2. [Dynamics](GameTheory/Dynamics/README.md), après le carnet 06 : comment la coopération évolue.
3. [Coalitions](GameTheory/Coalitions/README.md), après 15 et 16 : partager un gain.
4. [SocialChoice](GameTheory/SocialChoice/README.md), après 16 : Arrow, Sen, Condorcet.
5. [MultiAgentRL](GameTheory/MultiAgentRL/README.md), après 17 : apprentissage et information privée.
6. [Metajeux](GameTheory/Metajeux/README.md), en dernier : transformer un jeu au lieu d'y jouer.

Les projets Lean voisins vont des définitions communes ([`lean_game_defs`](GameTheory/lean_game_defs/README.md)) aux jeux combinatoires ([`conway_cgt_lean`](GameTheory/conway_cgt_lean/README.md)). [`social_choice_lean_peters`](GameTheory/SocialChoice/social_choice_lean_peters/README.md) est une référence externe, conservée pour comparaison.

**ML**

1. [PythonDonnees](ML/PythonDonnees/README.md) : NumPy, pandas, figures, statistiques descriptives.
2. [02-ML-Cours](ML/DataScienceWithAgents/02-ML-Cours/README.md) ou [ML.Net](ML/ML.Net/README.md) : classification, régression, regroupement, évaluation.
3. [ApprentissageProfond](ML/ApprentissageProfond/README.md) : rétropropagation, transformers, mélanges d'experts, diffusion, distillation, compression.
4. [Vision](ML/Vision/README.md) : convolutions, détection, attaques.
5. [ApprentissageParRenforcement](ML/ApprentissageParRenforcement/README.md) : agir, réécrire les algorithmes, puis [régler un LLM](ML/ApprentissageParRenforcement/PostTraining/README.md).
6. [ApprentissageSymbolique](ML/ApprentissageSymbolique/README.md) : programmation logique inductive, automates (L*), graphes de connaissances et LLM.
7. [AgentsDonnees](ML/AgentsDonnees/README.md), puis [OrchestrationAgents](ML/OrchestrationAgents/README.md) : confier l'analyse à un agent, et la vérifier.

**NLP**, à la racine de son [dossier](NLP/README.md)

1. Carnets 01 à 05 : dépendances, n-grammes, Viterbi, grammaires (CYK), CRF.
2. Carnets 06 à 09 : TF-IDF et BM25, vecteurs PPMI et SVD, word2vec, FastText.
3. Carnets 10 à 12 : classer des textes, distinguer des sens.

La plupart des carnets de la série ont un jumeau C# ; les carnets 06 à 09 existent aussi en Rust.

**GenAI**

1. [Environnement](GenAI/00-GenAI-Environment/README.md) : clés, Docker, GPU, services.
2. [Texte](GenAI/Texte/README.md) : consignes, raisonnement, agents, calcul supplémentaire au moment de répondre.
3. [Image](GenAI/Image/README.md) (SDXL, Qwen, Flux), [Audio](GenAI/Audio/README.md) (transcription, voix, musique, livre audio avec FishAudio S2-Pro), [Video](GenAI/Video/README.md), [3D](GenAI/3D/README.md) : selon votre projet, sans ordre imposé.
4. [RAG et mémoire sémantique](GenAI/RAG-et-Memoire-Semantique/README.md) : plongements, Qdrant, réponses appuyées sur des sources.
5. [SemanticKernel](GenAI/SemanticKernel/README.md), puis [AgentFramework](GenAI/AgentFramework/README.md) : les mêmes agents dans les deux kits de Microsoft.
6. [Plateformes conversationnelles](GenAI/Plateformes-Conversationnelles/README.md) et [intégrations .NET](GenAI/Integrations-DotNet/README.md) : du prototype au service.
7. [FineTuning](GenAI/FineTuning/README.md), puis [PostTraining](GenAI/PostTraining/README.md) : LoRA, puis SFT, DPO, GRPO et récompense vérifiable.
8. [Security](GenAI/Security/README.md), [FallacyDetection](GenAI/FallacyDetection/README.md) et [HumorDetection](GenAI/HumorDetection/README.md) : superviser un agent, annoter un corpus, évaluer.
9. [Vibe-Coding](GenAI/Vibe-Coding/README.md) : Claude Code, Roo Code, agents en conteneur, Claudish. Ces ateliers se suivent à part.

**QuantConnect**

1. [Python](QuantConnect/Python/README.md) : le cours, des fondamentaux aux stratégies ; le [cours partenaire](QuantConnect/partner-course-quant-trading/README.md) en donne une version pour les classes.
2. [CSharp](QuantConnect/CSharp/README.md) : prix des dérivés, validité d'un backtest.
3. [research](QuantConnect/research/README.md) : éprouver une idée sur des données locales.
4. [projects](QuantConnect/projects/README.md) : stratégies rejouées, dont GARCH, Kelly et ensembles de modèles.
5. [ML-Training-Pipeline](QuantConnect/ML-Training-Pipeline/README.md) : entraîner, comparer, rejeter.
6. [kelly_lean](QuantConnect/kelly_lean/README.md) : combien miser, avec la preuve.

**IIT**

1. Carnets 01 à 03 du [dossier](IIT/README.md) : calculer Φ, puis changer d'échelle.
2. Carnets 04 à 06 : frontière, théories rivales, objections.
3. Carnets 07 à 10 : preuves en Lean, puis modèles avec et sans boucle.
4. [ICT-Series](IIT/ICT-Series/README.md) : passer des états aux trajectoires, jusqu'aux [lentilles](IIT/ICT-Series/lentilles/README.md) posées sur un modèle de langage.

**SciencesCalcul** : choisissez une discipline.

- [Mathématiques](SciencesCalcul/Mathematiques/README.md) : calculs exacts, puis théorèmes en Lean, de la géométrie à l'œuvre de Grothendieck. L'algèbre linéaire et les nœuds y gardent des étapes admises.
- [Physique](SciencesCalcul/Physique/README.md) : commencez par [Numerique](SciencesCalcul/Physique/Numerique/README.md) (Burgers, schémas d'ordre deux, Maxwell) ou [Jauge](SciencesCalcul/Physique/Jauge/README.md) (Noether, U(1) et SU(2), action de Wilson et confinement). Viennent ensuite Echelles, PhysiqueML, InformationQuantique (états de Werner, critère PPT, distillation), Integrales (triangle, *sunrise*, bulle), Constructeur (les lois comme tâches) et, en recherche, [Chaines](SciencesCalcul/Physique/Chaines/README.md) (intrication, règle de Born, mesure POVM).
- [Biologie](SciencesCalcul/Biologie/README.md) : dynamiques, séquences, structures, évolution, neurones.
- [Informatique](SciencesCalcul/Informatique/README.md) : information et signal, puis [Compression](SciencesCalcul/Informatique/Compression/README.md), cryptographie (HMAC, chiffrement homomorphe, preuves à divulgation nulle, post-quantique), automates et vérification.
- [Complexity](SciencesCalcul/Informatique/Complexity/README.md) : machines comptées pas à pas (Hartmanis et Stearns), problèmes en ligne (secrétaire matroïdal, k-server), puis la permanente et le BosonSampling d'Aaronson et Arkhipov, calculés avec la formule de Ryser, qui sert aussi à [Sudoku-15](Sudoku/Sudoku-15-Infer-Python.ipynb). Côté Lean, [`busybeaver_lean`](SciencesCalcul/Informatique/Complexity/busybeaver_lean/README.md) reprend la preuve qu'une machine de 196 états a un arrêt indépendant de l'arithmétique de Peano.
- [Droit](SciencesCalcul/Droit/README.md) : règles et délais, calculés sur des cas bornés.
- [Géographie](SciencesCalcul/Geographie/README.md) : projections, cartes, accessibilité.

**CaseStudies** : chaque cas se suit seul, selon vos acquis. [Audit-Algorithme](CaseStudies/Audit-Algorithme/README.md) suppose un premier modèle de classification, [Diagnostic-Medical](CaseStudies/Diagnostic-Medical/README.md) les deux premières parties de Search, [Planification-Oncologie](CaseStudies/Planification-Oncologie/README.md) l'inférence bayésienne, [Reseau-Electrique-Intelligent](CaseStudies/Reseau-Electrique-Intelligent/README.md) l'inférence et CP-SAT. [CaseStudy-05](CaseStudies/CaseStudy-05-Boucle-Revisable-Python.ipynb) montre à part comment réviser un plan.

**cross-series** : [NotionsInteractives](cross-series/NotionsInteractives/README.md) pour voir l'effet d'un paramètre, [AgentSystems](cross-series/AgentSystems/README.md) pour composer un agent, [Evaluation-Livraison](cross-series/Evaluation-Livraison/README.md) pour juger une réalisation, [matching-cv](cross-series/matching-cv/README.md) pour une application complète.

## Travaux pratiques qui relient plusieurs familles

Chaque sujet réunit des carnets de familles différentes. Deux carnets suffisent à la première séance. Exécutez-les avant de distribuer le sujet : leurs exercices fournissent souvent la première question.

### Construire un calendrier et défendre le choix du modèle

**La situation.** Six équipes se rencontrent toutes une fois, en cinq journées. Dans [le tournoi sportif](Search/Part3-Cas-pratiques/App-15-SportsScheduling-Python.ipynb), un solveur de contraintes annonce un optimum de 7 395 km. Tout calendrier complet donne pourtant ce total, car chaque paire fait un seul déplacement. Seul le partage change : 505 km pour Lille et 1 975 pour Bordeaux dans le calendrier enregistré. [La coloration des arêtes](Search/Part5-Frontieres/Frontieres-01-EdgeColoring-Tutte-Python.ipynb) dessine ce tournoi en graphe : un sommet par équipe, une arête par match, une couleur par journée.

**À rendre.** Deux contraintes qui changent la vie des joueurs, le calendrier obtenu, son graphe coloré, et un calendrier que la première modélisation acceptait à tort. Le groupe dit quelle contrainte se lit sur le graphe et quelle information manque pour contrôler l'autre.

**Vérifier.** Un autre groupe reçoit le calendrier sans le programme et contrôle à la main les rencontres, les journées et les contraintes.

**La difficulté.** Le graphe dit qui rencontre qui, et quand ; pour savoir qui reçoit, il faudrait orienter les arêtes. Interdire deux longs déplacements de suite demande aussi l'ordre des journées. Autre piège : sur le graphe de Petersen, le solveur établit que trois couleurs ne suffisent pas ; interrompu trop tôt, il dit seulement qu'il ne sait pas.

**Deuxième séance.** Ajoutez des [contraintes temporelles](Search/Part2-CSP/CSP-08-Temporal-Python.ipynb). Un groupe soumet une solution ; l'autre n'a que les besoins, les affectations et les règles de repos, et cherche un conflit ou recalcule la valeur. Demandez enfin ce qui manque pour exclure un meilleur calendrier : le [README de Search](Search/README.md) dit quelle réponse du solveur vaut preuve d'optimalité.

### Donner un prix à une mesure puis laisser les acteurs réagir

**La situation.** Un assureur accepte tous les candidats et gagne en moyenne 240 € par contrat. Doit-il les examiner d'abord ? Dans [la souscription d'assurance](Probas/DecisionTheory/Actuariat/Actuariat-05-Valeur-Info-Souscription-Python.ipynb), un questionnaire à 15 € ne rapporte rien, car aucune réponse ne change la décision. Un examen médical à 90 € apporte 310,80 €. Un suivi télématique apporte 478,30 €, mais il en coûte 500. [Le bilan de l'assureur](GameTheory/MultiAgentRL/MultiAgentRL-05-Market-to-Balance-Sheet-Python.ipynb) ajoute une question : quand les tarifs changent, qui accepte encore le contrat ?

**À rendre.** Deux calculs, l'un à population fixée, l'autre sur les seules personnes qui souscrivent, et une phrase sur ce que le premier ne pouvait pas voir.

**Vérifier.** Recalculez la décision réponse par réponse : un test dont toutes les réponses mènent au même choix vaut zéro. Aucun ne vaut plus que l'information parfaite, ici 558 €. Pour le second calcul, refaites la moyenne des sinistres sur les souscripteurs.

**La difficulté.** Un tarif unique peut être juste en moyenne et ruineux en pratique. Dans le second carnet, un concurrent attire les bons risques : l'assureur au prix moyen encaisse 0,019 de prime pour 0,04 de sinistres et fait faillite dans toutes les simulations.

**Variante séquentielle.** Autorisez une seconde observation, de prix et de fiabilité connus ; elle peut être utile après une réponse et inutile après l'autre. [Les décisions en information partielle](Probas/DecisionTheory/DecPyMC/DecPyMC-07c-POMDP-Python.ipynb) montrent le calcul sur un tigre caché derrière une porte : deux écoutes concordantes font passer la croyance de 50 % à 85 %, puis à 97 %. Avec [l'information asymétrique](GameTheory/asymmetric_information_lean/README.md), demandez qui, de l'assuré ou de l'assureur, dispose de quel renseignement.

### Faire vérifier une réponse par un autre lecteur

**La situation.** Un élève demande à quelle série appartient un carnet, ou lesquels lire avant. [Le graphe du cursus](SymbolicAI/SemanticWeb/SW-11d-CurriculumGraph-Python.ipynb) répond par une suite de liens. Un [assistant documentaire](GenAI/Plateformes-Conversationnelles/Open-WebUI/00-Tour-Plateforme/README.md) répond par un texte et par le passage qui l'appuie ; il demande un compte de démonstration sur Open WebUI.

**À rendre.** La même question posée aux deux outils, avec la requête, le chemin dans le graphe et le passage cité.

**Vérifier.** Un autre groupe refait la recherche avec son propre compte. Si la réponse diffère, il classe l'écart : erreur dans les données, erreur de génération ou problème de droits.

**La difficulté.** Le graphe est calculé à partir du catalogue du dépôt : une fiche fausse y donne une réponse fausse, par un chemin régulier. Le carnet montre un garde-fou : des règles de forme (SHACL) refusent une fiche volontairement abîmée. Pour l'assistant, la seule preuve est le passage cité : ouvrez-le.

**Variante avec droits de lecture.** Faites répondre l'assistant à partir de deux versions d'une fiche, puis ouvrez la citation avec le compte de l'élève. Trouver un passage, avoir le droit de le lire et en restituer le contenu sont [trois opérations distinctes](GenAI/Plateformes-Conversationnelles/README.md) : rédigez un contrôle qui échouerait si le texte réservé était transmis.

### Étudier le passage d'un signal à une décision

**La situation.** Du phénomène à la décision, on mesure, on résume, puis on agit. Chaque étape peut effacer une différence.

1. Dans [le traitement du signal](SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-Python.ipynb), un son de 400 Hz relevé 700 fois par seconde apparaît à 300 Hz. Choisissez une fréquence d'échantillonnage et montrez ce qu'une fréquence plus basse ferait perdre.
2. Dans [les signaux du neurone](SciencesCalcul/Biologie/Neurones/Neurones-03-Signaux-et-Complexite-Python.ipynb), simulés, comparez deux mesures de la richesse d'une trace. Lempel-Ziv donne 0,0132 à deux traces différentes ; la dimension de Higuchi les sépare (1,302 et 1,499).
3. Dans [l'émergence causale](IIT/ICT-Series/ICT-04-CausalEmergence-Python.ipynb), gardez le système et changez la description de son état. Cherchez si le résumé suffit à anticiper la transition suivante.
4. Dans [un environnement mal observé](ML/ApprentissageParRenforcement/RL-11-POMDP-Croyances-Python.ipynb), passez à l'action. Précisez le choix disponible et le délai avant le retour reçu.

**À rendre.** Un dessin par carnet étudié, du phénomène à la décision, où le groupe marque l'endroit à partir duquel deux situations distinctes se confondent.

**Vérifier.** Chaque marque s'appuie sur deux exemples différents qui donnent la même observation. Sans eux, la perte n'est pas établie.

**La difficulté.** Les données diffèrent d'un carnet à l'autre : comparez l'endroit de la perte, pas les nombres. Et deux signaux qu'un indicateur confond ne sont pas forcément semblables.

## Parcours recommandé

Les trois niveaux vont du plus accessible au plus exigeant, dans l'ordre du manuel de Russell et Norvig, *Artificial Intelligence: A Modern Approach* (AIMA). On apprend à modéliser et à chercher, on élargit aux applications, aux médias génératifs et à l'incertitude, puis on prouve une partie de ce qu'on a calculé. Pour entrer par un centre d'intérêt, voyez les [parcours thématiques](#parcours-thématiques).

```mermaid
flowchart TD
    TH["Fil directeur AIMA :<br/>calculer, puis comprendre"]

    subgraph N1["Niveau 1 — Fondations (~30h) : modéliser et chercher"]
        N1a["Search<br/>espaces d'états, contraintes"]
        N1b["ML<br/>modèles supervisés"]
    end

    subgraph N2["Niveau 2 — Application (~60h) : élargir"]
        N2a["GenAI<br/>par API ou sur votre machine"]
        N2b["QuantConnect<br/>ML appliqué + validation"]
        N2c["SymbolicAI + Probas + RL/GameTheory<br/>logique, incertitude, adversaires"]
    end

    subgraph N3["Niveau 3 — Cœur formel (~120h+) : prouver"]
        N3a["Lean + apprentissage symbolique<br/>vérifier ce qu'on a calculé"]
        N3b["GameTheory + Probas (Lean)<br/>choix social, coopération, paris"]
        N3c["IIT / ICT<br/>questions de recherche"]
    end

    S["Sudoku, facultatif<br/>une grille, plusieurs méthodes"]

    TH --> N1
    N1a -.->|"s'exercer"| S
    N1 -->|"élargir"| N2
    N2 -->|"certifier"| N3
```

Pour un cours court, choisissez une question de fondations et une seule application. Sur un semestre, revenez au même cas en changeant la réponse attendue : un planning calculé au début peut faire, à la fin, l'objet d'un audit de coût, de stabilité ou d'équité.

### Niveau 1 - Fondations (~30h)

1. **[Search / Part1-Foundations](Search/Part1-Foundations/README.md)**, de Search-01 à Search-07 : espaces d'états, parcours en largeur (BFS), recherche guidée (A\*), jeux (Minimax, MCTS).
2. **[Search / Part2-CSP](Search/Part2-CSP/README.md)**, CSP-01 et CSP-02 : éliminer des valeurs avant de les essayer, par propagation (AC-3) et vérification anticipée (*forward checking*), puis avec CP-SAT.
3. **[ML](ML/README.md)** : premiers modèles supervisés, avec ML.NET en C# ou scikit-learn en Python.

Pour s'exercer après les deux premières étapes, **[Sudoku](Sudoku/README.md)** compare les méthodes sur les mêmes grilles : retour arrière, contraintes, Dancing Links, réseaux de neurones. C'est une feuille du parcours, rien de ce qui suit ne la suppose connue.

Python suffit, avec un noyau .NET pour les éditions C#. Pour montrer vite un résultat, passez par [GenAI/Image](GenAI/Image/README.md) ou par [QuantConnect](QuantConnect/README.md), de QC-Py-01 à QC-Py-05.

### Niveau 2 - Application et élargissement (~60h)

1. **[GenAI](GenAI/README.md)** : texte, image, son et vidéo. Pour héberger les modèles vous-même et en mesurer le coût, voyez [00-GenAI-Environment](GenAI/00-GenAI-Environment/README.md).
2. **[QuantConnect](QuantConnect/README.md)** : le cours progressif et le [cours partenaire](QuantConnect/partner-course-quant-trading/README.md), du premier backtest à la discipline qui le rend crédible (*walk-forward*, plusieurs graines aléatoires, frais de transaction).
3. **[SymbolicAI](SymbolicAI/README.md)** : graphes de connaissances (RDF, SPARQL), contrats intelligents (Solidity, réseau de test), logiques et argumentation (Tweety), planification (PDDL).
4. **[Probas](Probas/README.md)** : les mêmes modèles bayésiens en Infer.NET et en PyMC.
5. **[Apprentissage par renforcement](ML/ApprentissageParRenforcement/README.md)**, rangé sous ML : apprendre en agissant (PPO, SAC, Gymnasium). **[GameTheory](GameTheory/README.md)** : décider quand les autres décident aussi (équilibres, OpenSpiel).

### Niveau 3 - Cœur formel et frontières (~120h+)

Ces carnets demandent de l'autonomie. Vous y chercherez aussi ce qui contredirait vos propres résultats.

1. **[Lean](SymbolicAI/Lean/README.md)** : preuves formelles, du premier théorème aux travaux de Kochen et Specker, de Conway et de Grothendieck. **[L'apprentissage symbolique](ML/ApprentissageSymbolique/README.md)** apprend des règles et des automates (ILP, L\*) et les combine à des réseaux.
2. **[GameTheory](GameTheory/README.md)** et **[Probas](Probas/README.md)**, volets formels : choix social, coopération, cohérence des paris, indice de Gittins.
3. **[Search](Search/README.md) avancé** : métaheuristiques, programmation linéaire, automates symboliques, contraintes souples, temporelles ou distribuées, puis horaires, ordonnancement et tournées.
4. **[GenAI](GenAI/README.md), orchestration** : Semantic Kernel et ateliers de [Vibe-Coding](GenAI/Vibe-Coding/README.md) ; puis les **[études de cas](CaseStudies/README.md)** interdisciplinaires.
5. **[Les stratégies QuantConnect](QuantConnect/projects/README.md)** : volatilité GARCH, mise de Kelly, ensembles de modèles.
6. **[IIT](IIT/README.md)** : la mesure Φ (PyPhi) sur des réseaux logiques, prolongée par les [trajectoires causales](IIT/ICT-Series/README.md) et l'émergence multi-échelles. C'est la partie la plus spéculative.

<a id="lean"></a>

#### Pont vers les Preuves Formelles (Lean 4) — différenciant CoursIA

Un carnet montre un résultat sur les cas qu'il essaie ; une preuve l'établit pour tous les cas couverts par ses hypothèses. Lean 4 en vérifie chaque étape, à partir de Mathlib, une bibliothèque de mathématiques déjà démontrées. Chaque projet Lean est un dossier dont le nom finit par `_lean`. Une étape admise s'y écrit `sorry` ; un projet « complet » n'en contient aucune.

| Famille | Ce que dit le théorème | Projet Lean | Carnet | État |
|---|---|---|---|---|
| Search | Une estimation « consistante » ne dépasse jamais le coût restant, condition dont A\* a besoin. | [search_lean](Search/search_lean/README.md) | [Search-03e](Search/Part1-Foundations/InformedSearch/Search-03e-AStar-Optimality-Lean-Python.ipynb) | Complet ; A\* lui-même n'est pas modélisé |
| Sudoku | Rayer un candidat selon les règles ne fait perdre aucune solution. | [sudoku_lean](Sudoku/sudoku_lean/README.md) | [Sudoku-19](Sudoku/Sudoku-19-Lean-Propagation-Lean.ipynb) | Complet |
| Argumentation | Tout débat a un plus petit ensemble d'arguments défendables, inclus dans toute position complète (Dung). | [argumentation_lean](SymbolicAI/Tweety/argumentation_lean/README.md) | [Tweety-05b](SymbolicAI/Tweety/Tweety-05b-Argumentation-Lean.ipynb) | Complet |
| Planification | Un plan qui réussit réussit encore si l'on oublie ce que les actions détruisent. | [planning_lean](SymbolicAI/Planners/planning_lean/README.md) | [Planners-05b](SymbolicAI/Planners/02-Classical/Planners-05b-Lean-Relaxation-Lean.ipynb) | Complet |
| SmartContracts | Après toute suite d'opérations, la somme des soldes d'un jeton ERC-20 égale l'offre totale. | [erc20_lean](SymbolicAI/SmartContracts/erc20_lean/README.md) | [SC-07c](SymbolicAI/SmartContracts/02-Solidity-Advanced/SC-07c-ERC20-Lean.ipynb) | Complet ; réentrance non traitée |
| Lean (Conway) | On ne peut pas fixer d'avance le résultat de toutes les mesures quantiques (Kochen-Specker, puis théorème du libre arbitre). | [conway_lean](SciencesCalcul/Informatique/Automata/conway_lean/README.md) | [Lean-13](SciencesCalcul/Physique/InformationQuantique/Lean-13-Kochen-Specker-Lean-Python.ipynb), [Lean-13e](SciencesCalcul/Physique/InformationQuantique/Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python.ipynb) | Démontrés ; une étape sur [Hashlife](SciencesCalcul/Informatique/Automata/GOL-07-Hashlife-Correctness-Lean.ipynb) reste admise |
| Probas | Des prix de paris non additifs font perdre leur auteur à coup sûr. Une utilité espérée respecte les axiomes de Von Neumann-Morgenstern. | [decision_theory_lean](Probas/DecisionTheory/decision_theory_lean/README.md) | [DecInfer-01c](Probas/DecisionTheory/DecInfer/DecInfer-01c-Coherence-Lean.ipynb), [DecInfer-01b](Probas/DecisionTheory/DecInfer/DecInfer-01b-ExpectedUtility-Lean.ipynb) | Démontrés, sans la réciproque ; l'optimalité de [Gittins](Probas/DecisionTheory/DecInfer/DecInfer-07b-Gittins-Lean.ipynb) reste admise |
| GameTheory, vote | Dès trois options, aucun classement collectif ne respecte à la fois l'unanimité, l'indépendance et l'absence de dictateur (Arrow). Avec Sen et l'électeur médian. | [social_choice_core_lean](GameTheory/SocialChoice/social_choice_core_lean/README.md) | [ChoixSocial-01b](GameTheory/SocialChoice/ChoixSocial-01b-Lean-SocialChoice-Formal-Lean.ipynb) | Complet |
| GameTheory, coopération | Un seul partage respecte les axiomes de Shapley ; un critère exact dit quand un partage stable existe (Bondareva-Shapley) ; Gale-Shapley donne des mariages stables. | [game_theory_lean](GameTheory/game_theory_lean/README.md) | [GameTheory-15b](GameTheory/GameTheory-15b-Lean-CooperativeGames-Lean.ipynb) | Complet |
| ML | Si une marge sépare les données, le perceptron s'arrête après un nombre borné de corrections. | [learning_theory_lean](ML/learning_theory_lean/README.md) | [MLC-08d](ML/DataScienceWithAgents/02-ML-Cours/MLC-08d-Novikoff-Convergence-Lean.ipynb) | Complet |
| QuantConnect | Une seule fraction du capital maximise la croissance d'un pari répété (Kelly). | [kelly_lean](QuantConnect/kelly_lean/README.md) | [Kelly-00](QuantConnect/kelly_lean/Kelly-00-Companion-Lean.ipynb) | Complet |
| IIT | Un réseau peut être intégré, quelle que soit la façon de le couper, et se figer après deux pas. | [iit_lean](IIT/iit_lean/README.md) | [IIT-09](IIT/IIT-09-Capstone-Integre-et-Trivial-Lean.ipynb) | Complet |
| Compression | Aucun code préfixe n'est plus court en moyenne que celui de Huffman. | [Compression_lean](SciencesCalcul/Informatique/Compression/Compression_lean/README.md) | [Compression-01b](SciencesCalcul/Informatique/Compression/Compression_lean/Compression-01b-Kraft-McMillan-Lean.ipynb) | Complet |
| Nœuds | Aucun mouvement permis ne défait le nœud de trèfle. | [knot_lean](SciencesCalcul/Mathematiques/Noeuds/knot_lean/README.md) | [KNOTS-03](SciencesCalcul/Mathematiques/Noeuds/KNOTS-03-Companion-Formel-Lean-Python.ipynb) | Démontré ; le résultat de Piccirillo, entre autres, reste admis |

**Ce qu'une preuve garantit.** Elle vaut pour le modèle écrit en Lean : l'invariant ERC-20 porte sur une description mathématique du jeton, et non sur le code Solidity déployé. Faites dire aux étudiants ce que le modèle laisse de côté.

**Pour continuer.** Le [README de la série Lean](SymbolicAI/Lean/README.md) et la [carte du matériau Lean](../docs/reference/lean-material-map.md) recensent les autres projets, dont [Grothendieck](SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean/README.md) ; `python scripts/lean/count_code_sorry.py --json` recompte les étapes admises. Celles de [linear_lean](SciencesCalcul/Mathematiques/AlgebreLineaire/linear_lean/README.md) sont des exercices d'algèbre à démontrer.

## Approfondissements — au-delà du parcours principal

### Préparer une comparaison entre langages

Écrivez d'abord ce qui doit être identique dans les deux programmes : le modèle, les entrées, la mesure et, pour une simulation, le tirage aléatoire.

- **Même problème, deux solveurs.** Pour [les contraintes](Search/Part2-CSP/README.md), comparez les règles et la valeur de l'objectif : deux solutions différentes peuvent atteindre le même optimum.
- **Même modèle, deux algorithmes d'inférence.** Dans [les trajets du cycliste](Probas/Infer/Infer-02-Gaussian-Mixtures-CSharp.ipynb), l'un place la première composante à 15,07 minutes, l'autre à 26,23 : les étiquettes se sont échangées. Rapprochez d'abord les distributions prédites.
- **Même mesure, deux protocoles.** Pour [un classifieur](ML/README.md), vérifiez la partition des exemples, la classe positive et le seuil. Pour [une stratégie de marché](QuantConnect/README.md), ajoutez les dates, les instruments accessibles et les frais.
- **Même idée, un programme et un théorème.** Pour [l'intégration par coupes](IIT/iit_lean/README.md), lisez la propriété étudiée en Lean avant le nombre calculé par PyPhi : les définitions diffèrent.

### Parcours thématiques

Cinq pages suivent un domaine à travers les séries :

- [IA classique](../docs/curriculum/ia-classique.md) : recherche, contraintes, Sudoku, planification
- [IA symbolique](../docs/curriculum/ia-symbolique.md) : Lean, Tweety, Web sémantique, planification
- [Recherche avancée](../docs/curriculum/recherche.md) : Infer.NET, Pyro, IIT, renforcement, théorie des jeux
- [Trading algorithmique](../docs/curriculum/trading.md) : QuantConnect, ML, Probas
- [GenAI multimodale](../docs/curriculum/genai.md) : image, son, vidéo, texte

D'autres racontent un trajet dans un ordre choisi, avec son public et ses prérequis :

- [Accéléré vers GenAI](../docs/curriculum/genai-rush.md) (~8-10 h), par API et sans carte graphique
- [Recherche et corpus](../docs/curriculum/aima-walk.md) (~25-30 h), pour relire AIMA en exécutant les carnets
- [IA hybride](../docs/curriculum/ia-hybride.md) (~5-7 h) : un modèle de langage propose, un moteur formel vérifie
- [IA symbolique et formalisation](../docs/curriculum/symbolic-formalization.md), du symbole à la preuve
- [Le décideur face à un système d'IA](../docs/curriculum/decideur.md), sans code à écrire
- [IA, société et responsabilité](../docs/curriculum/ia-societe-responsabilite.md) et [matching RH équitable](../docs/curriculum/matching-rh.md), pour auditer un système

## Parité Python / .NET / Lean — différenciant structurant

Beaucoup de carnets existent en plusieurs langages, avec la même progression. Suivez-les dans le langage que vous pratiquez, ou servez-vous-en pour en apprendre un autre.

| Famille | Python | C# / .NET | Rust | Lean 4 |
|---|---|---|---|---|
| Search | ● | ● | ◐ | ◐ |
| Sudoku | ● | ● | ● | ◐ |
| SymbolicAI | ● | ● | ◐ | ● (série Lean) |
| Probas | ● (PyMC) | ● (Infer.NET) | ◐ | ◐ |
| GameTheory | ● (OpenSpiel) | ● | ● | ◐ |
| ML | ● (scikit-learn) | ◐ (ML.NET) | ◐ | ◐ |
| NLP | ● | ● | ◐ | — |
| GenAI | ● | ◐ (Semantic Kernel) | ◐ | — |
| QuantConnect | ● | ◐ (options) | ◐ | ◐ |
| IIT / ICT | ● (PyPhi) | ● | ◐ | ◐ |
| Mathématiques, informatique | ● | ● | ● | ◐ (`conway_lean`, `Compression_lean`, `busybeaver_lean`…) |
| Physique | ● | ● | ◐ | ◐ (`chaines_lean`) |
| Biologie, géographie, droit | ● | ◐ | ◐ | — |
| CaseStudies, cross-series | ● | ◐ | ◐ | — |

● : une grande part de la famille, ou une sous-série entière. ◐ : quelques carnets ou un projet. — : absent. Le README de chaque série donne les éditions disponibles.

**Ce que la comparaison apprend.** Deux programmes corrects peuvent rendre deux nombres différents. Dans [un même problème, deux moteurs](Probas/DecisionTheory/voi/README.md), un test sismique vaut 253 000 € selon Infer.NET, qui calcule les probabilités, et 252 796 € selon PyMC, qui les estime par tirages. Si le test coûte 60 000 €, les deux conseillent de le faire ; à 252 900 €, ils se contrediraient. La décision à prendre dit donc si l'écart est acceptable.

**Un exemple sans hasard.** Un [essai de la série GenAI](GenAI/_research/README.md) découpe les mêmes textes en C# et en Python pour un modèle Qwen. Les résultats ne coïncident qu'une fois alignés les réglages des bibliothèques : séparation des mots, codage par octets, forme des caractères accentués, symboles ajoutés. Un [registre](../scripts/notebook_tools/twin_pairs.d/) note les écarts connus entre éditions.

## Galerie de rendus — un aperçu visuel du dépôt

Ces figures sortent de carnets exécutés. Dans chaque dossier `assets/readme/`, un fichier `MANIFEST.md` en cite la source.

![Trois règles de vote jugées sur trois critères ; chacune échoue sur un critère, en rouge.](GameTheory/SocialChoice/assets/readme/sc-arrow.png)

**Le théorème d'Arrow, 1951 (GameTheory, vote).** Chaque règle échoue sur un critère. Avec Borda ou la pluralité, le classement de deux options dépend d'une troisième. Trois exemples ne prouvent rien de général ; [`Arrow.lean`](GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/Arrow.lean) démontre l'impossibilité pour un nombre fini d'électeurs ([version anglaise](GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/Arrow_en.lean)).

![Triangle des partages entre trois firmes : un hexagone vert entoure une étoile rouge.](GameTheory/assets/readme/gt15-shapley.png)

**Le cœur et la valeur de Shapley, 1953 (GameTheory, coopération).** Dans [ce jeu à trois firmes](GameTheory/GameTheory-15-CooperativeGames-Python.ipynb), la valeur d'un groupe est le carré de sa taille. L'hexagone, le cœur, contient les partages que personne n'a intérêt à quitter : au moins 1 par firme et 4 par paire, sur un total de 9. L'étoile marque la valeur de Shapley, (3, 3, 3), dont l'unicité est démontrée dans [`Shapley.lean`](GameTheory/game_theory_lean/CooperativeGames/Shapley.lean).

![Poker de Kuhn : une utilité moyenne qui oscille, et des fréquences de mise en dessous des étoiles.](GameTheory/assets/readme/gt13-cfr.png)

**L'apprentissage au poker de Kuhn (GameTheory).** [L'algorithme CFR](GameTheory/GameTheory-13-ImperfectInfo-CFR-Python.ipynb) (Zinkevich et coauteurs, 2007) joue 10 000 parties d'entraînement contre lui-même. La courbe rouge oscille autour de la valeur théorique, −1/18, sans s'y poser. La garantie porte sur la stratégie moyenne, dont un adversaire parfait ne tirerait presque rien (0,0015). Les barres restent sous les étoiles parce que le jeu a plusieurs équilibres ; dans tous, comme ici, on mise trois fois plus souvent avec un roi qu'avec un valet.

![Modèle de Gray-Scott : un carré central au départ, des taches à la fin.](IIT/ICT-Series/assets/readme/ict9-gray-scott.png)

**La naissance d'un motif (IIT, trajectoires causales).** Deux substances réagissent et diffusent sur une grille ([modèle de Gray-Scott](IIT/ICT-Series/ICT-05b-AgencyRegeneration-Python.ipynb)). Au pas 6 000, le carré de départ a donné des taches qui s'entretiennent seules. Si l'on efface un quart de la grille, un motif du même type revient, sans mémoire de chaque point ; avec une simple diffusion, rien ne revient.

![Valeur et coût de trois sources d'information pour un assureur.](Probas/DecisionTheory/Actuariat/assets/readme/information.png)

**Le prix d'une information (Probas, actuariat).** C'est la figure du deuxième sujet de travaux pratiques : en bleu ce qu'apporte chaque mesure, en orange son coût, en pointillé le plafond de l'information parfaite. Seul l'examen médical vaut plus qu'il ne coûte.

![Spectrogramme : 50 Hz vers 0,3 seconde, puis 200 Hz vers 1,3 seconde.](SciencesCalcul/Informatique/SignalProcessing/assets/readme/spectrogramme.png)

**Deux notes dans le temps (SciencesCalcul, signal).** Jouées dans l'ordre inverse, ces deux notes donnent le même spectre global. [Le spectrogramme](SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-05-Temps-Frequence-Spectrogramme-Ondelettes-Python.ipynb) découpe le signal en courtes fenêtres et montre l'ordre. Servez-vous-en pour le quatrième sujet.

**Lire la galerie en cours.** Donnez une figure sans son commentaire, et demandez quelle affirmation pourrait être prouvée et laquelle resterait à mesurer.

## Un dépôt vivant — maintenu par une flotte d'agents

Des agents d'IA, pour l'essentiel des sessions Claude Code, écrivent et entretiennent la plus grande partie du dépôt, sous la direction d'un enseignant. L'historique public permet d'examiner cette organisation.

**Ce que font les agents.** Ils écrivent, exécutent et relisent des carnets, tiennent les README et le [catalogue](../COURSE_CATALOG.generated.md), et trient les contributions, avec des [agents spécialisés](../docs/reference/subagents-reference.md) pour les tâches répétitives. Une erreur qui se reproduit devient une règle versionnée, relue à chaque session.

**Ce qu'un humain décide.** L'orientation des cours, les choix pédagogiques discutables, les questions de licence, de sécurité ou de vie privée, et tout changement important des règles. Les agents transmettent ce qui les dépasse ([guide de contribution](../CONTRIBUTING.md)). Les carnets étant relus surtout par des agents, des [spécialistes sont invités](../docs/cadrage/relecture-specialistes.md) à en examiner de petits lots ; chaque remarque reçoit une réponse écrite.

**Comment on contrôle.** Un carnet modifié est proposé avec les sorties d'une exécution complète ; des contrôles automatiques vérifient leur présence, sans réexécuter. Une revue indépendante, humaine ou automatique, compare l'annonce au changement réel. Remplacer [une preuve par une étape admise](../.claude/rules/anti-regression.md), ou une vraie sortie par un message de repli, est un motif de refus.

**Ce que cela coûte.** Une page publie [les jetons consommés](../docs/cadrage/cout-visible-production-jetons.md), l'unité de texte que comptent les modèles, et la commande qui recalcule chaque chiffre.

En cours de génie logiciel, faites choisir une Pull Request fusionnée et demandez ce que personne n'a vérifié. La série [Vibe-Coding](GenAI/Vibe-Coding/README.md) enseigne ces pratiques.

## Technologies principales

| Domaine | Sujets | Outils |
|---|---|---|
| Langage | LLM, RAG, raisonnement, sentiment | GPT-5, Claude, modèles ouverts servis par vLLM, Transformers, TRL, Semantic Kernel |
| Image, vidéo | création, retouche, animation, vision | gpt-image, FLUX, Stable Diffusion, Diffusers, ComfyUI |
| Son | transcription, synthèse, clonage de voix, musique | Whisper, Kokoro, MusicGen, Demucs |
| Finance | trading, options, prévision | moteur LEAN, QuantConnect Cloud, scikit-learn, XGBoost, PyTorch, Chronos |
| Symbolique | RDF, satisfiabilité, preuve, contrats | Z3, Lean 4, Solidity |
| Optimisation | contraintes, métaheuristiques, recherche opérationnelle | OR-Tools (CP-SAT), MetaGeneticSharp |

Papermill exécute les carnets par lots ; des serveurs MCP (un protocole qui donne des outils aux agents) pilotent Jupyter et QuantConnect. [L'inventaire du livre *Hands-On AI Trading*](QuantConnect/BOOK_MAPPING.md) rattache les exemples des chapitres 04 à 08 aux carnets et aux projets. Versions : [README du dépôt](../README.md#outils-et-dépendances-externes) ; modèles hébergés : [documentation GenAI](../docs/genai/genai-services.md).

## Configuration requise

- **Une machine ordinaire** avec Python 3.10 ou plus (3.12 pour Probas) suffit à la plupart des carnets de Search, Sudoku, ML, Probas, SymbolicAI et QuantConnect.
- **Le SDK .NET 10** sert aux éditions C# ; **WSL**, aux carnets Lean sous Windows.
- **Docker et une carte graphique** servent surtout à héberger des modèles d'image, de son et de vidéo ([mémoire nécessaire](GenAI/00-GenAI-Environment/README.md), [commandes](../README.md#infrastructure-docker)).

L'installation par série est dans la [mise en route](../README.md#mise-en-route). Avant un TP, `python scripts/environment/check_series_environment.py --serie Sudoku` liste ce qui manque pour la série nommée.

## Ressources

[Index de la documentation](../docs/README.md) · [scripts](../scripts/) · [consignes des agents](../CLAUDE.md) · [tutoriel GitHub des TP](../docs/TUTORIEL-GITHUB-TP.md), à donner aux étudiants

### Validation

Depuis la racine, pour contrôler la structure des carnets d'une famille, puis les exécuter ([autres scripts](../README.md#scripts-et-validation)) :

```bash
python scripts/notebook_tools/notebook_tools.py validate MyIA.AI.Notebooks/ML --quick
python scripts/notebook_tools/notebook_tools.py execute GenAI --timeout 300
```
