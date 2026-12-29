---
pagetitle: "Machine learning — données, modèles et agents"
---

<!-- CATALOG-STATUS
series: ML
pedagogical_count: 296
breakdown: DataScienceWithAgents=105, ApprentissageParRenforcement=74, ApprentissageSymbolique=33, ML.Net=31, Vision=20, OrchestrationAgents=14, PythonDonnees=12, AgentsDonnees=7
maturity: BETA=284, ALPHA=8, DRAFT=4
-->

[↑ Parcours de notebooks](../README.md) · [Cours et supports sur l'apprentissage](../../slides/06-apprentissage/)

# Apprentissage automatique — des données au modèle et à la décision

L’apprentissage automatique étudie comment tirer de l’expérience une règle de prédiction ou de décision qui reste utile sur de nouveaux cas. Cette famille suit le cycle **données → représentation → entraînement → évaluation → usage**. Elle relie les pipelines classiques, les réseaux profonds, l’apprentissage symbolique, le renforcement et les agents de data science autour d'une même exigence : comprendre ce qui a été ajusté, sur quelles données et avec quel critère de réussite.

Trois portes s'adressent à des besoins différents. Les développeurs C# peuvent commencer par ML.NET ; les lecteurs Python peuvent construire leurs bases en manipulation de données puis en apprentissage ; les praticiens des agents apprennent à déléguer des opérations qu'ils savent contrôler. Les variantes C# et Python de ML.NET permettent de comparer les mêmes questions avec des bibliothèques différentes, sans imposer de suivre les deux langages.

Les bases de programmation suffisent pour l'entrée. Algèbre linéaire, probabilités et dérivées deviennent utiles pour comprendre l'optimisation et la généralisation ; les parcours profonds et formels précisent leurs prérequis supplémentaires. Vous apprendrez à préparer un jeu de données sans fuite d'information, choisir une métrique, comparer des modèles, interpréter leurs limites et évaluer un workflow automatisé.

Le fil Python et agents — de [Python pour la data science](PythonDonnees/README.md) à l'[orchestration Google ADK](OrchestrationAgents/README.md) — mène de la manipulation de données en Python à l'orchestration d'**agents LLM** qui écrivent et exécutent eux-mêmes le code d'analyse. Il tient en une thèse : on ne juge ce qu'un agent produit que si l'on sait faire soi-même ce qu'on lui délègue. Ses sous-séries numérotées de 01 à 05 construisent ce référent à la main — les données, l'apprentissage automatique, les réseaux de neurones, la vision, le signal ; les sous-séries 06 et 07 s'en servent pour encadrer des agents, d'un agent outillé avec LangChain jusqu'aux systèmes multi-agents de Google ADK.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) sépare parcours principal, approfondissements et recherche.

- **Vous découvrez** : choisissez ML.NET ou les fondations Python dans la table. La compréhension du cycle d'apprentissage précède le choix d'un modèle complexe. Chaque sous-série a son propre README, dont le parcours principal se lit par numéros nus, sans ouvrir une lettre.
- **Vous approfondissez** : ouvrez un thème — séries temporelles, vision, représentations du signal ou orchestration — après ses prérequis. « Ce que chaque sous-série apporte » résume le fil de chacune ; « Approfondissements » rassemble les carnets lettrés, les jumeaux de langage, les compagnons formels et l'auto-évaluation. Les lettres et variantes spécialisées restent regroupées dans les README de sous-série.
- **Vous enseignez ou cherchez un itinéraire** : « Des itinéraires par objectif » propose des enchaînements par objectif, à travers les sous-séries ; « Installation » dit ce qu'il faut avant d'ouvrir un carnet.
- **Vous cherchez des garanties ou des limites** : la section Recherche relie évaluation empirique, théorie de l'apprentissage et formalisations Lean. Elle distingue une observation sur un jeu de données d'un résultat sous hypothèses.

Ce README donne les articulations de la famille. Les pages locales portent le parcours carnet par carnet, les exercices et les environnements spécifiques. Chaque section annonce son public dans son titre ; les décomptes (carnets, cellules, maturité) vivent dans le [catalogue généré du dépôt](../../COURSE_CATALOG.generated.md), pas dans ce README.

Accès directs : [parcours](#parcours-principal--choisir-son-entrée) · [sous-séries Python](#ce-que-chaque-sous-série-apporte--licence) · [itinéraires par objectif](#des-itinéraires-par-objectif--découverte-et-licence) · [approfondissements](#approfondissements--licence-et-lectures-avancées) · [modèles et évaluation](#du-pipeline-aux-décisions--découverte-et-licence) · [interopérabilité](#du-modèle-au-programme-qui-lutilise--licence) · [réseaux, vision et signal](#ouvrir-les-modèles-profonds--licence-et-master) · [agents](#des-analyses-aux-agents--licence-et-lectures-avancées) · [projets](#mettre-les-acquis-en-pratique--licence-et-master) · [installation](#installation--choisir-lenvironnement-du-parcours) · [recherche](#pour-aller-plus-loin--recherche).

## Pourquoi ce fil Python et agents — Découverte

La data science traditionnelle suit un workflow manuel : charger, nettoyer, transformer, modéliser, évaluer. Ce fil introduit un **changement de paradigme** : orchestrer des agents LLM qui automatisent ce workflow. L'objectif n'est pas de remplacer le data scientist, mais de comprendre *quand* un agent accélère réellement le travail et *comment* l'encadrer.

Les fondations sont donc volontairement manuelles, et elles suivent toutes la même discipline : écrire le mécanisme, le vérifier contre une référence — une bibliothèque, un gradient numérique, une preuve Lean —, puis seulement l'utiliser comme une boîte. Le socle scikit-learn ouvre `fit()` avant de l'appeler ; le deep learning écrit la rétropropagation en NumPy avant PyTorch ; la vision écrit la convolution et la détection avant `torchvision` ; les ondelettes construisent la transformée avant PyWavelets et kymatio. C'est ce référent qui rend *jugeable* le travail d'un agent : la règle des 80/20 qui ouvre le Lab 4 le rappelle, la préparation des données reste le cœur du métier, l'agent l'accélère sans l'effacer.

Côté agents, chaque lab pose la question du cadre plutôt que de vendre l'autonomie. La trace d'un agent Pandas montre que sa réponse habille un calcul et non un chiffre deviné (Lab 7). La description qu'un modèle donne de son propre framework est générique : une réponse de modèle n'est pas une source (Lab 8). L'importance qu'un LLM attribue à un bloc de code est une estimation, pas une ablation mesurée (Lab 14). Sans identifiants cloud, l'agent BigQuery le dit au lieu de fabriquer des données (Lab 16). Et un rapport qui ne reçoit pas les résultats de l'exécution reste générique ou invente ses chiffres : le projet final le répare en exercice, en injectant ces résultats (Lab 17).

## Parcours principal — choisir son entrée

| Entrée | Ce qu'on y apprend | Public et prérequis | Suite naturelle |
|---|---|---|---|
| [ML.NET et jumeaux Python](ML.Net/README.md) | Construire des pipelines, entraîner et évaluer, puis aborder classification, prévision, recommandation, clustering et anomalies. | Développeur C# ; les jumeaux Python proposent une autre voie pour les mêmes questions. | Socle ML-01 à ML-04, puis thèmes ML-05 à ML-09 selon le besoin. |
| [01 — Python pour la data science](PythonDonnees/README.md) | Le strict nécessaire de Python, puis NumPy et Pandas, une visualisation qui répond à une question, l'audit et le nettoyage d'un jeu réel (manchots de Palmer) tenu dans un journal de décisions, les statistiques descriptives jusqu'au paradoxe de Simpson mesuré. Des tests unitaires accompagnent NumPy, Pandas et le nettoyage. | Débutant en data science avec des bases de Python ; aucune connaissance préalable de NumPy ou Pandas. | 02, ou directement 06. |
| [02 — Socle de machine learning](DataScienceWithAgents/02-ML-Cours/README.md) | Le machine learning avec scikit-learn, posé à la main : workflow et surapprentissage, descente de gradient, régressions, arbres et ensembles, biais-variance et ROC, non supervisé, SVM et k plus proches voisins, théorie PAC, grokking ; puis les gestes du praticien — réglage d'hyperparamètres, régularisation sparse, classes déséquilibrées, analyse d'erreurs, explicabilité, et la donnée comme responsabilité. | Après 01 ; dérivées et probabilités introduites au fil des paliers. | 03, ou 06 et 07 pour juger ce que les agents produisent. |
| [03 — Deep learning](DataScienceWithAgents/03-Deep-Learning/README.md) | Le deep learning ouvert couche par couche : théorie de l'information, rétropropagation et optimiseurs écrits en NumPy puis vérifiés contre PyTorch, régularisation, attention jusqu'à un mini-GPT, grokking et double descente, modèles génératifs, distillation, apprentissage contrastif, quantification ; puis le passage à l'échelle — `diffusers`, budget mémoire d'un entraînement, collectives, découpage DDP / ZeRO / FSDP — et le diagnostic d'un entraînement qui n'apprend pas. | Après 02 (descente de gradient, grokking). | 04. |
| [04 — Vision](Vision/README.md) | Le neurone convolutif écrit à la main, la ConvNet profonde et ce que la connexion résiduelle répare, le transfer learning sur un ResNet18 pré-entraîné ; puis la détection d'objets, d'une grille d'anchors écrite à la main aux détecteurs de `torchvision` et d'`ultralytics`, jusqu'aux scènes difficiles. | Après 03 ; PyTorch et manipulation des images ; entraînements de détection mesurés sur GPU. | 05, ou les agents. |
| [05 — Ondelettes et scattering](Vision/Scattering/README.md) | La construction des ondelettes, en une puis deux dimensions, et le débruitage par seuillage se lisent dans la série [SignalProcessing](../SciencesCalcul/Informatique/SignalProcessing/README.md) ; la sous-série Scattering construit à la main la cascade de scattering, la confronte à kymatio sur les mêmes bancs, puis compare cette représentation construite aux caractéristiques apprises d'un ResNet18. | Algèbre linéaire et transformée de Fourier discrète ; 04 éclaire l'étape de synthèse. | 06. |
| [06 — Agents de données — LangChain / LangGraph](AgentsDonnees/README.md) | Des chaînes LCEL sur des documents (appel d'offres, CVs fictifs), le nettoyage et la modélisation écrits à la main, puis un agent ReAct et un agent qui écrit et exécute son propre code Pandas, dont la trace se vérifie. | Après 01 ; 02 conseillé pour juger les résultats ; clé API OpenAI. | 07. |
| [07 — Orchestration d'agents — Google ADK](OrchestrationAgents/README.md) | Des agents multi-fournisseurs à outils typés, la boucle planificateur-codeur-vérificateur et le pipeline DS-STAR, la recherche de solutions MLE-STAR (ablation, simulateur de compétition Kaggle), un agent BigQuery et un projet final ; des carnets d'approfondissement mesurent orchestration, transfert entre agents, persistance de session et consommation de jetons. | Après 06 et le socle 02 ; clé d'un fournisseur ou modèle local. | Les autres séries du dépôt (voir « Pour aller plus loin »). |
| [Apprentissage symbolique](ApprentissageSymbolique/README.md) | Apprendre à partir de connaissances existantes plutôt que de données brutes : espace d'hypothèses et espace de versions, apprentissage guidé par la connaissance (EBL, RBL), programmation logique inductive, apprentissage actif d'automates, puis intégration neuro-symbolique. | Licence ; logique propositionnelle et notions d'apprentissage supervisé suffisent pour commencer. Neuf jumeaux C# (.NET Interactive). | Carnets de recherche 12 à 15 ; les logiques formelles et les solveurs de la famille [SymbolicAI](../SymbolicAI/README.md). |
| [Apprentissage par renforcement](ApprentissageParRenforcement/README.md) | Apprendre à décider par l'expérience : entraîner un agent avec Stable-Baselines3 et Gym, puis reconstruire DQN, PPO, SAC et GRPO depuis zéro en PyTorch, jusqu'au post-training des LLMs. | Licence ; notions d'apprentissage supervisé et bases de Python/PyTorch. Jumeaux C# pour une partie des carnets (.NET Interactive). | Post-training des LLMs ([GenAI / PostTraining](../GenAI/PostTraining/README.md)) et RL appliqué au trading ([QuantConnect](../QuantConnect/README.md)). |

Le fil Python va des données aux agents, en sept sous-séries numérotées de 01 à 07. Une seule bifurcation : après le socle 02, la branche 03 → 04 → 05 (réseaux, vision, signal) est un approfondissement, pas un passage obligé avant les agents. La sous-série 06 suppose 01 et gagne à suivre 02, dont elle réutilise les gestes d'évaluation ; son pendant transversal, l'orchestration d'agents hors data science, vit dans la série [AgentSystems](../cross-series/AgentSystems/README.md). La série [ApprentissageSymbolique](ApprentissageSymbolique/README.md) se lit seule : elle apprend à partir de connaissances explicites — règles, programmes logiques, graphes — là où les autres parcours partent de données. La série [ApprentissageParRenforcement](ApprentissageParRenforcement/README.md) prend la suite du socle ML : elle apprend à décider par l'expérience et se prolonge vers le post-training des LLMs.

```mermaid
flowchart TD
    CS["C# : ML.NET 01–04"] --> THEMES["Prévision, recommandation, clustering, anomalies"]
    PY["Python : données"] --> ML["Socle ML : modèles et évaluation"]
    ML --> DL["Deep learning"]
    DL --> V["Vision"]
    ML --> S["Ondelettes et scattering"]
    V -. "pont facultatif" .-> S
    PY --> A["Agents de données"]
    ML -. "juger les résultats" .-> A
    A --> O["Orchestration et vérification"]
```

## Ce que chaque sous-série apporte — Licence

### 01 — Python pour la data science

La porte d'entrée, en amont de NumPy et Pandas : le Python nécessaire pour lire la suite (types, structures, fonctions, fichiers, lecture d'une trace d'erreur), puis les gestes que la data science suppose acquis. NumPy y est abordé par la vectorisation et par les contrats de forme des tableaux, Pandas par les jointures et les valeurs manquantes. La visualisation part d'une question et choisit le graphique qui y répond, Matplotlib d'abord, Seaborn ensuite. Le nettoyage d'un jeu réel, les manchots de Palmer dans leur version brute, consigne chaque décision dans un journal et reproduit la référence publiée. Les statistiques descriptives vont jusqu'au paradoxe de Simpson, mesuré sur les données. La provenance des données est documentée dans `data/PROVENANCE.md`, et des tests unitaires (`tests/`) couvrent NumPy, Pandas et le nettoyage. Le [Lab 1](AgentsDonnees/Day1-Foundations/Labs/AgD-01-PythonForDataScience-Python.ipynb) de la sous-série 06 met ces gestes en pratique sur des ventes synthétiques.

### 02 — Socle de machine learning

Le maillon qui manquait entre NumPy/Pandas et les labs agents : un socle qui pose le workflow, un modèle ou une métrique comme un sujet en soi, avec les vraies API scikit-learn exécutées. Les numéros nus suivent l'arc classique — workflow (2.1), optimisation (2.2), famille de modèles (2.3, 2.4, 2.7), évaluation (2.5), non supervisé (2.6), cadre théorique (2.8) et épilogue sur le grokking (2.9). Le parcours se prolonge par les gestes du praticien : réglage d'hyperparamètres par grille, hasard et TPE (2.10), régularisation sparse (2.11), classes déséquilibrées où la précision ment (2.12), diagnostic d'un modèle entraîné par tranches (2.13), explication d'une décision individuelle par SHAP, LIME et contrefactuels (2.14). Il se clôt sur la donnée comme responsabilité (2.15) : une inférence d'appartenance menée pour de vrai, la confidentialité différentielle écrite à la main puis confrontée à `diffprivlib`, une datasheet et une model card. Les premiers carnets intègrent des questions d'auto-évaluation (voir « Approfondissements »). Les jeux réels viennent de scikit-learn (`load_breast_cancer`, `load_digits`) ou sont fournis avec la série (German Credit pour 2.14).

### 03 — Deep learning

Le chaînon entre le gradient ouvert sur une droite (2.2) et le premier réseau entraîné en boîte noire (2.9) : la rétropropagation écrite à la main. Chaque mécanisme est implémenté en NumPy pur, vérifié par différence finie et par parité pas à pas avec PyTorch, puis relié à l'API que consomment les autres séries du dépôt. Le parcours va de la théorie de l'information (3.0) aux optimiseurs, à la régularisation et à l'attention jusqu'à un mini-GPT entraîné dans le carnet (3.1 à 3.4). Suivent les phénomènes de généralisation, les modèles génératifs (VAE, GAN, diffusion), la distillation, l'apprentissage contrastif et la quantification écrite bit à bit (3.5 à 3.9). Le fil s'étend ensuite au passage à l'échelle. La bibliothèque `diffusers` est confrontée aux implémentations maison (3.10). Le budget mémoire d'un entraînement est calculé à la main puis mesuré (3.11). L'anneau `all-reduce` est écrit contre l'appel natif (3.12). DDP, ZeRO et FSDP sont mesurés à plusieurs rangs, avec le parallélisme de pipeline (3.13). Le parcours se termine par une méthode pour diagnostiquer un entraînement qui n'apprend pas (3.14). Les carnets qui exigent un noyau dédié ou un matériel particulier, jusqu'aux deux cartes réelles de 3.13b, le disent dans le README de la sous-série.

### 04 — Vision

La même discipline appliquée à l'image. Le neurone convolutif est écrit à la main, avec parité NumPy ↔ torch (4.1). La pile profonde montre pourquoi le gradient meurt sans connexion résiduelle (4.2). Le transfer learning greffe une tête sur un ResNet18 pré-entraîné et compare les régimes gelé et fine-tuné (4.3). La série s'est ensuite étendue à la détection d'objets. Une grille d'anchors, une loss, un décodage par NMS et un mAP sont d'abord calculés à la main (4.4). Les détecteurs pré-entraînés de `torchvision` sont ensuite fine-tunés sur le même terrain (4.5). YOLO sous `ultralytics` affronte enfin un générateur de scènes difficiles, et l'on y lit un protocole de mesure qui peut masquer la dégradation (4.6).

### 05 — Ondelettes et scattering

Comment représenter un signal pour que l'essentiel tienne en peu de nombres, puis pour que deux images décalées se ressemblent encore ? Le fil commence dans la série [SignalProcessing](../SciencesCalcul/Informatique/SignalProcessing/README.md) : l'ondelette 1D ([05b](../SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-05b-Ondelettes-1D-From-Scratch-Python.ipynb)) et l'ondelette 2D ([06b](../SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-06b-Ondelettes-2D-From-Scratch-Python.ipynb)) y sont construites à la main. La sous-série [Scattering](Vision/Scattering/README.md) prend la suite : la cascade de scattering, sur image puis sur signal, en mesurant son invariance par translation (WS-00c, WS-00d). Elle confronte ensuite ces moteurs aux bibliothèques de référence : débruitage par estimateurs adaptatifs ([06c — Débruitage (ex WS-01)](../SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-06c-Debruitage-Images-Seuillage-Estimateurs-Python.ipynb), dans SignalProcessing), puis kymatio contre le moteur maison : l'implémentation vectorisée achète la vitesse et la mémoire, mais ne garantit pas la précision, qui dépend des filtres (WS-02). Elle referme l'arc sur la question de synthèse (WS-03). Le scattering, construit, gagne le test propre ; le ResNet18, appris, gagne la robustesse au décalage. Aucune des deux représentations ne domine tous les axes.

### 06 — Agents de données — LangChain

Le track LangChain laisse au modèle un peu plus de liberté à chaque palier, et montre chaque fois comment le contrôler. Les chaînes LCEL `prompt | llm` des Labs 2 et 3 suivent un chemin écrit d'avance, et leur sortie structurée se relit. L'agent du Lab 6 choisit son outil dans le graphe ReAct de `create_react_agent`, autour d'un outil volontairement minimal. L'agent du Lab 7 écrit et exécute son propre code Pandas (motif CodeAct), et sa trace prouve que la réponse vient du calcul. Entre les deux, les Labs 1, 4 et 5 restent écrits à la main. Le Lab 5 change de jeu de données pour sa classification et dit pourquoi : le fichier nettoyé au Lab 4 est trop petit pour qu'un modèle s'y évalue.

### 07 — Orchestration d'agents — Google ADK

Le track Google ADK, organisé en journées, passe de l'agent unique au système d'agents.

- **Fondations (Labs 8 et 9)** : le fournisseur se choisit par configuration, les sessions portent l'état conversationnel, et une réponse de modèle sur ADK lui-même n'est pas une source. Le premier agent ADK appelle des outils Pandas typés, dont chaque appel est observable et chaque résultat recalculable ; le carnet le compare explicitement à l'agent LangChain du Lab 7.
- **DS-STAR (Labs 10 à 12)** : le profil d'un fichier est calculé de façon déterministe et reste la source des chiffres ; l'agent ADK l'interprète en appelant un outil, ce que sa trace permet de compter. Dans la boucle planificateur-codeur-exécuteur-vérificateur, la version pilotée par le seul texte du modèle échoue sur une colonne mal nommée, tandis que la boucle ADK, dont le planificateur lit le schéma par l'outil `get_dataset_schema`, réussit. Le pipeline complet juge chaque analyse par double ancrage : le verdict du vérificateur, et le même calcul refait en Pandas hors LLM.
- **MLE-STAR (Labs 13 à 15)** : la recherche d'articles interroge réellement arXiv (Papers With Code y est simulé), et le squelette de code proposé reste plausible mais non validé. L'importance des blocs de code est une estimation du LLM, pas une ablation mesurée, et le code raffiné ajoute une validation croisée imbriquée. Un simulateur de compétition Kaggle exécute le code évalué et rapporte aussi un cas faible.
- **Production (Labs 16 et 17)** : un agent route une question vers SQL (BigQuery) ou vers Python et, sans identifiants, renvoie `BQ_CREDENTIALS_MISSING` au lieu d'inventer des données. Le projet final assemble agents ADK et composants déterministes ; il montre une boucle qui ne converge pas en un seul passage, et un rapport qui, privé des résultats de l'exécution, reste générique — l'exercice le corrige en les lui injectant.

Le code partagé vit à côté des labs : `config/providers.py` lit le fichier `.env` du dossier, et `utils/` porte le runtime ADK, l'orchestrateur et le `ConversationRunner`, avec leurs tests.

## Approfondissements — Licence et lectures avancées

Les carnets lettrés ne sont pas des étapes : chacun approfondit un palier et se lit après lui. Le README de chaque sous-série les présente palier par palier, avec leurs mesures ; voici la carte.

### Autour du socle ML (02)

- **Autour de 2.3** : [2.3b](DataScienceWithAgents/02-ML-Cours/MLC-03b-Naive-Bayes-Generatif-Python.ipynb), le pont génératif par le classifieur naïf de Bayes ; [2.3c](DataScienceWithAgents/02-ML-Cours/MLC-03c-Regression-Grande-Dimension-Python.ipynb), la régression quand p > n (ridge, PCR, PLS) ; [2.3d](DataScienceWithAgents/02-ML-Cours/MLC-03d-Modele-Gaussien-LDA-QDA-Python.ipynb), l'analyse discriminante linéaire et quadratique.
- **Autour de 2.4** : [2.4b](DataScienceWithAgents/02-ML-Cours/MLC-04b-AdaBoost-From-Scratch-Python.ipynb), AdaBoost écrit à la main, borne d'erreur vérifiée.
- **Autour de 2.5** : [2.5b](DataScienceWithAgents/02-ML-Cours/MLC-05b-Calibration-Probabilites-Python.ipynb), la calibration des probabilités ; [2.5c](DataScienceWithAgents/02-ML-Cours/MLC-05c-Equite-Sous-Groupes-Python.ipynb), l'équité par sous-groupe ; [2.5d](DataScienceWithAgents/02-ML-Cours/MLC-05d-Derive-Distribution-Deploiement-Python.ipynb), la dérive de distribution au déploiement, avec des détecteurs réimplémentés puis confrontés à `alibi-detect`.
- **Autour de 2.7** : [2.7b](DataScienceWithAgents/02-ML-Cours/MLC-07b-SMO-From-Scratch-Python.ipynb), le solveur SMO écrit à la main (conditions KKT, gap de dualité) ; [2.7c](DataScienceWithAgents/02-ML-Cours/MLC-07c-SVM-SOTA-Comparison-Python.ipynb), LIBSVM lu sous le capot de `sklearn.svm.SVC`.
- **Autour de 2.8** : [2.8b](DataScienceWithAgents/02-ML-Cours/MLC-08b-Theorie-PAC-Lean.ipynb), les étapes de la borne PAC (Markov, Hoeffding, borne de l'union, ERM, complexité d'échantillon) suivies dans le lake Lean `learning_theory_lean` ; [2.8c](DataScienceWithAgents/02-ML-Cours/MLC-08c-Borne-Temoin-Concentration-Python.ipynb), la carte transversale et son compagnon numérique (témoin extrémal, inégalité de Hoeffding) ; [2.8d](DataScienceWithAgents/02-ML-Cours/MLC-08d-Novikoff-Convergence-Lean.ipynb), la convergence du Perceptron démontrée en Lean.
- **Autour de 2.9** : la famille du grokking et de l'interprétabilité — [2.9b](DataScienceWithAgents/02-ML-Cours/MLC-09b-GenEFT-Theorie-Effective-Python.ipynb) théorie effective, [2.9c](DataScienceWithAgents/02-ML-Cours/MLC-09c-Grokking-Diagrammes-Phases-Python.ipynb) diagrammes de phases, [2.9d](DataScienceWithAgents/02-ML-Cours/MLC-09d-Features-Circulaires-Helice-Nombres-Python.ipynb) features circulaires et hélice des nombres, [2.9e](DataScienceWithAgents/02-ML-Cours/MLC-09e-MIPS-Extraction-Programme-Python.ipynb) extraction du programme qu'un réseau implémente, [2.9f](DataScienceWithAgents/02-ML-Cours/MLC-09f-Grokking-Theorie-Effective-Lean.ipynb) le théorème démontré en Lean, [2.9g](DataScienceWithAgents/02-ML-Cours/MLC-09g-Geometrie-de-la-Verite-Python.ipynb) la vérité comme direction géométrique, [2.9h](DataScienceWithAgents/02-ML-Cours/MLC-09h-Grokking-Theoreme-Checkpoints-SAE-Python.ipynb) ce théorème mis à l'épreuve sur un réseau entraîné.
- **Autour de 2.11** : la chaîne de l'optimisation convexe — [2.11b](DataScienceWithAgents/02-ML-Cours/2.11b-Proximal-Operators-From-Scratch.ipynb) opérateurs proximaux (ISTA, FISTA), [2.11c](DataScienceWithAgents/02-ML-Cours/2.11c-Lasso-SOTA-Comparison.ipynb) le LASSO de scikit-learn et `LassoCV`, [2.11d](DataScienceWithAgents/02-ML-Cours/2.11d-Optimisation-ADMM-From-Scratch.ipynb) ADMM, [2.11e](DataScienceWithAgents/02-ML-Cours/2.11e-CVXPY-Optimisation.ipynb) CVXPY, [2.11f](DataScienceWithAgents/02-ML-Cours/2.11f-Comparaison-Optimisation-Convexe.ipynb) le tableau croisé de tous les solveurs.
- **Autour de 2.14** : [2.14b](DataScienceWithAgents/02-ML-Cours/2.14b-XAI-Shap-Attribution-Causal-Bridge.ipynb), le pont entre attribution et causalité, SHAP marginal contre SHAP conditionnel sur un graphe causal explicite.

### Autour du deep learning (03)

- [3.0b](DataScienceWithAgents/03-Deep-Learning/3.0b-Tenseurs-Strides-Vues-Python.ipynb) : le support mémoire d'un tenseur, strides et vues, avec parité PyTorch.
- [3.4c](DataScienceWithAgents/03-Deep-Learning/3.4c-MoE-from-scratch.ipynb) : la couche Mixture of Experts écrite à la main ; [3.4d](DataScienceWithAgents/03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-Python.ipynb) : les Fourier features et le biais spectral.
- [3.6b](DataScienceWithAgents/03-Deep-Learning/3.6b-Modeles-Generatifs-PyTorch.ipynb) à [3.6e](DataScienceWithAgents/03-Deep-Learning/3.6e-Modeles-Generatifs-Conditionnels-from-scratch.ipynb) : les génératifs en PyTorch, la diffusion, le score-SDE, puis la génération conditionnelle et le classifier-free guidance.
- [3.9b](DataScienceWithAgents/03-Deep-Learning/3.9b-Compression-Pruning-from-scratch.ipynb) et son compagnon CPU [3.9c](DataScienceWithAgents/03-Deep-Learning/3.9c-Pruning-From-Scratch.ipynb) : l'élagage construit à la main ; [3.9e](DataScienceWithAgents/03-Deep-Learning/3.9e-Compression-SOTA.ipynb) : la compression par l'écosystème `torch.ao` ; [3.9g](DataScienceWithAgents/03-Deep-Learning/3.9g-Compression-Comparatif-A-vs-B.ipynb) : le comparatif de toutes les méthodes sur le même ResNet-20.
- [3.13b](DataScienceWithAgents/03-Deep-Learning/3.13b-Deux-Cartes-Reelles-DDP-FSDP-nccl.ipynb) : le dispositif de 3.13 sur deux vraies cartes sous `nccl`, dans un conteneur Linux.

### Autour de la vision (04)

- [4.2b](Vision/CV-02b-Lean-GradientFlow-Vanishing-Lean.ipynb) : l'évanouissement du gradient formalisé en Lean.
- [4.4b](Vision/CV-04b-Detection-AnchorFree-From-Scratch-Python.ipynb) et [4.4c](Vision/CV-04c-Detection-FocalLoss-From-Scratch-Python.ipynb) : la détection sans anchors et la focal loss, écrites à la main.
- [4.5b](Vision/CV-05b-Detection-SOTA-Ultralytics-Python.ipynb), [4.5c](Vision/CV-05c-YOLOv5-Bench-Ultralytics-Python.ipynb) et [4.5d](Vision/CV-05d-Detection-SOTA-LibreYOLO-Python.ipynb) : les détecteurs d'`ultralytics`, un banc YOLOv5, puis LibreYOLO.
- [4.6b](Vision/4.6b-Detection-Adversarial-Camouflage.ipynb) et [4.6c](Vision/4.6c-Detection-Dazzle-Garment-StyleTransfer.ipynb) : le camouflage adversarial, puis un vêtement « dazzle » obtenu par transfert de style.

### Autour des ondelettes (05)

L'étape 00 n'a pas de carnet unique : [00a](../SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-05b-Ondelettes-1D-From-Scratch-Python.ipynb) (une dimension) et [00b](../SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-06b-Ondelettes-2D-From-Scratch-Python.ipynb) (deux dimensions) vivent dans la série [SignalProcessing](../SciencesCalcul/Informatique/SignalProcessing/README.md) ; [00c](Vision/Scattering/WS-00c-Scattering-from-scratch-Python.ipynb) (scattering sur image) et [00d](Vision/Scattering/WS-00d-Scattering-1D-from-scratch-Python.ipynb) (scattering sur signal) vivent dans la sous-série Scattering. Ils se lisent dans l'ordre.

### Autour de l'orchestration (07)

Les carnets lettrés du Lab 12 prolongent DS-STAR par des contrats de comportement du registre EPITA (#14058). Ce ne sont pas des jumeaux de langage.

- [12e](OrchestrationAgents/Day5-DS-Star/OA-12e-Session-Persistence-Python.ipynb) (C1b) : des tours isolés oublient, une conversation persistée par `ConversationRunner` se souvient.
- [12b](OrchestrationAgents/Day5-DS-Star/OA-12b-Sequential-Orchestration-Python.ipynb) (C4) : un orchestrateur explicite, au-dessus d'ADK, pose le plan avant l'exécution.
- [12c](OrchestrationAgents/Day5-DS-Star/OA-12c-Agent-Handoff-Python.ipynb) (C5) : le transfert natif `transfer_to_agent`, décidé par l'agent lui-même.
- [12d](OrchestrationAgents/Day5-DS-Star/OA-12d-Token-Usage-Python.ipynb) (C6) : la consommation de jetons, mesurée appel par appel, et un budget appliqué au-dessus d'ADK, qui n'en fournit pas.

### Jumeaux de langage et compagnons formels

Un **jumeau** partage le numéro et le contenu d'un carnet Python : on choisit l'implémentation, pas le contenu.

- **C#** (noyau `.net-csharp`, .NET Interactive ; MathNet et TorchSharp selon les carnets) : 2.2, 2.3b, 2.3c, 2.3d, 2.5, 2.5b, 2.5c, 2.7b, 2.7c, 2.11b, 2.11d, 2.13, 3.0, 3.0b, 3.1, 3.2, 3.4d, 4.1.
- **Rust** (noyau `rust`, crate `smartcore`) : 2.3b, 2.3c, 2.6, 2.7.

Un **compagnon formel** est un carnet lettré à part entière, sous le noyau `lean4-wsl`, qui démontre en Lean ce que le carnet du palier constate : [2.8b](DataScienceWithAgents/02-ML-Cours/MLC-08b-Theorie-PAC-Lean.ipynb), [2.8d](DataScienceWithAgents/02-ML-Cours/MLC-08d-Novikoff-Convergence-Lean.ipynb), [2.9f](DataScienceWithAgents/02-ML-Cours/MLC-09f-Grokking-Theorie-Effective-Lean.ipynb) et [4.2b](Vision/CV-02b-Lean-GradientFlow-Vanishing-Lean.ipynb).

### L'auto-évaluation formative

Le module [`auto_evaluation.py`](DataScienceWithAgents/auto_evaluation.py), à la racine de la série (#18207), pose des questions à trois moments d'un carnet : un diagnostic de prérequis avant, des vérifications pendant, des questions de transfert après. Il est formatif : aucune note, et rien n'est conservé au-delà de la session (`bilan_session()` en rend le décompte). La cellule s'exécute sans erreur tant que l'apprenant n'a pas répondu ; la correction ne s'affiche qu'une fois `reponse=None` remplacé par une lettre. Il est utilisé par les carnets 2.1 à 2.6 et par 2.4b.

## Des itinéraires par objectif — Découverte et Licence

Les parcours suivants donnent un premier objectif réalisable et une question à examiner à chaque passage. Un lecteur déjà à l'aise avec les données peut rejoindre directement l'étape d'entraînement ou d'évaluation ; un lecteur C# peut suivre ML.NET sans commencer par Python.

| Votre objectif | Enchaînement conseillé | Ce que vous devez pouvoir expliquer à l'arrivée |
|---|---|---|
| Construire votre première analyse prédictive en Python | [NumPy](PythonDonnees/notebooks/PyDS-02-Manipulation_de_Donnees_avec_NumPy-Python.ipynb) → [Pandas](PythonDonnees/notebooks/PyDS-03-Analyse_de_Donnees_avec_Pandas-Python.ipynb) → [workflow ML](DataScienceWithAgents/02-ML-Cours/MLC-01-Workflow-ML-Python.ipynb) → [régressions](DataScienceWithAgents/02-ML-Cours/MLC-03-Regression-lineaire-logistique-Python.ipynb) → [évaluation](DataScienceWithAgents/02-ML-Cours/MLC-05-Biais-Variance-CV-ROC-Python.ipynb). | Quelle est la cible, quelles données sont disponibles pour la prédire et comment estimer l'erreur sur de nouveaux exemples ? |
| Intégrer un modèle dans une application .NET | [Introduction](ML.Net/ML-01-Introduction-CSharp.ipynb) → [données et features](ML.Net/ML-02-Data-Features-CSharp.ipynb) → [entraînement](ML.Net/ML-03-Entrainement-AutoML-CSharp.ipynb) → [évaluation](ML.Net/ML-04-Evaluation-CSharp.ipynb) → [ONNX](ML.Net/ML-06-ONNX-CSharp.ipynb). | Quelles transformations accompagnent le modèle et quel contrat d'entrée doit respecter l'application qui l'appelle ? |
| Comprendre puis entraîner un réseau | [Gradient](DataScienceWithAgents/02-ML-Cours/MLC-02-Descente-de-gradient-Python.ipynb) → [rétropropagation](DataScienceWithAgents/03-Deep-Learning/DL-01-Retropropagation-Python.ipynb) → [optimisateurs](DataScienceWithAgents/03-Deep-Learning/DL-02-Optimisateurs-Python.ipynb) → [régularisation](DataScienceWithAgents/03-Deep-Learning/DL-03-Regularisation-Python.ipynb), puis [attention](DataScienceWithAgents/03-Deep-Learning/3.4-Attention-Transformer-From-Scratch.ipynb) ou [vision](Vision/README.md). | D'où vient le gradient, comment les poids sont-ils mis à jour et comment distinguer défaut d'optimisation et surapprentissage ? |
| Déléguer une analyse de données à un agent | [Lab 1 : données](AgentsDonnees/Day1-Foundations/Labs/AgD-01-PythonForDataScience-Python.ipynb) → [agents de données](AgentsDonnees/README.md) → [Lab 9 : outils ADK](OrchestrationAgents/Day4-Foundations/OA-09-First-ADK-Agent-Python.ipynb) → [Lab 11 : planifier et coder](OrchestrationAgents/Day5-DS-Star/OA-11-Planner-Coder-Loop-Python.ipynb) → [Lab 12 : workflow complet](OrchestrationAgents/Day5-DS-Star/OA-12-DS-Star-Workshop-Python.ipynb). | Qu'a calculé l'agent, avec quel outil, et comment vérifier son résultat indépendamment de sa réponse ? |
| Étudier les représentations du signal et de l'image | [Ondelettes 1D](../SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-05b-Ondelettes-1D-From-Scratch-Python.ipynb) → [ondelettes 2D](../SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-06b-Ondelettes-2D-From-Scratch-Python.ipynb) → [scattering](Vision/Scattering/WS-00c-Scattering-from-scratch-Python.ipynb) → [débruitage par seuillage](../SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-06c-Debruitage-Images-Seuillage-Estimateurs-Python.ipynb) → [scattering contre kymatio](Vision/Scattering/WS-02-Scattering-SOTA-Python.ipynb) → [comparaison avec ResNet](Vision/Scattering/WS-03-Synthese-Scattering-vs-ResNet-Python.ipynb). | Quelles variations la représentation conserve-t-elle, ce qu'une invariance construite garantit, et ce qu'elle ne garantit pas face à une représentation apprise ? |
| Comprendre un modèle avant de le confier à un agent | [2.1](DataScienceWithAgents/02-ML-Cours/MLC-01-Workflow-ML-Python.ipynb) → [2.3](DataScienceWithAgents/02-ML-Cours/MLC-03-Regression-lineaire-logistique-Python.ipynb) → [2.5](DataScienceWithAgents/02-ML-Cours/MLC-05-Biais-Variance-CV-ROC-Python.ipynb) → [2.12](DataScienceWithAgents/02-ML-Cours/2.12-Donnees-Desequilibrees.ipynb) → [2.13](DataScienceWithAgents/02-ML-Cours/2.13-Analyse-Erreurs.ipynb) → [2.14](DataScienceWithAgents/02-ML-Cours/2.14-Explicabilite-SHAP-LIME-Contrefactuels.ipynb). | Ce que mesure une métrique, quand elle ment, et où un modèle se trompe. |
| Ouvrir les réseaux de neurones | [2.2](DataScienceWithAgents/02-ML-Cours/MLC-02-Descente-de-gradient-Python.ipynb) → [2.9](DataScienceWithAgents/02-ML-Cours/MLC-09-Grokking-Generalisation-Python.ipynb) → [3.1](DataScienceWithAgents/03-Deep-Learning/DL-01-Retropropagation-Python.ipynb) → [3.2](DataScienceWithAgents/03-Deep-Learning/DL-02-Optimisateurs-Python.ipynb) → [3.4](DataScienceWithAgents/03-Deep-Learning/3.4-Attention-Transformer-From-Scratch.ipynb) → [4.1](Vision/CV-01-Conv-NumPy-Torch-Allclose-Python.ipynb) → [4.2](Vision/CV-02-ConvNet-Profonde-Residuelles-Python.ipynb) → [4.3](Vision/CV-03-TransferLearning-ResNet-Python.ipynb). | Pourquoi un réseau apprend, et ce que `loss.backward()` calcule. |
| Passer un entraînement à l'échelle | [3.11](DataScienceWithAgents/03-Deep-Learning/3.11-Budget-Memoire-Entrainement.ipynb) → [3.12](DataScienceWithAgents/03-Deep-Learning/3.12-Les-Collectives.ipynb) → [3.13](DataScienceWithAgents/03-Deep-Learning/3.13-Decouper-le-Modele-DDP-ZeRO-FSDP.ipynb) → [3.14](DataScienceWithAgents/03-Deep-Learning/3.14-Debug-Entrainement-N-Apprend-Pas-Python.ipynb). | Où va la mémoire, ce qui circule entre rangs, et quoi vérifier quand la perte ne baisse pas. |
| Concevoir un système d'agents data science | [Lab 8](OrchestrationAgents/Day4-Foundations/OA-08-ADK-Introduction-Python.ipynb) → [Labs 9 à 12](OrchestrationAgents/Day5-DS-Star/OA-12-DS-Star-Workshop-Python.ipynb) → [Labs 13 à 15](OrchestrationAgents/Day6-MLE-Star/OA-15-Kaggle-Challenge-Python.ipynb) → [Labs 16 et 17](OrchestrationAgents/Day7-Production/OA-17-Final-Project-Python.ipynb). | Comment découper planification, code, exécution et vérification. |
| Évaluer un agent sans le croire sur parole | [2.5](DataScienceWithAgents/02-ML-Cours/MLC-05-Biais-Variance-CV-ROC-Python.ipynb) → [2.13](DataScienceWithAgents/02-ML-Cours/2.13-Analyse-Erreurs.ipynb) → [Lab 7](AgentsDonnees/Day3-Data-Agents/Labs/Lab7-Data-Analysis-Agent/AgD-07-Data-Analysis-Agent-Python.ipynb) → [Lab 11](OrchestrationAgents/Day5-DS-Star/OA-11-Planner-Coder-Loop-Python.ipynb) → [Lab 14](OrchestrationAgents/Day6-MLE-Star/OA-14-Ablation-Refinement-Python.ipynb) → [Lab 17](OrchestrationAgents/Day7-Production/OA-17-Final-Project-Python.ipynb). | La différence entre une trace, un verdict de vérificateur, une estimation de LLM et une mesure. |

Pour une séance de cours, choisir un problème, une représentation et un contrôle donne un fil conducteur plus précis que parcourir des bibliothèques. Par exemple : prévoir une quantité et inspecter les résidus ; détecter une classe rare et déplacer le seuil ; comparer deux représentations d'une image ; faire vérifier une agrégation produite par un agent.

### Que reçoit le programme pour apprendre ?

| Question | Ce que vous fournissez | Ce que vous vérifiez |
|---|---|---|
| Cette observation appartient-elle à une classe connue ? | Des exemples étiquetés, des variables disponibles au moment de la prédiction et un protocole de séparation. | Dans [ML.NET](ML.Net/README.md) et le [cours Python](DataScienceWithAgents/02-ML-Cours/README.md), ajustez les transformations sur les seules données d’entraînement. Examinez ensuite les erreurs par classe. |
| Quelle règle reste compatible avec les exemples ? | Des observations, des connaissances de départ et un langage dans lequel écrire les hypothèses. | En [apprentissage symbolique](ApprentissageSymbolique/README.md), cherchez deux règles encore possibles et construisez un cas où leurs prédictions divergent. |
| Quelle action choisir aujourd’hui si elle change les possibilités de demain ? | Des états, des actions et des récompenses. Les conséquences d’un choix peuvent être connues ou devoir être apprises. | Dans [RL-05](ApprentissageParRenforcement/RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb), comparez une politique calculée à partir des transitions et une politique apprise en observant des trajectoires. |

Un [agent chargé d’analyser un tableau](AgentsDonnees/README.md) peut préparer et exécuter ces expériences. Pour évaluer son travail, conservez la requête, le code produit, le découpage des données et la métrique. Vous pourrez alors distinguer une erreur dans la préparation du jeu de données d’une erreur de prédiction du modèle.

## Du pipeline aux décisions — Découverte et Licence

### Poser la question avant de choisir un algorithme

En apprentissage supervisé, on dispose d'exemples d'entrée `X` et d'une cible `y` : une régression prédit une quantité, une classification prédit une classe ou ses probabilités. En non-supervisé, on cherche une structure sans disposer de cette cible pour guider l'ajustement : groupes, directions de variation ou observations atypiques. Une même table peut servir à plusieurs de ces questions ; le choix de la cible et de la mesure de réussite change le problème.

Les **paramètres** sont ajustés par l'apprentissage, comme les coefficients d'une régression ou les poids d'un réseau. Les **hyperparamètres** fixent des choix d'entraînement ou de modèle : profondeur d'un arbre, force de régularisation, pas d'apprentissage. Les choisir à partir de scores de validation constitue déjà une forme de sélection ; le jeu de test doit rester disponible pour juger le résultat retenu.

| Problème | Formulation et exemple dans la famille | Mesure à lire |
|---|---|---|
| Prédire une quantité | Régression de prix dans ML-01, puis prévision de ventes. | MAE pour l'erreur absolue moyenne ; RMSE pour pénaliser davantage les grandes erreurs ; R² pour comparer au prédicteur constant fondé sur la moyenne. |
| Détecter une classe | Régression logistique et classification du socle Python. | Matrice de confusion, précision et rappel selon les erreurs que l'on cherche à éviter ; score global complété par l'examen du seuil. |
| Former des groupes | K-Means sur les profils clients dans ML-08. | Compacité et séparation, puis interprétation des groupes à partir des données. |
| Recommander un objet | Factorisation des préférences utilisateur–item dans ML-07. | Erreur sur des préférences tenues à l'écart, puis pertinence des propositions pour l'usage choisi. |
| Repérer une anomalie | Score de reconstruction PCA dans ML-09 ; anomalies de forme dans ses approfondissements. | Distribution des scores, choix du seuil et examen des faux positifs comme des événements manqués. |

Un modèle simple constitue un point de comparaison utile : prédire une moyenne, la classe majoritaire ou une référence temporelle permet de mesurer ce qu'apporte réellement l'apprentissage. Le reste du parcours explique comment améliorer cette référence et comment comprendre les cas où elle résiste.

### Préparer et séparer les données

Une table propre n'est pas encore une expérience valide. Les fondations Python enseignent le calcul sur tableaux, les types, les valeurs manquantes et les jointures ; le socle ML ajoute la séparation entre données d'entraînement et de test. Un normaliseur ajusté sur tout le jeu peut transmettre au modèle des informations qui devraient lui rester inconnues lors de l'évaluation. Le `Pipeline` de [2.1 — Workflow ML](DataScienceWithAgents/02-ML-Cours/MLC-01-Workflow-ML-Python.ipynb) montre comment ajuster les transformations sur l'entraînement puis les appliquer au test.

La préparation transforme les observations en **caractéristiques** (*features*) utilisables par le modèle. Une catégorie comme le type de produit peut être encodée par indicateurs ; une grandeur numérique peut être normalisée ; un texte peut devenir un vecteur. Ces opérations imposent des choix : coder des catégories par des entiers peut introduire un ordre artificiel, tandis qu'une variable dont l'échelle domine les autres peut gouverner une distance.

[ML-02](ML.Net/ML-02-Data-Features-Python.ipynb) montre comment traiter différemment colonnes numériques et catégorielles avec `ColumnTransformer`, puis réunir ces transformations dans un pipeline. Son [jumeau C#](ML.Net/ML-02-Data-Features-CSharp.ipynb) utilise `IDataView` et les transformations ML.NET. Les deux voies rendent explicite ce que reçoit l'entraîneur : une représentation construite à partir des données, dont l'ordre, les types et les règles devront être conservés à l'inférence.

Dans l'exemple taxi de ML-02 C#, `vendor_id` et `payment_type` sont encodés, une valeur manquante est remplacée, puis les colonnes sont réunies dans `Features`. L'inspection du schéma permet de vérifier que ce vecteur existe réellement. Pour voir concrètement l'effet de l'échelle, le carnet [2.7](DataScienceWithAgents/02-ML-Cours/MLC-07-Modeles-Non-Parametriques-Python.ipynb) déforme les variables d'un jeu : le k-NN passe d'une accuracy de `0,770` à `0,900` après standardisation dans cette expérience. La transformation change les voisins que le modèle consulte.

Le [Lab 1](AgentsDonnees/Day1-Foundations/Labs/AgD-01-PythonForDataScience-Python.ipynb) offre une entrée concrète : construire un DataFrame de ventes synthétiques, grouper, tracer et examiner une première régression. Les données synthétiques rendent les opérations lisibles ; leur simplicité ne constitue pas une validation sur des ventes réelles.

[![Ventes quotidiennes d'un produit et ventes moyennes par catégorie avec Pandas et Matplotlib](assets/readme/lab1-foundations.png)](AgentsDonnees/Day1-Foundations/Labs/AgD-01-PythonForDataScience-Python.ipynb)

**À essayer :** conserver un jeu de test intact, modifier une étape de préparation et expliquer pourquoi la métrique change. La question porte autant sur les données disponibles au moment de la prédiction que sur le choix de l'algorithme.

### Apprendre, comparer et regarder les erreurs

Dans [ML-01 — Introduction](ML.Net/ML-01-Introduction-Python.ipynb), une droite de régression relie une caractéristique à un prix immobilier. Les points d'entraînement, les points de test et la prédiction d'un nouvel exemple rendent visibles les rôles distincts de ces données.

[![Régression immobilière : points d'entraînement et de test, droite ajustée et nouvelle prédiction](assets/readme/ml1-intro.png)](ML.Net/ML-01-Introduction-Python.ipynb)

La droite sous-estime visuellement certains prix élevés du jeu illustré. Cette observation motive l'examen des résidus et d'autres représentations ; elle ne suffit pas à décider qu'une famille de modèles est toujours inadaptée. Une métrique agrège des erreurs et peut masquer des régions où le comportement diffère.

[ML-03 — Entraînement et AutoML](ML.Net/ML-03-Entrainement-AutoML-CSharp.ipynb) compare plusieurs entraîneurs et configurations. Le classement dépend du jeu, de la métrique, des hyperparamètres essayés et du budget alloué. Un mauvais essai d'une famille ne démontre pas sa faiblesse générale ; augmenter le nombre d'essais ne dispense pas de conserver une évaluation indépendante. Les jumeaux Python et C# permettent d'examiner le même cycle avec leurs interfaces respectives.

Le carnet ML-03 donne un contraste utile : SDCA obtient une RMSE de `2,927`, contre `119,860` pour LightGBM sur son premier jeu ; l'expérience AutoML menée sur un autre jeu quadratique place au contraire LightGBM en tête des essais réalisés. Ces deux expériences donnent une raison de comparer les modèles : leur nom ne permet pas de déduire lequel convient au signal, aux réglages et au budget choisis.

Le [socle Python](DataScienceWithAgents/02-ML-Cours/README.md) prolonge ces questions par la validation, les modèles supervisés et non supervisés, l'explicabilité et la confidentialité. Ses approfondissements sur calibration et équité invitent à dépasser le score global : une bonne précision moyenne peut coexister avec des probabilités mal calibrées ou des écarts entre sous-groupes.

### Ce qui change entre les familles de modèles

Le [gradient](DataScienceWithAgents/02-ML-Cours/MLC-02-Descente-de-gradient-Python.ipynb) donne une règle locale de mise à jour : déplacer les paramètres dans une direction qui réduit la perte. Un pas trop petit ralentit l'apprentissage ; un pas trop grand peut faire osciller ou diverger les itérations. Les [régressions linéaire et logistique](DataScienceWithAgents/02-ML-Cours/MLC-03-Regression-lineaire-logistique-Python.ipynb) permettent d'observer ce mécanisme sur des modèles dont la prédiction et la fonction de coût restent lisibles.

Un arbre découpe l'espace des données par des décisions successives. Une forêt agrège des arbres diversifiés, tandis que le boosting construit des corrections successives : ces mécanismes expliquent pourquoi les [ensembles](DataScienceWithAgents/02-ML-Cours/MLC-04-Arbres-Forets-Ensembles-Python.ipynb) ne sont pas seulement des arbres plus gros. Les [méthodes de voisinage et à noyaux](DataScienceWithAgents/02-ML-Cours/MLC-07-Modeles-Non-Parametriques-Python.ipynb) proposent d'autres façons de tracer une frontière, dont la géométrie dépend des distances, de la normalisation et des hyperparamètres.

La [régularisation LASSO](DataScienceWithAgents/02-ML-Cours/2.11-Regularisation-Sparse-LASSO.ipynb) ajoute une pénalité qui favorise des coefficients nuls. Elle relie ainsi prédiction, sélection de variables et optimisation. En non-supervisé, [PCA et K-Means](DataScienceWithAgents/02-ML-Cours/MLC-06-Clustering-KMeans-PCA-Python.ipynb) répondent à deux questions distinctes : trouver des directions de variation pour représenter les observations, ou les répartir en groupes. Réduire la dimension peut aider à visualiser ou à calculer ; les directions les plus variables ne sont pas nécessairement les plus utiles à une cible donnée.

**À comparer :** partir d'un même découpage de données, entraîner une référence linéaire, un arbre puis un ensemble, et examiner les erreurs qu'ils corrigent ou introduisent. Faire ensuite varier la complexité du modèle et la quantité de données aide à lire le compromis biais–variance : capacité insuffisante d'un côté, sensibilité excessive aux exemples d'entraînement de l'autre.

### Évaluer une prédiction, une probabilité et une décision

[ML-04](ML.Net/ML-04-Evaluation-Python.ipynb) et [2.5 — Biais, variance et validation](DataScienceWithAgents/02-ML-Cours/MLC-05-Biais-Variance-CV-ROC-Python.ipynb) rendent la comparaison plus rigoureuse. La validation croisée répète l'ajustement sur plusieurs découpages ; ses transformations doivent être apprises dans chaque pli. Les scores renseignent alors la variabilité liée au découpage, en respectant les conditions d'échantillonnage du problème. Pour des données temporelles ou des observations liées à un même individu, une séparation aléatoire ordinaire peut être inadéquate.

En classification, l’accuracy est la proportion de classes correctement prédites. Déplacer le seuil change le compromis entre faux positifs et faux négatifs. La précision demande quelle part des alertes est correcte ; le rappel demande quelle part des cas recherchés a été trouvée. Le carnet sur les [données déséquilibrées](DataScienceWithAgents/02-ML-Cours/2.12-Donnees-Desequilibrees.ipynb) donne un point d'entrée lorsque la classe d'intérêt est rare. Une accuracy élevée peut alors provenir d'un modèle qui ne la détecte presque jamais.

La [calibration](DataScienceWithAgents/02-ML-Cours/MLC-05b-Calibration-Probabilites-Python.ipynb) examine une autre propriété : parmi les exemples auxquels le modèle attribue une probabilité proche de 0,8, la fréquence observée est-elle voisine de 80 % ? Bien ordonner les exemples par score et fournir des probabilités fiables sont des acquis différents. L'[équité par sous-groupes](DataScienceWithAgents/02-ML-Cours/MLC-05c-Equite-Sous-Groupes-Python.ipynb) et l'[analyse d'erreurs](DataScienceWithAgents/02-ML-Cours/2.13-Analyse-Erreurs.ipynb) complètent cette lecture en montrant où se concentrent les échecs.

La **Permutation Feature Importance** de ML-04 mesure combien le score se dégrade lorsqu'une variable est mélangée, pour le modèle et les données évalués. Les carnets d'[explicabilité](DataScienceWithAgents/02-ML-Cours/2.14-Explicabilite-SHAP-LIME-Contrefactuels.ipynb) ajoutent attributions et contrefactuels. Ces outils aident à interroger une prédiction ; l'influence prédictive d'une variable ne suffit pas à établir un effet causal. Les données, leurs conditions d'usage et la confidentialité font également l'objet du palier [2.15 — La donnée comme responsabilité](DataScienceWithAgents/02-ML-Cours/2.15-Donnee-Comme-Responsabilite-Python.ipynb).

### Lire des résultats qui changent le diagnostic

Les expériences du socle rendent visibles plusieurs erreurs de raisonnement fréquentes. Elles donnent des questions à reprendre sur d'autres données, avec un protocole adapté.

| Expérience conservée | Résultat observé | Ce qu'il fait comprendre |
|---|---|---|
| [2.5 : prédire une série synthétique](DataScienceWithAgents/02-ML-Cours/MLC-05-Biais-Variance-CV-ROC-Python.ipynb) | Le même k-NN obtient un R² moyen de `0,990` en validation aléatoire, contre `−2,566` avec `TimeSeriesSplit`. | Interpoler entre observations passées et futures est beaucoup plus facile ici que prévoir après la période d'entraînement. Le découpage doit représenter l'usage annoncé. |
| [2.5b : calibrer une forêt](DataScienceWithAgents/02-ML-Cours/MLC-05b-Calibration-Probabilites-Python.ipynb) | L'erreur de calibration ECE passe de `0,0909` à `0,0552` avec Platt ; l'AUC reste à `0,9129`. | Les probabilités peuvent devenir plus fiables sans changer le classement des exemples. L'ECE dépend aussi du découpage en intervalles utilisé pour la mesurer. |
| [2.5c : examiner un crédit synthétique](DataScienceWithAgents/02-ML-Cours/MLC-05c-Equite-Sous-Groupes-Python.ipynb) | La référence affiche `96,4 %` d'accuracy mais ne détecte aucun défaut. | Le score global et une apparente égalité entre groupes peuvent masquer l'échec de la tâche recherchée. |
| [2.13 : diagnostiquer une poche d'erreurs](DataScienceWithAgents/02-ML-Cours/2.13-Analyse-Erreurs.ipynb) | Augmenter la capacité laisse l'erreur de la poche à `67,6 %` ; auditer ses étiquettes d'entraînement la fait passer à `25,4 %`. | Le défaut vient ici de la donnée. Dans cette simulation, les étiquettes vraies sont connues ; dans une application, il faudrait retourner aux sources pour réaliser cet audit. |

Ces résultats sont ceux des jeux et exécutions des carnets. L'analyse d'erreurs illustre aussi un arbitrage : après correction, l'erreur globale diminue mais celle du reste du portefeuille augmente légèrement. Examiner plusieurs mesures aide à décider si l'amélioration sert bien l'objectif.

### Temps, groupes et anomalies demandent des critères propres

Une série temporelle impose de respecter l'ordre des observations. [ML-05 — Time Series](ML.Net/ML-05-TimeSeries-Python.ipynb) sépare tendance, saisonnalité et résidu avec une décomposition STL, puis examine la prévision. La décomposition du signal d'entraînement aide à comprendre sa structure ; la qualité prédictive se juge sur une période tenue à l'écart.

[![Décomposition des ventes en signal observé, tendance, saisonnalité et résidu](assets/readme/ml5-timeseries.png)](ML.Net/ML-05-TimeSeries-Python.ipynb)

Le clustering soulève une autre difficulté : un numéro de cluster n'a pas de signification métier intrinsèque. Dans [ML-08](ML.Net/ML-08-Clustering-Python.ipynb), K-Means retrouve les groupes de clients synthétiques après normalisation. Les identifiants sont permutés : Dormants correspond au cluster 2, Réguliers au 0 et VIP au 1. Comparer directement ces numéros aux noms de groupe ferait conclure à tort à une erreur ; l'interprétation passe par les profils et les centroïdes.

[![Groupes métier synthétiques et clusters K-Means : mêmes groupes, identifiants permutés](assets/readme/ml8-clustering.png)](ML.Net/ML-08-Clustering-Python.ipynb)

La recommandation et la détection d'anomalies du parcours ML.NET complètent cette diversité. Les approfondissements autour de 09 introduisent notamment des anomalies de forme et le Matrix Profile. Une anomalie signale une différence par rapport à une référence ; sa pertinence dépend de l'usage et doit être examinée avec les exemples détectés.

Dans [ML-07](ML.Net/ML-07-Recommendation-CSharp.ipynb), la factorisation apprend des vecteurs latents pour représenter utilisateurs et produits ; leur interaction sert à estimer une préférence absente. Le très petit exemple initial donne un R² test fortement négatif. Sur le jeu plus fourni de 500 notes, la RMSE de la factorisation vaut `0,388`, contre `0,613` pour la moyenne de référence. Cet exemple introduit aussi le *cold start* : un utilisateur ou un produit sans historique demande une autre source d'information, comme le contenu ou une règle de popularité.

[ML-09](ML.Net/ML-09-Anomaly-Detection-CSharp.ipynb) apprend une structure commune entre capteurs par PCA et attribue un score aux observations qui s'en écartent. Une anomalie peut rompre une relation entre capteurs tout en gardant chaque valeur individuelle dans une plage ordinaire. Dans le banc du carnet, abaisser le seuil de `0,10` à `0,05` augmente le rappel de `0,93` à `1,00`, mais aussi le taux de fausses alarmes de `0,23` à `0,41`. Le choix du seuil traduit ainsi une décision d'usage, au-delà du calcul du score.

Pour une prévision, reprendre ML-05 avec une référence naïve et des périodes futures alignées ; pour une recommandation, réserver des notes observées à l'évaluation ; pour une anomalie, vérifier ce que deviennent les alertes quand le seuil change. Ces gestes donnent un sens différent au mot « meilleur » selon le problème.

## Du modèle au programme qui l'utilise — Licence

### Traverser les deux écosystèmes

Les jumeaux ML.NET/Python donnent des correspondances concrètes entre concepts. Ils permettent de choisir une langue familière, puis d'examiner comment une autre bibliothèque expose la même étape. Certaines paires emploient des algorithmes différents pour traiter une même tâche : les comparer apprend aussi à distinguer parité pédagogique et identité des implémentations.

| Étape | Voie ML.NET | Voie Python | Question commune |
|---|---|---|---|
| Préparer les variables — [ML-02](ML.Net/ML-02-Data-Features-CSharp.ipynb) | `IDataView`, transformations et concaténation des features. | `ColumnTransformer` et `Pipeline`. | Où sont définis types, encodages et normalisations ? |
| Entraîner et sélectionner — [ML-03](ML.Net/ML-03-Entrainement-AutoML-CSharp.ipynb) | Entraîneurs ML.NET et recherche AutoML. | Estimateurs scikit-learn et recherche de configurations. | Quels modèles sont réellement ajustés, et sur quelle métrique sont-ils retenus ? |
| Évaluer — [ML-04](ML.Net/ML-04-Evaluation-CSharp.ipynb) | Validation croisée et importance par permutation. | Validation croisée et `permutation_importance`. | Le score et l'importance sont-ils calculés sur des données distinctes de l'ajustement ? |
| Prévoir une série — [ML-05](ML.Net/ML-05-TimeSeries-CSharp.ipynb) | Prévision par SSA. | Décomposition STL et modèles SARIMA. | Quelle structure temporelle est exploitée, et comment réserver une période future ? |
| Consommer un modèle — [ML-06](ML.Net/ML-06-ONNX-CSharp.ipynb) | Chargement ONNX et intégration au pipeline .NET. | Export avec `skl2onnx`, exécution avec `onnxruntime`. | Le modèle exporté conserve-t-il les sorties et le contrat d'entrée attendus ? |
| Recommander — [ML-07](ML.Net/ML-07-Recommendation-CSharp.ipynb) | Factorisation de matrice utilisateur–item. | Factorisation non négative dans le jumeau Python. | Que représentent les facteurs latents et comment traiter les préférences non observées ? |

La comparaison des jumeaux permet aussi de repérer des différences de protocole. Dans ML-04, le carnet Python calcule l'importance par permutation sur le test, tandis que le carnet C# la calcule sur les données utilisées pour ajuster son modèle PFI. La seconde mesure décrit la dépendance du modèle sur l'entraînement ; pour examiner cette importance sur des données non vues, il faut refaire le calcul sur un jeu tenu à l'écart. C'est une expérience utile à mener en traversant les deux implémentations.

### Exporter un modèle et vérifier son contrat

[ML-06 Python](ML.Net/ML-06-ONNX-Python.ipynb) entraîne une forêt sur Iris, l'exporte en ONNX puis l'exécute avec un autre moteur. ONNX décrit un graphe d'opérations avec des entrées et sorties nommées et typées. La conversion doit donc préciser la forme des tenseurs, leur type et les versions d'opérateurs acceptées par le moteur consommateur.

La sortie conservée retrouve les mêmes étiquettes avec scikit-learn et ONNX Runtime ; l'écart maximal des probabilités est de `1,19 × 10⁻⁷`. Cette expérience montre ce que vérifier avant de brancher un modèle dans une application : la conversion structurelle réussit-elle, les données ont-elles les bons types, et les prédictions restent-elles équivalentes ? Le jumeau C# consomme un artefact Iris sérialisé séparément ; les noms de tenseurs constituent le contrat entre producteurs et consommateurs.

**À expérimenter :** exporter un autre estimateur, puis un pipeline comprenant une normalisation, et comparer les opérateurs et les prédictions avant/après conversion. Les exercices du carnet font ainsi passer d'un fichier exporté à une interopérabilité vérifiée.

### Prévision de ventes : relier estimation et incertitude

Le [TP de prévision de ventes](ML.Net/ML-10-Prevision-Ventes-CSharp.ipynb) assemble préparation, régression SDCA et évaluation. Ses sorties donnent un R² d'entraînement de `0,939` et un R² de test de `−0,091`, avec seulement deux observations de test. Le R² négatif signifie que, sur ce minuscule jeu, les erreurs quadratiques du modèle dépassent celles de la référence constante égale à la moyenne des cibles de test. Cette moyenne intervient dans la définition du score ; elle n’est connue qu’après observation des cibles et ne constitue pas une prévision disponible à l’avance. L'écart train/test invite à examiner le découpage et les résidus avant de conclure sur l'algorithme.

Le TP initialise aussi l'infrastructure Infer.NET, mais n'entraîne pas de modèle bayésien dans sa version conservée. Ce point délimite un prolongement possible vers [Probas/Infer](../Probas/Infer/README.md) : définir des distributions sur les paramètres et une distribution prédictive, puis comparer prédiction ponctuelle et incertitude. L'exécution de cette régression bayésienne constitue un travail supplémentaire, distinct du résultat SDCA affiché.

## Ouvrir les modèles profonds — Licence et Master

### Du gradient calculé à la représentation apprise

Le parcours [Deep Learning](DataScienceWithAgents/03-Deep-Learning/README.md) commence par rendre l'entraînement inspectable : une rétropropagation écrite à la main est confrontée à des gradients numériques et à l'autodifférentiation. Cette vérification prépare l'emploi de PyTorch et l'étude d'architectures plus riches. Le passage à l'attention puis à un mini-GPT relie les opérations élémentaires à un modèle de séquence entraînable.

Dans [3.1 — Rétropropagation](DataScienceWithAgents/03-Deep-Learning/DL-01-Retropropagation-Python.ipynb), la règle de chaîne transmet de couche en couche l'effet des poids sur la perte. On peut vérifier ce calcul en perturbant légèrement un poids et en mesurant la variation de la perte : la différence finie fournit un contrôle indépendant. La sortie du carnet trouve un écart maximal d'environ `1,26 × 10⁻¹¹` entre gradients analytique et numérique, puis compare les mises à jour NumPy et PyTorch aux mêmes poids. Le contre-exemple d'une initialisation à zéro montre pourquoi des neurones initialement indifférenciés peuvent rester bloqués.

Les [optimisateurs de 3.2](DataScienceWithAgents/03-Deep-Learning/DL-02-Optimisateurs-Python.ipynb) changent la façon d'utiliser ce gradient : pas simple, mémoire des directions ou adaptation de l'échelle des mises à jour. La [régularisation de 3.3](DataScienceWithAgents/03-Deep-Learning/DL-03-Regularisation-Python.ipynb) traite une autre question, celle du comportement sur les données non vues. Dropout perturbe les activations pendant l'entraînement, la pénalisation des poids limite certaines solutions, et l'arrêt précoce retient un état choisi sur la validation. Sur le jeu bruité du carnet, restaurer l'état retenu par arrêt précoce donne `91 %` d'accuracy, contre `84 %` en poursuivant jusqu'à la fin du run : minimiser davantage la perte d'entraînement ne garantit pas une meilleure généralisation.

### De l'attention à un modèle de séquence

Le carnet [3.4](DataScienceWithAgents/03-Deep-Learning/3.4-Attention-Transformer-From-Scratch.ipynb) construit l'attention à partir de **requêtes** `Q`, de **clés** `K` et de **valeurs** `V`. Le produit `QKᵀ` mesure quelles positions se répondent ; après mise à l'échelle et softmax, ces scores pondèrent les valeurs : `softmax(QKᵀ/√d)V`. Plusieurs têtes permettent différentes lectures, tandis que l'information de position rend l'ordre accessible au modèle.

Pour prédire le caractère suivant, le masque causal empêche une position de consulter les caractères futurs. Des connexions résiduelles et une normalisation avant chaque sous-bloc permettent ensuite d'empiler attention et transformations non linéaires. Le mini-GPT caractère du carnet assemble ces éléments et s'entraîne sur un extrait du *Horla* : la perte de validation conservée passe de `4,186` à `2,289` pendant le run CPU. L'expérience relie ainsi la formule de l'attention à un apprentissage et à une génération observables.

Les exercices invitent à déplacer la tâche de copie, modifier l'échantillonnage ou retirer un composant d'architecture. Les branches de [modèles génératifs](DataScienceWithAgents/03-Deep-Learning/3.6-Modeles-Generatifs.ipynb), de [distillation](DataScienceWithAgents/03-Deep-Learning/3.7-Distillation-Maitre-Eleve.ipynb) et de [représentations contrastives](DataScienceWithAgents/03-Deep-Learning/DL-08-Representations-Contrastives-Python.ipynb) prolongent trois questions : apprendre une distribution, transmettre le comportement d'un modèle à un autre, ou rapprocher des représentations d'exemples liés.

Les démonstrations accessibles sur CPU servent à comprendre les mécanismes. Les approfondissements sur l'entraînement distribué ajoutent des contraintes matérielles et des questions de synchronisation : un résultat sur une petite démonstration ne permet pas de prévoir seul le coût d'un entraînement à plusieurs GPU. Les README locaux distinguent ces expériences et leurs prérequis.

### Images : du filtre au transfert

Dans [Vision](Vision/README.md), construire une convolution NumPy puis la comparer à PyTorch donne un premier contrôle de l'opérateur. Les réseaux résiduels et le transfert changent ensuite ce que l'on apprend : une tête peut être entraînée sur des caractéristiques gelées, ou une partie du réseau peut être ajustée à la tâche.

La comparaison doit conserver les données, les métriques et les conditions d'évaluation. Un gain observé sur quelques graines reste une expérience locale, dont l'incertitude mérite d'être examinée. La détection ajoute localisation, seuils et erreurs par objet : une image réussie ne résume pas la qualité d'un détecteur. Les carnets conduisent ainsi du fonctionnement interne à l'analyse d'erreurs.

La [convolution de 4.1](Vision/CV-01-Conv-NumPy-Torch-Allclose-Python.ipynb) applique les mêmes poids à des voisinages successifs de l'image. Ce partage des poids permet de reconnaître un motif à plusieurs positions. La convolution est équivariante à certaines translations dans les conditions adéquates ; rendre la prédiction insensible à une translation demande d'autres opérations et dépend aussi des bords, des pas et de l'agrégation.

Le carnet [4.2 — Réseaux profonds et résiduelles](Vision/CV-02-ConvNet-Profonde-Residuelles-Python.ipynb) explique le passage `h → h + F(h)`. Sa dérivée contient un chemin direct par l'identité, ce qui aide le gradient à traverser les couches. Mais l'expérience montre aussi qu'un ajout résiduel naïf peut faire grossir les activations : la normalisation de la branche avant le calcul résiduel traite ce second problème. C'est le même principe de pré-normalisation que dans le bloc d'attention, appliqué à une autre architecture.

En [transfert avec ResNet](Vision/CV-03-TransferLearning-ResNet-Python.ipynb), réutiliser des caractéristiques gelées donne une référence rapide ; ajuster le réseau peut adapter ses représentations à la nouvelle tâche. Le banc apparié conservé donne `89,3 ± 1,3 %` de précision de validation pour la tête gelée, contre `95,4 ± 0,8 %` après fine-tuning. L'écart apparaît dans le même sens sur les trois graines, mais le test exact bilatéral reste à `p = 0,250` : la taille de cette comparaison limite la force de la conclusion statistique.

Le [détecteur construit pas à pas en 4.4](Vision/CV-04-Detection-Anchor-From-Scratch-Python.ipynb) ajoute la localisation. Une tête prédit une classe, une autre une boîte ; l'**IoU**, intersection divisée par union des surfaces, mesure leur recouvrement avec les annotations. Le seuil de confiance et la suppression des boîtes redondantes changent précision et rappel. L'AP résume une courbe précision–rappel selon une convention qu'il faut annoncer. Le [palier 4.5](Vision/CV-05-Detection-SOTA-Torchvision-Python.ipynb) confronte ensuite ces idées à des détecteurs de référence ; ses budgets d'entraînement différents font partie de la lecture du résultat.

### Approfondissements — quelle part des erreurs de détection vient de la localisation ?

Le premier détecteur ajuste des boîtes de référence, les *ancres*. Le [détecteur sans ancres](Vision/CV-04b-Detection-AnchorFree-From-Scratch-Python.ipynb) repère directement des centres sur une grille, puis estime la taille des objets et la position précise du centre dans sa cellule. Sur les mêmes 400 images synthétiques de validation, qui contiennent 817 objets, la mAP au seuil d’IoU de 0,5 selon le protocole VOC 2007 vaut **0,853 avec ancres et 0,652 sans ancres**. Plusieurs choix d’architecture changent ensemble. Le score seul ne dit pas lequel explique l’écart.

Le carnet isole alors un choix. Gardez le détecteur sans ancres et supprimez la correction de position à l’intérieur de la cellule. La mAP tombe de 0,652 à 0,527. Pourquoi une petite erreur de centrage coûte-t-elle davantage à une petite boîte ? Dessinez les deux tailles de boîtes et décalez-les du même nombre de pixels avant de recalculer leur intersection sur union.

La [perte focale](Vision/CV-04c-Detection-FocalLoss-From-Scratch-Python.ipynb) traite une autre cause d’erreur. Une grande partie de l’image est du fond, que le modèle reconnaît vite. La pondération réduit l’influence de ces exemples faciles pendant l’apprentissage. Pour examiner son effet, gardez cette fois la géométrie des boîtes fixe.

### Signal : concevoir une invariance ou l'apprendre

La branche [Ondelettes et scattering](Vision/Scattering/README.md) construit des ondelettes puis des représentations par convolutions, module et moyennage. Elle permet de demander quelles variations doivent être conservées, atténuées ou rendues invariantes. Cette question rejoint la vision, mais la représentation peut ici être construite à partir de propriétés mathématiques explicites.

Les expériences confrontent une implémentation pédagogique à des bibliothèques telles que Kymatio. Comparer précision prédictive, coût et stabilité de la représentation donne plusieurs critères : un modèle plus rapide n'est pas nécessairement le meilleur sur le jeu choisi. Les paliers de construction et les approfondissements sont détaillés dans la feuille ; cette branche reste un choix thématique.

Les [ondelettes 1D](../SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-05b-Ondelettes-1D-From-Scratch-Python.ipynb) commencent par moyennes et différences : les unes décrivent une tendance locale, les autres les détails perdus par la moyenne. La reconstruction permet de contrôler ce que conserve la transformation. Le [passage en 2D](../SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-06b-Ondelettes-2D-From-Scratch-Python.ipynb) sépare échelles et orientations ; le seuillage des coefficients donne des expériences de débruitage et de compression.

Le [scattering construit pas à pas](Vision/Scattering/WS-00c-Scattering-from-scratch-Python.ipynb) applique des filtres orientés, prend leur module puis moyenne les réponses. Le module évite que des oscillations de signes opposés s'annulent ; la moyenne atténue la sensibilité à de petits déplacements. Cette stabilité reste locale : augmenter la translation au-delà de l'échelle pertinente peut faire varier fortement les coefficients.

La [synthèse WS-03](Vision/Scattering/WS-03-Synthese-Scattering-vs-ResNet-Python.ipynb) compare pixels, scattering et caractéristiques ResNet18 avec une même sonde de régression logistique sur features standardisées, dans son protocole Fashion-MNIST :

| Représentation | Accuracy sur le test d'origine | Accuracy sur le test translaté |
|---|---|---|
| Pixels bruts | 0,780 | 0,311 |
| Scattering Kymatio (représentation construite) | 0,836 | 0,577 |
| Caractéristiques ResNet18 pré-entraîné | 0,811 | 0,751 |

Le scattering donne le meilleur score sur les images d'origine de ce banc ; les caractéristiques ResNet conservent mieux leur pouvoir prédictif sous translation. La même représentation peut donc être préférable selon un critère et moins adaptée selon un autre. Les exercices proposent d'examiner l'effet de la quantité de données ou de combiner les représentations. Les nombres des autres carnets ne doivent pas être amalgamés à ce tableau : sondes et prétraitements peuvent différer.

## Des analyses aux agents — Licence et lectures avancées

### Donner des outils dont on comprend les résultats

Le parcours [Agents de données](AgentsDonnees/README.md) relie calcul manuel et délégation. Les premiers travaux manipulent des données et des documents ; les suivants ajoutent un modèle de langage et des outils. Une extraction de champs ou une proposition générée sur un document synthétique permet de comprendre le flux, puis doit être évaluée sur des cas variés avant d'en déduire une fiabilité.

Le [Lab 5](AgentsDonnees/Day3-Data-Agents/Labs/Lab5-Viz-ML/AgD-05-Viz-ML-Python.ipynb) réutilise le fichier de transactions fourni avec le Lab 4 et lui applique les opérations de nettoyage. Le graphique agrège le chiffre d'affaires par jour avec Pandas et Seaborn/Matplotlib. Cette dépendance entre les labs fait partie du parcours : le bon résultat suppose aussi que le bon fichier ait été chargé et correctement préparé.

[![Chiffre d'affaires journalier sur la courte fenêtre des transactions fournies avec le Lab 4](assets/readme/lab5-viz.png)](AgentsDonnees/Day3-Data-Agents/Labs/Lab5-Viz-ML/AgD-05-Viz-ML-Python.ipynb)

Une courte fenêtre aide à examiner une agrégation ; elle ne suffit pas à établir une tendance durable. Lorsqu'un agent produit une analyse, vérifier les colonnes, les filtres, l'opération effectuée et les données utilisées permet de contrôler ce même raisonnement. Les labs précisent le périmètre des outils d'exécution de code ; choisir ce périmètre fait partie de la conception de l'agent.

### Orchestrer une expérience et conserver une trace vérifiable

Le parcours [Google ADK](OrchestrationAgents/README.md) rend explicites les rôles de planification, de code, d'exécution et de vérification. Le [Lab 11](OrchestrationAgents/Day5-DS-Star/OA-11-Planner-Coder-Loop-Python.ipynb) étudie la boucle planificateur–codeur ; les approfondissements du Lab 12 examinent notamment plans, outils, évaluations et persistance de session. La séparation des rôles permet de localiser un échec : plan inadéquat, code invalide, mauvais résultat ou vérification insuffisante.

Le [Lab 9](OrchestrationAgents/Day4-Foundations/OA-09-First-ADK-Agent-Python.ipynb) introduit les outils de calcul sur les ventes et fournit notamment un classement textuel calculé par un outil Pandas.

Pour comparer deux workflows, conserver la tâche, les données et les critères, puis examiner les appels d'outils et leurs résultats. Une ablation — retirer un outil ou une étape de vérification — aide à comprendre ce qui contribue au résultat. Les expériences de mémoire distinguent la persistance au sein d'une session de l'isolation entre sessions. Les prolongements Kaggle et BigQuery ajoutent leurs propres données, accès et conditions d'exécution.

### Suivre une analyse complète, puis éprouver ses composants

Le [workshop DS-STAR du Lab 12](OrchestrationAgents/Day5-DS-Star/OA-12-DS-Star-Workshop-Python.ipynb) donne un exemple complet sur des ventes synthétiques. La question « quel produit génère le plus de revenu total ? » traverse des étapes observables :

1. Le **FileAnalyzer** décrit le schéma et les données disponibles.
2. Le **Planner** consulte le schéma par un outil et prépare un plan.
3. Le **Coder** produit du code Pandas sur le DataFrame fourni.
4. L'**Executor** exécute ce code et capture sa sortie ou son erreur.
5. Le **Verifier** examine la réponse ; une agrégation Pandas calculée indépendamment contrôle aussi le résultat métier.

Dans la sortie conservée, l'agent désigne `Gadget X` avec un revenu total de `59 242,44`, identique à celui de l'agrégation de référence à la tolérance du carnet. La trace contient l'appel et la réponse de l'outil de schéma, les sessions des rôles et le résultat d'exécution. Le lecteur peut donc relier une réponse à une opération précise sur les données. L'exercice consiste ensuite à changer la question et à construire le contrôle indépendant correspondant.

Le [Lab 14](OrchestrationAgents/Day6-MLE-Star/OA-14-Ablation-Refinement-Python.ipynb) propose une autre démarche : décomposer un pipeline en blocs, estimer leur importance avec un LLM et suggérer un raffinement ciblé. Cette estimation n'est pas encore une ablation mesurée par réentraînement. Pour passer de l'idée au résultat expérimental, retirer ou modifier le composant retenu, réexécuter et comparer sous le même protocole. La distinction rend explicite le passage d'une suggestion d'agent à une amélioration établie.

Le [Lab 16](OrchestrationAgents/Day7-Production/OA-16-Data-Science-Agent-Python.ipynb) étudie le routage d'une question vers une génération SQL ou Python. La trace permet d'observer le transfert choisi ; le code généré demande ensuite validation et exécution dans l'environnement visé. Le volet BigQuery nécessite un projet et ses accès : la sortie archivée indique l'absence des identifiants et n'atteste donc pas un entraînement BQML exécuté. Ces étapes permettent de distinguer raisonnement sur un schéma, production de code et calcul dans un service réel.

## Mettre les acquis en pratique — Licence et Master

Ces propositions de travail combinent les acquis de la famille ; elles servent de trames à adapter, avec les exercices des carnets comme points de départ.

| Projet | Points d'appui | Résultat à produire et à discuter |
|---|---|---|
| Comparer des prédicteurs tabulaires | Workflow, régressions, ensembles, validation et analyse d'erreurs du socle 02. | Un pipeline, une référence simple, un découpage justifié et un compte rendu des erreurs par cas ou sous-groupe. |
| Fournir un modèle à une application | ML-02 à ML-04, puis ML-06 ONNX. | Artefact exporté, description des entrées et test d'équivalence des prédictions entre ajustement et consommation. |
| Adapter un classifieur d'images | Rétropropagation et régularisation, puis Vision et transfert. | Comparaison tête gelée/fine-tuning, exemples d'erreurs et discussion de la variabilité des résultats. |
| Comparer une représentation conçue et une représentation apprise | Ondelettes/scattering, puis synthèse avec ResNet. | Mesures sur les mêmes données et perturbations, avec coût de calcul et qualité prédictive présentés séparément. |
| Construire un assistant d'analyse | Labs de données, outils ADK, boucle planificateur–codeur et workshop DS-STAR. | Questions de test, traces d'outils, résultats exécutés et vérifications indépendantes ; analyse des cas qui exigent une correction. |

Pour préparer une séance, choisir d'abord ce que l'étudiant doit expliquer : effet d'une transformation, choix d'une métrique, rôle d'un composant ou limite d'une généralisation. Un graphique, un test d'équivalence ou un contre-exemple devient alors un objet de discussion, au-delà du score final.

**Pour la pratique** : reprenez l'agent du Lab 7 et posez-lui une question que les colonnes du DataFrame ne permettent pas de résoudre. Comment réagit-il ? Confrontez sa réponse à la boucle vérifiée du Lab 11 : c'est la tension vivante du fil Python et agents, la puissance de l'agent face à la nécessité de l'encadrer.

## Installation — choisir l'environnement du parcours

### Prérequis

- **Programmation** : des bases de Python suffisent ; le carnet 1.1 couvre le nécessaire pour lire la suite.
- **Mathématiques** : le socle 02 introduit dérivées, probabilités et algèbre linéaire au fil des paliers ; la sous-série 05 suppose l'algèbre linéaire et la transformée de Fourier discrète.
- **Agents** : une clé API OpenAI pour la sous-série 06 ; une clé d'un fournisseur, ou un modèle local, pour la sous-série 07.

| Parcours | Préparation | Premier contrôle |
|---|---|---|
| ML.NET en C# | SDK .NET et noyau .NET Interactive ; directives NuGet dans les carnets. Voir [ML.Net](ML.Net/README.md). | Le carnet s'exécute avec le noyau C#, et ses données sont accessibles par les chemins relatifs attendus. |
| Fondations et socle Python | Python, Jupyter, NumPy/Pandas/scikit-learn ; [dépendances du socle](DataScienceWithAgents/02-ML-Cours/requirements.txt). | Le noyau correspond à l'environnement installé ; les transformations sont ajustées sur les données prévues. |
| Deep learning, vision et signal | PyTorch et dépendances de la feuille choisie ; [manifeste Vision](Vision/requirements.txt). | CPU ou GPU selon le carnet ; vérifier le dispositif utilisé avant de lancer un entraînement. |
| Agents LangChain/LangGraph | [Dépendances agents](AgentsDonnees/requirements.txt) et configuration du fournisseur pour les labs qui appellent un LLM. | Commencer par les opérations locales de données, puis tester le service du modèle. |
| Orchestration ADK | [Dépendances ADK](OrchestrationAgents/requirements.txt), [exemple de configuration](OrchestrationAgents/.env.example) et accès propres au lab. | Vérifier séparément modèle, outils et services externes avant le workflow complet. |
| Formalisations | Noyau Lean et toolchain du projet ; instructions dans [learning_theory_lean](learning_theory_lean/README.md). | Construire le projet avec sa version de Lean avant d'ouvrir les compagnons formels. |

**Dépendances par sous-série.** Chaque sous-série du fil Python et agents déclare les siennes, là où elles sont :

| Sous-série | Où trouver les dépendances |
|---|---|
| 01 | NumPy, Pandas, Matplotlib, Seaborn (pas de manifeste propre) |
| 02 | [`DataScienceWithAgents/02-ML-Cours/requirements.txt`](DataScienceWithAgents/02-ML-Cours/requirements.txt) |
| 03 | la section « Installation » de [son README](DataScienceWithAgents/03-Deep-Learning/README.md) (NumPy, Matplotlib, PyTorch, torchvision, `diffusers`) |
| 04 | [`Vision/requirements.txt`](Vision/requirements.txt) |
| 05 | la section « Installation » de [son README](Vision/Scattering/README.md), carnet par carnet |
| 06 | [`AgentsDonnees/requirements.txt`](AgentsDonnees/requirements.txt) |
| 07 | [`OrchestrationAgents/requirements.txt`](OrchestrationAgents/requirements.txt) (`google-adk` épinglé, LiteLLM) |

Une première séance Python sur les données ne nécessite pas de clé API. Depuis la racine du dépôt :

```bash
python -m venv .venv-ml
source .venv-ml/bin/activate
python -m pip install jupyterlab ipykernel numpy pandas matplotlib scikit-learn
python -m ipykernel install --user --name coursia-ml --display-name "Python — ML"
jupyter lab MyIA.AI.Notebooks/ML/PythonDonnees/notebooks/PyDS-01-Python_pour_la_Data_Science-Python.ipynb
```

Sous Windows, activer l'environnement avec `.\.venv-ml\Scripts\Activate.ps1`. Pour la suite, installer le manifeste du parcours choisi ; cette commande de départ ne couvre pas tous les ateliers.

Les constructions du gradient et du mini-GPT disposent d'expériences CPU. Certaines recettes complètes de compression utilisent un GPU, et le banc [3.13b](DataScienceWithAgents/03-Deep-Learning/3.13b-Deux-Cartes-Reelles-DDP-FSDP-nccl.ipynb) demande réellement deux cartes pour DDP/FSDP avec NCCL. En vision, les premières expériences sont bornées pour rester accessibles sur CPU, tandis que les entraînements de détecteurs sont plus coûteux. Les parcours de scattering peuvent aussi télécharger jeux de données ou poids pré-entraînés : ces ressources s'ajoutent aux bibliothèques Python.

Si un import manque, vérifier le noyau Jupyter avant d'installer à nouveau le paquet. Si un CSV est absent, vérifier le répertoire de travail et le lab qui le produit.

### Noyaux

Les carnets Python tournent sous `python3`, sauf mention contraire dans leur README. Les autres noyaux du fil sont les suivants : `.net-csharp` sert aux jumeaux C# (.NET Interactive), `rust` aux jumeaux Rust et `lean4-wsl` aux compagnons Lean. `coursia-ml-training` sert à plusieurs carnets de 02, 03 et 04, que leur README nomme. `coursia-drift` sert à 2.5d, et `py310-gpu` à 4.6c. Installation et versions : [kernels-runtime.md](../../docs/reference/kernels-runtime.md).

### Clés API

- **06** : les labs qui appellent un LLM lisent la variable d'environnement `OPENAI_API_KEY`. Définissez-la avant de lancer Jupyter ; aucun lab ne la charge depuis un fichier.
- **07** : copiez [`OrchestrationAgents/.env.example`](OrchestrationAgents/.env.example) en `.env` dans le même dossier, choisissez `ACTIVE_PROVIDER` parmi `gemini`, `openai`, `openrouter`, `qwen`, `vllm` et `lmstudio`, puis renseignez la clé du fournisseur choisi (`<votre clé>`). Les fournisseurs locaux (`vllm`, `lmstudio`) se configurent par une URL.
- Le `.env` de 07 est ignoré par Git. N'écrivez jamais une clé dans un carnet, et ne la committez pas.

Pour les agents, la configuration est propre au fournisseur et au lab : l'exemple `.env.example` se trouve dans `ML/OrchestrationAgents`, pas à la racine ML. Les appels externes, accès Kaggle et projets BigQuery demandent les identifiants correspondants. Les sorties conservées dans les carnets permettent la lecture, mais ne garantissent pas la disponibilité future d'un service.

### Dépannage

| Problème | Vérification ou correction |
|---|---|
| Noyau C# absent | Installer l'outil avec `dotnet tool install -g Microsoft.dotnet-interactive --version 1.0.712001`, puis exécuter `dotnet interactive jupyter install` et `jupyter kernelspec list`. S'il est déjà installé, utiliser `dotnet tool update -g Microsoft.dotnet-interactive --version 1.0.712001`. Voir les [instructions des noyaux](../../docs/reference/kernels-runtime.md). |
| Jupyter absent | Installer `python -m pip install jupyterlab ipykernel` dans l’environnement choisi, puis sélectionner son noyau. |
| Import Python absent | Vérifier le noyau actif et installer les dépendances du parcours dans son environnement. |
| Clé OpenAI absente (sous-série 06) | La clé est lue dans l'environnement du processus Jupyter (`OPENAI_API_KEY`). Un fichier `.env` posé à côté du carnet n'est pas chargé : définissez la variable, puis relancez Jupyter. Ne pas committer la clé. |
| `ImportError` sur `langchain`, `langchain_openai` ou `langgraph` | L'environnement actif n'a pas les dépendances du track : `pip install -r MyIA.AI.Notebooks/ML/AgentsDonnees/requirements.txt`, puis vérifiez que le noyau Jupyter pointe vers ce même environnement. |
| `google.adk` introuvable, ou un agent ADK qui ne répond pas | Installez [OrchestrationAgents/requirements.txt](OrchestrationAgents/requirements.txt) dans l'environnement du noyau avec `python -m pip install -r MyIA.AI.Notebooks/ML/OrchestrationAgents/requirements.txt` depuis la racine du dépôt ; vérifiez `ACTIVE_PROVIDER` et la clé correspondante dans le `.env` de 07. La section 4 du [Lab 8](OrchestrationAgents/Day4-Foundations/OA-08-ADK-Introduction-Python.ipynb) liste les fournisseurs disponibles et teste le fournisseur actif. |
| Pas de compte Google Cloud | Seul le [Lab 16](OrchestrationAgents/Day7-Production/OA-16-Data-Science-Agent-Python.ipynb) interroge BigQuery ; sans identifiants, il renvoie `BQ_CREDENTIALS_MISSING` plutôt que des données fabriquées, et le carnet dit ce qu'il faut configurer. |
| CSV introuvable | Vérifier le répertoire de travail et le chemin attendu par le carnet. |

### Passer de LangChain à Google ADK

Les correspondances se lisent dans les labs eux-mêmes :

| Dans 06 (LangChain) | Dans 07 (Google ADK) | Où le voir |
|---|---|---|
| un outil `@tool` dont la docstring guide le modèle (Lab 6) | une fonction Python typée et documentée, déclarée comme outil d'un agent ADK | Lab 9 |
| `create_pandas_dataframe_agent` et son interpréteur `python_repl_ast` (Lab 7) | des outils Pandas typés, surface bornée aux fonctions déclarées ; ou du code généré puis exécuté localement par un exécuteur | Lab 9 (section « Comparaison avec LangChain »), Lab 11 |
| le graphe ReAct de `create_react_agent` (Lab 6) | un `Runner` ADK qui exécute un agent dans une session | Labs 8 et 11 |
| l'historique des messages | la session ADK, puis la conversation persistée par `ConversationRunner` | Labs 8 et 12e |

## Technologies — tous niveaux

| Domaine | Bibliothèques | Sous-séries |
|---|---|---|
| Données et visualisation | NumPy, Pandas, Matplotlib, Seaborn | 01, 06 |
| Machine learning | scikit-learn ; Optuna (2.10), imbalanced-learn (2.12), SHAP, LIME et DiCE (2.14), diffprivlib (2.15), CVXPY (2.11e), alibi-detect (2.5d) | 02, 06 |
| Deep learning | PyTorch, torchvision, `diffusers` (3.10) | 03, 04 |
| Détection d'objets | détecteurs `torchvision`, `ultralytics`, LibreYOLO | 04 |
| Signal | PyWavelets, scikit-image, kymatio | 05 |
| Agents | LangChain, LangGraph, `langchain-experimental` ; Google ADK, LiteLLM | 06, 07 |
| Autres langages | .NET (MathNet, TorchSharp), Rust (`smartcore`), Lean 4 | jumeaux et compagnons |

## Pour aller plus loin — Recherche

### Généralisation : relier la mesure aux hypothèses

Le carnet [2.8 — Théorie PAC](DataScienceWithAgents/02-ML-Cours/MLC-08-Theorie-PAC-Python.ipynb) demande sous quelles hypothèses l'erreur observée renseigne l'erreur sur de nouvelles données. Dans le cas réalisable d'une classe finie d'hypothèses `H`, avec exemples indépendants et de même distribution, une borne classique pour un apprenant cohérent est `m ≥ (ln |H| + ln(1/δ)) / ε` : avec probabilité au moins `1 − δ`, l'erreur est au plus `ε`. Les hypothèses de réalisabilité, d'échantillonnage et de cohérence font partie de l'énoncé ; elles ne sont pas automatiquement satisfaites par un pipeline réel.

La convergence du perceptron donne un autre type de garantie. Pour des exemples de norme au plus `R`, séparables avec une marge `γ` par un vecteur unitaire, chaque erreur augmente suffisamment l'alignement avec ce séparateur, tandis que la norme du vecteur appris croît de façon contrôlée. En combinant les deux inégalités avec Cauchy–Schwarz, on obtient la borne de Novikoff `(R/γ)²` sur les erreurs. Cette conclusion concerne ce modèle et ces hypothèses, pas tout réseau entraîné par descente de gradient.

Le carnet [2.9 — Grokking et généralisation](DataScienceWithAgents/02-ML-Cours/MLC-09-Grokking-Generalisation-Python.ipynb) ouvre sur des dynamiques où mémorisation et généralisation apparaissent à des moments différents. Les approfondissements explorent des mécanismes et modèles explicatifs ; une courbe particulière et une théorie effective doivent être confrontées à leurs conditions d'observation.

### Formalisations Lean

Le projet [learning_theory_lean](learning_theory_lean/README.md) accompagne ces questions avec des définitions et énoncés formels. Le carnet [2.8b — PAC en Lean](DataScienceWithAgents/02-ML-Cours/MLC-08b-Theorie-PAC-Lean.ipynb) permet de lire les signatures et hypothèses des résultats ; [2.8d — Novikoff](DataScienceWithAgents/02-ML-Cours/MLC-08d-Novikoff-Convergence-Lean.ipynb) accompagne la borne de convergence ; [2.9f — Théorie effective du grokking](DataScienceWithAgents/02-ML-Cours/MLC-09f-Grokking-Theorie-Effective-Lean.ipynb) prolonge le fil théorique.

Le compagnon [SL-01b — apprentissage logique en Lean](ApprentissageSymbolique/SL-01b-LogicalLearning-Lean.ipynb) explore aussi les bornes PAC et le perceptron. Les projets voisins offrent des rapprochements thématiques, à lire avec leurs hypothèses propres :

| Notion abordée en ML | Formalisation voisine |
|---|---|
| Décision sous incertitude et apprentissage | [decision_theory_lean](../Probas/DecisionTheory/decision_theory_lean/) |
| Allocation et croissance | [kelly_lean](../QuantConnect/kelly_lean/) |
| Vote et attribution | [Choix social](../GameTheory/SocialChoice/social_choice_core_lean/) et [jeux coopératifs](../GameTheory/game_theory_lean/CooperativeGames/) |
| Recherche de chemin et heuristiques | [search_lean](../Search/search_lean/) |
| Argumentation | [argumentation_lean](../SymbolicAI/Tweety/argumentation_lean/) |

Le statut des modules, leurs toolchains et leurs points d'entrée sont rassemblés dans [LEAN_INVENTORY.md](LEAN_INVENTORY.md). Lire les hypothèses et dépendances d'un théorème permet de préciser ce qu'il certifie. Une preuve sur un modèle mathématique ne valide pas à elle seule les données, l'implémentation ou le résultat expérimental d'un autre carnet. Les exercices formels restent des activités à compléter lorsque le carnet les présente ainsi.

### Concevoir une comparaison qui puisse être contredite

Choisir une métrique avant les essais, réserver un jeu d'évaluation, fixer un budget et conserver les graines aide à rendre les comparaisons interprétables. Les répétitions d'un entraînement mesurent une variabilité différente de celle obtenue en changeant les données. Une ablation permet d'interroger un composant ; une analyse par sous-groupes peut révéler un défaut caché par la moyenne.

Ces principes relient toutes les branches de la famille : comparer des entraîneurs AutoML, une représentation de scattering, un fine-tuning en vision ou un workflow d'agents exige de définir ce qui reste fixe et ce qui change. Une expérience qui échoue ou un modèle simple qui résiste à la comparaison peut être aussi instructif qu'un meilleur score.

### Prolonger vers les autres familles

- [Probas](../Probas/README.md) approfondit la modélisation de l'incertitude : passer d'un point prédit à une distribution demande un modèle probabiliste et une procédure d'inférence.
- [Apprentissage par renforcement](ApprentissageParRenforcement/README.md) traite les décisions séquentielles lorsque les actions influencent les observations futures. Les notions de validation et de généralisation restent utiles, mais l'évaluation doit tenir compte de cette interaction.
- [QuantConnect](../QuantConnect/README.md) fournit un domaine d'application où l'ordre temporel, les coûts et le protocole d'évaluation des stratégies deviennent essentiels.
- [GenAI](../GenAI/README.md) prolonge architectures génératives, adaptation et applications à outils. Le fil ML donne les mécanismes d'apprentissage et les critères nécessaires pour interpréter ces modèles et leurs évaluations.

## Ce que vous emportez — le fil Python et agents

Le fil fait traverser un **changement de posture** : passer de *l'écriture* du code d'analyse à *l'orchestration* d'agents qui le produisent et l'exécutent, sans perdre la capacité de le juger.

- **Les fondations, volontairement manuelles** : NumPy, Pandas, scikit-learn, la rétropropagation, la convolution, l'ondelette — chaque mécanisme écrit puis vérifié contre une référence. C'est le référent qui rend le travail de l'agent jugeable.
- **L'agent unique outillé** (06) : la chaîne LCEL, puis l'agent ReAct, puis l'agent qui écrit son code (CodeAct). L'enjeu n'est pas la magie du modèle mais le cadre : quels outils exposer, quelle sortie exiger, quelle trace relire.
- **Le système d'agents** (07) : planificateur, codeur, exécuteur et vérificateur, puis DS-STAR et MLE-STAR, jusqu'au projet final. La question devient « comment concevoir un système qui exécute l'analyse, la valide et la raffine ? », et chaque lab montre aussi où ce système se trompe.

La thèse est honnête : les agents LLM ne remplacent pas le data scientist, ils *reconfigurent* son métier, de l'exécution vers la spécification et la validation. La valeur d'un agent se mesure moins à ce qu'il *produit* qu'à la *qualité du cadre* dans lequel il opère.

## Ressources — tous niveaux

- [ML.NET](https://learn.microsoft.com/dotnet/machine-learning/) et [exemples officiels](https://github.com/dotnet/machinelearning-samples) pour les pipelines C#.
- [Pandas](https://pandas.pydata.org/docs/) et [scikit-learn](https://scikit-learn.org/stable/user_guide.html) pour les données, modèles et protocoles d'évaluation.
- [PyTorch](https://pytorch.org/tutorials/) pour les réseaux, l'autodifférentiation et l'entraînement.
- [LangChain](https://docs.langchain.com/), [LangGraph](https://langchain-ai.github.io/langgraph/), [Google ADK](https://google.github.io/adk-docs/) et [LiteLLM](https://docs.litellm.ai/) pour les outils et workflows des parcours agents.
- [Supports du cours sur l'apprentissage](../../slides/06-apprentissage/) pour le fil théorique ; les README locaux portent la bibliographie de leurs approfondissements.
- [Hands-On AI Trading](https://www.hands-on-ai-trading.com/) pour les applications financières et les ponts avec les pipelines ML.NET, à lire avec les prérequis du domaine.
- [Manifeste des figures](assets/readme/MANIFEST.md) pour les exports conservés ; les légendes ci-dessus précisent leur interprétation et le cas de la figure ADK archivée.

[Retour aux notebooks](../README.md) · [Catalogue du dépôt](../../COURSE_CATALOG.generated.md) · [Licence](../../LICENSE)
