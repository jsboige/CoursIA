# DataScienceWithAgents — de la data science en Python aux agents qui la font

[← ML (série parente)](../README.md) | [ML.NET (C#) →](../ML.Net/README.md) | [Entrée : 01-Python-For-Data-Science →](01-Python-For-Data-Science/README.md)

Cette série mène de la manipulation de données en Python à l'orchestration d'**agents LLM** qui écrivent et exécutent eux-mêmes le code d'analyse. Elle tient en une thèse : on ne juge ce qu'un agent produit que si l'on sait faire soi-même ce qu'on lui délègue. Les sous-séries 01 à 05 construisent ce référent à la main — les données, l'apprentissage automatique, les réseaux de neurones, la vision, le signal. Les sous-séries 06 et 07 s'en servent pour encadrer des agents, d'un agent outillé avec LangChain jusqu'aux systèmes multi-agents de Google ADK.

## Pourquoi cette série — découverte

La data science traditionnelle suit un workflow manuel : charger, nettoyer, transformer, modéliser, évaluer. Cette série introduit un **changement de paradigme** : orchestrer des agents LLM qui automatisent ce workflow. L'objectif n'est pas de remplacer le data scientist, mais de comprendre *quand* un agent accélère réellement le travail et *comment* l'encadrer.

Les fondations sont donc volontairement manuelles, et elles suivent toutes la même discipline : écrire le mécanisme, le vérifier contre une référence — une bibliothèque, un gradient numérique, une preuve Lean —, puis seulement l'utiliser comme une boîte. Le socle scikit-learn ouvre `fit()` avant de l'appeler ; le deep learning écrit la rétropropagation en NumPy avant PyTorch ; la vision écrit la convolution et la détection avant `torchvision` ; les ondelettes construisent la transformée avant PyWavelets et kymatio. C'est ce référent qui rend *jugeable* le travail d'un agent : la règle des 80/20 qui ouvre le Lab 4 le rappelle, la préparation des données reste le cœur du métier, l'agent l'accélère sans l'effacer.

Côté agents, chaque lab pose la question du cadre plutôt que de vendre l'autonomie. La trace d'un agent Pandas montre que sa réponse habille un calcul et non un chiffre deviné (Lab 7). La description qu'un modèle donne de son propre framework est générique : une réponse de modèle n'est pas une source (Lab 8). L'importance qu'un LLM attribue à un bloc de code est une estimation, pas une ablation mesurée (Lab 14). Sans identifiants cloud, l'agent BigQuery le dit au lieu de fabriquer des données (Lab 16). Et un rapport qui ne reçoit pas les résultats de l'exécution reste générique ou invente ses chiffres : le projet final le répare en exercice, en injectant ces résultats (Lab 17).

## Comment lire ce README — découverte

Le principe [« Choisir sa vitesse de lecture »](../../../README.md#choisir-sa-vitesse-de-lecture) distingue trois vitesses, qui suivent le même fil : le parcours principal, les approfondissements et la recherche.

- **Vous découvrez** : le parcours principal donne une ligne par sous-série, dans l'ordre. Chaque sous-série a son propre README, dont le parcours principal se lit par numéros nus, sans ouvrir une lettre.
- **Vous creusez** : « Ce que chaque sous-série apporte » résume le fil de chacune et ce qu'il est devenu ; « Approfondissements » rassemble les carnets lettrés, les jumeaux de langage, les compagnons formels et l'auto-évaluation.
- **Vous enseignez ou cherchez un itinéraire** : « Parcours de lecture » propose des itinéraires par objectif, à travers les sous-séries ; « Prérequis » et « Installation » disent ce qu'il faut avant d'ouvrir un carnet.

Chaque section annonce son public dans son titre. Les décomptes (carnets, cellules, maturité) vivent dans le [catalogue généré du dépôt](../../../COURSE_CATALOG.generated.md), pas dans ce README.

### La même enquête, du tableau au rapport produit par un agent

Vous devez estimer, à la fin de chaque journée, le risque qu’une commande arrive en retard. Avant d’ouvrir un modèle, donnez un sens à une ligne. Une commande apparaît-elle une fois ou à chaque changement de statut ? La date enregistrée est-elle celle de l’expédition ou celle à laquelle on a appris qu’elle avait eu lieu ? Prenez ce cas comme exercice pour relier les étapes du cours.

Avec [Pandas](01-Python-For-Data-Science/notebooks/PyDS-03-Analyse_de_Donnees_avec_Pandas-Python.ipynb), reconstruisez le tableau qu’on aurait pu consulter le soir même. Dans [le premier projet d’apprentissage](02-ML-Cours/MLC-01-Workflow-ML-Python.ipynb), séparez l’entraînement de l’évaluation **avant** d’ajuster les transformations. Une colonne issue de la livraison réelle suffirait à rendre l’exercice très facile et le système inutilisable le jour de la prédiction.

Le service chargé des retards peut traiter vingt dossiers. Pour les ordonner, il a besoin d’un classement. Pour dimensionner l’équipe de demain, il voudrait que le nombre de retards prévu corresponde en moyenne au nombre constaté. Le cours sur [la calibration](02-ML-Cours/2.5b-Calibration-Probabilites.ipynb) montre pourquoi un classement utile peut donner des probabilités trompeuses. Celui sur [la dérive en production](02-ML-Cours/2.5d-Derive-Distribution-Deploiement.ipynb) demande ce qu’il advient de cette correspondance après un changement de clientèle ou de transporteur.

Confiez enfin le rapport aux [agents de données](06-Agents-de-Donnees/README.md). Demandez avec chaque chiffre la requête exécutée et la population retenue. L’[orchestration](07-Orchestration-d-Agents/README.md) introduit alors une responsabilité supplémentaire. Qui peut constater qu’un outil a échoué et empêcher qu’une absence de résultat soit présentée comme zéro retard ?

## Parcours principal — découverte et Licence

Le fil va des données aux agents. Une seule bifurcation : après le socle 02, la branche 03 → 04 → 05 (réseaux, vision, signal) est un approfondissement, pas un passage obligé avant les agents. La sous-série 06 suppose 01 et gagne à suivre 02, dont elle réutilise les gestes d'évaluation.

| # | Sous-série | Ce qu'on y apprend | Public et prérequis | Suite naturelle |
|---|---|---|---|---|
| 01 | [Python pour la data science](01-Python-For-Data-Science/README.md) | Le strict nécessaire de Python, puis NumPy et Pandas, une visualisation qui répond à une question, l'audit et le nettoyage d'un jeu réel (manchots de Palmer) tenu dans un journal de décisions, les statistiques descriptives jusqu'au paradoxe de Simpson mesuré. Des tests unitaires accompagnent NumPy, Pandas et le nettoyage. | Découverte. Bases de programmation ; aucune connaissance préalable de NumPy ou Pandas. | 02, ou directement 06 |
| 02 | [Socle de machine learning](02-ML-Cours/README.md) | Le machine learning avec scikit-learn, posé à la main : workflow et surapprentissage, descente de gradient, régressions, arbres et ensembles, biais-variance et ROC, non supervisé, SVM et k plus proches voisins, théorie PAC, grokking ; puis les gestes du praticien — réglage d'hyperparamètres, régularisation sparse, classes déséquilibrées, analyse d'erreurs, explicabilité, et la donnée comme responsabilité. | Licence. Après 01 ; dérivées et probabilités introduites au fil des paliers. | 03, ou 06 et 07 pour juger ce que les agents produisent |
| 03 | [Deep learning](03-Deep-Learning/README.md) | Le deep learning ouvert couche par couche : théorie de l'information, rétropropagation et optimiseurs écrits en NumPy puis vérifiés contre PyTorch, régularisation, attention jusqu'à un mini-GPT, grokking et double descente, modèles génératifs, distillation, apprentissage contrastif, quantification ; puis le passage à l'échelle — `diffusers`, budget mémoire d'un entraînement, collectives, découpage DDP / ZeRO / FSDP — et le diagnostic d'un entraînement qui n'apprend pas. | Licence. Après 02 (descente de gradient, grokking). | 04 |
| 04 | [Vision](04-Vision/README.md) | Le neurone convolutif écrit à la main, la ConvNet profonde et ce que la connexion résiduelle répare, le transfer learning sur un ResNet18 pré-entraîné ; puis la détection d'objets, d'une grille d'anchors écrite à la main aux détecteurs de `torchvision` et d'`ultralytics`, jusqu'aux scènes difficiles. | Licence. Après 03 ; entraînements de détection mesurés sur GPU. | 05, ou les agents |
| 05 | [Ondelettes et scattering](05-Wavelet-Scattering/README.md) | Construire à la main la transformée en ondelettes (une puis deux dimensions) et la transformée de scattering, les confronter aux bibliothèques de référence sur les mêmes bancs, puis comparer cette représentation construite aux caractéristiques apprises d'un ResNet18. | Licence à recherche. Algèbre linéaire et transformée de Fourier discrète ; 04 éclaire l'étape de synthèse. | 06 |
| 06 | [Agents de données — LangChain / LangGraph](06-Agents-de-Donnees/README.md) | Des chaînes LCEL sur des documents (appel d'offres, CVs fictifs), le nettoyage et la modélisation écrits à la main, puis un agent ReAct et un agent qui écrit et exécute son propre code Pandas, dont la trace se vérifie. | Découverte et Licence. Après 01 ; 02 conseillé pour juger les résultats ; clé API OpenAI. | 07 |
| 07 | [Orchestration d'agents — Google ADK](07-Orchestration-d-Agents/README.md) | Des agents multi-fournisseurs à outils typés, la boucle planificateur-codeur-vérificateur et le pipeline DS-STAR, la recherche de solutions MLE-STAR (ablation, simulateur de compétition Kaggle), un agent BigQuery et un projet final ; des carnets d'approfondissement mesurent orchestration, transfert entre agents, persistance de session et consommation de jetons. | Licence. Après 06 et le socle 02 ; clé d'un fournisseur ou modèle local. | les autres séries du dépôt (voir la conclusion) |

```mermaid
flowchart LR
    P01["01 Python pour la data science"] --> P02["02 Socle ML"]
    P01 --> P06["06 Agents de données - LangChain"]
    P02 --> P06
    P06 --> P07["07 Orchestration - Google ADK"]
    P02 --> P03["03 Deep learning"]
    P03 --> P04["04 Vision"]
    P02 --> P05["05 Ondelettes et scattering"]
    P04 -.-> P05
```

## Ce que chaque sous-série apporte — Licence

### 01 — Python pour la data science

La porte d'entrée, en amont de NumPy et Pandas : le Python nécessaire pour lire la suite (types, structures, fonctions, fichiers, lecture d'une trace d'erreur), puis les gestes que la data science suppose acquis. NumPy y est abordé par la vectorisation et par les contrats de forme des tableaux, Pandas par les jointures et les valeurs manquantes. La visualisation part d'une question et choisit le graphique qui y répond, Matplotlib d'abord, Seaborn ensuite. Le nettoyage d'un jeu réel, les manchots de Palmer dans leur version brute, consigne chaque décision dans un journal et reproduit la référence publiée. Les statistiques descriptives vont jusqu'au paradoxe de Simpson, mesuré sur les données. La provenance des données est documentée dans `data/PROVENANCE.md`, et des tests unitaires (`tests/`) couvrent NumPy, Pandas et le nettoyage. Le [Lab 1](06-Agents-de-Donnees/Day1-Foundations/Labs/AgD-01-PythonForDataScience-Python.ipynb) de la sous-série 06 met ces gestes en pratique sur des ventes synthétiques.

### 02 — Socle de machine learning

Le maillon qui manquait entre NumPy/Pandas et les labs agents : un socle qui pose le workflow, un modèle ou une métrique comme un sujet en soi, avec les vraies API scikit-learn exécutées. Les numéros nus suivent l'arc classique — workflow (2.1), optimisation (2.2), famille de modèles (2.3, 2.4, 2.7), évaluation (2.5), non supervisé (2.6), cadre théorique (2.8) et épilogue sur le grokking (2.9). Le parcours se prolonge par les gestes du praticien : réglage d'hyperparamètres par grille, hasard et TPE (2.10), régularisation sparse (2.11), classes déséquilibrées où la précision ment (2.12), diagnostic d'un modèle entraîné par tranches (2.13), explication d'une décision individuelle par SHAP, LIME et contrefactuels (2.14). Il se clôt sur la donnée comme responsabilité (2.15) : une inférence d'appartenance menée pour de vrai, la confidentialité différentielle écrite à la main puis confrontée à `diffprivlib`, une datasheet et une model card. Les premiers carnets intègrent des questions d'auto-évaluation (voir « Approfondissements »). Les jeux réels viennent de scikit-learn (`load_breast_cancer`, `load_digits`) ou sont fournis avec la série (German Credit pour 2.14).

### 03 — Deep learning

Le chaînon entre le gradient ouvert sur une droite (2.2) et le premier réseau entraîné en boîte noire (2.9) : la rétropropagation écrite à la main. Chaque mécanisme est implémenté en NumPy pur, vérifié par différence finie et par parité pas à pas avec PyTorch, puis relié à l'API que consomment les autres séries du dépôt. Le parcours va de la théorie de l'information (3.0) aux optimiseurs, à la régularisation et à l'attention jusqu'à un mini-GPT entraîné dans le carnet (3.1 à 3.4). Suivent les phénomènes de généralisation, les modèles génératifs (VAE, GAN, diffusion), la distillation, l'apprentissage contrastif et la quantification écrite bit à bit (3.5 à 3.9). Le fil s'étend ensuite au passage à l'échelle. La bibliothèque `diffusers` est confrontée aux implémentations maison (3.10). Le budget mémoire d'un entraînement est calculé à la main puis mesuré (3.11). L'anneau `all-reduce` est écrit contre l'appel natif (3.12). DDP, ZeRO et FSDP sont mesurés à plusieurs rangs, avec le parallélisme de pipeline (3.13). Une méthode pour diagnostiquer un entraînement qui n'apprend pas (3.14) précède le réseau récurrent écrit à la main et sa mémoire mesurée (3.15). Les carnets qui exigent un noyau dédié ou un matériel particulier, jusqu'aux deux cartes réelles de 3.13b, le disent dans le README de la sous-série.

### 04 — Vision

La même discipline appliquée à l'image. Le neurone convolutif est écrit à la main, avec parité NumPy ↔ torch (4.1). La pile profonde montre pourquoi le gradient meurt sans connexion résiduelle (4.2). Le transfer learning greffe une tête sur un ResNet18 pré-entraîné et compare les régimes gelé et fine-tuné (4.3). La série s'est ensuite étendue à la détection d'objets. Une grille d'anchors, une loss, un décodage par NMS et un mAP sont d'abord calculés à la main (4.4). Les détecteurs pré-entraînés de `torchvision` sont ensuite fine-tunés sur le même terrain (4.5). YOLO sous `ultralytics` affronte enfin un générateur de scènes difficiles, et l'on y lit un protocole de mesure qui peut masquer la dégradation (4.6).

### 05 — Ondelettes et scattering

Comment représenter un signal pour que l'essentiel tienne en peu de nombres, puis pour que deux images décalées se ressemblent encore ? La sous-série construit d'abord à la main l'ondelette 1D, l'ondelette 2D et la cascade de scattering, en mesurant son invariance par translation (étape 00). Elle confronte ensuite ces moteurs aux bibliothèques de référence : débruitage par estimateurs adaptatifs (WS-01), puis kymatio contre le moteur maison : l'implémentation vectorisée achète la vitesse et la mémoire, mais ne garantit pas la précision, qui dépend des filtres (WS-02). Elle referme l'arc sur la question de synthèse (WS-03). Le scattering, construit, gagne le test propre ; le ResNet18, appris, gagne la robustesse au décalage. Aucune des deux représentations ne domine tous les axes.

### 06 — Agents de données (LangChain)

Le track LangChain laisse au modèle un peu plus de liberté à chaque palier, et montre chaque fois comment le contrôler. Les chaînes LCEL `prompt | llm` des Labs 2 et 3 suivent un chemin écrit d'avance, et leur sortie structurée se relit. L'agent du Lab 6 choisit son outil dans le graphe ReAct de `create_react_agent`, autour d'un outil volontairement minimal. L'agent du Lab 7 écrit et exécute son propre code Pandas (motif CodeAct), et sa trace prouve que la réponse vient du calcul. Entre les deux, les Labs 1, 4 et 5 restent écrits à la main. Le Lab 5 change de jeu de données pour sa classification et dit pourquoi : le fichier nettoyé au Lab 4 est trop petit pour qu'un modèle s'y évalue.

### 07 — Orchestration d'agents (Google ADK)

Le track Google ADK, organisé en journées, passe de l'agent unique au système d'agents.

- **Fondations (Labs 8 et 9)** : le fournisseur se choisit par configuration, les sessions portent l'état conversationnel, et une réponse de modèle sur ADK lui-même n'est pas une source. Le premier agent ADK appelle des outils Pandas typés, dont chaque appel est observable et chaque résultat recalculable ; le carnet le compare explicitement à l'agent LangChain du Lab 7.
- **DS-STAR (Labs 10 à 12)** : le profil d'un fichier est calculé de façon déterministe et reste la source des chiffres ; l'agent ADK l'interprète en appelant un outil, ce que sa trace permet de compter. Dans la boucle planificateur-codeur-exécuteur-vérificateur, la version pilotée par le seul texte du modèle échoue sur une colonne mal nommée, tandis que la boucle ADK, dont le planificateur lit le schéma par l'outil `get_dataset_schema`, réussit. Le pipeline complet juge chaque analyse par double ancrage : le verdict du vérificateur, et le même calcul refait en Pandas hors LLM.
- **MLE-STAR (Labs 13 à 15)** : la recherche d'articles interroge réellement arXiv (Papers With Code y est simulé), et le squelette de code proposé reste plausible mais non validé. L'importance des blocs de code est une estimation du LLM, pas une ablation mesurée, et le code raffiné ajoute une validation croisée imbriquée. Un simulateur de compétition Kaggle exécute le code évalué et rapporte aussi un cas faible.
- **Production (Labs 16 et 17)** : un agent route une question vers SQL (BigQuery) ou vers Python et, sans identifiants, renvoie `BQ_CREDENTIALS_MISSING` au lieu d'inventer des données. Le projet final assemble agents ADK et composants déterministes ; il montre une boucle qui ne converge pas en un seul passage, et un rapport qui, privé des résultats de l'exécution, reste générique — l'exercice le corrige en les lui injectant.

Le code partagé vit à côté des labs : `config/providers.py` lit le fichier `.env` du dossier, et `utils/` porte le runtime ADK, l'orchestrateur et le `ConversationRunner`, avec leurs tests.

## Approfondissements — Licence et lectures avancées

Les carnets lettrés ne sont pas des étapes : chacun approfondit un palier et se lit après lui. Le README de chaque sous-série les présente palier par palier, avec leurs mesures ; voici la carte.

### Autour du socle ML (02)

- **Autour de 2.3** : [2.3b](02-ML-Cours/MLC-03b-Naive-Bayes-Generatif-Python.ipynb), le pont génératif par le classifieur naïf de Bayes ; [2.3c](02-ML-Cours/MLC-03c-Regression-Grande-Dimension-Python.ipynb), la régression quand p > n (ridge, PCR, PLS) ; [2.3d](02-ML-Cours/MLC-03d-Modele-Gaussien-LDA-QDA-Python.ipynb), l'analyse discriminante linéaire et quadratique.
- **Autour de 2.4** : [2.4b](02-ML-Cours/MLC-04b-AdaBoost-From-Scratch-Python.ipynb), AdaBoost écrit à la main, borne d'erreur vérifiée.
- **Autour de 2.5** : [2.5b](02-ML-Cours/2.5b-Calibration-Probabilites.ipynb), la calibration des probabilités ; [2.5c](02-ML-Cours/2.5c-Equite-Sous-Groupes.ipynb), l'équité par sous-groupe ; [2.5d](02-ML-Cours/2.5d-Derive-Distribution-Deploiement.ipynb), la dérive de distribution au déploiement, avec des détecteurs réimplémentés puis confrontés à `alibi-detect`.
- **Autour de 2.7** : [2.7b](02-ML-Cours/2.7b-SMO-From-Scratch.ipynb), le solveur SMO écrit à la main (conditions KKT, gap de dualité) ; [2.7c](02-ML-Cours/2.7c-SVM-SOTA-Comparison.ipynb), LIBSVM lu sous le capot de `sklearn.svm.SVC`.
- **Autour de 2.8** : [2.8b](02-ML-Cours/2.8b-Theorie-PAC-Lean.ipynb), les étapes de la borne PAC (Markov, Hoeffding, borne de l'union, ERM, complexité d'échantillon) suivies dans le lake Lean `learning_theory_lean` ; [2.8c](02-ML-Cours/2.8c-Borne-Temoin-Concentration.ipynb), la carte transversale et son compagnon numérique (témoin extrémal, inégalité de Hoeffding) ; [2.8d](02-ML-Cours/2.8d-Lean-Novikoff-Convergence.ipynb), la convergence du Perceptron démontrée en Lean.
- **Autour de 2.9** : la famille du grokking et de l'interprétabilité — [2.9b](02-ML-Cours/2.9b-GenEFT-Theorie-Effective.ipynb) théorie effective, [2.9c](02-ML-Cours/2.9c-Grokking-Diagrammes-Phases.ipynb) diagrammes de phases, [2.9d](02-ML-Cours/2.9d-Features-Circulaires-Helice-Nombres.ipynb) features circulaires et hélice des nombres, [2.9e](02-ML-Cours/2.9e-MIPS-Extraction-Programme.ipynb) extraction du programme qu'un réseau implémente, [2.9f](02-ML-Cours/2.9f-Grokking-Theorie-Effective-Lean.ipynb) le théorème démontré en Lean, [2.9g](02-ML-Cours/2.9g-Geometrie-de-la-Verite.ipynb) la vérité comme direction géométrique, [2.9h](02-ML-Cours/2.9h-Grokking-Theoreme-Checkpoints-SAE-Python.ipynb) ce théorème mis à l'épreuve sur un réseau entraîné.
- **Autour de 2.11** : la chaîne de l'optimisation convexe — [2.11b](02-ML-Cours/2.11b-Proximal-Operators-From-Scratch.ipynb) opérateurs proximaux (ISTA, FISTA), [2.11c](02-ML-Cours/2.11c-Lasso-SOTA-Comparison.ipynb) le LASSO de scikit-learn et `LassoCV`, [2.11d](02-ML-Cours/2.11d-Optimisation-ADMM-From-Scratch.ipynb) ADMM, [2.11e](02-ML-Cours/2.11e-CVXPY-Optimisation.ipynb) CVXPY, [2.11f](02-ML-Cours/2.11f-Comparaison-Optimisation-Convexe.ipynb) le tableau croisé de tous les solveurs.
- **Autour de 2.14** : [2.14b](02-ML-Cours/2.14b-XAI-Shap-Attribution-Causal-Bridge.ipynb), le pont entre attribution et causalité, SHAP marginal contre SHAP conditionnel sur un graphe causal explicite.

### Autour du deep learning (03)

- [3.0b](03-Deep-Learning/3.0b-Tenseurs-Strides-Vues-Python.ipynb) : le support mémoire d'un tenseur, strides et vues, avec parité PyTorch.
- [3.4c](03-Deep-Learning/3.4c-MoE-from-scratch.ipynb) : la couche Mixture of Experts écrite à la main ; [3.4d](03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-Python.ipynb) : les Fourier features et le biais spectral.
- [3.6b](03-Deep-Learning/3.6b-Modeles-Generatifs-PyTorch.ipynb) à [3.6e](03-Deep-Learning/3.6e-Modeles-Generatifs-Conditionnels-from-scratch.ipynb) : les génératifs en PyTorch, la diffusion, le score-SDE, puis la génération conditionnelle et le classifier-free guidance.
- [3.9b](03-Deep-Learning/3.9b-Compression-Pruning-from-scratch.ipynb) et son compagnon CPU [3.9c](03-Deep-Learning/3.9c-Pruning-From-Scratch.ipynb) : l'élagage construit à la main ; [3.9e](03-Deep-Learning/3.9e-Compression-SOTA.ipynb) : la compression par l'écosystème `torch.ao` ; [3.9g](03-Deep-Learning/3.9g-Compression-Comparatif-A-vs-B.ipynb) : le comparatif de toutes les méthodes sur le même ResNet-20.
- [3.13b](03-Deep-Learning/3.13b-Deux-Cartes-Reelles-DDP-FSDP-nccl.ipynb) : le dispositif de 3.13 sur deux vraies cartes sous `nccl`, dans un conteneur Linux.

### Autour de la vision (04)

- [4.2b](04-Vision/4.2b-Lean-GradientFlow-Vanishing.ipynb) : l'évanouissement du gradient formalisé en Lean.
- [4.4b](04-Vision/CV-04b-Detection-AnchorFree-From-Scratch-Python.ipynb) et [4.4c](04-Vision/CV-04c-Detection-FocalLoss-From-Scratch-Python.ipynb) : la détection sans anchors et la focal loss, écrites à la main.
- [4.5b](04-Vision/4.5b-Detection-SOTA-Ultralytics.ipynb), [4.5c](04-Vision/CV-05c-YOLOv5-Bench-Ultralytics-Python.ipynb) et [4.5d](04-Vision/4.5d-Detection-SOTA-LibreYOLO.ipynb) : les détecteurs d'`ultralytics`, un banc YOLOv5, puis LibreYOLO.
- [4.6b](04-Vision/4.6b-Detection-Adversarial-Camouflage.ipynb) et [4.6c](04-Vision/4.6c-Detection-Dazzle-Garment-StyleTransfer.ipynb) : le camouflage adversarial, puis un vêtement « dazzle » obtenu par transfert de style.

### Autour des ondelettes (05)

L'étape 00 n'a pas de carnet unique : [00a](05-Wavelet-Scattering/WS-00a-Ondelettes-1D-from-scratch-Python.ipynb) (une dimension), [00b](05-Wavelet-Scattering/WS-00b-Ondelettes-2D-from-scratch-Python.ipynb) (deux dimensions) et [00c](05-Wavelet-Scattering/WS-00c-Scattering-from-scratch-Python.ipynb) (scattering) se lisent dans l'ordre.

### Autour de l'orchestration (07)

Les carnets lettrés du Lab 12 prolongent DS-STAR par des contrats de comportement du registre EPITA (#14058). Ce ne sont pas des jumeaux de langage.

- [12e](07-Orchestration-d-Agents/Day5-DS-Star/OA-12e-Session-Persistence-Python.ipynb) (C1b) : des tours isolés oublient, une conversation persistée par `ConversationRunner` se souvient.
- [12b](07-Orchestration-d-Agents/Day5-DS-Star/OA-12b-Sequential-Orchestration-Python.ipynb) (C4) : un orchestrateur explicite, au-dessus d'ADK, pose le plan avant l'exécution.
- [12c](07-Orchestration-d-Agents/Day5-DS-Star/OA-12c-Agent-Handoff-Python.ipynb) (C5) : le transfert natif `transfer_to_agent`, décidé par l'agent lui-même.
- [12d](07-Orchestration-d-Agents/Day5-DS-Star/OA-12d-Token-Usage-Python.ipynb) (C6) : la consommation de jetons, mesurée appel par appel, et un budget appliqué au-dessus d'ADK, qui n'en fournit pas.

### Jumeaux de langage et compagnons formels

Un **jumeau** partage le numéro et le contenu d'un carnet Python : on choisit l'implémentation, pas le contenu.

- **C#** (noyau `.net-csharp`, .NET Interactive ; MathNet et TorchSharp selon les carnets) : 2.2, 2.3b, 2.3c, 2.3d, 2.5, 2.5b, 2.5c, 2.7b, 2.7c, 2.11b, 2.11d, 2.13, 3.0, 3.0b, 3.1, 3.2, 3.4d, 4.1.
- **Rust** (noyau `rust`, crate `smartcore`) : 2.3b, 2.3c, 2.6, 2.7.

Un **compagnon formel** est un carnet lettré à part entière, sous le noyau `lean4-wsl`, qui démontre en Lean ce que le carnet du palier constate : [2.8b](02-ML-Cours/2.8b-Theorie-PAC-Lean.ipynb), [2.8d](02-ML-Cours/2.8d-Lean-Novikoff-Convergence.ipynb), [2.9f](02-ML-Cours/2.9f-Grokking-Theorie-Effective-Lean.ipynb) et [4.2b](04-Vision/4.2b-Lean-GradientFlow-Vanishing.ipynb).

### L'auto-évaluation formative

Le module [`auto_evaluation.py`](auto_evaluation.py), à la racine de la série (#18207), pose des questions à trois moments d'un carnet : un diagnostic de prérequis avant, des vérifications pendant, des questions de transfert après. Il est formatif : aucune note, et rien n'est conservé au-delà de la session (`bilan_session()` en rend le décompte). La cellule s'exécute sans erreur tant que l'apprenant n'a pas répondu ; la correction ne s'affiche qu'une fois `reponse=None` remplacé par une lettre. Il est utilisé par les carnets 2.1 à 2.6 et par 2.4b.

### Qu’est-ce qui a été appris dans la représentation ?

Pour relier le cours de machine learning aux réseaux profonds, partez du problème à une dimension des [représentations adaptatives](02-ML-Cours/2.16-FGD-Representations-Adaptatives-Python.ipynb). Dessinez les régions où une représentation fixe peine à approcher la cible. Suivez le raffinement de la représentation et comparez la courbe obtenue à celle d’un réseau. La discrétisation sur une grille fait partie de l’expérience. Le carnet précise les écarts de reproduction avec le travail publié.

Revenez ensuite à la [rétropropagation](03-Deep-Learning/3.1-Retropropagation.ipynb) et aux images. Un léger déplacement doit laisser inchangée l’étiquette « chat », mais déplacer la boîte qui situe le chat. La détection et la classification ne demandent donc pas la même réponse à une translation. Lisez en regard les filtres appris par convolution et les opérations imposées dans le parcours sur les ondelettes et le *scattering*. Pour chaque représentation, cherchez une variation qu’elle atténue et une information qu’elle doit préserver pour la tâche.

## Parcours de lecture — découverte et Licence

| Objectif | Itinéraire | Ce qu'on sait expliquer à la fin |
|---|---|---|
| Déléguer une analyse de données à un agent | [1.3 Pandas](01-Python-For-Data-Science/notebooks/PyDS-03-Analyse_de_Donnees_avec_Pandas-Python.ipynb) → [1.5 nettoyage](01-Python-For-Data-Science/notebooks/PyDS-05-Exploration_Nettoyage_Donnees_Reelles-Python.ipynb) → [Labs 1 à 7](06-Agents-de-Donnees/README.md) → [Lab 9](07-Orchestration-d-Agents/Day4-Foundations/OA-09-First-ADK-Agent-Python.ipynb) → [Lab 11](07-Orchestration-d-Agents/Day5-DS-Star/OA-11-Planner-Coder-Loop-Python.ipynb) | Ce qu'un agent a calculé, avec quel outil, et comment le vérifier |
| Comprendre un modèle avant de le confier à un agent | [2.1](02-ML-Cours/MLC-01-Workflow-ML-Python.ipynb) → [2.3](02-ML-Cours/MLC-03-Regression-lineaire-logistique-Python.ipynb) → [2.5](02-ML-Cours/2.5-Biais-Variance-CV-ROC.ipynb) → [2.12](02-ML-Cours/2.12-Donnees-Desequilibrees.ipynb) → [2.13](02-ML-Cours/2.13-Analyse-Erreurs.ipynb) → [2.14](02-ML-Cours/2.14-Explicabilite-SHAP-LIME-Contrefactuels.ipynb) | Ce que mesure une métrique, quand elle ment, et où un modèle se trompe |
| Ouvrir les réseaux de neurones | [2.2](02-ML-Cours/MLC-02-Descente-de-gradient-Python.ipynb) → [2.9](02-ML-Cours/2.9-Grokking-Generalisation.ipynb) → [3.1](03-Deep-Learning/3.1-Retropropagation.ipynb) → [3.2](03-Deep-Learning/3.2-Optimisateurs.ipynb) → [3.4](03-Deep-Learning/3.4-Attention-Transformer-From-Scratch.ipynb) → [4.1](04-Vision/CV-01-Conv-NumPy-Torch-Allclose-Python.ipynb) → [4.2](04-Vision/CV-02-ConvNet-Profonde-Residuelles-Python.ipynb) → [4.3](04-Vision/CV-03-TransferLearning-ResNet-Python.ipynb) | Pourquoi un réseau apprend, et ce que `loss.backward()` calcule |
| Passer un entraînement à l'échelle | [3.11](03-Deep-Learning/3.11-Budget-Memoire-Entrainement.ipynb) → [3.12](03-Deep-Learning/3.12-Les-Collectives.ipynb) → [3.13](03-Deep-Learning/3.13-Decouper-le-Modele-DDP-ZeRO-FSDP.ipynb) → [3.14](03-Deep-Learning/3.14-Debug-Entrainement-N-Apprend-Pas-Python.ipynb) | Où va la mémoire, ce qui circule entre rangs, et quoi vérifier quand la perte ne baisse pas |
| Représenter un signal ou une image | [WS-00a](05-Wavelet-Scattering/WS-00a-Ondelettes-1D-from-scratch-Python.ipynb) → [WS-00b](05-Wavelet-Scattering/WS-00b-Ondelettes-2D-from-scratch-Python.ipynb) → [WS-00c](05-Wavelet-Scattering/WS-00c-Scattering-from-scratch-Python.ipynb) → [WS-01](05-Wavelet-Scattering/WS-01-Denoising-SOTA-Python.ipynb) → [WS-02](05-Wavelet-Scattering/WS-02-Scattering-SOTA-Python.ipynb) → [WS-03](05-Wavelet-Scattering/WS-03-Synthese-Scattering-vs-ResNet-Python.ipynb) | Ce qu'une invariance construite garantit, et ce qu'elle ne garantit pas face à une représentation apprise |
| Concevoir un système d'agents data science | [Lab 8](07-Orchestration-d-Agents/Day4-Foundations/OA-08-ADK-Introduction-Python.ipynb) → [Labs 9 à 12](07-Orchestration-d-Agents/Day5-DS-Star/OA-12-DS-Star-Workshop-Python.ipynb) → [Labs 13 à 15](07-Orchestration-d-Agents/Day6-MLE-Star/OA-15-Kaggle-Challenge-Python.ipynb) → [Labs 16 et 17](07-Orchestration-d-Agents/Day7-Production/OA-17-Final-Project-Python.ipynb) | Comment découper planification, code, exécution et vérification |
| Évaluer un agent sans le croire sur parole | [2.5](02-ML-Cours/2.5-Biais-Variance-CV-ROC.ipynb) → [2.13](02-ML-Cours/2.13-Analyse-Erreurs.ipynb) → [Lab 7](06-Agents-de-Donnees/Day3-Data-Agents/Labs/Lab7-Data-Analysis-Agent/AgD-07-Data-Analysis-Agent-Python.ipynb) → [Lab 11](07-Orchestration-d-Agents/Day5-DS-Star/OA-11-Planner-Coder-Loop-Python.ipynb) → [Lab 14](07-Orchestration-d-Agents/Day6-MLE-Star/OA-14-Ablation-Refinement-Python.ipynb) → [Lab 17](07-Orchestration-d-Agents/Day7-Production/OA-17-Final-Project-Python.ipynb) | La différence entre une trace, un verdict de vérificateur, une estimation de LLM et une mesure |

## Prérequis — découverte

- **Programmation** : des bases de Python suffisent ; le carnet 1.1 couvre le nécessaire pour lire la suite.
- **Mathématiques** : le socle 02 introduit dérivées, probabilités et algèbre linéaire au fil des paliers ; la sous-série 05 suppose l'algèbre linéaire et la transformée de Fourier discrète.
- **Agents** : une clé API OpenAI pour la sous-série 06 ; une clé d'un fournisseur, ou un modèle local, pour la sous-série 07.

## Installation — pratique, tous niveaux

**Dépendances.** Chaque sous-série déclare les siennes, là où elles sont :

| Sous-série | Où trouver les dépendances |
|---|---|
| 01 | NumPy, Pandas, Matplotlib, Seaborn (pas de manifeste propre) |
| 02 | [`02-ML-Cours/requirements.txt`](02-ML-Cours/requirements.txt) |
| 03 | la section « Installation » de [son README](03-Deep-Learning/README.md) (NumPy, Matplotlib, PyTorch, torchvision, `diffusers`) |
| 04 | [`04-Vision/requirements.txt`](04-Vision/requirements.txt) |
| 05 | la section « Installation » de [son README](05-Wavelet-Scattering/README.md), carnet par carnet |
| 06 | [`06-Agents-de-Donnees/requirements.txt`](06-Agents-de-Donnees/requirements.txt) |
| 07 | [`07-Orchestration-d-Agents/requirements.txt`](07-Orchestration-d-Agents/requirements.txt) (`google-adk` épinglé, LiteLLM) |

**Noyaux.** Les carnets Python tournent sous `python3`, sauf mention contraire dans leur README. Les autres noyaux de la série sont les suivants. `.net-csharp` sert aux jumeaux C# (.NET Interactive), `rust` aux jumeaux Rust et `lean4-wsl` aux compagnons Lean. `coursia-ml-training` sert à plusieurs carnets de 02, 03 et 04, que leur README nomme. `coursia-drift` sert à 2.5d, et `py310-gpu` à 4.6c. Installation et versions : [kernels-runtime.md](../../../docs/reference/kernels-runtime.md).

**Clés API.**

- **06** : les labs qui appellent un LLM lisent la variable d'environnement `OPENAI_API_KEY`. Définissez-la avant de lancer Jupyter ; aucun lab ne la charge depuis un fichier.
- **07** : copiez `07-Orchestration-d-Agents/.env.example` en `.env` dans le même dossier, choisissez `ACTIVE_PROVIDER` parmi `gemini`, `openai`, `openrouter`, `qwen`, `vllm` et `lmstudio`, puis renseignez la clé du fournisseur choisi (`<votre clé>`). Les fournisseurs locaux (`vllm`, `lmstudio`) se configurent par une URL.
- Le `.env` de 07 est ignoré par Git. N'écrivez jamais une clé dans un carnet, et ne la committez pas.

## FAQ / Dépannage — tous niveaux

**`ImportError` sur `langchain`, `langchain_openai` ou `langgraph`.** L'environnement actif n'a pas les dépendances du track : `pip install -r 06-Agents-de-Donnees/requirements.txt`, puis vérifiez que le noyau Jupyter pointe vers ce même environnement.

**« OPENAI_API_KEY » introuvable dans un lab de 06.** La clé est lue dans l'environnement du processus Jupyter. Un fichier `.env` posé à côté du carnet n'est pas chargé : définissez la variable, puis relancez Jupyter.

**`google.adk` introuvable, ou un agent ADK qui ne répond pas.** Installez `07-Orchestration-d-Agents/requirements.txt`, vérifiez `ACTIVE_PROVIDER` et la clé correspondante dans le `.env` de 07. La section 4 du [Lab 8](07-Orchestration-d-Agents/Day4-Foundations/OA-08-ADK-Introduction-Python.ipynb) liste les fournisseurs disponibles et teste le fournisseur actif.

**Pas de compte Google Cloud.** Seul le [Lab 16](07-Orchestration-d-Agents/Day7-Production/OA-16-Data-Science-Agent-Python.ipynb) interroge BigQuery ; sans identifiants, il renvoie `BQ_CREDENTIALS_MISSING` plutôt que des données fabriquées, et le carnet dit ce qu'il faut configurer.

**Comment passer de LangChain à Google ADK ?** Les correspondances se lisent dans les labs eux-mêmes :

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

## Ressources — tous niveaux

- [Documentation Pandas](https://pandas.pydata.org/docs/) · [scikit-learn](https://scikit-learn.org/stable/) · [PyTorch](https://pytorch.org/docs/stable/)
- [LangChain](https://python.langchain.com/) · [LangGraph](https://langchain-ai.github.io/langgraph/)
- [Google ADK](https://google.github.io/adk-docs/) · [LiteLLM](https://docs.litellm.ai/)

## Conclusion — ce que vous emportez — découverte

La série fait traverser un **changement de posture** : passer de *l'écriture* du code d'analyse à *l'orchestration* d'agents qui le produisent et l'exécutent, sans perdre la capacité de le juger.

- **Les fondations, volontairement manuelles** : NumPy, Pandas, scikit-learn, la rétropropagation, la convolution, l'ondelette — chaque mécanisme écrit puis vérifié contre une référence. C'est le référent qui rend le travail de l'agent jugeable.
- **L'agent unique outillé** (06) : la chaîne LCEL, puis l'agent ReAct, puis l'agent qui écrit son code (CodeAct). L'enjeu n'est pas la magie du modèle mais le cadre : quels outils exposer, quelle sortie exiger, quelle trace relire.
- **Le système d'agents** (07) : planificateur, codeur, exécuteur et vérificateur, puis DS-STAR et MLE-STAR, jusqu'au projet final. La question devient « comment concevoir un système qui exécute l'analyse, la valide et la raffine ? », et chaque lab montre aussi où ce système se trompe.

La thèse est honnête : les agents LLM ne remplacent pas le data scientist, ils *reconfigurent* son métier, de l'exécution vers la spécification et la validation. La valeur d'un agent se mesure moins à ce qu'il *produit* qu'à la *qualité du cadre* dans lequel il opère.

### Prochaines étapes

- **L'apprentissage automatique en C#** : [ML.Net](../ML.Net/README.md), l'autre branche de la série parente [ML](../README.md).
- **Les probabilités et la causalité** : [Probas](../../Probas/README.md), vers laquelle renvoient les statistiques descriptives de 1.6 et le pont attribution ↔ causalité de 2.14b.
- **Les modèles appliqués au trading algorithmique** : [QuantConnect](../../QuantConnect/README.md).
- **L'IA générative** (image, voix, musique, vidéo, agents) : [GenAI](../../GenAI/README.md).
- **Pour la pratique** : reprenez l'agent du Lab 7 et posez-lui une question que les colonnes du DataFrame ne permettent pas de résoudre. Comment réagit-il ? Confrontez sa réponse à la boucle vérifiée du Lab 11 : c'est la tension vivante de la série, la puissance de l'agent face à la nécessité de l'encadrer.

---

## Licence

Voir la licence du repository principal.
