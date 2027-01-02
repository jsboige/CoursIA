<!-- FICHIER GENERE par scripts/notebook_tools/pyodide_eligibility.py -- ne pas editer a la main. -->

# Eligibilite Pyodide (JupyterLite) des carnets Python

Perimetre : carnets Python suivis par git, hors `_output`, `_en` et `_archive`.
La famille Python se lit sur la langue declaree (`language_info.name`), le nom du
noyau ne servant que de repli : un carnet sans langue ni noyau Python n'est pas
compte -- le census ne suppose pas Python par defaut. Le compte d'une serie peut
donc etre inferieur au nombre de fichiers `.ipynb` qu'elle contient.
Census : **1811** carnets Python, **762** eligibles, **1049** refuses.

Source de verite des paquets : `pyodide-lock.json` (ABI 2026_0, Python 3.14.2, wasm32, emscripten_5_0_3 ; 357 paquets),
commite avec le rapport (`docs/reference/pyodide-lock.json`), ainsi que le cache des sondes
PyPI (`docs/reference/pyodide-wheel-cache.json`) : la regeneration ci-dessous est entierement hors
reseau. Un import absent du lock et absent de la bibliotheque standard est
refuse, sauf si le cache (ou une sonde `--probe-pypi`, acces reseau explicite)
a constate une roue pure ; sans l'un ni l'autre, le refus est rendu tel quel.

Le lock commite provient du canal `dev` de Pyodide, qui avance : le bump du lock
est un geste delibere (regenerer puis committer lock, cache et rapport ensemble),
et un ecart de census entre deux regenerations s'explique d'abord par la
difference de lock, pas par le critere.

Regeneration (hors reseau, deterministe) :

```bash
python scripts/notebook_tools/pyodide_eligibility.py --format md \
  --out docs/reference/pyodide-eligibilite.md \
  --refus-out docs/reference/pyodide-refus.tsv \
  --pyodide-lock docs/reference/pyodide-lock.json \
  --wheel-cache docs/reference/pyodide-wheel-cache.json
```

## Critere d'eligibilite

Un carnet est **eligible** si et seulement si les quatre conditions suivantes sont reunies.
Ce paragraphe est la source de verite : la regenereation du site s'appuie sur ce critere,
jamais sur une liste maintenue a la main.

1. **Aucun GPU** : aucun import de `torch`, `tensorflow`, `jax`, `cupy`, `onnxruntime`,
   ni usage explicite de `torch.cuda` ou de `nvidia-smi`.
2. **Aucune cle d'API** : aucune variable d'environnement dont le nom ressemble a une
   cle (`*KEY*`, `*TOKEN*`, `*SECRET*`, `*PASSWORD*`, `*CREDENTIAL*`), ni saisie
   interactive de secret. Seuls les **noms** sont collectes, jamais les valeurs.
3. **Aucun service reseau** : aucun appel a un hote distant (`http(s)://`), aucun port
   local de service, aucun module client reseau (`requests`, `httpx`, `socket`, ...).
4. **Tous les imports satisfaits par le bundle** : chaque import est soit dans la
   bibliotheque standard, soit un paquet present dans `pyodide-lock.json`, soit
   installe par le carnet lui-meme (`micropip`, `%pip`, `!pip`), soit fourni par un
   module de la **serie** du carnet livre avec lui (helper du carnet, **paquet
   inclus** : un dossier porteur d'un `__init__.py` compte comme un module local)
   dont les propres dependances sont satisfaites. Le bundle publie des fichiers
   et n'installe rien : une roue pure que le carnet n'installe pas n'est pas
   fournie, et un module d'une autre serie n'est pas livre.

Le refus porte toujours un motif : `gpu`, `cle`, `reseau`, `import_absent` ou
`suffisance` (une dependance que le bundle ne pourra pas fournir).

Lock de reference : `pyodide-lock.json` (ABI 2026_0, Python 3.14.2, wasm32, emscripten_5_0_3, 357 paquets).

Les **noms** des variables d'environnement ne sont pas publies : un nom qui ressemble
a une cle (`*_API_KEY`) fait echouer le scanner de secrets du depot, alors que le nom
seul n'est pas un secret. Le detail des refus (`pyodide-refus.tsv`) publie donc le
**nombre** de variables detectees (`cle=N`), pas leurs noms ; les noms restent
accessibles en local avec `--detail-cle` (sortie a ne pas committer).

## Table par serie

| Serie | Carnets Python | Eligibles | Refuses | dont GPU | dont cle | dont reseau | dont import absent | dont suffisance |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 00-GenAI-Environment | 10 | 2 | 8 | 1 | 4 | 7 | 1 | 7 |
| 3D | 15 | 4 | 11 | 11 | 0 | 1 | 2 | 3 |
| AgentFramework | 2 | 0 | 2 | 0 | 1 | 1 | 2 | 2 |
| AgentSystems | 6 | 4 | 2 | 0 | 0 | 2 | 0 | 2 |
| AgentsDonnees | 7 | 2 | 5 | 0 | 3 | 0 | 0 | 5 |
| Applications | 13 | 11 | 2 | 2 | 0 | 0 | 2 | 0 |
| ApprentissageParRenforcement | 41 | 11 | 30 | 23 | 1 | 0 | 2 | 23 |
| ApprentissageProfond | 35 | 5 | 30 | 30 | 0 | 0 | 9 | 1 |
| ApprentissageSymbolique | 22 | 7 | 15 | 7 | 2 | 2 | 6 | 8 |
| ArgumentAnalysis | 47 | 18 | 29 | 1 | 8 | 11 | 15 | 21 |
| Audio | 53 | 2 | 51 | 29 | 21 | 16 | 20 | 49 |
| Audit-Algorithme | 2 | 0 | 2 | 0 | 0 | 0 | 2 | 0 |
| Biologie | 22 | 11 | 11 | 1 | 0 | 2 | 6 | 7 |
| CaseStudies | 4 | 0 | 4 | 0 | 4 | 0 | 0 | 4 |
| Causalite | 15 | 4 | 11 | 2 | 0 | 1 | 0 | 10 |
| Clips | 2 | 0 | 2 | 0 | 0 | 0 | 2 | 0 |
| Coalitions | 6 | 4 | 2 | 0 | 0 | 0 | 1 | 1 |
| DataScienceWithAgents | 38 | 19 | 19 | 9 | 0 | 0 | 8 | 8 |
| DecisionTheory | 18 | 3 | 15 | 0 | 0 | 0 | 0 | 15 |
| Diagnostic-Medical | 2 | 0 | 2 | 0 | 0 | 0 | 2 | 2 |
| Droit | 5 | 4 | 1 | 0 | 0 | 0 | 0 | 1 |
| Dynamics | 13 | 12 | 1 | 0 | 1 | 1 | 0 | 0 |
| Evaluation-Livraison | 1 | 0 | 1 | 0 | 0 | 1 | 0 | 0 |
| FallacyDetection | 5 | 2 | 3 | 0 | 0 | 1 | 1 | 1 |
| FineTuning | 11 | 0 | 11 | 11 | 0 | 0 | 4 | 8 |
| Fondations | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| Geographie | 6 | 1 | 5 | 0 | 0 | 5 | 4 | 0 |
| HumorDetection | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| ICT-Series | 117 | 90 | 27 | 10 | 1 | 3 | 1 | 20 |
| Image | 37 | 5 | 32 | 8 | 23 | 23 | 5 | 28 |
| Infer | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| Informatique | 118 | 90 | 28 | 4 | 1 | 7 | 15 | 18 |
| Lean | 29 | 15 | 14 | 1 | 5 | 2 | 8 | 9 |
| ML-Training-Pipeline | 18 | 11 | 7 | 0 | 0 | 0 | 1 | 7 |
| ML.Net | 15 | 11 | 4 | 1 | 0 | 0 | 2 | 3 |
| Mathematiques | 132 | 118 | 14 | 0 | 0 | 1 | 8 | 8 |
| Metajeux | 7 | 5 | 2 | 1 | 0 | 0 | 1 | 0 |
| MultiAgentRL | 4 | 3 | 1 | 0 | 0 | 0 | 0 | 1 |
| MyIA.AI.Notebooks/CaseStudies | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| MyIA.AI.Notebooks/GameTheory | 71 | 46 | 25 | 2 | 3 | 3 | 8 | 15 |
| MyIA.AI.Notebooks/IIT | 7 | 1 | 6 | 0 | 0 | 0 | 0 | 6 |
| MyIA.AI.Notebooks/NLP | 13 | 9 | 4 | 1 | 0 | 0 | 4 | 1 |
| MyIA.AI.Notebooks/Probas | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| MyIA.AI.Notebooks/Sudoku | 26 | 10 | 16 | 2 | 1 | 1 | 6 | 9 |
| NotionsInteractives | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| OrchestrationAgents | 14 | 10 | 4 | 0 | 1 | 1 | 0 | 3 |
| Part1-Foundations | 33 | 20 | 13 | 0 | 1 | 0 | 7 | 7 |
| Part2-CSP | 11 | 2 | 9 | 0 | 1 | 0 | 9 | 0 |
| Part3-Cas-pratiques | 33 | 7 | 26 | 0 | 0 | 0 | 22 | 7 |
| Part4-Metaheuristics | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| Part5-Frontieres | 13 | 3 | 10 | 0 | 0 | 0 | 10 | 0 |
| Physique | 85 | 61 | 24 | 13 | 0 | 0 | 8 | 8 |
| Planification-Oncologie | 2 | 0 | 2 | 2 | 0 | 0 | 2 | 2 |
| Planners | 16 | 3 | 13 | 1 | 2 | 4 | 4 | 10 |
| Plateformes-Conversationnelles | 28 | 8 | 20 | 0 | 19 | 17 | 2 | 17 |
| PostTraining | 27 | 4 | 23 | 20 | 1 | 1 | 10 | 13 |
| PyMC | 22 | 2 | 20 | 0 | 0 | 0 | 1 | 20 |
| Python | 77 | 17 | 60 | 15 | 4 | 4 | 42 | 31 |
| PythonDonnees | 6 | 4 | 2 | 0 | 0 | 0 | 0 | 2 |
| RAG-et-Memoire-Semantique | 14 | 0 | 14 | 4 | 1 | 5 | 3 | 14 |
| Reseau-Electrique-Intelligent | 2 | 1 | 1 | 0 | 0 | 0 | 1 | 0 |
| Security | 12 | 4 | 8 | 3 | 3 | 6 | 0 | 2 |
| SemanticKernel | 20 | 2 | 18 | 0 | 11 | 10 | 3 | 17 |
| SemanticWeb | 24 | 1 | 23 | 0 | 4 | 7 | 2 | 22 |
| SmartContracts | 32 | 9 | 23 | 0 | 3 | 17 | 20 | 18 |
| SocialChoice | 15 | 8 | 7 | 0 | 0 | 1 | 5 | 1 |
| SolveursSMT | 27 | 1 | 26 | 0 | 0 | 1 | 25 | 1 |
| SymPy | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 0 |
| Texte | 54 | 5 | 49 | 22 | 22 | 25 | 5 | 37 |
| Tweety | 20 | 0 | 20 | 0 | 0 | 2 | 19 | 16 |
| Vibe-Coding | 7 | 6 | 1 | 0 | 0 | 0 | 0 | 1 |
| Video | 23 | 3 | 20 | 16 | 11 | 14 | 6 | 19 |
| Vision | 17 | 0 | 17 | 15 | 1 | 2 | 6 | 10 |
| _research | 1 | 0 | 1 | 1 | 1 | 1 | 0 | 1 |
| docker-configurations/notebook-runner | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| kelly_lean | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| matching-cv | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| partner-course-quant-trading | 7 | 0 | 7 | 0 | 0 | 0 | 5 | 4 |
| projects | 114 | 5 | 109 | 10 | 0 | 3 | 66 | 55 |
| research | 27 | 5 | 22 | 4 | 0 | 0 | 4 | 18 |
| scripts/notebook_tools | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0 |

## Classes d'ecart de suffisance

Le bundle publie des fichiers et n'installe rien : un import n'est fourni que s'il
est dans la distribution, s'il est installe par le carnet, ou s'il vient d'un module
de la serie livre avec le carnet. Trois classes d'ecart separent alors le critere de
ce que le bundle livre -- chacune compte des **carnets**, un carnet compte une fois
par classe :

| Classe | Ce qu'elle dit | Carnets |
|---|---|---:|
| `dependance_locale` | un module de la serie a une dependance absente de la distribution | 18 |
| `hors_serie` | le carnet importe un module d'une autre serie, non livre par le bundle | 53 |
| `absent_distribution` | l'import est une roue pure que le carnet n'installe pas lui-meme | 197 |

Ces trois classes sont mesurees sur la population que le critere acceptait
**avant** l'alignement -- un carnet deja refuse pour un GPU ou une cle n'y
figure pas : son ecart de suffisance ne changeait rien a ce que le critere
disait. Le comptage avant/apres est donc sur la meme population :

| Mesure | Avant | Apres |
|---|---:|---:|
| Carnets eligibles | 1019 | 762 |

Le detail des dependances est dans le fichier `pyodide-refus.tsv` (colonne `suffisance`).

## Carnets eligibles

| Carnet | Serie | Noyau | Imports Pyodide | Roues pures |
|---|---|---|---|---|
| `MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-10-Job-et-observabilite-Python.ipynb` | 00-GenAI-Environment | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-8-Admission-et-charge-partagee-Python.ipynb` | 00-GenAI-Environment | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/3D/Gen3D-09-Photogrammetrie-MNT-Python.ipynb` | 3D | python3 | matplotlib==3.10.8, numpy==2.4.6, rasterio==1.5.0 | - |
| `MyIA.AI.Notebooks/GenAI/3D/Gen3D-10-SIG-3D-Tiles-Python.ipynb` | 3D | python3 | matplotlib==3.10.8, numpy==2.4.6, pillow==12.2.0 | - |
| `MyIA.AI.Notebooks/GenAI/3D/Gen3D-11-Qualifier-un-MNT-SIG-Python.ipynb` | 3D | python3 | numpy==2.4.6, rasterio==1.5.0 | - |
| `MyIA.AI.Notebooks/GenAI/3D/Gen3D-15-OneCurve-GS-Basse-Lumiere-Python.ipynb` | 3D | python3 | matplotlib==3.10.8, numpy==2.4.6, pillow==12.2.0 | - |
| `MyIA.AI.Notebooks/cross-series/AgentSystems/AgentSystems-01-Perception-Vers-Action-Python.ipynb` | AgentSystems | python3 | - | - |
| `MyIA.AI.Notebooks/cross-series/AgentSystems/AgentSystems-02-Perception-Active-Valeur-Information-Python.ipynb` | AgentSystems | python3 | - | - |
| `MyIA.AI.Notebooks/cross-series/AgentSystems/AgentSystems-02b-Perception-Active-Deux-Etapes-Python.ipynb` | AgentSystems | python3 | - | - |
| `MyIA.AI.Notebooks/cross-series/AgentSystems/AgentSystems-05-Reprise-Revision-Decision-Rejouee-Python.ipynb` | AgentSystems | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/ML/AgentsDonnees/Day1-Foundations/Labs/AgD-01-PythonForDataScience-Python.ipynb` | AgentsDonnees | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/AgentsDonnees/Day3-Data-Agents/Labs/Lab4-DataWrangling/AgD-04-DataWrangling-Python.ipynb` | AgentsDonnees | python3 | pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/Probas/Applications/Drake-01-Propagation-Incertitude-Python.ipynb` | Applications | python3 | numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/Probas/Applications/KLS-01-Concentration-Python.ipynb` | Applications | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/Probas/Applications/Marches/Marches-01-Retour-Polya-Watson-Python.ipynb` | Applications | python3 | mpmath==1.4.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Probas/Applications/Marches/Marches-02-TempsRetour-PremierRetour-Python.ipynb` | Applications | python3 | matplotlib==3.10.8, mpmath==1.4.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Probas/Applications/Percolation/Percolation-01-Supercritique-Python.ipynb` | Applications | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Probas/Applications/Percolation/Percolation-03-Critique-Python.ipynb` | Applications | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/Probas/Applications/Percolation/Percolation-03b-Critique-L128-L256-Python.ipynb` | Applications | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/Probas/Applications/Percolation/Percolation-03c-Critique-L512-Python.ipynb` | Applications | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/Probas/Applications/Percolation/Percolation-04-Sharpness-Python.ipynb` | Applications | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/Probas/Applications/Percolation/Percolation-05-Dimension-Fractale-Effondrement-Python.ipynb` | Applications | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/Probas/Applications/Quotients-01-Fibres-Recollement-Python.ipynb` | Applications | python3 | numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-04-Bandits-Manchots-Python.ipynb` | ApprentissageParRenforcement | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-04b-Bandits-Terrain-Collectif-Python.ipynb` | ApprentissageParRenforcement | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-07b-Sur-Generalisation-Climbing-Game-Python.ipynb` | ApprentissageParRenforcement | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-08-Dyna-Q-Planification-Python.ipynb` | ApprentissageParRenforcement | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-09-RL-Offline-Behavior-Cloning-Python.ipynb` | ApprentissageParRenforcement | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-10-Reward-Shaping-Curriculum-Python.ipynb` | ApprentissageParRenforcement | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-11-POMDP-Croyances-Python.ipynb` | ApprentissageParRenforcement | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-14-RL-Hierarchique-Options-Python.ipynb` | ApprentissageParRenforcement | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-16-Dream-RSI-Python.ipynb` | ApprentissageParRenforcement | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-17-Reward-Tampering-Python.ipynb` | ApprentissageParRenforcement | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-20-Capstone-PostTraining-Python.ipynb` | ApprentissageParRenforcement | python3 | - | - |
| `MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-00-Theorie-Information-Python.ipynb` | ApprentissageProfond | python3 | numpy==2.4.6, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-04d-Fourier-Features-Biais-Spectral-Python.ipynb` | ApprentissageProfond | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-05-Phenomenes-de-Generalisation-Python.ipynb` | ApprentissageProfond | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-06-Modeles-Generatifs-Python.ipynb` | ApprentissageProfond | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-08-Representations-Contrastives-Python.ipynb` | ApprentissageProfond | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageSymbolique/SL-01-LogicalLearning-Python.ipynb` | ApprentissageSymbolique | python3 | - | - |
| `MyIA.AI.Notebooks/ML/ApprentissageSymbolique/SL-02-KnowledgeBasedLearning-Python.ipynb` | ApprentissageSymbolique | python3 | - | - |
| `MyIA.AI.Notebooks/ML/ApprentissageSymbolique/SL-03-RelevanceLearning-Python.ipynb` | ApprentissageSymbolique | python3 | matplotlib==3.10.8, numpy==2.4.6, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageSymbolique/SL-10-ActiveAutomataLearning-Python.ipynb` | ApprentissageSymbolique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageSymbolique/SL-12b-SpectralLogicSynthesis-Python.ipynb` | ApprentissageSymbolique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageSymbolique/SL-12c-PavlovDLS-Reproduction-Python.ipynb` | ApprentissageSymbolique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ApprentissageSymbolique/SL-12c-PavlovDLS-Reproduction-output-Python.ipynb` | ApprentissageSymbolique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-01-Toulmin-Model-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-01b-Schemes-Walton-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-02b-Argumentum-Cards-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-03-Dung-AF-Semantics-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-03b-Value-Based-AF-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-03c-Ranking-Semantics-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-04-Dialogues-Protocolises-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-04b-Knowledge-Base-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-05c-Formal-Richness-Matrix-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-06-JTMS/Argumentation-06-JTMS-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-06-JTMS/Argumentation-06b-ATMS-Conflits-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-06-JTMS/Argumentation-06g-Evidences-Residuelles-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-07b-Communication-Channels-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-07c-Orchestration-Modes-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-08-ExecutionRestitutionSurete/Argumentation-09-Guardrails-AI-Shield-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-08-ExecutionRestitutionSurete/Argumentation-10-Privacy-Export-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-13-Gouvernance-Multi-Agents-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-Onto-02-CrossLinks-CSV-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Musique/Audio-04-22-SVS-Synthese-Chant-Python.ipynb` | Audio | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GenAI/Audio/06-Diffusion-SOTA/Audio-06-3-Diffusion-Comparison-A-vs-B-Python.ipynb` | Audio | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb` | Biologie | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-02-Epidemies-sur-Reseau-Python.ipynb` | Biologie | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-03-Mendel-Sturtevant-Cartes-Geniques-Python.ipynb` | Biologie | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-04-Croissance-Stochastique-Python.ipynb` | Biologie | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Evolution/Evolution-03-Avantage-Sexe-Python.ipynb` | Biologie | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Neurones/Neurones-02-Populations-et-Motifs-Python.ipynb` | Biologie | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Neurones/Neurones-03-Signaux-et-Complexite-Python.ipynb` | Biologie | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Neurones/Neurones-05-Cartes-et-Hasard-Spatial-Python.ipynb` | Biologie | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Structures/Structures-01-Liaisons-Hydrogene-Squelette-Proteique-Python.ipynb` | Biologie | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Structures/Structures-02-Repliement-Reseau-Energie-Isoperimetrie-Python.ipynb` | Biologie | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Structures/Structures-03-ARN-Circulaire-Repliement-Paires-Python.ipynb` | Biologie | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/Probas/Causalite/Causalite-00-Echelle-de-Pearl-Intro-Python.ipynb` | Causalite | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Probas/Causalite/Causalite-04c-Apprentissage-Causal-Anticausal-Python.ipynb` | Causalite | python3 | numpy==2.4.6, scikit-learn==1.8.0, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/Probas/Causalite/Causalite-04d-Paires-Et-Triplet-Python.ipynb` | Causalite | python3 | pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/Probas/Causalite/Causalite-06-Quasi-Experimentales-Python.ipynb` | Causalite | coursia-ml-training | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0, scipy==1.18.0, statsmodels==0.14.6 | - |
| `MyIA.AI.Notebooks/GameTheory/Coalitions/Coalitions-02-Assistance-Games-Python.ipynb` | Coalitions | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/Coalitions/Coalitions-04-Munkres-Affectation-Python.ipynb` | Coalitions | python3 | numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GameTheory/Coalitions/Coalitions-06-Topologie-Jeux-Simples-Python.ipynb` | Coalitions | python3 | sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/GameTheory/Coalitions/Coalitions-07-Core-LP-Nucleole-Python.ipynb` | Coalitions | coursia-ml-training | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-01-Workflow-ML-Python.ipynb` | DataScienceWithAgents | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-02-Descente-de-gradient-Python.ipynb` | DataScienceWithAgents | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-03-Regression-lineaire-logistique-Python.ipynb` | DataScienceWithAgents | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0, scipy==1.18.0, statsmodels==0.14.6 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-03b-Naive-Bayes-Generatif-Python.ipynb` | DataScienceWithAgents | python3 | matplotlib==3.10.8, numpy==2.4.6, scikit-learn==1.8.0, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-03c-Regression-Grande-Dimension-Python.ipynb` | DataScienceWithAgents | python3 | matplotlib==3.10.8, numpy==2.4.6, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-03d-Modele-Gaussien-LDA-QDA-Python.ipynb` | DataScienceWithAgents | python3 | matplotlib==3.10.8, numpy==2.4.6, scikit-learn==1.8.0, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-04-Arbres-Forets-Ensembles-Python.ipynb` | DataScienceWithAgents | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-04b-AdaBoost-From-Scratch-Python.ipynb` | DataScienceWithAgents | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-05-Biais-Variance-CV-ROC-Python.ipynb` | DataScienceWithAgents | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-05b-Calibration-Probabilites-Python.ipynb` | DataScienceWithAgents | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-05c-Equite-Sous-Groupes-Python.ipynb` | DataScienceWithAgents | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-07-Modeles-Non-Parametriques-Python.ipynb` | DataScienceWithAgents | python3 | matplotlib==3.10.8, numpy==2.4.6, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-07b-SMO-From-Scratch-Python.ipynb` | DataScienceWithAgents | python3 | matplotlib==3.10.8, numpy==2.4.6, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-07c-SVM-SOTA-Comparison-Python.ipynb` | DataScienceWithAgents | python3 | numpy==2.4.6, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-08-Theorie-PAC-Python.ipynb` | DataScienceWithAgents | python3 | matplotlib==3.10.8, numpy==2.4.6, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-08c-Borne-Temoin-Concentration-Python.ipynb` | DataScienceWithAgents | coursia-ml-training | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-11-Regularisation-Sparse-LASSO-Python.ipynb` | DataScienceWithAgents | python3 | numpy==2.4.6, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-11c-Lasso-SOTA-Comparison-Python.ipynb` | DataScienceWithAgents | python3 | numpy==2.4.6, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-13-Analyse-Erreurs-Python.ipynb` | DataScienceWithAgents | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/Probas/DecisionTheory/Actuariat/Actuariat-02-Freq-Sev-Hierarchique-Python.ipynb` | DecisionTheory | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Probas/DecisionTheory/DecPyMC/DecPyMC-07-Sequential-Python.ipynb` | DecisionTheory | arviz110 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Probas/DecisionTheory/DecPyMC/DecPyMC-08-Actuariat-Capstone-Python.ipynb` | DecisionTheory | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Droit/Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb` | Droit | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Droit/Droit-02-Contournements-Fiscaux-Regle-Trou-Plafond-Python.ipynb` | Droit | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Droit/Droit-04-Reouverture-Revision-Probatoire-Python.ipynb` | Droit | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Droit/Droit-05-Prescription-Extinctive-Compter-Des-Delais-Python.ipynb` | Droit | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-01-Jeux-Repetes-Folk-Theorem-Python.ipynb` | Dynamics | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-02-Jeux-Repetes-Lean-Python.ipynb` | Dynamics | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-03-Sympathie-vs-Engagement-Python.ipynb` | Dynamics | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-04-Open-Source-Game-Theory-Python.ipynb` | Dynamics | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-04c-Cooperation-Payorienne-Kripke-Python.ipynb` | Dynamics | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-05-Agents-Bornes-Python.ipynb` | Dynamics | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-06-Preuves-Bornees-Cout-du-Raisonnement-Python.ipynb` | Dynamics | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-07-Equilibres-par-Simulation-Python.ipynb` | Dynamics | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-08-Institutions-Transparentes-Python.ipynb` | Dynamics | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-09-Biens-Publics-N-Personnes-Python.ipynb` | Dynamics | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-09b-Marchandage-Deux-Populations-Python.ipynb` | Dynamics | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-11-MAD-20-Python.ipynb` | Dynamics | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-01-taxonomy-intro-Python.ipynb` | FallacyDetection | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-03-taxonomy-coverage-gap-Python.ipynb` | FallacyDetection | python3 | - | - |
| `MyIA.AI.Notebooks/Probas/Fondations/Probas-01-CLT-Theoreme-Central-Limite-Python.ipynb` | Fondations | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Probas/Fondations/Probas-02-MCMC-Echantillonnage-Metropolis-Python.ipynb` | Fondations | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Probas/Fondations/Probas-03-Coherence-Pari-Hollandais-Python.ipynb` | Fondations | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Geographie/SIG-01-Projections-Systemes-Reference-Python.ipynb` | Geographie | python3 | geopandas==1.1.3, matplotlib==3.10.8, pyproj==3.7.2 | - |
| `MyIA.AI.Notebooks/GenAI/HumorDetection/Humor-01-humor-intro-Python.ipynb` | HumorDetection | python3 | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-03-SelfSortingMorphogenesis-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-03b-RobustnessDelayedGratification-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-03c-ChimericArraysKinAggregation-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-04b-SortingToTPM-CausalEmergence-Python.ipynb` | ICT-Series | coursia-ml-training | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-04c-ScaleFreeSignatures-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-05-AttractorLandscapesEWS-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-05b-AgencyRegeneration-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-05c-AnalogCognitionWaves-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-06-CatastropheGrammar-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-06b-Dissociation-PhatSelfReference-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-06c-Turing1952-Thom-Morphogenese-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-07-CausalAgencyProfiles-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-08-DissociationSaillancePregnance-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-08-ValenceFieldsAndAnimats/ICT-08a-ValenceFieldsAndAnimats-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-08-ValenceFieldsAndAnimats/ICT-08b-LearnedValence-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-08-ValenceFieldsAndAnimats/ICT-08c-PregnanceAnimat-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-08-ValenceFieldsAndAnimats/ICT-08d-InhibitedActionAnimat-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-08-ValenceFieldsAndAnimats/ICT-08e-Value-of-Information-Animat-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-08-ValenceFieldsAndAnimats/ICT-08f-DissociationSaillancePregnance-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-09-AxelrodStrategicMorphodynamics-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-09b-DecroisementDynamiqueObservable-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-10-FreeEnergySurprise-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-10b-ActiveInferenceEFE-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-10c-DouleurComplexiteNonCapturee-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15-IntegratedComplexity-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15b-SensitivityCanonicity-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15c-MetaProxyObstruction-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15d-CechObstruction-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15e-Bridge2-RecoverabilityAgency-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15f-Bridge1bis-DecoupledFamily-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15g-EmpiricalHuangExploitation-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15h-Bridge1bis-AsymmetricFamily-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15i-Bridge1bis-2DLandscape-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15j-NerveDiscriminant-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15k-RecollementMacroCells-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15l-IndependanceGenerateur-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-Annexe-ProxyContextuality-Python.ipynb` | ICT-Series | python3 | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11b-BancRecollementLectures-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-12-MDLTwoPartCode-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-12b-ModeleLePlusSimple-MDL-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-13-EpsilonMachine-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-13d-MUHFibreTegmark-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-14-ArrowOfTimeReversibilization-Python.ipynb` | ICT-Series | pyphi-iit | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-14b-ReversibilityBudget-Python.ipynb` | ICT-Series | python3 | ipython==9.12.0, matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-14c-FlecheCompression-MDL-Python.ipynb` | ICT-Series | python3 | ipython==9.12.0, matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-14d-WolframClasses-ThermoSignature-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-15-EnjeuBattery-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-15b-EnjeuBattery-Raffinement-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-16-Capstone-Lentilles-Accord-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-21-Synthese-CrossSubstrat-Python.ipynb` | ICT-Series | pyphi-iit | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-26-SignalingConvention-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-27-SymbolInvention-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-28-CollectiveAdoption-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-29-ConceptInoculation-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-30-InhibitedInvention-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-30b-EspaceAtteignable-Python.ipynb` | ICT-Series | python3 | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-31-ContrasteTroisSubstrats-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-32-StratificationCausaleLife-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-33-SoupCollisions-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-35-HumorCausalProbe-Pilot-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-35b-HumorCausalPairs-SAE-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-35c-HumorDepthProfile-SAE-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-35d-HumorTypologyBreakdown-SAE-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-35e-HumorCompression-Python.ipynb` | ICT-Series | python3 | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Argumentation-BeliefTrajectories-Part2-SpecimensEtTemoins-Python.ipynb` | ICT-Series | python3 | ipython==9.12.0, matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Argumentation-BeliefTrajectories-Python.ipynb` | ICT-Series | python3 | ipython==9.12.0, matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Argumentation-QBFAcceptance-Python.ipynb` | ICT-Series | python3 | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Argumentation-TruthMaintenance-Python.ipynb` | ICT-Series | python3 | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Greffe4-VoteOnChain-Python.ipynb` | ICT-Series | python3 | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Greffe5-AttributionCausale-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-20-FeatureCatastrophes-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-21b-SAECalibration-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-21c-SAECatastrophes-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-22-LLMSubstrat-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-23-PersonaCatastrophe-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-24-WorkspaceIgnition-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-36b-RuzsaOnFactorGeometry-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-37-FLens-BeliefState-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-39-CompositionRegards-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-42-InoculationBifurcation-Pilot-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-42b-InoculationBifurcation-9B-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-42c-InoculationHysteresis-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-42d-InoculationMatchedPair-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-42e-InoculationNegativeWitness-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-42f-ReadingGrid-SignedArea-Sham-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-49-JLensFideliteCrossTaille-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-50-SondesJumeauConversationnel-Python.ipynb` | ICT-Series | python3 | numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-Dissociation-DehaeneF2-SelfReport-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-SAE-JLens-TeteATete-Python.ipynb` | ICT-Series | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GenAI/Image/02-Advanced/Image-02-5-Bonsai-Image-Ternary-Python.ipynb` | Image | python3 | ipython==9.12.0, matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0b-Demoscene-Intros-Procedurales-Python.ipynb` | Image | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0c-Low-Complexity-Art-Python.ipynb` | Image | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0d-Groupes-De-Frise-Python.ipynb` | Image | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0e-MDL-Mesure-Unique-Python.ipynb` | Image | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Probas/Infer/Infer-07b-TrueSkill-Formules-Fermees-Python.ipynb` | Infer | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/Automata-01-AutomatesFinis-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/Automata-02-ExpressionsRegulieres-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/Automata-03-AutomatesPile-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/Automata-04-MachinesDeTuring-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/Automata-05-TransducteursPonderes-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-06-Translateur-Life-Python.ipynb` | Informatique | python3-lean | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-08-Loi-II-Translateur-Life-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-09-Perplexite-Structurelle-Hashlife-Python.ipynb` | Informatique | python3 | pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-10-Fractran-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-11-Vie-dans-la-vie-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-13-Metamathematique-Empirique-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, networkx==3.6.1, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-01-StepCounting-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-02-P-NP-Reduction-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-02b-SAT-PhaseTransition-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-02c-XOR-SAT-Phase-Transition-Python.ipynb` | Informatique | coursia-py313 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03-HierarchieTemporelle-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03b-HartmanisStearns-HierarchieTemporelle-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03c-ComplexityZoo-Navigation-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03d-ETH-Refutation-Annoncee-Lean-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03e-Barrieres-Exposants-WordRAM-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03f-ReductionsTriangle-Lopsided-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03g-Trois-Barrieres-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03h-ExposantProduitMatriciel-NineQuarts-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03i-ExposantLogarithmique-Fourier-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03j-QIP-Deux-Messages-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03k-KhannaPuttermanSong-ArbreCouvrant-Part2-DecisionAlphaFiltre-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03k-KhannaPuttermanSong-ArbreCouvrant-Part3-SqueletteEtPreprint-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03k-KhannaPuttermanSong-ArbreCouvrantLineaireDeterministe-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03l-Unique-Games-Theoreme-sur-F2-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03m-Stoquastique-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03n-PrixEuclidiens-Tenseurs-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03p-TroisCorps-PSPACE-ReductionTQBF-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03q-Strassen-Dualite-Conique-Tripode-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-04-OnlineAlgorithms-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-04b-OnlineConjectures-Secretary-KServer-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-04c-KServer-WorkFunction-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-04d-Secretaire-Matroidal-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-05-CountingHarder-Permanent-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-05b-AaronsonArkhipov-PermanenteBosonSampling-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-05c-Permanente-Circuits-Arithmetiques-VP-VNP-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-06-Simuler-Circuit-Quantique-Classiquement-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-06c-ClassicalAtHeart-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-06d-AaronsonAmbainis-VariableInfluente-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-07-KolmogorovBornee-Sequences-Python.ipynb` | Informatique | coursia-ml-training | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-07b-LeTourDesGrandsNombres-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-07c-LeBilanMathocalypse-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-08d-IndependanceProuvee-BusyBeaver-Covering-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-08e-NF-MachinesCompteARebours-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-08f-Independance-Arithmetique-BusyBeaver-Lean-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-01-ShannonFano-Prefixe-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-02-HuffmanCanonique-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-03-LZ77-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-03b-LZMA-LZMA2-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-04-ANS-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-04b-CodecsSOTA-Pareto-Python.ipynb` | Informatique | python3 | brotli==1.2.0, lz4==4.4.5, matplotlib==3.10.8, numpy==2.4.6, zstandard==0.25.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-04c-CodageArithmetique-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-04d-BitsBack-ANS-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-05d-Structure-Programme-Predicteur-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-06-MDL-Kolmogorov-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-06c-Prior-Universel-Melange-Bayesien-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-06d-Predire-TroisSens-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-07-Triage-LLM-Operations-Reelles-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-09b-Entropie-Conditionnelle-Taux-Compression-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-10-Tait-PlusCourtProgramme-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-11-Hutter-Banc-Intelligence-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-12-AIXI-Induction-Solomonoff-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-13-Agent-Ecrit-Decodeur-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/InformationTheory-01-Entropie-Et-Information-Mutuelle-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/InformationTheory-01b-Cout-En-Bits-De-L-Anglais-Python.ipynb` | Informatique | python3 | zstandard==0.25.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/InformationTheory-03-Code-de-Hamming-Et-Decodage-Par-Syndrome-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/InformationTheory-04-Codes-Correcteurs-Modernes-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/InformationTheory-06-Debit-Distorsion-Et-Blahut-Arimoto-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/InformationTheory-07-Turbo-Codes-Et-Information-Extrinseque-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/InformationTheory-08-Theorie-De-L-Information-Des-Reseaux-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/InformationTheory-09-Securite-Au-Sens-De-L-Information-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/MIMO-01-Descente-Budget-Lean-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/MIMO-04-Capstone-Digestion-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-Python.ipynb` | Informatique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-02-Convolution-Et-Filtrage-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-03-Quantification-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-04-Le-Signal-Dans-Le-Canal-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-04b-Canal-Bruite-LLR-Turbo-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-05-Temps-Frequence-Spectrogramme-Ondelettes-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-06-Le-Signal-Multidimensionnel-Image-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-07-Liaisons-A-Trois-Substituts-Multivaries-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/VERIF-02-ERC20-Invariant-Lean-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/VERIF-05-Coherence-et-Temoin-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/VERIF-07-FairBot-Loeb-Lean-Python.ipynb` | Informatique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/VERIF-09-Compacite-Premier-Ordre-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/VERIF-10-Conjecture-De-Vaught-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-12-Sensitivity-Theorem-Lean-Python.ipynb` | Lean | python3-lean | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-14-Finiteness-Derivatives-Lean-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-15-Lean-Grothendieck-Visuel-Python.ipynb` | Lean | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-15b-Monodromie-Groupe-Fondamental-Lean-Python.ipynb` | Lean | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-19-Detection-MIMO-Index-Python.ipynb` | Lean | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-19d-Inference-Bayesian-Beta-Binomial-Python.ipynb` | Lean | python3 | numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-20-Capstone-Digestions-Tao-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-21-Capstone-MIMO-Python.ipynb` | Lean | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-28-Complex-Structure-S6-Python.ipynb` | Lean | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-29-Capstone-Langlands-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-37-Capstone-Serre100-Python.ipynb` | Lean | python3-lean | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-42-Poincare-Conjecture-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-45-Specification-Executable-Interpreteur-Certifie-Lean-Python.ipynb` | Lean | python3-lean | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-47-Ultrafiltres-Tao-Sheydvasser-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-48-MORPH-Compilateur-De-Proofs-Lean-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/QCPipeline-02-M16-HAR-Asymmetric-Semivariance-Python.ipynb` | ML-Training-Pipeline | python3 | numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/QCPipeline-03-What-DL-Can-Predict-Python.ipynb` | ML-Training-Pipeline | python3 | ipython==9.12.0, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/QCPipeline-07-L4-Decision-Transformer-Python.ipynb` | ML-Training-Pipeline | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/QCPipeline-08-XRP-DT-Foldwise-Research-Python.ipynb` | ML-Training-Pipeline | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/QCPipeline-10-HMM-Alpha-DM-Research-Python.ipynb` | ML-Training-Pipeline | python3 | numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/QCPipeline-11-M4-DLinear-Vol-Research-Python.ipynb` | ML-Training-Pipeline | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/QCPipeline-12-M5-HMM-Regime-Research-Python.ipynb` | ML-Training-Pipeline | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/QCPipeline-13-M9-TFT-Vol-Research-Python.ipynb` | ML-Training-Pipeline | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/QCPipeline-14-M11e-Ensemble-Research-Python.ipynb` | ML-Training-Pipeline | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/QCPipeline-15-M12-HAR-RV-J-Research-Python.ipynb` | ML-Training-Pipeline | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/QCPipeline-16-M15-LSTM-RV-Research-Python.ipynb` | ML-Training-Pipeline | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/ML/ML.Net/ML-01-Introduction-Python.ipynb` | ML.Net | python3 | matplotlib==3.10.8, numpy==2.4.6, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/ML.Net/ML-02-Data-Features-Python.ipynb` | ML.Net | python3 | numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/ML.Net/ML-03-Entrainement-AutoML-Python.ipynb` | ML.Net | python3 | matplotlib==3.10.8, numpy==2.4.6, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/ML.Net/ML-04b-ModelComparison-Validity-Python.ipynb` | ML.Net | python3 | numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/ML/ML.Net/ML-05-TimeSeries-Python.ipynb` | ML.Net | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, statsmodels==0.14.6 | - |
| `MyIA.AI.Notebooks/ML/ML.Net/ML-05b-Series-Temporelles-Classiques-Python.ipynb` | ML.Net | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, statsmodels==0.14.6 | - |
| `MyIA.AI.Notebooks/ML/ML.Net/ML-07-Recommendation-Python.ipynb` | ML.Net | python3 | numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/ML.Net/ML-07b-SemanticIDs-Recommandation-Python.ipynb` | ML.Net | python3 | numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/ML/ML.Net/ML-07c-Sona-Recommandeur-Generatif-Python.ipynb` | ML.Net | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/ML.Net/ML-08-Clustering-Python.ipynb` | ML.Net | python3 | matplotlib==3.10.8, numpy==2.4.6, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/ML.Net/ML-09-Anomaly-Detection-Python.ipynb` | ML.Net | python3 | matplotlib==3.10.8, numpy==2.4.6, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-02b-Entropie-Shannon-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-04-PFR-Primitives-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-05-KLS-Lean-Python.ipynb` | Mathematiques | python3 | ipython==9.12.0, matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-05b-KLS-Song-Zhang-O1-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-06-Sensibilite-2026-Lean-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-08-Ramsey-VdW-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-09-Tuilage-Aperiodique-Python.ipynb` | Mathematiques | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-10-Reflexion-Thurston-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-11-Synthese-Transverse-Digestions-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-12-Comptage-Matching-Lean-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-13-Smoothing-Local-Kakeya-Lean-Python.ipynb` | Mathematiques | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-14-Euler-Navier-Stokes-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-14b-Lire-Ecoulement-Python.ipynb` | Mathematiques | python3 | ipython==9.12.0, matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-14c-Certificats-Chaine-Euler-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-14d-Chronologie-Navier-Stokes-Python.ipynb` | Mathematiques | python3 | ipython==9.12.0, matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-15-Pisot-Substitution-Conjecture-Python.ipynb` | Mathematiques | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-18-PaperLib-Schwarz-Domain-Decomposition-Lean-Python.ipynb` | Mathematiques | python3-lean | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-19-Integrales-Complexes-Residus-Python.ipynb` | Mathematiques | python3 | mpmath==1.4.1, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-20-Novikov-Conjecture-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/Lean-19b-Borne-Chernoff-Python.ipynb` | Mathematiques | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/Lean-19c-Borne-Bernstein-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/GALOIS-00-Groupe-M23-Design-Witt-Python.ipynb` | Mathematiques | python3 | sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/GALOIS-01-Polynomes-Racines-Automorphismes-Python.ipynb` | Mathematiques | python3 | sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/GALOIS-02-Correspondance-Galois-Extensions-Intermediaires-Python.ipynb` | Mathematiques | python3 | sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/GeometrieDifferentielle/GEODIFF-01-Cohomologie-DeRham-Lean-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/GeometrieDifferentielle/GEODIFF-02-Lemme-De-Morse-Lean-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/GeometrieDifferentielle/GEODIFF-03-Bonnet-Myers-Lean-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-01-From-Figure-To-Equation-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, numpy==2.4.6, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-03-Wu-Method-Python.ipynb` | Mathematiques | python3 | sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-03b-Ritt-Decomposition-Python.ipynb` | Mathematiques | python3 | sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-04-DD-AR-Python.ipynb` | Mathematiques | python3 | sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-04b-IMO-AG-30-Python.ipynb` | Mathematiques | python3 | numpy==2.4.6, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-05-Pont-Formel-Python.ipynb` | Mathematiques | python3 | sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-05b-Largeur-Moyenne-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, numpy==2.4.6, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Lean-38-Capstone-Geometry-Lean-Python.ipynb` | Mathematiques | python3 | numpy==2.4.6, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/GROTH-05b-GelfandKirillov-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/GROTH-07-Capacity-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/GROTH-07b-Capacity-Relief-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/GROTH-08-Stacks-Enonce-Faux-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/GROTH-09-Sites-Topologies-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/GROTH-10-SheavesOnSpaces-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/GROTH-11-Metamathematique-Empirique-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/GROTH-12-CohomologieDesFaisceaux-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/GROTH-13-Injectifs-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/LANGLANDS-01-formes-modulaires-sl2z-hecke-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/LANGLANDS-02-monstrous-moonshine-invariant-j-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, mpmath==1.4.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/LANGLANDS-03-chaine-de-modularite-vers-fermat-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/LANGLANDS-04-umbral-moonshine-reseaux-niemeier-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/LANGLANDS-05-szpiro-pasten-2026-Python.ipynb` | Mathematiques | python3 | sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/LANGLANDS-07-chabauty-kim-iwasawa-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/LANGLANDS-08-bsd-rang-et-coefficient-directeur-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/LANGLANDS-09-bsd-complete-varietes-abeliennes-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/LANGLANDS-10-grh-courbe-tenseur-arithmetique-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Mathematiques-01-Residu-Fractionnaire-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, mpmath==1.4.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Mathematiques-02-Ramanujan-Series-Pi-Python.ipynb` | Mathematiques | python3 | mpmath==1.4.1 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-01-Conway-Proofs-Lean-Python.ipynb` | Mathematiques | python3-lean | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-03-Companion-Formel-Lean-Python.ipynb` | Mathematiques | python3 | pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-05-Dynamique-Tresses-Python.ipynb` | Mathematiques | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-06-Empilements-Cercles-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-07-Feuilletages-Godbillon-Vey-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-09-Geometries-Thurston-Orbifoldes-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, mpmath==1.4.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-10-Monoide-Somme-Connexe-Python.ipynb` | Mathematiques | python3 | sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Nombres/NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Python.ipynb` | Mathematiques | python3 | sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Nombres/NOMBRES-02-Approximation-Diophantienne-Liouville-Roth-Ridout-Python.ipynb` | Mathematiques | python3 | sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/01-zeta-1859.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, mpmath==1.4.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/02-formule-explicite.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, mpmath==1.4.1 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/03-series-rearrangement.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/04-integrale-riemann.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/05-sphere-mobius.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/06-surface-riemann.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/07-geometrie-riemannienne.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/08-riemann-mapping.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/09-riemann-lebesgue-fourier.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/10-ondes-riemann.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/11-riemann-roch.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/12-zeros-simples-ligne-critique.ipynb` | Mathematiques | python3 | mpmath==1.4.1 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/12b-grh-ce-quon-peut-calculer.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/12c-grh-polynomes-de-jensen.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/13-bernoulli-zeta-negatifs-todd.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, mpmath==1.4.1 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/15-espace-tangent-par-les-courbes.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/16-ce-que-lean-enonce-vraiment.ipynb` | Mathematiques | python3 | mpmath==1.4.1 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/17-l-autre-hypothese-de-riemann.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/18-deux-annonces-familles-383-384.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/19-baez-post-millennium-1.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-01-corps-finis-borne-hasse-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-01b-chevalley-warning-divisibilite-solutions-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-02-valeurs-zeta-multiples-finies-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-03-cohomologie-cech-espaces-finis-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-04-lemme-yoneda-categories-finies-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-05-table-de-caracteres-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-06-bulles-minkowski-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-07-zeros-fonctions-l-gaps-gue-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-09-congruences-tau-lacunarite-delta-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-10-empilements-borne-lp-cohn-elkies-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-11-corps-quadratiques-reciprocite-quadratique-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-12-formes-quadratiques-binaires-nombre-classes-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-13-jacobi-kronecker-reciprocite-II-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-14-formes-quadratiques-composition-gauss-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-15-quatre-carres-lagrange-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-16-fonctions-l-dirichlet-progression-premiers-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-17-chebotarev-frobenius-types-cycles-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-18-discriminant-ramification-critere-dedekind-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-19-arbres-ping-pong-sl2-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-20-sylow-p-sous-groupes-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-20b-groupes-abeliens-finis-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-20c-cohomologie-groupe-calculee-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-21-operateurs-hecke-formes-modulaires-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-22-vecteurs-witt-frobenius-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-23-e8-viazovska-Python.ipynb` | Mathematiques | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-24-hasse-minkowski-principe-local-global-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-25-groupe-galois-calcule-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-26-trois-carres-legendre-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-27-pell-fermat-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-28-inversion-mobius-phi-euler-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-29-reciprocite-quadratique-legendre-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-30-fonction-partition-nombres-pentagonaux-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-30b-identites-rogers-ramanujan-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-31-squelette-soule-sl3-Python.ipynb` | Mathematiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-01-Open-Games-Lentilles-Python.ipynb` | Metajeux | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-02-Casser-la-Composition-Python.ipynb` | Metajeux | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-04-Chemin-Minimal-Robinson-Goforth-Python.ipynb` | Metajeux | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-05-Temoins-Impossibilite-Python.ipynb` | Metajeux | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-06-Chemin-Minimal-3x2-Ordinal-Python.ipynb` | Metajeux | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/MultiAgentRL/MultiAgentRL-01-Asymmetric-Information-Python.ipynb` | MultiAgentRL | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/GameTheory/MultiAgentRL/MultiAgentRL-04-Bayesian-Persuasion-Python.ipynb` | MultiAgentRL | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GameTheory/MultiAgentRL/MultiAgentRL-05-Market-to-Balance-Sheet-Python.ipynb` | MultiAgentRL | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/CaseStudies/CaseStudy-05-Boucle-Revisable-Python.ipynb` | MyIA.AI.Notebooks/CaseStudies | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-02c-Travelers-Dilemma-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-02d-Epistemique-Connaissance-Commune-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | ipython==9.12.0, matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-02e-IESDS-Rationalisation-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-03-Topology2x2-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-03b-Chambres-Murs-Chemins-Lean-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-03c-Capstone-Metajeux-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-03d-Deux-Especes-de-Fleches-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-03e-Meta-Actions-Tarifees-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-04c-NashExistence-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-04d-Marchandage-Asymetrique-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-04g-Supermodularite-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-04h-Routing-PriceOfAnarchy-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-04k-Equilibre-Correle-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-04l-Complexite-PPAD-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-05c-KKT-Dualite-Lagrangienne-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-06i-Ensembles-Limites-Poincare-Bendixson-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-06l-Capstone-Dynamics-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-08-CombinatorialGames-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-08c-CombinatorialGames-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-09b-Commitment-Stackelberg-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-10-ForwardInduction-SPE-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-11c-Global-Games-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-11d-Raffinements-Sequentiels-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-11e-Global-Games-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-11f-Jeux-Globaux-Selection-Equilibre-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-11g-Microstructure-Ordres-Informes-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-12-ReputationGames-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-13b-Safe-Subgame-Solving-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | coursia-ml-training | ipython==9.12.0, matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-13g-Ataraxos-Organe-Natif-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-13h-Ataraxos-DynamicDamping-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-14-DifferentialGames-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-14b-Jeux-Repetes-Tournoi-Axelrod-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-14c-Jeux-Spatiaux-Cooperation-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-15-CooperativeGames-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-15d-Shapley-Groupes-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-15f-CoalitionGauche2024-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-15g-Capstone-Coalitions-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | networkx==3.6.1, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-16-MechanismDesign-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-16b-Automated-Mechanism-Design-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-16c-Extraction-de-Revenu-DSIC-IR-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-16h-Cooperation-LLM-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-16j-Screening-Loyer-Information-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-16k-Theorie-des-Encheres-Myerson-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-16l-Capstone-Choix-Social-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-22-Jeux-Stochastiques-Shapley-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-23-Loopholes-Fiscaux-Lean-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/IIT/IIT-05-Lentilles-et-Dissociations-Python.ipynb` | MyIA.AI.Notebooks/IIT | pyphi | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/NLP/NLP-02-NGrammes_Modeles_De_Langue-Python.ipynb` | MyIA.AI.Notebooks/NLP | coursia-ml-training | matplotlib==3.10.8, nltk==3.9.4 | - |
| `MyIA.AI.Notebooks/NLP/NLP-04-PCFG_CYK_Parsing-Python.ipynb` | MyIA.AI.Notebooks/NLP | coursia-ml-training | matplotlib==3.10.8, nltk==3.9.4, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/NLP/NLP-06-Recherche-Information-TFIDF-BM25-Python.ipynb` | MyIA.AI.Notebooks/NLP | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/NLP/NLP-07-Vecteurs-de-Mots-Coocc-PPMI-SVD-Python.ipynb` | MyIA.AI.Notebooks/NLP | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/NLP/NLP-08-Word2Vec-CBOW-SkipGram-Python.ipynb` | MyIA.AI.Notebooks/NLP | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/NLP/NLP-09-FastText-Subword-Vectors-Python.ipynb` | MyIA.AI.Notebooks/NLP | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/NLP/NLP-10-Classement-Texte-NaiveBayes-FromScratch-Python.ipynb` | MyIA.AI.Notebooks/NLP | python3 | scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/NLP/NLP-11-Classement-Texte-RegressionLogistique-FromScratch-Python.ipynb` | MyIA.AI.Notebooks/NLP | python3 | numpy==2.4.6, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/NLP/NLP-12-Sens-Lexicaux-WordNet-Similarite-Python.ipynb` | MyIA.AI.Notebooks/NLP | python3 | nltk==3.9.4, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Sudoku/Sudoku-01-Backtracking-Python.ipynb` | MyIA.AI.Notebooks/Sudoku | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Sudoku/Sudoku-02-DancingLinks-Python.ipynb` | MyIA.AI.Notebooks/Sudoku | python3 | - | - |
| `MyIA.AI.Notebooks/Sudoku/Sudoku-06-AIMA-CSP-Python.ipynb` | MyIA.AI.Notebooks/Sudoku | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Sudoku/Sudoku-07-Norvig-Python.ipynb` | MyIA.AI.Notebooks/Sudoku | python3 | - | - |
| `MyIA.AI.Notebooks/Sudoku/Sudoku-08-HumanStrategies-Python.ipynb` | MyIA.AI.Notebooks/Sudoku | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Sudoku/Sudoku-09-GraphColoring-Python.ipynb` | MyIA.AI.Notebooks/Sudoku | python3 | networkx==3.6.1 | - |
| `MyIA.AI.Notebooks/Sudoku/Sudoku-14-BDD-Python.ipynb` | MyIA.AI.Notebooks/Sudoku | python3 | - | - |
| `MyIA.AI.Notebooks/Sudoku/Sudoku-18b-Statistical-Comparison-Python.ipynb` | MyIA.AI.Notebooks/Sudoku | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/Sudoku/Sudoku-24-AlexNot-BudgetComparison-Python.ipynb` | MyIA.AI.Notebooks/Sudoku | python3 | - | - |
| `MyIA.AI.Notebooks/Sudoku/Sudoku-25-AlexNot-EqualOracleBudget-Python.ipynb` | MyIA.AI.Notebooks/Sudoku | python3 | - | - |
| `MyIA.AI.Notebooks/ML/OrchestrationAgents/Day4-Foundations/OA-08-ADK-Introduction-Python.ipynb` | OrchestrationAgents | python3 | - | - |
| `MyIA.AI.Notebooks/ML/OrchestrationAgents/Day5-DS-Star/OA-10-File-Analyzer-Python.ipynb` | OrchestrationAgents | python3 | numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/ML/OrchestrationAgents/Day5-DS-Star/OA-11-Planner-Coder-Loop-Python.ipynb` | OrchestrationAgents | python3 | numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/ML/OrchestrationAgents/Day5-DS-Star/OA-12-DS-Star-Workshop-Python.ipynb` | OrchestrationAgents | python3 | numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/ML/OrchestrationAgents/Day5-DS-Star/OA-12b-Sequential-Orchestration-Python.ipynb` | OrchestrationAgents | python3 | - | - |
| `MyIA.AI.Notebooks/ML/OrchestrationAgents/Day5-DS-Star/OA-12c-Agent-Handoff-Python.ipynb` | OrchestrationAgents | python3 | - | - |
| `MyIA.AI.Notebooks/ML/OrchestrationAgents/Day5-DS-Star/OA-12e-Session-Persistence-Python.ipynb` | OrchestrationAgents | python3 | - | - |
| `MyIA.AI.Notebooks/ML/OrchestrationAgents/Day6-MLE-Star/OA-14-Ablation-Refinement-Python.ipynb` | OrchestrationAgents | python3 | numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/ML/OrchestrationAgents/Day6-MLE-Star/OA-15-Kaggle-Challenge-Python.ipynb` | OrchestrationAgents | python3 | numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0, xgboost==2.1.4 | - |
| `MyIA.AI.Notebooks/ML/OrchestrationAgents/Day7-Production/OA-17-Final-Project-Python.ipynb` | OrchestrationAgents | python3 | numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch/Search-03b-PatternDatabases-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch/Search-03c-LimitedDiscrepancySearch-Python.ipynb` | Part1-Foundations | python3 | - | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch/Search-03d-WeightedAstar-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch/Search-03f-Reparer-Localement-Sous-Garantie-Python.ipynb` | Part1-Foundations | python3 | - | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch/Search-03g-Amortir-La-Planification-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-01-StateSpace-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-02-Uninformed-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-02b-NetworkX-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-02d-RRT-Recherche-Continue-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-03-Informed-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-04-LocalSearch-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-05-GeneticAlgorithms-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-06-AdversarialSearch-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-08-DancingLinks-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-09d-BeckFiala-Lean-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-11d-Descente-Sous-Budget-Python.ipynb` | Part1-Foundations | python3 | - | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-12-BranchAndBound-Borne-LP-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-12a-Composer-Regards-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-13-AutomaticGroups-WordProblem-Python.ipynb` | Part1-Foundations | python3 | - | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-13a-Traverser-Murs-Certifies-Python.ipynb` | Part1-Foundations | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Search/Part2-CSP/CSP-08b-Spatial-RCC8-Python.ipynb` | Part2-CSP | python3 | - | - |
| `MyIA.AI.Notebooks/Search/Part2-CSP/CSP-09-Distributed-Python.ipynb` | Part2-CSP | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-07-Wordle-Python.ipynb` | Part3-Cas-pratiques | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-12-ConnectFour-Python.ipynb` | Part3-Cas-pratiques | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-14-ConnectFour-Adversarial-Python.ipynb` | Part3-Cas-pratiques | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-22-AlgorithmSelection-Python.ipynb` | Part3-Cas-pratiques | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-25-RushHour-Admissible-Astar-Python.ipynb` | Part3-Cas-pratiques | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-25b-Base-Motifs-RushHour-Python.ipynb` | Part3-Cas-pratiques | python3 | - | - |
| `MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-26-15Puzzle-Admissible-Astar-Python.ipynb` | Part3-Cas-pratiques | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Search/Part4-Metaheuristics/MGS-17b-Empirical-Algorithm-Selection-Python.ipynb` | Part4-Metaheuristics | python3 | numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/Search/Part4-Metaheuristics/MGS-20-Langage-de-Composition-Python.ipynb` | Part4-Metaheuristics | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/Search/Part5-Frontieres/Frontieres-06-LearningToBranch-Generalization-Audit-Python.ipynb` | Part5-Frontieres | python3 | numpy==2.4.6, pandas==3.0.2, scikit-learn==1.8.0 | - |
| `MyIA.AI.Notebooks/Search/Part5-Frontieres/Frontieres-11-Abstraction-Dette-ShortestPath-Python.ipynb` | Part5-Frontieres | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/Search/Part5-Frontieres/Frontieres-12-WordProblem-Automata-Python.ipynb` | Part5-Frontieres | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-01-Axiome-Intrication-Constante-Structure-Fine-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-02-Born-Unitarite-Incertitude-Python.ipynb` | Physique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-02b-Regle-Born-Coherence-Croyances-Ami-Wigner-Python.ipynb` | Physique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-03-Mesure-Lavage-POVM-Python.ipynb` | Physique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-04-Indiscernabilite-Spin-Statistique-Python.ipynb` | Physique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-05-Energie-Hamiltonien-Premiere-Puissance-Python.ipynb` | Physique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-06-Integrale-Chemin-Somme-Finie-Enregistrements-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-07-Fonction-Wigner-Signe-N-Corps-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-08-Corollaires-Quantique-Racines-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-09-Coordonnee-Ordre-Chaine-Serie-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-10-Groupe-Rotations-Automorphismes-Directions-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-11-Groupe-Lorentz-Signature-Un-Contre-Trois-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-12-Boosts-Et-L-Unite-Une-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-13-Spin-Helicite-Groupe-Spin-C-Python.ipynb` | Physique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-14-P-C-T-Et-CPT-Python.ipynb` | Physique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-15-Theoreme-D-Ordre-Python.ipynb` | Physique | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-16-Invariance-Jauge-Groupe-Face-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Constructeur/Constructeur-01-Lois-Comme-Taches-Python.ipynb` | Physique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Constructeur/Constructeur-02-Composition-De-Taches-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Constructeur/Constructeur-03-Effacement-Bit-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Constructeur/Constructeur-04-Copie-Distinguabilite-Python.ipynb` | Physique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Constructeur/Constructeur-05-Exclusion-Etats-PBR-Python.ipynb` | Physique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/Echelles-01-Echelle-Longueurs-Planck-Univers-Observable-Python.ipynb` | Physique | python3 | ipython==9.12.0, matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/Echelles-02-Echelles-Temps-Physique-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/Echelles-03-Masses-Energies-Proton-Astrophysiques-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/Echelles-04-Unites-Naturelles-Constantes-Fondamentales-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/Echelles-05-Nombres-Sans-Dimension-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/Echelles-06-Analyse-Dimensionnelle-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/Echelles-07-Lois-Echelle-Exposants-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/Echelles-08-Temperature-Echelles-Thermiques-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/Echelles-09-Horizons-Cosmologiques-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/Echelles-10-Flot-Renormalisation-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/InfoQuant-01-Intrication-Werner-PPT-Distillation-Python.ipynb` | Physique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/InfoQuant-02-Trois-Copies-Werner-Distillabilite-Python.ipynb` | Physique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/InfoQuant-03-Spectre-Asymptotique-Tenseurs-Intrication-Python.ipynb` | Physique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/InfoQuant-04-Theoreme-Hudson-Spherique-Noyau-Auto-Dual-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/InfoQuant-05-Intrication-Liee-Bases-Produit-Inextensibles-Python.ipynb` | Physique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/InfoQuant-06-Objet-Trouve-Quantique-Python.ipynb` | Physique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/InfoQuant-07b-CHSH-Trois-Plafonds-Python.ipynb` | Physique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/InfoQuant-07c-Causalite-Informationnelle-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/InfoQuant-08-Descompositions-Sans-Biais-Python.ipynb` | Physique | python3 | numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/Lean-13i-JeuxNonLocaux-I3322-Lean-Python.ipynb` | Physique | python3-lean | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Integrales/Integrales-01-Triangle-Scalaire-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, mpmath==1.4.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Integrales/Integrales-02-Sunrise-Masses-Egales-Python.ipynb` | Physique | python3 | mpmath==1.4.1 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Integrales/Integrales-03-Bulle-Premiere-Divergence-Python.ipynb` | Physique | python3 | mpmath==1.4.1, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Integrales/Integrales-04-Sunrise-Courbe-Elliptique-Python.ipynb` | Physique | python3 | mpmath==1.4.1 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Jauge/Jauge-01-Theoreme-Noether-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Jauge/Jauge-02-Invariance-Jauge-U1-SU2-Python.ipynb` | Physique | python3 | numpy==2.4.6, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Jauge/Jauge-03-Action-Wilson-Confinement-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, mpmath==1.4.1, numpy==2.4.6, pandas==3.0.2, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Jauge/Jauge-03b-Transition-U1-Compact-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Jauge/Jauge-04b-Cone-Nul-Quantification-Algebrique-Gravite-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Jauge/Jauge-05-Twisteurs-Euclidiens-Modele-Standard-Python.ipynb` | Physique | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Numerique/Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Numerique/Numerique-02-Maxwell-Relativiste-Volumes-Finis-C-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/PhysiqueML-01-Solveurs-Numeriques-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/PhysiqueML-02-POD-DMD-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/PhysiqueML-03-SINDy-Python.ipynb` | Physique | python3 | numpy==2.4.6, pandas==3.0.2, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/PhysiqueML-09-Processus-Gaussiens-Optimisation-Bayesienne-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/PhysiqueML-17-Symbolic-Regression-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/PhysiqueML-19-FFT-Vibrations-Python.ipynb` | Physique | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/SymbolicAI/Planners/01-Foundation/Planners-03-State-Space-Python.ipynb` | Planners | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SymbolicAI/Planners/02-Classical/Planners-05c-Differentiel-Atteignabilite-Python.ipynb` | Planners | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Planners/04-NeuroSymbolic/Planners-11-Unified-Planning-Python.ipynb` | Planners | python3 | - | unified_planning |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-2-Forms/AIEngine-03b-Auditer-un-formulaire-conditionnel-Python.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/01-decouverte/OWUI-01-Decouverte-QA-Python.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/02-navigation-authentification/OWUI-02-Navigation-Auth-QA-Python.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/03-chat-streaming/OWUI-03-Chat-Streaming-QA-Python.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/04-rag-tools-avances/OWUI-04-RAG-Tools-QA-Python.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/05-multi-tenant-ci/OWUI-05-Multi-Tenant-CI-QA-Python.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/06-nouveautes-v0.10/OWUI-06-Nouveautes-v0.10-QA-Python.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/OWUI-00-Parcours-QA-Python.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/PostTraining/PT-01-intro_post_training-Python.ipynb` | PostTraining | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/GenAI/PostTraining/PT-06-eval_comparative-Python.ipynb` | PostTraining | coursia-ml-training | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/GenAI/PostTraining/PT-18-laya_ablation_distillation-Python.ipynb` | PostTraining | python3 | numpy==2.4.6, pandas==3.0.2, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GenAI/PostTraining/PT-19-stratification_inter_tailles-Python.ipynb` | PostTraining | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/Probas/PyMC/PyMC-07b-TrueSkill-Formules-Fermees-Python.ipynb` | PyMC | python3 | scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/Probas/PyMC/PyMC-16b-Modeles-Bayesiens-Dynamiques-Python.ipynb` | PyMC | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-06b-Derivatives-Valuation-From-Scratch-Python.ipynb` | Python | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-08b-Hedging-All-Weather-Python.ipynb` | Python | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-12b-Backtest-Validity-Python.ipynb` | Python | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-14c-Ecologie-Marche-Python.ipynb` | Python | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-29-Derivatives-Valuation-Python.ipynb` | Python | python3 | numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-35-RL-Portfolio-Construction-Python.ipynb` | Python | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-03b-RiskParity-Composite-Python.ipynb` | Python | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-04-MeanReversion-Python.ipynb` | Python | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-06-PCA-StatArb-Python.ipynb` | Python | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-07-TemporalCNN-Python.ipynb` | Python | python3 | numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-08-ValueFactor-ZScore-Python.ipynb` | Python | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-09-OptionWheel-Python.ipynb` | Python | python3 | - | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-11-RegimeSwitching-Python.ipynb` | Python | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-12-SectorRotation-Momentum-Python.ipynb` | Python | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-13-VolTargeting-Python.ipynb` | Python | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-14-DualMomentum-Python.ipynb` | Python | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Outils-01-Dataset-Workflow-Python.ipynb` | Python | python3 | matplotlib==3.10.8, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/ML/PythonDonnees/PyDS-01-Python_pour_la_Data_Science-Python.ipynb` | PythonDonnees | python3 | - | - |
| `MyIA.AI.Notebooks/ML/PythonDonnees/PyDS-02-Manipulation_de_Donnees_avec_NumPy-Python.ipynb` | PythonDonnees | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/ML/PythonDonnees/PyDS-03-Analyse_de_Donnees_avec_Pandas-Python.ipynb` | PythonDonnees | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/ML/PythonDonnees/PyDS-05-Exploration_Nettoyage_Donnees_Reelles-Python.ipynb` | PythonDonnees | python3 | pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/CaseStudies/Reseau-Electrique-Intelligent/student/CaseStudy-04-Reseau-Electrique-Intelligent-Python.ipynb` | Reseau-Electrique-Intelligent | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GenAI/Security/Oversight/Security-02-Oversight-Scaling-Laws-Analytics-Python.ipynb` | Security | python3 | numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GenAI/Security/Oversight/Security-03-Oversight-Scaling-Laws-Statistics-Python.ipynb` | Security | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GenAI/Security/Oversight/Security-04-Oversight-Scaling-Laws-Wargames-Python.ipynb` | Security | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GenAI/Security/Oversight/Security-05-Backdoor-Code-From-Scratch-Python.ipynb` | Security | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-90-Notebook-Template-Python.ipynb` | SemanticKernel | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-91-Workbook-Template-Python.ipynb` | SemanticKernel | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-16-ProofCarryingOntologies-Python.ipynb` | SemanticWeb | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/00-Foundations/SC-00-Cypherpunk-Origins-Python.ipynb` | SmartContracts | python3 | pycryptodome==3.23.0 | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/00-Foundations/SC-01-Setup-Foundry-Python.ipynb` | SmartContracts | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/02-Solidity-Advanced/SC-07b-ERC20-Invariant-Verification-Python.ipynb` | SmartContracts | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/02-Solidity-Advanced/SC-08b-MEV-LP-Python.ipynb` | SmartContracts | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/03-Foundry-Testing/SC-12-Foundry-Testing-Python.ipynb` | SmartContracts | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/03-Foundry-Testing/SC-13-Fuzz-Invariants-Python.ipynb` | SmartContracts | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/04-Privacy-Cryptography/SC-15-Zero-Knowledge-Proofs-Python.ipynb` | SmartContracts | python3 | pycryptodome==3.23.0 | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/05-Alternative-Chains/SC-22-Solana-Anchor-Python.ipynb` | SmartContracts | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/06-Real-World/SC-23-Cross-Chain-Python.ipynb` | SmartContracts | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-01c-Paradoxe-NonParticipation-NoShow-Python.ipynb` | SocialChoice | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-02-Stable-Marriage-Gale-Shapley-Python.ipynb` | SocialChoice | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-03-Voting-Methods-Python.ipynb` | SocialChoice | python3 | matplotlib==3.10.8, networkx==3.6.1, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-05-Gibbard-Satterthwaite-Python.ipynb` | SocialChoice | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-06-Mobius-Aggregation-Pouvoir-Manipulation-Python.ipynb` | SocialChoice | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-07-Committees-Core-Python.ipynb` | SocialChoice | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0 | - |
| `MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-12-Repartition-Des-Sieges-Europeennes-2024-Python.ipynb` | SocialChoice | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-14-Manipulation-Appariement-Stable-Python.ipynb` | SocialChoice | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Resharp/Resharp-01-Introduction-Python.ipynb` | SolveursSMT | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SymPy/SymPy-01-Expressions-Symboles-Python.ipynb` | SymPy | python3 | mpmath==1.4.1, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SymbolicAI/SymPy/SymPy-02-Simplification-Reecriture-Python.ipynb` | SymPy | python3 | numpy==2.4.6, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SymbolicAI/SymPy/SymPy-03-Resolution-Python.ipynb` | SymPy | python3 | mpmath==1.4.1, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SymbolicAI/SymPy/SymPy-04-Calcul-Differentiel-Integral-Python.ipynb` | SymPy | python3 | mpmath==1.4.1, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SymbolicAI/SymPy/SymPy-05-Equation-Differentielle-Lineaire-Python.ipynb` | SymPy | python3 | matplotlib==3.10.8, numpy==2.4.6, scipy==1.18.0, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SymbolicAI/SymPy/SymPy-06-Algebre-Lineaire-Exacte-Python.ipynb` | SymPy | python3 | sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SymbolicAI/SymPy/SymPy-07-Passage-Au-Numerique-Lambdify-Python.ipynb` | SymPy | python3 | numpy==2.4.6, scipy==1.18.0, sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/SymbolicAI/SymPy/SymPy-08-Dialogue-Avec-Lean-Python.ipynb` | SymPy | python3 | sympy==1.14.0 | - |
| `MyIA.AI.Notebooks/GenAI/Texte/Texte-10g-Speculative_Decoding-Python.ipynb` | Texte | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GenAI/Texte/Texte-10h-Roofline_Memory_Bandwidth-Python.ipynb` | Texte | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GenAI/Texte/Texte-13c-Agent_Gouvernance-Python.ipynb` | Texte | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GenAI/Texte/Texte-14b-Paginated_Memory-Python.ipynb` | Texte | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Texte/TransformerVariants/TV-06-WhiteMatter-Python.ipynb` | Texte | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks/Vibe-01-Claude-CLI-Bases-Python.ipynb` | Vibe-Coding | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks/Vibe-02-Claude-CLI-Sessions-Python.ipynb` | Vibe-Coding | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks/Vibe-03-Claude-CLI-References-Python.ipynb` | Vibe-Coding | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb` | Vibe-Coding | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb` | Vibe-Coding | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claudish/notebooks/Vibe-02-mesurer-le-trafic-claudish.ipynb` | Vibe-Coding | python3 | matplotlib==3.10.8 | - |
| `MyIA.AI.Notebooks/GenAI/Video/01-Foundation/Video-01-1b-Video-Slideshow-Bonus-Python.ipynb` | Video | python3 | imageio==2.37.3, matplotlib==3.10.8, numpy==2.4.6, pillow==12.2.0 | - |
| `MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-6-Video-Architecture-Licensing-Python.ipynb` | Video | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-8-Modele-du-Monde-GLP-Python.ipynb` | Video | python3 | - | - |
| `docker-configurations/notebook-runner/witness/witness-global-313.ipynb` | docker-configurations/notebook-runner | global-3.13 | - | - |
| `docker-configurations/notebook-runner/witness/witness-python3.ipynb` | docker-configurations/notebook-runner | python3 | geopandas==1.1.3, numpy==2.4.6, pandas==3.0.2, pyarrow==22.0.0, pyproj==3.7.2, shapely==2.1.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/kelly_lean/Kelly-00-Companion-Python.ipynb` | kelly_lean | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/QuantConnect/kelly_lean/Kelly-01-Companion-Fractional-Python.ipynb` | kelly_lean | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/QuantConnect/kelly_lean/Kelly-02-Companion-Optimist-Bias-Python.ipynb` | kelly_lean | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/QuantConnect/kelly_lean/Kelly-03-Companion-Multi-Issue-Python.ipynb` | kelly_lean | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/QuantConnect/kelly_lean/Kelly-04-Companion-Cotes-Dynamiques-Python.ipynb` | kelly_lean | python3 | matplotlib==3.10.8, numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/cross-series/matching-cv/Matching-CV-01-Equite-Sous-Groupes-Python.ipynb` | matching-cv | python3 | pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Congress-Trades-Copy/research.ipynb` | projects | python3 | - | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Framework_Composite_TrendWeather/quantbook.ipynb` | projects | python3 | numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Research-Executor/research.ipynb` | projects | python3 | - | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Research-Executor/runner.ipynb` | projects | python3 | - | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/_docs/QCProjet-01-QC-Top4-OOS-Extension-Python.ipynb` | projects | python3 | pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/research/QCResearch-01-Intraday-Volume-Periodicity-Python.ipynb` | research | python3 | numpy==2.4.6 | - |
| `MyIA.AI.Notebooks/QuantConnect/research/QCResearch-06-Idio-Vol-Anomaly-Python.ipynb` | research | python3 | numpy==2.4.6, pandas==3.0.2, statsmodels==0.14.6 | - |
| `MyIA.AI.Notebooks/QuantConnect/research/QCResearch-07-Quality-Lowvol-Python.ipynb` | research | python3 | numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/research/QCResearch-21-RL-Intro-Python.ipynb` | research | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `MyIA.AI.Notebooks/QuantConnect/research/QCResearch-22-RL-PPO-Python.ipynb` | research | python3 | matplotlib==3.10.8, numpy==2.4.6, pandas==3.0.2 | - |
| `scripts/notebook_tools/tests/fixtures/scan_media_render_noyau/html_et_texte_meme_uri.ipynb` | scripts/notebook_tools | python3 | ipython==9.12.0 | - |
| `scripts/notebook_tools/tests/fixtures/scan_media_render_noyau/html_markdown_meme_uri.ipynb` | scripts/notebook_tools | python3 | ipython==9.12.0 | - |
| `scripts/notebook_tools/tests/fixtures/scan_media_render_noyau/image_natif_display.ipynb` | scripts/notebook_tools | python3 | ipython==9.12.0 | - |
| `scripts/notebook_tools/tests/fixtures/scan_media_render_noyau/image_natif_expression_finale.ipynb` | scripts/notebook_tools | python3 | ipython==9.12.0 | - |
| `scripts/notebook_tools/tests/fixtures/scan_media_render_noyau/texte_seul_expression_finale.ipynb` | scripts/notebook_tools | python3 | ipython==9.12.0 | - |
| `scripts/notebook_tools/tests/fixtures/scan_media_render_noyau/texte_seul_print.ipynb` | scripts/notebook_tools | python3 | ipython==9.12.0 | - |
| `scripts/notebook_tools/verify_runtime_smoke.ipynb` | scripts/notebook_tools | python3 | - | - |

## Refuses : motifs par serie

Le detail **carnet par carnet** des refus (motif et element declencheur) est dans le
fichier `pyodide-refus.tsv`, une ligne par carnet refuse.

| Serie | Motifs rencontres | Imports absents (les plus frequents) |
|---|---|---|
| 00-GenAI-Environment | cle, gpu, import_absent, reseau, suffisance | psutil (1) |
| 3D | gpu, import_absent, reseau, suffisance | lpips (1), omegaconf (1), voxelgen.generate.generator (1), voxelgen.train.dataset (1) |
| AgentFramework | cle, import_absent, reseau, suffisance | agent_framework (2), agent_framework.openai (1), agent_framework.orchestrations (1) |
| AgentSystems | reseau, suffisance | - |
| AgentsDonnees | cle, suffisance | - |
| Applications | gpu, import_absent | botorch (1), botorch.acquisition.analytic (1), botorch.fit (1), botorch.models (1), gpytorch (1), gpytorch.mlls (1) |
| ApprentissageParRenforcement | cle, gpu, import_absent, suffisance | tokenizers (2) |
| ApprentissageProfond | gpu, import_absent, suffisance | torchvision (9) |
| ApprentissageSymbolique | cle, gpu, import_absent, reseau, suffisance | janus_swi (3), popper (2), popper.loop (2), popper.util (2), aifeynman (1), lernd.classes (1) |
| ArgumentAnalysis | cle, gpu, import_absent, reseau, suffisance | jpype (8), java.util (3), spacy (2), argumentation_analysis.agents.core.logic.watson_logic_assistant (1), argumentation_analysis.core.jvm_setup (1), argumentation_analysis.orchestration.cluedo_extended_orchestrator (1) |
| Audio | cle, gpu, import_absent, reseau, suffisance | torchaudio (8), audiocraft.models (3), chatterbox.tts (2), MIDI (1), TTS.api (1), acestep.pipeline_ace_step (1) |
| Audit-Algorithme | import_absent | lime.lime_tabular (2), shap (2) |
| Biologie | gpu, import_absent, reseau, suffisance | Bio (3), Bio.Align (2), Bio.Seq (2), Bio.motifs.matrix (1), brian2 (1), dit (1) |
| CaseStudies | cle, suffisance | - |
| Causalite | gpu, reseau, suffisance | - |
| Clips | import_absent | clips (2) |
| Coalitions | import_absent, suffisance | z3 (1) |
| DataScienceWithAgents | gpu, import_absent, suffisance | cvxpy (4), lime.lime_tabular (2), shap (2), lime (1), torchvision (1), umap (1) |
| DecisionTheory | suffisance | - |
| Diagnostic-Medical | import_absent, suffisance | z3 (2) |
| Droit | suffisance | - |
| Dynamics | cle, reseau | - |
| Evaluation-Livraison | reseau | - |
| FallacyDetection | import_absent, reseau, suffisance | fallacy_detection (1) |
| FineTuning | gpu, import_absent, suffisance | torchvision (4), bitsandbytes (1) |
| Geographie | import_absent, reseau | esda (1), folium (1), libpysal (1), mapclassify (1), ortools.linear_solver (1), ortools.sat.python (1) |
| ICT-Series | cle, gpu, import_absent, reseau, suffisance | org.tweetyproject.arg.dung.reasoner (1) |
| Image | cle, gpu, import_absent, reseau, suffisance | CLIP_.clip (1), bitsandbytes.functional (1), calculate_metrics (1), clip (1), dnnlib (1), generate_images (1) |
| Informatique | cle, gpu, import_absent, reseau, suffisance | pywt (3), gqsat.models (2), Converse (1), Conway.Life (1), Conway.Life.Oscillators (1), Conway.Life.RLE (1) |
| Lean | cle, gpu, import_absent, reseau, suffisance | lean_interact (4), lean_interact.interface (3), Conway.Angel (1), jpype (1), jpype.imports (1), org.tweetyproject.logics.pl.parser (1) |
| ML-Training-Pipeline | import_absent, suffisance | hmmlearn (1) |
| ML.Net | gpu, import_absent, suffisance | onnx (1), shap (1) |
| Mathematiques | import_absent, reseau, suffisance | snappy (4), Actual (1), Analysis.Section_9_7 (1), Krzyz.Conclusion (1), New.LiteratureInputs.DasguptaKakde (1), New.LiteratureInputs.DasguptaKakdeLiteral (1) |
| Metajeux | gpu, import_absent | Abstraction (1) |
| MultiAgentRL | suffisance | - |
| MyIA.AI.Notebooks/GameTheory | cle, gpu, import_absent, reseau, suffisance | pyspiel (5), open_spiel.python (2), open_spiel.python.algorithms (2), humour_banc.organ (1), pulp (1), z3 (1) |
| MyIA.AI.Notebooks/IIT | suffisance | - |
| MyIA.AI.Notebooks/NLP | gpu, import_absent, suffisance | hmmlearn (1), hmmlearn.hmm (1), joint_diffusion (1), seqeval.metrics (1), spacy (1) |
| MyIA.AI.Notebooks/Probas | suffisance | - |
| MyIA.AI.Notebooks/Sudoku | cle, gpu, import_absent, reseau, suffisance | ortools.sat.python (2), z3 (2), alexnot.main_solver (1), dd.autoref (1), jpype (1), jpype.imports (1) |
| NotionsInteractives | suffisance | - |
| OrchestrationAgents | cle, reseau, suffisance | - |
| Part1-Foundations | cle, import_absent, suffisance | cvxpy (2), ortools.sat.python (2), z3 (2), automata.base.exceptions (1), automata.fa.dfa (1), automata.fa.nfa (1) |
| Part2-CSP | cle, import_absent | ortools.sat.python (6), pychoco (4), constraint (2), z3 (1) |
| Part3-Cas-pratiques | import_absent, suffisance | ortools.sat.python (14), ortools.constraint_solver (3), cvxpy (2), __main__ (1), constraint (1), ortools (1) |
| Part5-Frontieres | import_absent | ortools.sat.python (9), ortools (3), pulp (2), ortools.linear_solver (1) |
| Physique | gpu, import_absent, suffisance | torchdiffeq (3), pysindy (2), botorch.acquisition (1), botorch.fit (1), botorch.models (1), botorch.models.transforms (1) |
| Planification-Oncologie | gpu, import_absent, suffisance | ortools.sat.python (2), pyro (2), pyro.distributions (2), pyro.infer (2), pyro.optim (2) |
| Planners | cle, gpu, import_absent, reseau, suffisance | ortools.sat.python (3), ortools.constraint_solver (1), ortools.sat.python.cp_model (1), up_fast_downward (1) |
| Plateformes-Conversationnelles | cle, import_absent, reseau, suffisance | playwright.sync_api (2) |
| PostTraining | cle, gpu, import_absent, reseau, suffisance | z3 (8), rewardspy (5), rewardspy.integrations (4), rewardspy.store (1) |
| PyMC | import_absent, suffisance | opentelemetry (1), opentelemetry.sdk (1), opentelemetry.sdk.trace (1), opentelemetry.sdk.trace.export (1), opentelemetry.sdk.trace.export.in_memory_span_exporter (1) |
| Python | cle, gpu, import_absent, reseau, suffisance | AlgorithmImports (42), Portfolio.MeanVarianceOptimizationPortfolioConstructionModel (1), hmmlearn (1) |
| PythonDonnees | suffisance | - |
| RAG-et-Memoire-Semantique | cle, gpu, import_absent, reseau, suffisance | faiss (1), pypdfium2 (1), tokenizers (1) |
| Reseau-Electrique-Intelligent | import_absent | ortools.sat.python (1) |
| Security | cle, gpu, reseau, suffisance | - |
| SemanticKernel | cle, import_absent, reseau, suffisance | System (1), System.IO (1), System.Reflection (1), a2a (1), a2a.client (1), a2a.helpers.proto_helpers (1) |
| SemanticWeb | cle, import_absent, reseau, suffisance | owlready2 (2), jdk4py (1), reasonable (1) |
| SmartContracts | cle, import_absent, reseau, suffisance | solcx (16), xrpl (2), xrpl.models.transactions (2), xrpl.utils (2), bitcoin (1), bitcoin.core (1) |
| SocialChoice | import_absent, reseau, suffisance | z3 (4), pysat.solvers (2), pysat.formula (1) |
| SolveursSMT | import_absent, reseau, suffisance | z3 (25) |
| Texte | cle, gpu, import_absent, reseau, suffisance | __main__ (1), bitsandbytes (1), jevlike (1), jevlike.data (1), jevlike.model (1), jevlike.train (1) |
| Tweety | import_absent, reseau, suffisance | jpype (17), jpype.types (14), java.util (10), org.tweetyproject.arg.dung.syntax (9), org.tweetyproject.logics.pl.syntax (8), org.tweetyproject.arg.dung.reasoner (7) |
| Vibe-Coding | suffisance | - |
| Video | cle, gpu, import_absent, reseau, suffisance | basicsr.archs.rrdbnet_arch (2), bitsandbytes (2), decord (2), ffmpeg (1), imageio_ffmpeg (1) |
| Vision | cle, gpu, import_absent, reseau, suffisance | torchvision (4), torchvision.datasets (4), torchvision.models (2), torchvision.models.detection (1), torchvision.transforms (1) |
| _research | cle, gpu, reseau, suffisance | - |
| partner-course-quant-trading | import_absent, suffisance | AlgorithmImports (5) |
| projects | gpu, import_absent, reseau, suffisance | AlgorithmImports (66) |
| research | gpu, import_absent, suffisance | AlgorithmImports (4) |

Les motifs **se cumulent** : un carnet refuse pour une cle d'API et pour un import
absent compte dans les deux colonnes de la table par serie.

