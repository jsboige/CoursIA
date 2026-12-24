# Eligibilite Pyodide (JupyterLite) des carnets Python

<!-- Genere par scripts/notebook_tools/pyodide_eligibility.py -- ne pas editer a la main. -->

Perimetre : carnets Python suivis par git, hors `_output`, `_en` et `_archive`.
La famille Python se lit sur la langue declaree (`language_info.name`), le nom du
noyau ne servant que de repli : un carnet sans langue ni noyau Python n'est pas
compte -- le census ne suppose pas Python par defaut. Le compte d'une serie peut
donc etre inferieur au nombre de fichiers `.ipynb` qu'elle contient.
Census : **1714** carnets Python, **194** eligibles, **1520** refuses.

Source de verite des paquets : `pyodide-lock.json` (metadonnees absentes ; ? paquets),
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

Lock de reference : `None` (metadonnees absentes, ? paquets).

Les **noms** des variables d'environnement ne sont pas publies : un nom qui ressemble
a une cle (`*_API_KEY`) fait echouer le scanner de secrets du depot, alors que le nom
seul n'est pas un secret. Le detail des refus (`pyodide-refus.tsv`) publie donc le
**nombre** de variables detectees (`cle=N`), pas leurs noms ; les noms restent
accessibles en local avec `--detail-cle` (sortie a ne pas committer).

## Table par serie

| Serie | Carnets Python | Eligibles | Refuses | dont GPU | dont cle | dont reseau | dont import absent | dont suffisance |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 00-GenAI-Environment | 10 | 2 | 8 | 1 | 4 | 7 | 6 | 5 |
| 3D | 12 | 0 | 12 | 9 | 0 | 1 | 12 | 0 |
| AgentSystems | 6 | 3 | 3 | 0 | 0 | 2 | 3 | 0 |
| Applications | 13 | 0 | 13 | 2 | 0 | 0 | 13 | 0 |
| ApprentissageParRenforcement | 42 | 1 | 41 | 23 | 1 | 0 | 41 | 2 |
| ApprentissageSymbolique | 22 | 2 | 20 | 7 | 2 | 2 | 20 | 4 |
| ArgumentAnalysis | 46 | 16 | 30 | 1 | 8 | 11 | 27 | 8 |
| Audio | 51 | 1 | 50 | 29 | 21 | 18 | 50 | 31 |
| Audit-Algorithme | 2 | 0 | 2 | 0 | 0 | 0 | 2 | 0 |
| Biologie | 17 | 0 | 17 | 1 | 0 | 1 | 17 | 4 |
| CLIPS | 2 | 0 | 2 | 0 | 0 | 0 | 2 | 0 |
| CaseStudies | 4 | 0 | 4 | 0 | 4 | 0 | 4 | 1 |
| Causalite | 13 | 0 | 13 | 2 | 0 | 1 | 13 | 7 |
| Coalitions | 6 | 0 | 6 | 0 | 0 | 0 | 6 | 1 |
| DataScienceWithAgents | 115 | 5 | 110 | 49 | 5 | 3 | 106 | 2 |
| DecisionTheory | 17 | 0 | 17 | 0 | 0 | 0 | 17 | 1 |
| Diagnostic-Medical | 2 | 0 | 2 | 0 | 0 | 0 | 2 | 0 |
| Droit | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| Dynamics | 11 | 6 | 5 | 0 | 1 | 1 | 5 | 0 |
| Evaluation-Livraison | 1 | 0 | 1 | 0 | 0 | 1 | 1 | 0 |
| FallacyDetection | 5 | 2 | 3 | 0 | 0 | 1 | 3 | 1 |
| FineTuning | 11 | 0 | 11 | 11 | 0 | 0 | 10 | 0 |
| Fondations | 3 | 0 | 3 | 0 | 0 | 0 | 3 | 0 |
| GameTheory-17-MultiAgent-RL | 4 | 0 | 4 | 0 | 0 | 0 | 4 | 0 |
| Geographie | 3 | 0 | 3 | 0 | 0 | 2 | 3 | 0 |
| HumorDetection | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| ICT-Series | 114 | 6 | 108 | 9 | 1 | 3 | 108 | 7 |
| Image | 35 | 0 | 35 | 7 | 21 | 22 | 35 | 10 |
| Infer | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| Informatique | 79 | 21 | 58 | 2 | 0 | 1 | 57 | 6 |
| Lean | 132 | 42 | 90 | 1 | 6 | 6 | 87 | 11 |
| ML-Training-Pipeline | 18 | 0 | 18 | 0 | 0 | 0 | 18 | 7 |
| ML.Net | 15 | 0 | 15 | 1 | 0 | 0 | 15 | 0 |
| Mathematiques | 46 | 10 | 36 | 0 | 0 | 1 | 36 | 3 |
| Metajeux | 7 | 3 | 4 | 1 | 0 | 0 | 4 | 0 |
| MyIA.AI.Notebooks/CaseStudies | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| MyIA.AI.Notebooks/GameTheory | 66 | 8 | 58 | 2 | 3 | 3 | 58 | 6 |
| MyIA.AI.Notebooks/IIT | 7 | 0 | 7 | 0 | 0 | 0 | 7 | 0 |
| MyIA.AI.Notebooks/NLP | 12 | 0 | 12 | 0 | 0 | 0 | 12 | 0 |
| MyIA.AI.Notebooks/Probas | 1 | 0 | 1 | 0 | 0 | 0 | 1 | 0 |
| MyIA.AI.Notebooks/Sudoku | 24 | 4 | 20 | 2 | 1 | 1 | 20 | 3 |
| NotionsInteractives | 1 | 0 | 1 | 0 | 0 | 0 | 1 | 0 |
| Part1-Foundations | 33 | 4 | 29 | 0 | 1 | 0 | 29 | 4 |
| Part2-CSP | 10 | 0 | 10 | 0 | 1 | 0 | 10 | 3 |
| Part3-Cas-pratiques | 31 | 1 | 30 | 0 | 0 | 0 | 30 | 8 |
| Part4-Metaheuristics | 2 | 0 | 2 | 0 | 0 | 0 | 2 | 0 |
| Part5-Frontieres | 13 | 0 | 13 | 0 | 0 | 0 | 13 | 0 |
| Physique | 53 | 15 | 38 | 5 | 0 | 0 | 38 | 0 |
| Planification-Oncologie | 2 | 0 | 2 | 2 | 0 | 0 | 2 | 0 |
| Planners | 16 | 1 | 15 | 1 | 2 | 3 | 14 | 0 |
| Plateformes-Conversationnelles | 28 | 8 | 20 | 0 | 19 | 18 | 19 | 0 |
| PostTraining | 27 | 0 | 27 | 20 | 1 | 1 | 26 | 6 |
| PyMC | 21 | 0 | 21 | 0 | 0 | 0 | 21 | 0 |
| Python | 76 | 1 | 75 | 15 | 4 | 4 | 75 | 8 |
| RAG-et-Memoire-Semantique | 14 | 0 | 14 | 4 | 1 | 5 | 14 | 0 |
| Reseau-Electrique-Intelligent | 2 | 0 | 2 | 0 | 0 | 0 | 2 | 0 |
| SMT | 26 | 0 | 26 | 0 | 0 | 1 | 26 | 1 |
| Security | 12 | 0 | 12 | 3 | 3 | 6 | 11 | 0 |
| SemanticKernel | 20 | 2 | 18 | 0 | 11 | 11 | 17 | 0 |
| SemanticWeb | 24 | 1 | 23 | 0 | 4 | 7 | 23 | 1 |
| SmartContracts | 32 | 6 | 26 | 0 | 3 | 17 | 25 | 1 |
| SocialChoice | 15 | 4 | 11 | 0 | 0 | 1 | 10 | 1 |
| SymPy | 8 | 0 | 8 | 0 | 0 | 0 | 8 | 0 |
| Texte | 54 | 1 | 53 | 22 | 21 | 25 | 48 | 5 |
| Tweety | 19 | 0 | 19 | 0 | 0 | 2 | 19 | 15 |
| Vibe-Coding | 6 | 5 | 1 | 0 | 0 | 0 | 0 | 1 |
| Video | 23 | 2 | 21 | 16 | 11 | 14 | 21 | 17 |
| _research | 1 | 0 | 1 | 1 | 1 | 1 | 1 | 0 |
| docker-configurations/notebook-runner | 2 | 1 | 1 | 0 | 0 | 0 | 1 | 0 |
| gateway | 2 | 0 | 2 | 0 | 0 | 0 | 1 | 1 |
| kelly_lean | 5 | 0 | 5 | 0 | 0 | 0 | 5 | 0 |
| matching-cv | 1 | 0 | 1 | 0 | 0 | 0 | 1 | 0 |
| partner-course-quant-trading | 7 | 0 | 7 | 0 | 0 | 0 | 7 | 2 |
| projects | 114 | 3 | 111 | 10 | 0 | 3 | 111 | 1 |
| research | 27 | 0 | 27 | 4 | 0 | 0 | 27 | 3 |
| scripts/notebook_tools | 7 | 1 | 6 | 0 | 0 | 0 | 6 | 0 |

## Classes d'ecart de suffisance

Le bundle publie des fichiers et n'installe rien : un import n'est fourni que s'il
est dans la distribution, s'il est installe par le carnet, ou s'il vient d'un module
de la serie livre avec le carnet. Trois classes d'ecart separent alors le critere de
ce que le bundle livre -- chacune compte des **carnets**, un carnet compte une fois
par classe :

| Classe | Ce qu'elle dit | Carnets |
|---|---|---:|
| `dependance_locale` | un module de la serie a une dependance absente de la distribution | 4 |
| `hors_serie` | le carnet importe un module d'une autre serie, non livre par le bundle | 6 |
| `absent_distribution` | l'import est une roue pure que le carnet n'installe pas lui-meme | 0 |

Ces trois classes sont mesurees sur la population que le critere acceptait
**avant** l'alignement -- un carnet deja refuse pour un GPU ou une cle n'y
figure pas : son ecart de suffisance ne changeait rien a ce que le critere
disait. Le comptage avant/apres est donc sur la meme population :

| Mesure | Avant | Apres |
|---|---:|---:|
| Carnets eligibles | 204 | 194 |

Le detail des dependances est dans le fichier `pyodide-refus.tsv` (colonne `suffisance`).

## Carnets eligibles

| Carnet | Serie | Noyau | Imports Pyodide | Roues pures |
|---|---|---|---|---|
| `MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-10-Job-et-observabilite-Python.ipynb` | 00-GenAI-Environment | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-8-Admission-et-charge-partagee-Python.ipynb` | 00-GenAI-Environment | python3 | - | - |
| `MyIA.AI.Notebooks/cross-series/AgentSystems/AgentSystems-01-Perception-Vers-Action-Python.ipynb` | AgentSystems | python3 | - | - |
| `MyIA.AI.Notebooks/cross-series/AgentSystems/AgentSystems-02-Perception-Active-Valeur-Information-Python.ipynb` | AgentSystems | python3 | - | - |
| `MyIA.AI.Notebooks/cross-series/AgentSystems/AgentSystems-02b-Perception-Active-Deux-Etapes-Python.ipynb` | AgentSystems | python3 | - | - |
| `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-20-Capstone-PostTraining-Python.ipynb` | ApprentissageParRenforcement | python3 | - | - |
| `MyIA.AI.Notebooks/ML/ApprentissageSymbolique/SL-01-LogicalLearning-Python.ipynb` | ApprentissageSymbolique | python3 | - | - |
| `MyIA.AI.Notebooks/ML/ApprentissageSymbolique/SL-02-KnowledgeBasedLearning-Python.ipynb` | ApprentissageSymbolique | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-01-Toulmin-Model-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-01b-Schemes-Walton-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-03-Dung-AF-Semantics-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-03b-Value-Based-AF-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-03c-Ranking-Semantics-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-04-Dialogues-Protocolises-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-04b-Knowledge-Base-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-05c-Formal-Richness-Matrix-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-06-JTMS-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-06-JTMS/Argumentation-06b-ATMS-Conflits-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-06-JTMS/Argumentation-06g-Evidences-Residuelles-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-07b-Communication-Channels-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-07c-Orchestration-Modes-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-07d-Enquete-Sherlock-Watson-Moriarty-Python.ipynb` | ArgumentAnalysis | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-09-Guardrails-AI-Shield-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-10-Privacy-Export-Python.ipynb` | ArgumentAnalysis | coursia-argumentanalysis | - | - |
| `MyIA.AI.Notebooks/GenAI/Audio/06-Diffusion-SOTA/Audio-06-3-Diffusion-Comparison-A-vs-B-Python.ipynb` | Audio | python3 | - | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/01-Python-For-Data-Science/notebooks/PyDS-01-Python_pour_la_Data_Science-Python.ipynb` | DataScienceWithAgents | python3 | - | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/07-Orchestration-d-Agents/Day4-Foundations/OA-08-ADK-Introduction-Python.ipynb` | DataScienceWithAgents | python3 | - | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/07-Orchestration-d-Agents/Day5-DS-Star/OA-12b-Sequential-Orchestration-Python.ipynb` | DataScienceWithAgents | python3 | - | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/07-Orchestration-d-Agents/Day5-DS-Star/OA-12c-Agent-Handoff-Python.ipynb` | DataScienceWithAgents | python3 | - | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/07-Orchestration-d-Agents/Day5-DS-Star/OA-12e-Session-Persistence-Python.ipynb` | DataScienceWithAgents | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Droit/Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb` | Droit | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Droit/Droit-02-Contournements-Fiscaux-Regle-Trou-Plafond-Python.ipynb` | Droit | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Droit/Droit-04-Reouverture-Revision-Probatoire-Python.ipynb` | Droit | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-02-Jeux-Repetes-Lean-Python.ipynb` | Dynamics | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-04-Open-Source-Game-Theory-Python.ipynb` | Dynamics | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-04c-Cooperation-Payorienne-Kripke-Python.ipynb` | Dynamics | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-05-Agents-Bornes-Python.ipynb` | Dynamics | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-06-Preuves-Bornees-Cout-du-Raisonnement-Python.ipynb` | Dynamics | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-08-Institutions-Transparentes-Python.ipynb` | Dynamics | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-01-taxonomy-intro-Python.ipynb` | FallacyDetection | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-03-taxonomy-coverage-gap-Python.ipynb` | FallacyDetection | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/HumorDetection/Humor-01-humor-intro-Python.ipynb` | HumorDetection | python3 | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-35e-HumorCompression-Python.ipynb` | ICT-Series | python3 | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Annexe-ProxyContextuality-Python.ipynb` | ICT-Series | python3 | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Argumentation-QBFAcceptance-Python.ipynb` | ICT-Series | python3 | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Argumentation-TruthMaintenance-Python.ipynb` | ICT-Series | python3 | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Greffe2-EspaceAtteignable-Python.ipynb` | ICT-Series | python3 | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Greffe4-VoteOnChain-Python.ipynb` | ICT-Series | python3 | - | - |
| `MyIA.AI.Notebooks/Probas/Infer/Infer-07b-TrueSkill-Formules-Fermees-Python.ipynb` | Infer | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/Automata-01-AutomatesFinis-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/Automata-02-ExpressionsRegulieres-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/Automata-03-AutomatesPile-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/Automata-04-MachinesDeTuring-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03-HierarchieTemporelle-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03c-ComplexityZoo-Navigation-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03e-Barrieres-Exposants-WordRAM-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03f-ReductionsTriangle-Lopsided-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03h-ExposantProduitMatriciel-NineQuarts-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03n-PrixEuclidiens-Tenseurs-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-03p-TroisCorps-PSPACE-ReductionTQBF-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-05c-Permanente-Circuits-Arithmetiques-VP-VNP-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-07b-LeTourDesGrandsNombres-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-07c-LeBilanMathocalypse-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-08d-IndependanceProuvee-BusyBeaver-Covering-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-08e-NF-MachinesCompteARebours-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-08f-Independance-Arithmetique-BusyBeaver-Lean-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-04c-CodageArithmetique-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-07-Triage-LLM-Operations-Reelles-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-11-Hutter-Banc-Intelligence-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-12-AIXI-Induction-Solomonoff-Python.ipynb` | Informatique | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-02b-Entropie-Shannon-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-04-PFR-Primitives-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-06-Sensibilite-2026-Lean-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-08-Ramsey-VdW-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-10-Reflexion-Thurston-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-12-Comptage-Matching-Lean-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-14-Euler-Navier-Stokes-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-18-PaperLib-Schwarz-Domain-Decomposition-Lean-Python.ipynb` | Lean | python3-lean | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-05b-GelfandKirillov-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-07-Capacity-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-08-Stacks-Enonce-Faux-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-09-Sites-Topologies-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-10-SheavesOnSpaces-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-11-Metamathematique-Empirique-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/JeuDeLaVie/GOL-10-Fractran-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python.ipynb` | Lean | python3-lean | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-14-Finiteness-Derivatives-Lean-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-19c-Borne-Bernstein-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-20-Capstone-Digestions-Tao-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-29-Capstone-Langlands-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-37-Capstone-Serre100-Python.ipynb` | Lean | python3-lean | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-42-Poincare-Conjecture-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-43-Borne-Couverture-C24-14-4-Lean-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-45-Specification-Executable-Interpreteur-Certifie-Lean-Python.ipynb` | Lean | python3-lean | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-46-Conjecture-De-Vaught-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-47-Ultrafiltres-Tao-Sheydvasser-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-48-MORPH-Compilateur-De-Proofs-Lean-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/MIMO/MIMO-01-Descente-Budget-Lean-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/30b-identites-rogers-ramanujan-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/SERRE-01b-chevalley-warning-divisibilite-solutions-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/SERRE-04-lemme-yoneda-categories-finies-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/SERRE-11-corps-quadratiques-reciprocite-quadratique-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/SERRE-12-formes-quadratiques-binaires-nombre-classes-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/SERRE-13-jacobi-kronecker-reciprocite-II-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/SERRE-14-formes-quadratiques-composition-gauss-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/SERRE-15-quatre-carres-lagrange-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/SERRE-19-arbres-ping-pong-sl2-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/SERRE-22-vecteurs-witt-frobenius-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/SERRE-28-inversion-mobius-phi-euler-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/SERRE-29-reciprocite-quadratique-legendre-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/VERIF/VERIF-02-ERC20-Invariant-Lean-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/VERIF/VERIF-05-Coherence-et-Temoin-Python.ipynb` | Lean | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/08-bsd-rang-et-coefficient-directeur.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/LANGLANDS-03-chaine-de-modularite-vers-fermat-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/LANGLANDS-04-umbral-moonshine-reseaux-niemeier-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/LANGLANDS-07-chabauty-kim-iwasawa-Python.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/07-geometrie-riemannienne.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/08-riemann-mapping.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/09-riemann-lebesgue-fourier.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/12b-grh-ce-quon-peut-calculer.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/12c-grh-polynomes-de-jensen.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/18-deux-annonces-familles-383-384.ipynb` | Mathematiques | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-04-Chemin-Minimal-Robinson-Goforth-Python.ipynb` | Metajeux | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-05-Temoins-Impossibilite-Python.ipynb` | Metajeux | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-06-Chemin-Minimal-3x2-Ordinal-Python.ipynb` | Metajeux | python3 | - | - |
| `MyIA.AI.Notebooks/CaseStudies/CaseStudy-05-Boucle-Revisable-Python.ipynb` | MyIA.AI.Notebooks/CaseStudies | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-03b-Chambres-Murs-Chemins-Lean-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-03e-Meta-Actions-Tarifees-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-04h-Routing-PriceOfAnarchy-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-16b-Automated-Mechanism-Design-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-16c-Extraction-de-Revenu-DSIC-IR-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-16h-Cooperation-LLM-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-16l-Capstone-Choix-Social-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-23-Loopholes-Fiscaux-Lean-Python.ipynb` | MyIA.AI.Notebooks/GameTheory | python3 | - | - |
| `MyIA.AI.Notebooks/Sudoku/Sudoku-02-DancingLinks-Python.ipynb` | MyIA.AI.Notebooks/Sudoku | python3 | - | - |
| `MyIA.AI.Notebooks/Sudoku/Sudoku-07-Norvig-Python.ipynb` | MyIA.AI.Notebooks/Sudoku | python3 | - | - |
| `MyIA.AI.Notebooks/Sudoku/Sudoku-14-BDD-Python.ipynb` | MyIA.AI.Notebooks/Sudoku | python3 | - | - |
| `MyIA.AI.Notebooks/Sudoku/Sudoku-24-AlexNot-BudgetComparison-Python.ipynb` | MyIA.AI.Notebooks/Sudoku | python3 | - | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-03c-LimitedDiscrepancySearch-Python.ipynb` | Part1-Foundations | python3 | - | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-03f-Reparer-Localement-Sous-Garantie-Python.ipynb` | Part1-Foundations | python3 | - | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-11d-Descente-Sous-Budget-Python.ipynb` | Part1-Foundations | python3 | - | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-13-AutomaticGroups-WordProblem-Python.ipynb` | Part1-Foundations | python3 | - | - |
| `MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-25-RushHour-Admissible-Astar-Python.ipynb` | Part3-Cas-pratiques | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-06-Integrale-Chemin-Somme-Finie-Enregistrements-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-07-Fonction-Wigner-Signe-N-Corps-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-08-Corollaires-Quantique-Racines-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-09-Coordonnee-Ordre-Chaine-Serie-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-10-Groupe-Rotations-Automorphismes-Directions-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-11-Groupe-Lorentz-Signature-Un-Contre-Trois-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-12-Boosts-Et-L-Unite-Une-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Constructeur/Constructeur-02-Composition-De-Taches-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Constructeur/Constructeur-03-Effacement-Bit-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/Echelles-02-Echelles-Temps-Physique-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/Echelles-03-Masses-Energies-Proton-Astrophysiques-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/Echelles-04-Unites-Naturelles-Constantes-Fondamentales-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/Echelles-05-Nombres-Sans-Dimension-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles/Echelles-06-Analyse-Dimensionnelle-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Jauge/Jauge-04b-Cone-Nul-Quantification-Algebrique-Gravite-Python.ipynb` | Physique | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Planners/02-Classical/Planners-05c-Differentiel-Atteignabilite-Python.ipynb` | Planners | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-2-Forms/auditer-un-formulaire-conditionnel.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/00-Parcours-QA-OWUI.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/01-decouverte/01-Decouverte-QA-OWUI.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/02-navigation-authentification/02-Navigation-Auth-QA-OWUI.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/03-chat-streaming/03-Chat-Streaming-QA-OWUI.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/04-rag-tools-avances/04-RAG-Tools-QA-OWUI.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/05-multi-tenant-ci/05-Multi-Tenant-CI-QA-OWUI.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/06-nouveautes-v0.10/06-Nouveautes-v0.10-QA-OWUI.ipynb` | Plateformes-Conversationnelles | python3 | - | - |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-09-OptionWheel-Python.ipynb` | Python | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-90-Notebook-Template-Python.ipynb` | SemanticKernel | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-91-Workbook-Template-Python.ipynb` | SemanticKernel | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-16-ProofCarryingOntologies-Python.ipynb` | SemanticWeb | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/00-Foundations/SC-01-Setup-Foundry-Python.ipynb` | SmartContracts | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/02-Solidity-Advanced/SC-07b-ERC20-Invariant-Verification-Python.ipynb` | SmartContracts | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/03-Foundry-Testing/SC-12-Foundry-Testing-Python.ipynb` | SmartContracts | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/03-Foundry-Testing/SC-13-Fuzz-Invariants-Python.ipynb` | SmartContracts | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/05-Alternative-Chains/SC-22-Solana-Anchor-Python.ipynb` | SmartContracts | python3 | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/06-Real-World/SC-23-Cross-Chain-Python.ipynb` | SmartContracts | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-02-Stable-Marriage-Gale-Shapley-Python.ipynb` | SocialChoice | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-06-Mobius-Aggregation-Pouvoir-Manipulation-Python.ipynb` | SocialChoice | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-12-Repartition-Des-Sieges-Europeennes-2024-Python.ipynb` | SocialChoice | python3 | - | - |
| `MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-14-Manipulation-Appariement-Stable-Python.ipynb` | SocialChoice | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Texte/14b_Paginated_Memory-Python.ipynb` | Texte | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks/Vibe-01-Claude-CLI-Bases-Python.ipynb` | Vibe-Coding | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks/Vibe-02-Claude-CLI-Sessions-Python.ipynb` | Vibe-Coding | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks/Vibe-03-Claude-CLI-References-Python.ipynb` | Vibe-Coding | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb` | Vibe-Coding | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb` | Vibe-Coding | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-6-Video-Architecture-Licensing-Python.ipynb` | Video | python3 | - | - |
| `MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-8-Modele-du-Monde-GLP-Python.ipynb` | Video | python3 | - | - |
| `docker-configurations/notebook-runner/witness/witness-global-313.ipynb` | docker-configurations/notebook-runner | global-3.13 | - | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Congress-Trades-Copy/research.ipynb` | projects | python3 | - | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Research-Executor/research.ipynb` | projects | python3 | - | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Research-Executor/runner.ipynb` | projects | python3 | - | - |
| `scripts/notebook_tools/verify_runtime_smoke.ipynb` | scripts/notebook_tools | python3 | - | - |

## Refuses : motifs par serie

Le detail **carnet par carnet** des refus (motif et element declencheur) est dans le
fichier `pyodide-refus.tsv`, une ligne par carnet refuse.

| Serie | Motifs rencontres | Imports absents (les plus frequents) |
|---|---|---|
| 00-GenAI-Environment | cle, gpu, import_absent, reseau, suffisance | dotenv (5), requests (4), IPython.display (2), PIL (1), ipywidgets (1), matplotlib.pyplot (1) |
| 3D | gpu, import_absent, reseau | numpy (12), matplotlib.pyplot (11), gsplat (2), rasterio (2), scipy.ndimage (2), PIL (1) |
| AgentSystems | import_absent, reseau | matplotlib.pyplot (2), openai (2), semantic_kernel (2), semantic_kernel.connectors.ai (2), semantic_kernel.connectors.ai.open_ai (2), semantic_kernel.contents (2) |
| Applications | gpu, import_absent | numpy (11), matplotlib.pyplot (10), scipy (7), networkx (5), mpmath (2), scipy.interpolate (2) |
| ApprentissageParRenforcement | cle, gpu, import_absent, suffisance | numpy (36), matplotlib.pyplot (31), gymnasium (14), transformers (7), scipy.stats (6), trl (6) |
| ApprentissageSymbolique | cle, gpu, import_absent, reseau, suffisance | matplotlib.pyplot (13), numpy (13), matplotlib (4), clingo (3), janus_swi (3), dotenv (2) |
| ArgumentAnalysis | cle, gpu, import_absent, reseau, suffisance | jpype (8), dotenv (7), matplotlib.pyplot (6), openai (6), pandas (6), semantic_kernel (5) |
| Audio | cle, gpu, import_absent, reseau, suffisance | numpy (40), IPython.display (37), soundfile (31), dotenv (29), openai (18), matplotlib.pyplot (17) |
| Audit-Algorithme | import_absent | lime.lime_tabular (2), matplotlib.pyplot (2), numpy (2), pandas (2), scipy (2), shap (2) |
| Biologie | gpu, import_absent, reseau, suffisance | numpy (16), matplotlib.pyplot (15), matplotlib (4), scipy (4), scipy.optimize (3), Bio (2) |
| CLIPS | import_absent | clips (2) |
| CaseStudies | cle, import_absent, suffisance | dotenv (4), semantic_kernel (4), semantic_kernel.agents (4), semantic_kernel.connectors.ai.open_ai (4), semantic_kernel.contents (4), semantic_kernel.functions (4) |
| Causalite | gpu, import_absent, reseau, suffisance | numpy (13), pandas (12), matplotlib.pyplot (10), dowhy (6), networkx (4), sklearn.linear_model (2) |
| Coalitions | import_absent, suffisance | numpy (4), matplotlib.pyplot (3), scipy.optimize (3), IPython.display (1), matplotlib (1), networkx (1) |
| DataScienceWithAgents | cle, gpu, import_absent, reseau, suffisance | numpy (95), matplotlib.pyplot (76), pandas (32), sklearn.model_selection (30), sklearn.linear_model (28), sklearn.metrics (24) |
| DecisionTheory | import_absent, suffisance | numpy (17), matplotlib.pyplot (15), arviz (12), pymc (12), pandas (7), scipy (5) |
| Diagnostic-Medical | import_absent | matplotlib.pyplot (2), numpy (2), pandas (2), seaborn (2), z3 (2) |
| Dynamics | cle, import_absent, reseau | numpy (5), matplotlib.pyplot (4), matplotlib.patches (1), pandas (1), scipy (1), scipy.stats (1) |
| Evaluation-Livraison | import_absent, reseau | yaml (1) |
| FallacyDetection | import_absent, reseau, suffisance | matplotlib.pyplot (2), numpy (2), IPython.display (1), fallacy_detection (1), matplotlib (1), matplotlib.ticker (1) |
| FineTuning | gpu, import_absent | peft (8), transformers (7), datasets (6), numpy (5), torchvision (4), IPython.display (2) |
| Fondations | import_absent | numpy (3), matplotlib.pyplot (2), scipy.optimize (1) |
| GameTheory-17-MultiAgent-RL | import_absent | matplotlib.pyplot (4), numpy (4), pandas (2), gymnasium (1), pettingzoo.test (1), pettingzoo.utils (1) |
| Geographie | import_absent, reseau | geopandas (3), matplotlib.pyplot (3), numpy (2), pandas (2), pyproj (2), mapclassify (1) |
| ICT-Series | cle, gpu, import_absent, reseau, suffisance | numpy (106), matplotlib.pyplot (85), matplotlib (21), pandas (21), antropy (8), IPython.display (6) |
| Image | cle, gpu, import_absent, reseau, suffisance | matplotlib.pyplot (30), PIL (25), dotenv (21), numpy (21), requests (20), IPython.display (11) |
| Informatique | gpu, import_absent, reseau, suffisance | numpy (35), matplotlib.pyplot (34), matplotlib (4), pandas (3), lxml (2), matplotlib.patches (2) |
| Lean | cle, gpu, import_absent, reseau, suffisance | matplotlib.pyplot (52), numpy (47), matplotlib (20), matplotlib.patches (9), IPython.display (6), pandas (6) |
| ML-Training-Pipeline | import_absent, suffisance | numpy (18), pandas (18), matplotlib.pyplot (11), IPython.display (1), hmmlearn (1), matplotlib (1) |
| ML.Net | gpu, import_absent | numpy (14), matplotlib.pyplot (9), pandas (7), sklearn.linear_model (6), sklearn.metrics (6), sklearn.decomposition (4) |
| Mathematiques | import_absent, reseau, suffisance | sympy (18), matplotlib.pyplot (16), mpmath (9), numpy (8), matplotlib (6), sympy.polys.polyerrors (2) |
| Metajeux | gpu, import_absent | numpy (3), Abstraction (1), matplotlib.pyplot (1) |
| MyIA.AI.Notebooks/GameTheory | cle, gpu, import_absent, reseau, suffisance | numpy (53), matplotlib.pyplot (39), matplotlib.patches (8), nashpy (8), scipy.optimize (8), networkx (5) |
| MyIA.AI.Notebooks/IIT | import_absent | numpy (7), pyphi (6), matplotlib (1), matplotlib.pyplot (1), pandas (1), pyphi.actual (1) |
| MyIA.AI.Notebooks/NLP | import_absent | matplotlib.pyplot (8), numpy (8), nltk (3), pandas (3), sklearn.linear_model (2), IPython.display (1) |
| MyIA.AI.Notebooks/Probas | import_absent | arviz (1), matplotlib.pyplot (1), numpy (1), pymc (1), scipy (1) |
| MyIA.AI.Notebooks/Sudoku | cle, gpu, import_absent, reseau, suffisance | numpy (13), matplotlib.pyplot (8), matplotlib.patches (3), ortools.sat.python (2), pandas (2), z3 (2) |
| NotionsInteractives | import_absent | ipywidgets (1), matplotlib.pyplot (1), numpy (1) |
| Part1-Foundations | cle, import_absent, suffisance | numpy (26), matplotlib.pyplot (25), pandas (9), matplotlib.patches (8), networkx (4), cvxpy (2) |
| Part2-CSP | cle, import_absent, suffisance | matplotlib.pyplot (10), numpy (10), ortools.sat.python (6), pychoco (4), matplotlib.patches (3), networkx (3) |
| Part3-Cas-pratiques | import_absent, suffisance | numpy (28), matplotlib.pyplot (27), ortools.sat.python (14), matplotlib.patches (9), pandas (6), IPython.display (4) |
| Part4-Metaheuristics | import_absent | numpy (2), matplotlib.pyplot (1), pandas (1) |
| Part5-Frontieres | import_absent | matplotlib.pyplot (11), ortools.sat.python (9), pandas (9), numpy (7), matplotlib (4), ortools (3) |
| Physique | gpu, import_absent | numpy (30), matplotlib.pyplot (18), matplotlib (7), mpmath (5), sympy (4), pandas (3) |
| Planification-Oncologie | gpu, import_absent | matplotlib.pyplot (2), numpy (2), ortools.sat.python (2), pandas (2), pyro (2), pyro.distributions (2) |
| Planners | cle, gpu, import_absent, reseau | unified_planning.shortcuts (10), unified_planning (8), unified_planning.engines (8), matplotlib.pyplot (5), numpy (5), unified_planning.environment (4) |
| Plateformes-Conversationnelles | cle, import_absent, reseau | dotenv (17), requests (17), numpy (4), openai (3), playwright.sync_api (2), mcp (1) |
| PostTraining | cle, gpu, import_absent, reseau, suffisance | numpy (20), matplotlib.pyplot (19), transformers (11), datasets (9), pandas (8), peft (8) |
| PyMC | import_absent | numpy (21), arviz (20), pymc (20), matplotlib.pyplot (18), pytensor.tensor (13), scipy (8) |
| Python | cle, gpu, import_absent, reseau, suffisance | numpy (67), matplotlib.pyplot (50), pandas (49), AlgorithmImports (42), sklearn.preprocessing (18), sklearn.metrics (13) |
| RAG-et-Memoire-Semantique | cle, gpu, import_absent, reseau | matplotlib.pyplot (8), numpy (8), transformers (6), matplotlib (5), qdrant_client (5), pandas (4) |
| Reseau-Electrique-Intelligent | import_absent | numpy (2), ortools.sat.python (1) |
| SMT | import_absent, reseau, suffisance | z3 (25), matplotlib.pyplot (6), matplotlib (2), matplotlib.patches (1), numpy (1), truststore (1) |
| Security | cle, gpu, import_absent, reseau | numpy (9), matplotlib.pyplot (4), mcp (2), mcp.client.stdio (2), mcp.server (2), mcp.server.stdio (2) |
| SemanticKernel | cle, import_absent, reseau | semantic_kernel (13), dotenv (12), semantic_kernel.connectors.ai.open_ai (11), openai (9), semantic_kernel.functions (9), semantic_kernel.contents (7) |
| SemanticWeb | cle, import_absent, reseau, suffisance | rdflib (22), rdflib.namespace (16), matplotlib.pyplot (6), pandas (6), matplotlib.patches (5), networkx (5) |
| SmartContracts | cle, import_absent, reseau, suffisance | solcx (16), web3 (16), dotenv (3), eth_account (3), phe (3), Crypto.Hash (2) |
| SocialChoice | import_absent, reseau, suffisance | numpy (8), matplotlib.pyplot (7), z3 (4), matplotlib.patches (2), pysat.solvers (2), IPython.display (1) |
| SymPy | import_absent | sympy (8), mpmath (3), numpy (3), scipy (2), matplotlib (1), matplotlib.pyplot (1) |
| Texte | cle, gpu, import_absent, reseau, suffisance | openai (27), dotenv (25), numpy (18), matplotlib.pyplot (15), transformers (13), pandas (10) |
| Tweety | import_absent, reseau, suffisance | jpype (16), jpype.types (14), java.util (10), org.tweetyproject.arg.dung.syntax (8), org.tweetyproject.logics.pl.syntax (8), org.tweetyproject.arg.dung.reasoner (7) |
| Vibe-Coding | suffisance | - |
| Video | cle, gpu, import_absent, reseau, suffisance | numpy (20), PIL (19), matplotlib.pyplot (19), dotenv (18), imageio (15), diffusers (10) |
| _research | cle, gpu, import_absent, reseau | IPython (1), PIL (1), anthropic (1), cv2 (1), dotenv (1), matplotlib (1) |
| docker-configurations/notebook-runner | import_absent | geopandas (1), numpy (1), pandas (1), pyarrow (1), pyproj (1), shapely (1) |
| gateway | import_absent, suffisance | kernel_gateway (1) |
| kelly_lean | import_absent | matplotlib.pyplot (5), numpy (5) |
| matching-cv | import_absent | pandas (1) |
| partner-course-quant-trading | import_absent, suffisance | matplotlib.pyplot (7), AlgorithmImports (5), numpy (4), pandas (4), deap (2), matplotlib.ticker (2) |
| projects | gpu, import_absent, reseau, suffisance | pandas (107), numpy (105), matplotlib.pyplot (89), AlgorithmImports (66), yfinance (46), sklearn.preprocessing (21) |
| research | gpu, import_absent, suffisance | numpy (27), pandas (26), matplotlib.pyplot (14), yfinance (12), scipy (6), AlgorithmImports (4) |
| scripts/notebook_tools | import_absent | IPython.display (6) |

Les motifs **se cumulent** : un carnet refuse pour une cle d'API et pour un import
absent compte dans les deux colonnes de la table par serie.

