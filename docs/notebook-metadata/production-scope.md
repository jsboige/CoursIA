> REFERENCE — vivante — dernière révision 2027-01-01

# Périmètre PRODUCTION — dérivation mécanique v1

> **Epic [#11259](https://github.com/jsboige/CoursIA/issues/11259) — tâches T1 + T1b.**
> Candidats à la signature `PRODUCTION`, dérivés du calendrier d'enseignement
> ([teaching-context.md](../reference/teaching-context.md), cycle 2026→2027).
> **La décision se prend par série**, dans le tableau « La passe par série » ci-dessous —
> une réponse par ligne, rien d'autre à faire. Le détail par notebook (strate A)
> reste en dessous comme référence consultable ; la strate B n'est pas soumise à
> décision (non tranché = BETA, verdict correct), la strate C reste exclue sauf
> demande explicite.

## Critères mécaniques appliqués

| Règle | Portée |
|-------|--------|
| Séries in-scope | 4 écoles : EPF GenAI (4 modalités), ECE/partner (QuantConnect Python), EPITA-PrCon (Search Part1+Part2), EPITA-IS (6 séries SymbolicAI) |
| Exclus — jumeaux | un seul notebook par concept : version principale (sans suffixe plateforme, sinon Python) ; `-Csharp` duplicata exclu |
| Exclus — variantes | numéros lettres (`12b`, `23b`, `11b-Deep-PartN`), suffixes `_agent` |
| Exclus — technique | `*_en.ipynb` (traduction), `*_output*`, `_archive/`, `_research/`, `temp/`, `_probes/`, `RDF.Net-Legacy/` |
| Exclus — setup | notebooks d'environnement/`Setup` (réintégrables : ils s'exécutent, ne s'enseignent pas) |
| Strate A (proposé) | GenAI **Foundation** des 4 modalités + Texte 1-8 · QC-Py **02-21** + série Cloud · Search **Part1+Part2** · SymbolicAI **têtes** (numéros ≤3 + fondateurs) |
| Strate B (hors proposition v1) | GenAI Advanced/Applications + Texte 9-21 · QC-Py 22-41 (ML avancé) + `research_*` · le reste des séries SymbolicAI — BETA par défaut, intégration sur demande explicite |

## Ordre de passage (d'après l'Epic)

1. **Prochains cours au calendrier** — rentrée septembre 2026 : QC League (ex-ECE) et nouvelle promo EPF → séries QC-Py cœur et GenAI Foundation en tête.
2. **Référencés par les sujets de projet** — EPITA-IS (TP = 1 série au choix) → têtes SymbolicAI.
3. **Têtes de série** — le notebook qu'un étudiant ouvre en premier dans chaque série.
4. Le reste du périmètre (strate B arbitrée).

## La passe par série — la seule surface de décision

Une ligne par série, dans l'ordre de passage. La question, une seule fois par ligne :
**cette série entière entre-t-elle dans le périmètre signé ?**
Répondre « oui », « non », ou « oui sauf … » (citer le notebook). La colonne *Tête de série*
nomme le notebook qu'un étudiant ouvre en premier dans la série — le point d'appui du jugement.
Le détail par notebook suit en strate A ci-dessous : consultation, plus décision.

| Série | Cours | Tête de série | N proposés | Verdict |
|-------|-------|---------------|------------|---------|
| QuantConnect Python | ECE IA Finance Ing4 + Partner Algo Trading | `QC-Py-02-Platform-Fundamentals-Python.ipynb` | 35 | |
| GenAI Image — Foundation | EPF GenAI Bachelor 3A | `Image-01-1-Generation-Image-Texte-API-Python.ipynb` | 5 | |
| GenAI Audio — Foundation | EPF GenAI Bachelor 3A | `Audio-01-1-TTS-Par-API-Intro-Python.ipynb` | 5 | |
| GenAI Video — Foundation | EPF GenAI Bachelor 3A | `Video-01-1-Video-Operations-Basics-Python.ipynb` | 5 | |
| GenAI Texte (1-8) | EPF GenAI Bachelor 3A | `Texte-01-OpenAI_Intro-Python.ipynb` | 8 | |
| Search — Part 1 Foundations | EPITA Programmation par Contraintes | `Search-01-StateSpace-Python.ipynb` | 13 | |
| Search — Part 2 CSP | EPITA Programmation par Contraintes | `CSP-01-Fundamentals-Python.ipynb` | 9 | |
| Argument Analysis | EPITA IA Symbolique | `Argumentation-01-Toulmin-Model-Python.ipynb` | 4 | |
| Tweety | EPITA IA Symbolique | `Tweety-02-Basic-Logics-Python.ipynb` | 6 | |
| Lean | EPITA IA Symbolique | `Lean-02-Dependent-Types-Lean.ipynb` | 2 | |
| Semantic Web | EPITA IA Symbolique | `SW-02-RDFBasics-CSharp.ipynb` | 2 | |
| Planners (01-02) | EPITA IA Symbolique | `Planners-01-Introduction-Python.ipynb` | 3 | |
| SmartContracts (00-01) | EPITA IA Symbolique | `SC-00-Cypherpunk-Origins-Python.ipynb` | 2 | |

## Strate A — proposés pour signature (99)

*Référence consultable — la décision se prend par série dans le tableau ci-dessus. Un dossier de revue sera préparé pour chaque entrée dans l'ordre de passage.*

### EPF — GenAI Bachelor 3A (MSBNS3IN03) (23)

<!-- MyIA.AI.Notebooks/GenAI/Image/01-Foundation -->

- [ ] `MyIA.AI.Notebooks/GenAI/Image/01-Foundation/Image-01-1-Generation-Image-Texte-API-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Image/01-Foundation/Image-01-2-Generation-Image-API-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Image/01-Foundation/Image-01-3-Basic-Image-Operations-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Image/01-Foundation/Image-01-4-Generation-Image-Locale-Forge-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Image/01-Foundation/Image-01-5-Edition-Image-Prompt-Python.ipynb`
<!-- MyIA.AI.Notebooks/GenAI/Audio/01-Foundation -->

- [ ] `MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-1-TTS-Par-API-Intro-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-2-STT-Par-API-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-4-STT-Local-GPU-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-5-TTS-Local-ONNX-Python.ipynb`
<!-- MyIA.AI.Notebooks/GenAI/Video/01-Foundation -->

- [ ] `MyIA.AI.Notebooks/GenAI/Video/01-Foundation/Video-01-1-Video-Operations-Basics-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Video/01-Foundation/Video-01-2-Comprehension-Video-API-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Video/01-Foundation/Video-01-3-Comprehension-Video-Locale-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Video/01-Foundation/Video-01-4-Video-Enhancement-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Video/01-Foundation/Video-01-5-Generation-Text-to-Video-Intro-Python.ipynb`
<!-- MyIA.AI.Notebooks/GenAI/Texte -->
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-01-OpenAI_Intro-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-02-PromptEngineering-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-03-Structured_Outputs-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-04-Function_Calling-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-05-RAG_Modern-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-06-PDF_Web_Search-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-07-Code_Interpreter-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-08-Reasoning_Models-Python.ipynb`

### ECE IA Finance Ing4 + Partner Algo Trading QuantConnect (35)

<!-- MyIA.AI.Notebooks/QuantConnect/Python -->

- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-01-FinBERT-Sentiment-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-03b-RiskParity-Composite-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-02-Platform-Fundamentals-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-02-ML-Classification-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-12-SectorRotation-Momentum-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-03-Data-Management-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-14-DualMomentum-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-03-Risk-Parity-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-04-Research-Workflow-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-04-MeanReversion-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-10-RL-DQN-Trading-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-05-Universe-Selection-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-05-MLP-Forecasting-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-11-RegimeSwitching-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-06-Options-Trading-Python.ipynb`

- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-06-PCA-StatArb-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-13-VolTargeting-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-07-Futures-Forex-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-07-TemporalCNN-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-08-Multi-Asset-Strategies-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-08-ValueFactor-ZScore-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-09-Order-Types-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-09-OptionWheel-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-10-Risk-Portfolio-Management-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-11-Technical-Indicators-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-12-Backtesting-Analysis-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-13-Alpha-Models-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-14-Portfolio-Construction-Execution-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-15-Parameter-Optimization-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-16-Alternative-Data-Python.ipynb`

- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-17-Sentiment-Analysis-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-18-ML-Features-Engineering-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-19-ML-Supervised-Classification-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-20-ML-Regression-Prediction-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-21-Portfolio-Optimization-ML-Python.ipynb`

### EPITA — Programmation par Contraintes (22)

<!-- MyIA.AI.Notebooks/Search/Part1-Foundations -->

- [ ] `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-01-StateSpace-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-02-Uninformed-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-03-Informed-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-04-LocalSearch-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-05-GeneticAlgorithms-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-06-AdversarialSearch-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-07-MCTS-And-Beyond-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-08-DancingLinks-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-09-LinearProgramming-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-10-SymbolicAutomata-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-11-Metaheuristics-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-02b-NetworkX-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part1-Foundations/Search-02c-QuikGraph-CSharp.ipynb`
<!-- MyIA.AI.Notebooks/Search/Part2-CSP -->

- [ ] `MyIA.AI.Notebooks/Search/Part2-CSP/CSP-01-Fundamentals-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part2-CSP/CSP-02-Consistency-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part2-CSP/CSP-03-Advanced-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part2-CSP/CSP-04-Scheduling-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part2-CSP/CSP-05-Optimization-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part2-CSP/CSP-06-Hybridization-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part2-CSP/CSP-07-Soft-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part2-CSP/CSP-08-Temporal-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part2-CSP/CSP-09-Distributed-Python.ipynb`

### EPITA — IA Symbolique (19)

<!-- MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis -->

- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-00-Setup-Tweety-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-02-Fallacies-Detection-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-05-Formal-Verification-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-01-Toulmin-Model-Python.ipynb`
<!-- MyIA.AI.Notebooks/SymbolicAI/Tweety -->

- [ ] `MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-02-Basic-Logics-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-03-Advanced-Logics-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-03-Conditional-Logics-CSharp.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-03-Dung-CSharp.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-03-ModalLogic-CSharp.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-03-QBF-CSharp.ipynb`
<!-- MyIA.AI.Notebooks/SymbolicAI/Lean -->

- [ ] `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-02-Dependent-Types-Lean.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-03-Propositions-Proofs-Lean.ipynb`
<!-- MyIA.AI.Notebooks/SymbolicAI/SemanticWeb -->

- [ ] `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-02-RDFBasics-CSharp.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-03-GraphOperations-CSharp.ipynb`
<!-- MyIA.AI.Notebooks/SymbolicAI/Planners -->

- [ ] `MyIA.AI.Notebooks/SymbolicAI/Planners/01-Foundation/Planners-01-Introduction-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Planners/01-Foundation/Planners-02-PDDL-Basics-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Planners/01-Foundation/Planners-03-State-Space-Python.ipynb`
<!-- MyIA.AI.Notebooks/SymbolicAI/SmartContracts -->

- [ ] `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/00-Foundations/SC-00-Cypherpunk-Origins-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/01-Solidity-Foundation/SC-03-Solidity-Basics-Python.ipynb`

## Strate B — hors proposition v1 (112)

*Non soumise à la passe de validation. Statut BETA par défaut — verdict correct, pas une dette.
Une entrée n'entre dans le périmètre PRODUCTION que sur demande explicite (mention sur
l'Epic) ; un dossier de revue est alors préparé (T2).*

### EPF — GenAI Bachelor 3A (MSBNS3IN03) (34)

<!-- MyIA.AI.Notebooks/GenAI/Image/02-Advanced -->

- [ ] `MyIA.AI.Notebooks/GenAI/Image/01-Foundation/Image-01-5b-Edition-Image-Prompt-Iterations-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Image/02-Advanced/Image-02-2-Generation-Image-Haute-Qualite-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Image/02-Advanced/Image-02-3-Generation-Image-MMDiT-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Image/02-Advanced/Image-02-4-Z-Image-Lumina2-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Image/02-Advanced/Image-02-5-Bonsai-Image-Ternary-Python.ipynb`
<!-- MyIA.AI.Notebooks/GenAI/Audio/02-Advanced -->

- [ ] `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-01-TTS-Expressif-Controle-Emotion-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-02-Clonage-Vocal-Zero-Shot-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-03-Generation-Musicale-Autoregressive-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-04-Separation-Sources-Audio-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-05-Multi-Model-TTS-Gateway-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-06-MIDI-Generation-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-07-Generation-Chanson-Complete-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-08-Expressive-TTS-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-09-Text-to-Song-Multilingue-Python.ipynb`
<!-- MyIA.AI.Notebooks/GenAI/Video/02-Advanced -->

- [ ] `MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-1-Generation-Video-Locale-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-2-Generation-Video-Legere-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-3-Generation-Video-Multilingue-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-4-Image-to-Video-Diffusion-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-5-Video-Audio-Conjoint-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-6-Video-Architecture-Licensing-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-7-Text-to-Video-Poids-Ouverts-Python.ipynb`
<!-- MyIA.AI.Notebooks/GenAI/Texte -->
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-09-Production_Patterns-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-10-Inference-LLM-Locale-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-11-Quantization-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-12-Test_Time_Scaling-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-13-Agentic_Orchestration-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-14-Persistent_Memory-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-15-Tree_of_Thoughts_Search-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-16-Scaling_Test_Time_Compute-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-17-Native_Reasoning_vs_Scaling-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-18-Semantic_Kernel_Plugins-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-19-OWUI_Orchestration-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-20-OWUI_Native_API-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/GenAI/Texte/Texte-21-LoRA_FineTuning-Python.ipynb`

### ECE IA Finance Ing4 + Partner Algo Trading QuantConnect (18)

<!-- MyIA.AI.Notebooks/QuantConnect/Python -->

- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-22-Deep-Learning-LSTM-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-23-State-Space-Models-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-24-Autoencoders-Anomaly-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-25-Reinforcement-Learning-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-26-LLM-Trading-Signals-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-27-Production-Deployment-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-28-Market-Regime-Detection-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-30-LSTM-Training-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-31-Transformer-Training-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-32-RL-DQN-Trading-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-33-RL-PPO-Trading-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-34-RL-SAC-A2C-Trading-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-35-RL-Portfolio-Construction-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-27b-PaperTrading-Binance-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-27c-PaperTrading-IBKR-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Outils-01-Dataset-Workflow-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/research/QC-Py-Research-01-Classification-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/QuantConnect/Python/research/QC-Py-Research-02-LSTM-Python.ipynb`

### EPITA — IA Symbolique (60)

<!-- MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis -->

- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-07-Orchestration-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-08-Capstone-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-06-JTMS/Argumentation-06-JTMS-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-08-ExecutionRestitutionSurete/Argumentation-08e-Argument-Profile-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-02b-Argumentum-Cards-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-03-Dung-AF-Semantics-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-08-ExecutionRestitutionSurete/Argumentation-08b-Executor-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-05c-Formal-Richness-Matrix-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-05b-Multi-Backend-Routing-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argument_Analysis_Ontology_AIF.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argument_Analysis_Ontology_CrossLinks.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argument_Analysis_Ontology_Virtues.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-03c-Ranking-Semantics-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-08-ExecutionRestitutionSurete/Argumentation-08d-Restitution-3-Actes-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-08-ExecutionRestitutionSurete/Argumentation-08c-UI-Configuration-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-03b-Value-Based-AF-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/groupe-I2-contre-arguments-aspic/I2_Contre_arguments_ASPIC.ipynb`
<!-- MyIA.AI.Notebooks/SymbolicAI/Tweety -->

- [ ] `MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-04-Aspic-CSharp.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-04-Belief-Revision-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-05-Abstract-Argumentation-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-06-Structured-Argumentation-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-08-Agent-Dialogues-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-09-Preferences-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-10-MLN-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-11-Causal-Python.ipynb`
<!-- MyIA.AI.Notebooks/SymbolicAI/Lean -->

- [ ] `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-04-Quantifiers-Lean.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-05-Tactics-Lean.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-06-Mathlib-Essentials-Lean.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-07-LLM-Integration-Lean-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-08-Agentic-Proving-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-09-SK-Multi-Agents-Lean-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-10-LeanDojo-Lean-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-11-TorchLean-Lean.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-12-Sensitivity-Theorem-Lean-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/Lean-13-Kochen-Specker-Lean-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-14-Finiteness-Derivatives-Lean-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/GROTH-02-Tribut-Python.ipynb`
  <!-- KNOTS-01 et KNOTS-02 : la serie Noeuds est rangee sous SciencesCalcul/Mathematiques/Noeuds depuis l'issue #29533 -->
- [ ] `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-01-Conway-Proofs-Lean-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-02-Invariants-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch/Search-03e-AStar-Optimality-Lean-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-01-Sendov-Lean-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-02-Tao-Lean-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-03-PFR-Lean.ipynb`
- [ ] `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/MIMO-02-Detection-Flips-Lean-Python.ipynb`
<!-- MyIA.AI.Notebooks/SymbolicAI/SemanticWeb -->

- [ ] `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-04-SPARQL-CSharp.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-05-LinkedData-CSharp.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-06-RDFS-CSharp.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-07-OWL-CSharp.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-08-SHACL-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-09-JSONLD-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-10-RDFStar-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-11-KnowledgeGraphs-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-12-GraphRAG-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-13-Reasoners-Python.ipynb`
<!-- MyIA.AI.Notebooks/SymbolicAI/Planners -->

- [ ] `MyIA.AI.Notebooks/SymbolicAI/Planners/02-Classical/Planners-04-Fast-Downward-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Planners/02-Classical/Planners-05-Heuristics-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/Planners/02-Classical/Planners-06-Domains-Python.ipynb`
<!-- MyIA.AI.Notebooks/SymbolicAI/SmartContracts -->

- [ ] `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/01-Solidity-Foundation/SC-04-Functions-State-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/01-Solidity-Foundation/SC-05-Inheritance-Python.ipynb`
- [ ] `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/01-Solidity-Foundation/SC-06-Errors-Events-Python.ipynb`

## Séries hors périmètre — justification en une ligne

Chaque série non recensée ci-dessus, et pourquoi (contestable sur l'Epic sans rouvrir le dossier) :

| Série | Pourquoi hors périmètre v1 |
|-------|----------------------------|
| `ML/` (ML.NET) | cursus .NET non rattaché aux 4 écoles in-scope ; le ML enseigné passe par QC-Py (ECE) et GenAI (EPF) |
| `Search/Part4-Metaheuristics/` | au-delà du programme PrCon — Part1+Part2 couvrent le cours référencé |
| `Search/Part3-Cas-pratiques/`, `Search/MetaGeneticSharp/` | applications dérivées non citées par le calendrier des cours |
| `Sudoku/` | série .NET autonome, non rattachée à un cours du calendrier |
| `Probas/` (Infer.NET) | idem — non rattachée à une des 4 écoles |
| `GameTheory/` | les preuves Lean associées sont du code (i18n #4980), non des notebooks à signer ; les `.ipynb` ne sont pas cités nommément par le calendrier |
| `IIT/` (PyPhi) | non rattaché à un cours du calendrier |
| `ML/ApprentissageParRenforcement/`, `CaseStudies/`, `GenAI/FallacyDetection/`, `cross-series/` | hors des 4 écoles in-scope (FallacyDetection descendu dans GenAI/ via tranche 1 #13581, 2026-08-30) |
| `QuantConnect/` hors `Python/` (C#, partner-course, ML-Training-Pipeline, projects, kelly_lean) | le cours ECE/partner suit la série Python ; le reste est outillage/projets, non enseigné en cours |
| `SymbolicAI/Planners/03-Advanced/`, `04-NeuroSymbolic/` | au-delà des 2 sous-séries scoping EPITA-IS (TP = tête de série) |
| `SymbolicAI/SmartContracts/02-*/` à `06-*/` | idem — scoping EPITA-IS limité à `00-Foundations` + `01-Solidity-Foundation` |
| `SymbolicAI/Z3.Linq/` | fork externe non tracké (submodule) |

## Strate C — exclus mécaniques (81)

Non candidats par règle (aucune action attendue ; réintégration = demande explicite
sur l'Epic). Comptes par catégorie :

- `EXCL-JUMEAU` : 42
- `EXCL-VARIANTE` : 33
- `SETUP` : 6

***

*Dérivé mécaniquement depuis le disque (worktree frais `origin/main`) le 2026-08-16.
Source du calendrier : [docs/reference/teaching-context.md](../reference/teaching-context.md) — à jour 2026-08-08.
La validation en une passe fige la strate A ; les ajustements ultérieurs passent par l'Epic.*
