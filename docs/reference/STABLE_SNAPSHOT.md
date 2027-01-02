# STABLE_SNAPSHOT.md — Notebook Execution Forensic Audit

> REFERENCE — vivante — dernière révision 2027-01-01

Révision de **forme** : la seule ligne du tableau des renommages a été actualisée (`research_archive.ipynb` → `QCPartner-01-Research-Archive-Python.ipynb`, provenance conservée). Les **données de l'instantané** — dates, SHA, comptes de cellules — restent celles du relevé du 2026-07-17 (`d8ea11a`) : aucune ré-exécution n'a été faite sur ces carnets.

**Date**: 2026-07-17
**SHA**: `d8ea11a` (HEAD main)
**Tool**: `python scripts/notebook_tools/forensic_scan.py --with-git --json-out`
**Total notebooks scanned**: 934

---

## Executive Summary

| Category | Count | % | Status |
|----------|-------|---|--------|
| **A_ALL_EXEC_OK** | 869 | 93.0% | Healthy |
| **B_PARTIAL_EXEC** | 28 | 3.0% | Needs attention |
| **C_NEVER_EXECUTED** | 10 | 1.1% | Critical |
| **D_HAS_ERRORS** | 2 | 0.2% | Critical |
| **REFERENCE** | 25 | 2.7% | Expected |

**Actionable issues**: 40 notebooks (4.3%) across B/C/D categories.

---

## Per-Series Breakdown

| Series | Total | A (OK) | B (Partial) | C (Never) | D (Errors) | Ref | Health |
|--------|-------|--------|-------------|-----------|------------|-----|--------|
| **CaseStudies** | 6 | 6 | 0 | 0 | 0 | 0 | 100.0% |
| **GameTheory** | 55 | 55 | 0 | 0 | 0 | 0 | 100.0% |
| **GenAI** | 144 | 144 | 0 | 0 | 0 | 0 | 100.0% |

> **Note (issue #8050)** : GenAI = 144 inclut 3 notebooks `examples/` (`history-geography`, `literature-visual`, `science-diagrams`) présents dans le forensic scan mais **exclus du catalogue curé par design** (`EXCLUDE_PEDAGOGICAL = {..., "examples", ...}`, cf `scripts/notebook_tools/generate_catalog.py` ligne 39). Catalogue GenAI curé = 141 ; écart 144−141 = 3 = exclusions catalogue par design, **pas du drift**. Détail (historique, **archivé 2026-08-08**) : `docs/archive/reference/notebook-counts-reconciliation.md`.
| **IIT** | 31 | 31 | 0 | 0 | 0 | 0 | 100.0% |
| **ML** | 46 | 46 | 0 | 0 | 0 | 0 | 100.0% |
| **Probas** | 58 | 58 | 0 | 0 | 0 | 0 | 100.0% |
| **QuantConnect** | 204 | 142 | 27 | 9 | 1 | 25 | 69.6% |
| **RL** | 17 | 17 | 0 | 0 | 0 | 0 | 100.0% |
| **Search** | 114 | 114 | 0 | 0 | 0 | 0 | 100.0% |
| **Sudoku** | 36 | 36 | 0 | 0 | 0 | 0 | 100.0% |
| **SymbolicAI** | 222 | 220 | 1 | 0 | 1 | 0 | 99.1% |
| **TOP** | 1 | 0 | 0 | 1 | 0 | 0 | 0.0% |

### Précision sur le relevé GenAI de juillet 2026

Le [détail archivé de l'instantané GenAI](../archive/STABLE_SNAPSHOT_GENAI.md) donne, pour la même révision `d8ea11a`, le décompte historique suivant :

| Mesure du relevé | Valeur |
|---|---:|
| Carnets | 144 |
| Cellules de code | 1 795 |
| Cellules sans sortie enregistrée | 247 |

Les carnets sont classés `A_ALL_EXEC_OK` dans ce relevé : cela signifie que leurs cellules de code portent un compteur d'exécution et qu'aucune sortie d'erreur n'a été comptée, non que chaque cellule a produit une sortie utile ou que les services externes ont été validés. La nature des cellules sans sortie n'est pas établie individuellement par ce total ; le document source demande leur examen.

Ces chiffres décrivent uniquement l'état relevé le 17 juillet 2026 ; ils ne sont pas une mesure de la couverture actuelle.

---

## C_NEVER_EXECUTED (10 notebooks) — At least one cell with `execution_count: null`

| Notebook | Series | Last commit |
|----------|--------|-------------|
| `MyIA.AI.Notebooks/GradeBook.ipynb` | TOP | 2026-03-23 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-03b-RiskParity-Composite-Python.ipynb` | QuantConnect | 2026-07-12 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-12-SectorRotation-Momentum-Python.ipynb` | QuantConnect | 2026-07-12 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-04-MeanReversion-Python.ipynb` | QuantConnect | 2026-07-12 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-11-RegimeSwitching-Python.ipynb` | QuantConnect | 2026-07-12 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-06-PCA-StatArb-Python.ipynb` | QuantConnect | 2026-07-12 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-13-VolTargeting-Python.ipynb` | QuantConnect | 2026-07-12 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-07-TemporalCNN-Python.ipynb` | QuantConnect | 2026-07-12 |
| `MyIA.AI.Notebooks/QuantConnect/projects/Research-Executor/runner.ipynb` | QuantConnect | 2026-06-01 |
| `MyIA.AI.Notebooks/QuantConnect/research/QCResearch-16-M12-HAR-RV-J-Minute-Python.ipynb` | QuantConnect | 2026-06-28 |

---

## D_HAS_ERRORS (2 notebooks) — At least one error output

| Notebook | Series | n_err/n_code | Last commit |
|----------|--------|--------------|-------------|
| `MyIA.AI.Notebooks/QuantConnect/partner-course-quant-trading/examples/Crypto-MultiCanal/QCPartner-01-Research-Archive-Python.ipynb` (ex-`research_archive.ipynb`, renommé le 2026-12-21) | QuantConnect | 13/33 | 2026-07-16 |
| `MyIA.AI.Notebooks/SymbolicAI/_archive/Tweety.ipynb` | SymbolicAI | 1/34 | 2026-06-22 |

---

## B_PARTIAL_EXEC (28 notebooks) — Some cells executed but not all

| Notebook | Series | n_exec/n_code | Last commit |
|----------|--------|---------------|-------------|
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-18-ML-Features-Engineering-Python.ipynb` | QuantConnect | 22/25 | 2026-07-03 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-19-ML-Supervised-Classification-Python.ipynb` | QuantConnect | 24/27 | 2026-07-12 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-30-LSTM-Training-Python.ipynb` | QuantConnect | 16/19 | 2026-07-12 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-31-Transformer-Training-Python.ipynb` | QuantConnect | 14/17 | 2026-07-12 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-35-RL-Portfolio-Construction-Python.ipynb` | QuantConnect | 5/9 | 2026-07-12 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-27b-PaperTrading-Binance-Python.ipynb` | QuantConnect | 10/12 | 2026-07-14 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-27c-PaperTrading-IBKR-Python.ipynb` | QuantConnect | 9/12 | 2026-07-14 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-01-FinBERT-Sentiment-Python.ipynb` | QuantConnect | 6/9 | 2026-07-02 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-02-ML-Classification-Python.ipynb` | QuantConnect | 3/6 | 2026-07-02 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-10-RL-DQN-Trading-Python.ipynb` | QuantConnect | 2/5 | 2026-06-27 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Cloud-05-MLP-Forecasting-Python.ipynb` | QuantConnect | 2/5 | 2026-07-02 |
| `MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-Outils-01-Dataset-Workflow-Python.ipynb` | QuantConnect | 11/14 | 2026-07-15 |
| `MyIA.AI.Notebooks/QuantConnect/projects/BTC-ML/quantbook.ipynb` | QuantConnect | 3/11 | 2026-07-02 |
| `MyIA.AI.Notebooks/QuantConnect/projects/CSharp-BTC-MACD-ADX/Research.ipynb` | QuantConnect | 18/21 | 2026-04-21 |
| `MyIA.AI.Notebooks/QuantConnect/projects/Crypto-MultiCanal/quantbook.ipynb` | QuantConnect | 2/10 | 2026-07-02 |
| `MyIA.AI.Notebooks/QuantConnect/projects/DL-LSTM/quantbook.ipynb` | QuantConnect | 10/12 | 2026-06-02 |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-DeepLearning/quantbook.ipynb` | QuantConnect | 10/12 | 2026-06-02 |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-HeadShoulders-CNN/research.ipynb` | QuantConnect | 5/6 | 2026-06-02 |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-TextClassification/quantbook.ipynb` | QuantConnect | 4/14 | 2026-05-12 |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-XGBoost/quantbook.ipynb` | QuantConnect | 1/11 | 2026-06-02 |
| `MyIA.AI.Notebooks/QuantConnect/projects/Multi-Layer-EMA/research.ipynb` | QuantConnect | 2/6 | 2026-06-02 |
| `MyIA.AI.Notebooks/QuantConnect/projects/PairsTrading/quantbook.ipynb` | QuantConnect | 3/7 | 2026-05-12 |
| `MyIA.AI.Notebooks/QuantConnect/projects/RL-Portfolio/quantbook.ipynb` | QuantConnect | 3/10 | 2026-07-02 |
| `MyIA.AI.Notebooks/QuantConnect/projects/Research-Executor/QCExecutor-03-Defensive-ETF-Rotation-Python.ipynb` | QuantConnect | 1/5 | 2026-06-02 |
| `MyIA.AI.Notebooks/QuantConnect/projects/Research-Executor/QCExecutor-04-Long-Short-Harvest-Python.ipynb` | QuantConnect | 2/4 | 2026-06-01 |
| `MyIA.AI.Notebooks/QuantConnect/projects/Research-Executor/QCExecutor-05-Macro-Factor-Rotation-Python.ipynb` | QuantConnect | 2/4 | 2026-06-01 |
| `MyIA.AI.Notebooks/QuantConnect/projects/VIX-TermStructure/quantbook.ipynb` | QuantConnect | 2/10 | 2026-06-02 |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/groupe-I2-contre-arguments-aspic/I2_Contre_arguments_ASPIC.ipynb` | SymbolicAI | 23/25 | 2026-07-16 |

---

## References

- `scripts/notebook_tools/forensic_scan.py` — scan source
- [CLAUDE.md §H.7](../../CLAUDE.md) — Plan P0-P4 cycle perpétuel (P4 = monthly regen)
- Previous snapshot: see `docs/archive/STABLE_SNAPSHOT.md`

