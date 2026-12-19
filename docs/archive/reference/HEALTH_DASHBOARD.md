# Tableau de santé du dépôt — snapshot dérivé du catalogue

> Snapshot statique généré depuis `COURSE_CATALOG.generated.json` (date catalogue : **2026-12-19**).
> Ce fichier **n'est pas maintenu à la main** : il est dérivé du catalogue (acceptance #4 de #4210).
> Pour le régénérer : `python scripts/notebook_tools/generate_health_dashboard.py`.

**2527** notebooks référencés au catalogue.

## État global

| Statut | Count | % |
|--------|-------|---|
| READY | 2281 | 90.3% |
| DEMO | 244 | 9.7% |
| BROKEN | 2 | 0.1% |

## Exigences d'environnement (badges)

| Exigence | Notebooks concernés |
|----------|---------------------|
| **local** (exécutable sans GPU/cloud/WSL) | 1696 |
| WSL requis | 278 |
| GPU requis | 248 |
| Cloud requis (QC / GenAI Docker) | 142 |
| API key requise | 273 |

## Distribution par série

| Série | READY | DEMO | BROKEN | Total | % READY |
|-------|-------|------|--------|-------|---------|
| CaseStudies | 9 | 1 | 0 | 10 | 90% |
| GameTheory | 250 | 23 | 0 | 273 | 92% |
| GenAI | 309 | 58 | 2 | 369 | 84% |
| IIT | 158 | 13 | 0 | 171 | 92% |
| ML | 192 | 13 | 0 | 205 | 94% |
| NLP | 22 | 0 | 0 | 22 | 100% |
| Probas | 116 | 3 | 0 | 119 | 97% |
| QuantConnect | 124 | 14 | 0 | 138 | 90% |
| RL | 60 | 5 | 0 | 65 | 92% |
| SciencesCalcul | 268 | 39 | 0 | 307 | 87% |
| Search | 216 | 23 | 0 | 239 | 90% |
| Sudoku | 48 | 13 | 0 | 61 | 79% |
| SymbolicAI | 503 | 33 | 0 | 536 | 94% |
| cross-series | 6 | 6 | 0 | 12 | 50% |

## Kernels

| Kernel | Count |
|--------|-------|
| Python 3 | 1181 |
| .NET (C#) | 672 |
| Rust | 171 |
| Python3 | 101 |
| Python 3 (ipykernel) | 82 |
| Lean 4 (WSL) | 69 |
| .Net-Csharp | 46 |
| Python 3.13 (coursia-argumentanalysis, ArgumentAnalysis) | 38 |
| Python (coursia-ml-training) | 21 |
| Python 3 (coursia-ml-training) | 15 |
| coursia-ml-training | 12 |
| Python 3 (WSL) | 6 |
| unknown | 5 |
| Python 3 (PyPhi/IIT) | 5 |
| Python 3 (venv projet) | 5 |
| Python 3.13.x (CPython canonique serie Lean) | 5 |
| Python 3.9 (PyPhi/IIT) | 4 |
| Python3-Lean | 4 |
| Python 3.13.x (CPython canonique série Lean) | 4 |
| .NET C# | 3 |
| Coursia ML Training | 3 |
| Python 3.13 (ict) | 3 |
| Python 3 (arviz 1.1 / pymc 6.3) | 3 |
| Lean 4 (WSL, linear-build) | 3 |
| Python 3.13.15 (CPython canonique serie Lean) | 3 |
| Python (GameTheory WSL + OpenSpiel) | 2 |
| Python 3.10 (gsplat) | 2 |
| base | 2 |
| Python 3 (coursia2) | 2 |
| Lean 4 (WSL, percolation) | 2 |
| Python 3 (coursia-canonical) | 2 |
| Python 3 (pyphi) | 2 |
| Python 3 (clipspy FuzzyCLIPS #31476) | 2 |
| Lean 4 | 2 |
| .venv | 2 |
| Python 3 (c820) | 1 |
| Lean (WSL) | 1 |
| rust | 1 |
| Python (dia-tts) | 1 |
| Python 3.10 (acestep) | 1 |
| Python 3 (WSL + RVC) | 1 |
| coursia-genai-audio | 1 |
| Coursia-Genai-Audio | 1 |
| pipecat-kokoro | 1 |
| Python 3 (mert2-gpu) | 1 |
| Python (sheetsage2-gpu) | 1 |
| Python (basicpitch-t4) | 1 |
| Python 3 (PyTorch) | 1 |
| Python 3 (coursia-sae) | 1 |
| Python 3 (venv) | 1 |
| Ict-Py313 | 1 |
| Python 3.13 (ICT) | 1 |
| Python 3.13 (ml313-cuda) | 1 |
| Python 3 (py310-gpu) | 1 |
| pyphi | 1 |
| Python (difflogic-sl12) | 1 |
|  .Net-Csharp | 1 |
| Python 3.11 (coursia-drift) | 1 |
| Coursia-Ml-Training | 1 |
| Py310-Gpu | 1 |
| Python 3 (CoursIA venv) | 1 |
| Python 3 (PyMC 3.11) | 1 |
| Python 3 (CoursIA-2) | 1 |
| Foundation-Py-Default | 1 |
| Dotnet-Csharp | 1 |
| Python 3.13 (coursia-py313) | 1 |
| .NET | 1 |
| C# | 1 |
| .venv (3.14.3) | 1 |
| .NET(C#) | 1 |
| Coursia-Argumentanalysis | 1 |
| Lean 4 (WSL, grothendieck-16200) | 1 |
| Python 3 (leandojo-v2) | 1 |
| Lean 4 (WSL, conway-build) | 1 |
| .venv (3.12.3) | 1 |
| cours-ia | 1 |
| Python 3 (SC-16 Concrete, WSL) | 1 |
| Python 3 (smartcontracts) | 1 |

## BROKEN (2 — à traiter en priorité)

| Série | Notebook | Maturité | Dernière validation |
|-------|----------|----------|---------------------|
| GenAI | Notebook de travail | TEMPLATE | 2026-12-18 |
| GenAI | Notebook de travail | TEMPLATE | 2026-12-18 |

## Voir aussi

- [Catalogue source](../../COURSE_CATALOG.generated.md) — données brutes régénérées par `catalog-cron.yml`.
- See #4210 (onboarding/packaging, acceptance #4).
- See #4208 (CoursIA → référence publique).
