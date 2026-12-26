# Tableau de santé du dépôt — snapshot dérivé du catalogue

> Snapshot statique généré depuis `COURSE_CATALOG.generated.json` (date catalogue : **2026-12-26**).
> Ce fichier **n'est pas maintenu à la main** : il est dérivé du catalogue (acceptance #4 de #4210).
> Pour le régénérer : `python scripts/notebook_tools/generate_health_dashboard.py`.

**2911** notebooks référencés au catalogue.

## État global

| Statut | Count | % |
|--------|-------|---|
| READY | 2592 | 89.0% |
| DEMO | 317 | 10.9% |
| BROKEN | 2 | 0.1% |

## Exigences d'environnement (badges)

| Exigence | Notebooks concernés |
|----------|---------------------|
| **local** (exécutable sans GPU/cloud/WSL) | 2049 |
| WSL requis | 237 |
| GPU requis | 267 |
| Cloud requis (QC / GenAI Docker) | 185 |
| API key requise | 290 |

## Distribution par série

| Série | READY | DEMO | BROKEN | Total | % READY |
|-------|-------|------|--------|-------|---------|
| CaseStudies | 10 | 1 | 0 | 11 | 91% |
| GameTheory | 290 | 29 | 0 | 319 | 91% |
| GenAI | 321 | 60 | 2 | 383 | 84% |
| IIT | 167 | 17 | 0 | 184 | 91% |
| ML | 273 | 19 | 0 | 292 | 93% |
| NLP | 23 | 0 | 0 | 23 | 100% |
| Probas | 124 | 6 | 0 | 130 | 95% |
| QuantConnect | 156 | 25 | 0 | 181 | 86% |
| SciencesCalcul | 451 | 70 | 0 | 521 | 87% |
| Search | 227 | 30 | 0 | 257 | 88% |
| Sudoku | 53 | 13 | 0 | 66 | 80% |
| SymbolicAI | 488 | 41 | 0 | 529 | 92% |
| cross-series | 9 | 6 | 0 | 15 | 60% |

## Kernels

| Kernel | Count |
|--------|-------|
| Python 3 | 1252 |
| .NET (C#) | 690 |
| Rust | 417 |
| Python3 | 140 |
| Python 3 (ipykernel) | 86 |
| Lean 4 (WSL) | 71 |
| .Net-Csharp | 49 |
| Python 3.13 (coursia-argumentanalysis, ArgumentAnalysis) | 39 |
| Python (coursia-ml-training) | 21 |
| Python 3 (coursia-ml-training) | 15 |
| coursia-ml-training | 13 |
| Python 3 (WSL) | 6 |
| Python 3.13.x (CPython canonique serie Lean) | 6 |
| Python 3 (PyPhi/IIT) | 5 |
| Python 3 (venv projet) | 5 |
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
| C# | 2 |
| Lean 4 (WSL, percolation) | 2 |
| Python 3 (coursia-canonical) | 2 |
| Python 3 (pyphi) | 2 |
| Coursia-Argumentanalysis | 2 |
| Python 3 (clipspy FuzzyCLIPS #31476) | 2 |
| Lean 4 | 2 |
| .venv | 2 |
| Python 3 (c820) | 1 |
| Lean (WSL) | 1 |
| rust | 1 |
| CoursIA MAF | 1 |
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
| Python 3.10 (coursia-ml-training-py310) | 1 |
| Python 3 (coursia-sae) | 1 |
| Python 3 (venv) | 1 |
| Ict-Py313 | 1 |
| Python 3.13 (ICT) | 1 |
| Python 3.13 (ml313-cuda) | 1 |
| Python 3 (py310-gpu) | 1 |
| pyphi | 1 |
| Python (difflogic-sl12) | 1 |
| Coursia-Ml-Training | 1 |
| Python 3.11 (coursia-drift) | 1 |
| Py310-Gpu | 1 |
| Python 3 (CoursIA venv) | 1 |
| Python 3 (PyMC 3.11) | 1 |
| Python 3 (CoursIA-2) | 1 |
| Foundation-Py-Default | 1 |
| Python 3.13 (coursia-py313) | 1 |
| .NET | 1 |
| .venv (3.14.3) | 1 |
| .NET(C#) | 1 |
| Python3-Wsl | 1 |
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
