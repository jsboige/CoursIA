# Tableau de santé du dépôt — snapshot dérivé du catalogue

> Snapshot statique généré depuis `COURSE_CATALOG.generated.json` (date catalogue : **2026-12-04**).
> Ce fichier **n'est pas maintenu à la main** : il est dérivé du catalogue (acceptance #4 de #4210).
> Pour le régénérer : `python scripts/notebook_tools/generate_health_dashboard.py`.

**2252** notebooks référencés au catalogue.

## État global

| Statut | Count | % |
|--------|-------|---|
| READY | 2001 | 88.9% |
| DEMO | 249 | 11.1% |
| BROKEN | 2 | 0.1% |

## Exigences d'environnement (badges)

| Exigence | Notebooks concernés |
|----------|---------------------|
| **local** (exécutable sans GPU/cloud/WSL) | 1467 |
| WSL requis | 256 |
| GPU requis | 237 |
| Cloud requis (QC / GenAI Docker) | 140 |
| API key requise | 255 |

## Distribution par série

| Série | READY | DEMO | BROKEN | Total | % READY |
|-------|-------|------|--------|-------|---------|
| CaseStudies | 9 | 0 | 0 | 9 | 100% |
| GameTheory | 239 | 2 | 0 | 241 | 99% |
| GenAI | 199 | 156 | 2 | 357 | 56% |
| IIT | 130 | 6 | 0 | 136 | 96% |
| InformationCalcul | 120 | 7 | 0 | 127 | 94% |
| ML | 146 | 20 | 0 | 166 | 88% |
| NLP | 21 | 0 | 0 | 21 | 100% |
| Physique | 69 | 0 | 0 | 69 | 100% |
| Probas | 105 | 2 | 0 | 107 | 98% |
| QuantConnect | 98 | 38 | 0 | 136 | 72% |
| RL | 51 | 5 | 0 | 56 | 91% |
| SciencesCalcul | 8 | 0 | 0 | 8 | 100% |
| Search | 225 | 2 | 0 | 227 | 99% |
| Sudoku | 56 | 1 | 0 | 57 | 98% |
| SymbolicAI | 519 | 6 | 0 | 525 | 99% |
| cross-series | 6 | 4 | 0 | 10 | 60% |

## Kernels

| Kernel | Count |
|--------|-------|
| Python 3 | 1158 |
| .NET (C#) | 589 |
| Rust | 119 |
| Python 3 (ipykernel) | 84 |
| Lean 4 (WSL) | 68 |
| Python3 | 58 |
| Python (coursia-ml-training) | 21 |
| .Net-Csharp | 17 |
| Python 3 (coursia-ml-training) | 15 |
| coursia-ml-training | 11 |
| unknown | 10 |
| Python 3 (WSL) | 6 |
| Python 3 (PyPhi/IIT) | 5 |
| Python 3 (venv projet) | 5 |
| Python 3.13.x (CPython canonique serie Lean) | 5 |
| Python 3.9 (PyPhi/IIT) | 4 |
| .NET C# | 3 |
| Coursia ML Training | 3 |
| Python 3.13 (ict) | 3 |
| Python 3 (arviz 1.1 / pymc 6.3) | 3 |
| Lean 4 (WSL, linear-build) | 3 |
| Python 3.13.x (CPython canonique série Lean) | 3 |
| Python 3.13.15 (CPython canonique serie Lean) | 3 |
| Python (GameTheory WSL + OpenSpiel) | 2 |
| Python 3.10 (gsplat) | 2 |
| base | 2 |
| Python 3 (coursia2) | 2 |
| Python 3 (coursia-canonical) | 2 |
| Python 3 (pyphi) | 2 |
| Lean 4 (WSL, percolation) | 2 |
| Lean 4 | 2 |
| .venv | 2 |
| Python 3 (c820) | 1 |
| Lean (WSL) | 1 |
| rust | 1 |
| Python 3 (WSL + RVC) | 1 |
| coursia-genai-audio | 1 |
| Coursia-Genai-Audio | 1 |
| Python (dia-tts) | 1 |
| pipecat-kokoro | 1 |
| Python 3 (mert2-gpu) | 1 |
| Python (sheetsage2-gpu) | 1 |
| Python (basicpitch-t4) | 1 |
| Python 3 (PyTorch) | 1 |
| Python 3 (coursia-sae) | 1 |
| Python 3 (venv) | 1 |
| Ict-Py313 | 1 |
| Python 3 (py310-gpu) | 1 |
| pyphi | 1 |
| Python 3.13 (coursia-py313) | 1 |
| .NET | 1 |
| Python 3.11 (coursia-drift) | 1 |
| Coursia-Ml-Training | 1 |
| Py310-Gpu | 1 |
| Python 3 (CoursIA venv) | 1 |
| Python 3 (PyMC 3.11) | 1 |
| Python 3 (CoursIA-2) | 1 |
| Foundation-Py-Default | 1 |
| .venv (3.14.3) | 1 |
| .NET(C#) | 1 |
| Python 3.13 (coursia-py313, argumentation) | 1 |
| Lean 4 (WSL, grothendieck-16200) | 1 |
| Python 3 (leandojo-v2) | 1 |
| Lean 4 (WSL, conway-build) | 1 |
| Python 3.11 (po-2028) | 1 |
| .venv (3.12.3) | 1 |
| cours-ia | 1 |
| Python 3 (SC-16 Concrete, WSL) | 1 |
| Python 3 (smartcontracts) | 1 |
| Python (difflogic-sl12) | 1 |

## BROKEN (2 — à traiter en priorité)

| Série | Notebook | Maturité | Dernière validation |
|-------|----------|----------|---------------------|
| GenAI | Notebook de travail | TEMPLATE | 2026-12-02 |
| GenAI | Notebook de travail | TEMPLATE | 2026-12-02 |

## Voir aussi

- [Catalogue source](../../COURSE_CATALOG.generated.md) — données brutes régénérées par `catalog-cron.yml`.
- See #4210 (onboarding/packaging, acceptance #4).
- See #4208 (CoursIA → référence publique).
