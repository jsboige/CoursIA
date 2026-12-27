---
paths: "{MyIA.AI.Notebooks/GameTheory/**/*,MyIA.AI.Notebooks/SymbolicAI/Lean/**/*}"
---

# WSL Kernel Rules

**Detail deporte** : [docs/wsl-kernels-detail.md](../../docs/reference/wsl-kernels-detail.md) — issues/paths/heredoc, architecture kernel Lean 4, setup consolide (`scripts/lean/setup_lean4_all.py`, #1618), commandes de diagnostic, incident 2026-05-27.

## Regles HARD

- **GameTheory/Lean Python notebooks** : utiliser `scripts/notebook_tools/wsl_papermill.py` (papermill execute INSIDE WSL, evite la frontiere cross-OS).
- **.NET Interactive notebooks** : Papermill avec kernel `.net-csharp` prefere (verifie SW-3, 50/50 cells, cf [notebook-conventions.md](notebook-conventions.md)) ; il execute le carnet de bout en bout, cellules `#!import` comprises (mesure 2026-12-22 : 14 cellules `#!import` sur 745 carnets `.net-csharp`, aucune en erreur, 3 portant `papermill.status = completed` avec des sorties reelles) ; le MCP Jupyter cell-by-cell (Windows-side) sert a la mise au point interactive, il n'est jamais le chemin de re-execution d'un carnet .NET.
- **Cold start .NET Interactive** : premier demarrage peut timeout (30-60s) — retry une fois avant d'escalader.
- **Lean 4 kernel (lean4-wsl)** : utiliser `--kernel lean4-wsl` avec papermill. Le wrapper Python `~/.lean4-kernel-wrapper.py` (v7) gere la conversion Windows→WSL paths, les permissions NTFS et la resolution du lake depuis le cwd d'execution. Pour un companion hors lake, passer `--cwd <lake-root>` ; sans lake resolvable, le lancement echoue visiblement. L'ancien wrapper bash `~/lean4-jupyter-wrapper.sh` est **OBSOLETE** — ne pas l'utiliser.

## Setup / diagnostic kernel Lean 4

Point d'entree unique (installe + enregistre + valide, #1618) : `python scripts/lean/setup_lean4_all.py` (`--check-wrapper` verifie que `kernel.json` pointe vers le wrapper v7 `~/.lean4-kernel-wrapper.py`, pas l'ancien bash). Architecture, commandes de diagnostic manuelles et incident 2026-05-27 : [docs/wsl-kernels-detail.md](../../docs/reference/wsl-kernels-detail.md).

## Commandes courantes

```powershell
# Execution notebooks Lean
python scripts/notebook_tools/wsl_papermill.py execute <notebook.ipynb> --kernel lean4-wsl --timeout 600 [--cwd <lake-root>]

# Execution notebooks Python
python scripts/notebook_tools/wsl_papermill.py execute <notebook.ipynb> [--timeout 300]

# Batch
python scripts/notebook_tools/wsl_papermill.py batch MyIA.AI.Notebooks/GameTheory/ --kernel lean4-wsl

# Verifier environnement
python scripts/notebook_tools/wsl_papermill.py check-env
```
