# Attestation Lean locale — `Sudoku.StalledUnique` (30/12/2026)

Production : lane `myia-po-2023:CoursIA-2`, tête de la PR #35570 : `f80b0cce1d`
(`feature/29197-stalledunique`). Attestation demandée par le secrétaire
(`sec2026-c0472-po2023`, relance du coordinateur c0472).

## Build

```text
$ lake build Sudoku.StalledUnique Sudoku.StalledUnique_en
Build completed successfully (8733 jobs).
LAKE_EXIT=0
```

- Outil : `Lake version 5.0.0-src+d8b1897 (Lean version 4.33.0)` (elan, WSL Ubuntu, root).
- Exécution bornée : `systemd-run --wait --pipe --collect -p MemoryMax=20G
  -p MemorySwapMax=0 -p CPUQuota=500%`, `LEAN_NUM_THREADS=5` (cœurs/4 sur 20).
- Journal complet conservé en local (scratch de la lane) ; seuls deux warnings de
  lint pré-existants sont émis (`Sudoku/Fish_en.lean:224` et `:312`, `def` propositionnel,
  hors des fichiers de cette PR). Aucune erreur, aucun `sorry` nouveau.

## Compteur de `sorry` (organe du dépôt, sur le worktree de la PR)

```text
$ python scripts/lean/count_code_sorry.py --json
MyIA.AI.Notebooks/Sudoku/sudoku_lean : files=41, naive_sorry=46,
code_sorry=0, distinct_code_sorry=0, vacuous=[]
```

Le même organe sur `origin/main` donne 39 fichiers et `distinct_code_sorry=0` :
les deux fichiers ajoutés par cette PR (`StalledUnique.lean`, `StalledUnique_en.lean`)
n'ajoutent aucun `sorry`.

## Portée

Cette attestation couvre le build et le compteur de `sorry` de la tête ci-dessus,
mesurés sur cette machine le 30/12/2026. Elle ne ré-affirme pas les énoncés du
module (solution unique, absence de naked/hidden single) — ceux-ci sont les
théorèmes compilés par le build ci-dessus.
