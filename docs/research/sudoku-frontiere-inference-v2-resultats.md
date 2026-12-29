# Frontiere de l'inference pure sur les corpus du depot, triee par effort mesure

Resultat de `MyIA.AI.Notebooks/Sudoku/scripts/frontier_v2.py study`, protocole v2 (`docs/research/sudoku-frontiere-inference-v2-protocole.md`). Ce resultat n'est pas un test des niveaux 13 a 15 : l'echelle des quinze niveaux n'est pas dans le depot.

## Corpus

- grilles etiquetees : 186
- grilles profilees : 186
- grilles refusees par l'oracle ou la trace : 0
- grilles absentes du corpus : 0

## Strates

| Strate | Grilles | Resolues par R | Avec geste final | Mediane rank_last | Mediane support_last | Mediane collapse | Mediane tangle_last |
|---|---:|---:|---:|---:|---:|---:|---:|
| bas | 76 | 72 | 21 | 5.0 | 3.0 | 39.0 | 2.0531 |
| milieu | 22 | 18 | 18 | 14.0 | 3.0 | 42.0 | 2.5511 |
| haut | 88 | 62 | 62 | 9.0 | 2.0 | 43.0 | 2.6503 |

## Test primaire (H-W1 : rank_last)

- grilles comparees : 62 (haut) contre 21 (bas)
- medianes : 9.0 contre 5.0 ; ecart 4.0
- U = 622.0 ; p = 0.6243 (100000 permutations)
- **verdict : NON CONCLUANTE**

## Tests secondaires (correction de Holm)

| Test | p brut | p ajuste | mediane haut | mediane bas |
|---|---:|---:|---:|---:|
| H-W2 | 0.9220 | 1.0000 | 2.0 | 3.0 |
| H-collapse | 0.8889 | 1.0000 | 43.0 | 39.0 |
| H-pos | 1.0000 | 1.0000 | — | — |

H-pos : 10 grilles sur 62 ont un geste le plus lourd a la moitie du chemin ou apres (seuil 0,5).

## Lecture topologique (exploratoire, sans correction)

- tangle_last median : 2.6503 (haut) contre 2.0531 (bas) ; p = 0.0794

## Porte de faisabilite

- grilles de la strate haute resolues par R : 62
- grilles de la strate haute portant un geste final : 62 (seuil 20)
- etude declared executable : True

## Sensibilite au seuil

| Seuil | Grilles haut | Grilles bas | Ecart des medianes | p | Verdict | Porte franchie |
|---:|---:|---:|---:|---:|---|---|
| 10 | 69 | 21 | 4.0 | 0.5408 | NON CONCLUANTE | True |
| 13 | 62 | 21 | 4.0 | 0.6243 | NON CONCLUANTE | True |
| 20 | 48 | 21 | -1.0 | 0.7960 | NON CONCLUANTE | True |
| 50 | 28 | 21 | -2.0 | 0.9031 | NON CONCLUANTE | True |
| 100 | 18 | 21 | -2.0 | 0.9815 | NON CONCLUANTE | False |

## Arrets residuels de la strate haute

- 26 grille(s) de la strate haute ne sont pas resolues par les regles nommees.

| Corpus | Effort | Cases vides | Candidats | Pas | SHA-256 |
|---|---:|---:|---:|---:|---|
| Sudoku_hardest.txt | 21 | 56 | 203 | 4 | `a5e2d29d02c461f2` |
| Sudoku_hardest.txt | 15 | 57 | 212 | 2 | `edca57d2e0bf551b` |
| Sudoku_hardest.txt | 15 | 53 | 171 | 20 | `b6ce18bc2f0b325b` |
| Sudoku_top95.txt | 16 | 58 | 222 | 16 | `0facb0930fa7c02c` |
| Sudoku_top95.txt | 22 | 58 | 222 | 16 | `d1f9e4e0bb36c787` |
| Sudoku_top95.txt | 65 | 54 | 198 | 23 | `0904f3fb45243a4c` |
| Sudoku_top95.txt | 125 | 53 | 194 | 8 | `cb9588ff97d0fc91` |
| Sudoku_top95.txt | 47 | 54 | 172 | 14 | `6e0606bc60884659` |
| Sudoku_top95.txt | 27 | 53 | 199 | 20 | `c5f0e42cb54e11d9` |
| Sudoku_top95.txt | 56 | 53 | 172 | 24 | `f5a3e5bc990067b1` |
| Sudoku_top95.txt | 22 | 57 | 200 | 16 | `43a69e9ed12dceef` |
| Sudoku_top95.txt | 40 | 57 | 206 | 9 | `771f6e2d6dacfc75` |
| Sudoku_top95.txt | 31 | 53 | 196 | 20 | `c321f18e3fc24fcd` |
| Sudoku_top95.txt | 18 | 51 | 159 | 22 | `c19b3b6da7e8eab7` |
| Sudoku_top95.txt | 83 | 54 | 203 | 20 | `5935b9cb3972d630` |
| Sudoku_top95.txt | 23 | 46 | 151 | 19 | `59caf6d3f2d08531` |
| Sudoku_top95.txt | 19 | 56 | 206 | 3 | `63bbdc69406555cc` |
| Sudoku_top95.txt | 83 | 56 | 215 | 6 | `5cfcb23a3fbfeb44` |
| Sudoku_top95.txt | 20 | 54 | 197 | 9 | `bb4fa268c793df57` |
| Sudoku_top95.txt | 48 | 56 | 192 | 12 | `6727d731afa2ae5e` |
| Sudoku_top95.txt | 54 | 50 | 184 | 17 | `120f4eb7fd471a58` |
| Sudoku_top95.txt | 60 | 57 | 216 | 2 | `f124bf2546b22194` |
| Sudoku_top95.txt | 46 | 55 | 208 | 9 | `ba207b63b3318202` |
| Sudoku_top95.txt | 80 | 55 | 196 | 14 | `3d6e5fe3ea8920a1` |
| Sudoku_top95.txt | 54 | 53 | 169 | 19 | `a60db0c6a982ba54` |
| Sudoku_top95.txt | 21 | 57 | 198 | 15 | `1a6a9cdad8cdf168` |

## Conclusion

- **NON CONCLUANTE** — Test primaire H-W1 sur la frontiere definie par l'effort mesure : verdict NON CONCLUANTE.
