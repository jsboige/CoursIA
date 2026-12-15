# Comparaison DlxLib / moteur DLX du depot

- DlxLib : version 1.3.0.0, runtime v4.0.30319 | framework 4.0.30319.42000 | process DlxBenchmark
- Machine : 6.2.9200.0 | 16 cpu logiques | x64
- Python : CPython 3.13.16
- Protocole : 3 repetitions mesurees, 1 echauffement(s), mediane retenue

| Instance | Solutions (DlxLib / Python) | Encodage ms (DlxLib / Python) | Resolution ms (DlxLib / Python) | Temoin | Comptages d'accord | Solutions identiques |
|---|---|---|---|---|---|---|
| knuth | 3 / 3 | 0.001 / 0.012 | 0.013 / 0.044 |  | oui | oui |
| s4_unique | 1 / 1 | 0.003 / 0.221 | 0.046 / 0.219 | force brute : 1 | oui | oui |
| s4_multi | 288 / 288 | 0.018 / 0.661 | 3.140 / 26.709 | force brute : 288 | oui | oui |
| s4_none | 0 / 0 | 0.004 / 0.204 | 0.041 / 0.078 | force brute : 0 | oui | oui |
| p9x9_sudoku_top95_0 | 1 / 1 | 0.356 / 20.870 | 2.535 / 11.059 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_top95_1 | 1 / 1 | 0.369 / 21.558 | 3.750 / 20.466 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_top95_2 | 1 / 1 | 0.384 / 20.713 | 3.157 / 11.450 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_hardest_0 | 1 / 1 | 0.330 / 17.219 | 2.245 / 4.413 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_hardest_1 | 1 / 1 | 0.290 / 20.422 | 3.230 / 14.768 | encodeur du depot : 1 | oui | oui |

Les temps sont exprimes en millisecondes et medianes sur les repetitions mesurees.
L'encodage est mesure separement de la resolution dans les deux moteurs.
