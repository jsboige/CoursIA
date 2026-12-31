# Comparaison DlxLib / moteur DLX du depot

- DlxLib : version 1.3.0.0, runtime v4.0.30319 | framework 4.0.30319.42000 | process DlxBenchmark
- Machine : 6.2.9200.0 | 20 cpu logiques | x64
- Python : CPython 3.13.3
- Protocole : 3 repetitions mesurees, 1 echauffement(s), mediane retenue

| Instance | Solutions (DlxLib / Python) | Encodage ms (DlxLib / Python) | Resolution ms (DlxLib / Python) | Temoin | Comptages d'accord | Solutions identiques |
|---|---|---|---|---|---|---|
| knuth | 1 / 1 | 0.003 / 0.008 | 0.011 / 0.032 | force brute : 1 | oui | oui |
| readme_dlxlib | 3 / 3 | 0.001 / 0.006 | 0.009 / 0.021 | force brute : 3 | oui | oui |
| s4_unique | 1 / 1 | 0.006 / 0.123 | 0.034 / 0.134 | force brute : 1 | oui | oui |
| s4_multi | 288 / 288 | 0.013 / 1.229 | 2.172 / 10.575 | force brute : 288 | oui | oui |
| s4_none | 0 / 0 | 0.003 / 0.093 | 0.012 / 0.045 | force brute : 0 | oui | oui |
| p9x9_sudoku_top95_0 | 1 / 1 | 0.309 / 13.857 | 1.810 / 10.408 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_top95_1 | 1 / 1 | 0.249 / 7.780 | 1.732 / 9.075 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_top95_2 | 1 / 1 | 0.250 / 7.311 | 1.368 / 4.716 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_hardest_0 | 1 / 1 | 0.229 / 11.991 | 0.975 / 2.814 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_hardest_1 | 1 / 1 | 0.197 / 9.949 | 1.244 / 11.549 | encodeur du depot : 1 | oui | oui |

Les temps sont exprimes en millisecondes et medianes sur les repetitions mesurees.
L'encodage est mesure separement de la resolution dans les deux moteurs.
