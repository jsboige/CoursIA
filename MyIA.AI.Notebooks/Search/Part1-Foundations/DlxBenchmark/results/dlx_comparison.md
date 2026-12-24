# Comparaison DlxLib / moteur DLX du depot

- DlxLib : version 1.3.0.0, runtime v4.0.30319 | framework 4.0.30319.42000 | process DlxBenchmark
- Machine : 6.2.9200.0 | 20 cpu logiques | x64
- Python : CPython 3.13.14
- Protocole : 3 repetitions mesurees, 1 echauffement(s), mediane retenue

| Instance | Solutions (DlxLib / Python) | Encodage ms (DlxLib / Python) | Resolution ms (DlxLib / Python) | Temoin | Comptages d'accord | Solutions identiques |
|---|---|---|---|---|---|---|
| knuth | 1 / 1 | 0.003 / 0.013 | 0.023 / 0.059 | force brute : 1 | oui | oui |
| readme_dlxlib | 3 / 3 | 0.001 / 0.011 | 0.015 / 0.037 | force brute : 3 | oui | oui |
| s4_unique | 1 / 1 | 0.004 / 0.224 | 0.058 / 0.232 | force brute : 1 | oui | oui |
| s4_multi | 288 / 288 | 0.019 / 0.824 | 3.310 / 19.144 | force brute : 288 | oui | oui |
| s4_none | 0 / 0 | 0.003 / 0.176 | 0.017 / 0.077 | force brute : 0 | oui | oui |
| p9x9_sudoku_top95_0 | 1 / 1 | 0.420 / 20.598 | 2.925 / 12.648 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_top95_1 | 1 / 1 | 0.419 / 19.102 | 3.050 / 22.272 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_top95_2 | 1 / 1 | 0.419 / 21.657 | 2.442 / 13.227 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_hardest_0 | 1 / 1 | 0.348 / 19.054 | 1.739 / 5.423 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_hardest_1 | 1 / 1 | 0.315 / 17.478 | 2.416 / 16.131 | encodeur du depot : 1 | oui | oui |

Les temps sont exprimes en millisecondes et medianes sur les repetitions mesurees.
L'encodage est mesure separement de la resolution dans les deux moteurs.
