# Comparaison DlxLib / moteur DLX du depot

- DlxLib : version 1.3.0.0, runtime v4.0.30319 | framework 4.0.30319.42000 | process DlxBenchmark
- Machine : 6.2.9200.0 | 20 cpu logiques | x64
- Python : CPython 3.13.14
- Protocole : 3 repetitions mesurees, 1 echauffement(s), mediane retenue

| Instance | Solutions (DlxLib / Python) | Encodage ms (DlxLib / Python) | Resolution ms (DlxLib / Python) | Temoin | Comptages d'accord | Solutions identiques |
|---|---|---|---|---|---|---|
| knuth | 3 / 3 | 0.001 / 0.004 | 0.007 / 0.012 |  | oui | oui |
| s4_unique | 1 / 1 | 0.004 / 0.079 | 0.023 / 0.078 | force brute : 1 | oui | oui |
| s4_multi | 288 / 288 | 0.009 / 0.249 | 1.469 / 6.014 | force brute : 288 | oui | oui |
| s4_none | 0 / 0 | 0.004 / 0.060 | 0.014 / 0.028 | force brute : 0 | oui | oui |
| p9x9_sudoku_top95_0 | 1 / 1 | 0.254 / 7.209 | 1.332 / 4.976 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_top95_1 | 1 / 1 | 0.245 / 7.530 | 1.634 / 10.574 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_top95_2 | 1 / 1 | 0.240 / 7.840 | 1.350 / 6.005 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_hardest_0 | 1 / 1 | 0.208 / 7.191 | 1.028 / 1.932 | encodeur du depot : 1 | oui | oui |
| p9x9_sudoku_hardest_1 | 1 / 1 | 0.209 / 5.698 | 2.056 / 6.435 | encodeur du depot : 1 | oui | oui |

Les temps sont exprimes en millisecondes et medianes sur les repetitions mesurees.
L'encodage est mesure separement de la resolution dans les deux moteurs.
