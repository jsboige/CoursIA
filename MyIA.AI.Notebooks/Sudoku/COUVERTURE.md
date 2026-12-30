# Couverture des règles sur les corpus du pilote, sans recherche

Chaque grille distincte des six corpus du pilote est résolue par [`InferenceSolver`](scripts/inference_trace.py) avec les seules règles nommées de `RULE_ORDER` : aucune valeur supposée, aucun retour arrière. La trace devient un document durable ([`trace_document`](scripts/trace_document.py)) et ses pas ne sont comptés que si le document est accepté par la vérification contre l'oracle exact. Les strates viennent du manifeste d'effort committe [`Puzzles/effort_labels.csv`](Puzzles/effort_labels.csv) (protocole v2, seuil 13), jamais du résultat de l'inférence.

Mesure : 186 grilles distinctes, 186 documents acceptés, 0 refusés ; 152 résolues par les règles, 34 en arrêt résiduel ; 10101 pas comptés.

## Par strate

| Strate | Documents | Acceptés | Résolues | Arrêts résiduels | Pas |
|---|---:|---:|---:|---:|---:|
| bas | 76 | 76 | 72 | 4 | 4013 |
| haut | 88 | 88 | 62 | 26 | 4783 |
| milieu | 22 | 22 | 18 | 4 | 1305 |

## Par règle et par strate

| Regle | bas | haut | milieu | Total |
|---|---:|---:|---:|---:|
| `naked_single` | 3137 | 2810 | 797 | 6744 |
| `hidden_single` | 723 | 1074 | 257 | 2054 |
| `naked_pair` | 43 | 220 | 51 | 314 |
| `naked_triple` | 11 | 81 | 24 | 116 |
| `naked_quad` | 8 | 52 | 14 | 74 |
| `hidden_pair` | 1 | 43 | 6 | 50 |
| `hidden_triple` | 0 | 1 | 1 | 2 |
| `hidden_quad` | 0 | 1 | 0 | 1 |
| `pointing_pair` | 26 | 212 | 62 | 300 |
| `locked_claiming` | 11 | 32 | 11 | 54 |
| `x_wing` | 1 | 11 | 1 | 13 |
| `swordfish` | 4 | 2 | 1 | 7 |
| `jellyfish` | 0 | 0 | 0 | 0 |
| `finned_x_wing` | 7 | 81 | 22 | 110 |
| `finned_swordfish` | 3 | 5 | 7 | 15 |
| `skyscraper` | 0 | 0 | 0 | 0 |
| `two_string_kite` | 0 | 6 | 1 | 7 |
| `empty_rectangle` | 1 | 4 | 3 | 8 |
| `xy_wing` | 3 | 8 | 5 | 16 |
| `xyz_wing` | 3 | 7 | 2 | 12 |
| `remote_pairs` | 0 | 0 | 0 | 0 |
| `xy_chain` | 11 | 13 | 11 | 35 |
| `x_chain` | 0 | 1 | 1 | 2 |
| `simple_coloring` | 0 | 0 | 0 | 0 |
| `w_wing` | 1 | 4 | 1 | 6 |
| `unique_rectangle` | 0 | 9 | 2 | 11 |
| `hidden_rectangle` | 0 | 8 | 2 | 10 |
| `avoidable_rectangle` | 0 | 0 | 0 | 0 |
| `bug_plus_one` | 0 | 0 | 0 | 0 |
| `xor_coloring` | 2 | 9 | 2 | 13 |
| `aic` | 13 | 56 | 14 | 83 |
| `als_xz` | 4 | 32 | 7 | 43 |
| `sue_de_coq` | 0 | 1 | 0 | 1 |

Documents : 186 ; acceptes 186 ; refuses 0 ; resolues 152 ; residuelles 34 ; 10101 pas comptes.
Un compte dit combien de fois une règle est la première applicable dans `RULE_ORDER`, pas combien de fois elle s'appliquait : une règle placée après une règle plus générale peut rester à zéro sans être inutile sur ces corpus.
Règles qui ne tirent dans aucun document accepté : `jellyfish`, `skyscraper`, `remote_pairs`, `simple_coloring`, `avoidable_rectangle`, `bug_plus_one`
Source : sha256 51c3ca6ff17a230e02f79889cd3476063a24da4ed004bb7343b811b2fea1c2c8.
Généré par `scripts/coverage_report.py --write` ; fraicheur contrôlée par `--check` dans la suite Sudoku de la CI.
