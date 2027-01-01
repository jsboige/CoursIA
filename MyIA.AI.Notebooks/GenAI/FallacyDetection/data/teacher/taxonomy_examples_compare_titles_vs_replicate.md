# Comparaison exemple par exemple — ancien vs nouveau rapport

## taxonomy_fr — n = 1400

- famille exacte stricte : 278/1400 (0.199) -> 273/1400 (0.195)
- famille exacte texte partage : 292/1400 (0.209) -> 288/1400 (0.206)
- signalement : 853/1400 (0.609) -> 856/1400 (0.611)
- famille stricte gagnee/seule : 33 / 38 (McNemar p = 0.6353)
- signalement gagne/seul : 44 / 41 (McNemar p = 0.8284)
- transitions : {'same': 1193, 'family A->B': 122, 'family->none': 41, 'none->family': 44}

| profondeur | n | signalement a->b | famille stricte a->b | famille texte partage a->b |
|---|---|---|---|---|
| 10 | 1 | 0/1 -> 0/1 | 0/1 -> 0/1 | 0/1 -> 0/1 |
| 2 | 21 | 16/21 -> 15/21 | 7/21 -> 4/21 | 7/21 -> 4/21 |
| 3 | 63 | 52/63 -> 52/63 | 17/63 -> 16/63 | 17/63 -> 16/63 |
| 4 | 249 | 174/249 -> 179/249 | 57/249 -> 57/249 | 59/249 -> 61/249 |
| 5 | 464 | 328/464 -> 330/464 | 100/464 -> 100/464 | 111/464 -> 110/464 |
| 6 | 294 | 167/294 -> 161/294 | 61/294 -> 59/294 | 62/294 -> 60/294 |
| 7 | 218 | 82/218 -> 84/218 | 30/218 -> 31/218 | 30/218 -> 31/218 |
| 8 | 79 | 32/79 -> 33/79 | 6/79 -> 6/79 | 6/79 -> 6/79 |
| 9 | 11 | 2/11 -> 2/11 | 0/11 -> 0/11 | 0/11 -> 0/11 |

Exemples dont la prediction change : 207

| id | langue | profondeur | famille vraie | ancien | nouveau | famille (langue) | autres familles du meme texte |
|---|---|---|---|---|---|---|---|
| 5 | fr | 5 | Insufficiency | Insufficiency | Obstruction | Insuffisance | - |
| 15 | fr | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 17 | fr | 6 | Insufficiency | Insufficiency | Influence | Insuffisance | Obstruction |
| 20 | fr | 4 | Insufficiency | Faulty reasoning | aucun sophisme | Insuffisance | - |
| 23 | fr | 5 | Insufficiency | Faulty reasoning | Influence | Insuffisance | - |
| 32 | fr | 5 | Insufficiency | Faulty reasoning | Obstruction | Insuffisance | - |
| 54 | fr | 6 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 63 | fr | 5 | Insufficiency | Influence | Obstruction | Insuffisance | - |
| 65 | fr | 5 | Insufficiency | Cheating | Misleading language | Insuffisance | - |
| 66 | fr | 4 | Insufficiency | aucun sophisme | Faulty reasoning | Insuffisance | - |
| 75 | fr | 5 | Insufficiency | Influence | aucun sophisme | Insuffisance | - |
| 77 | fr | 5 | Insufficiency | Influence | Obstruction | Insuffisance | - |
| 78 | fr | 4 | Insufficiency | Cheating | Influence | Insuffisance | - |
| 84 | fr | 4 | Insufficiency | Cheating | Influence | Insuffisance | - |
| 87 | fr | 6 | Insufficiency | Influence | aucun sophisme | Insuffisance | - |
| 89 | fr | 7 | Insufficiency | Insufficiency | Influence | Insuffisance | - |
| 95 | fr | 7 | Insufficiency | aucun sophisme | Insufficiency | Insuffisance | - |
| 98 | fr | 4 | Insufficiency | Faulty reasoning | Influence | Insuffisance | Obstruction |
| 106 | fr | 5 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 107 | fr | 5 | Insufficiency | Influence | Faulty reasoning | Insuffisance | - |
| 111 | fr | 5 | Insufficiency | Faulty reasoning | Influence | Insuffisance | - |
| 121 | fr | 5 | Insufficiency | Faulty reasoning | Obstruction | Insuffisance | Obstruction |
| 123 | fr | 6 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 128 | fr | 5 | Insufficiency | Influence | Faulty reasoning | Insuffisance | - |
| 131 | fr | 5 | Insufficiency | aucun sophisme | Misleading language | Insuffisance | - |
| 132 | fr | 4 | Insufficiency | Faulty reasoning | Influence | Insuffisance | Influence |
| 136 | fr | 5 | Insufficiency | Insufficiency | Faulty reasoning | Insuffisance | - |
| 139 | fr | 5 | Insufficiency | Insufficiency | Misleading language | Insuffisance | - |
| 140 | fr | 5 | Insufficiency | Insufficiency | Influence | Insuffisance | - |
| 143 | fr | 5 | Insufficiency | aucun sophisme | Faulty reasoning | Insuffisance | - |
| 145 | fr | 4 | Insufficiency | aucun sophisme | Insufficiency | Insuffisance | - |
| 146 | fr | 5 | Insufficiency | Misleading language | aucun sophisme | Insuffisance | - |
| 149 | fr | 5 | Insufficiency | Insufficiency | Faulty reasoning | Insuffisance | - |
| 150 | fr | 5 | Insufficiency | Influence | Faulty reasoning | Insuffisance | - |
| 156 | fr | 4 | Insufficiency | Influence | Faulty reasoning | Insuffisance | - |
| 157 | fr | 5 | Insufficiency | Obstruction | Faulty reasoning | Insuffisance | - |
| 161 | fr | 6 | Insufficiency | Influence | Faulty reasoning | Insuffisance | Cheating |
| 162 | fr | 5 | Insufficiency | Cheating | Obstruction | Insuffisance | - |
| 164 | fr | 6 | Insufficiency | Influence | Faulty reasoning | Insuffisance | - |
| 166 | fr | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 171 | fr | 6 | Insufficiency | aucun sophisme | Misleading language | Insuffisance | - |
| 174 | fr | 5 | Insufficiency | Insufficiency | aucun sophisme | Insuffisance | - |
| 178 | fr | 4 | Influence | aucun sophisme | Insufficiency | Influence | - |
| 180 | fr | 6 | Influence | Cheating | Insufficiency | Influence | - |
| 182 | fr | 5 | Influence | aucun sophisme | Cheating | Influence | - |
| 184 | fr | 4 | Influence | Faulty reasoning | Cheating | Influence | - |
| 186 | fr | 5 | Influence | aucun sophisme | Influence | Influence | - |
| 195 | fr | 7 | Influence | aucun sophisme | Influence | Influence | - |
| 196 | fr | 7 | Influence | Misleading language | aucun sophisme | Influence | - |
| 207 | fr | 6 | Influence | aucun sophisme | Influence | Influence | - |
| 214 | fr | 6 | Influence | Insufficiency | Obstruction | Influence | - |
| 220 | fr | 4 | Influence | aucun sophisme | Insufficiency | Influence | - |
| 222 | fr | 5 | Influence | Misleading language | aucun sophisme | Influence | - |
| 224 | fr | 6 | Influence | Obstruction | Influence | Influence | - |
| 225 | fr | 6 | Influence | Faulty reasoning | aucun sophisme | Influence | - |
| 226 | fr | 6 | Influence | aucun sophisme | Obstruction | Influence | - |
| 229 | fr | 6 | Influence | Influence | aucun sophisme | Influence | - |
| 231 | fr | 4 | Influence | aucun sophisme | Misleading language | Influence | - |
| 242 | fr | 7 | Influence | aucun sophisme | Misleading language | Influence | - |
| 269 | fr | 5 | Influence | aucun sophisme | Influence | Influence | - |
| 279 | fr | 5 | Influence | Misleading language | aucun sophisme | Influence | - |
| 307 | fr | 6 | Influence | Influence | aucun sophisme | Influence | - |
| 323 | fr | 4 | Influence | Insufficiency | Influence | Influence | - |
| 325 | fr | 6 | Influence | Influence | Faulty reasoning | Influence | - |
| 330 | fr | 5 | Influence | Influence | Cheating | Influence | - |
| 332 | fr | 4 | Influence | Influence | Obstruction | Influence | - |
| 337 | fr | 4 | Influence | Influence | aucun sophisme | Influence | - |
| 340 | fr | 3 | Influence | Influence | Cheating | Influence | - |
| 342 | fr | 5 | Influence | Obstruction | Influence | Influence | - |
| 343 | fr | 5 | Influence | Influence | Cheating | Influence | - |
| 345 | fr | 5 | Influence | aucun sophisme | Insufficiency | Influence | - |
| 347 | fr | 4 | Influence | Influence | Obstruction | Influence | - |
| 364 | fr | 6 | Influence | aucun sophisme | Insufficiency | Influence | - |
| 367 | fr | 6 | Influence | Insufficiency | Obstruction | Influence | - |
| 401 | fr | 6 | Influence | Insufficiency | Faulty reasoning | Influence | - |
| 403 | fr | 6 | Influence | Influence | aucun sophisme | Influence | - |
| 404 | fr | 4 | Influence | Cheating | aucun sophisme | Influence | - |
| 409 | fr | 6 | Influence | Influence | aucun sophisme | Influence | - |
| 412 | fr | 5 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 431 | fr | 4 | Influence | Influence | Insufficiency | Influence | - |
| 433 | fr | 6 | Influence | aucun sophisme | Influence | Influence | - |
| 436 | fr | 8 | Influence | Influence | aucun sophisme | Influence | - |
| 437 | fr | 7 | Influence | aucun sophisme | Influence | Influence | - |
| 445 | fr | 7 | Influence | Influence | aucun sophisme | Influence | - |
| 453 | fr | 5 | Influence | Insufficiency | aucun sophisme | Influence | - |
| 456 | fr | 4 | Influence | Influence | aucun sophisme | Influence | - |
| 458 | fr | 6 | Influence | Obstruction | aucun sophisme | Influence | - |
| 459 | fr | 7 | Influence | Obstruction | Insufficiency | Influence | - |
| 465 | fr | 6 | Influence | Obstruction | Influence | Influence | - |
| 475 | fr | 7 | Influence | Faulty reasoning | aucun sophisme | Influence | - |
| 477 | fr | 7 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 484 | fr | 7 | Influence | Influence | aucun sophisme | Influence | - |
| 490 | fr | 6 | Influence | Obstruction | Cheating | Influence | - |
| 494 | fr | 6 | Influence | Insufficiency | aucun sophisme | Influence | - |
| 507 | fr | 7 | Influence | Insufficiency | Faulty reasoning | Influence | - |
| 508 | fr | 6 | Influence | Influence | Faulty reasoning | Influence | - |
| 536 | fr | 7 | Influence | aucun sophisme | Influence | Influence | - |
| 610 | fr | 6 | Mathematical error | aucun sophisme | Insufficiency | Erreur mathématique | - |
| 622 | fr | 4 | Mathematical error | Insufficiency | Faulty reasoning | Erreur mathématique | - |
| 626 | fr | 5 | Mathematical error | Cheating | Obstruction | Erreur mathématique | - |
| 629 | fr | 6 | Mathematical error | Mathematical error | Faulty reasoning | Erreur mathématique | - |
| 633 | fr | 3 | Mathematical error | Faulty reasoning | Influence | Erreur mathématique | - |
| 638 | fr | 5 | Mathematical error | Insufficiency | Faulty reasoning | Erreur mathématique | - |
| 639 | fr | 5 | Mathematical error | Insufficiency | Faulty reasoning | Erreur mathématique | - |
| 641 | fr | 5 | Mathematical error | Insufficiency | Faulty reasoning | Erreur mathématique | - |
| 658 | fr | 3 | Mathematical error | aucun sophisme | Obstruction | Erreur mathématique | - |
| 672 | fr | 6 | Mathematical error | Obstruction | Insufficiency | Erreur mathématique | - |
| 673 | fr | 5 | Mathematical error | aucun sophisme | Faulty reasoning | Erreur mathématique | - |
| 680 | fr | 5 | Mathematical error | Influence | Insufficiency | Erreur mathématique | - |
| 683 | fr | 4 | Mathematical error | aucun sophisme | Faulty reasoning | Erreur mathématique | - |
| 686 | fr | 5 | Mathematical error | Faulty reasoning | Insufficiency | Erreur mathématique | - |
| 698 | fr | 3 | Faulty reasoning | Insufficiency | Faulty reasoning | Erreur de raisonnement | - |
| 700 | fr | 5 | Faulty reasoning | Insufficiency | Faulty reasoning | Erreur de raisonnement | - |
| 704 | fr | 4 | Faulty reasoning | Mathematical error | Insufficiency | Erreur de raisonnement | - |
| 709 | fr | 5 | Faulty reasoning | Influence | Insufficiency | Erreur de raisonnement | - |
| 712 | fr | 4 | Faulty reasoning | aucun sophisme | Insufficiency | Erreur de raisonnement | - |
| 751 | fr | 4 | Faulty reasoning | Insufficiency | aucun sophisme | Erreur de raisonnement | - |
| 757 | fr | 4 | Faulty reasoning | aucun sophisme | Misleading language | Erreur de raisonnement | Misleading language |
| 762 | fr | 5 | Faulty reasoning | Insufficiency | Influence | Erreur de raisonnement | Insufficiency |
| 763 | fr | 6 | Faulty reasoning | Faulty reasoning | Insufficiency | Erreur de raisonnement | - |
| 777 | fr | 3 | Faulty reasoning | Faulty reasoning | aucun sophisme | Erreur de raisonnement | - |
| 801 | fr | 4 | Misleading language | Faulty reasoning | Insufficiency | Abus de langage | Obstruction |
| 809 | fr | 5 | Misleading language | Faulty reasoning | Misleading language | Abus de langage | - |
| 810 | fr | 5 | Misleading language | Insufficiency | Influence | Abus de langage | - |
| 812 | fr | 6 | Misleading language | Misleading language | aucun sophisme | Abus de langage | Influence |
| 815 | fr | 6 | Misleading language | aucun sophisme | Faulty reasoning | Abus de langage | - |
| 819 | fr | 4 | Misleading language | Misleading language | aucun sophisme | Abus de langage | - |
| 820 | fr | 5 | Misleading language | Insufficiency | Influence | Abus de langage | - |
| 829 | fr | 4 | Misleading language | Faulty reasoning | Cheating | Abus de langage | - |
| 836 | fr | 4 | Misleading language | aucun sophisme | Faulty reasoning | Abus de langage | - |
| 844 | fr | 3 | Misleading language | Insufficiency | Faulty reasoning | Abus de langage | - |
| 845 | fr | 4 | Misleading language | Insufficiency | Cheating | Abus de langage | - |
| 849 | fr | 4 | Misleading language | aucun sophisme | Misleading language | Abus de langage | Faulty reasoning |
| 863 | fr | 6 | Misleading language | Misleading language | aucun sophisme | Abus de langage | - |
| 865 | fr | 4 | Misleading language | Misleading language | Faulty reasoning | Abus de langage | - |
| 867 | fr | 6 | Misleading language | Insufficiency | Misleading language | Abus de langage | - |
| 883 | fr | 4 | Misleading language | aucun sophisme | Misleading language | Abus de langage | - |
| 888 | fr | 2 | Cheating | Cheating | Insufficiency | Tricherie | - |
| 896 | fr | 5 | Cheating | Influence | Insufficiency | Tricherie | - |
| 907 | fr | 6 | Cheating | Influence | Insufficiency | Tricherie | - |
| 909 | fr | 5 | Cheating | Insufficiency | Cheating | Tricherie | - |
| 917 | fr | 6 | Cheating | Insufficiency | Cheating | Tricherie | - |
| 937 | fr | 5 | Cheating | Influence | Insufficiency | Tricherie | - |
| 960 | fr | 7 | Cheating | Obstruction | Faulty reasoning | Tricherie | - |
| 974 | fr | 3 | Cheating | Insufficiency | Misleading language | Tricherie | - |
| 975 | fr | 4 | Cheating | aucun sophisme | Cheating | Tricherie | - |
| 980 | fr | 5 | Cheating | Faulty reasoning | Cheating | Tricherie | - |
| 982 | fr | 5 | Cheating | Obstruction | Insufficiency | Tricherie | - |
| 986 | fr | 5 | Cheating | Insufficiency | Faulty reasoning | Tricherie | Insufficiency |
| 991 | fr | 4 | Cheating | Obstruction | Misleading language | Tricherie | - |
| 998 | fr | 5 | Cheating | Insufficiency | Faulty reasoning | Tricherie | - |
| 1007 | fr | 5 | Cheating | Influence | aucun sophisme | Tricherie | - |
| 1017 | fr | 5 | Cheating | aucun sophisme | Insufficiency | Tricherie | - |
| 1040 | fr | 8 | Cheating | aucun sophisme | Influence | Tricherie | - |
| 1050 | fr | 9 | Cheating | Influence | aucun sophisme | Tricherie | - |
| 1052 | fr | 9 | Cheating | aucun sophisme | Influence | Tricherie | - |
| 1072 | fr | 7 | Cheating | Faulty reasoning | Influence | Tricherie | - |
| 1074 | fr | 7 | Cheating | aucun sophisme | Insufficiency | Tricherie | - |
| 1090 | fr | 4 | Cheating | Influence | Obstruction | Tricherie | - |
| 1101 | fr | 9 | Cheating | Misleading language | Faulty reasoning | Tricherie | - |
| 1107 | fr | 8 | Cheating | aucun sophisme | Insufficiency | Tricherie | - |
| 1116 | fr | 8 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 1122 | fr | 7 | Cheating | Insufficiency | Faulty reasoning | Tricherie | - |
| 1136 | fr | 8 | Cheating | aucun sophisme | Influence | Tricherie | - |
| 1138 | fr | 6 | Cheating | Influence | aucun sophisme | Tricherie | - |
| 1146 | fr | 5 | Cheating | aucun sophisme | Influence | Tricherie | - |
| 1149 | fr | 8 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 1166 | fr | 8 | Cheating | Obstruction | Cheating | Tricherie | - |
| 1170 | fr | 8 | Cheating | Faulty reasoning | aucun sophisme | Tricherie | - |
| 1177 | fr | 6 | Cheating | Insufficiency | Faulty reasoning | Tricherie | - |
| 1185 | fr | 6 | Cheating | Influence | Obstruction | Tricherie | - |
| 1190 | fr | 7 | Cheating | Insufficiency | Influence | Tricherie | - |
| 1193 | fr | 5 | Cheating | Insufficiency | Faulty reasoning | Tricherie | - |
| 1197 | fr | 6 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 1199 | fr | 5 | Cheating | Insufficiency | aucun sophisme | Tricherie | - |
| 1202 | fr | 5 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1205 | fr | 7 | Cheating | Influence | Faulty reasoning | Tricherie | - |
| 1211 | fr | 8 | Cheating | aucun sophisme | Insufficiency | Tricherie | - |
| 1213 | fr | 8 | Cheating | Influence | aucun sophisme | Tricherie | - |
| 1228 | fr | 6 | Cheating | Influence | aucun sophisme | Tricherie | - |
| 1269 | fr | 5 | Cheating | aucun sophisme | Misleading language | Tricherie | - |
| 1273 | fr | 6 | Cheating | Faulty reasoning | aucun sophisme | Tricherie | - |
| 1283 | fr | 4 | Obstruction | Insufficiency | Cheating | Obstruction | - |
| 1288 | fr | 4 | Obstruction | aucun sophisme | Influence | Obstruction | - |
| 1290 | fr | 5 | Obstruction | Faulty reasoning | Influence | Obstruction | - |
| 1298 | fr | 4 | Obstruction | Faulty reasoning | aucun sophisme | Obstruction | Misleading language |
| 1301 | fr | 4 | Obstruction | Influence | aucun sophisme | Obstruction | - |
| 1305 | fr | 4 | Obstruction | Cheating | Influence | Obstruction | - |
| 1312 | fr | 2 | Obstruction | Obstruction | aucun sophisme | Obstruction | - |
| 1323 | fr | 7 | Obstruction | Faulty reasoning | Influence | Obstruction | - |
| 1338 | fr | 5 | Obstruction | Obstruction | aucun sophisme | Obstruction | - |
| 1339 | fr | 6 | Obstruction | Faulty reasoning | Obstruction | Obstruction | - |
| 1344 | fr | 6 | Obstruction | Obstruction | Insufficiency | Obstruction | - |
| 1348 | fr | 6 | Obstruction | Insufficiency | Obstruction | Obstruction | - |
| 1351 | fr | 4 | Obstruction | Insufficiency | aucun sophisme | Obstruction | - |
| 1360 | fr | 2 | Obstruction | Obstruction | Cheating | Obstruction | - |
| 1364 | fr | 5 | Obstruction | Faulty reasoning | Cheating | Obstruction | - |
| 1368 | fr | 4 | Obstruction | aucun sophisme | Influence | Obstruction | - |
| 1375 | fr | 5 | Obstruction | aucun sophisme | Influence | Obstruction | - |
| 1379 | fr | 5 | Obstruction | Misleading language | Influence | Obstruction | - |
| 1381 | fr | 4 | Obstruction | Influence | Faulty reasoning | Obstruction | - |
| 1384 | fr | 5 | Obstruction | Insufficiency | Influence | Obstruction | - |
| 1389 | fr | 5 | Obstruction | Obstruction | Influence | Obstruction | - |
| 1391 | fr | 5 | Obstruction | Influence | Insufficiency | Obstruction | - |
| 1392 | fr | 4 | Obstruction | Faulty reasoning | Obstruction | Obstruction | - |
| 1394 | fr | 5 | Obstruction | Influence | Obstruction | Obstruction | - |
| 1397 | fr | 5 | Obstruction | Influence | Faulty reasoning | Obstruction | - |

## taxonomy_en — n = 1400

- famille exacte stricte : 214/1400 (0.153) -> 219/1400 (0.156)
- famille exacte texte partage : 219/1400 (0.156) -> 225/1400 (0.161)
- signalement : 828/1400 (0.591) -> 839/1400 (0.599)
- famille stricte gagnee/seule : 31 / 26 (McNemar p = 0.5966)
- signalement gagne/seul : 37 / 26 (McNemar p = 0.2074)
- transitions : {'same': 1243, 'family A->B': 94, 'family->none': 26, 'none->family': 37}

| profondeur | n | signalement a->b | famille stricte a->b | famille texte partage a->b |
|---|---|---|---|---|
| 10 | 1 | 0/1 -> 0/1 | 0/1 -> 0/1 | 0/1 -> 0/1 |
| 2 | 21 | 16/21 -> 16/21 | 5/21 -> 4/21 | 5/21 -> 4/21 |
| 3 | 63 | 51/63 -> 51/63 | 18/63 -> 18/63 | 18/63 -> 18/63 |
| 4 | 249 | 178/249 -> 185/249 | 55/249 -> 57/249 | 57/249 -> 59/249 |
| 5 | 464 | 309/464 -> 309/464 | 73/464 -> 75/464 | 75/464 -> 78/464 |
| 6 | 294 | 160/294 -> 165/294 | 43/294 -> 47/294 | 43/294 -> 47/294 |
| 7 | 218 | 76/218 -> 77/218 | 17/218 -> 16/218 | 17/218 -> 16/218 |
| 8 | 79 | 36/79 -> 34/79 | 3/79 -> 2/79 | 4/79 -> 3/79 |
| 9 | 11 | 2/11 -> 2/11 | 0/11 -> 0/11 | 0/11 -> 0/11 |

Exemples dont la prediction change : 157

| id | langue | profondeur | famille vraie | ancien | nouveau | famille (langue) | autres familles du meme texte |
|---|---|---|---|---|---|---|---|
| 8 | en | 6 | Insufficiency | Faulty reasoning | Obstruction | Insufficiency | - |
| 14 | en | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 20 | en | 4 | Insufficiency | Faulty reasoning | aucun sophisme | Insufficiency | - |
| 29 | en | 5 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 33 | en | 3 | Insufficiency | Insufficiency | aucun sophisme | Insufficiency | - |
| 37 | en | 5 | Insufficiency | Insufficiency | Faulty reasoning | Insufficiency | - |
| 47 | en | 5 | Insufficiency | Faulty reasoning | Influence | Insufficiency | - |
| 55 | en | 3 | Insufficiency | Insufficiency | Faulty reasoning | Insufficiency | - |
| 58 | en | 5 | Insufficiency | Insufficiency | aucun sophisme | Insufficiency | - |
| 61 | en | 4 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 67 | en | 5 | Insufficiency | Faulty reasoning | Influence | Insufficiency | - |
| 71 | en | 3 | Insufficiency | aucun sophisme | Influence | Insufficiency | - |
| 74 | en | 6 | Insufficiency | Faulty reasoning | Influence | Insufficiency | - |
| 77 | en | 5 | Insufficiency | Faulty reasoning | Cheating | Insufficiency | - |
| 79 | en | 5 | Insufficiency | Cheating | Faulty reasoning | Insufficiency | - |
| 87 | en | 6 | Insufficiency | aucun sophisme | Faulty reasoning | Insufficiency | - |
| 94 | en | 6 | Insufficiency | Faulty reasoning | Influence | Insufficiency | - |
| 97 | en | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 103 | en | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 104 | en | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 113 | en | 4 | Insufficiency | Obstruction | Influence | Insufficiency | - |
| 123 | en | 6 | Insufficiency | Insufficiency | Influence | Insufficiency | - |
| 126 | en | 6 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 140 | en | 5 | Insufficiency | Faulty reasoning | Influence | Insufficiency | - |
| 145 | en | 4 | Insufficiency | Insufficiency | Faulty reasoning | Insufficiency | - |
| 150 | en | 5 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 152 | en | 4 | Insufficiency | Insufficiency | Misleading language | Insufficiency | - |
| 156 | en | 4 | Insufficiency | Cheating | Faulty reasoning | Insufficiency | - |
| 158 | en | 4 | Insufficiency | Faulty reasoning | Cheating | Insufficiency | - |
| 164 | en | 6 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 174 | en | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 178 | en | 4 | Influence | Misleading language | Influence | Influence | - |
| 182 | en | 5 | Influence | Cheating | aucun sophisme | Influence | - |
| 190 | en | 4 | Influence | Cheating | Influence | Influence | - |
| 191 | en | 5 | Influence | aucun sophisme | Misleading language | Influence | - |
| 193 | en | 6 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 211 | en | 5 | Influence | aucun sophisme | Misleading language | Influence | - |
| 212 | en | 4 | Influence | Cheating | Influence | Influence | - |
| 219 | en | 3 | Influence | aucun sophisme | Misleading language | Influence | - |
| 220 | en | 4 | Influence | Insufficiency | Faulty reasoning | Influence | - |
| 226 | en | 6 | Influence | Faulty reasoning | aucun sophisme | Influence | - |
| 229 | en | 6 | Influence | aucun sophisme | Faulty reasoning | Influence | - |
| 240 | en | 6 | Influence | Faulty reasoning | aucun sophisme | Influence | - |
| 265 | en | 6 | Influence | aucun sophisme | Faulty reasoning | Influence | - |
| 267 | en | 5 | Influence | aucun sophisme | Insufficiency | Influence | - |
| 280 | en | 5 | Influence | Insufficiency | Obstruction | Influence | - |
| 295 | en | 5 | Influence | Misleading language | aucun sophisme | Influence | - |
| 297 | en | 5 | Influence | Obstruction | Faulty reasoning | Influence | - |
| 300 | en | 3 | Influence | Misleading language | Influence | Influence | - |
| 302 | en | 5 | Influence | aucun sophisme | Influence | Influence | - |
| 333 | en | 5 | Influence | Obstruction | Cheating | Influence | - |
| 350 | en | 6 | Influence | aucun sophisme | Influence | Influence | - |
| 364 | en | 6 | Influence | aucun sophisme | Insufficiency | Influence | - |
| 377 | en | 6 | Influence | aucun sophisme | Influence | Influence | - |
| 404 | en | 4 | Influence | Misleading language | Influence | Influence | - |
| 412 | en | 5 | Influence | aucun sophisme | Faulty reasoning | Influence | - |
| 417 | en | 6 | Influence | Misleading language | Influence | Influence | - |
| 418 | en | 5 | Influence | Insufficiency | Influence | Influence | - |
| 422 | en | 5 | Influence | Influence | aucun sophisme | Influence | - |
| 424 | en | 7 | Influence | Insufficiency | Influence | Influence | - |
| 442 | en | 7 | Influence | Influence | aucun sophisme | Influence | - |
| 457 | en | 5 | Influence | aucun sophisme | Obstruction | Influence | - |
| 459 | en | 7 | Influence | Faulty reasoning | Influence | Influence | - |
| 460 | en | 7 | Influence | aucun sophisme | Obstruction | Influence | - |
| 469 | en | 7 | Influence | Influence | Faulty reasoning | Influence | - |
| 470 | en | 7 | Influence | Cheating | Faulty reasoning | Influence | - |
| 475 | en | 7 | Influence | aucun sophisme | Faulty reasoning | Influence | - |
| 477 | en | 7 | Influence | Insufficiency | Faulty reasoning | Influence | Cheating,Obstruction |
| 482 | en | 8 | Influence | Influence | Faulty reasoning | Influence | - |
| 494 | en | 6 | Influence | Insufficiency | Faulty reasoning | Influence | - |
| 500 | en | 7 | Influence | Faulty reasoning | aucun sophisme | Influence | - |
| 512 | en | 4 | Influence | aucun sophisme | Influence | Influence | - |
| 596 | en | 3 | Mathematical error | Insufficiency | Influence | Mathematical error | - |
| 626 | en | 5 | Mathematical error | Insufficiency | Faulty reasoning | Mathematical error | - |
| 656 | en | 5 | Mathematical error | Faulty reasoning | aucun sophisme | Mathematical error | - |
| 657 | en | 4 | Mathematical error | Faulty reasoning | aucun sophisme | Mathematical error | - |
| 659 | en | 4 | Mathematical error | Insufficiency | Faulty reasoning | Mathematical error | - |
| 661 | en | 4 | Mathematical error | Mathematical error | Faulty reasoning | Mathematical error | - |
| 664 | en | 5 | Mathematical error | aucun sophisme | Faulty reasoning | Mathematical error | - |
| 700 | en | 5 | Faulty reasoning | Faulty reasoning | Obstruction | Faulty reasoning | - |
| 701 | en | 4 | Faulty reasoning | Faulty reasoning | Misleading language | Faulty reasoning | - |
| 702 | en | 4 | Faulty reasoning | aucun sophisme | Insufficiency | Faulty reasoning | - |
| 715 | en | 5 | Faulty reasoning | Faulty reasoning | aucun sophisme | Faulty reasoning | - |
| 733 | en | 5 | Faulty reasoning | aucun sophisme | Faulty reasoning | Faulty reasoning | - |
| 739 | en | 5 | Faulty reasoning | Faulty reasoning | Insufficiency | Faulty reasoning | - |
| 746 | en | 5 | Faulty reasoning | Insufficiency | Faulty reasoning | Faulty reasoning | - |
| 748 | en | 5 | Faulty reasoning | Insufficiency | Faulty reasoning | Faulty reasoning | - |
| 753 | en | 4 | Faulty reasoning | aucun sophisme | Misleading language | Faulty reasoning | - |
| 763 | en | 6 | Faulty reasoning | Faulty reasoning | Insufficiency | Faulty reasoning | - |
| 764 | en | 7 | Faulty reasoning | aucun sophisme | Insufficiency | Faulty reasoning | - |
| 775 | en | 4 | Faulty reasoning | aucun sophisme | Insufficiency | Faulty reasoning | - |
| 794 | en | 5 | Faulty reasoning | Insufficiency | Faulty reasoning | Faulty reasoning | - |
| 796 | en | 5 | Faulty reasoning | Misleading language | Faulty reasoning | Faulty reasoning | - |
| 801 | en | 4 | Misleading language | Insufficiency | Faulty reasoning | Misleading language | - |
| 815 | en | 6 | Misleading language | Faulty reasoning | Obstruction | Misleading language | - |
| 832 | en | 4 | Misleading language | aucun sophisme | Faulty reasoning | Misleading language | - |
| 835 | en | 4 | Misleading language | Faulty reasoning | Insufficiency | Misleading language | - |
| 844 | en | 3 | Misleading language | Faulty reasoning | Insufficiency | Misleading language | - |
| 852 | en | 5 | Misleading language | Misleading language | aucun sophisme | Misleading language | - |
| 854 | en | 4 | Misleading language | Misleading language | aucun sophisme | Misleading language | - |
| 856 | en | 4 | Misleading language | aucun sophisme | Misleading language | Misleading language | - |
| 865 | en | 4 | Misleading language | Misleading language | Faulty reasoning | Misleading language | - |
| 883 | en | 4 | Misleading language | Misleading language | Influence | Misleading language | - |
| 888 | en | 2 | Cheating | Insufficiency | Misleading language | Cheating | - |
| 899 | en | 6 | Cheating | aucun sophisme | Influence | Cheating | - |
| 915 | en | 6 | Cheating | aucun sophisme | Obstruction | Cheating | - |
| 917 | en | 6 | Cheating | Influence | Cheating | Cheating | - |
| 921 | en | 8 | Cheating | Insufficiency | Influence | Cheating | - |
| 930 | en | 4 | Cheating | Faulty reasoning | Influence | Cheating | - |
| 942 | en | 3 | Cheating | Influence | Faulty reasoning | Cheating | - |
| 945 | en | 5 | Cheating | Misleading language | Faulty reasoning | Cheating | - |
| 965 | en | 6 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 969 | en | 6 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 973 | en | 2 | Cheating | Cheating | Obstruction | Cheating | - |
| 974 | en | 3 | Cheating | Obstruction | Insufficiency | Cheating | - |
| 978 | en | 7 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1000 | en | 5 | Cheating | Faulty reasoning | aucun sophisme | Cheating | - |
| 1005 | en | 5 | Cheating | Cheating | aucun sophisme | Cheating | - |
| 1039 | en | 7 | Cheating | Influence | aucun sophisme | Cheating | - |
| 1074 | en | 7 | Cheating | aucun sophisme | Insufficiency | Cheating | - |
| 1091 | en | 5 | Cheating | Insufficiency | Faulty reasoning | Cheating | - |
| 1099 | en | 8 | Cheating | Insufficiency | aucun sophisme | Cheating | - |
| 1136 | en | 8 | Cheating | Faulty reasoning | Influence | Cheating | - |
| 1138 | en | 6 | Cheating | Faulty reasoning | Influence | Cheating | - |
| 1147 | en | 6 | Cheating | Insufficiency | aucun sophisme | Cheating | - |
| 1184 | en | 5 | Cheating | Obstruction | Faulty reasoning | Cheating | - |
| 1190 | en | 7 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1210 | en | 7 | Cheating | Insufficiency | Influence | Cheating | - |
| 1211 | en | 8 | Cheating | Insufficiency | aucun sophisme | Cheating | - |
| 1212 | en | 7 | Cheating | Faulty reasoning | Influence | Cheating | - |
| 1218 | en | 6 | Cheating | Faulty reasoning | aucun sophisme | Cheating | - |
| 1226 | en | 4 | Cheating | aucun sophisme | Faulty reasoning | Cheating | - |
| 1254 | en | 7 | Cheating | Faulty reasoning | aucun sophisme | Cheating | - |
| 1264 | en | 6 | Cheating | aucun sophisme | Faulty reasoning | Cheating | - |
| 1271 | en | 6 | Cheating | Influence | aucun sophisme | Cheating | - |
| 1272 | en | 7 | Cheating | Insufficiency | Faulty reasoning | Cheating | - |
| 1282 | en | 3 | Obstruction | Faulty reasoning | aucun sophisme | Obstruction | - |
| 1286 | en | 4 | Obstruction | aucun sophisme | Cheating | Obstruction | - |
| 1292 | en | 5 | Obstruction | Faulty reasoning | Influence | Obstruction | - |
| 1302 | en | 5 | Obstruction | Faulty reasoning | Influence | Obstruction | - |
| 1303 | en | 5 | Obstruction | aucun sophisme | Obstruction | Obstruction | - |
| 1308 | en | 7 | Obstruction | Influence | Faulty reasoning | Obstruction | - |
| 1318 | en | 7 | Obstruction | Obstruction | Influence | Obstruction | Cheating |
| 1323 | en | 7 | Obstruction | aucun sophisme | Insufficiency | Obstruction | - |
| 1327 | en | 4 | Obstruction | aucun sophisme | Obstruction | Obstruction | - |
| 1328 | en | 5 | Obstruction | Insufficiency | aucun sophisme | Obstruction | - |
| 1331 | en | 5 | Obstruction | aucun sophisme | Faulty reasoning | Obstruction | Faulty reasoning |
| 1343 | en | 6 | Obstruction | aucun sophisme | Obstruction | Obstruction | - |
| 1345 | en | 3 | Obstruction | Insufficiency | Obstruction | Obstruction | - |
| 1346 | en | 4 | Obstruction | aucun sophisme | Faulty reasoning | Obstruction | - |
| 1355 | en | 4 | Obstruction | Faulty reasoning | Cheating | Obstruction | - |
| 1356 | en | 5 | Obstruction | Obstruction | Faulty reasoning | Obstruction | - |
| 1359 | en | 5 | Obstruction | Obstruction | Faulty reasoning | Obstruction | - |
| 1374 | en | 5 | Obstruction | Faulty reasoning | Cheating | Obstruction | - |
| 1391 | en | 5 | Obstruction | Cheating | Influence | Obstruction | - |
| 1403 | en | 4 | Obstruction | Faulty reasoning | Cheating | Obstruction | - |
| 1405 | en | 5 | Obstruction | Faulty reasoning | Obstruction | Obstruction | - |

