# Comparaison exemple par exemple — ancien vs nouveau rapport

## taxonomy_fr — n = 1400

- famille exacte stricte : 273/1400 (0.195) -> 313/1400 (0.224)
- famille exacte texte partage : 288/1400 (0.206) -> 326/1400 (0.233)
- signalement : 856/1400 (0.611) -> 844/1400 (0.603)
- famille stricte gagnee/seule : 111 / 71 (McNemar p = 0.003722)
- signalement gagne/seul : 67 / 79 (McNemar p = 0.3627)
- transitions : {'family A->B': 288, 'same': 966, 'none->family': 67, 'family->none': 79}

| profondeur | n | signalement a->b | famille stricte a->b | famille texte partage a->b |
|---|---|---|---|---|
| 10 | 1 | 0/1 -> 0/1 | 0/1 -> 0/1 | 0/1 -> 0/1 |
| 2 | 21 | 15/21 -> 17/21 | 4/21 -> 7/21 | 4/21 -> 7/21 |
| 3 | 63 | 52/63 -> 54/63 | 16/63 -> 21/63 | 16/63 -> 21/63 |
| 4 | 249 | 179/249 -> 184/249 | 57/249 -> 77/249 | 61/249 -> 78/249 |
| 5 | 464 | 330/464 -> 314/464 | 100/464 -> 113/464 | 110/464 -> 124/464 |
| 6 | 294 | 161/294 -> 169/294 | 59/294 -> 63/294 | 60/294 -> 64/294 |
| 7 | 218 | 84/218 -> 80/218 | 31/218 -> 29/218 | 31/218 -> 29/218 |
| 8 | 79 | 33/79 -> 26/79 | 6/79 -> 3/79 | 6/79 -> 3/79 |
| 9 | 11 | 2/11 -> 0/11 | 0/11 -> 0/11 | 0/11 -> 0/11 |

Exemples dont la prediction change : 434

| id | langue | profondeur | famille vraie | ancien | nouveau | famille (langue) | autres familles du meme texte |
|---|---|---|---|---|---|---|---|
| 2 | fr | 2 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 3 | fr | 3 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 4 | fr | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 15 | fr | 5 | Insufficiency | Insufficiency | Faulty reasoning | Insuffisance | - |
| 16 | fr | 5 | Insufficiency | Influence | Cheating | Insuffisance | - |
| 17 | fr | 6 | Insufficiency | Influence | Insufficiency | Insuffisance | Obstruction |
| 18 | fr | 6 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 20 | fr | 4 | Insufficiency | aucun sophisme | Insufficiency | Insuffisance | - |
| 23 | fr | 5 | Insufficiency | Influence | Faulty reasoning | Insuffisance | - |
| 24 | fr | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 26 | fr | 4 | Insufficiency | aucun sophisme | Insufficiency | Insuffisance | - |
| 28 | fr | 5 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 29 | fr | 5 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 32 | fr | 5 | Insufficiency | Obstruction | Insufficiency | Insuffisance | - |
| 33 | fr | 3 | Insufficiency | Obstruction | Insufficiency | Insuffisance | - |
| 34 | fr | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | Cheating |
| 41 | fr | 5 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 43 | fr | 4 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 46 | fr | 5 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 47 | fr | 5 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 48 | fr | 5 | Insufficiency | Influence | aucun sophisme | Insuffisance | - |
| 49 | fr | 6 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 50 | fr | 5 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 53 | fr | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | Cheating |
| 54 | fr | 6 | Insufficiency | Insufficiency | Influence | Insuffisance | - |
| 55 | fr | 3 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 56 | fr | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 57 | fr | 5 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 58 | fr | 5 | Insufficiency | Obstruction | aucun sophisme | Insuffisance | - |
| 59 | fr | 6 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 67 | fr | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 68 | fr | 4 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 69 | fr | 5 | Insufficiency | aucun sophisme | Faulty reasoning | Insuffisance | - |
| 71 | fr | 3 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 72 | fr | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 74 | fr | 6 | Insufficiency | Influence | Obstruction | Insuffisance | - |
| 75 | fr | 5 | Insufficiency | aucun sophisme | Influence | Insuffisance | - |
| 76 | fr | 5 | Insufficiency | Cheating | Influence | Insuffisance | - |
| 77 | fr | 5 | Insufficiency | Obstruction | Cheating | Insuffisance | - |
| 78 | fr | 4 | Insufficiency | Influence | Cheating | Insuffisance | - |
| 81 | fr | 6 | Insufficiency | Insufficiency | Faulty reasoning | Insuffisance | - |
| 83 | fr | 5 | Insufficiency | Influence | aucun sophisme | Insuffisance | - |
| 85 | fr | 5 | Insufficiency | Influence | Faulty reasoning | Insuffisance | - |
| 87 | fr | 6 | Insufficiency | aucun sophisme | Insufficiency | Insuffisance | - |
| 88 | fr | 7 | Insufficiency | Influence | aucun sophisme | Insuffisance | - |
| 89 | fr | 7 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 91 | fr | 5 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 93 | fr | 5 | Insufficiency | Influence | Cheating | Insuffisance | - |
| 94 | fr | 6 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 97 | fr | 4 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 98 | fr | 4 | Insufficiency | Influence | Insufficiency | Insuffisance | Obstruction |
| 99 | fr | 5 | Insufficiency | Cheating | Insufficiency | Insuffisance | - |
| 100 | fr | 5 | Insufficiency | Faulty reasoning | Misleading language | Insuffisance | - |
| 104 | fr | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 106 | fr | 5 | Insufficiency | Insufficiency | aucun sophisme | Insuffisance | - |
| 107 | fr | 5 | Insufficiency | Faulty reasoning | Influence | Insuffisance | - |
| 109 | fr | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 110 | fr | 5 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 111 | fr | 5 | Insufficiency | Influence | Faulty reasoning | Insuffisance | - |
| 113 | fr | 4 | Insufficiency | Obstruction | Cheating | Insuffisance | - |
| 115 | fr | 4 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 117 | fr | 4 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 118 | fr | 5 | Insufficiency | Faulty reasoning | Cheating | Insuffisance | - |
| 125 | fr | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 127 | fr | 4 | Insufficiency | Influence | Insufficiency | Insuffisance | - |
| 128 | fr | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 130 | fr | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 131 | fr | 5 | Insufficiency | Misleading language | aucun sophisme | Insuffisance | - |
| 132 | fr | 4 | Insufficiency | Influence | Insufficiency | Insuffisance | Influence |
| 133 | fr | 2 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 134 | fr | 3 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 136 | fr | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 139 | fr | 5 | Insufficiency | Misleading language | Insufficiency | Insuffisance | - |
| 143 | fr | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 144 | fr | 5 | Insufficiency | Faulty reasoning | aucun sophisme | Insuffisance | - |
| 147 | fr | 6 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 149 | fr | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 150 | fr | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 152 | fr | 4 | Insufficiency | Cheating | aucun sophisme | Insuffisance | - |
| 153 | fr | 3 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 154 | fr | 4 | Insufficiency | aucun sophisme | Insufficiency | Insuffisance | - |
| 155 | fr | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 157 | fr | 5 | Insufficiency | Faulty reasoning | Cheating | Insuffisance | - |
| 158 | fr | 4 | Insufficiency | Influence | Cheating | Insuffisance | - |
| 159 | fr | 5 | Insufficiency | Influence | Faulty reasoning | Insuffisance | - |
| 161 | fr | 6 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | Cheating |
| 162 | fr | 5 | Insufficiency | Obstruction | Faulty reasoning | Insuffisance | - |
| 163 | fr | 6 | Insufficiency | Influence | Cheating | Insuffisance | - |
| 164 | fr | 6 | Insufficiency | Faulty reasoning | Cheating | Insuffisance | - |
| 167 | fr | 4 | Insufficiency | Obstruction | Cheating | Insuffisance | - |
| 168 | fr | 5 | Insufficiency | Obstruction | Faulty reasoning | Insuffisance | Cheating,Obstruction |
| 169 | fr | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 170 | fr | 5 | Insufficiency | Misleading language | Faulty reasoning | Insuffisance | Cheating |
| 171 | fr | 6 | Insufficiency | Misleading language | aucun sophisme | Insuffisance | - |
| 172 | fr | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 173 | fr | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insuffisance | - |
| 178 | fr | 4 | Influence | Insufficiency | aucun sophisme | Influence | - |
| 180 | fr | 6 | Influence | Insufficiency | Influence | Influence | - |
| 181 | fr | 5 | Influence | Obstruction | Misleading language | Influence | - |
| 182 | fr | 5 | Influence | Cheating | aucun sophisme | Influence | - |
| 184 | fr | 4 | Influence | Cheating | Faulty reasoning | Influence | - |
| 186 | fr | 5 | Influence | Influence | aucun sophisme | Influence | - |
| 193 | fr | 6 | Influence | aucun sophisme | Insufficiency | Influence | - |
| 195 | fr | 7 | Influence | Influence | Insufficiency | Influence | - |
| 214 | fr | 6 | Influence | Obstruction | Cheating | Influence | - |
| 219 | fr | 3 | Influence | aucun sophisme | Misleading language | Influence | - |
| 225 | fr | 6 | Influence | aucun sophisme | Faulty reasoning | Influence | - |
| 231 | fr | 4 | Influence | Misleading language | aucun sophisme | Influence | - |
| 240 | fr | 6 | Influence | aucun sophisme | Cheating | Influence | - |
| 243 | fr | 7 | Influence | Influence | aucun sophisme | Influence | - |
| 244 | fr | 4 | Influence | Influence | Faulty reasoning | Influence | - |
| 245 | fr | 5 | Influence | aucun sophisme | Faulty reasoning | Influence | - |
| 252 | fr | 5 | Influence | Misleading language | aucun sophisme | Influence | - |
| 264 | fr | 5 | Influence | Misleading language | aucun sophisme | Influence | - |
| 265 | fr | 6 | Influence | aucun sophisme | Misleading language | Influence | - |
| 269 | fr | 5 | Influence | Influence | aucun sophisme | Influence | - |
| 272 | fr | 5 | Influence | aucun sophisme | Faulty reasoning | Influence | - |
| 280 | fr | 5 | Influence | Obstruction | Insufficiency | Influence | - |
| 290 | fr | 4 | Influence | Influence | aucun sophisme | Influence | - |
| 294 | fr | 5 | Influence | aucun sophisme | Misleading language | Influence | - |
| 302 | fr | 5 | Influence | aucun sophisme | Influence | Influence | - |
| 305 | fr | 5 | Influence | Influence | Insufficiency | Influence | - |
| 309 | fr | 6 | Influence | Influence | aucun sophisme | Influence | - |
| 311 | fr | 6 | Influence | aucun sophisme | Influence | Influence | - |
| 315 | fr | 5 | Influence | Influence | aucun sophisme | Influence | - |
| 321 | fr | 5 | Influence | Influence | Insufficiency | Influence | - |
| 322 | fr | 3 | Influence | Faulty reasoning | Cheating | Influence | - |
| 325 | fr | 6 | Influence | Faulty reasoning | Cheating | Influence | - |
| 335 | fr | 5 | Influence | Influence | Faulty reasoning | Influence | - |
| 336 | fr | 5 | Influence | Obstruction | Faulty reasoning | Influence | - |
| 338 | fr | 5 | Influence | Cheating | Insufficiency | Influence | - |
| 340 | fr | 3 | Influence | Cheating | Insufficiency | Influence | - |
| 342 | fr | 5 | Influence | Influence | Obstruction | Influence | - |
| 343 | fr | 5 | Influence | Cheating | Influence | Influence | - |
| 344 | fr | 5 | Influence | Influence | Insufficiency | Influence | Insufficiency |
| 345 | fr | 5 | Influence | Insufficiency | aucun sophisme | Influence | - |
| 350 | fr | 6 | Influence | Influence | aucun sophisme | Influence | - |
| 351 | fr | 4 | Influence | aucun sophisme | Influence | Influence | - |
| 355 | fr | 4 | Influence | Influence | Insufficiency | Influence | - |
| 358 | fr | 4 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 367 | fr | 6 | Influence | Obstruction | Insufficiency | Influence | - |
| 368 | fr | 6 | Influence | Influence | Insufficiency | Influence | - |
| 372 | fr | 7 | Influence | aucun sophisme | Insufficiency | Influence | - |
| 379 | fr | 6 | Influence | aucun sophisme | Influence | Influence | - |
| 383 | fr | 5 | Influence | Influence | aucun sophisme | Influence | - |
| 387 | fr | 5 | Influence | Cheating | Influence | Influence | - |
| 398 | fr | 5 | Influence | Influence | aucun sophisme | Influence | - |
| 401 | fr | 6 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 404 | fr | 4 | Influence | aucun sophisme | Influence | Influence | - |
| 405 | fr | 5 | Influence | Cheating | Influence | Influence | - |
| 409 | fr | 6 | Influence | aucun sophisme | Influence | Influence | - |
| 412 | fr | 5 | Influence | Insufficiency | Faulty reasoning | Influence | - |
| 414 | fr | 4 | Influence | aucun sophisme | Influence | Influence | - |
| 416 | fr | 5 | Influence | Cheating | aucun sophisme | Influence | - |
| 419 | fr | 5 | Influence | Obstruction | aucun sophisme | Influence | - |
| 424 | fr | 7 | Influence | Influence | Insufficiency | Influence | - |
| 426 | fr | 6 | Influence | Influence | aucun sophisme | Influence | - |
| 430 | fr | 5 | Influence | aucun sophisme | Influence | Influence | - |
| 431 | fr | 4 | Influence | Insufficiency | Influence | Influence | - |
| 432 | fr | 5 | Influence | Influence | aucun sophisme | Influence | - |
| 433 | fr | 6 | Influence | Influence | aucun sophisme | Influence | - |
| 439 | fr | 7 | Influence | Influence | aucun sophisme | Influence | - |
| 443 | fr | 8 | Influence | Influence | aucun sophisme | Influence | - |
| 444 | fr | 7 | Influence | Influence | Obstruction | Influence | - |
| 455 | fr | 5 | Influence | Cheating | Influence | Influence | - |
| 456 | fr | 4 | Influence | aucun sophisme | Influence | Influence | - |
| 457 | fr | 5 | Influence | Cheating | aucun sophisme | Influence | - |
| 458 | fr | 6 | Influence | aucun sophisme | Obstruction | Influence | - |
| 459 | fr | 7 | Influence | Insufficiency | Faulty reasoning | Influence | - |
| 460 | fr | 7 | Influence | Obstruction | aucun sophisme | Influence | - |
| 465 | fr | 6 | Influence | Influence | Insufficiency | Influence | - |
| 469 | fr | 7 | Influence | Faulty reasoning | Influence | Influence | - |
| 471 | fr | 6 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 475 | fr | 7 | Influence | aucun sophisme | Obstruction | Influence | - |
| 483 | fr | 8 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 490 | fr | 6 | Influence | Cheating | Obstruction | Influence | - |
| 496 | fr | 5 | Influence | Influence | Insufficiency | Influence | Cheating |
| 505 | fr | 5 | Influence | aucun sophisme | Influence | Influence | - |
| 506 | fr | 6 | Influence | Obstruction | aucun sophisme | Influence | - |
| 507 | fr | 7 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 508 | fr | 6 | Influence | Faulty reasoning | Obstruction | Influence | - |
| 512 | fr | 4 | Influence | aucun sophisme | Influence | Influence | - |
| 513 | fr | 5 | Influence | aucun sophisme | Influence | Influence | - |
| 514 | fr | 5 | Influence | aucun sophisme | Obstruction | Influence | - |
| 518 | fr | 4 | Influence | aucun sophisme | Influence | Influence | - |
| 1406 | fr | 4 | Influence | aucun sophisme | Influence | Influence | - |
| 523 | fr | 5 | Influence | aucun sophisme | Obstruction | Influence | - |
| 524 | fr | 6 | Influence | aucun sophisme | Influence | Influence | - |
| 526 | fr | 8 | Influence | aucun sophisme | Misleading language | Influence | - |
| 539 | fr | 7 | Influence | aucun sophisme | Influence | Influence | - |
| 543 | fr | 6 | Influence | aucun sophisme | Influence | Influence | - |
| 571 | fr | 6 | Influence | Influence | Obstruction | Influence | - |
| 587 | fr | 5 | Influence | aucun sophisme | Influence | Influence | - |
| 596 | fr | 3 | Mathematical error | Influence | Insufficiency | Erreur mathématique | - |
| 604 | fr | 5 | Mathematical error | Faulty reasoning | Insufficiency | Erreur mathématique | - |
| 606 | fr | 5 | Mathematical error | Faulty reasoning | Insufficiency | Erreur mathématique | - |
| 610 | fr | 6 | Mathematical error | Insufficiency | Misleading language | Erreur mathématique | - |
| 618 | fr | 4 | Mathematical error | Faulty reasoning | Insufficiency | Erreur mathématique | - |
| 620 | fr | 4 | Mathematical error | Faulty reasoning | Insufficiency | Erreur mathématique | - |
| 622 | fr | 4 | Mathematical error | Faulty reasoning | Insufficiency | Erreur mathématique | - |
| 623 | fr | 5 | Mathematical error | Insufficiency | aucun sophisme | Erreur mathématique | - |
| 625 | fr | 4 | Mathematical error | Faulty reasoning | Misleading language | Erreur mathématique | - |
| 626 | fr | 5 | Mathematical error | Obstruction | Insufficiency | Erreur mathématique | - |
| 627 | fr | 6 | Mathematical error | Insufficiency | Faulty reasoning | Erreur mathématique | - |
| 629 | fr | 6 | Mathematical error | Faulty reasoning | Insufficiency | Erreur mathématique | - |
| 633 | fr | 3 | Mathematical error | Influence | Faulty reasoning | Erreur mathématique | - |
| 638 | fr | 5 | Mathematical error | Faulty reasoning | Insufficiency | Erreur mathématique | - |
| 639 | fr | 5 | Mathematical error | Faulty reasoning | Mathematical error | Erreur mathématique | - |
| 641 | fr | 5 | Mathematical error | Faulty reasoning | Insufficiency | Erreur mathématique | - |
| 646 | fr | 5 | Mathematical error | Influence | Insufficiency | Erreur mathématique | - |
| 649 | fr | 5 | Mathematical error | Faulty reasoning | Insufficiency | Erreur mathématique | - |
| 652 | fr | 4 | Mathematical error | Faulty reasoning | Mathematical error | Erreur mathématique | - |
| 654 | fr | 5 | Mathematical error | Faulty reasoning | Mathematical error | Erreur mathématique | - |
| 662 | fr | 5 | Mathematical error | aucun sophisme | Faulty reasoning | Erreur mathématique | - |
| 667 | fr | 3 | Mathematical error | aucun sophisme | Influence | Erreur mathématique | - |
| 669 | fr | 5 | Mathematical error | Cheating | Insufficiency | Erreur mathématique | - |
| 670 | fr | 4 | Mathematical error | Influence | Insufficiency | Erreur mathématique | - |
| 671 | fr | 5 | Mathematical error | Insufficiency | Faulty reasoning | Erreur mathématique | - |
| 673 | fr | 5 | Mathematical error | Faulty reasoning | aucun sophisme | Erreur mathématique | - |
| 680 | fr | 5 | Mathematical error | Insufficiency | Cheating | Erreur mathématique | - |
| 685 | fr | 5 | Mathematical error | Insufficiency | Mathematical error | Erreur mathématique | - |
| 686 | fr | 5 | Mathematical error | Insufficiency | Faulty reasoning | Erreur mathématique | - |
| 691 | fr | 4 | Mathematical error | aucun sophisme | Mathematical error | Erreur mathématique | - |
| 695 | fr | 4 | Mathematical error | Influence | Insufficiency | Erreur mathématique | - |
| 697 | fr | 2 | Faulty reasoning | Faulty reasoning | Insufficiency | Erreur de raisonnement | - |
| 704 | fr | 4 | Faulty reasoning | Insufficiency | Mathematical error | Erreur de raisonnement | - |
| 710 | fr | 4 | Faulty reasoning | Faulty reasoning | Insufficiency | Erreur de raisonnement | - |
| 712 | fr | 4 | Faulty reasoning | Insufficiency | Faulty reasoning | Erreur de raisonnement | - |
| 714 | fr | 5 | Faulty reasoning | Faulty reasoning | Cheating | Erreur de raisonnement | - |
| 717 | fr | 4 | Faulty reasoning | Faulty reasoning | Mathematical error | Erreur de raisonnement | - |
| 721 | fr | 5 | Faulty reasoning | Faulty reasoning | Insufficiency | Erreur de raisonnement | - |
| 732 | fr | 4 | Faulty reasoning | Faulty reasoning | Insufficiency | Erreur de raisonnement | - |
| 745 | fr | 5 | Faulty reasoning | Faulty reasoning | Insufficiency | Erreur de raisonnement | - |
| 754 | fr | 4 | Faulty reasoning | Faulty reasoning | Insufficiency | Erreur de raisonnement | - |
| 757 | fr | 4 | Faulty reasoning | Misleading language | aucun sophisme | Erreur de raisonnement | Misleading language |
| 760 | fr | 4 | Faulty reasoning | Faulty reasoning | Insufficiency | Erreur de raisonnement | - |
| 761 | fr | 5 | Faulty reasoning | Influence | Cheating | Erreur de raisonnement | Obstruction |
| 762 | fr | 5 | Faulty reasoning | Influence | Insufficiency | Erreur de raisonnement | Insufficiency |
| 763 | fr | 6 | Faulty reasoning | Insufficiency | Cheating | Erreur de raisonnement | - |
| 765 | fr | 5 | Faulty reasoning | aucun sophisme | Insufficiency | Erreur de raisonnement | - |
| 766 | fr | 5 | Faulty reasoning | Faulty reasoning | Insufficiency | Erreur de raisonnement | - |
| 767 | fr | 6 | Faulty reasoning | Faulty reasoning | Insufficiency | Erreur de raisonnement | - |
| 768 | fr | 4 | Faulty reasoning | Faulty reasoning | Insufficiency | Erreur de raisonnement | - |
| 771 | fr | 4 | Faulty reasoning | Influence | Faulty reasoning | Erreur de raisonnement | Insufficiency |
| 772 | fr | 5 | Faulty reasoning | Insufficiency | Obstruction | Erreur de raisonnement | Obstruction |
| 776 | fr | 4 | Faulty reasoning | Insufficiency | aucun sophisme | Erreur de raisonnement | - |
| 777 | fr | 3 | Faulty reasoning | aucun sophisme | Faulty reasoning | Erreur de raisonnement | - |
| 778 | fr | 4 | Faulty reasoning | Cheating | Faulty reasoning | Erreur de raisonnement | - |
| 783 | fr | 4 | Faulty reasoning | Faulty reasoning | Insufficiency | Erreur de raisonnement | - |
| 797 | fr | 5 | Faulty reasoning | Faulty reasoning | Insufficiency | Erreur de raisonnement | - |
| 801 | fr | 4 | Misleading language | Insufficiency | aucun sophisme | Abus de langage | Obstruction |
| 810 | fr | 5 | Misleading language | Influence | aucun sophisme | Abus de langage | - |
| 812 | fr | 6 | Misleading language | aucun sophisme | Misleading language | Abus de langage | Influence |
| 815 | fr | 6 | Misleading language | Faulty reasoning | aucun sophisme | Abus de langage | - |
| 819 | fr | 4 | Misleading language | aucun sophisme | Misleading language | Abus de langage | - |
| 825 | fr | 6 | Misleading language | aucun sophisme | Insufficiency | Abus de langage | - |
| 826 | fr | 3 | Misleading language | Faulty reasoning | Insufficiency | Abus de langage | - |
| 827 | fr | 4 | Misleading language | aucun sophisme | Faulty reasoning | Abus de langage | - |
| 829 | fr | 4 | Misleading language | Cheating | Faulty reasoning | Abus de langage | - |
| 831 | fr | 5 | Misleading language | Influence | Faulty reasoning | Abus de langage | - |
| 833 | fr | 2 | Misleading language | aucun sophisme | Faulty reasoning | Abus de langage | - |
| 835 | fr | 4 | Misleading language | aucun sophisme | Insufficiency | Abus de langage | - |
| 836 | fr | 4 | Misleading language | Faulty reasoning | aucun sophisme | Abus de langage | - |
| 841 | fr | 4 | Misleading language | Faulty reasoning | Insufficiency | Abus de langage | - |
| 844 | fr | 3 | Misleading language | Faulty reasoning | Insufficiency | Abus de langage | - |
| 849 | fr | 4 | Misleading language | Misleading language | aucun sophisme | Abus de langage | Faulty reasoning |
| 856 | fr | 4 | Misleading language | aucun sophisme | Misleading language | Abus de langage | - |
| 861 | fr | 5 | Misleading language | Misleading language | aucun sophisme | Abus de langage | - |
| 865 | fr | 4 | Misleading language | Faulty reasoning | Misleading language | Abus de langage | - |
| 867 | fr | 6 | Misleading language | Misleading language | Faulty reasoning | Abus de langage | - |
| 878 | fr | 5 | Misleading language | Insufficiency | aucun sophisme | Abus de langage | - |
| 882 | fr | 5 | Misleading language | Cheating | aucun sophisme | Abus de langage | - |
| 883 | fr | 4 | Misleading language | Misleading language | aucun sophisme | Abus de langage | - |
| 888 | fr | 2 | Cheating | Insufficiency | Cheating | Tricherie | - |
| 890 | fr | 4 | Cheating | Obstruction | Insufficiency | Tricherie | - |
| 892 | fr | 6 | Cheating | Influence | Obstruction | Tricherie | Influence |
| 895 | fr | 6 | Cheating | Faulty reasoning | aucun sophisme | Tricherie | - |
| 901 | fr | 7 | Cheating | Obstruction | Insufficiency | Tricherie | - |
| 902 | fr | 7 | Cheating | aucun sophisme | Insufficiency | Tricherie | - |
| 909 | fr | 5 | Cheating | Cheating | Insufficiency | Tricherie | - |
| 915 | fr | 6 | Cheating | Obstruction | aucun sophisme | Tricherie | - |
| 917 | fr | 6 | Cheating | Cheating | Influence | Tricherie | - |
| 918 | fr | 7 | Cheating | Cheating | Obstruction | Tricherie | - |
| 922 | fr | 7 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 928 | fr | 6 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 930 | fr | 4 | Cheating | Influence | aucun sophisme | Tricherie | - |
| 935 | fr | 5 | Cheating | aucun sophisme | Influence | Tricherie | - |
| 943 | fr | 4 | Cheating | aucun sophisme | Misleading language | Tricherie | - |
| 945 | fr | 5 | Cheating | Obstruction | Faulty reasoning | Tricherie | - |
| 948 | fr | 4 | Cheating | Influence | Insufficiency | Tricherie | - |
| 949 | fr | 5 | Cheating | Influence | Insufficiency | Tricherie | - |
| 953 | fr | 3 | Cheating | Insufficiency | Obstruction | Tricherie | - |
| 956 | fr | 6 | Cheating | aucun sophisme | Faulty reasoning | Tricherie | - |
| 960 | fr | 7 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 962 | fr | 5 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 963 | fr | 6 | Cheating | Obstruction | Insufficiency | Tricherie | - |
| 969 | fr | 6 | Cheating | Obstruction | aucun sophisme | Tricherie | - |
| 970 | fr | 5 | Cheating | Influence | Insufficiency | Tricherie | - |
| 971 | fr | 4 | Cheating | Influence | aucun sophisme | Tricherie | - |
| 974 | fr | 3 | Cheating | Misleading language | Insufficiency | Tricherie | - |
| 975 | fr | 4 | Cheating | Cheating | aucun sophisme | Tricherie | - |
| 980 | fr | 5 | Cheating | Cheating | Insufficiency | Tricherie | - |
| 982 | fr | 5 | Cheating | Insufficiency | Cheating | Tricherie | - |
| 983 | fr | 5 | Cheating | Obstruction | Cheating | Tricherie | Obstruction |
| 987 | fr | 4 | Cheating | Insufficiency | aucun sophisme | Tricherie | - |
| 989 | fr | 4 | Cheating | Faulty reasoning | Cheating | Tricherie | - |
| 1002 | fr | 5 | Cheating | Obstruction | aucun sophisme | Tricherie | - |
| 1007 | fr | 5 | Cheating | aucun sophisme | Insufficiency | Tricherie | - |
| 1017 | fr | 5 | Cheating | Insufficiency | aucun sophisme | Tricherie | - |
| 1019 | fr | 5 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1039 | fr | 7 | Cheating | Influence | Misleading language | Tricherie | - |
| 1040 | fr | 8 | Cheating | Influence | aucun sophisme | Tricherie | - |
| 1052 | fr | 9 | Cheating | Influence | aucun sophisme | Tricherie | - |
| 1054 | fr | 8 | Cheating | Obstruction | aucun sophisme | Tricherie | - |
| 1065 | fr | 5 | Cheating | Influence | aucun sophisme | Tricherie | - |
| 1066 | fr | 6 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1067 | fr | 7 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1069 | fr | 7 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1072 | fr | 7 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1082 | fr | 7 | Cheating | Faulty reasoning | aucun sophisme | Tricherie | - |
| 1090 | fr | 4 | Cheating | Obstruction | Influence | Tricherie | - |
| 1096 | fr | 8 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 1101 | fr | 9 | Cheating | Faulty reasoning | aucun sophisme | Tricherie | - |
| 1105 | fr | 7 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 1111 | fr | 8 | Cheating | Insufficiency | aucun sophisme | Tricherie | - |
| 1113 | fr | 8 | Cheating | Faulty reasoning | aucun sophisme | Tricherie | - |
| 1115 | fr | 8 | Cheating | Faulty reasoning | aucun sophisme | Tricherie | - |
| 1118 | fr | 8 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1119 | fr | 5 | Cheating | Faulty reasoning | Insufficiency | Tricherie | Insufficiency |
| 1120 | fr | 6 | Cheating | Insufficiency | Faulty reasoning | Tricherie | - |
| 1122 | fr | 7 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 1123 | fr | 7 | Cheating | Faulty reasoning | Insufficiency | Tricherie | Mathematical error |
| 1136 | fr | 8 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1138 | fr | 6 | Cheating | aucun sophisme | Faulty reasoning | Tricherie | - |
| 1146 | fr | 5 | Cheating | Influence | aucun sophisme | Tricherie | - |
| 1149 | fr | 8 | Cheating | Insufficiency | Faulty reasoning | Tricherie | - |
| 1152 | fr | 8 | Cheating | Faulty reasoning | aucun sophisme | Tricherie | - |
| 1161 | fr | 8 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 1165 | fr | 7 | Cheating | Faulty reasoning | Cheating | Tricherie | - |
| 1166 | fr | 8 | Cheating | Cheating | Insufficiency | Tricherie | - |
| 1167 | fr | 8 | Cheating | Cheating | Influence | Tricherie | - |
| 1176 | fr | 5 | Cheating | Influence | Cheating | Tricherie | - |
| 1177 | fr | 6 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 1185 | fr | 6 | Cheating | Obstruction | Influence | Tricherie | - |
| 1187 | fr | 7 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1188 | fr | 6 | Cheating | Faulty reasoning | Cheating | Tricherie | - |
| 1189 | fr | 7 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 1190 | fr | 7 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1194 | fr | 6 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 1195 | fr | 7 | Cheating | Influence | aucun sophisme | Tricherie | - |
| 1197 | fr | 6 | Cheating | Insufficiency | Cheating | Tricherie | - |
| 1200 | fr | 6 | Cheating | Insufficiency | Faulty reasoning | Tricherie | - |
| 1203 | fr | 6 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1204 | fr | 7 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1205 | fr | 7 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 1207 | fr | 8 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1210 | fr | 7 | Cheating | Influence | Faulty reasoning | Tricherie | - |
| 1211 | fr | 8 | Cheating | Insufficiency | aucun sophisme | Tricherie | - |
| 1214 | fr | 7 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1218 | fr | 6 | Cheating | aucun sophisme | Insufficiency | Tricherie | - |
| 1226 | fr | 4 | Cheating | aucun sophisme | Insufficiency | Tricherie | - |
| 1229 | fr | 6 | Cheating | Faulty reasoning | Influence | Tricherie | - |
| 1231 | fr | 6 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1242 | fr | 3 | Cheating | Faulty reasoning | aucun sophisme | Tricherie | - |
| 1243 | fr | 4 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1244 | fr | 5 | Cheating | Insufficiency | aucun sophisme | Tricherie | - |
| 1247 | fr | 5 | Cheating | Misleading language | Insufficiency | Tricherie | - |
| 1251 | fr | 6 | Cheating | Insufficiency | Faulty reasoning | Tricherie | - |
| 1254 | fr | 7 | Cheating | Faulty reasoning | aucun sophisme | Tricherie | - |
| 1259 | fr | 4 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1260 | fr | 5 | Cheating | Influence | Faulty reasoning | Tricherie | - |
| 1264 | fr | 6 | Cheating | aucun sophisme | Cheating | Tricherie | - |
| 1265 | fr | 6 | Cheating | aucun sophisme | Insufficiency | Tricherie | - |
| 1269 | fr | 5 | Cheating | Misleading language | aucun sophisme | Tricherie | - |
| 1272 | fr | 7 | Cheating | Faulty reasoning | Insufficiency | Tricherie | - |
| 1274 | fr | 6 | Cheating | Influence | Insufficiency | Tricherie | - |
| 1277 | fr | 5 | Cheating | Insufficiency | Faulty reasoning | Tricherie | - |
| 1282 | fr | 3 | Obstruction | Faulty reasoning | Cheating | Obstruction | - |
| 1283 | fr | 4 | Obstruction | Cheating | Insufficiency | Obstruction | - |
| 1285 | fr | 5 | Obstruction | aucun sophisme | Insufficiency | Obstruction | - |
| 1286 | fr | 4 | Obstruction | Obstruction | Insufficiency | Obstruction | - |
| 1287 | fr | 3 | Obstruction | Obstruction | Faulty reasoning | Obstruction | - |
| 1288 | fr | 4 | Obstruction | Influence | aucun sophisme | Obstruction | - |
| 1290 | fr | 5 | Obstruction | Influence | Faulty reasoning | Obstruction | - |
| 1292 | fr | 5 | Obstruction | Influence | Faulty reasoning | Obstruction | Insufficiency |
| 1295 | fr | 4 | Obstruction | Faulty reasoning | Insufficiency | Obstruction | - |
| 1298 | fr | 4 | Obstruction | aucun sophisme | Insufficiency | Obstruction | Misleading language |
| 1299 | fr | 4 | Obstruction | aucun sophisme | Mathematical error | Obstruction | - |
| 1301 | fr | 4 | Obstruction | aucun sophisme | Insufficiency | Obstruction | - |
| 1305 | fr | 4 | Obstruction | Influence | Faulty reasoning | Obstruction | - |
| 1308 | fr | 7 | Obstruction | Influence | Insufficiency | Obstruction | - |
| 1312 | fr | 2 | Obstruction | aucun sophisme | Obstruction | Obstruction | - |
| 1323 | fr | 7 | Obstruction | Influence | Insufficiency | Obstruction | - |
| 1326 | fr | 6 | Obstruction | Influence | Insufficiency | Obstruction | Insufficiency |
| 1330 | fr | 5 | Obstruction | Obstruction | Faulty reasoning | Obstruction | - |
| 1331 | fr | 5 | Obstruction | Faulty reasoning | Obstruction | Obstruction | Faulty reasoning |
| 1338 | fr | 5 | Obstruction | aucun sophisme | Obstruction | Obstruction | - |
| 1339 | fr | 6 | Obstruction | Obstruction | Cheating | Obstruction | - |
| 1340 | fr | 7 | Obstruction | Misleading language | aucun sophisme | Obstruction | - |
| 1342 | fr | 5 | Obstruction | Obstruction | aucun sophisme | Obstruction | - |
| 1346 | fr | 4 | Obstruction | aucun sophisme | Cheating | Obstruction | - |
| 1347 | fr | 5 | Obstruction | Insufficiency | Influence | Obstruction | - |
| 1348 | fr | 6 | Obstruction | Obstruction | Insufficiency | Obstruction | - |
| 1352 | fr | 3 | Obstruction | Cheating | Influence | Obstruction | - |
| 1353 | fr | 4 | Obstruction | Misleading language | Faulty reasoning | Obstruction | - |
| 1354 | fr | 4 | Obstruction | Faulty reasoning | Influence | Obstruction | - |
| 1355 | fr | 4 | Obstruction | Obstruction | Faulty reasoning | Obstruction | - |
| 1356 | fr | 5 | Obstruction | Obstruction | Cheating | Obstruction | - |
| 1359 | fr | 5 | Obstruction | Obstruction | Cheating | Obstruction | - |
| 1361 | fr | 3 | Obstruction | Obstruction | Cheating | Obstruction | - |
| 1365 | fr | 4 | Obstruction | Cheating | Faulty reasoning | Obstruction | Cheating,Insufficiency |
| 1367 | fr | 5 | Obstruction | Faulty reasoning | Cheating | Obstruction | - |
| 1368 | fr | 4 | Obstruction | Influence | aucun sophisme | Obstruction | - |
| 1371 | fr | 3 | Obstruction | Influence | Cheating | Obstruction | Faulty reasoning |
| 1372 | fr | 4 | Obstruction | Faulty reasoning | Insufficiency | Obstruction | - |
| 1374 | fr | 5 | Obstruction | Faulty reasoning | Cheating | Obstruction | - |
| 1375 | fr | 5 | Obstruction | Influence | aucun sophisme | Obstruction | - |
| 1379 | fr | 5 | Obstruction | Influence | aucun sophisme | Obstruction | - |
| 1381 | fr | 4 | Obstruction | Faulty reasoning | Cheating | Obstruction | - |
| 1382 | fr | 5 | Obstruction | Influence | Insufficiency | Obstruction | - |
| 1383 | fr | 6 | Obstruction | Influence | Faulty reasoning | Obstruction | - |
| 1384 | fr | 5 | Obstruction | Influence | Insufficiency | Obstruction | - |
| 1386 | fr | 4 | Obstruction | Influence | Faulty reasoning | Obstruction | - |
| 1388 | fr | 5 | Obstruction | Obstruction | Influence | Obstruction | - |
| 1389 | fr | 5 | Obstruction | Influence | Obstruction | Obstruction | - |
| 1390 | fr | 5 | Obstruction | Influence | Cheating | Obstruction | - |
| 1391 | fr | 5 | Obstruction | Insufficiency | Faulty reasoning | Obstruction | - |
| 1392 | fr | 4 | Obstruction | Obstruction | Faulty reasoning | Obstruction | - |
| 1393 | fr | 5 | Obstruction | Obstruction | Cheating | Obstruction | - |
| 1394 | fr | 5 | Obstruction | Obstruction | Cheating | Obstruction | - |
| 1396 | fr | 5 | Obstruction | Influence | Faulty reasoning | Obstruction | - |
| 1397 | fr | 5 | Obstruction | Faulty reasoning | Insufficiency | Obstruction | - |
| 1402 | fr | 4 | Obstruction | Influence | Misleading language | Obstruction | - |
| 1404 | fr | 5 | Obstruction | Influence | Cheating | Obstruction | - |

## taxonomy_en — n = 1400

- famille exacte stricte : 219/1400 (0.156) -> 246/1400 (0.176)
- famille exacte texte partage : 225/1400 (0.161) -> 253/1400 (0.181)
- signalement : 839/1400 (0.599) -> 816/1400 (0.583)
- famille stricte gagnee/seule : 70 / 43 (McNemar p = 0.01409)
- signalement gagne/seul : 56 / 79 (McNemar p = 0.05789)
- transitions : {'family A->B': 227, 'same': 1038, 'none->family': 56, 'family->none': 79}

| profondeur | n | signalement a->b | famille stricte a->b | famille texte partage a->b |
|---|---|---|---|---|
| 10 | 1 | 0/1 -> 0/1 | 0/1 -> 0/1 | 0/1 -> 0/1 |
| 2 | 21 | 16/21 -> 16/21 | 4/21 -> 8/21 | 4/21 -> 8/21 |
| 3 | 63 | 51/63 -> 43/63 | 18/63 -> 16/63 | 18/63 -> 16/63 |
| 4 | 249 | 185/249 -> 171/249 | 57/249 -> 56/249 | 59/249 -> 57/249 |
| 5 | 464 | 309/464 -> 310/464 | 75/464 -> 87/464 | 78/464 -> 92/464 |
| 6 | 294 | 165/294 -> 166/294 | 47/294 -> 53/294 | 47/294 -> 54/294 |
| 7 | 218 | 77/218 -> 75/218 | 16/218 -> 22/218 | 16/218 -> 22/218 |
| 8 | 79 | 34/79 -> 33/79 | 2/79 -> 4/79 | 3/79 -> 4/79 |
| 9 | 11 | 2/11 -> 2/11 | 0/11 -> 0/11 | 0/11 -> 0/11 |

Exemples dont la prediction change : 362

| id | langue | profondeur | famille vraie | ancien | nouveau | famille (langue) | autres familles du meme texte |
|---|---|---|---|---|---|---|---|
| 2 | en | 2 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 4 | en | 4 | Insufficiency | Insufficiency | Faulty reasoning | Insufficiency | - |
| 5 | en | 5 | Insufficiency | aucun sophisme | Obstruction | Insufficiency | - |
| 9 | en | 5 | Insufficiency | Insufficiency | Faulty reasoning | Insufficiency | - |
| 12 | en | 6 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 14 | en | 5 | Insufficiency | Insufficiency | Faulty reasoning | Insufficiency | - |
| 16 | en | 5 | Insufficiency | Faulty reasoning | Cheating | Insufficiency | - |
| 17 | en | 6 | Insufficiency | Influence | Cheating | Insufficiency | - |
| 19 | en | 6 | Insufficiency | Cheating | Faulty reasoning | Insufficiency | - |
| 23 | en | 5 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 28 | en | 5 | Insufficiency | Faulty reasoning | Influence | Insufficiency | - |
| 35 | en | 5 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 37 | en | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 41 | en | 5 | Insufficiency | Influence | Insufficiency | Insufficiency | - |
| 43 | en | 4 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 44 | en | 5 | Insufficiency | Influence | Insufficiency | Insufficiency | - |
| 45 | en | 6 | Insufficiency | Influence | aucun sophisme | Insufficiency | - |
| 46 | en | 5 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 47 | en | 5 | Insufficiency | Influence | Insufficiency | Insufficiency | - |
| 48 | en | 5 | Insufficiency | Influence | aucun sophisme | Insufficiency | - |
| 49 | en | 6 | Insufficiency | Influence | Insufficiency | Insufficiency | - |
| 50 | en | 5 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 56 | en | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 57 | en | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 58 | en | 5 | Insufficiency | aucun sophisme | Obstruction | Insufficiency | - |
| 59 | en | 6 | Insufficiency | Insufficiency | Faulty reasoning | Insufficiency | - |
| 61 | en | 4 | Insufficiency | Faulty reasoning | Influence | Insufficiency | - |
| 62 | en | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | Faulty reasoning |
| 69 | en | 5 | Insufficiency | Faulty reasoning | Misleading language | Insufficiency | - |
| 70 | en | 2 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 71 | en | 3 | Insufficiency | Influence | aucun sophisme | Insufficiency | - |
| 72 | en | 4 | Insufficiency | Cheating | Obstruction | Insufficiency | - |
| 74 | en | 6 | Insufficiency | Influence | Obstruction | Insufficiency | - |
| 76 | en | 5 | Insufficiency | Influence | Cheating | Insufficiency | - |
| 77 | en | 5 | Insufficiency | Cheating | Influence | Insufficiency | - |
| 79 | en | 5 | Insufficiency | Faulty reasoning | Cheating | Insufficiency | - |
| 81 | en | 6 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 82 | en | 6 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 83 | en | 5 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 84 | en | 4 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 87 | en | 6 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 89 | en | 7 | Insufficiency | Cheating | aucun sophisme | Insufficiency | - |
| 94 | en | 6 | Insufficiency | Influence | Insufficiency | Insufficiency | - |
| 95 | en | 7 | Insufficiency | Faulty reasoning | aucun sophisme | Insufficiency | - |
| 97 | en | 4 | Insufficiency | Insufficiency | Faulty reasoning | Insufficiency | - |
| 99 | en | 5 | Insufficiency | Misleading language | aucun sophisme | Insufficiency | - |
| 102 | en | 5 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 104 | en | 4 | Insufficiency | Insufficiency | Faulty reasoning | Insufficiency | - |
| 107 | en | 5 | Insufficiency | Influence | Misleading language | Insufficiency | - |
| 109 | en | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 112 | en | 3 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 113 | en | 4 | Insufficiency | Influence | Obstruction | Insufficiency | - |
| 121 | en | 5 | Insufficiency | Obstruction | Faulty reasoning | Insufficiency | - |
| 122 | en | 6 | Insufficiency | Influence | aucun sophisme | Insufficiency | - |
| 123 | en | 6 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 126 | en | 6 | Insufficiency | Insufficiency | Faulty reasoning | Insufficiency | - |
| 127 | en | 4 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 128 | en | 5 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 129 | en | 5 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 133 | en | 2 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 134 | en | 3 | Insufficiency | Faulty reasoning | aucun sophisme | Insufficiency | - |
| 138 | en | 5 | Insufficiency | Influence | aucun sophisme | Insufficiency | - |
| 139 | en | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 141 | en | 4 | Insufficiency | Faulty reasoning | aucun sophisme | Insufficiency | - |
| 142 | en | 5 | Insufficiency | Faulty reasoning | aucun sophisme | Insufficiency | - |
| 143 | en | 5 | Insufficiency | aucun sophisme | Faulty reasoning | Insufficiency | - |
| 145 | en | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 147 | en | 6 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 149 | en | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 150 | en | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 152 | en | 4 | Insufficiency | Misleading language | aucun sophisme | Insufficiency | - |
| 156 | en | 4 | Insufficiency | Faulty reasoning | Cheating | Insufficiency | - |
| 157 | en | 5 | Insufficiency | Cheating | Faulty reasoning | Insufficiency | - |
| 158 | en | 4 | Insufficiency | Cheating | Faulty reasoning | Insufficiency | - |
| 160 | en | 5 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 161 | en | 6 | Insufficiency | Cheating | Faulty reasoning | Insufficiency | - |
| 162 | en | 5 | Insufficiency | Influence | Faulty reasoning | Insufficiency | - |
| 166 | en | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 168 | en | 5 | Insufficiency | Faulty reasoning | Misleading language | Insufficiency | - |
| 169 | en | 4 | Insufficiency | Faulty reasoning | Insufficiency | Insufficiency | - |
| 174 | en | 5 | Insufficiency | Insufficiency | aucun sophisme | Insufficiency | - |
| 178 | en | 4 | Influence | Influence | aucun sophisme | Influence | - |
| 181 | en | 5 | Influence | Faulty reasoning | aucun sophisme | Influence | - |
| 182 | en | 5 | Influence | aucun sophisme | Faulty reasoning | Influence | - |
| 184 | en | 4 | Influence | Misleading language | aucun sophisme | Influence | Misleading language |
| 186 | en | 5 | Influence | aucun sophisme | Misleading language | Influence | - |
| 190 | en | 4 | Influence | Influence | Cheating | Influence | - |
| 191 | en | 5 | Influence | Misleading language | aucun sophisme | Influence | - |
| 193 | en | 6 | Influence | Insufficiency | aucun sophisme | Influence | - |
| 194 | en | 7 | Influence | Influence | Faulty reasoning | Influence | - |
| 195 | en | 7 | Influence | Faulty reasoning | aucun sophisme | Influence | - |
| 207 | en | 6 | Influence | Misleading language | aucun sophisme | Influence | - |
| 211 | en | 5 | Influence | Misleading language | Insufficiency | Influence | - |
| 212 | en | 4 | Influence | Influence | Cheating | Influence | - |
| 214 | en | 6 | Influence | Faulty reasoning | Cheating | Influence | - |
| 216 | en | 6 | Influence | aucun sophisme | Misleading language | Influence | - |
| 217 | en | 5 | Influence | Influence | Misleading language | Influence | - |
| 219 | en | 3 | Influence | Misleading language | aucun sophisme | Influence | - |
| 220 | en | 4 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 222 | en | 5 | Influence | Misleading language | Insufficiency | Influence | - |
| 223 | en | 6 | Influence | Misleading language | aucun sophisme | Influence | - |
| 224 | en | 6 | Influence | Faulty reasoning | Cheating | Influence | - |
| 225 | en | 6 | Influence | Faulty reasoning | aucun sophisme | Influence | - |
| 226 | en | 6 | Influence | aucun sophisme | Obstruction | Influence | - |
| 240 | en | 6 | Influence | aucun sophisme | Misleading language | Influence | - |
| 241 | en | 7 | Influence | Faulty reasoning | aucun sophisme | Influence | - |
| 254 | en | 6 | Influence | aucun sophisme | Obstruction | Influence | - |
| 265 | en | 6 | Influence | Faulty reasoning | Misleading language | Influence | - |
| 267 | en | 5 | Influence | Insufficiency | aucun sophisme | Influence | - |
| 280 | en | 5 | Influence | Obstruction | Insufficiency | Influence | - |
| 281 | en | 5 | Influence | aucun sophisme | Faulty reasoning | Influence | - |
| 287 | en | 5 | Influence | aucun sophisme | Obstruction | Influence | - |
| 292 | en | 5 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 297 | en | 5 | Influence | Faulty reasoning | Obstruction | Influence | - |
| 301 | en | 4 | Influence | Misleading language | Influence | Influence | - |
| 304 | en | 5 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 305 | en | 5 | Influence | Influence | Insufficiency | Influence | - |
| 307 | en | 6 | Influence | aucun sophisme | Influence | Influence | - |
| 309 | en | 6 | Influence | Influence | aucun sophisme | Influence | - |
| 322 | en | 3 | Influence | Faulty reasoning | Misleading language | Influence | - |
| 324 | en | 5 | Influence | Influence | Obstruction | Influence | - |
| 325 | en | 6 | Influence | Faulty reasoning | Influence | Influence | - |
| 332 | en | 4 | Influence | Cheating | Obstruction | Influence | - |
| 333 | en | 5 | Influence | Cheating | Obstruction | Influence | - |
| 338 | en | 5 | Influence | Insufficiency | aucun sophisme | Influence | - |
| 347 | en | 4 | Influence | Cheating | Obstruction | Influence | - |
| 350 | en | 6 | Influence | Influence | Faulty reasoning | Influence | - |
| 351 | en | 4 | Influence | Influence | Cheating | Influence | - |
| 355 | en | 4 | Influence | Insufficiency | Faulty reasoning | Influence | - |
| 364 | en | 6 | Influence | Insufficiency | Faulty reasoning | Influence | - |
| 367 | en | 6 | Influence | aucun sophisme | Insufficiency | Influence | - |
| 368 | en | 6 | Influence | Influence | Insufficiency | Influence | - |
| 372 | en | 7 | Influence | Faulty reasoning | Influence | Influence | - |
| 376 | en | 5 | Influence | aucun sophisme | Influence | Influence | - |
| 393 | en | 5 | Influence | Faulty reasoning | aucun sophisme | Influence | - |
| 400 | en | 6 | Influence | Influence | Cheating | Influence | - |
| 401 | en | 6 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 402 | en | 6 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 409 | en | 6 | Influence | Influence | aucun sophisme | Influence | - |
| 412 | en | 5 | Influence | Faulty reasoning | aucun sophisme | Influence | - |
| 418 | en | 5 | Influence | Influence | Misleading language | Influence | - |
| 422 | en | 5 | Influence | aucun sophisme | Influence | Influence | - |
| 424 | en | 7 | Influence | Influence | Cheating | Influence | - |
| 430 | en | 5 | Influence | aucun sophisme | Influence | Influence | - |
| 437 | en | 7 | Influence | aucun sophisme | Influence | Influence | - |
| 438 | en | 7 | Influence | Misleading language | Influence | Influence | - |
| 442 | en | 7 | Influence | aucun sophisme | Influence | Influence | - |
| 446 | en | 8 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 452 | en | 5 | Influence | Misleading language | Influence | Influence | - |
| 457 | en | 5 | Influence | Obstruction | aucun sophisme | Influence | - |
| 459 | en | 7 | Influence | Influence | Cheating | Influence | - |
| 460 | en | 7 | Influence | Obstruction | Influence | Influence | - |
| 465 | en | 6 | Influence | Faulty reasoning | Obstruction | Influence | - |
| 470 | en | 7 | Influence | Faulty reasoning | Cheating | Influence | - |
| 471 | en | 6 | Influence | aucun sophisme | Insufficiency | Influence | - |
| 477 | en | 7 | Influence | Faulty reasoning | Insufficiency | Influence | Cheating,Obstruction |
| 482 | en | 8 | Influence | Faulty reasoning | Influence | Influence | - |
| 494 | en | 6 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 495 | en | 5 | Influence | Influence | Faulty reasoning | Influence | - |
| 501 | en | 6 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 503 | en | 6 | Influence | Faulty reasoning | Insufficiency | Influence | - |
| 504 | en | 6 | Influence | Cheating | Influence | Influence | - |
| 508 | en | 6 | Influence | Faulty reasoning | Obstruction | Influence | - |
| 511 | en | 3 | Influence | aucun sophisme | Obstruction | Influence | - |
| 518 | en | 4 | Influence | aucun sophisme | Influence | Influence | - |
| 520 | en | 5 | Influence | aucun sophisme | Influence | Influence | - |
| 1406 | en | 4 | Influence | aucun sophisme | Influence | Influence | - |
| 523 | en | 5 | Influence | aucun sophisme | Influence | Influence | - |
| 524 | en | 6 | Influence | aucun sophisme | Influence | Influence | - |
| 573 | en | 7 | Influence | aucun sophisme | Obstruction | Influence | - |
| 577 | en | 7 | Influence | aucun sophisme | Influence | Influence | - |
| 588 | en | 6 | Influence | aucun sophisme | Influence | Influence | - |
| 598 | en | 5 | Mathematical error | Faulty reasoning | Insufficiency | Mathematical error | - |
| 604 | en | 5 | Mathematical error | Faulty reasoning | Insufficiency | Mathematical error | - |
| 618 | en | 4 | Mathematical error | Faulty reasoning | Insufficiency | Mathematical error | - |
| 621 | en | 3 | Mathematical error | Insufficiency | Faulty reasoning | Mathematical error | - |
| 622 | en | 4 | Mathematical error | Insufficiency | Faulty reasoning | Mathematical error | - |
| 625 | en | 4 | Mathematical error | Faulty reasoning | Insufficiency | Mathematical error | - |
| 638 | en | 5 | Mathematical error | Insufficiency | Faulty reasoning | Mathematical error | - |
| 649 | en | 5 | Mathematical error | Insufficiency | Faulty reasoning | Mathematical error | - |
| 652 | en | 4 | Mathematical error | Faulty reasoning | Mathematical error | Mathematical error | - |
| 656 | en | 5 | Mathematical error | aucun sophisme | Faulty reasoning | Mathematical error | - |
| 658 | en | 3 | Mathematical error | Faulty reasoning | Obstruction | Mathematical error | - |
| 662 | en | 5 | Mathematical error | Faulty reasoning | aucun sophisme | Mathematical error | - |
| 664 | en | 5 | Mathematical error | Faulty reasoning | aucun sophisme | Mathematical error | - |
| 667 | en | 3 | Mathematical error | Misleading language | aucun sophisme | Mathematical error | - |
| 669 | en | 5 | Mathematical error | Faulty reasoning | Mathematical error | Mathematical error | - |
| 679 | en | 5 | Mathematical error | Faulty reasoning | Insufficiency | Mathematical error | - |
| 680 | en | 5 | Mathematical error | Faulty reasoning | Insufficiency | Mathematical error | - |
| 685 | en | 5 | Mathematical error | aucun sophisme | Faulty reasoning | Mathematical error | - |
| 686 | en | 5 | Mathematical error | Obstruction | Insufficiency | Mathematical error | - |
| 690 | en | 3 | Mathematical error | Mathematical error | aucun sophisme | Mathematical error | - |
| 695 | en | 4 | Mathematical error | Faulty reasoning | Insufficiency | Mathematical error | - |
| 697 | en | 2 | Faulty reasoning | Influence | Faulty reasoning | Faulty reasoning | - |
| 700 | en | 5 | Faulty reasoning | Obstruction | Faulty reasoning | Faulty reasoning | - |
| 701 | en | 4 | Faulty reasoning | Misleading language | Cheating | Faulty reasoning | - |
| 702 | en | 4 | Faulty reasoning | Insufficiency | aucun sophisme | Faulty reasoning | - |
| 706 | en | 4 | Faulty reasoning | aucun sophisme | Cheating | Faulty reasoning | Cheating |
| 711 | en | 5 | Faulty reasoning | Insufficiency | Faulty reasoning | Faulty reasoning | - |
| 712 | en | 4 | Faulty reasoning | Faulty reasoning | Insufficiency | Faulty reasoning | - |
| 713 | en | 4 | Faulty reasoning | Cheating | Faulty reasoning | Faulty reasoning | - |
| 718 | en | 4 | Faulty reasoning | Faulty reasoning | Insufficiency | Faulty reasoning | - |
| 735 | en | 3 | Faulty reasoning | Faulty reasoning | aucun sophisme | Faulty reasoning | - |
| 737 | en | 5 | Faulty reasoning | Faulty reasoning | Insufficiency | Faulty reasoning | - |
| 739 | en | 5 | Faulty reasoning | Insufficiency | aucun sophisme | Faulty reasoning | - |
| 753 | en | 4 | Faulty reasoning | Misleading language | aucun sophisme | Faulty reasoning | - |
| 754 | en | 4 | Faulty reasoning | Faulty reasoning | Insufficiency | Faulty reasoning | - |
| 760 | en | 4 | Faulty reasoning | Faulty reasoning | Insufficiency | Faulty reasoning | - |
| 765 | en | 5 | Faulty reasoning | aucun sophisme | Insufficiency | Faulty reasoning | - |
| 766 | en | 5 | Faulty reasoning | aucun sophisme | Insufficiency | Faulty reasoning | - |
| 768 | en | 4 | Faulty reasoning | Faulty reasoning | aucun sophisme | Faulty reasoning | - |
| 772 | en | 5 | Faulty reasoning | Cheating | Obstruction | Faulty reasoning | Obstruction |
| 774 | en | 4 | Faulty reasoning | Insufficiency | aucun sophisme | Faulty reasoning | - |
| 775 | en | 4 | Faulty reasoning | Insufficiency | aucun sophisme | Faulty reasoning | - |
| 777 | en | 3 | Faulty reasoning | Faulty reasoning | aucun sophisme | Faulty reasoning | - |
| 780 | en | 4 | Faulty reasoning | Faulty reasoning | aucun sophisme | Faulty reasoning | - |
| 801 | en | 4 | Misleading language | Faulty reasoning | aucun sophisme | Misleading language | - |
| 802 | en | 4 | Misleading language | aucun sophisme | Insufficiency | Misleading language | - |
| 807 | en | 5 | Misleading language | aucun sophisme | Misleading language | Misleading language | - |
| 815 | en | 6 | Misleading language | Obstruction | Faulty reasoning | Misleading language | - |
| 820 | en | 5 | Misleading language | Misleading language | Influence | Misleading language | - |
| 825 | en | 6 | Misleading language | Misleading language | Insufficiency | Misleading language | - |
| 831 | en | 5 | Misleading language | Influence | Faulty reasoning | Misleading language | - |
| 833 | en | 2 | Misleading language | Faulty reasoning | aucun sophisme | Misleading language | - |
| 841 | en | 4 | Misleading language | Faulty reasoning | aucun sophisme | Misleading language | - |
| 852 | en | 5 | Misleading language | aucun sophisme | Influence | Misleading language | - |
| 856 | en | 4 | Misleading language | Misleading language | aucun sophisme | Misleading language | - |
| 860 | en | 4 | Misleading language | Misleading language | aucun sophisme | Misleading language | - |
| 861 | en | 5 | Misleading language | aucun sophisme | Misleading language | Misleading language | - |
| 865 | en | 4 | Misleading language | Faulty reasoning | Misleading language | Misleading language | - |
| 866 | en | 5 | Misleading language | Misleading language | Faulty reasoning | Misleading language | - |
| 882 | en | 5 | Misleading language | aucun sophisme | Cheating | Misleading language | Cheating |
| 883 | en | 4 | Misleading language | Influence | Misleading language | Misleading language | - |
| 890 | en | 4 | Cheating | Obstruction | Influence | Cheating | - |
| 892 | en | 6 | Cheating | Faulty reasoning | Insufficiency | Cheating | Influence |
| 894 | en | 7 | Cheating | Faulty reasoning | Misleading language | Cheating | - |
| 896 | en | 5 | Cheating | Cheating | Insufficiency | Cheating | - |
| 899 | en | 6 | Cheating | Influence | aucun sophisme | Cheating | - |
| 901 | en | 7 | Cheating | Obstruction | aucun sophisme | Cheating | - |
| 902 | en | 7 | Cheating | aucun sophisme | Insufficiency | Cheating | - |
| 904 | en | 5 | Cheating | Insufficiency | Faulty reasoning | Cheating | - |
| 908 | en | 4 | Cheating | Influence | Faulty reasoning | Cheating | - |
| 909 | en | 5 | Cheating | Insufficiency | Cheating | Cheating | - |
| 911 | en | 6 | Cheating | Misleading language | Insufficiency | Cheating | - |
| 914 | en | 6 | Cheating | Influence | Obstruction | Cheating | Obstruction |
| 915 | en | 6 | Cheating | Obstruction | aucun sophisme | Cheating | - |
| 917 | en | 6 | Cheating | Cheating | Influence | Cheating | - |
| 918 | en | 7 | Cheating | aucun sophisme | Cheating | Cheating | Misleading language |
| 922 | en | 7 | Cheating | Faulty reasoning | Insufficiency | Cheating | Influence |
| 930 | en | 4 | Cheating | Influence | Insufficiency | Cheating | - |
| 935 | en | 5 | Cheating | Misleading language | Insufficiency | Cheating | - |
| 937 | en | 5 | Cheating | Influence | Insufficiency | Cheating | - |
| 941 | en | 5 | Cheating | Cheating | aucun sophisme | Cheating | - |
| 944 | en | 5 | Cheating | Misleading language | aucun sophisme | Cheating | - |
| 945 | en | 5 | Cheating | Faulty reasoning | Misleading language | Cheating | - |
| 948 | en | 4 | Cheating | Influence | Faulty reasoning | Cheating | - |
| 949 | en | 5 | Cheating | Influence | Faulty reasoning | Cheating | - |
| 953 | en | 3 | Cheating | Insufficiency | Obstruction | Cheating | - |
| 958 | en | 6 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 960 | en | 7 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 961 | en | 6 | Cheating | Influence | Faulty reasoning | Cheating | - |
| 970 | en | 5 | Cheating | Faulty reasoning | aucun sophisme | Cheating | - |
| 971 | en | 4 | Cheating | Influence | aucun sophisme | Cheating | - |
| 973 | en | 2 | Cheating | Obstruction | Cheating | Cheating | - |
| 974 | en | 3 | Cheating | Insufficiency | aucun sophisme | Cheating | - |
| 978 | en | 7 | Cheating | Insufficiency | Faulty reasoning | Cheating | - |
| 984 | en | 4 | Cheating | Faulty reasoning | Misleading language | Cheating | - |
| 985 | en | 5 | Cheating | aucun sophisme | Obstruction | Cheating | - |
| 986 | en | 5 | Cheating | Influence | Faulty reasoning | Cheating | - |
| 987 | en | 4 | Cheating | Faulty reasoning | aucun sophisme | Cheating | - |
| 990 | en | 5 | Cheating | Insufficiency | Faulty reasoning | Cheating | - |
| 991 | en | 4 | Cheating | Faulty reasoning | Cheating | Cheating | - |
| 998 | en | 5 | Cheating | Faulty reasoning | aucun sophisme | Cheating | - |
| 1017 | en | 5 | Cheating | Faulty reasoning | aucun sophisme | Cheating | - |
| 1024 | en | 3 | Cheating | Faulty reasoning | aucun sophisme | Cheating | - |
| 1035 | en | 8 | Cheating | Faulty reasoning | aucun sophisme | Cheating | - |
| 1046 | en | 8 | Cheating | Influence | Faulty reasoning | Cheating | - |
| 1054 | en | 8 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1066 | en | 6 | Cheating | Influence | Faulty reasoning | Cheating | - |
| 1067 | en | 7 | Cheating | Influence | Insufficiency | Cheating | - |
| 1086 | en | 7 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1091 | en | 5 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1092 | en | 6 | Cheating | Insufficiency | Faulty reasoning | Cheating | - |
| 1093 | en | 7 | Cheating | aucun sophisme | Insufficiency | Cheating | - |
| 1095 | en | 8 | Cheating | Faulty reasoning | aucun sophisme | Cheating | - |
| 1107 | en | 8 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1136 | en | 8 | Cheating | Influence | aucun sophisme | Cheating | - |
| 1138 | en | 6 | Cheating | Influence | aucun sophisme | Cheating | - |
| 1141 | en | 8 | Cheating | aucun sophisme | Insufficiency | Cheating | - |
| 1146 | en | 5 | Cheating | aucun sophisme | Insufficiency | Cheating | - |
| 1161 | en | 8 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1171 | en | 8 | Cheating | Faulty reasoning | Cheating | Cheating | Faulty reasoning |
| 1173 | en | 6 | Cheating | aucun sophisme | Insufficiency | Cheating | - |
| 1174 | en | 3 | Cheating | Influence | Insufficiency | Cheating | - |
| 1177 | en | 6 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1184 | en | 5 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1185 | en | 6 | Cheating | Faulty reasoning | Cheating | Cheating | - |
| 1190 | en | 7 | Cheating | Insufficiency | Faulty reasoning | Cheating | - |
| 1194 | en | 6 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1195 | en | 7 | Cheating | Influence | aucun sophisme | Cheating | - |
| 1202 | en | 5 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1203 | en | 6 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1204 | en | 7 | Cheating | Influence | Insufficiency | Cheating | - |
| 1207 | en | 8 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1210 | en | 7 | Cheating | Influence | aucun sophisme | Cheating | - |
| 1211 | en | 8 | Cheating | aucun sophisme | Insufficiency | Cheating | - |
| 1212 | en | 7 | Cheating | Influence | Faulty reasoning | Cheating | - |
| 1213 | en | 8 | Cheating | Misleading language | Faulty reasoning | Cheating | - |
| 1214 | en | 7 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1218 | en | 6 | Cheating | aucun sophisme | Insufficiency | Cheating | - |
| 1226 | en | 4 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1228 | en | 6 | Cheating | Influence | aucun sophisme | Cheating | - |
| 1229 | en | 6 | Cheating | aucun sophisme | Influence | Cheating | - |
| 1231 | en | 6 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1232 | en | 7 | Cheating | Faulty reasoning | Cheating | Cheating | - |
| 1251 | en | 6 | Cheating | Insufficiency | Faulty reasoning | Cheating | - |
| 1253 | en | 7 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1260 | en | 5 | Cheating | Influence | aucun sophisme | Cheating | - |
| 1264 | en | 6 | Cheating | Faulty reasoning | aucun sophisme | Cheating | - |
| 1269 | en | 5 | Cheating | aucun sophisme | Insufficiency | Cheating | - |
| 1272 | en | 7 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1273 | en | 6 | Cheating | Faulty reasoning | Insufficiency | Cheating | - |
| 1274 | en | 6 | Cheating | Influence | Insufficiency | Cheating | - |
| 1275 | en | 5 | Cheating | Faulty reasoning | aucun sophisme | Cheating | - |
| 1276 | en | 5 | Cheating | Faulty reasoning | aucun sophisme | Cheating | - |
| 1283 | en | 4 | Obstruction | Faulty reasoning | Insufficiency | Obstruction | - |
| 1287 | en | 3 | Obstruction | Influence | Faulty reasoning | Obstruction | - |
| 1289 | en | 5 | Obstruction | Faulty reasoning | Obstruction | Obstruction | - |
| 1291 | en | 4 | Obstruction | Insufficiency | aucun sophisme | Obstruction | - |
| 1292 | en | 5 | Obstruction | Influence | Faulty reasoning | Obstruction | - |
| 1295 | en | 4 | Obstruction | Faulty reasoning | Insufficiency | Obstruction | - |
| 1298 | en | 4 | Obstruction | Insufficiency | Faulty reasoning | Obstruction | - |
| 1307 | en | 6 | Obstruction | Faulty reasoning | Insufficiency | Obstruction | - |
| 1312 | en | 2 | Obstruction | aucun sophisme | Faulty reasoning | Obstruction | - |
| 1316 | en | 6 | Obstruction | aucun sophisme | Obstruction | Obstruction | - |
| 1317 | en | 6 | Obstruction | Cheating | Obstruction | Obstruction | - |
| 1318 | en | 7 | Obstruction | Influence | Obstruction | Obstruction | Cheating |
| 1323 | en | 7 | Obstruction | Insufficiency | aucun sophisme | Obstruction | - |
| 1326 | en | 6 | Obstruction | Influence | Faulty reasoning | Obstruction | - |
| 1330 | en | 5 | Obstruction | Insufficiency | aucun sophisme | Obstruction | - |
| 1339 | en | 6 | Obstruction | aucun sophisme | Misleading language | Obstruction | - |
| 1340 | en | 7 | Obstruction | Misleading language | aucun sophisme | Obstruction | - |
| 1341 | en | 6 | Obstruction | aucun sophisme | Obstruction | Obstruction | - |
| 1342 | en | 5 | Obstruction | aucun sophisme | Obstruction | Obstruction | - |
| 1344 | en | 6 | Obstruction | Cheating | Insufficiency | Obstruction | - |
| 1346 | en | 4 | Obstruction | Faulty reasoning | aucun sophisme | Obstruction | - |
| 1347 | en | 5 | Obstruction | Cheating | Faulty reasoning | Obstruction | - |
| 1348 | en | 6 | Obstruction | Insufficiency | Faulty reasoning | Obstruction | Cheating,Influence |
| 1350 | en | 4 | Obstruction | Insufficiency | Faulty reasoning | Obstruction | - |
| 1356 | en | 5 | Obstruction | Faulty reasoning | Cheating | Obstruction | - |
| 1363 | en | 5 | Obstruction | Cheating | Faulty reasoning | Obstruction | - |
| 1375 | en | 5 | Obstruction | Insufficiency | aucun sophisme | Obstruction | - |
| 1378 | en | 5 | Obstruction | Faulty reasoning | Cheating | Obstruction | - |
| 1379 | en | 5 | Obstruction | aucun sophisme | Misleading language | Obstruction | - |
| 1380 | en | 6 | Obstruction | Faulty reasoning | aucun sophisme | Obstruction | - |
| 1383 | en | 6 | Obstruction | Influence | Cheating | Obstruction | - |
| 1384 | en | 5 | Obstruction | Cheating | Insufficiency | Obstruction | - |
| 1389 | en | 5 | Obstruction | aucun sophisme | Obstruction | Obstruction | - |
| 1391 | en | 5 | Obstruction | Influence | Faulty reasoning | Obstruction | - |
| 1392 | en | 4 | Obstruction | Faulty reasoning | Obstruction | Obstruction | - |
| 1395 | en | 5 | Obstruction | Influence | Faulty reasoning | Obstruction | - |
| 1396 | en | 5 | Obstruction | Influence | Faulty reasoning | Obstruction | - |

