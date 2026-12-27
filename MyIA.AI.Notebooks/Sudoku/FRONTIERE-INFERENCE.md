# Frontière de l'inférence pure : règles écartées et grilles restantes

Le solveur [`InferenceSolver`](scripts/inference_trace.py) n'applique que des règles nommées : il ne
suppose jamais une valeur et ne revient jamais en arrière. Cette page dit, pour chaque technique de la
liste de fermeture de l'issue #27533, si elle est dans `RULE_ORDER` ou pourquoi elle n'y est pas,
puis elle publie les grilles des corpus du pilote que ces règles ne résolvent pas.

## Les techniques de la liste

| Technique | Statut | Où elle est jouée, ou pourquoi elle est écartée |
|---|---|---|
| Turbot | écarté : déjà joué | chaîne à trois liens d'un même chiffre : `x_chain` et les motifs nommés joués avant elle |
| Paire et triple verrouillés | écartés : déjà joués | `naked_pair` et `naked_triple`, une fois dans la ligne ou la colonne, une fois dans le bloc |
| Poisson sashimi | joué | `finned_x_wing` et `finned_swordfish` |
| Poissons simples d'ordre 5 et plus | écartés : redondants | théorème du complément, ci-dessous |
| Poissons à ailerons d'ordre 4 et plus | écartés : sans effet sur les grilles restantes | non redondants en général, ci-dessous |
| ALS | intégré pour ALS-XZ | `als_xz` ; les chaînes d'ALS et le Death Blossom ne sont pas portés, leur effet n'est pas mesuré |
| AIC | intégré | `aic` |
| Sue de Coq | intégré | `sue_de_coq` |
| Forçage | écarté comme règle | essai et retour arrière ; mesuré à part, ci-dessous |

Hors de cette liste, la carte des techniques de l'issue recense d'autres familles qui ne sont pas
portées, entre autres les exclusions de sous-ensembles, les poissons franken et mutants, les ailes
WXYZ et l'exocet. Leur effet sur les grilles restantes n'est pas mesuré.

### Turbot, paire et triple verrouillés

Un turbot relie deux liens forts d'un même chiffre par un lien faible : c'est une chaîne X à trois
liens. Sur des motifs d'un chiffre tirés au hasard, une fois les singletons cachés, les candidats
verrouillés et les motifs à chaîne joués jusqu'au point fixe, il ne reste aucune élimination de turbot.

Une paire verrouillée est une paire nue dont les deux cases appartiennent à la fois à une ligne (ou une
colonne) et à un bloc. `naked_pair` balaie les deux unités et fait les deux éliminations en deux pas ;
`naked_triple` fait de même pour le triple.

### Poisson sashimi

Un poisson à ailerons est *sashimi* quand une unité de base n'a plus qu'une seule position dans les
couvertures, ses autres positions étant des ailerons. La justification du poisson à ailerons reste
valable dans ce cas, et `_finned_fish` la joue : chaque base doit seulement porter au moins deux positions,
ailerons compris. Une base réduite à une seule position au total est un singleton caché, joué bien
avant. Les ailerons sont limités à trois cases d'un même bloc.

### Poissons d'ordre 5 et plus

Pour un chiffre donné, notons *m* le nombre de lignes où il reste à placer (autant que de colonnes,
donc au plus neuf). Si *k* lignes forment un poisson sur *k* colonnes, les *m − k* colonnes restantes
n'ont de candidats que dans les *m − k* lignes restantes : c'est un poisson d'ordre *m − k* dans l'autre
orientation, avec les mêmes éliminations. Comme *m* vaut au plus neuf, un poisson d'ordre 5 ou plus a
toujours un complément d'ordre 4 au plus : `x_wing`, `swordfish`, `jellyfish`, ou un singleton caché
quand *m − k* vaut 1.

Avec des ailerons, le complément porte les mêmes ailerons tant qu'aucune unité hors de la base n'a
tous ses candidats dans les couvertures. Sinon un des ailerons est forcé, et un poisson d'ordre élevé
peut éliminer ce que les ordres inférieurs ne voient pas : un motif d'ordre 6 de ce genre est conservé
dans [`tests/test_ecarts_27533.py`](tests/test_ecarts_27533.py). Le poisson à ailerons d'ordre 4 élimine
lui aussi sur des motifs aléatoires. Sur les états d'arrêt des grilles restantes, en revanche, aucun
poisson d'ordre 4 à 8, avec ou sans ailerons, n'élimine quoi que ce soit.

### Forçage

Le forçage à un niveau suppose un candidat, propage les seuls singletons, puis abandonne l'hypothèse :
il l'élimine si elle mène à une contradiction, et peut aussi éliminer ce qui est impossible dans toutes
les alternatives d'une case, ou d'une valeur dans une unité. C'est une exploration, que la frontière « sans gomme » de l'Epic #26242
exclut des règles. [`scripts/frontier_report.py`](scripts/frontier_report.py) le mesure sur les grilles
restantes, pour dire de combien elles dépassent cette frontière.

## Grilles restantes

Ce bloc est produit par `python scripts/frontier_report.py --write`, depuis le dossier `Sudoku/`.
La colonne « Réfutations » compte les hypothèses éliminées avant la résolution ou l'arrêt.

<!-- residu:debut -->
Grilles distinctes des corpus du pilote : 186. Résolues par les règles nommées : 152. Restantes : 34, dont 32 que le forçage à un niveau résout et 2 qu'il ne résout pas.

| Corpus | Grille | Forçage à un niveau | Réfutations |
|---|---|---|---:|
| gen_difficile | `000500007200060000000900200780006000040000805509420006300000900070040050906010704` | oui, par réfutation | 1 |
| hardest | `005300000800000020070010500400005300010070006003200080060500009004000030000009700` | non | 1 |
| hardest | `120040000005069010009000500000000070700052090030000002090600050400900801003000904` | oui, par réfutation | 1 |
| hardest | `100007090030020008009600500005300900010080002600004000300000010040000007007000300` | non | 0 |
| hardest | `000070020800000006010205000905400008000000000300008501000302080400000009070060000` | oui, par réfutation | 1 |
| top95 | `602050000000003040000000000430008000010000200000000700500270000000000081000600000` | oui, par réfutation | 5 |
| top95 | `602050000000004030000000000430008000010000200000000700500270000000000081000600000` | oui, par réfutation | 14 |
| top95 | `600302000050000010000000000702600000000000054300000000080150000000040200000000700` | oui, par réfutation | 8 |
| top95 | `060501090100090053900007000040800070000000508081705030000050200000000000076008000` | oui, par réfutation | 4 |
| top95 | `600302000040000010000000000702600000000000054300000000080150000000040200000000700` | oui, par réfutation | 5 |
| top95 | `008400030000300000900001574790008000000007005140000020009060002050000400000090056` | oui, par réfutation | 1 |
| top95 | `002470058000000000000001040000020009528090400009000100000000030300007500685002000` | oui, par réfutation | 1 |
| top95 | `600302000040000080000000000702600000000000054300000000080150000000080200000000700` | oui, par réfutation | 4 |
| top95 | `380600000009000000020030510000005000030010060000400000017050080000000900000007032` | oui, par réfutation | 1 |
| top95 | `008090100060500020000006000030107050000000009004000300050000200070003080200700004` | oui, par réfutation | 5 |
| top95 | `040500000800090030076020000014600000000009007000003600001004050060000003007100200` | oui, par réfutation | 2 |
| top95 | `083400000000070050000000000040108000000000027000300000206050000500000800000000100` | oui, par réfutation | 4 |
| top95 | `026039000000600001900000700000004009050000200008500000300200900400007620000000004` | oui, par réfutation | 1 |
| top95 | `600302000010000050000000000702600000000000084300000000080150000000080200000000700` | oui, par réfutation | 9 |
| top95 | `100000900064001070070040000000300000308900500007000020000060709000004010000129030` | oui, par réfutation | 1 |
| top95 | `904005000250600100310000008070009000400260000001470000700000002000300806040000090` | oui, par réfutation | 6 |
| top95 | `000050001100000070060000080000004000009010300000596020080062007007000000305070200` | oui, par réfutation | 2 |
| top95 | `047020000800001000030000902000005000600810050000040000070000304000900010400270800` | oui, par réfutation | 5 |
| top95 | `000000940000090005300005070080400100463000000000007080800700000700000028050260000` | oui, par réfutation | 14 |
| top95 | `007008000006020300030000009010050060000010000070900002000000004083004000260000510` | oui, par réfutation | 4 |
| top95 | `000360000850000000904008000000006800000000017009004500010500060400009002000003000` | oui, par réfutation | 1 |
| top95 | `340600000007000000020080570000005000070010020000400000036020010000000900000007082` | oui, par réfutation | 3 |
| top95 | `000000040002004001070050090003007000040060000600100800020000100850900060000080003` | oui, par réfutation | 7 |
| top95 | `052006800000007020000000600004800900200410000001000008006100380000090006300600109` | oui, par réfutation | 23 |
| top95 | `032000005800300000904280001000400039000600050000010000020006708000004000095000060` | oui, par réfutation | 3 |
| top95 | `050307040100000000030000000508030610000800509060010000000040006000692700002000900` | oui, par réfutation | 2 |
| top95 | `005008001800000090000000780000400000640000900000053002060000000001380050000907140` | oui, par réfutation | 1 |
| top95 | `020300000006008090830500000000200080709005000000006004000000010001000402200700809` | oui, par réfutation | 2 |
| top95 | `050090000100000600000308000008040009514000000030000200000000004080006007700150060` | oui, par réfutation | 4 |
<!-- residu:fin -->
