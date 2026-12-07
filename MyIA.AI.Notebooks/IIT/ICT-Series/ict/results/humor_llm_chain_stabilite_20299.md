# Chaine humour ICT-35 : stabilite entre deux runs (#20299)

- modele servi : **qwen3.5-0.8b**
- regime : tirage nul (temperature 0) : la generation est gloutonne, la graine ne pilote pas la sortie ; l'ecart mesure est celui du service (composition des lots, ordre des reductions), pas celui d'un tirage
- graines : 20261116 (run A) et 2 (run B) ; protocole identique par ailleurs
- population : 75 items mesures, 95 items / 125 enregistrements dans l'artefact
- **population identique entre les deux runs** : **non** (65 items communs sur 75)

## Grandeurs comparees

| grandeur | run A | run B | ecart |
|---|---|---|---|
| part du label modal | 0.760 | 0.720 | — |
| kappa vs reference | 0.103 | 0.056 | -0.047 |
| kappa controle (population complete, non controle) | 0.167 | 0.118 | — |
| rho profil | -0.24 | -0.24 | 0.000 |
| auto-accord banc | 0.016 | 0.016 | — |
| tokens par item | 604 | 603 | — |
| lecture du palier | **NATURE** | **NATURE** | **stable** |

## Distribution predite

| label | run A | run B | ecart |
|---|---|---|---|
| humour_reussi | 12 | 15 | +3 |
| offensif_compris_non_partage | 3 | 3 | +0 |
| recadrage_sans_rire | 57 | 54 | -3 |
| rire_sans_recadrage | 3 | 3 | +0 |

- items deplaces : **3** ; distance de variation totale : **0.040**

## Accord par source de corpus

Une source **controlee** est une source dont les deux runs ont mesure les memes items : l'ecart de kappa y mesure la reproductibilite du run. Une source **non controlee** a tire des items differents : l'ecart y melange l'echantillon et le run, il ne dit rien de la reproductibilite.

| source | n | items identiques | controle | run A | run B | ecart |
|---|---|---|---|---|---|---|
| ArgumentumGames/Argumentum | 15 | **non** | **non** | 0.083 | -0.083 | -0.167 |
| blague-manuelle | 30 | oui | oui | 0.000 | 0.000 | 0.000 |
| declaration-factuelle | 20 | oui | oui | 0.000 | 0.000 | 0.000 |
| edge-case-curated | 10 | oui | oui | 0.706 | 0.706 | 0.000 |

## Reproductibilite

- sources controlees : blague-manuelle, declaration-factuelle, edge-case-curated
- sources non controlees : ArgumentumGames/Argumentum
- kappa identique sur toutes les sources controlees : **oui**
- ecart maximal sur les sources controlees : 0.000
- lecture : les deux runs reproduisent exactement l'accord sur les sources dont les items sont identiques : l'ecart mesure vient de l'echantillon, pas du run

