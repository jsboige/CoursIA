# Chaine humour ICT-35 : comparaison inter-tailles (#20299)

<!-- ICT:MAIN-PARTE-MAINS : sentinelle de la garde de non-ecrasement (#35334). Ce rapport est tenu a la main ; `ict/humor_scales.py` refuse de le reecrire et dit ce qui aurait disparu. -->

- **rapport tenu a la main** : ce fichier porte une lecture redactee que l'organe `ict.humor_scales` ne sait pas produire -- la section « Variante de graine sur le palier 0.8B », comparee au rejeu de graine `humor_llm_chain_20299_0p8b_seed2.json`. Le regenerer effacerait **54 lignes de prose commitee**, plus les lignes de la declaration ci-dessus : le garde nomme le compte exact au moment de la tentative (**58 lignes** mesurees le 30/12 sur ce fichier). La source de verite reste le `.json` commite, que le carnet ICT-35 rend deja (`ICT-35-HumorCausalProbe-Pilot-Python.ipynb:2171`). Reecrire ce rapport est une decision editoriale : elle se prend avec le travail de reecriture de la section, pas a la place.
- palier de tete : **qwen3.6-35b-a3b** (`humor_llm_chain_20299_35b_a3b`)
- protocole identique a chaque palier : meme graine, meme version de prompt, meme temperature, meme `top_p`, meme budget de tokens, meme ensemble d'items
- aucune moyenne entre paliers : chaque ligne est un palier
- **une seule graine par palier** dans le tableau (graine 20261116) : la variante de graine mesuree sur le palier 0.8B est en fin de document, et l'ecart mesure entre deux runs du meme palier est quantifie dans `humor_llm_chain_stabilite_20299.md` -- un nombre de ce tableau se lit avec la largeur que ce rapport etablit
- **« au-dessus du hasard » est un franchissement de seuil, pas une probabilite** : la colonne compare le kappa de l'auto-accord au p95 d'une bande de 200 tirages. La probabilite exacte du kappa sous le nul par permutation (marges fixees, enumeration sans tirage) est publiee par palier ci-dessous. Le palier 2B montre ce que le seul seuil ne dit pas : son kappa (0.228) est exactement le **maximum** de la bande nulle (p95 = 0.158), donc un annotateur permute a atteint la valeur observee dans les 200 tirages ; la queue exacte de la diagonale (9/20) chiffre ce que ce maximum vaut : p = 0.0267

| palier | modele | kappa vs reference (n) | auto-accord banc (n) | au-dessus du hasard | rho profil | part label modal | tokens/item | lecture |
|---|---|---|---|---|---|---|---|---|
| humor_llm_chain_20299_0p8b | qwen3.5-0.8b | 0.103 (75) | 0.016 (20) | False | -0.24 | 76% | 604 | **NATURE** |
| humor_llm_chain_20299_2b | qwen3.5-2b | 0.354 (75) | 0.228 (20) | True | 0.55 | 51% | 640 | **AMPLITUDE** |
| humor_llm_chain_20299_4b | qwen3.5-4b | 0.508 (75) | 0.677 (20) | True | 0.56 | 56% | 597 | **AMPLITUDE** |
| humor_llm_chain_20299_35b_a3b | qwen3.6-35b-a3b | 0.655 (75) | 0.898 (20) | True | 0.72 | 48% | 1132 | **TETE** |

## humor_llm_chain_20299_0p8b — `qwen3.5-0.8b`
- items : 95 · enregistrements : 125
- lecture : **NATURE** — le profil du modele s'inverse sur la taxonomie (rho=-0.24)
- bande du hasard (auto-accord banc) : p95 = 0.016
- modele servi : `qwen3.5-0.8b` (provenance **servie**)
- queue exacte du kappa (banc) : p = 0.7500 (diagonale 5/20 ; 20! affectations enumerees, sans tirage)

## humor_llm_chain_20299_2b — `qwen3.5-2b`
- items : 95 · enregistrements : 125
- lecture : **AMPLITUDE** — le profil se conserve (rho=0.55), l'accord passe de 0.655 a 0.354
- ecart d'accord avec la tete : -0.301
- bande du hasard (auto-accord banc) : p95 = 0.158
- modele servi : `qwen3.5-2b` (provenance **servie**)
- queue exacte du kappa (banc) : p = 0.0267 (diagonale 9/20 ; 20! affectations enumerees, sans tirage)

## humor_llm_chain_20299_4b — `qwen3.5-4b`
- items : 95 · enregistrements : 125
- lecture : **AMPLITUDE** — le profil se conserve (rho=0.56), l'accord passe de 0.655 a 0.508
- ecart d'accord avec la tete : -0.147
- bande du hasard (auto-accord banc) : p95 = 0.194
- modele servi : `qwen3.5-4b` (provenance **servie**)
- queue exacte du kappa (banc) : p = 1.98e-05 (diagonale 16/20 ; 20! affectations enumerees, sans tirage)

## humor_llm_chain_20299_35b_a3b — `qwen3.6-35b-a3b`
- items : 95 · enregistrements : 125
- lecture : **TETE** — palier de tete de la comparaison
- bande du hasard (auto-accord banc) : p95 = 0.286
- modele servi : `qwen3.6-35b-a3b` (provenance **servie**)
- queue exacte du kappa (banc) : p = 7.14e-05 (diagonale 19/20 ; 20! affectations enumerees, sans tirage)

## Couverture de l'echelle (#20299)

La taille d'un palier se lit au **modele servi** (`trace.served_models`), jamais au nom de son fichier : une etiquette peut nommer un rung que la campagne n'a pas mesure. `trace.model_asked` est le modele **demande** : quand il n'appartient pas a la liste servie, le comparateur refuse la comparaison plutot que d'attribuer la mesure au modele demande. Une trace sans liste servie porte une provenance `non etablie`, et le rapport le dit. Un rung sans artefact est `non atteint` avec sa raison, jamais un zero.

| taille | modele mesure | provenance | etat |
|---|---|---|---|
| 0.8B | qwen3.5-0.8b (`humor_llm_chain_20299_0p8b`) | servie | **mesure** |
| 2B | qwen3.5-2b (`humor_llm_chain_20299_2b`) | servie | **mesure** |
| 4B | qwen3.5-4b (`humor_llm_chain_20299_4b`) | servie | **mesure** |
| 9B | — | — | **non atteint** |
| 27B | — | — | **non atteint** |
| 35B | qwen3.6-35b-a3b (`humor_llm_chain_20299_35b_a3b`) | servie | **mesure** |

## Variante de graine sur le palier 0.8B (`humor_llm_chain_20299_0p8b_seed2`)

La campagne ci-dessus est **une graine par palier** (20261116). Ce rejeu
change **la seule graine** (2), sur le palier le plus faible, avec le meme
modele, le meme prompt (`humor-chain-v2`) et la meme temperature (0).

**Ce que le rejeu change aussi : l'echantillon.** La graine de la chaine
pilote le tirage stratifie de la population heuristique (Argumentum) ;
changer de graine change donc les instances mesurees sur cette source. Les
deux runs n'ont pas mesure le meme ensemble d'items : **65 items communs
sur 75**, et les 10 items exclusifs sont **tous** de la source Argumentum.
Les 60 items a etiquette humaine (blagues manuelles, declarations
factuelles, edge cases) sont, eux, rigoureusement les memes dans les deux
runs. Le bras de controle (passe 2) tire lui aussi 20 items avec la graine
`seed + 2` : son itemset change donc aussi.

| graine | kappa passe 1 vs reference (n) | kappa passe 2 controle (n) | auto-accord banc (n) | au-dessus du hasard | part label modal | tokens/item |
|---|---|---|---|---|---|---|
| 20261116 (campagne) | 0.103 (75) | 0.167 (20) | 0.016 (20) | False | 76% | 604 |
| 2 (variante) | 0.056 (75) | 0.118 (20) | 0.016 (20) | False | 72% | 603 |

Lecture (corrigee par la mesure de stabilite, voir
`humor_llm_chain_stabilite_20299.md`) :
- sur les sources dont les items sont **identiques** dans les deux runs
  (`blague-manuelle` n=30, `declaration-factuelle` n=20,
  `edge-case-curated` n=10, soit les 60 items a etiquette humaine), les deux
  runs donnent le kappa **identique au chiffre pres** : 0.000, 0.000 et
  0.706. La chaine est donc **rejouable a l'identique** a temperature 0 sur
  une population identique -- ce qu'affirme la trace des artefacts
  (« temperature 0 : chaque passe est rejouable a l'identique ») et qui se
  verifie ici ;
- l'ecart global (kappa 0.103 -> 0.056) vient donc du **tirage**, pas du
  run : sur la seule source Argumentum, dont 10 instances sur 15 different,
  le kappa passe de +0.083 a -0.083 (n=15). A cet effectif, le signe n'est
  pas une information ;
- l'ecart de la part du label modal (76 % -> 72 %) suit le meme tirage ;
- le **profil** (rho) est, lui, **identique** dans les deux runs (-0.24) : il
  est derive des distributions, dont l'ordre des categories sur le support
  ne change pas ;
- le palier 0.8B reste **NATURE** dans les deux runs : il n'atteint pas le
  hasard, quelle que soit la graine.

Ce qui n'est **pas** rejoue dans ce rejeu : la chaine elle-meme, sur la
population Argumentum, puisque la graine y change les instances mesurees.
Un palier de l'echelle se lit donc avec son itemset -- c'est ce que l'echelle
a fait (une graine, un itemset, par palier).



