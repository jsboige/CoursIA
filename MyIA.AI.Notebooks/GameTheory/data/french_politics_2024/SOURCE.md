# Provenance — Jeu de données « législatives 2024 »

Ce dossier contient un **jeu dérivé** des résultats officiels des élections
législatives 2024. Il alimente `cooperative_games/french_politics_data.py`, le
côté « données » de l'annexe B de `GameTheory-15` : celui qui attribue des
sièges à une coalition du Nouveau Front populaire à partir des **résultats
mesurés**, là où `cooperative_games/french_politics.py` (modèle *estimé*)
utilise des facteurs de synergie choisis à la main.

## Source officielle

Toutes les données proviennent du ministère de l'Intérieur — « Publication des
candidatures et des résultats aux élections » (data.gouv.fr, licence
`lov2` — Ouvert v2).

| Jeu de données | Identifiant data.gouv.fr | Ressources utilisées |
|---|---|---|
| Législatives 2024 — résultats définitifs du 1er tour | `6682d0c255dcda5df20b1d90` | par circonscription `5163f2e3-1362-4c35-89a0-1934bb74f2d9`, par bureau de vote `6813fb28-7ec0-42ff-a528-2bc3d82d7dcd` |
| Législatives 2024 — résultats définitifs du 2nd tour | `668b4092826ddcf70e9e62cd` | par circonscription `41ed46cd-77c2-4ecc-b8eb-374aa953ca39`, par bureau de vote `ca974f04-cfd9-4da8-8554-4a868a09c6c2` |
| Élections européennes du 9 juin 2024 | `666b1337471f4fe2f19f2573` | par circonscription `ee37cbef-3d2a-4efe-a395-530b85a63028` |

## Génération

Le générateur est **unique et versionné**, en deux modules :
`scripts/notebook_tools/french_politics_officiel.py` (grille officielle et
lecture des fichiers officiels) et
`scripts/notebook_tools/build_french_politics_dataset.py` (les deux étapes de
construction et la ligne de commande). Il télécharge les
ressources ci-dessus (avec cache local), n'en conserve **aucune donnée
nominative** — uniquement des agrégats — et écrit les trois fichiers ci-dessous.

```bash
python scripts/notebook_tools/build_french_politics_dataset.py \
    --data-dir .tmp/data \
    --out-dir MyIA.AI.Notebooks/GameTheory/data/french_politics_2024
```

Dernière régénération : **2026-12-04**. Graine de bootstrap : `20261204`
(200 réplications par commune) — la génération est **déterministe**.

## Fichiers dérivés

| Fichier | Contenu |
|---|---|
| `elections_2024.csv` | une ligne par circonscription (577) : voix par bloc aux deux tours, force propre de chaque parti du NFP au premier tour, présence du second tour, candidat du NFP et meilleur adversaire au second tour, scores européens des quatre listes du NFP |
| `transfert_ecologique.json` | diagnostic du report T1 → T2 : transfert net mesuré, intervalle de confiance à 95 % (bootstrap par commune), estimateur symétrique de Goodman et son statut, bornes de Goodman, matrice de report **non identifiée**, limites |
| `scores_europeens.json` | totaux nationaux des listes européennes et part des quatre listes du NFP |

## Décisions de codage (et pourquoi)

- **Grille des nuances** : grille officielle du ministère (annexe 1 de la
  circulaire). Le bloc de référence est le NFP : nuances `UG` (liste commune),
  `FI`, `SOC`, `RDG`, `VEC`, `COM`. La gauche **hors** NFP (`EXG`, `DVG`,
  `ECO`) est comptée dans l'autre bloc.
- **Codes des listes européennes du NFP** : `LFI` → « La France insoumise —
  Union populaire » (2 448 703 voix) ; `LUG` → « Réveiller l'Europe », PS et
  Place publique (3 424 216) ; `LVEC` → « Europe Écologie », les Écologistes
  (1 361 883) ; `LCOM` → « Gauche unie pour le monde du travail », PCF
  (584 067). Ces quatre totaux sont **confrontés aux chiffres publiés** dans
  les tests.
- **Candidat du NFP au second tour** : c'est le candidat de la liste commune
  (`UG`) quand elle est présente ; sinon le candidat d'un parti du NFP
  présenté seul (dissidences d'outre-mer : Guadeloupe, Martinique,
  Saint-Pierre-et-Miquelon). Tout autre candidat — y compris un parti
  du NFP présenté séparément — est un **adversaire**, pas un renfort.
- **Corse (départements 2A et 2B)** : le bloc NFP y est **identifiable au premier
  tour** — chaque parti y conserve sa propre nuance (`COM`, `SOC`, `FI`, `VEC`) —
  mais **aucune liste du NFP n'y est présente au second tour** : les duels
  opposent une liste régionaliste (`REG`) ou la droite à `RN`, `ENS` ou `DVD`,
  si bien que les voix du bloc au second tour sont nulles dans la grille
  officielle (`t2_gauche = 0`). La comparaison des marges T1 → T2 y est donc
  inexploitable, et une variante de robustesse du transfert, calculée hors
  Corse, est fournie dans le diagnostic.
- **98703 (3e circonscription de la Polynésie française, département 987)** :
  **aucune liste de nuance NFP n'y est présentée au premier tour** — les
  quatre listes sont `DVD` (3 230 voix), `ECO` (1 507), `REG` (12 483) et `DVD`
  (12 006). Les 1 507 voix du bloc gauche y sont portées par une liste `ECO`
  (écologiste, **hors NFP** dans la grille des nuances) ; la liste la plus
  performante au premier tour, `REG` (12 483 voix), est codée « centre » et
  n'appartient donc pas au bloc gauche. D'où `t1_nfp = 0` et
  `t1_nfp_identifiable = 0` : les voix de premier tour ne sont pas
  identifiables comme NFP. Au second tour, la liste gagnante est l'union de
  gauche (nuance `UG`, liste commune du NFP, 17 308 voix). Le modèle ne peut
  donc pas attribuer ce siège à la coalition : il en donne 179 pour 180
  officiels, l'écart étant exactement cette circonscription.

## Limites

Elles sont énoncées dans `transfert_ecologique.json` (champ `limites`) et
rappelées dans le carnet : sophisme écologique, élections différentes, absence
d'identification de la matrice de report, abstention différentielle,
projection de la force propre des partis depuis les scores européens.
