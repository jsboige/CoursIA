# Banc `score` — SenseNova-Decision-4B (Pli 3 de #34181)

Dix items de la forme `score` du contrat officiel SenseNova-Decision
(« 1 à 10 niveaux ordonnés, espérance »), construits sur **nos propres verdicts**
de blocage de pull requests, mesures le 31/12/2026.

## Ce que mesure ce banc — et ce qu'il ne mesure pas

L'échelle est **ordonnée et documentée** : le niveau vrai d'un item est le
**nombre de conditions bloquantes** que l'état décrit, chaque condition
comptant pour un niveau :

1. un check requis **en échec** (read à la source : `scripts/check_run_state.py --pr N --json`, legs en `failure`, `timed_out`, `cancelled`, `action_required`) ;
2. une **réserve de review non levée** (read à la source : `scripts/check_unaddressed_nits.py N --json`, champ `blocking`) ;
3. un **conflit de fusion** (`mergeable == CONFLICTING` côté API GitHub).

Un check requis **en attente** n'est pas un échec : il ne compte pas (item
`score-02`, qui le dit explicitement).

Les niveaux couverts vont de 0 à 7 ; l'échelle proposée compte huit niveaux
(0 à 7), dans les bornes de la forme `score` (2 à 10 niveaux).

**Ce que la mesure établit** : si l'espérance de niveau renvoyée par le modèle
(`score`, moyenne de la distribution sur les niveaux) suit le niveau vrai, et
avec quelle erreur absolue, quel Brier normalisé, quelle exactitude du niveau
modal et quel taux à un niveau près.

**Ce qu'elle n'établit pas** : le banc est un banc de **décompte**. Il ne
mesure pas un jugement de sévérité sémantique — l'état énonce les conditions,
le modèle les recompte. Toute lecture plus large de la calibration serait
abusée.

## Les items

| Fichier | Pull request | Niveau vrai |
|---|---|---|
| `score-00.json` | #36317 | 0 |
| `score-01.json` | #36320 | 0 |
| `score-02.json` | #36339 | 0 (checks en attente, non comptés) |
| `score-03.json` | #36316 | 1 |
| `score-04.json` | #36326 | 1 |
| `score-05.json` | #36334 | 2 |
| `score-06.json` | #36325 | 2 |
| `score-07.json` | #36322 | 3 |
| `score-08.json` | #36319 | 5 |
| `score-09.json` | #36335 | 7 |

Le `gold.json` porte le niveau vrai de chaque item (`{"type": "score", "level": n}`).
Il ne touche jamais la requête envoyée au modèle : il sert seulement à mesurer.

## Rejouer

```bash
cd <racine du dépôt>
CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=2 \
python scripts/genai-stack/sensenova_decision_check.py \
  --model-dir .tmp/models/SenseNova-Decision-4B \
  --input scripts/genai-stack/bench/sensenova_score_2026-12-31/score-00.json \
  --input scripts/genai-stack/bench/sensenova_score_2026-12-31/score-01.json \
  # ... les dix items
  --device cuda:0 --chargement-direct-gpu \
  --gold scripts/genai-stack/bench/sensenova_score_2026-12-31/gold.json \
  --output scripts/results/sensenova_decision_pli3_gpu2_score_2026-12-31.json
```

L'agrégat porte l'empreinte **sha256 de chaque requête** : c'est l'ancre de
falsifiabilité du résultat. Un item modifié après coup ne correspond plus à
l'empreinte enregistrée.

L'exécution sur la carte obéit au protocole du ledger
(`docs/coordination/gpu-reservation.md`) : réservation `held` publiée **avant**
le premier appel CUDA, `check_pending` = `OK_TO_RUN`, `released` à la fin.
