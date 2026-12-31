# Dispatch GPU — occupation dans la durée et plan de routage

> PÉRENNE — vivant — dernière révision 2026-12-28
>
> **Tenancier** : `myia-ai-01:CoursIA-2` (régie GPU de la flotte).
> **Organe** : `scripts/coordination/gpu_dispatch.py` (stdlib seule, aucun GPU requis).
> **Données** : `scripts/coordination/gpu_fleet.json` (capacités, rôles et **lane propriétaire**, chaque capacité et chaque lane portant sa source), `scripts/coordination/gpu_jobs.json` (la demande déclarée).
> **Référence d'état** : le registre `gpu-reservation` du dépôt privé `jsboige/coursia-gpu-ledger`, branche `ops/gpu-ledger` — dont le protocole est dans [gpu-reservation.md](gpu-reservation.md).

## Ce que cet organe apporte, et ce qu'il ne fait pas

Le registre GPU dit **qui tient quelle carte maintenant**. Il ne dit pas **combien de temps la carte a été tenue**, ni **si l'observation qui la décrit est encore fraîche**. L'occupation de la flotte, elle, n'était nulle part mesurée ; et le routage inter-machines n'était possible que vers la machine du.tenancier, parce que les deux autres qui publient étaient invisibles.

Cet organe ajoute trois choses, et **n'est propriétaire d'aucune des trois qui existaient déjà** :

| Question | Qui la portait déjà | Ce que cet organe ajoute |
|---|---|---|
| Quel device est tenu, par qui ? | `scripts/coordination/ledger/debt_ledger.py` (ledger `gpu-reservation`) | Il **lit** ce registre, il ne le réécrit pas |
| Un lancement est-il admissible ici ? | `scripts/ci/gpu_register.py` + `scripts/ci/run_guarded.py` | Il **rejoue** la mesure d'admission comme porte, sans la recalculer |
| Le run est-il passé par les trois étages ? | `scripts/ci/gpu_stage_proof.py` | Rien : ce n'est pas son objet |

Les trois questions que cet organe rend mesurables :

1. **L'occupation dans la durée.** Les fenêtres `held` → `released` sont reconstruites par device, prises en **union** (deux fenêtres qui se recouvrent ne comptent pas deux fois), et rendues en heures occupées, en taux, et par jour UTC.
2. **La fraîcheur de la preuve.** Une observation vieille de 27 jours dit « released » sans rien dire de l'état du device aujourd'hui. Le registre la prend pourtant pour un état vivant. Ici, la fraîcheur est une **porte** : au-delà de `--max-evidence-age-hours` (24 h par défaut), le device n'est pas une cible de routage.
3. **Le plan de routage.** Les jobs déclarés sont associés aux devices admissibles, avec pour chaque choix la raison écrite, les devices écartés (et pourquoi), et la commande de réservation à exécuter avant le premier appel CUDA.

## Commandes

```bash
# occupation d'un device et de la flotte, sur une fenêtre
python scripts/coordination/gpu_dispatch.py occupancy --since 2026-12-15

# la même chose, en JSON (avec la série journalière)
python scripts/coordination/gpu_dispatch.py occupancy --since 2026-11-01 --json

# plan de routage des jobs déclarés, avec l'admission locale mesurée
python scripts/coordination/gpu_dispatch.py plan --jobs scripts/coordination/gpu_jobs.json --local-admission

# hors ligne : des journaux .jsonl locaux (tests, rejeu)
python scripts/coordination/gpu_dispatch.py occupancy --journal-dir /tmp/journals
```

Sorties : `plan` rend 0 si au moins un job a trouvé un device, 1 sinon (aucun device admissible), 2 sur un usage invalide ou un registre illisible. Un plan qui ne route rien **n'est pas un silence** : chaque device écarté est nommé, avec son motif.

## Les portes, dans l'ordre

1. **état** — le device doit être `released` ; `held` (tenu) et `stale` (réservation périmée) écartent ;
2. **fraîcheur** — l'observation du device doit dater de moins de `--max-evidence-age-hours` ; sinon `EVIDENCE_STALE` ;
3. **capacité** — la VRAM du device doit couvrir le besoin du job ; sinon `TOO_SMALL` ;
4. **admission locale** — pour le device de cette machine : charge de commit de l'hôte sous 90 % (plafond) et VRAM libre suffisante ; sinon le device est écarté ;
5. **RAM de l'hôte** — la porte du workspace Maintenance (`monitoring/memory/check_memory_headroom.ps1`) est interrogée **avec le besoin du lot** (`-NeedGB`) ; si elle n'est pas VERT et que le job déclare un besoin de RAM, le device est écarté (`MEMORY_GATE`).

### La porte de RAM : le facteur limitant n'est pas la carte

C'est la mesure qui change la lecture de l'occupation. Le 28/12 à 18:37Z :

```json
{"level":"ORANGE","availableGB":33,"ramGB":191.8,"availablePct":17.2,"commitPct":67.1,
 "vmmemWslCommitGB":162.2,"heavyJobsAllowed":false,
 "reason":"un lot de 16 Go laisserait 17 Go, plancher 24.9","ageMinutes":2.7}
```

La charge de commit est à 67 % — **sous** le plafond de 90 % — et la machine est tout de même ORANGE pour un lot de 16 Go : ce qui compte est la place **restante**, pas la charge. La cause est mesurée : `vmmemWslCommitGB` vaut 162,2 Go, engagés par les runners CI de la flotte (`Runner.Listener` ×6, `Runner.Worker` ×2, un `pytest` en vol) qui partagent l'hôte avec la carte. C'est transitoire — une passe CI qui se termine rend la place.

Deux conséquences, à tenir ensemble :

- **le facteur limitant de l'occupation GPU est la RAM de l'hôte**, pas la carte : le taux de 18,9 % de `myia-ai-01#gpu2` et la saturation mémoire ont la même cause ;
- la porte doit être interrogée **par lot**. Sans `-NeedGB`, elle ne verrait que l'état courant de la machine (VERT à 33 Go disponibles) et laisserait passer un lot de 16 Go qui ne tient pas.

Un job qui ne déclare **pas** de besoin de RAM n'est pas refusé sur cette porte : le verdict est rapporté, jamais converti en seuil inventé.

Le choix, quand plusieurs devices sont admissibles : la **préférence explicite** du job d'abord, sinon le device **le moins chargé** sur la fenêtre mesurée (on décharge la carte déjà la plus chargée), à occupation égale le plus de marge VRAM.

## Cinq règles de mesure qui ne vont pas de soi

**L'union, pas la somme.** Un second `held` publié pendant une réservation déjà ouverte prolonge la même fenêtre (`build_windows` ne la rouvre pas). La fonction d'union fusionne aussi les intervalles qui se recouvrent et ne les compte qu'une fois ; un témoin direct vérifie que `[10 h, 12 h)` et `[11 h, 13 h)` valent trois heures, pas quatre.

**Une libération publiée tardivement ferme la fenêtre à la fin *annoncée*.** Mesure du 28/12 sur la référence : `myia-po-2023#gpu1` publie sa libération le 2026-12-03 pour un run annoncé le 2026-10-21 de 16:41 à 20:00 (« run terminé depuis, aucun processus de cette lane sur le device »). Sans cette règle, la fenêtre vaut 43 jours et le device paraît occupé 55,7 % du temps au lieu de 3 h 19. Le délai de publication n'est pas de l'occupation. Les fenêtres ainsi fermées sont **listées** dans le rapport : une correction silencieuse serait une triche.

**Une libération sans `held` qui la précède ne compte aucune occupation.** Témoin négatif : un device jamais tenu n'a pas de taux. C'est le cas de `myia-po-2024#gpu0` à sa deuxième observation.

**Le taux affiché est un taux de *réservation*, pas une mesure de calcul.** Le registre enregistre des réservations (`held` → `released`) : une fenêtre compte jusqu'à sa libération publiée, et jusqu'à la fin de la fenêtre demandée si elle reste ouverte. Rien dans le registre ne dit si la carte a calculé pendant ce temps — une fenêtre ouverte et une fenêtre effectivement exploitée se ressemblent. Le bloc publié le dit explicitement, pour qu'un lecteur ne prenne pas la part du temps où la carte **était réservée** pour une occupation mesurée de la carte.

**Une source citée par un job se résout dans le dépôt, ou nomme la PR qui l'apporte.** Constat du 29/12 : le job `grpo-qwen35-9b-seed-0` citait un chemin **relatif au sous-dossier** `scripts/results/m19_minicpm5_grpo/` — il lui manquait le préfixe `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/`, et le fichier `qwen35_9b_seed42_smoke.json` n'existait donc pas dans le dépôt : le coût annoncé du smoke 9B n'était pas vérifiable. L'artefact réel est `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/scripts/results/m19_minicpm5_grpo/qwen35_9b_seed42_smoke.json`. Un test échoue désormais si une source citée ne se résout pas et si le job ne nomme pas la PR qui l'apporte.

## L'état mesuré de la flotte (28/12, référence `ops/gpu-ledger`)

| device | observations publiées | dernière observation | occupation sur 1386 h (depuis le 01/11) |
|---|---:|---|---:|
| `myia-ai-01#gpu2` | 320 | 0,1 h | **261,6 h — 18,9 %** |
| `myia-po-2023#gpu1` | 2 | 614 h | non mesurable (aucune fenêtre dans la fenêtre) |
| `myia-po-2024#gpu0` | 4 | 0,7 h | 0,1 h |

Le plan de dispatch du 28/12 route **les six jobs déclarés vers `myia-ai-01#gpu2`**, parce que les deux autres machines sont écartées par la porte de fraîcheur. C'est le blocage mesuré du routage inter-machines : **les GPU de la flotte existent, ils ne sont pas visibles**. Une observation publiée par machine et par jour les rendrait cibles.

### Ce que le heartbeat de po-2024 change (28/12 19:37Z)

`myia-po-2024` a publié une observation `released` sur `myia-po-2024#gpu0` à 19:37Z (« RTX 3070 Laptop, 0 MiB / 8192 MiB, util 0 %, aucun processus de calcul »). Sa preuve n'a plus 649 h : elle a **0,7 h**. Le plan change de forme — les deux jobs qui tiennent dans 8 Go **partent** vers la petite carte :

| job | VRAM | device | verdict |
|---|---:|---|---|
| `sondes-m3-relecture` | 5 Go | `myia-po-2024#gpu0` | ASSIGNED — « reservation a publier par myia-po-2024:CoursIA » |
| `sondes-m1-m2-fidelite` | 6 Go | `myia-po-2024#gpu0` | ASSIGNED — « reservation a publier par myia-po-2024:CoursIA » |
| `grpo-qwen3-8b-seed-{0,1,7}` | 20 Go | `myia-ai-01#gpu2` | ASSIGNED — 8 Go < 20 Go demandés sur po-2024 |

Le tableau ci-dessus est l'état du plan **à 20:27Z**, quand la demande GPU déclarait encore trois graines du bras 8B. La section suivante explique pourquoi ces trois entrées ont été remplacées le jour même.

C'est la **visible dans la durée** que la mandature demande : une carte de 8 Go qui publie chaque jour devient une cible, et le plan y route le petit ; les 20 Go restent sur la grosse. Une observation par machine et par jour suffit à faire bouger le routage — mesuré, pas supposé.

### Le job que le plan attendait : le second backbone de #15293

Le plan lisait trois jobs « graines GRPO Qwen3-8B » (`grpo-qwen3-8b-seed-{0,1,7}`), et leur note affirmait : « Les graines 42 et 99 sont faites […] Restent 0, 1 et 7. » **Cette note était périmée** : le bras 8B est **complet**, avec **cinq graines complètes** (0, 1, 7, 42, 99 — tableau du doc `P15293_GRPO_8B_14B.md` et `summary.json` régénéré, Δ moyen +0,0462 ± 0,0239). Relancer ces trois graines aurait :

- **écrasé trois agrégats committés** (`scripts/results/m19_minicpm5_grpo/c384/qwen3_8b_seed{0,1,7}.json`) — donc détruit une preuve existante ;
- **consommé ~18 h de GPU** pour reproduire un résultat déjà établi ;
- **et n'aurait pas fait avancer l'acceptance** : « ≥ 4 graines sur ≥ 2 backbones ≥ 8-9B » (issue #15293) demande un **second backbone**, pas plus de graines du premier.

Ce qui manque est mesuré, pas supposé : le second backbone arbitré par ai-01 le 22/12 (commentaire 7960032895 sur #15293) est **`Qwen/Qwen3.5-9B`** ; il n'a qu'un **smoke de 3 steps** (`qwen35_9b_seed42_smoke.json`), qui mesure un **coût** (247,1 / 256,8 / 239,0 s par step) et pas un signal.

Les trois entrées `grpo-qwen3-8b-seed-*` sont donc **remplacées** par quatre entrées `grpo-qwen35-9b-seed-{0,1,7,42}` — le même jeu de graines que le bras 8B, pour que les deux bras se comparent. Chacune est marquée `blocked` jusqu'à la mesure du besoin RAM, sa déclaration dans `ram_gib` avec la source et un verdict VERT de la porte `check_memory_headroom.ps1 -NeedGB <ram_gib>`.

| mesure | valeur | source |
|---|---|---|
| VRAM du harnais 8B (NF4) | 9 892 MiB | `nvidia-smi` sur le GPU 2 pendant le smoke du 28/12 |
| VRAM prévue pour le 9B | 11,0 Go (**estimation**, pas mesure) | 9,59 Go mesurés sur le 8B + 0,73 Go de poids NF4 supplémentaires (1,46 B paramètres × 0,5 octet), marge incluse |
| durée d'une graine 9B | ~550 min (**estimation**) | `step_time` du smoke 9B (247,1 / 256,8 / 239,0 s) ; à recalibrer sur le wallclock du run complet |

**RAM hôte : smoke terminé, besoin du 9B toujours inconnu.** Le smoke Qwen3-8B seed 0 (3 pas) démarré le 28/12 à 20:35Z a été échantillonné toutes les 2 s. Le CSV et son résumé concordent : pic RSS de l'arbre **16 938,5 MiB** (échantillon à `t=40,8 s`), disponibilité hôte **40,50 → 23,88 Go**, soit une baisse observée de **16,61 Go**. Cette baisse peut inclure les variations d'autres charges de l'hôte ; elle ne constitue pas une mesure propre au Qwen3.5-9B.

La porte `check_memory_headroom.ps1 -NeedGB 16.61` rend **ORANGE** au contrôle effectué le 28/12 : 35,2 Go disponibles, 18,6 Go restants après ce besoin, sous le plancher de 24,9 Go. Le smoke 8B ne justifie donc ni admission d'un run complet ni la déclaration de `ram_gib` pour les quatre graines 9B. Elles restent bloquées jusqu'à une mesure pertinente pour le 9B et un verdict VERT sur son besoin déclaré.

Le smoke n'est pas présenté comme un résultat d'apprentissage : ses trois pas donnent `grad_norm` nul sur les deux premiers et 0,1201 au troisième, avec `clipped_ratio` de 0,9062 ; l'évaluation après smoke est à `reward_mean` 0, comme avant.

### L'occupation dans la durée, jour par jour

Le registre ne dit pas *qui tient la carte maintenant* ; il dit *combien de temps elle a été tenue*. Sur les sept derniers jours (28/12 20:18Z, fenêtre `2026-12-22 → 2026-12-28T20:18Z`) :

| device | occupation | fenêtres |
|---|---:|---:|
| `myia-ai-01#gpu2` | 8,66 h — **5,27 %** | 131 |
| `myia-po-2024#gpu0` | 0,00 h — 0,00 % | 1 |
| `myia-po-2023#gpu1` | 0,00 h — 0,00 % | 1 |

Série journalière de `myia-ai-01#gpu2` : 22/12 **0,85 h** · 23/12 **0,19 h** · 24/12 **2,20 h** · 25/12 **4,77 h** · 28/12 **0,65 h**.

C'est le chiffre qui dit ce qu'il reste à faire : la grosse carte est tenue **une heure par jour**, et les deux autres cartes **presque jamais**. Le facteur limitant n'est pas la capacité — c'est la **publication** (une observation par machine et par jour) et la **maintenance des jobs** (rien à lancer = rien à tenir).

## Qui publie la réservation d'une carte distante

Le registre est un état **par machine** : la réservation d'un device qui n'est pas le vôtre est publiée par la lane qui **porte** la machine. La commande produite par le plan porte donc :

- `--actor` et `holder` = la lane propriétaire du device (`myia-po-2024:CoursIA` pour la carte de po-2024) ;
- le **demandeur** dans le `workload` (`sondes-m3-relecture (demande myia-ai-01:CoursIA-2)`) — le demandeur ne disparaît pas de la trace ;
- une `evidence` qui nomme la machine de la mesure (« mesure d'admission sur myia-po-2024 ») ;
- un `started_at` **en gabarit** (`<UTC_DEPART: heure de depart reelle du job>`) quand le device est distant : la commande est produite sur la machine du demandeur et exécutée plus tard, sur l'autre. Un `started_at` figé à l'heure du plan ouvrirait la fenêtre d'occupation **avant** le début réel du job — une occupation comptée qui n'a pas eu lieu. Le gabarit est refusé par le registre s'il n'est pas remplacé : l'échec est fermé.

La lane propriétaire est déclarée dans `scripts/coordination/gpu_fleet.json` (`lane`), avec la ligne qui l'établit (`lane_source`) : c'est l'**actor** des observations publiées par cette machine.

## La commande de lancement : le device est épinglé sur la commande

Le plan rend, pour chaque job routé, les **deux** commandes : la réservation (avant le premier appel CUDA) et le lancement. Le lancement porte `CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=<n>` **sur la commande elle-même**, où `<n>` vient du device choisi par le plan — jamais d'un choix de l'exécutable.

C'est une règle de la régie GPU, pas une commodité : les GPU 0/1 de `myia-ai-01` portent le vLLM de la flotte et ne se réservent pas. Un job lancé sans épinglage peut prendre la carte du vLLM au lieu de celle qui lui est réservée. Un job qui ne déclare pas de commande n'en reçoit pas : le plan n'invente pas.

La commande des graines GRPO est celle **relevée** sur la graine 99 (même seuil de protocole `--abort-if-no-signal 20`, pour que les graines restent comparables) :

```bash
CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=2 python -u \
  MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/scripts/probe_15099_dapo_grpo.py \
  run --model qwen3_8b --seed 0 --abort-if-no-signal 20
```

Durée mesurée de cette graine au même seuil : **21 254,3 s (354 min)**. L'estimation de 420 min qu portait le fichier des jobs était une valeur sans mesure ; elle est remplacée par la mesure, avec sa provenance.

Et il refuse, sur données réelles, le job ICT-25 du créneau du 29/12 :

```text
| `ict25-v7-creneau-2912` | 20.0 Go | - | **NO_DEVICE** |
  myia-ai-01#gpu2 : porte de RAM de l'hote ORANGE (33 Go disponibles,
  vmmem WSL 162.2 Go engages) pour un besoin declare de 16.0 Go ;
  myia-po-2023#gpu1 : preuve d'etat perimee (614.2 h > 24 h) ;
  myia-po-2024#gpu0 : preuve d'etat perimee (649.1 h > 24 h) |
```

## Ce que l'organe ne fait pas

- Il ne **publie** rien dans le registre : il lit. La publication reste le geste de l'organe du registre (`debt_ledger.py append` puis `publish --git --emit`), qui seul calcule l'identifiant d'observation.
- Il ne **décide** pas qu'un job est prêt à partir d'une condition qu'il ne peut pas vérifier : si `blocked` est non vide, le plan rend `BLOCKED`, affiche la condition, et ne produit ni device, ni commande de réservation, ni commande de lancement. Quand la condition est levée, l'entrée doit être mise à jour avant qu'un nouveau plan puisse l'admettre.
- Il ne **lance** rien : il sort le plan et la commande de réservation. Le lancement reste couvert par `run_guarded.py` (gate d'admission, `held` avant le premier appel CUDA, `released` au teardown).

## Voir aussi

- [gpu-reservation.md](gpu-reservation.md) — le protocole du registre, la référence, les règles de publication ;
- [gpu-ledger-transport.md](gpu-ledger-transport.md) — le transport git de la branche de référence ;
- `scripts/coordination/ledger/debt_ledger.py` — l'organe du registre ;
- `scripts/ci/gpu_register.py` — la mesure d'admission ;
- `scripts/ci/run_guarded.py` — le lanceur gardé ;
- `scripts/ci/gpu_stage_proof.py` — la preuve des trois étages ;
- issue #1454 — la file d'expériences GPU de la flotte.
