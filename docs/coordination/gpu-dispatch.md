# Dispatch GPU — occupation dans la durée et plan de routage

> PÉRENNE — vivant — dernière révision 2026-12-28
>
> **Tenancier** : `myia-ai-01:CoursIA-2` (régie GPU de la flotte).
> **Organe** : `scripts/coordination/gpu_dispatch.py` (stdlib seule, aucun GPU requis).
> **Données** : `scripts/coordination/gpu_fleet.json` (capacités et rôles, chaque capacité portant sa source), `scripts/coordination/gpu_jobs.json` (la demande déclarée).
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

## Trois règles de mesure qui ne vont pas de soi

**L'union, pas la somme.** Deux fenêtres qui se recouvrent ne comptent qu'une fois. Sans cela, un device qui se réclame deux fois en parallèle compte double et le taux dépasse 100 %.

**Une libération publiée tardivement ferme la fenêtre à la fin *annoncée*.** Mesure du 28/12 sur la référence : `myia-po-2023#gpu1` publie sa libération le 2026-12-03 pour un run annoncé le 2026-10-21 de 16:41 à 20:00 (« run terminé depuis, aucun processus de cette lane sur le device »). Sans cette règle, la fenêtre vaut 43 jours et le device paraît occupé 55,7 % du temps au lieu de 3 h 19. Le délai de publication n'est pas de l'occupation. Les fenêtres ainsi fermées sont **listées** dans le rapport : une correction silencieuse serait une triche.

**Une libération sans `held` qui la précède ne compte aucune occupation.** Témoin négatif : un device jamais tenu n'a pas de taux. C'est le cas de `myia-po-2024#gpu0` à sa deuxième observation.

## L'état mesuré de la flotte (28/12, référence `ops/gpu-ledger`)

| device | observations publiées | dernière observation | occupation sur 1386 h (depuis le 01/11) |
|---|---:|---|---:|
| `myia-ai-01#gpu2` | 320 | 0,1 h | **261,6 h — 18,9 %** |
| `myia-po-2023#gpu1` | 2 | 614 h | non mesurable (aucune fenêtre dans la fenêtre) |
| `myia-po-2024#gpu0` | 3 | 649 h | 0,1 h |

Le plan de dispatch du 28/12 routes **les six jobs déclarés vers `myia-ai-01#gpu2`**, parce que les deux autres machines sont écartées par la porte de fraîcheur. C'est le blocage mesuré du routage inter-machines : **les GPU de la flotte existent, ils ne sont pas visibles**. Une observation publiée par machine et par jour les rendrait cibles.

Et il refuse, sur données réelles, le job ICT-25 du créneau du 29/12 :

```
| `ict25-v7-creneau-2912` | 20.0 Go | - | **NO_DEVICE** |
  myia-ai-01#gpu2 : porte de RAM de l'hote ORANGE (33 Go disponibles,
  vmmem WSL 162.2 Go engages) pour un besoin declare de 16.0 Go ;
  myia-po-2023#gpu1 : preuve d'etat perimee (614.2 h > 24 h) ;
  myia-po-2024#gpu0 : preuve d'etat perimee (649.1 h > 24 h) |
```

## Ce que l'organe ne fait pas

- Il ne **publie** rien dans le registre : il lit. La publication reste le geste de l'organe du registre (`debt_ledger.py append` puis `publish --git --emit`), qui seul calcule l'identifiant d'observation.
- Il ne **décide** pas qu'un job est prêt : le fichier des jobs porte une condition `blocked` **nommée** (l'événement à attendre), et le plan ne dispense d'aucune.
- Il ne **lance** rien : il sort le plan et la commande de réservation. Le lancement reste couvert par `run_guarded.py` (gate d'admission, `held` avant le premier appel CUDA, `released` au teardown).

## Voir aussi

- [gpu-reservation.md](gpu-reservation.md) — le protocole du registre, la référence, les règles de publication ;
- [gpu-ledger-transport.md](gpu-ledger-transport.md) — le transport git de la branche de référence ;
- `scripts/coordination/ledger/debt_ledger.py` — l'organe du registre ;
- `scripts/ci/gpu_register.py` — la mesure d'admission ;
- `scripts/ci/run_guarded.py` — le lanceur gardé ;
- `scripts/ci/gpu_stage_proof.py` — la preuve des trois étages ;
- issue #1454 — la file d'expériences GPU de la flotte.
