# bakeoff_large

Banc Phase A0 de l'EPIC #1028 / Issue #17586 (Audiobook) — modèles TTS au-delà
de 8 GB de VRAM, production audiobook français pour l'Association
Bibliothèques Sonores.

## Périmètre

- Machine : `myia-po-2023:CoursIA-2` — RTX 3090 24 GB + RTX 3080 16 GB.
- Disjoint de `bakeoff_small/` (`myia-po-2027:CoursIA-2`, RTX 4060 8 GB).

## Convention

- Chaque modèle candidat = 1 client dans `clients/<modele>.py`.
- Chaque banc = 1 appel à l'organe `banc_phase_a0.py` (rendu + prosodie + WER,
  métriques écrites dans `<out-root>/metrics.json`) :
  ```bash
  python bakeoff_large/banc_phase_a0.py --client <modele> \
      --language French --text "$(cat prosody_lab/bench_extracts/extract_A_narration.txt)" \
      --out-root <run-id>/A0-bakeoff/<modele>/extract_A_narration
  ```
  (`prosody_lab/ab_engine_test.py` reste le harnais **historique** des moteurs
  *service* (FishAudio, Kokoro, Chatterbox par ports HTTP) : il ne connaît ni
  les clients locaux ni les extraits A|B de l'issue.)
- Verdict plancher : `python scripts/tts_verification/verify_prosody.py --single <wav>` + WER Whisper.
- La table des mesures est **committée** dans `results/<modele>/bake_results.json`
  (forme miroir de `bakeoff_small/results/`).
- Aucun binaire audio dans le dépôt — dépôt GDrive
  `G:\Mon Drive\MyIA\Projets\BibliothequesSonores\<run-id>\A0-bakeoff\`.

## Run-id courant

`run-20260924-143012` (à confirmer en début de Phase A).

Banc A0 du 2026-12-13 (première mesure, VoxCPM2) : `run-20261213-080000`.

## Modèles candidats (veille c.815, sous-agent haiku)

Tableau mis à jour dynamiquement dans `models_shortlist.md`.
