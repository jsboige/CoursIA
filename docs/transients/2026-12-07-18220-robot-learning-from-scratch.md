# Robot Learning from Scratch — inventaire du curriculum

> RAPPORT — 2026-12-07 — inventaire externe #18220 — figé

- Source : https://github.com/ravediamond/robot-learning-from-scratch
- Référence vérifiée : branche `master`, commit `83e7b7bd11a0bc295ec268689c274ffdc65952ec`.
- Méthode : relever l’index, le curriculum de 14 semaines, les primers, drills et modules complémentaires annoncés.
- Limites : les fichiers `knowledge/` n’ont pas tous été ouverts individuellement; le contenu détaillé de chaque leçon, primer et exercice n’est pas décrit. Aucun jugement de couverture CoursIA.

## Parcours de 14 semaines

| Semaine | Thème |
|---|---|
| 1 | PyTorch depuis zéro |
| 2 | Entraînement, CNN et données SO-101 |
| 3 | Attention, Transformers et GPT-2 |
| 4 | Modèles génératifs |
| 5 | VLM et VLA |
| 6 | Apprentissage robotique et évaluation |
| 7 | JEPA et modèles du monde |
| 8 | Bases de robotique et registre de résultats |
| 9 | Simulations d’entretiens |
| 10 | Apprentissage par renforcement |
| 11 | Modèles de récompense et simulation |
| 12 | Moteur d’évaluation |
| 13 | Ingénierie des données robot |
| 14 | Déploiement sur l’ordinateur du robot |

Sources : [CURRICULUM.md](https://github.com/ravediamond/robot-learning-from-scratch/blob/83e7b7bd11a0bc295ec268689c274ffdc65952ec/CURRICULUM.md), [index des semaines](https://github.com/ravediamond/robot-learning-from-scratch/blob/83e7b7bd11a0bc295ec268689c274ffdc65952ec/weeks/README.md).

## Primers

Primers explicitement référencés : Transformers/attention; VLM; VLA; diffusion/flow matching; JEPA/SSL; modèles du monde et planification; statistiques d’évaluation robotique; banque de questions; apprentissage par renforcement; simulation/sim-to-real; évaluation à grande échelle; ingénierie des données robot; déploiement edge. Répertoire : [knowledge/](https://github.com/ravediamond/robot-learning-from-scratch/tree/83e7b7bd11a0bc295ec268689c274ffdc65952ec/knowledge).

## Drills et extensions

- Dix rounds PyTorch sans IA L01–L10 : attention causale, normalisation, entropie croisée, échantillonnage, RoPE, flow matching, entraînement, blocs Transformer, IoU/NMS et quaternions.
- Drills de programmation `drills/w1` à `drills/w8` : tables de hachage, piles, fenêtres glissantes, tas, parcours de grilles, graphes, programmation dynamique, conception de structures.
- Modules annoncés : apprentissage par renforcement, récompenses/simulation, évaluation, données robot et déploiement; extensions planifiées notamment sim-to-real, optimisation, fine-tuning VLA, contrôle, middleware et robotique humanoïde.
- Autres index : [ROADMAP.md](https://github.com/ravediamond/robot-learning-from-scratch/blob/83e7b7bd11a0bc295ec268689c274ffdc65952ec/ROADMAP.md), [RE_TRACK.md](https://github.com/ravediamond/robot-learning-from-scratch/blob/83e7b7bd11a0bc295ec268689c274ffdc65952ec/RE_TRACK.md), [drills](https://github.com/ravediamond/robot-learning-from-scratch/tree/83e7b7bd11a0bc295ec268689c274ffdc65952ec/drills), [flagship](https://github.com/ravediamond/robot-learning-from-scratch/tree/83e7b7bd11a0bc295ec268689c274ffdc65952ec/flagship), [reading](https://github.com/ravediamond/robot-learning-from-scratch/tree/83e7b7bd11a0bc295ec268689c274ffdc65952ec/reading).

## Leçons, drills et livrables concrets (fichiers inspectés au commit épinglé)

Complément à l’inventaire ci-dessus. Statut : chaque affirmation est **lue dans le fichier cité** au commit `83e7b7bd11a0bc295ec268689c274ffdc65952ec` (VERIFIE) ; les points annoncés sans exécution sont marqués RAPPORTE. Chemins relatifs à la racine du dépôt.

### Anatomie d’une journée (vérifiée sur `weeks/w1-pytorch-basics/d1-tensors-shapes/`)

Sept fichiers par dossier de jour (gabarit identique dans `weeks/README.md`) : `predict.md` (devinettes à écrire avant lecture), `README.md` (résumé d’une page), `predict_run.py` (affiche les réponses attendues), `wXdY_*.py` (l’exercice, `# TODO` à remplir), `test_wXdY_*.py` (tests, jamais édités), `review_wXdY.py` + `test_review_wXdY.py` (code plausible avec un bug planté), `questions.md` (questions d’entretien à l’oral). Séquence : `uv run pytest <dossier> -k "not review"` puis `-k review` ; `uv run python scripts/review.py add <dossier>` crée `review/cards.json` (absent du dépôt).

Exemple vérifié (W1 D1, `d1-tensors-shapes/w1d1_tensors.py`) : `to_tensor`, `flatten_time`/`unflatten_time` (y compris tenseur non contigu), `pad_episodes` (retourne `(N, T_max, D)` + masque booléen), `normalize` (`eps` pour une articulation immobile), `action_chunks` (fenêtres via `unfold`), `pick_device` ; 7 tests dans `test_w1d1_tensors.py` ; bug de revue : `joint_stats` fait `mean(dim=-1)` au lieu de `dim=0` et ne casse que sur un lot non carré.

### Les 14 semaines : dossiers, exercices, bugs de revue

| Sem. | Dossiers `d1`–`d5` | Exercices/livrables vérifiés (fichiers cités) | Bug de revue planté |
|---|---|---|---|
| 1 | `tensors-shapes`, `indexing-broadcasting`, `autograd`, `modules-training-loop`, `bc-so101-toy` | `w1d5_bc.py` : `split_by_episode`, `stack_frames`, `compute_norm_stats`, `BCPolicy` (normalisation en `forward`), `train_bc`, `hold_baseline_mse`, `save_policy`/`load_policy` strict ; le test exige val MSE < 75 % de « hold position » | moyenne sur le mauvais axe |
| 2 | `datasets-loaders`, `training-stability`, `cnn-encoders`, `real-so101-data`, `pixel-policy-real` | `w2d4_lerobot.py` : `read_info`, `load_frames`, `to_episodes`, `check_episode` (trous, non-fini, départ inactif), `action_state_lag` ; fournis `fake_lerobot.py`, `download_bowls.py`, `inspect_real.py` ; `d5` : politique pixels+état, `extract_frames.py`, `train_real.py --episodes 60` (~20 min) | fenêtres à cheval sur deux épisodes |
| 3 | `attention`, `multihead-cross`, `block-positions`, `gpt2-model`, `gpt2-weights-generate` | `w3d4_gpt2.py` (cible exacte : 124 439 808 paramètres) ; `w3d5_load_generate.py` : `load_hf_state_dict` (retrait du préfixe `transformer.`, transposition des poids Conv1D, saut de `attn.bias`/`masked_bias`, chargement strict), `generate`, `CharTokenizer`, `get_batch` ; `train_char.py` | masque causal qui cache trop |
| 4 | `mse-fails-vae`, `ddpm`, `flow-matching-2d`, `conditional-cfg`, `flow-policy-obstacle` | AVE, DDPM, flow matching + échantillonneur d’Euler, CFG, politique flow vs MSE en boucle fermée (`toy2d.py`, `sim2d.py`, `plot_flow.py`) | convention de temps inversée |
| 5 | `clip-siglip`, `vlm-plumbing`, `action-tokenizers`, `lora`, `mini-vla` | pertes CLIP et SigLIP, pixel shuffle + projecteur, tokeniseurs d’actions (bins uniformes, DCT), LoRA, mini-VLA (`vla_blocks.py`, `vla_world.py`) | jetons fusionnés sans réordonner les axes |
| 6 | `act`, `success-statistics`, `failure-detection`, `closed-loop-eval`, `dagger` | `w6d2_stats.py` : `wilson`, `bootstrap_ci`, `paired_bootstrap_diff`, `mcnemar_exact`, `trials_needed` (formule d’effectif incluse dans le résumé du jour) | rééchantillonnage de la mauvaise unité |
| 7 | `collapse-vicreg`, `sigreg-ema`, `probes-baselines`, `mini-lewm`, `planning-surprise` | VICReg + rang effectif, SIGReg/EMA/stop-gradient, sondes linéaire et MLP + R², world model pixels (`pixel_world.py`, `jepa_ref.py`), planificateur CEM, score de surprise | cible qui rend la prédiction triviale |
| 8 | `kinematics`, `cameras-calibration`, `control-latency`, `rederive-your-numbers`, `checkpoint-forensics` | `w8d4_rederive.py` : `wilson`, `audit_counts`, `load_anchor`, `auroc`, `recompute_anchor`, `bootstrap_auroc_ci` ; entrées citées : `reference/journal/papers/failure-monitors/results/counts_ci.json` et `reference/journal/papers/jepa-world-model/gaps/anchor_predictions.csv` (présence vérifiée) | une matrice de rotation |
| 9 | `ddp-resume`, `timed-coding`, `fix-the-script`, `research-verdict`, `system-design-pushback` | `d2` : `m1_attention.py` (10 min), `m2_flow.py` (12), `m3_cem.py` (13), `m4_bootstrap.py` (10) ; `d3` : `broken_bc.py`, 7 bugs plantés, un test par bug, livrable `FIXES.md` (7 lignes) ; `d4` : `paper_to_experiment.md` (10 champs) + `w9d4_verdict.py` (`paired_diff_ci`, `verdict`) sur `mock_experiment.py` (« +15 points », 30 départs appariés) ; `d5` : `system_design.md` (essaim de 10 bras, 35 min), `pushback.md` (5 affirmations), `final_retro.md`, rounds enregistrés, sans tests | valeur de retour jamais lue |
| 10 | `returns-policy-gradient`, `ppo`, `sac`, `offline-rl-iql`, `recap-advantage-conditioning` | monde fourni `rl_envs.py` (`Reach2D`, `expert_action`, `evaluate` à départs fixes) ; `w10d1_pg.py` : `discounted_returns`, `gae`, `log_prob`, `reinforce_loss`, `train_reinforce` ; `w10d4_iql.py` : `expectile_loss`, `awr_weights`, `train_bc`, `train_iql` (jeu 25 % expert / 25 % aléatoire / 50 % anti-expert) | retours qui fuient entre épisodes |
| 11 | `reward-models`, `mujoco-basics` (deux jours seulement ; d3–d5 planifiés au ROADMAP) | `w11d1_rewards.py` : `train_success_classifier`, `threshold_for_precision`, `progress_pairs`, `pairwise_loss`, `train_progress_model`, `spearman` ; `reward_data.py` fourni avec indice trompeur (« gripper fermé » dans 95 % des succès contre 5 % des autres) ; `w11d2_mujoco.py` : `n_substeps`, `pd_torque`, `control_step`, `ee_pos`, `ee_jacobian`, `ik_step`, `solve_ik` ; modèle `so101_like.xml` (5 articulations, pas 2 ms, déclaré « NOT the official model ») | arrondi (16 au lieu de 16,67 sous-pas) |
| 12 | `protocol`, `compare-policies`, `failure-taxonomy`, `latency-target`, `repro-report` | `evalkit.py` fourni (3 issues, 7 causes d’échec, 4 étapes) ; `w12d1_protocol.py` : `make_schedule`, `blind_aliases`, `validate_record`, `expected_success` ; `w12d5_report.py` : `tensor_fingerprint`, `config_hash`, `run_manifest`, `flatten`, `manifest_diff`, `results_table` + conception `design.md` notée par `rubric.md` (10 critères 0/1/2, barème 0–20) | dénominateur d’un taux |
| 13 | `dataset-qa`, `curation-splits`, `mixtures-scaling`, `video-at-scale`, `flywheel` | `fake_fleet.py` fourni avec défauts connus (caméra gelée {3,77}, articulation morte {12,140}, butée {45}, trop long {60}, trop court {99}, doublon {150}) ; `w13d1_qa.py` : `longest_frozen_run`, `dead_joints`, `limit_fraction`, `robust_z`, `content_hash`, `qa_report` ; `w13d5_flywheel.py` : `intervention_segments`, `correction_dataset`, `review_queue`, `allocate_collection` + conception notée | comment le split est tiré |
| 14 | `export-parity`, `quantization`, `real-time-chunking`, `safety-layer`, `fleet-rollout` | `w14d1_export.py` : `DeployablePolicy` (statistiques en buffers), `export_onnx` (`dynamo=False`, lot dynamique), `run_onnx`, `parity` (parité fp32 attendue ~1e-6) ; `tensorrt_on_orin.md` (référence) ; `w14d5_rollout.py` : `verify_artifact`, `shadow_disagreement`, `rate_ratio_pvalue`, `canary_decision`, `stage_sizes` + conception notée | forme figée à l’export |

### Drills vérifiés

- `drills/w1` : `p01_two_sum` (O(n)), `p02_valid_brackets` (`valid_blocks`), `p03_sliding_max` (deque monotone), `p04_merge_intervals` (`merge_segments`), `p05_first_bad` (recherche binaire sur prédicat ; le test borne les appels à `max(1, n.bit_length() + 1)`), tests dans `test_drills_w1.py`.
- `drills/w2`–`w8` : `pair_sum_sorted`, `dedupe_sorted`, `longest_under_budget`, `three_sum_zero` ; `k_closest`, `merge_k_sorted`, médiane glissante (`add`/`median`), `top_k_frequent` ; `count_islands`, `grid_shortest_path`, `flood_fill`, `spread_time` ; `count_components`, `topo_order`, `dijkstra`, `has_cycle` ; `ways_to_climb`, `min_coins`, `lis_length`, `edit_distance` ; `min_robots`, `min_removals`, `lcs_length`, `knapsack` ; cache LRU, trie, tampon circulaire (`push`/`mean`), `rotate_90` en place. Chaque dossier porte son `test_drills_wN.py`.
- `drills/live` : L01 attention causale multi-têtes avec cache KV (45 min), L02 LayerNorm/RMSNorm, L03 entropie croisée stable avec `ignore_index` et lissage, L04 top-k/top-p, L05 RoPE, L06 perte flow matching + échantillonneur d’Euler, L07 pas d’entraînement (accumulation, clipping, warmup+cosinus, 45 min), L08 bloc pré-norm + compte de paramètres (45 min), L09 IoU/NMS vectorisés, L10 quaternions ; un test par prompt dans `test_live.py`.

### Livrables écrits et projet phare

- W9 : `paper_to_experiment.md` (décision, réclamation testable, baseline la moins chère, métrique, n, ligne de passe, ligne d’échec, carte des confusions, coût), `FIXES.md`, `system_design.md`, `pushback.md`, `final_retro.md`.
- Trois conceptions notées, une par semaine 12/13/14 : `design.md` + `rubric.md` (critères 0/1/2 ; 0–9 senior ou moins, 10–14 senior+, 15–17 staff, 18–20 staff confirmé).
- `flagship/` : comparaison de 4 politiques (ACT, SmolVLA, VLA-JEPA, une politique propre) sur SO-101 ; `PROTOCOL.md` (10 départs marqués × 5 répétitions = 50 par politique, 200 au total ; alias A–D scellés ; délai de 60 s ; 7 étiquettes d’échec ; second juge sur 20 % des essais avec κ ; 50 appels à blanc puis 500 appels chronométrés sur Orin), `PREREG.md` (H1–H4, McNemar exact + Holm sur 6 paires, différence minimale détectable ~27 points à n = 50), `RUNBOOK.md`, et `make_sheet.py` / `analyze.py` / `demo_records.py` qui importent le code de la semaine 12 ; jalons M0–M3.
- Suivi et accompagnement : `PROGRESS.md` (contrôles hebdomadaires sans IA, rappel différé du lundi, porte du vendredi, cartes propres, décompte honnête de l’usage IA) ; `CHEATSHEET.md` (8 sections, « 15 idées ») ; `knowledge/` contient 15 primers numérotés `01`–`15` plus `README.md` (16 fichiers `.md`, vérifié).

### Limites d’accès (vérifiées)

1. **Solutions hors de `master`** : la branche `solutions` existe (branches du dépôt : `cheat-sheet`, `master`, `solutions`, `week-lessons`) et n’a pas été inspectée. `flagship/README.md` indique que ses scripts tournent une fois les labos de la semaine 12 verts sur `master`, « or immediately on the `solutions` branch ».
2. **`reference/` est un instantané en lecture seule** : `road-to-robotics @ c2a37e5, synced 2026-11-03T16:18Z` (`reference/SNAPSHOT.txt`), 170 fichiers sous `reference/journal/` dont 14 sous-répertoires dans `papers/`. Rafraîchir exige un clone local et `scripts/sync_reference.sh <chemin>` (git pull sur le clone, puis remplacement de `reference/journal/{book,papers}`) ; « Some links inside the book point to files outside this snapshot; those are expected to break » (`reference/README.md`).
3. **W8 D4 dépend de fichiers de l’auteur** sous `reference/journal/papers/...` : présence vérifiée au commit épinglé ; sans eux l’exercice n’a pas de données d’entrée.
4. **`reading/` exige des clones externes** : `huggingface/lerobot` au commit `06f78b6` et `road-to-robotics` (`reading/README.md`) ; `reading/notes/` ne contient que `.gitkeep` au commit épinglé.
5. **W2 D4–D5 : Internet requis** pour le jeu Hugging Face `ravediamond/so101_bowls_all_trimmed` (182 épisodes, 61 462 images à 30 fps, 2 caméras ; vidéos via `--videos`, annoncées « large »). `download_bowls.py` importe `huggingface_hub`, non listé directement dans les `dependencies` de `pyproject.toml`.
6. **W3 D5 : environ 500 Mo** de poids GPT-2 réels téléchargés une fois (`GPT2_REAL=1 … -k real`) ; `train_char.py` annoncé ~10 min sur MPS (RAPPORTE, non exécuté ici).
7. **W11 D2** : dépendance `mujoco` (déclarée) ; la visionneuse `python -m mujoco.viewer` est optionnelle et demande un affichage.
8. **W14 D1** : `tensorrt_on_orin.md` déclare « Written from NVIDIA's documentation, not executed by the author » ; les moteurs TensorRT sont propres au GPU et à la version ; non exécutable sur Mac.
9. **Projet phare** : requiert un SO-101 réel et un Jetson Orin ; `RUNBOOK.md` précise « Nothing here was executed on hardware by the author of this file; the analysis scripts were tested on the synthetic data of `demo_records.py` » ; cible LeRobot 0.6.x et avertit que les drapeaux changent entre versions.
10. **Environnement** : `requires-python >= 3.11`, installation par `uv sync` (torch, numpy, pytest, matplotlib, pandas, pyarrow, transformers, mujoco, onnx, onnxruntime ; extra `video` = `av`) ; `pytest` cible `testpaths = ["weeks", "drills"]`. Le README annonce « No GPU needed. Everything runs on a Mac (CPU or MPS) in under 5 minutes » (RAPPORTE, non mesuré ici).
11. **Discipline, pas secret** : les valeurs attendues sont dans des tests visibles (`test_*.py`, `test_live.py`, `test_drills_*.py`) ; le mode « AI off » repose sur l’auto-discipline, et `CLAUDE.md` interdit à un assistant d’écrire ou de corriger `weeks/**/w*d*_*.py`, `weeks/**/review_*.py`, `drills/**/p*.py` et `drills/live/L*.py`.
12. **Portée de cette inspection** : aucun test n’a été exécuté, aucun dépôt n’a été cloné ; les 70 dossiers de jour n’ont pas été ouverts un par un (tableaux « The week in one table » et résumés de jour utilisés) ; les 170 fichiers de `reference/journal/` n’ont pas été ouverts individuellement ; la branche `solutions` n’a pas été lue.
