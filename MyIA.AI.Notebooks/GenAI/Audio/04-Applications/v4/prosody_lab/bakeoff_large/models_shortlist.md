# Shortlist modèles TTS — Phase A0 EPIC #1028 / Issue #17586

**Filtres** : poids ouverts · VRAM pic ≤ 24 GB (cible RTX 3090) · français natif ou multilingue · expressivité narrateur.

**Statut** : veille **complète** c.815 (sub-agent haiku `a19c5213ede6a3ba3`, durée 117 s, 27 tool_uses, evidence-cited ([model-delegation.md](../../../../../../../.claude/rules/model-delegation.md)) · **rafraîchie le 2026-12-12** (lane `myia-po-2023:CoursIA-2`, voir « Rafraîchissement 2026-12-12 »).

## Rafraîchissement 2026-12-12 — delta depuis c.815

La veille c.815 reste la base ; ce que la re-veille ajoute, ce sont les modèles **sortis depuis** (VoxCPM2, avril 2026) et des **confirmations d'écart** sur des candidats déjà listés. Chaque fait ci-dessous est lu **en source primaire** (model card / dépôt officiel / API HuggingFace), pas dans un classement secondaire.

### Candidats à ajouter

| Modèle | Repo HF | Params | Langues (FR ?) | Licence | Sortie | Voice cloning | Notes |
|---|---|---|---|---|---|---|---|
| **VoxCPM2** | [openbmb/VoxCPM2](https://huggingface.co/openbmb/VoxCPM2) (code : [OpenBMB/VoxCPM](https://github.com/OpenBMB/VoxCPM)) | **2B** (backbone MiniCPM-4) | **30 langues, FR listé** (français, allemand, italien, espagnol, portugais…) | **Apache-2.0** (code *et* poids) | **48 kHz** (entrée 16 kHz, sortie 48 kHz par super-résolution AudioVAE V2) | Oui (référence 16 kHz) + Voice Design (description NL) | Release **2026-04** ; **1 202 488 téléchargements**, 1 359 likes au relevé. Entraîné sur **2 M d'heures** de parole multilingue. **Seul candidat du tableau à sortir nativement au format exigé par l'issue (48 kHz)**. Réserve de la card : « performance varies across languages depending on training data availability ». |
| **Ming-3.0-tts-0.5B** (Ant Group / inclusionAI) | [inclusionAI/Ming-3.0-tts-0.5B](https://huggingface.co/inclusionAI/Ming-3.0-tts-0.5B) | **0.5B** (backbone Qwen2.5-0.5B + tête DiT + tokeniseur audio + encodeur de locuteur) | **7 langues dont le FR** (zh, en, de, es, **fr**, ko, ja) | **MIT** | **44,1 kHz** | Oui (encodeur de locuteur) + Voice Design + contrôle paralinguistique | **18 267 téléchargements**, 259 likes. Contrôle **libre** (free-form) du débit, de l'émotion et des paramètres paralinguistiques — le plus paramétrable du tableau pour un rendu de narration long. Sortie 44,1 kHz : **conversion à 48 kHz nécessaire** (contrainte de l'issue). |

### Écarts confirmés (la shortlist c.815 ne change pas, mais la preuve est plus nette)

- **VibeVoice-Realtime-0.5B** ([microsoft/VibeVoice-Realtime-0.5B](https://huggingface.co/microsoft/VibeVoice-Realtime-0.5B), MIT) : la card liste bien le français parmi les **neuf langues supplémentaires** (de, fr, it, ja, ko, nl, pl, pt, es), mais elle précise dans la même section que le modèle « **is currently intended for English speech only; other languages may produce unpredictable results** ». Un anglais-first dont le français n'est qu'expérimental **ne convient pas** à une production audiobook française. → **écarté pour A0**.
- **Breeze-TTS-2** ([BreezeBlue/Breeze-TTS-2](https://huggingface.co/BreezeBlue/Breeze-TTS-2), 3B) : **n°1 des poids ouverts** sur le classement Artificial Analysis, mais **le français n'est pas supporté** (EN + CN) et la **licence des poids est non commerciale** (« BreezeBlue Research and Non-Commercial License » ; l'usage commercial ne vient que de l'hébergement payant, dont l'abonnement n'étend pas les droits du modèle auto-hébergé). → **écarté**, malgré sa place de tête.
- **IndexTTS-2.5** (0.8B, release 2026-08-10) : langues documentées CN, EN, JA, ES, AR — **pas de français** ; licence « bilibili Model Use License ». → **confirme** l'écart d'`IndexTTS-2` déjà listé.
- **Magpie TTS Multilingual** (NVIDIA, 357M) : 12 langues dont le FR, mais **pas de clonage de voix** (5 voix prédéfinies) et licence « NVIDIA Open Model License ». → **écarté pour A0** (l'issue demande du clone) ; candidat de repli pour un rendu à voix fixe.

### Porte d'entrée du banc : ouverte (relevé 2026-12-13)

La porte disque du siège n'est plus **`no-growth`** : relevé du 2026-12-13 sur D: **356 Gio libres / 81 % utilisé**. Le premier client du banc (`clients/voxcpm2.py`, poids 4,96 Go dans le cache HF `D:\hf-cache\huggingface`) est donc passé, et le banc A0 a été **exécuté** — voir « Banc A0 — première mesure » plus bas. La suite de l'ordre de priorité reste : `Qwen3-TTS-12Hz-1.7B` → `CosyVoice3-0.5B-2512` → `Zonos-v0.1-transformer` → `Ming-3.0-tts-0.5B`.

### Ce que la re-veille change dans la recommandation

La recommandation c.815 (CosyVoice3, Qwen3-TTS 1.7B, Zonos) tient : rien n'y est réfuté. `VoxCPM2` entre **en tête de banc** (seul 48 kHz natif, Apache-2.0, 30 langues dont le FR) et `Ming-3.0-tts-0.5B` entre **comme candidat à contrôle fin** (MIT, 0.5B, FR natif, contrôle paralinguistique libre). Le reste de la shortlist est inchangé.

## Banc A0 — première mesure (VoxCPM2, 2026-12-13)

Mesure **exécutée** sur le siège `myia-po-2023:CoursIA-2` (RTX 3090 24 GB), via l'organe
`bakeoff_large/banc_phase_a0.py` (client `clients/voxcpm2.py`) sur les deux extraits de
l'issue (`extract_A_narration.txt`, `extract_B_dialogue.txt`). Rendu : `verify_prosody.py --single`
+ WER `faster-whisper-tiny`. Table complète : [`results/voxcpm2/bake_results.json`](results/voxcpm2/bake_results.json).

| Modèle | Extrait | Sortie | Durée | RTF | VRAM pic | WER | Prosodie (verdict collé) |
|---|---|---|---:|---:|---:|---:|---|
| **VoxCPM2** | A (narration) | 48 kHz | 28,00 s | 1,685 | 6,12 GB | **35,8 %** | `WARN` — `ERRATIC` (axe `motion`), `melody_verdict=EXPRESSIVE`, `breath=STEADY`, `voice=CONSISTENT` (1 cluster) |
| **VoxCPM2** | B (dialogue) | 48 kHz | 22,08 s | 1,522 | 5,95 GB | **21,1 %** | `WARN` — `ERRATIC` (axe `motion`) + `DRIFTING` (informationnel), `melody_verdict=EXPRESSIVE`, `breath=STEADY`, `voice=DRIFTING` (2 clusters) |

- **48 kHz natifs**, sans conversion : conforme au format exigé par l'issue (seul candidat de la shortlist dans ce cas).
- **Aucun `REJECT`** : le plancher mesure n'écarte pas VoxCPM2 ; le `WARN` porte sur l'axe `motion` (variation de hauteur), que l'instrument signale comme erratique — l'oreille tranche, comme le dit la portée de l'organe.
- Voix de référence : même asset que les clients `cosyvoice3` et `zonos` (`_runtime/CosyVoice/asset/zero_shot_prompt.wav`, voix zh) → la comparaison porte sur la prosodie, pas sur le timbre.
- Rendus et métriques : `G:\Mon Drive\MyIA\Projets\BibliothequesSonores\run-20261213-080000\A0-bakeoff\voxcpm2\`.
- Contrainte mesurée : `RTF ≈ 1,5-1,7` sur 3090 (temps réel × 1,5) — un audiobook de 3 h demande ~4,5 h de rendu sur cette carte.

## Modèles déjà mesurés dans le dépôt (références — pas de nouveau banc)

| Modèle | Statut | Notes |
|---|---|---|
| FishAudio S2-Pro (cloné) | référence | voix clone, déjà dans `ab_engine_test.py` |
| Qwen3-TTS VoiceDesign (route narrator #15002/#15016) | référence | reroute narrateur |
| Kokoro 82M | référence | floor léger, déjà mesuré |
| Chatterbox | référence | déjà mesuré |
| Higgs Audio (v1) | référence | licence non commerciale à signaler |

## Banc A0 — deuxième mesure (CosyVoice3-0.5B-2512, 2026-12-13)

Mesure **exécutée** sur le siège `myia-po-2023:CoursIA-2`, via l'organe
`bakeoff_large/banc_phase_a0.py` (client `clients/cosyvoice3.py`, déjà sur `main`
depuis #18442) sur les deux extraits de l'issue. Table complète :
[`results/cosyvoice3/bake_results.json`](results/cosyvoice3/bake_results.json).

| Modèle | Extrait | Sortie | Durée | RTF | VRAM pic | WER | Prosodie (verdict collé) |
|---|---|---|---:|---:|---:|---:|---|
| **CosyVoice3-0.5B-2512** | A (narration) | 24 kHz | 28,04 s | 0,985 | 3,45 Go | **43,3 %** | `WARN` — `ERRATIC` (axe `motion`), `melody_verdict=EXPRESSIVE`, `breath=STEADY`, `voice=CONSISTENT` (1 cluster) |
| **CosyVoice3-0.5B-2512** | B (dialogue) | 24 kHz | 21,08 s | 1,323 | 3,41 Go | **23,7 %** | `WARN` — `ERRATIC` (axes `span` et `motion`), `melody_verdict=EXPRESSIVE`, `breath=STEADY`, `voice=CONSISTENT` (1 cluster) |

- **24 kHz natifs** : le format 48 kHz exigé par l'issue n'est **pas** atteint nativement — un rééchantillonnage serait nécessaire, et il n'a pas été fait ici.
- **Aucun `REJECT`** : le plancher mesuré n'écarte pas CosyVoice3. Les deux `WARN` portent sur l'axe `motion` (variation de hauteur), que l'instrument signale comme erratique ; sur l'extrait B s'y ajoute l'axe `span`. La portée de l'organe est explicite : le phrasé, les pauses et la justesse émotionnelle restent à l'oreille.
- **RTF non comparable à la mesure VoxCPM2** (#31909) : l'exécution n'a pas surchargé `CUDA_VISIBLE_DEVICES` et a donc tourné sur la RTX 3080 Ti Laptop (16 Go, device 0), alors que la mesure VoxCPM2 a été forcée sur la RTX 3090 (24 Go, device 1). Le WER et le verdict de prosodie ne dépendent pas de la carte ; le RTF, si.
- Voix de référence : même asset que les clients `cosyvoice3` et `zonos` (`_runtime/CosyVoice/asset/zero_shot_prompt.wav`, voix zh) → la comparaison porte sur la prosodie, pas sur le timbre.
- Rendus et métriques : `G:\Mon Drive\MyIA\Projets\BibliothequesSonores\run-20261213-090700\A0-bakeoff\cosyvoice3\`.
- Environnement (relevé firsthand) : `torch 2.5.1+cu121` — le client `transformers 4.51` importe son intégration `flex_attention`, qui exige `torch >= 2.5` ; `numpy 1.26.4` épinglé (`onnxruntime`, `numba` et `scipy` ont été construits contre l'ABI NumPy 1.x) ; `onnx 1.16.2` (`ml_dtypes` 0.2.0 ne fournit pas `float4_e2m1fn`, exigé par les `onnx` récents) ; `pyarrow 17.0.0` (le processor de dataset de CosyVoice lit les tokens parquet).

## Shortlist A0 (veille c.815)

| Modèle | Repo HF | Params | VRAM pic | Langues (FR ?) | Licence | Voice cloning | Notes |
|---|---|---|---|---|---|---|---|
| **CosyVoice3-0.5B-2512** | [FunAudioLLM/Fun-CosyVoice3-0.5B-2512](https://huggingface.co/FunAudioLLM/Fun-CosyVoice3-0.5B-2512) | 0.5B | ~4-6 GB BF16 | **FR natif** (9 langues + 18 dialectes CN) | Apache-2.0 | Oui (zero-shot cross-lingual) | MAJ 2025/12 ; SOTA content consistency, prosodie naturelle, latence streaming 150 ms. **Cible A0 audiobooks.** |
| **Qwen3-TTS-12Hz-1.7B** | [Qwen/Qwen3-TTS-12Hz-1.7B](https://github.com/QwenLM/Qwen3-TTS) | 1.7B | ~8-10 GB BF16 (FA2) | **FR natif** (10 langues + dialectes CN) | Apache-2.0 | Oui (clone 3 s, ref audio local/URL/base64/numpy) | Release 2026-01 ; Voice Design par prompt NL, latence E2E 97 ms. **Concurrent direct FishAudio S2-Pro.** |
| **Qwen3-TTS-12Hz-0.6B** | [Qwen/Qwen3-TTS-12Hz-0.6B](https://github.com/QwenLM/Qwen3-TTS) | 0.6B | ~3-5 GB BF16 (FA2) | **FR natif** | Apache-2.0 | Oui (3 s clone) | Variante légère du 1.7B ; idéal pour bench A0 budget VRAM serré |
| **MOSS-TTS Local** | [OpenMOSS-Team/MOSS-TTS](https://huggingface.co/OpenMOSS-Team/MOSS-TTS) | 1.7B | ~8 GB BF16 | **FR natif** (20 langues) | Apache-2.0 | Oui (zero-shot court + continuation prefix) | Variante "Local" 1.7B ; collection maj 2026-07. Variante 8B ("Delay") au-dessus de 24 GB → exclue |
| **Zonos-v0.1-transformer** | [Zyphra/Zonos-v0.1-transformer](https://huggingface.co/Zyphra/Zonos-v0.1-transformer) | 2B | **6 GB+** (RTX 3000+) | **FR natif** (EN/JA/CN/FR/DE) | Apache-2.0 | Oui (zero-shot 10-30 s + audio prefix) | 44 kHz natif, RTF ~2× sur RTX 4090 ; contrôle fin pitch/rate/émotion. **Marge VRAM confortable sur 3090.** |
| **Higgs TTS 2 (3B-base)** | [bosonai/higgs-tts-2-3b-base](https://huggingface.co/bosonai/higgs-tts-2-3b-base) | 6B (3.6B LLM + 2.2B audio FFN) | ~14-18 GB BF16 | 4 langues (FR **non confirmé** sur la card) | CC-BY-NC-SA-4.0 | Oui (zero-shot + multi-speaker) | Seed-TTS SIM 67.70 (meilleur du comparatif), win-rate émotions 75.7 % vs gpt-4o-mini-tts. **Limite : non-commercial + FR à vérifier.** |
| **OuteTTS-1.0-1B** | [OuteAI/Llama-OuteTTS-1.0-1B](https://huggingface.co/OuteAI/Llama-OuteTTS-1.0-1B) | 1B (BF16) | ~6-8 GB | **FR natif** (high-tier) | CC-BY-NC-SA-4.0 (base Llama3.2) | Oui (one-shot 10 s) | 60 k h audio ; optimal 42 s/run (~32 s avec ref 10 s). **Non-commercial.** |
| **CosyVoice2-0.5B** | [FunAudioLLM/CosyVoice2-0.5B](https://huggingface.co/FunAudioLLM/CosyVoice2-0.5B) | 0.5B | ~4-6 GB | **FR natif** (9 langues) | Apache-2.0 | Oui (zero-shot cross-lingual) | Base 2024/12, maj 2025/08 (triton trtllm) ; **préférer CosyVoice3 si neuf OK** |

### Modèles écartés (et pourquoi)

- **Spark-TTS-0.5B** : FR non supporté (EN/CN uniquement), CC-BY-NC-SA-4.0. → [card](https://huggingface.co/SparkAudio/Spark-TTS-0.5B)
- **MeloTTS-French** : pas de voice cloning, prosodie plate (VITS2), orienté CPU. → [card](https://huggingface.co/myshell-ai/MeloTTS-French)
- **GPT-SoVITS v2/v3** : pas de FR natif dans la liste documentée (EN/JA/KO/Cantonais/CN). → [repo](https://github.com/RVC-Boss/GPT-SoVITS)
- **MetaVoice-1B-v0.1** : anglais uniquement. → [card](https://huggingface.co/metavoiceio/metavoice-1B-v0.1)
- **IndexTTS-2** : FR non confirmé sur la card ; papier 2025-06. → [card](https://huggingface.co/IndexTeam/IndexTTS-2)
- **Kyutai Pocket TTS** : CPU-only 100M, design on-device — utile pour notebook de comparaison CPU vs GPU, pas pour A0 GPU. → [card](https://huggingface.co/kyutai/pocket-tts)

## Recommandation banc A0 (3-4 slots prioritaires)

1. **CosyVoice3-0.5B-2512** — Apache-2.0, FR natif, zero-shot, SOTA 2025/12, ~5 GB VRAM.
2. **Qwen3-TTS-12Hz-1.7B** — Apache-2.0, VoiceDesign NL, clone 3 s, remplace FishAudio S2-Pro + Qwen3-TTS VoiceDesign existants.
3. **Zonos-v0.1-transformer** — Apache-2.0, 6 GB, contrôle émotion + pitch, RTF 2×.
4. *(option)* **Higgs TTS 2** — licence CC-BY-NC-SA-4.0 : **admissible avec mention** « produit à fin d'enseignement, sans usage commercial » ; elle n'est plus à arbitrer par le user (#17586, décision du 29/11).

## Plan de banc séquentiel

1. Installer l'env (règle F : pas de contournement) : `pip install -r bakeoff_large/requirements.txt` avec transformers, accelerate, torch>=2.5, etc.
2. Pour chaque modèle (1 PR par modèle) :
   - `clients/<modele>.py` (interface uniforme `synth(text, out_wav, **kwargs) -> dict`)
   - Banc via `python bakeoff_large/banc_phase_a0.py --client <modele> --text <texte> --out-root runs/<run-id>/A0-bakeoff/<modele>/` (l'organe réel du dépôt ; `prosody_lab/ab_engine_test.py` est le harnais historique des moteurs *service* et n'expose pas cette interface)
   - Verdict plancher : `python scripts/tts_verification/verify_prosody.py --single <wav>` + WER Whisper
   - Une ligne par modèle sur #17586 dès mesurée
3. Aucun binaire audio dans le dépôt — tout sur GDrive `G:\Mon Drive\MyIA\Projets\BibliothequesSonores\<run-id>\A0-bakeoff\`
4. Rythme : 1 modèle par cycle (pas de lot), poster chaque mesure sur #17586.

## Banc A0 — troisième mesure (Qwen3-TTS-12Hz-1.7B-CustomVoice, 2026-12-13)

Mesure **exécutée** sur le siège `myia-po-2023:CoursIA-2`, via l'organe
`bakeoff_large/banc_phase_a0.py` (client `clients/qwen3_tts_customvoice.py`, déjà sur `main`)
sur les deux extraits de l'issue. Table complète :
[`results/qwen3_tts_customvoice/bake_results.json`](results/qwen3_tts_customvoice/bake_results.json).

| Modèle | Extrait | Sortie | Durée | RTF | VRAM pic | WER | Prosodie (verdict collé) |
|---|---|---|---:|---:|---:|---:|---|
| **Qwen3-TTS-12Hz-1.7B-CustomVoice** | A (narration) | 24 kHz | 27,6 s | 2,977 | 4,59 Go | **50,75 %** | `WARN` / `ERRATIC` (axes `span` + `motion`) · mélodie `EXPRESSIVE` · souffle `FADING` · voix `CONSISTENT` (1 cluster) |
| **Qwen3-TTS-12Hz-1.7B-CustomVoice** | B (dialogue) | 24 kHz | 30,4 s | 2,513 | 4,59 Go | **23,68 %** | `WARN` / `ERRATIC` (axes `span` + `motion`) · mélodie `EXPRESSIVE` · souffle `STEADY` · voix `CONSISTENT` (1 cluster) |

- **24 kHz natifs** : le format 48 kHz exigé par l'issue n'est **pas** atteint nativement — un rééchantillonnage serait nécessaire, et il n'a pas été fait ici (même constat que pour CosyVoice3).
- **Ce qui est mesuré ici n'est pas le modèle de la shortlist** : le candidat de la shortlist est `Qwen3-TTS-12Hz-1.7B` **VoiceDesign / clonage** ; le client déjà présent sur `main` est la variante **CustomVoice** (9 voix premium préréglées, sans clonage). La mesure porte donc sur une voix **préréglée** (`serena`), pas sur un clone à 3 s : elle ne préjuge pas du VoiceDesign.
- **RTF comparable à la référence VoxCPM2** (#31909) : `CUDA_VISIBLE_DEVICES=1` forcé, donc RTX 3090 24 Go — la même carte que la mesure VoxCPM2. Le RTF de la mesure CosyVoice3 (#31924) reste **non comparable** (RTX 3080 Ti Laptop).
- **RTF = borne haute, pas mesure de la carte** : `flash-attn` est absent sur ce siège, l'inférence passe donc par le chemin PyTorch manuel. À titre de repère sur la **même** carte : VoxCPM2 (#31909) sort à RTF 1,5-1,7.
- **WER très contrasté entre les deux extraits** (50,75 % en narration contre 23,68 % en dialogue) : l'hypothèse la plus simple est la **densité phonétique** de l'extrait A, pas une panne du modèle — l'extrait A est un texte de guerre dense en noms propres et en homophones. Un WER plus large (whisper `large` au lieu de `tiny`) trancherait.
- Verdict prosodie : `gate = WARN` sur les deux extraits,axes `span` et `motion` (l'amplitude melodique et le mouvement entre notes), voix **consistante** sur les deux (1 seul cluster) — pas de dérive de voix, mais une prosodie jugée erratique par l'organe.
- Rendus et métriques : `G:\Mon Drive\MyIA\Projets\BibliothequesSonores\run-20261213-084400\A0-bakeoff\qwen3_tts_customvoice\`.
- Environnement (relevé firsthand) : Python 3.10.11 (venv dédié `_runtime/venv-qwen3tts`) · torch 2.14.1+cu126 · `qwen-tts` (Qwen3-TTS) · RTX 3090 24 Go, device 1 forcé · `faster-whisper-tiny` pour le WER · `verify_prosody.py` en interpréteur dédié.

## Sources citées

Toutes les URLs HuggingFace / GitHub sont vérifiées par le sub-agent. Données VRAM et params extraites des cards/model cards.

**Sources du rafraîchissement 2026-12-12** (lecture directe, hors classement secondaire) : [openbmb/VoxCPM2](https://huggingface.co/openbmb/VoxCPM2) · [OpenBMB/VoxCPM](https://github.com/OpenBMB/VoxCPM) (release 2026-04) · [inclusionAI/Ming-3.0-tts-0.5B](https://huggingface.co/inclusionAI/Ming-3.0-tts-0.5B) · [microsoft/VibeVoice-Realtime-0.5B](https://huggingface.co/microsoft/VibeVoice-Realtime-0.5B) · [BreezeBlue/Breeze-TTS-2](https://huggingface.co/BreezeBlue/Breeze-TTS-2) · [microsoft/VibeVoice](https://github.com/microsoft/VibeVoice) · [index-tts/index-tts](https://github.com/index-tts/index-tts) (IndexTTS-2.5) · [artificialanalysis.ai/text-to-speech/leaderboard](https://artificialanalysis.ai/text-to-speech/leaderboard/provider-voice) (classement, cité pour Breeze-TTS-2 et Magpie uniquement). Téléchargements et likes : API publique `huggingface.co/api/models` au 2026-12-12.
