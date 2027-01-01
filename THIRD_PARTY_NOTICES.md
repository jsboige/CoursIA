# Mentions légales tierces — Third-Party Notices

> Inventaire des licences des **sous-modules**, **bibliothèques vendored**,
> **modèles GenAI** et **médias pédagogiques** inclus ou référencés dans ce
> dépôt. Le code du dépôt lui-même est sous licence **MIT**
> (cf. [`LICENSE`](LICENSE) — Copyright © 2022 Jean-Sylvain Boige).
>
> Cette notice couvre **trois familles** : (a) le code tiers directement inclus
> dans l'arbre du dépôt, (b) les **poids de modèles GenAI** consommés par les
> notebooks de la série `MyIA.AI.Notebooks/GenAI/`, et (c) les **médias
> pédagogiques** (illustrations, extraits) sous licence distincte du code.
> Les **datasets** sont suivis séparément dans
> [`docs/notebook-metadata/DATASET_REGISTRY.md`](docs/notebook-metadata/DATASET_REGISTRY.md).
>
> Source : issue #8055 (tranches 1 + 2 livrées ; tranche 3 = datasets #8055 tr.2
> intégrée dans `DATASET_REGISTRY.md`).

## 1. Code du dépôt

| Composant | Licence | Détenteur du copyright |
|-----------|---------|------------------------|
| CoursIA (ce dépôt) | **MIT** | © 2022 Jean-Sylvain Boige |
| Crate Rust `myia_pyphi` (`MyIA.AI.Notebooks/Config/rust/myia_pyphi/`) ⚠️ | **GPL-3.0-or-later** | portage de PyPhi 1.2.0, © 2014-2019 William GP Mayner |
| Fichiers C# `PyPhiBcl.cs` et `PyPhiActual.cs` (`MyIA.AI.Notebooks/IIT/ICT-Series/`) ⚠️ | **GPL-3.0-or-later** | portage de PyPhi 1.2.0, © 2014-2019 William GP Mayner |

Badge : `License: MIT`.

> **⚠️ `myia_pyphi`** réécrit en Rust le moteur de
> [PyPhi](https://github.com/wmayner/pyphi) 1.2.0, distribué sous GPL version 3 ou
> ultérieure. Œuvre dérivée, la crate garde cette licence, porte son texte
> (`LICENSE`) et reste séparée de `myia_nb`, qui est sous MIT. Aucun fichier de
> PyPhi n'est copié dans le dépôt.
>
> **⚠️ `PyPhiBcl.cs` et `PyPhiActual.cs`** (`MyIA.AI.Notebooks/IIT/ICT-Series/`)
> sont, pour la même raison, des **portages** de PyPhi 1.2.0 : ils en reprennent
> l'algorithme — moteur $\Phi$, MIP/CES, module `pyphi.actual` — sans le
> modifier, ils restent donc sous **GPL-3.0-or-later** et portent en tête un
> en-tête `SPDX-License-Identifier` qui l'énonce. Ils ne sont pas couverts par la
> licence MIT du dépôt ; les carnets C# de la série IIT les chargent par
> `#load` (`"PyPhiBcl.cs"` ou `"ICT-Series/PyPhiBcl.cs"` selon le carnet) ou
> embarquent le moteur en ligne (carnet `ICT-02-PhiTrajectories-CSharp.ipynb`,
> mention en attente dans
> [#35658](https://github.com/jsboige/CoursIA/issues/35658)).

## 2. Sous-modules git

Chaque sous-module est pinné à un commit précis (cf. `.gitmodules` +
`git submodule status`). La licence applicable est celle du dépôt amont au
commit pinné.

| Sous-module | Dépôt amont | Commit pinné | Licence (SPDX) | Copyright |
|-------------|-------------|--------------|----------------|-----------|
| forge-std | <https://github.com/foundry-rs/forge-std> | `b3bc8b154382` | **Apache-2.0** | Copyright Contributors to Forge Standard Library |
| openzeppelin-contracts | <https://github.com/OpenZeppelin/openzeppelin-contracts> | `5a3b28fc5` | **MIT** | © 2016-2026 Zeppelin Group Ltd |
| account-abstraction ⚠️ | <https://github.com/eth-infinitism/account-abstraction> | `1c6b669d0` | **GPL-3.0-only** | GNU GPL v3.0 |
| MetaGeneticSharp | <https://github.com/jsboige/MetaGeneticSharp> | `0433fad0c` | **MIT** | © 2020-2026 Jean-Sylvain Boige & contributors |
| Z3.Linq | <https://github.com/MyIntelligenceAgency/Z3.Linq> | `b68438c89` | **MIT** | © Bart De Smet, Ricardo Niepel, Jean-Sylvain Boige, Karel Frajtak, endjin |
| Automata | <https://github.com/MyIntelligenceAgency/Automata> | `cfbf436af` | **MIT** † | © Microsoft Corporation |
| Argumentum ⚠️ | <https://github.com/ArgumentumGames/Argumentum> | `c5fb8237c4` | **LGPL-3.0-only** (code) + **CC-BY-SA-4.0** (corpus éditorial ‡) | GNU LGPL v3.0 (code) · CC BY-SA 4.0 (corpus) |
| semantic-fleet | <https://github.com/MyIntelligenceAgency/semantic-fleet> | `0468481f5` (branche `stable-from-v0343`) | **MIT** | © 2023 MyIA |

> **⚠️ Copyleft (à vérifier avant publication open-courseware, epic #4208).**
> `account-abstraction` est sous **GPL-3.0-only** et le **code** d'`Argumentum`
> sous **LGPL-3.0-only** (son corpus éditorial est sous CC BY-SA 4.0, cf. ‡).
> Ces licences copyleft imposent des obligations de
> redistribution (notamment la GPL-3.0, virale sur la distribution). Si le
> projet publie ou distribue le code de ces sous-modules, une revue
> licence-compatibilité est requise. En usage interne / build-time / sous-module
> non distribué, les obligations sont allégées.
>
> **† Automata — licence effective = MIT.** Le fichier `LICENSE` commence par une
> ligne-titre `Automata.NET` qui fait que l'API GitHub classifie la licence comme
> `NOASSERTION`, mais le corps est **verbatim** le texte standard de la licence
> MIT (© Microsoft Corporation). Ne pas se fier au seul badge de l'API GitHub ici.
>
> **‡ Argumentum — double licence depuis le 2026-09-21.** `LICENSE-CONTENT.md`
> (commit amont `956384ac`) place le **corpus éditorial** — les textes des cartes
> et les ontologies OWL qu'il énumère — sous **CC BY-SA 4.0**, attribution
> « Argumentum » ; le code reste sous LGPL-3.0. Le commit pinné ci-dessus est
> postérieur à `956384ac`. Les dérivés du texte (datasets Phase 2 de
> FallacyDetection, cf. `data/NOTICE-SCENARII` et le champ `licence` du
> manifeste) sont donc sous CC BY-SA 4.0 — sans restriction supplémentaire
> possible (§ 3(b) de BY-SA 4.0).

## 3. Bibliothèques vendored (copiées dans l'arbre)

| Bibliothèque | Chemin | Licence | Copyright |
|--------------|--------|---------|-----------|
| difflogic (Petersen, NeurIPS 2022 — _Differentiable Logic Gate Networks_) | `MyIA.AI.Notebooks/ML/ApprentissageSymbolique/vendor/difflogic/` | **MIT** | © 2021-2023 Dr. Felix Petersen |
| Metagol (programmation logique inductive) | `MyIA.AI.Notebooks/ML/ApprentissageSymbolique/vendor/metagol/` | **BSD-3-Clause** | © 2016, Metagol authors |

> `foundry-lib/` (`MyIA.AI.Notebooks/SymbolicAI/SmartContracts/foundry-lib/`)
> est un **échafaudage propre** au projet (`foundry.toml` + `lib/`) qui consomme
> les trois sous-modules Solidity ci-dessus (forge-std, openzeppelin-contracts,
> account-abstraction) ; ce n'est pas une bibliothèque tierce à part entière.

## 3 bis. Dépendances crates.io des carnets Rust (non vendored)

Les carnets `*-Rust.ipynb` déclarent leurs dépendances par `:dep` en tête de
carnet (noyau `evcxr`). Elles sont **résolues à la compilation**, jamais copiées
dans le dépôt : aucune ligne de leur code source n'entre dans l'arbre. Les
licences ci-dessous sont celles du champ `license` de crates.io, lues à la date
de relevé ; le tableau ne recense que les crates sous copyleft — les crates
sous MIT ou Apache-2.0 ne sont pas listées ici — et les crates MIT portant une
**clause additionnelle** (le rider Franken, ci-dessous), que la règle du 29/11
oblige à lire en entier avant adoption.

| Crate | Version | Licence (SPDX) | Branche retenue | Carnet | Copyright |
|-------|---------|----------------|-----------------|--------|-----------|
| [pddl](https://crates.io/crates/pddl) | 0.5.0 | **EUPL-1.2 OR MPL-2.0** | MPL-2.0 (copyleft limité aux fichiers du crate) | `SymbolicAI/Planners/01-Foundation/Planners-02-PDDL-Basics-Rust.ipynb` | © Markus Mayer |
| [miniplan](https://crates.io/crates/miniplan) | 0.5.0 | **EUPL-1.2** | — | `SymbolicAI/Planners/01-Foundation/Planners-02-PDDL-Basics-Rust.ipynb` | © Markus Mayer |
| [horned-owl](https://crates.io/crates/horned-owl) | 5.0.0 (4.0.0 en transitif, via `rustdl`) | **LGPL-3.0** | LGPL-3.0 (copyleft de la bibliothèque ; obligation de reliaison) | `SymbolicAI/SemanticWeb/SW-13-Reasoners-Rust.ipynb` | © Phil Lord |
| [fnp-ndarray](https://crates.io/crates/fnp-ndarray) | 0.6.0 | **MIT + clause additionnelle (rider OpenAI/Anthropic)** | MIT + rider, recopiés ci-dessous | témoin d'exécution `scripts/notebook_tools/franken_witness/` (24/12) — pas encore dans un carnet | © 2026 Jeffrey Emmanuel |

> **Conditions d'usage** (décision du mainteneur du 29/11, #29310) : dépendance
> crates.io uniquement, **sans vendoring** ; une ligne dans cette table à
> l'introduction du crate dans un carnet ; aucune clause additionnelle connue
> sur `pddl` et `miniplan` au relevé du 2026-12-09. Dépendre d'une crate sous
> EUPL ne place pas le code du dépôt sous EUPL.
>
> **Cas `horned-owl` (LGPL-3.0)** — décision du mainteneur du 29/11 (réponse à
> Q230, [fil de #27135](https://github.com/jsboige/CoursIA/issues/27135)) :
> « quand une licence n'interdit pas un usage d'enseignement non commercial, on
> l'utilise avec une mention, au lieu de suspendre l'adoption ou de poser la
> question ». Conditions posées : « dépendance crates.io uniquement, sans
> recopier le code du crate (pas de vendoring), et une ligne dans
> `THIRD_PARTY_NOTICES.md` » ; l'obligation de reliaison « est tenue par
> construction, puisque le dépôt est public et se construit depuis les sources
> par `cargo` ». Dépendre d'une crate sous LGPL ne place pas le code du dépôt
> sous LGPL.
>
> Relevé du 2026-12-12 : licence lue sur le champ `license` de crates.io pour
> la version 5.0.0 (la plus récente non retirée au moment du relevé, `yanked` :
> `false`) ; la version déclarée par le carnet est `5` (`:dep horned-owl = {
> version = "5", default-features = false }`, `SW-13-Reasoners-Rust.ipynb`,
> première cellule de code, ligne 16 de la cellule), et Cargo fait coexister la
> 4.0.0, tirée par `rustdl`. Le crate ne publie pas de champ `authors` : la
> mention de droit ci-dessus est celle du compte de publication crates.io
> (`published_by` : Phil Lord, `phillord`), qui est aussi le propriétaire du
> dépôt `phillord/horned-owl`.
>
> **Cas `fnp-ndarray` (MIT + rider OpenAI/Anthropic)** — décision du mainteneur du
> 2026-12-21 (question Z27 « Rust : la licence des six projets « franken » exclut
> les agents de la flotte », réponse relevée sur son registre vivant le 21/12 à
> 17:29Z et relayée par le coordinateur `myia-ai-01:CoursIA` le 21/12, message
> RooSync `ai01-c0394-ans-z27-ai01c2`) : le rider **n'exclut pas les acteurs de la
> flotte**. Conditions posées : dépendance crates.io uniquement, **sans
> vendoring**, et le **texte complet de la licence et de sa clause accompagne
> toute redistribution** — il est recopié ci-dessous, sans modification.
>
> Le `LICENSE` embarqué dans la crate publiée `fnp-ndarray` 0.6.0 est
> byte-identique aux six `LICENSE` des dépôts Franken (sha256 `32a82e0a5754e72e51fae44b65a936c831c07376f21c90f5fb9e76897fcc3509`).
> crates.io **ne déclare aucune licence** sur cette crate (champ `license`
> vide) : c'est le `LICENSE` embarqué qui fait foi, pas crates.io.
> Décision de qualification et témoin d'exécution :
> [`docs/reference/rust-ecosystem-map.md`](docs/reference/rust-ecosystem-map.md)
> (« Tranche 3 — le témoin d'exécution »).
>
> Texte intégral (MIT + rider), tel qu'embarqué dans la crate :

```text
MIT License (with OpenAI/Anthropic Rider)

Copyright (c) 2026 Jeffrey Emanuel

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

ADDITIONAL RIDER / RESTRICTION (OpenAI / Anthropic):

This rider is part of the "conditions" of this License. In the event of any
conflict between this rider and any other portion of this License, this rider
controls.

"Restricted Parties" means OpenAI, L.L.C.; Anthropic, PBC; any of their
respective Affiliates; and any person or entity acting directly or indirectly
on behalf of, for the benefit of, or under the direction of any of the
foregoing (including any officer, director, employee, contractor, agent,
consultant, service provider, or representative).

Notwithstanding any other provision of this License, no rights are granted to
any Restricted Party. Any purported license, sublicense, assignment, transfer,
or other permission to any Restricted Party is null and void absent the
express prior written permission of Jeffrey Emanuel.

You may not provide, disclose, distribute, sublicense, sell, lease, lend,
host, make available, or otherwise permit access to the Software or any
derivative work of the Software (as defined in applicable copyright law)
(collectively, "Derivative Works") to or for any Restricted Party.

For purposes of this rider, "use" includes, without limitation: copying,
modifying, merging, publishing, distributing, sublicensing, selling,
transferring, making available, hosting, deploying, executing, benchmarking,
testing, analyzing, indexing, or incorporating the Software or any Derivative
Works into any dataset, training corpus, evaluation harness, or pipeline for
machine learning or other automated systems.

This rider applies to the Software and all Derivative Works. As a condition of
use, you agree that this rider is a precondition to exercising any rights
under this License, and you agree that any distribution of the Software or any
Derivative Works must include this rider provision unmodified.

Any breach of this rider automatically and immediately terminates the
permissions granted by this License. Upon termination, you must immediately
cease all use and distribution of the Software and any Derivative Works and
destroy all copies under your control.

You agree that a breach of this rider would cause irreparable harm and that
Jeffrey Emanuel may seek injunctive or other equitable relief to enforce this
rider, in addition to any other remedies available at law. To the maximum
extent permitted by applicable law, the prevailing party in any action to
enforce this rider shall be entitled to recover reasonable attorneys' fees and
costs.

For purposes of this rider, "Affiliate" means any entity that directly or
indirectly controls, is controlled by, or is under common control with the
specified party. "Control" means ownership of more than 50% of the voting
securities or other ownership interest, or the power to direct management or
policies by contract or otherwise.

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## 4. Dépendances Lake (Lean)

Les projets Lean déclarent leurs dépendances dans `lakefile.lean` / `lake-manifest.json`.
Elles sont **résolues au build** (téléchargées par Lake dans `.lake/packages/`), non
copiées dans le dépôt. Principale dépendance tierce notable :

| Dépendance | Source | Commit pinné | Licence |
|------------|--------|--------------|---------|
| Mathlib 4 | <https://github.com/leanprover-community/mathlib4> | cf. `lake-manifest.json` par projet | Apache-2.0 |
| SocialChoiceLean (Dominik Peters) | <https://github.com/DominikPeters/SocialChoiceLean> | `355075e3` | _à confirmer_ |

> `social_choice_lean_peters/` est une **visite guidée locale** (propre au dépôt)
> qui importe la bibliothèque Lake de Peters comme dépendance — ce n'est pas une
> copie vendored de son code.

## 5. Modèles GenAI (poids et licences)

Les notebooks `MyIA.AI.Notebooks/GenAI/` (**Image / Audio / Video / Texte**)
invoquent des modèles tiers par **API propriétaire** (OpenAI, Stability Cloud)
ou par **chargement local** des poids (HuggingFace, GitHub releases). Chaque
modèle est livré avec sa propre licence — souvent distincte de la licence MIT
du code de ce dépôt. Les poids **ne sont pas** commités dans l'arbre (téléchargés
à l'exécution) mais leur consommation reste régie par la licence amont.

### 5.1 Modèles Image (génération, édition, restauration)

| Modèle | Fournisseur | Source | Licence (SPDX / label amont) | Conditions clés |
|--------|-------------|--------|------------------------------|-----------------|
| **DALL-E 3** | OpenAI | API only | _Proprietary API_ | Pas de poids publiés ; usage via OpenAI API sous usage policies |
| **gpt-image-1** | OpenAI | API only | _Proprietary API_ | Idem DALL-E 3 ; remplace DALL-E 3 par défaut en 2025 |
| **GPT-5 / GPT-4o / GPT-4o-mini** (multimodal) | OpenAI | API only | _Proprietary API_ | Usage multimodal image via OpenAI API |
| **Sora / Sora 2** | OpenAI | API only | _Proprietary API_ | Génération vidéo via OpenAI API |
| **SDXL-Lightning-4step** | ByteDance | HF `ByteDance/SDXL-Lightning` | **OpenRAIL++-M** (`openrail++`) | Source-available ; restrictions d'usage RAIL (use-based) |
| **SD XL Turbo** | Stability AI | HF `stabilityai/sdxl-turbo` | **SAI Non-Commercial Community License** | ⚠️ NC par défaut ; commercial = membership Stability AI |
| **Stable Diffusion 3.5 Large** | Stability AI | HF `stabilityai/stable-diffusion-3-5-large` | **Stability AI Community License** | ⚠️ Gratuit pour entités < $1M revenu annuel ; au-delà = Enterprise License. Gated |
| **Qwen-Image-Edit** (Phase 29, fp8 e4m3fn) | Alibaba (Qwen) | HF `Qwen/Qwen-Image-Edit` | **Apache-2.0** | Permissif ; commercial OK avec attribution + patent grant |
| **Qwen-Image-Edit 2509** | Alibaba (Qwen) | HF `Qwen/Qwen-Image-Edit-2509` | **Apache-2.0** | Idem ; **bloquant VRAM 24 GB FP16** (cf. `cost:` frontmatter) |
| **FLUX.1-schnell** | Black Forest Labs | HF `black-forest-labs/FLUX.1-schnell` | **Apache-2.0** | Permissif ; gated (login requis) |
| **FLUX.1-dev** | Black Forest Labs | HF `black-forest-labs/FLUX.1-dev` | **FLUX.1 [dev] Non-Commercial License** | ⚠️ NC sur les poids ; **outputs commercial OK** par licence. Gated |
| **Lumina-Next-SFT** (Lumina-Image 2.0) | Alpha-VLLM (Shanghai AI Lab) | HF `Alpha-VLLM/Lumina-Next-SFT` | **Apache-2.0** | Permissif |
| **Z-Image / Z-Image-Turbo** | Alibaba (Tongyi Lab) | HF `alibaba-pai/Z-Image` | _à confirmer_ | Page HF gated au moment de l'inventaire ; convention Tongyi = Apache-2.0 probable mais non vérifié firsthand |
| **SD Forge** (Stable Diffusion WebUI Forge) | lllyasviel | Local install (ComfyUI-adjacent) | **Apache-2.0** (Forge wrapper) + licence du checkpoint SD chargé | Wrapper permissif ; la licence effective dépend du checkpoint (sdxl-base, SDXL-Lightning, etc.) |
| **Real-ESRGAN** | Xintao Wang (Tencent ARC Lab) | GitHub `xinntao/Real-ESRGAN` | **BSD-3-Clause** | Permissif ; upscaling restauration |

### 5.2 Modèles Video (génération, animation, interpolation)

| Modèle | Fournisseur | Source | Licence (SPDX / label amont) | Conditions clés |
|--------|-------------|--------|------------------------------|-----------------|
| **HunyuanVideo 1.5** | Tencent | HF `tencent/HunyuanVideo` | **Tencent Hunyuan Community License** | Custom ; gated ; termes commerciaux complets dans `LICENSE` amont |
| **LTX-Video / LTX-2** | Lightricks | HF `Lightricks/LTX-Video` | **LTX-Video Open Weights License** (custom) | Custom non-standard SPDX ; fichier `LTX-Video-Open-Weights-License-0.X.txt` |
| **Wan 2.1 / 2.2** (T2V-A14B) | Alibaba (Wan-AI) | HF `Wan-AI/Wan2.2-T2V-A14B` | **Apache-2.0** | Permissif ; "freedom to use your generated contents" granted |
| **Stable Video Diffusion 1.1** (SVD) | Stability AI | HF `stabilityai/stable-video-diffusion-img2vid-xt-1-1` | **Stability AI Community License** | ⚠️ < $1M revenu annuel gratuit ; au-delà = Enterprise License. Gated |
| **AnimateDiff** | Yuwei Guo / CUHK + Tencent | HF `guoyww/animatediff` | **Apache-2.0** | Code + motion modules permissifs |

### 5.3 Modèles Audio (TTS, music, separation)

| Modèle | Fournisseur | Source | Licence (SPDX / label amont) | Conditions clés |
|--------|-------------|--------|------------------------------|-----------------|
| **Kokoro TTS** (Kokoro-82M) | hexgrad (+ Silero) | HF `hexgrad/Kokoro-82M` | **Apache-2.0** | Permissif ; ⚠️ _le notebook `Audio-01-5-TTS-Local-ONNX-Python.ipynb` indique « MIT » — c'est une **hallucination à corriger** (vérifié firsthand via model card HF : Apache-2.0)_ |
| **Chatterbox Turbo / Chatterbox TTS** | Resemble AI | HF `resemble-ai/chatterbox` | _à confirmer_ | Page HF gated (401) au moment de l'inventaire ; pas de SPDX firsthand |
| **Qwen3-TTS** (0.6B / 1.7B Base & CustomVoice) | Alibaba (Qwen) | HF `Qwen/Qwen3-TTS-12Hz-1.7B-Base` | **Apache-2.0** | Permissif |
| **Coqui XTTS v2** | Coqui AI (archivé 2024) | HF `coqui/XTTS-v2` | **CPML — Coqui Public Model License** (custom) | ⚠️ Coqui AI shut down 2024 ; **CPML reste applicable** sur les poids redistribués. Custom non-standard SPDX. Gated |
| **FishAudio S2-Pro** | Fish Audio | HF `fishaudio/s2-pro` | **Fish Audio Research License** (custom) | ⚠️ Research / non-commercial gratuit ; commercial = licence séparée via business@fish.audio |
| **Dia TTS** (Dia-1.6B) | Nari Labs | HF `nari-labs/Dia-1.6B` | **Apache-2.0** | Permissif |
| **MusicGen** (Large/Medium/Melody/Small) | Meta (AudioCraft) | HF `facebook/musicgen-large` | **CC-BY-NC-4.0 (weights)** + MIT (code) | ⚠️ **Poids NC** — usage commercial interdit ; code seul = MIT |
| **SongGeneration 2 / LeVo** (v2-large) | Tencent AI Lab | HF `tencent/SongGeneration` | _à confirmer_ | HF gated (401) ; arXiv 2506.07520 = CC-BY 4.0 sur le **papier**, pas sur les poids |
| **ACE-Step v1.5** (3.5B) | ACE Studio / Huawei | GitHub `ace-step/ACE-Step-1.5` | **MIT** | Permissif |
| **SkyTNT MIDI** (Skywork) | Skywork (Kunlun Inc.) | HF `Skywork/SkyTNT-01-Midi` | _à confirmer_ | HF gated (401) au moment de l'inventaire |
| **TADA 3B ML** | _non localisé_ | _HF introuvable_ | _à confirmer_ | Pas de model card primaire localisé ; possiblement confusion avec Microsoft TADA 3D |
| **Demucs / htdemucs_ft** | Meta (Facebook Research) | GitHub `facebookresearch/demucs` | **MIT** | Permissif ; séparation de sources audio |
| **Whisper** (large-v3, medium, base, small, tiny) | OpenAI | HF `openai/whisper-large-v3` | **Apache-2.0** | ⚠️ Note : API OpenAI Whisper = payante ; **poids open-source = Apache-2.0** |
| **faster-whisper** (CTranslate2 conversion) | SYSTRAN (Guillaume Klein) | HF `SYSTRAN/faster-whisper-large-v3` | **MIT** | Permissif (code de conversion) ; les poids sous-jacents Whisper restent Apache-2.0 |

### 5.4 Synthèse — licences à restriction commerciale ⚠️

Décision du mainteneur du 29/11 (#29310, réponse à Q230) : **quand une licence
n'interdit pas un usage d'enseignement non commercial, on l'utilise ou on le
publie**, avec la mention « produit à fin d'enseignement, sans usage commercial ».
**Une interdiction écrite reste une interdiction** : exclusion de territoire,
interdiction de redistribuer, dépôt sans licence (aucune permission par défaut).

Le tableau a été réécrit le 29/11 : chaque licence est **lue à la source** (fichier de
licence du dépôt amont ou page du modèle), et chaque restriction est **citée mot pour
mot**. La colonne « Statut pour notre usage » porte la décision appliquée à un dépôt
d'enseignement qui publie en open courseware, sans but lucratif. Les copies archivées
des licences lues sont dans le gisement partagé
`G:/Mon Drive/MyIA/IA/Bibliographie IA/Légal/` (chemins complets dans le corps de la PR
de cette livraison).

| Modèle | Licence lue à la source | Restriction écrite (citée) | Statut pour notre usage d'enseignement non commercial |
|--------|-------------------------|---------------------------|--------------------------------------------------------|
| **SD XL Turbo** | Stability AI Community License (accord du 5/07/2024), dépôt `stabilityai/sdxl-turbo` | « Stability AI grants You a non-exclusive, worldwide, non-transferable, non-sublicensable, revocable and royalty-free limited license … for any Research or Non-Commercial Purpose » ; l'usage commercial exige une inscription, et toute licence cesse au-delà de « USD $1,000,000 in annual revenue » | **Autorisé avec mention** — redistribution : copie de l'accord, fichier « Notice », mention « Powered by Stability AI » |
| **SD 3.5 Large** | Stability AI Community License (5/07/2024), dépôt `stabilityai/stable-diffusion-3.5-large` | mêmes clauses que ci-dessus | **Autorisé avec mention** — mêmes obligations d'attribution |
| **SVD 1.1** | Stability AI Community License (5/07/2024), dépôt `stabilityai/stable-video-diffusion-img2vid-xt-1-1` | mêmes clauses que ci-dessus | **Autorisé avec mention** — mêmes obligations d'attribution |
| **FLUX.1-dev** | FLUX.1 [dev] Non-Commercial License v1.1.1, dépôt `black-forest-labs/FLUX.1-dev` | « You may only access, use, Distribute, or create Derivatives of the FLUX.1 [dev] Model or Derivatives for Non-Commercial Purposes. » ; la définition exclut les usages « directly or indirectly connected to any commercial activities, business operations, or employment responsibilities » ; les « Outputs » restent utilisables « for any purpose (including for commercial purposes) » | **Autorisé avec mention** — pas d'exclusion de territoire ; redistribution : copie de la licence et « Attribution Notice » BFL |
| **MusicGen** | poids **CC-BY-NC-4.0**, code MIT — carte `facebook/musicgen-large` (« model weights are released under CC-BY-NC 4.0 ») | « NonCommercial means not primarily intended for or directed towards commercial advantage or monetary compensation » | **Autorisé avec mention** — attribution Creative Commons (crédit, licence, lien) exigée |
| **Coqui XTTS v2** | Coqui Public Model License 1.0.0, dépôt `coqui/XTTS-v2` | « This license allows only non-commercial use of a machine learning model and its outputs. » ; « Use for revenue-generating activity, including projects directly funded by government grants, is not a non-commercial purpose. » ; ni sous-licence ni transfert | **Autorisé avec mention** — toute copie transmise doit inclure les conditions ou leur URL (`https://coqui.ai/cpml.txt`) |
| **FishAudio S2-Pro** | Fish Audio Research License (7/03/2026), dépôt `fishaudio/s2-pro` | concession mondiale et gratuite « for any Research or Non-Commercial Purpose » ; distribution encadrée : copie de l'accord, fichier « Notice » et mention « Built with Fish Audio » | **Autorisé avec mention** — aligné sur `docs/genai/audio-fish-decision.md`, qui juge le modèle compatible |
| **HunyuanVideo 1.5** | Tencent Hunyuan Community License (21/11/2025), dépôt `tencent/HunyuanVideo-1.5` | « THIS LICENSE AGREEMENT DOES NOT APPLY IN THE EUROPEAN UNION, UNITED KINGDOM AND SOUTH KOREA » ; « You must not use, reproduce, modify, distribute, or display the Tencent Hunyuan Works, Output or results of the Tencent Hunyuan Works outside the Territory. » | **Exclu** — exclusion de territoire écrite ; l'accord de `tencent/HunyuanVideo` (3/12/2024) porte la même clause |
| **LTX-Video** | LTXV Open Weights License 0.X (15/04/2025), dépôt `Lightricks/LTX-Video` | concession « for any purpose, subject to the restrictions set forth in Attachment A » ; les entités dont le chiffre d'affaires annuel atteint « $10,000,000 » doivent prendre une licence commerciale | **Autorisé avec mention** — redistribution : copie de l'accord et restrictions d'usage à reprendre |
| **SongGeneration 2 / LeVo** | **licence non lue** — le dépôt `tencent/SongGeneration` n'est pas accessible sans authentification (HTTP 401) | aucune permission établie : le texte de la licence n'a pas pu être lu à la source | **Exclu** — à reprendre quand le dépôt s'ouvre ; aucun poids de ce modèle avant lecture de sa licence |
| **Chatterbox Turbo** | MIT — carte `ResembleAI/chatterbox` (`license: mit`) et GitHub `resemble-ai/chatterbox` (« Copyright (c) 2025 Resemble AI ») ; le dépôt `resemble-ai/chatterbox` cité ici n'est pas accessible (HTTP 401) | aucune restriction commerciale | **Aucune restriction commerciale** |
| **Z-Image** | Apache-2.0 — carte `Tongyi-MAI/Z-Image` (`license: apache-2.0`) et GitHub `Tongyi-MAI/Z-Image` ; le dépôt `alibaba-pai/Z-Image` cité ici n'est pas accessible (HTTP 401) | aucune restriction commerciale | **Aucune restriction commerciale** — source corrigée |
| **SkyTNT MIDI** | Apache-2.0 — carte `skytnt/midi-model` : en-tête `license: apache-2.0`, champ « Developed by » : SkyTNT ; le dépôt `Skywork/SkyTNT-01-Midi` cité ici n'est pas accessible (HTTP 401) | aucune restriction commerciale | **Aucune restriction commerciale** — l'attribution « Skywork (Kunlun Inc.) » du tableau n'est pas confirmée par la source publique |
| **TADA 3B ML** | Llama 3.2 Community License (25/09/2024), dépôt `HumeAI/tada-3b-ml` (carte `license: llama3.2`) | concession « non-exclusive, worldwide, non-transferable and royalty-free » ; au-delà de « 700 million monthly active users », il faut demander une licence à Meta ; attribution « Built with Llama » | **Aucune restriction commerciale** — le modèle de base Llama 3.2 doit être accepté au préalable auprès de Meta ; source identifiée (`HumeAI/tada-3b-ml`, TTS Hume AI bâti sur Llama 3.2), le tableau la donnait introuvable |

### 5.5 Méthodologie de vérification

- **Vérification firsthand via WebFetch** des model cards HuggingFace et des
  pages OpenAI docs, menée le 2026-07-23 par `myia-po-2025:CoursIA-2`.
- **Cross-check via sub-agent haiku async** (`Agent(model: "haiku")`,
  `run_in_background: true`) : 28 modèles scannés, 24 vérifiés firsthand
  (24/28 = 86%), 4 gated ou introuvables au moment de l'inventaire
  (Z-Image, Chatterbox Turbo, SongGeneration 2 / LeVo, SkyTNT MIDI, TADA 3B ML).
- **Anti-hallucination** : une erreur factuelle a été détectée et corrigée
  dans le notebook `Audio-01-5-TTS-Local-ONNX-Python.ipynb` qui prétendait "MIT" pour
  Kokoro TTS — la model card HF officielle indique **Apache-2.0**.
  Cette erreur sera corrigée dans une PR séparée (sub-grain notebook).

## 6. Médias pédagogiques / extraits

Les notebooks de la série `MyIA.AI.Notebooks/GenAI/` produisent ou référencent
des **médias** (images générées, samples audio, clips vidéo, illustrations
tirées d'ouvrages). Ces médias sont l'objet d'une **double licence** :

- **Média généré par un modèle** : la licence du média suit la licence du
  modèle qui l'a produit (cf. §5). Les **outputs** sont en général libres
  d'usage (même pour les modèles NC sur les poids, ex. FLUX.1-dev), mais
  cela dépend du modèle — vérifier §5.4.
- **Média emprunté / extrait** : illustrations, captures d'écran d'ouvrages
  publiés, photos sous licence tierce. Chacun de ces médias **DOIT** être
  tracé dans une `DATASET_CARD.md` locale (chemin du notebook) avec URL
  source, licence amont, attribution, et éventuelles restrictions.

Les datasets (texte, image, audio) qui alimentent les notebooks sont suivis
séparément dans
[`docs/notebook-metadata/DATASET_REGISTRY.md`](docs/notebook-metadata/DATASET_REGISTRY.md)
(cf. `DATASET_CARD` schema, c.795 pilote).

## 7. Distinction code vs contenu pédagogique

La licence **MIT** couvre le **code** de ce dépôt. Les **supports pédagogiques**
(narration, exercices, choix didactiques, prose markdown dans les cellules)
sont l'œuvre de l'auteur et leur réutilisation est régie par la même licence
MIT, sauf mention contraire explicite dans le répertoire concerné (ex.
médias/extraits tiers — cf. § 6 ; modèles GenAI tiers — cf. § 5).

---

## 8. Inspirations algorithmiques (adaptation non-vendor)

Cette section consigne les **sources d'inspiration algorithmique** pour du
code natif au dépôt : aucune copie, mais la paternité conceptuelle est
due et la licence de la source est rappelée.

| Inspiration | Source amont | Commit / version | Licence | Notes |
|-------------|--------------|------------------|---------|-------|
| `scripts/ci/guard_gauntlet.py` (pilote HELD/ESCAPED) | [jsboige/gauntlet](https://github.com/jsboige/gauntlet) (fork personnel de `endjin/gauntlet`) | blob `5c7b610d69d7fb9e9172792f661baa9f610b587b` (source pin `4341052ee3ffc7c728ae31ecbc25b987e0906de9`) | **MIT** (projet amont Loop MMT) | Adaptation **non-vendor** : argv explicite sans `shell=True`, token `{path}` substitué via `shlex.quote` (single-arg injection), `cwd=` figé au sandbox, env minimal documenté, `timeout` dédié au verdict (pas de `TimeoutExpired` brut). Le contrat HELD/ESCAPED est conservé. Issue pilote : #15067. |

> La distinction « vendor vs inspiration » est documentée dans le body du
> runner (`scripts/ci/guard_gauntlet.py` § « Pourquoi ne pas vendor upstream »).

---

**Statut** : **tranches 1 + 2 de #8055 livrées** (THIRD_PARTY_NOTICES central —
sous-modules + vendored + modèles GenAI + médias pédagogiques). La tranche
suivante (datasets) est traitée dans
[`docs/notebook-metadata/DATASET_REGISTRY.md`](docs/notebook-metadata/DATASET_REGISTRY.md)
pilote V0 (c.795, PR #8083 MERGED 2026-07-23T00:13:43Z).

Mettre à jour cette notice si un sous-module est ajouté/supprimé/mis à jour
(cf. `git submodule status`), si un nouveau modèle GenAI est intégré à un
notebook, ou si un média tiers est emprunté à un ouvrage publié.
