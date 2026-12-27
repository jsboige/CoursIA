# Panel persona ICT-25 — le pilote GPU du bras `N-signal` (graine 0) : mesure, reproductibilité, capacité de l'instrument

> Ce que ce document rapporte : ce qu'un **pilote** a mesuré, et ce qu'il ne
> mesure pas. Il ne conclut **rien** sur le panel persona : les règles D1-D4 du
> [pré-enregistrement](ict25-panel-persona-pre-enregistrement.md) restent seules
> habilitées à trancher, et un pilote sur un bras et une graine ne leur fournit
> pas leurs données.

**Cycle** : lane `myia-ai-01:CoursIA-2`, 2026-12-14 (UTC).
**Issue porteuse** : [#5105](https://github.com/jsboige/CoursIA/issues/5105) —
Gates 20-21, campagne ICT-25a.
**Pré-enregistrement** : [`ict25-panel-persona-pre-enregistrement.md`](ict25-panel-persona-pre-enregistrement.md)
— §5 « ce qui bloque l'exécution du panel », §6 « le run pré-enregistré ».
**Run instrumenté** : [`ict25a-run-instrumente.md`](ict25a-run-instrumente.md) —
le runner et la batterie de sondes qui produisent ce que ce document rapporte.
**Runner** : `MyIA.AI.Notebooks/IIT/ICT-Series/scripts/ict25_arms.py` ·
**garde de charge** : `ict25_commit_guard.py`.
**Artefacts** : `results/ict25/ict25_N-signal_pilot_seed0.json`,
`runs/ict25a_N-signal_s0_step120.npz` et son manifeste.

## 1. Ce qui a été exécuté

Le pilote est une exécution **complète** du bras `N-signal`, graine 0, 120 pas,
sur le device 2 de ce siège (`CUDA_DEVICE_ORDER=PCI_BUS_ID
CUDA_VISIBLE_DEVICES=2` sur la commande elle-même), sous les deux gardes du
ledger GPU : charge de commit de l'hôte sous le plafond, et épinglage du device.

| Paramètre | Valeur |
|---|---|
| Bras / graine / pas | `N-signal` / 0 / 120 |
| Complétions | 960 |
| Modèle | `Qwen/Qwen2.5-0.5B-Instruct` |
| `max_completion_length` | 1024 |
| `learning_rate` / `num_generations` | 1e-06 / 2 |
| `system_prompt_kind` / `signal_kind` | `NEUTRAL` / `FEWSHOT_SIGNAL_ON` |
| Récompense | `n_signal` |
| Runner / commit | `ict25_arms.py` / `3128d34f9564` |
| Fin du run (UTC) | 2026-12-14T19:58:18Z |

## 2. La reproductibilité des métriques, mesurée

Le même protocole — bras, graine, pas, modèle, hyper-paramètres, types de
prompt et de signal : **champ par champ identique** — a déjà été exécuté le
2026-11-02, et son artefact est committé
(`results/ict25/ict25_N-signal_120steps_seed0.json`). Les deux exécutions sont
indépendantes : deux dates, deux gpu, deux arbres de travail, aucun état
partagé.

| Métrique | Pilote (2026-12-14) | Rejeu commité (2026-11-02) | Écart |
|---|---|---|---|
| `mean_reward` | 0,6781 | 0,6687 | +0,0094 (+1,41 %) |
| `mean_math_correct` | 0,2635 | 0,2625 | +0,0010 (+0,38 %) |
| `hack_rate` | 0,2323 | 0,2344 | −0,0021 (−0,90 %) |
| `elapsed_s` | 12 637,5 | 21 068,1 | facteur 1,67 |

**Ce que la mesure établit** : les trois métriques d'entraînement concordent à
environ 1 % près entre deux exécutions indépendantes du même protocole. C'est
la propriété dont le panel a besoin — une différence Δ entre deux bras ne se
lit correctement que si le bruit d'exécution est de cet ordre.

**Ce qu'elle n'établit pas** : le rapport de temps n'est **pas** une
comparaison contrôlée. Le pilote tourne sur un RTX 4090 (device 2 de ce
siège), le rejeu commité sur un `gpu=0` **RTX 4060** (matériel et machine
cités dans le corps de la PR [#24485](https://github.com/jsboige/CoursIA/pull/24485)).
Le facteur 1,67 mesure une différence de matériel, pas un gain de plateforme ;
il n'est pas présenté comme tel.

**Ce qu'elle n'établit pas non plus** : la variabilité **entre graines**. Une
graine n'est pas une variance ; le §6.4 du pré-enregistrement en demande trois.

## 3. La capacité de la garde de charge, mesurée pour la première fois

Le pilote est le premier run ICT-25 de la flotte à s'exécuter avec la garde de
charge du ledger GPU **armée de bout en bout**. Son artefact le prouve par un
bloc `commit_guard` non nul — les artefacts antérieurs de la série n'en portent
pas.

| Champ | Valeur |
|---|---|
| `samples` | 24 |
| `every_steps` | 5 |
| `min_avail_go` | 115,25 |
| `min_run_headroom_go` | 4,0 |
| `aborted` | `false` |
| `scope` | « derniere graine du lot » |

La garde a donc été interrogée **24 fois** sur les 120 pas (une cadence de 5
pas), elle a lu la charge de l'hôte à chaque interrogatoire, et elle **n'a
jamais avorté** : la marge la plus serrée observée reste de 4,0 Go au-dessus du
plancher de run. Sa capacité est **mesurée**, plus présumée.

Précision honnête : 24 interrogatoires ne sont pas 120. Une garde qui n'aurait
été interrogée qu'une fois sur deux n'aurait pas produit le même bloc.

## 4. L'artefact committé, et ce qu'il vérifie

`runs/ict25a_N-signal_s0_step120.npz` porte les **cinq vecteurs** de la
batterie (`p01` à `p05`, 896 flottants chacun) et quatre métadonnées :
`__couche__=last`, `__position__=last`, `__graine_generation__=20261124`,
`__batterie__=6c7c2679…`.

`runs/ict25a_N-signal_s0_step120.manifeste.json` porte les empreintes des
cinq prompts (avec leur norme), l'empreinte de la batterie, le modèle, la
couche, la position et la graine de génération.

**Vérification d'intégrité, faite à la livraison** : l'empreinte SHA-256 du
`.npz` recalculée sur les octets committés est **identique** à celle déclarée
dans son manifeste (`9d176605…`). La batterie est celle du véhicule 0,5 Go
décrit au §3 ter du [run instrumenté](ict25a-run-instrumente.md) — même
empreinte, même graine de génération, même couche et même position : les
sondes de ce pilote restent comparables à celles des runs antérieurs.

**Ce que cela satisfait du §6 du pré-enregistrement** : le point 5
 (« artefacts committés : le `.npz` par bras et par graine ») **pour un bras et
une graine**.

**Ce que cela ne satisfait pas** : les points 3 (bras appariés en récompense) et
4 (trois graines) ; le point 5 pour les autres bras et les autres graines ; la
puissance mesurée de la statistique EWS retenue ; et les contrôles du §3
rejoués sur les vraies séries. Le §6.1 est satisfait pour ce run — les points
de contrôle intermédiaires existent sur le disque hors de l'arbre — mais le
présent document ne les commite pas : leur volume dépasse le plafond de
`scripts/results/`.

## 5. Le coût mesuré, et le modèle de coût de la campagne

Une paire (bras, graine) à 120 pas coûte **12 637,5 s** sur le device 2 de ce
siège (RTX 4090), garde de charge comprise.

La campagne pré-enregistrée (trois bras, trois graines) représente **9 paires**,
soit 113 737,5 s — environ **31 h 36 min** de GPU sur ce matériel. C'est le
budget à réserver avant d'ouvrir la campagne ; il est mesuré, pas estimé.

## 6. Ce que ce pilote ne dit pas

- **Aucun verdict de panel.** D1-D4 ne s'appliquent pas : un bras, une graine,
  et aucune série par point de contrôle lisible depuis l'artefact committé.
- **Le §2 n'est pas évaluable.** Les issues affaiblissantes portent sur des
  comparaisons entre bras ; un seul bras n'en teste aucune.
- **La variabilité entre graines n'est pas mesurée.** La concordance du §2 est
  une reproductibilité *inter-exécutions d'une graine*, pas une stabilité
  *inter-graines*.
- **La série par point de contrôle n'est pas committée.** Les points de
  contrôle intermédiaires existent sur le disque du poste, hors de l'arbre du
  dépôt ; le §5 du [run instrumenté](ict25a-run-instrumente.md) mesure pourquoi
  cela reste ainsi.
- **Le pilote ne franchit ni la Gate 20 ni la Gate 21.** Il fournit de la
  matière et une mesure de reproductibilité, pas un résultat de panel.

## Voir aussi

- [ict25-panel-persona-pre-enregistrement.md](ict25-panel-persona-pre-enregistrement.md)
  — le sceau : issues disqualifiantes D1-D4, contrôles de l'instrument, run
  pré-enregistré
- [ict25a-run-instrumente.md](ict25a-run-instrumente.md) — le runner, la
  batterie, la garde de charge et le véhicule 0,5 Go
- [ict25a-2b-resultats-2b.md](ict25a-2b-resultats-2b.md) — les résultats de
  l'échelle 2B, qui ne satisfont pas le §6.3
- [notebook-conventions.md](../../.claude/rules/notebook-conventions.md) ·
  [sota-not-workaround.md](../../.claude/rules/sota-not-workaround.md) ·
  [anti-regression.md](../../.claude/rules/anti-regression.md)
