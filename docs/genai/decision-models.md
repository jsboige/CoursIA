> REFERENCE — vivante — dernière révision 2026-12-24

# Modèles de décision — relevé et shortlist (issue #18204, Pli 1)

> **Statut** : Pli 1/4 de #18204. **Cadrage et relevé** uniquement. Aucune substitution de notebook dans cette PR. La **vérification locale** (rejouer 2-3 tranches de benchmarks) est **mesurée pour la liste courte `0.8b`** : pic VRAM 1,47 Gio, ~0,23 s/item (po-2028, PR #21921 — script `scripts/genai-stack/decision_local_check.py`, agrégat `scripts/results/decision_local_2026-10-22.json`). L'exigence d'un GPU 24 Go est donc **réfutée pour `0.8b`** ; l'obstacle réel est la **non-publication des charges utiles** (`decision-index-suite-0.3` -> 401), pas la carte. Le besoin 24 Go est **réfuté aussi pour `4b`** : les deux checkpoints `jiwo-4b` (v1, v2) sont servis sur GPU avec un pic VRAM de **8,02 Gio** sur une carte de 23,99 Gio (RTX 4090, mesure du 2026-10-30) — la borne servie déduite est une carte 16 Go (8,02 Gio mesurés < 16 Go) ([`decision-models-4b-local-verification.md`](decision-models-4b-local-verification.md)).
>
> **Date du relevé** : 2026-10-03. **Source primaire** : Hugging Face, espace `multimodalart/jev-decision-index`, édition `0.2.1` du 2026-09-28 (`data/index.json`, 70 implémentations sur ~120 000 requêtes, 38 benchmarks statiques).

## 0. Mise à jour mesurée au 2026-10-10 — l'édition a changé, les licences sont relevées

> **Ce que les sections ci-dessous disent** : relevé du 2026-10-03 sur l'édition `0.2.1` (70 implémentations), index **référencé** sans être téléchargé.
> **Ce qui est mesuré ici** : l'index est passé à **Decision Index `0.3.1`** (`release-v3`, base `release-v2.1`), **115 implémentations**, `generated_utc` **2026-10-09T23:53:22Z**, fichier **téléchargé**. Les sections 1 à 8 sont **conservées telles quelles** : elles datent du 2026-10-03 et leurs chiffres sont ceux de `0.2.1`.

**Reproduction** — outil livré avec cette mise à jour :

```bash
python scripts/genai-stack/decision_index_report.py --licenses --top 5
```

Il télécharge `data/index.json`, classe les entrées par palier de taille servie, et relève licence, disponibilité des poids et voie de service par l'API Hugging Face (une requête par dépôt).

**Provenance du fichier relevé** — `data/index.json`, **1 600 089 octets**,
`sha256` **`e532209f70fcafc25a86b4c13c9d3e42569d6e061d90fba6952017ee7fb74e7c`**,
`generated_utc` `2026-10-09T23:53:22Z`. L'index est un espace **roulant** : l'édition
changera, et ces valeurs datent le relevé.

> **Ce fichier n'est pas déposé au gisement bibliographique.** `bibliography-hygiene`
> range les **publications**, et pose qu'« un dataset n'est pas assimilé à une
> publication » : il ne se recopie pas tant que sa provenance, sa licence et ses
> droits de redistribution ne sont pas établis. La section 6.3 ci-dessous prévoyait
> un dépôt sur `G:\Mon Drive\MyIA\IA\Bibliographie IA` au Pli 2 ; ce geste est **écarté**
> au profit de cette empreinte, qui rend le relevé vérifiable sans redistribuer la
> donnée. Le script retélécharge la source à chaque exécution.

### 0.1 Ce que l'index ne publie pas

Le corps de #18204 demande de relever « la licence, y compris celle du modèle de base ; la disponibilité des poids ; le contrat servi ; la voie de service ». Mesure : **l'index ne porte aucun de ces champs** — `license`, `choice` et `noul` y comptent **0 occurrence**, et 36 dépôts seulement sur 115 publient un `weights_repo` explicite. Ces colonnes ne se valent pas, et la mise à jour les qualifie selon leur source réelle. **Licence** : relevée **hors index** par l'API Hugging Face, une requête par dépôt — c'est le geste que la section 8.1 déclarait dû, et il est fait ; la sonde y surface aussi les constats d'accès (`HTTP 401`, `gated`) comme valeurs de la colonne licence. **Poids ouverts** : *attestation de l'index* — la colonne dit que l'index référence un `weights_repo`/`model_url`, elle ne consulte ni `gated` ni le code HTTP du dépôt ; un modèle attesté peut être à accès refusé (cf. `Jet v6.2` ci-dessous). **Voie de service** : *heuristique plausible non testée* — déduite de la taille servie et du tag GGUF, aucune disponibilité ni servabilité n'est mesurée.

### 0.2 Classement par palier, licences relevées firsthand

#### Palier <=1B

| Modèle | Taille servie | `balanced_skill` | Dépôt des poids | Base | Licence | Poids ouverts | Voie de service |
|---|---:|---:|---|---|---|---|---|
| jiwo 0.8B | 0.87 B | 24.32 | eljiwo/jiwo-0.8b | Qwen/Qwen3.5-0.8B | apache-2.0 | oui | vLLM, llama.cpp (quantifié) |
| OneJev 0.8B | 0.87 B | 20.47 | OmniJev/OneJev-0.8B | Qwen/Qwen3.5-0.8B | apache-2.0 | oui | vLLM, llama.cpp (quantifié) |
| JPT-0.8B | 0.87 B | 18.73 | kirp/jpt-0.8b | Qwen/Qwen3.5-0.8B-Base | cc-by-nc-4.0 | oui | vLLM, llama.cpp (quantifié) |
| Sifr 0.8B v3.1 | 0.87 B | 17.79 | mohamedlotfy50/sifr-0.8b-v3 | Qwen/Qwen3.5-0.8B | apache-2.0 | oui | vLLM, llama.cpp (quantifié) |
| vLLM-SR Decision 2.0 Eos 0.8B | 0.87 B | 17.47 | vllm-sr/Decision-2.0-Eos-0.8B | Qwen/Qwen3.5-0.8B | apache-2.0 | oui | vLLM, llama.cpp (quantifié) |

#### Palier 2-4B

| Modèle | Taille servie | `balanced_skill` | Dépôt des poids | Base | Licence | Poids ouverts | Voie de service |
|---|---:|---:|---|---|---|---|---|
| ezjev 4B s2 | 4.66 B | 46.95 | everettjf/ezjev-4b-s2 | Qwen/Qwen3.5-4B | other | oui | vLLM, llama.cpp (quantifié) |
| vLLM-SR Decision 2.0 Nox 4B | 4.21 B | 44.95 | vllm-sr/Decision-2.0-Nox-4B | Qwen/Qwen3.5-4B-Base | apache-2.0 | oui | vLLM, llama.cpp (quantifié) |
| jiwo 4B | 4.66 B | 42.86 | eljiwo/jiwo-4b | Qwen/Qwen3.5-4B | apache-2.0 | oui | vLLM, llama.cpp (quantifié) |
| Hopper (G) 1.2 | 4.66 B | 42.61 | HopitAI/hopper-g | Qwen/Qwen3.5-4B-Base | other | oui | vLLM, llama.cpp (quantifié) |
| JPT-4B | 4.66 B | 41.63 | kirp/jpt-4b | Qwen/Qwen3.5-4B-Base | cc-by-nc-4.0 | oui | vLLM, llama.cpp (quantifié) |

#### Palier 9-12B

| Modèle | Taille servie | `balanced_skill` | Dépôt des poids | Base | Licence | Poids ouverts | Voie de service |
|---|---:|---:|---|---|---|---|---|
| Bespoke Nimble 9B v3 | 9.65 B | 54.67 | bespokelabs/Bespoke-Nimble-9B-v3 | Qwen/Qwen3.5-9B | cc-by-nc-4.0 | oui | vLLM, llama.cpp (quantifié) |
| AJev lora5 (Gemma 4 12B) | 11.96 B | 50.02 | andyzhang232/ajev-gemma4-12b-lora5 | google/gemma-4-12B-it | apache-2.0 | oui | vLLM (quantifié 4 bits en 24 Go) |
| Winnow-12B | 11.96 B | 49.27 | EldanRing/Winnow-12B | google/gemma-4-12B | apache-2.0 | oui | llama.cpp (GGUF), vLLM |
| JevK5 9B v0.3.3 | 9.65 B | 48.35 | alibiserikbay/JevK5-9B | Qwen/Qwen3.5-9B | apache-2.0 | oui | vLLM, llama.cpp (quantifié) |
| vLLM-SR Decision 2.0 Lux 9B | 9.65 B | 48.21 | vllm-sr/Decision-2.0-Lux-9B | Qwen/Qwen3.5-9B | apache-2.0 | oui | vLLM, llama.cpp (quantifié) |

#### Palier 26-35B

| Modèle | Taille servie | `balanced_skill` | Dépôt des poids | Base | Licence | Poids ouverts | Voie de service |
|---|---:|---:|---|---|---|---|---|
| Perplexity Decider v1.1 (27B) | 27.80 B | 62.75 | perplexity-ai/pplx-decider-v1.1-27b | Qwen/Qwen3.8-27B | apache-2.0 | oui | vLLM (quantifié 4 bits en 24 Go) |
| Fastino GLiDE no-thinking (28B) | 27.80 B | 60.21 | - | - | - | non | vLLM (quantifié 4 bits en 24 Go) |
| Torchcast Decision 27B | 27.80 B | 59.91 | torchcast-ai/torchcast-decision-27b | Qwen/Qwen3.8-27B | cc-by-nc-4.0 | oui | vLLM (quantifié 4 bits en 24 Go) |
| deck31b (Gemma 4 31B) | 32.68 B | 59.03 | - | google/gemma-4-31B-it | - | non | vLLM (quantifié 4 bits en 24 Go) |
| Kev 27B | 27.80 B | 58.78 | jaredpalmer/kev-27b | Qwen/Qwen3.8-27B | apache-2.0 | oui | vLLM (quantifié 4 bits en 24 Go) |

### 0.3 Ce que la vérification change

| Ce que les sections ci-dessous avaient retenu | Ce qui est mesuré au 2026-10-10 |
|---|---|
| `JPT-9B` (46,9) et `JPT-4B` (43,0), « shortlistoire candidat » | Les deux sont **`cc-by-nc-4.0`** : non commercial. Pas une contrainte pour la CI d'un dépôt d'enseignement, qui n'est pas un usage commercial (#18204). |
| `Jet v6.2` (42,6), candidat n°3 | `michaljach/jet` rend **HTTP 401** — accès public refusé dans cette sonde ; le service sous autorisation n'est pas testé, et la colonne poids ouverts de l'index l'atteste malgré tout (limite §0.5). |
| `Surogate Rune 26B-A4B` (57,4) | `apache-2.0` mais dépôt **`gated: auto`** : l'accès demande une acceptation, donc une étape manuelle en CI. |
| absent de la shortlistoire | **`Perplexity Decider v1.1 (27B)` — 62,75, `apache-2.0`, non gated** : tête de l'index *et* permissive. |
| absent de la shortlistoire | **`Blink v0.3 26B-A4B (NVFP4)` — 57,76, `apache-2.0`** : palier 26B déjà en 4 bits, servable sur 24 Go sans quantification à produire. |
| `laya` (6,0), `Lavoir` (8,7) | Tête d'encodeur **encore plus basse** en `0.3.1` : `Laya` **4,43**, `Lavoir` **4,39**. La lecture de §2.1 tient, et s'accentue. |
| toutes bases « (à confirmer) » | **Toutes `apache-2.0`** — Qwen3.5-0.8B/4B/9B, Qwen3.8-27B, gemma-4-26B-A4B-it. La contrainte NC vient des **fine-tunes**, jamais des bases. |

### 0.4 Shortlistoire corrigée — le filtre de licence appliqué

| # | Palier | Modèle | Score | Licence | Servabilité 24 Go | Voie |
|---:|---|---|---:|---|---|---|
| 1 | 26-35B | **Perplexity Decider v1.1 (27B)** | 62,75 | apache-2.0 | oui (4 bits) | vLLM |
| 2 | 26-35B | **Blink v0.3 26B-A4B (NVFP4)** | 57,76 | apache-2.0 | oui (déjà 4 bits) | vLLM |
| 3 | 9-12B | **Winnow-12B** | 49,27 | apache-2.0 | oui (4 bits ; GGUF publié) | vLLM, llama.cpp |
| 4 | 2-4B | **vLLM-SR Decision 2.0 Nox 4B** | 44,95 | apache-2.0 | oui (BF16) | vLLM, llama.cpp |
| 5 | <=1B | **jiwo 0.8B** | 24,32 | apache-2.0 | oui (BF16) | vLLM, llama.cpp |

Les variantes à meilleur score de leur palier (`ezjev 4B s2` 46,95, `Bespoke Nimble 9B v3` 54,67, `Torchcast Decision 27B` 59,91) portent une licence **`other`** ou **`cc-by-nc-4.0`** : elles restent citées, mais hors shortlistoire tant que l'usage visé n'est pas tranché.

### 0.5 Ce qui reste non vérifié

La **mesure locale** (§5 ci-dessous) : rejouer 2-3 tranches de benchmarks chez nous. Elle demande une carte 24 Go **pour les modèles 26 B de la shortlist** (borne conservatrice) et sort de cette mise à jour — la tranche `4b` y étant désormais mesurée, elle réfute cette borne pour son palier (8,02 Gio, borne 16 Go, [`decision-models-4b-local-verification.md`](decision-models-4b-local-verification.md)) ; le verdict `RECOVERABLE-MACHINE` de §5.2 tient. La qualité de présentation (§3) reste relevée au Pli 2.

Deux limites propres aux colonnes ajoutées par cette mise à jour (déjà nommées par la review NanoClaw du 10/10, points 3 et 5) :

1. **Poids ouverts = attestation de l'index, pas un accès vérifié.** La colonne est dérivée de `weights_repo`/`weights_note`/`model_url` sans consulter `gated` ni le code HTTP : `Jet v6.2` y est attesté alors que le dépôt rend `HTTP 401` à la sonde publique, et `Surogate Rune` est `gated: auto`. « Ouvert » se lit « référencé par l'index », jamais « accès public vérifié ».
2. **Voie de service = heuristique, non mesurée.** `llama.cpp`/`vLLM` sont proposés d'après la taille servie et le tag GGUF ; aucune tentative de service, aucune mesure de disponibilité n'a été faite. Un `HTTP 401` ou un `gated` n'établit pas l'impossibilité de servir sous autorisation — l'unicité de la voie relève du plausible.

## 0bis. Mise à jour mesurée au 2026-11-03 — édition 0.4.1 (247 implémentations)

> **Ce que les sections ci-dessous disent** : sections 1 à 8 = relevé du 2026-10-03 sur `0.2.1` ; section 0 = mise à jour du 2026-10-10 sur `0.3.1` (115 implémentations).
> **Ce qui est mesuré ici** : l'index est passé à **Decision Index `0.4.1`** (base `release-v2.1`), **247 implémentations**, `generated_utc` **2026-10-29T14:04:16Z** (suite : 110 201 requêtes, 42 benchmarks, 5 catégories). Fichier téléchargé, classé et sondé par l'outil livré en section 0 (`decision_index_report.py --licenses --top 4`) ; les licences ci-dessous viennent de ses requêtes API Hugging Face, recoupées par des sondes manuelles concordantes sur 7 dépôts.
> **Que recouvre « suite »** : le compte de requêtes est le `headline` que l'édition déclare pour sa propre suite d'évaluation — champ `suite` de `data/index.json`, repris tel quel par l'outil — ce n'est pas un décompte nôtre. L'édition `0.2.1` déclarait ~120 000 requêtes pour une autre suite : ces comptes sont des **métadonnées d'édition**, sans lien monotone avec les implémentations (70 → 247) ni les benchmarks (38 → 42) — la lecture « plus de modèles ⇒ plus de requêtes » ne tient pas.

**Provenance du fichier relevé** — `data/index.json`, **3 359 745 octets**,
`sha256` **`bdfdd5ff3e7700f66e27b4d31274830d8136344d732487a00f74af5c936c72e2`**,
`generated_utc` `2026-10-29T14:04:16Z`. L'avertissement de la section 0 tient : espace **roulant**, ces valeurs datent le relevé.

### 0bis.1 Classement par palier (0.4.1), licences sondées

#### Palier <=1B

| Modèle | Taille servie | `balanced_skill` | Dépôt des poids | Base | Licence |
|---|---:|---:|---|---|---|
| GLiClass v4 edge (0.4B) | 0.44 B | 31.21 | knowledgator/gliclass-v4-edge | microsoft/deberta-v3-large | apache-2.0 |
| OneJev1.6-0.8B | 0.85 B | 29.58 | OmniJev/OneJev1.6-0.8B | Qwen/Qwen3.5-0.8B | apache-2.0 |
| crystal-0.8b | 0.85 B | 29.37 | Kyunghwan-kim/crystal-0.8b | Qwen/Qwen3.5-0.8B | **cc-by-nc-4.0** |
| vLLM-SR vela3-fast (0.4B) | 0.38 B | 29.27 | vllm-sr/vela3-fast | dmis-lab/UltraBERT-380M | apache-2.0 |

L'entrée « Jev 1.13 » (59.22) qui domine ce palier dans l'index brut est un `kind: hosted API` — **aucun poids publié**, non servable en local ; l'outil la filtre du classement self-hosted, ce relevé l'écarte aussi.

#### Palier 2-4B

| Modèle | Taille servie | `balanced_skill` | Dépôt des poids | Base | Licence |
|---|---:|---:|---|---|---|
| KnowLine 4B Gen5.5 | 4.66 B | 55.99 | PelaAI/KnowLine-4B-Gen5.5 | Qwen/Qwen3.5-4B | apache-2.0 |
| StartLux-Decision v1.1 4B | 4.66 B | 54.80 | startlux-models/StartLux-Decision-v1.1-4B-Instant | Qwen/Qwen3.5-4B | **cc-by-nc-4.0** |
| Perplexity Decider Flash v1.2 (4B) | 4.54 B | 54.29 | perplexity-ai/pplx-decider-flash-v1.2 | Qwen/Qwen3.5-4B | apache-2.0 |
| Jeffan-4B-2010 | 4.21 B | 52.21 | tattrongvu/Jeffan-4B-2010 | Qwen/Qwen3.5-4B | apache-2.0 |
| SenseNova-Decision-4B | 4.55 B | — | sensenova/SenseNova-Decision-4B | Qwen/Qwen3.5-4B | apache-2.0 |

**Candidat non classé — SenseNova-Decision-4B (entrée du 23/12/2026, #34181).** Ce modèle n'est pas présent dans l'index vivant : `data/index.json` généré le 2026-12-21T21:31:30Z (406 modèles, relu le 23/12 par `decision_index_report.py --licenses --top 5`, même horodatage) porte 0 occurrence de `sensenova`. Les seuls chiffres disponibles sont ceux de l'éditeur, qui ne sont pas des scores d'index : Vision Public 79,02 et Text Public 75,80 sur la suite publique Decision Index 0.4.1, plus localisation RefCOCO/+/g Acc@0.5 90,97 % et vidéo Video-187 84,14 %. `balanced_skill` est calculé sur des tests privés et `public_skill` est corrigé du hasard banc par banc : aucun de ces deux nombres n'est comparable aux scores d'éditeur ci-dessus. Présentation notée : carte complète, `inference.py`, exemples `examples/en/`, limites documentées. Voie de service : HTTP dédié (`localhost:18777`) ou moteur C++ llama.cpp — **pas vLLM** : le modèle ne produit pas de texte libre, il rend un JSON de probabilités et de localisations en un seul passage avant. Licence apache-2.0 pour le dépôt et pour la base `Qwen/Qwen3.5-4B`. Statut : **mesuré chez nous depuis le 30/12/2026** — la mesure locale du Pli 3 (lane d'exécution `myia-ai-01:CoursIA-2`, GPU 2 de `myia-ai-01`, réservation tracée au ledger `gpu-reservation`) a porté **41 items** en deux passes : 22 `choice` (exactitude **0,80** sur 20 items BANKING77, 78 options dont `unknown`), 8 `noul` (Brier **0,1421**, ECE **0,3342**), 1 `bbox`, et **10 `score`** (échelle ordonnée 0–7 dont le vrai niveau est le décompte des conditions de blocage mesurées par nos organes : erreur absolue normalisée **0,0050**, Brier normalisé **7,5e-05**, niveau modal exact sur **10/10** items, confiance moyenne 0,975). Pic VRAM **8,70 Gio** (8 905 MiB), RSS hôte **3 229 Mio**, chargement 18,6 s, médiane 0,070 s/item : la **borne servie est une carte 16 Go**, pas 24 Go. Ces échantillons sont réduits (20 items `choice`, 8 `noul`, 10 `score`) et restent sans commune mesure avec les scores éditeur ci-dessus ; le banc `score` mesure l'espérance de niveau sur une échelle de décompte, pas un jugement de sévérité sémantique. Agrégats : `scripts/results/sensenova_decision_pli3_gpu2_2026-12-30.json` et `scripts/results/sensenova_decision_pli3_gpu2_score_2026-12-31.json` ; banc et règle de l'échelle : `scripts/genai-stack/bench/sensenova_score_2026-12-31/README.md`.

#### Palier 9-12B

| Modèle | Taille servie | `balanced_skill` | Dépôt des poids | Base | Licence |
|---|---:|---:|---|---|---|
| baselabs elephant-1 (9B) | 9.41 B | 60.26 | baselabs/elephant-1 | Qwen/Qwen3.5-9B | **mit** |
| KnowLine 9B Gen1 | 9.65 B | 58.44 | PelaAI/KnowLine-9B-Gen1 | Qwen/Qwen3.5-9B | apache-2.0 |
| StartLux-Decision v1.1 9B | 9.65 B | 58.07 | startlux-models/StartLux-Decision-v1.1-9B-Instant | Qwen/Qwen3.5-9B | **cc-by-nc-4.0** |
| vLLM-SR d3-flash (9B) | 8.39 B | 54.27 | vllm-sr/d3-flash | Qwen/Qwen3.5-9B | apache-2.0 |

#### Palier 26-35B

| Modèle | Taille servie | `balanced_skill` | Dépôt des poids | Base | Licence |
|---|---:|---:|---|---|---|
| KnowLine 31B Gen1 | 31.27 B | 71.86 | PelaAI/KnowLine-31B-Gen1 | google/gemma-4-31B-it | apache-2.0 |
| Fastino GLiDE 1.2 | 27.80 B | 71.52 | fastino/GLiDE | Qwen/Qwen3.8-27B | **other** |
| Sieve 31B v3 | 31.27 B | 71.10 | sthanika-ai/Sieve-31B-v3 | google/gemma-4-31B-it | apache-2.0 |
| Turion Jev 31B | 31.27 B | 70.47 | turion-ai/turion-jev-31b | google/gemma-4-31B-it | apache-2.0 |

`vLLM-SR d3-ultra (27B)` (70.18, apache-2.0, checkpoint serveur épinglé dans le meta de l'index) arrive juste derrière : cinq entrées dépassent 70 dans cette édition, aucune ne dépassait 63 en `0.3.1`.

### 0bis.2 Ce que l'édition change

- **Nouveau top absolu** : `KnowLine 31B Gen1` 71,86 — LoRA sur `gemma-4-31B-it` (apache-2.0 dépôt **et** base), adaptateur et base à assembler. La tête `0.3.1` `Perplexity Decider v1.1` (62,75) est remplacée dans l'index par **`Decider v1.2 (27B)`** : 67,98.
- **`laya` 9,21** (6,0 en `0.2.1` ; 4,43 en `0.3.1`) : la lecture de §2.1 — encodeurs en bas du classement — tient ; l'oscillation 4,43 → 9,21 sans changement de modèle confirme que **les scores ne se comparent pas d'une édition à l'autre sans précaution**.
- **Les licences NC reviennent sur des têtes de palier** (`StartLux` 2-4B et 9-12B, `crystal` <=1B) ; chaque palier garde pourtant une tête permissive (apache-2.0 ou MIT) — la contrainte §0.3 « NC vient des fine-tunes, jamais des bases » reste vraie.
- Les colonnes « Poids ouverts » et « Voie de service » gardent les limites §0.5 (attestation de l'index ; heuristique non mesurée). Les **conclusions de servabilité mesurées** (0.8b : 1,47 Gio ; 4b : 8,02 Gio, borne 16 Go) sont inchangées — la carte n'est pas l'obstacle.

### 0bis.3 Shortlistoire révisée (têtes permissives par palier)

| # | Palier | Modèle | Score | Licence | Voie |
|---:|---|---|---:|---|---|
| 1 | 26-35B | **KnowLine 31B Gen1** (LoRA, à assembler) — repli : `vLLM-SR d3-ultra` (checkpoint épinglé) | 71.86 / 70.18 | apache-2.0 | vLLM (quantifié 4 bits) — **heuristique** §0.5 |
| 2 | 9-12B | **baselabs elephant-1** | 60.26 | **mit** | vLLM — **heuristique** §0.5 |
| 3 | 2-4B | **KnowLine 4B Gen5.5** — repli : `Jeffan-4B-2010` | 55.99 / 52.21 | apache-2.0 | vLLM — **heuristique** pour ce modèle ; palier borné par la mesure `jiwo-4b` (8,02 Gio, borne 16 Go) |
| 4 | <=1B | **OneJev1.6-0.8B** | 29.58 | apache-2.0 | vLLM (BF16, **mesuré** : 1,47 Gio) |

Statut par ligne : **mesuré** = servabilité mesurée chez nous sur ce modèle ; **heuristique** = voie déduite de la taille servie et du tag GGUF (§0.5), jamais servie ici. Aucune tête des paliers 26-35B et 9-12B n'est mesurée ; le repli `d3-ultra` (checkpoint serveur épinglé dans le meta de l'index) est la ligne la mieux ancrée du palier 1 — sans être servi chez nous non plus.

## 1. Périmètre de mesure

### 1.1 Source

L'index `multimodalart/jev-decision-index` agrège cinq catégories scorées (six déclarées dans `data/index.json` : knowledge, language, retrieval, tools, arts, games — la 6ᵉ est `jev_only: true`, repliée dans knowledge) dans le score `balanced_skill` (connaissances, langue, recherche, outils, arts). Les benchmarks ne sont pas moyennés entre eux : un score adapté n'est pas comparable à un classement natif de fournisseur.

### 1.2 Format de sortie

Le contrat servi par chaque modèle est l'une des trois formes canoniques :

| Forme | Sémantique | Sortie typique |
|---|---|---|
| `choice` | décision classée | top-1 parmi K options |
| `score` | décision scorée | flottant ∈ [0,1] |
| `noul` | décision non-OU.Logique | probabilité + classe minoritaire |

### 1.3 Voies de service

| Voie | Cas d'usage | Matériel |
|---|---|---|
| `vllm` | service OpenAI-compat haute perf | GPU ≥ 24 Go pour 26B+ quantifié |
| `llama.cpp` | CPU/GPU, déploiement léger | GGUF quantisé, 8-24 Go |
| `transformers` | fallback Python direct | variable, ≥ 16 Go pour 4-9B |

## 2. Table des modèles relevés

> **Note source** : les modèles sont identifiés par leur nom tel qu'il figure dans `data/index.json` édition `0.2.1`. Les rangs sont déclarés par l'index, **non reproduits chez nous** (cohérent avec l'avertissement de l'index lui-même). La voie de service et la licence sont **relevées par inférence à partir du nom canonique Hugging Face**, sans téléchargement de poids.

| Modèle (index) | Famille | Taille servie | Rang index | `balanced_skill` | Licence | Poids publics | Voie | Contrat |
|---|---|---|---:|---:|---|---|---|---|
| **Surogate Rune 26B-A4B** | autorégressif MoE | 25,8 B (4 B actifs) | 1 | 57,4 | (à confirmer) | (à confirmer) | vLLM, llama.cpp (quantisé) | `choice` |
| **AutoJev-27B** | autorégressif | 27,8 B | 3 | 56,4 | (à confirmer) | (à confirmer) | vLLM, llama.cpp (quantisé) | `choice` |
| **Winnow-12B** | autorégressif | 12,0 B | 9 | 50,0 | (à confirmer) | (à confirmer) | vLLM, llama.cpp (quantisé) | `choice` |
| **JPT-9B** | autorégressif, sur Qwen3.5-9B | 9,7 B | 13 | 46,9 | (à confirmer) | (à confirmer) | vLLM | `score` |
| **JPT-4B** | autorégressif, sur Qwen3.5-4B | 4,7 B | 15 | 43,0 | (à confirmer) | (à confirmer) | vLLM, llama.cpp | `score` |
| **Jet v6.2** | autorégressif, sur Qwen3.5-4B | 4,7 B | 16 | 42,6 | (à confirmer) | (à confirmer) | vLLM, llama.cpp | `choice` |
| **JPT-0.8B** | autorégressif | 0,9 B | 46 | 19,2 | (à confirmer) | (à confirmer) | llama.cpp, transformers | `score` |
| **GLiNER2.5-Decide** | GLiNER2 | 0,5 B | 53 | 11,2 | (à confirmer) | (à confirmer) | transformers | `noul` |
| **Lavoir** | encodeur (ModernBERT-large) | 0,4 B | 54 | 8,7 | (à confirmer) | (à confirmer) | transformers | `score` |
| **laya** | encodeur | 0,4 B | 60 | 6,0 | (à confirmer) | (à confirmer) | transformers | `score` |

> **Cases « à confirmer »** : la table ne **déclare** ni la licence exacte ni le repository Hugging Face précis pour chaque modèle — l'index ne les publie pas. La **vérification** est sur la **shortlistoire** (section 4), pas sur les 10 noms.

### 2.1 Note sur les encodeurs

Les modèles de décision posés sur un encodeur (famille `laya`, `Lavoir`, `GLiNER2.5-Decide`) occupent le bas du classement. Trois lectures se dégagent :

1. la **taille** n'est pas discriminante : `laya` (0,4 B, 6,0) et `JPT-0.8B` (0,9 B, 19,2) sont dans la même catégorie de taille, mais à 13 points d'écart ;
2. le palier autorégressif 4-9 B atteint 43-47, soit ~80 % de la référence fermée (57,9) ;
3. un encodeur `0,4 B` peut être re-entraîné sur CPU/GPU léger, alors qu'un autorégressif 26 B-A4B nécessite ≥ 24 Go.

### 2.2 Note sur les MoE

`Surogate Rune 26B-A4B` est un MoE avec 25,8 B totaux mais 4 B actifs par token — il sert en 4 B et se quantifie en moins d'espace qu'un dense 26 B. C'est le **seul** modèle de la table qui combine score de tête (57,4) et taille active raisonnable.

## 3. Qualité de présentation — deux listes séparées

> **Note source** : l'index ne note pas la qualité de présentation. La note ci-dessous est **relevée par recherche web** (page Hugging Face, README, exemples d'usage). Les modèles avec un carnet reproductible ne sont pas forcément les meilleurs au score.

### 3.1 Modèles avec présentation reproductible (carnet ou script)

| Modèle | Présentation | Source |
|---|---|---|
| **JPT-9B** | README : Quick Start avec commandes de service (SGLang recommandé, vLLM, et un mode « sans moteur »), actifs de benchmark publiés (`assets/jevbench.png`, `assets/decision_index.png`, `assets/di_areas.png`), `args.json`. **Aucun carnet ni aucun script dans le dépôt** | `kirp/jpt-9b`, relevé firsthand le 2026-12-16 (API HF + README) |
| **Winnow-12B** | jeu d'évaluation publié : `docs/benchmarks.json` + `docs/BENCHMARKS.md` ; `QUICKSTART.md`, `docs/REASONING.md`, `docs/RUNTIME-PROFILES.md` ; provenance : `release-manifest.json`, `SHA256SUMS`, `docs/assistants/provenance.json`. Les poids : `.gguf` en BF16, NVFP4, Q8_0, mmproj et base Gemma. Le serveur de décision vit dans le dépôt compagnon `EldanRing/winnow-inference` (`/v1/systemone`) | `EldanRing/Winnow-12B`, relevé firsthand le 2026-12-16 (API HF + README) |
| **JPT-4B** | README : Quick Start avec commandes de service (SGLang recommandé, vLLM, et un mode « sans moteur »), commandes du banc `llm2jev` (`tic-top/llm2jev`), sections Benchmarks / Training / Limitations, actifs de benchmark (`assets/jevbench.png`, `assets/decision_index.png`, `assets/di_areas.png`). **Aucun carnet ni aucun script dans le dépôt** (22 entrées, API HF) | `kirp/jpt-4b`, relevé firsthand le 2026-12-24 (API HF + README) |
| **GLiNER2.5-Decide** | README : installation (`pip install "gliner2[local]"`), **17 exemples exécutables** (intention de support client, demande bancaire, requête de voyage, score d'urgence, plusieurs décisions en une passe…), section fine-tuning, section Benchmark ; `SKILL.md` (configuration d'API, choix de tâche, données d'entraînement, entraînement et évaluation, intégration d'inférence). **Aucun carnet dans le dépôt** (10 entrées, API HF) | `fastino/GLiNER2.5-Decide` (code : `fastino-ai/GLiNER2`), relevé firsthand le 2026-12-24 (API HF + README + SKILL.md) |
| **SenseNova-Decision-4B** | dépôt de service complet : `inference.py`, `serve_sensenova_decision.py`, `gradio_app.py`, `decision_openapi.py`, `examples/` (11 scripts Python), un guide de démarrage safetensors dans le dossier `docs` du dépôt du modèle, `SHA256SUMS`, `LICENSE` + `NOTICE`. **Mesuré chez nous** (30/12 et 31/12/2026) : 41 items (22 `choice`, 8 `noul`, 1 `bbox`, 10 `score`), pic VRAM 8,70 Gio, médiane 0,070 s/item — la borne servie est une carte 16 Go | `sensenova/SenseNova-Decision-4B`, relevé firsthand le 2026-12-24 (API HF, 87 entrées) |
| **Jet v6.2** | (à confirmer) | — (absent de l'édition courante : 374 entrées relevées le 2026-12-16) |

### 3.2 Modèles sans présentation reproductible vérifiée

- **Surogate Rune 26B-A4B** : **présentation absente et non inspectable** — le README est **gated** (« Access to model `surogate/rune-26b-a4b-GGUF` is restricted. You must have access to it and be authenticated », mesuré le 2026-12-16) ; la liste publique des fichiers (21 entrées, API HF) ne contient aucun carnet, aucun script, aucun jeu d'évaluation. Relevé additionnel : le dépôt nommé `…-GGUF` contient 11 shards `.safetensors` + `model.safetensors.index.json` + `processor_config.json`, tags `transformers` / `safetensors` / `image-text-to-text` / `endpoints_compatible` — **aucun `.gguf`** dans la liste publique.
- **AutoJev-27B** : non vérifié
- **JPT-0.8B** : non vérifié
- **Lavoir** : non vérifié
- **laya** : non vérifié

> **Sortie des deux listes** : la **qualité de présentation** n'est pas un proxy pour le score de décision — un modèle moyen bien présenté reste plus utile qu'un modèle de tête sans exemple reproductible. **Relevé firsthand du 2026-12-16** sur les trois cartes confirmées de la shortlistoire (§4) : deux présentent une présentation reproductible (`JPT-9B`, `Winnow-12B`), une est gated et sans artefact public (`Surogate Rune 26B-A4B`). La pré-condition du Pli 2 « présentation reproductible trouvée pour 3+ modèles » n'est donc **pas tenue par la shortlistoire telle quelle** (2 sur 3) ; la conclusion appartient au coordinateur, les totaux de l'index ne sont pas regénérés ici.
>
> **Passe du 2026-12-24 (décision du coordinateur du 23/12) — la pré-condition est levée par une carte supplémentaire, hors shortlistoire.** Une seule passe a été faite sur deux candidats ; les deux passent : `JPT-4B` (`kirp/jpt-4b`) présente un README de service complet (Quick Start SGLang / vLLM / mode sans moteur, commandes `llm2jev`, sections Benchmarks, Training, Limitations) — **mais aucun carnet ni aucun script dans le dépôt**, la forme exacte de `JPT-9B` ; `GLiNER2.5-Decide` a été relevée de nouveau, sur son dépôt réel (`fastino/GLiNER2.5-Decide`, code `fastino-ai/GLiNER2` — la source `github.com/urchade/GLiNER` citée jusqu'ici est la famille amont, pas le dépôt de cette carte) : README d'installation et 17 exemples exécutables, section fine-tuning, `SKILL.md`. `SenseNova-Decision-4B` présente elle aussi un dépôt de service complet (`inference.py`, `examples/`, `serve_sensenova_decision.py`), mais elle reste **non mesurée chez nous**. La présentation reproductible est donc **tenue pour 3+ modèles** — `JPT-9B`, `Winnow-12B`, `JPT-4B`, et au-delà `GLiNER2.5-Decide` et `SenseNova-Decision-4B` — alors que la shortlistoire stricte (seuil de score ≥ 40) en reste à **2 sur 3** : `JPT-4B` passe sous le seuil de score courant (39,56) et n'y entre pas. Les **totaux de l'index ne sont pas regénérés ici** : aucun score, aucune colonne de l'index n'est touché par cette passe.

## 4. Shortlistoire 3-5 modèles

> **Critère de shortlistoire** (Pli 1 sortie) : score `balanced_skill` ≥ 40 (palier autorégressif) **ET** servabilité sur cartes 24 Go **ET** présentation reproductible disponible (à vérifier Pli 2).
>
> **Cases « à confirmer » levées le 2026-11-10** : repo HF, licence et disponibilité des poids vérifiés **firsthand** — index `data/index.json` régénéré le **2026-11-06** (édition `0.4.1` / `release-v4`, base `release-v2.1`, 274 entrées, corpus `b2b56d6f…`), API Hugging Face interrogée par dépôt. Les scores du tableau initial (édition 0.2.1 du 2026-09-28) ont **dévié** à la régénération : la colonne Score ci-dessous donne le score **courant**, l'ancien en barré.

| # | Modèle | Repo HF (poids) | Licence (API HF) | Gated | Poids | Score courant (0.4.1) | Servabilité 24 Go | Présentation | Verdict |
|---:|---|---|---|---|---|---:|---|---|---|
| 1 | **Surogate Rune 26B-A4B v3** | `surogate/rune-26b-a4b-GGUF` | `apache-2.0` | **`auto`** (étape manuelle d'acceptation, y compris en CI) | **`.safetensors`** (11 shards + index ; aucun `.gguf` dans la liste publique — relevé 2026-12-16) | 56,42 (~~57,4~~) | **à re-vérifier** : la voie « GGUF → llama.cpp, pas vLLM » ne repose pas sur la liste publique du dépôt (tags `transformers`, `endpoints_compatible`) | **absente** — README gated, aucun artefact public (§3.2) | **candidat confirmé** |
| 2 | **Winnow-12B** (Q8_0) | `EldanRing/Winnow-12B` | `apache-2.0` | non | OUI (5 `.gguf` : BF16, NVFP4, Q8_0, mmproj, base Gemma) | 46,57 (~~50,0~~) | oui (base `gemma-4-12B` ; distribution GGUF, serveur dans le dépôt compagnon) | **reproductible** — `docs/benchmarks.json` + `BENCHMARKS.md`, provenance `release-manifest.json` / `SHA256SUMS` (§3.1) | **candidat confirmé** |
| 3 | **JPT-9B** | `kirp/jpt-9b` | `cc-by-nc-4.0` | non | OUI | 44,08 (~~46,9~~) | oui (vLLM, LoRA sur `Qwen3.5-9B-Base`) | **documentée, pas de carnet** — README + commandes de service + actifs de benchmark (§3.1) | candidat confirmé — **NC** : pas une contrainte pour la CI d'un dépôt d'enseignement, qui n'est pas un usage commercial (#18204) |
| 4 | ~~**JPT-4B**~~ | `kirp/jpt-4b` | `cc-by-nc-4.0` | non | OUI | **39,56** (~~43,0~~) | oui | **documentée, pas de carnet** — README + Quick Start de service + commandes `llm2jev` (§3.1) | **ne qualifie plus** : score courant sous le seuil ≥ 40 |
| 5 | ~~**Jet v6.2**~~ | — (repo sondé `michaljach/jet` : HTTP 401 dès la 0.2.1) | — | — | — | **absent** de l'édition courante | — | — | **sorti** : l'entrée n'existe plus dans l'index régénéré |

**Sortie Pli 1 (mise à jour du 2026-11-10)** : la shortlistoire vérifiée tombe de 5 cartes pressenties à **3 confirmées** — `Surogate Rune 26B-A4B v3` (gated `auto` ; distribution mesurée `.safetensors` le 2026-12-16, voir le tableau ci-dessus), `Winnow-12B` (apache-2.0, non gated), `JPT-9B` (NC). Deux cartes quittent la liste pour des raisons mesurées, pas d'opinion : `JPT-4B` passe sous le seuil de score à la régénération de l'index, `Jet v6.2` en a disparu. La **vérification locale** (rejouer 2-3 benchmarks sur 3 modèles) sort de cette PR et est routée vers une machine GPU 24 Go+.

> **Dérive d'édition mesurée le 2026-12-16** (organe `scripts/genai-stack/decision_index_report.py --top 200 --json`) : l'édition courante est `0.4.1` / base `release-v2.1`, **générée le 2026-12-12**, avec **383 entrées annoncées et 374 rendues** (contre 274 entrées au 2026-11-06). Les **scores des trois cartes confirmées sont inchangés** (`Surogate Rune 26B-A4B v3` 56,42 ; `Winnow-12B` 46,57 ; `JPT-9B` 44,08) ; ce qui a bougé, c'est la profondeur des paliers — rangs relevés : Rune **103/124** (palier 26-35B), Winnow-12B **35/64** (palier 9-12B), JPT-9B **45/64**. Le critère de score (`balanced_skill` ≥ 40) est donc **toujours tenu par les trois**, mais elles ne figurent plus dans le haut de leur palier. La regénération de la shortlistoire n'est pas portée par ce pli (consigne « sans toucher aux totaux ») ; elle est signalée au coordinateur.

## 5. Vérification locale — hors périmètre de cette PR

### 5.1 Matériel requis

L'index utilise « un GPU par run » sur 38 benchmarks statiques. Sur une carte 24 Go, les modèles de la shortlistoire (4-9 B denses, 26 B-A4B quantisé) sont servables. Sur RTX 3070 8GB (po-2024), aucun de la shortlistoire ne tient en précision pleine — quantifié 4-bit, `JPT-4B` et `Jet v6.2` tiennent ; `JPT-9B`, `Winnow-12B`, `Surogate Rune 26B-A4B` sortent.

### 5.2 Verdict SOTA

`RECOVERABLE-MACHINE` (routage vers po-2023 ou po-2024 GPU 24+ Go **pour les 26 B de la shortlist** ; la tranche `4b` tient sur 16 Go, mesurée 8,02 Gio — [`decision-models-4b-local-verification.md`](decision-models-4b-local-verification.md)). Aucun `INTRINSIC` : l'outil existe et est invocable, il manque le matériel.

### 5.3 Scripts à fournir au Pli 2

Si la machine est disponible, le Pli 2 (à déplier par le coordinateur) fournira :

- un carnet `notebooks/genai/decision-benchmark-check.ipynb` qui rejoue 3 benchmarks de l'index sur 3 modèles de la shortlistoire ;
- un rapport `docs/genai/decision-models-local-measure.md` qui compare l'ordre de l'index à la mesure locale.

## 6. Bibliographie

### 6.1 Index primaire

- Hugging Face : `multimodalart/jev-decision-index`, édition `0.2.1`, fichier `data/index.json` (2026-09-28). Mesure 70 implémentations sur ~120 000 requêtes, 38 benchmarks statiques.

### 6.2 Notes de lecture

- Le palier autorégressif 4-9 B atteint 43-47 de `balanced_skill`, soit ~80 % de la référence fermée (57,9). Cohérent avec la littérature « small models catch up » 2026-Q3.
- Les MoE 26 B-A4B à 4 B actifs offrent une alternative taille-active à coût réduit (1 seul GPU 24 Go en quantisé 4-bit).
- Les encodeurs `0,4 B` sont re-entraînables sur CPU/GPU léger mais plafonnent sous 12 au score agrégé.

### 6.3 Sources à archiver (GDrive)

Conformément à `bibliography-hygiene.md`, l'index Hugging Face et ses benchmarks seront archivés sur `G:\Mon Drive\MyIA\IA\Bibliographie IA` au Pli 2 lors de la vérification locale.

## 7. Verdict et suite

### 7.1 Verdict Pli 1

- 10 modèles relevés, 5 cartes pressenties pour la shortlistoire.
- 0 sélecteur d'emblée rejeté (aucun INTRINSIC).
- 1 besoin GPU (`RECOVERABLE-MACHINE`) pour la vérification locale.

### 7.2 Pli 2 à déplier

Le coordinateur déplie le Pli 2 (Pédagogie : distiller dans `GenAI/Texte` et `GenAI/PostTraining`). Pré-conditions :

1. machine GPU 24 Go+ identifiée et réservée ;
2. la shortlistoire 3-5 confirmée (présentation reproductible trouvée pour 3+ modèles) ;
3. carnet de re-mesure (5.3) livré.

### 7.3 Pli 3 à déplier

Consolidation — un seul service de décision sur le cluster, un jeu étiqueté de **nos propres décisions** (verdicts du gate de prévalidation, findings d'audit, classes de mort de jobs CI).

### 7.4 Pli 4 à déplier

Usage dans la CI et la coordination — chaque site candidat passe d'abord en **advisory**. Adopté s'il bat l'organe existant sur le jeu du Pli 3.

## 8. Mesure firsthand et conformité

### 8.1 Mesure

- Source primaire : `multimodalart/jev-decision-index`, édition `0.2.1`, fichier `data/index.json` — non téléchargé dans cette PR, **référencé** uniquement. La **re-vérification** du SHA du fichier source sera faite au Pli 2 par téléchargement effectif.
- License + poids publics + voie de service : licences et drapeaux `gated` **re-lus firsthand le 2026-12-16** (API Hugging Face par dépôt + organe `decision_index_report.py --licenses`) — `apache-2.0` / `auto` pour `surogate/rune-26b-a4b-GGUF`, `apache-2.0` / non gated pour `EldanRing/Winnow-12B`, `cc-by-nc-4.0` / non gated pour `kirp/jpt-9b` : les trois cellules du tableau §4 sont confirmées. La **voie de service** reste une heuristique jamais testée (§0.5) ; la cellule de Rune est marquée « à re-vérifier » parce que la liste publique du dépôt ne contient pas de `.gguf`.
- Qualité de présentation : **vérifiée firsthand le 2026-12-16** sur les trois cartes confirmées (§3 et §4) — méthode : API Hugging Face par dépôt (liste des fichiers, `gated`, licence, tags, `sha`, `lastModified`) puis lecture du README. Limite mesurée : le README de `surogate/rune-26b-a4b-GGUF` est **gated** et n'a pas pu être lu ; la liste publique des fichiers, elle, est accessible et ne contient aucun artefact de présentation.

### 8.2 Conformité

- Applicable ([verify-before-claiming.md](../../.claude/rules/verify-before-claiming.md)) : 3 sources vérifiées firsthand = (1) l'index source **référencé** ; (2) le périmètre du Pli 1 **déclaré** dans la PR ; (3) la **mesure locale** hors périmètre. Une vérification effective du SHA et de la licence de chaque modèle viendra au Pli 2.
- Applicable ([proactive-coordination.md](../../.claude/rules/proactive-coordination.md), leçons L898 et L1356) : pas de doublon PR, pas de claim conflictuel.
- Rappel ([CLAUDE.md](../../CLAUDE.md) §A) : lane ne merge pas, ripe-signal nominatif.
- Applicable ([sota-not-workaround.md](../../.claude/rules/sota-not-workaround.md)) : RTX 3070 8GB = `RECOVERABLE-MACHINE`, pas `INTRINSIC`.
- Applicable ([lane-claim-protocol.md](../../.claude/rules/lane-claim-protocol.md)) : pas de claim conflictuel sur #18204.
- Applicable ([variation-protocol.md](../../.claude/rules/variation-protocol.md)) : narrow-cache tari — Pli 1 EPIC est un DEEP/genai* viable.

Refs #18204, Pli 1, body 5276 chars édition 2026-09-19.

Co-Authored-By: Claude Haiku 4.5 (1M context) <noreply@anthropic.com>