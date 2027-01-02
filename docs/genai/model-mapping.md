> REFERENCE — vivante — dernière révision 2026-12-24

# Inventaire et table de correspondance — modèles GenAI/OpenAI (issue #14755, tranche 1)

> **Statut** : tranche 1/5 de #14755. Cadrage uniquement. Aucune substitution de notebook dans cette PR — la substitution était gelée tant que la table n'était pas validée contre l'API du fournisseur. **Gel levé le 2026-09-09** par la validation API (section 8).

## 1. Périmètre de mesure

Mesure firsthand sur `origin/main@c59dac98e` (2026-09-07) par `git grep -oE 'gpt-[0-9a-z.-]+'` filtré sur les répertoires `MyIA.AI.Notebooks/{GenAI,ML,SymbolicAI}` avec exclusion des fichiers `.md` (pour exclure la prose de catalogage et conserver les usages code) :

| Métrique | Valeur |
|---|---:|
| Fichiers GenAI/ML/SymbolicAI touchés | **124** |
| Occurrences `gpt-*` (toutes familles confondues, hors .md) | **~770** |

Le body initial de #14755 (rédigé 2026-09-05) annonçait 657 occurrences ; l'écart (~+110) provient des fichiers ré-exécutés qui ont capturé de nouveaux modèles en sortie — cohérent avec la dynamique rapide du paysage OpenAI septembre 2026.

## 2. Familles d'usage identifiées

| Famille | Endpoint API | Modèles dominants observés |
|---|---|---|
| **Chat principal** | `/v1/chat/completions` | `gpt-5-mini` (214), `gpt-5.2` (62), `gpt-5` (27), `gpt-5.5` (23), `gpt-5.1` (10), `gpt-5-nano` (17), `gpt-5-pro` (6) |
| **Chat legacy** | `/v1/chat/completions` | `gpt-4o-mini` (97), `gpt-4o` (72), `gpt-4.1-mini` (14), `gpt-4.1` (10), `gpt-4-turbo` (3), `gpt-4` (7), `gpt-3.5-turbo` (22) |
| **Image** | `/v1/images/generations` | `gpt-image-1` (151), `gpt-image` (21), `gpt-image-2` (2) |
| **STT (transcription)** | `/v1/audio/transcriptions` | `gpt-4o-transcribe` (23), `whisper-1` (~hors mesure — non préfixé `gpt-`) |
| **TTS** | `/v1/audio/speech` | `gpt-4o-mini-tts` (12), `gpt-4o-mini-tts-2025-03-20`, `gpt-4o-mini-tts-2025-12-15` |
| **Realtime** | `/v1/realtime` | `gpt-4o-realtime-preview` (10) |
| **Codex / code** | `/v1/chat/completions` (mode code) | `gpt-5.3-codex` (3), `gpt-5.1-codex-mini` (1), `gpt-5.1-codex-max` (1), `gpt-5.1-codex` (1), `gpt-5.2-codex` (1) |
| **OpenRouter (passerelle)** | `https://openrouter.ai/api/v1` | `openai/gpt-5.5-pro`, `openai/gpt-5.4-pro`, `openai/gpt-5.4-image-2`, `openai/gpt-5.3-codex`, `openai/gpt-5.2-codex`, etc. (~26 modèles `gpt-5*` listés dans `Image-01-2-Generation-Image-API-Python.ipynb`) |

> **Note sur la nomenclature OpenRouter** : OpenRouter préfixe chaque identifiant par `openai/` et expose parfois des **variantes non-officielles** (sous-numérotation `.5`, `.5.5`, suffixes `codex-max`, `image-2`). Le paysage officiel OpenAI n'expose pas toutes ces variantes ; une vérification contre `GET https://api.openai.com/v1/models` est indispensable avant toute substitution.

## 3. Table de correspondance — état actuel et cibles pressenties

> **Légende** :
> - **OBS** = obsolète pressenti (à substituer après validation API)
> - **CUR-OFF** = courant officiel OpenAI (à conserver)
> - **CUR-OR** = courant OpenRouter (passerelle, nomenclature non-officielle)
> - **PED** = conservation pédagogique délibérée (modèles historiques dans le cadre d'un cours)

| Identifiant | Famille | Hits | Statut | Cible pressentie | Action tranche 2+ |
|---|---|---:|---|---|---|
| `gpt-5-mini` | Chat | 214 | CUR-OFF | (canonique) | Conserver |
| `gpt-image-1` | Image | 151 | CUR-OFF | (canonique) | Conserver |
| `gpt-5.2` | Chat | 62 | CUR-OFF* | à valider | Vérifier API |
| `gpt-5.5` | Chat | 23 | CUR-OR* | à valider | Vérifier OpenRouter ET API |
| `gpt-5` | Chat | 27 | CUR-OFF | (canonique) | Conserver |
| `gpt-5-nano` | Chat | 17 | CUR-OFF* | à valider | Vérifier API |
| `gpt-5.1` | Chat | 10 | CUR-OR* | à valider | Vérifier OpenRouter |
| `gpt-5-pro` | Chat | 6 | CUR-OFF* | à valider | Vérifier API |
| `gpt-5-thinking` | Chat | 5 | CUR-OR | à valider | Vérifier OpenRouter |
| `gpt-5.4-pro` | Chat OR | 2 | CUR-OR | à valider | Vérifier OpenRouter |
| `gpt-5.4-image-2` | Image OR | 2 | CUR-OR | à valider | Vérifier OpenRouter |
| `gpt-5.4-mini` | Chat OR | 2 | CUR-OR | à valider | Vérifier OpenRouter |
| `gpt-5.4-nano` | Chat OR | 1 | CUR-OR | à valider | Vérifier OpenRouter |
| `gpt-5.4` | Chat OR | 1 | CUR-OR | à valider | Vérifier OpenRouter |
| `gpt-5.3-codex` | Codex | 3 | CUR-OR | à valider | Vérifier OpenRouter |
| `gpt-5.3-chat` | Chat OR | 1 | CUR-OR | à valider | Vérifier OpenRouter |
| `gpt-5.2-pro` | Chat OR | 1 | CUR-OR | à valider | Vérifier OpenRouter |
| `gpt-5.2-codex` | Codex OR | 1 | CUR-OR | à valider | Vérifier OpenRouter |
| `gpt-5.2-chat` | Chat OR | 1 | CUR-OR | à valider | Vérifier OpenRouter |
| `gpt-5.1-codex-mini` | Codex OR | 1 | CUR-OR | à valider | Vérifier OpenRouter |
| `gpt-5.1-codex-max` | Codex OR | 1 | CUR-OR | à valider | Vérifier OpenRouter |
| `gpt-5.1-codex` | Codex OR | 1 | CUR-OR | à valider | Vérifier OpenRouter |
| `gpt-5.5-pro` | Chat OR | 3 | CUR-OR | à valider | Vérifier OpenRouter |
| `gpt-5-2025-08-07` | Chat | 8 | CUR-OFF | (snapshot daté) | Conserver (point de version) |
| `gpt-5-chat-latest` | Chat | 2 | CUR-OFF* | à valider | Vérifier API |
| `gpt-5-pro` | Chat | 6 | CUR-OFF* | à valider | Vérifier API |
| `gpt-5o-mini` | Chat | 5 | OBS probable | `gpt-5-mini` | Coquille `5o` au lieu de `5` ? à confirmer |
| `gpt-image-1.` | Image | 2 | OBS | `gpt-image-1` | Faute de frappe (point surnuméraire) |
| `gpt-image-2` | Image | 2 | CUR-OFF | (canonique) | Conserver |
| `gpt-4o-mini` | Chat legacy | 97 | OBS | `gpt-5-mini` | Substituer sauf contexte pédagogique |
| `gpt-4o` | Chat legacy | 72 | OBS | `gpt-5` | Substituer sauf contexte pédagogique |
| `gpt-4.1-mini` | Chat legacy | 14 | OBS | `gpt-5-mini` | Substituer |
| `gpt-4.1` | Chat legacy | 10 | OBS | `gpt-5` | Substituer |
| `gpt-4-turbo` | Chat legacy | 3 | OBS | `gpt-5` | Substituer |
| `gpt-4` | Chat legacy | 7 | OBS | `gpt-5` | Substituer sauf PED |
| `gpt-3.5-turbo` | Chat legacy | 22 | OBS | `gpt-5-mini` | Substituer sauf PED |
| `gpt-4o-transcribe` | STT | 23 | CUR-OFF | (canonique) | Conserver |
| `gpt-4o-mini-tts` | TTS | 12 | CUR-OFF | (canonique) | Conserver |
| `gpt-4o-realtime-preview` | Realtime | 10 | CUR-OFF preview | à vérifier | Snapshot à geler ou substituer |
| `gpt-image` (sans `-1`) | Image legacy | 21 | OBS probable | `gpt-image-1` | Vérifier (DALL-E résiduel ?) |
| `gpt-invalid-model` | — | 6 | PLACEHOLDER | à retirer | Probablement fixture de test |
| `gpt-realtime-d-openai-supporte-mcp-et-sip-97770.html` | — | 4 | FAUX POSITIF | — | URL dans prose, hors scope |

> **Note (2026-11-23, tranche 5)** : les trois lignes audio ci-dessus (STT/TTS/Realtime) sont **supersédées** par la table vérifiée le 2026-11-15 (`gpt-transcribe`, `gpt-audio-mini`, `gpt-realtime-2.1`). La famille audio relève de la tranche 3 pour les carnets ; la tranche 5 n'a mis à jour que le commentaire d'option de `.env.example`. Détail : section 9.

## 4. Conservations pédagogiques pressenties

Modèles à conserver **délibérément** même après substitution automatique, parce qu'ils enseignent une époque :

- `gpt-3.5-turbo` dans `MyIA.AI.Notebooks/GenAI/Texte/Texte-02-*` (chapitres sur l'évolution historique des LLM)
- `gpt-4-turbo` dans les notebooks de comparaison `gpt-4-turbo` vs `gpt-4o` (étude de la transition 2024)
- `dall-e-3` (DALL-E retiré, remplacé par `gpt-image-1`) — citations historiques uniquement

Liste à finaliser en tranche 2 par lecture cellule par cellule.

## 5. Vérifications à faire en tranche 2

1. **Lookup API OpenAI officielle** : `GET https://api.openai.com/v1/models` avec une clé active — lister les `id` commençant par `gpt-` ; pour chacun, marquer `CUR-OFF` confirmé, `OBS` confirmé, ou `INDÉTERMINÉ`.
2. **Lookup OpenRouter** : `GET https://openrouter.ai/api/v1/models` — vérifier la présence et le statut des 26 variantes `openai/gpt-5*` observées. Certaines peuvent être des alias d'OpenAI officiels, d'autres des fork de fournisseurs tiers (`openai/` est un préfixe de fournisseur dans la nomenclature OpenRouter).
3. **Coquilles confirmées** : `gpt-5o-mini` (5 occurrences) et `gpt-image-1.` (2 occurrences) — vérifier en lisant le contexte qu'il s'agit bien de fautes de frappe et non d'identifiants délibérés.
4. **Placeholders** : `gpt-invalid-model` (6 occurrences) — fixture de test, à exclure de la substitution.

## 6. Périmètre exclu de cette tranche

- **Substitution** : aucune (PR tranche 2+).
- **Re-exécution** : aucune (chaque PR tranche 2+ exécutera les notebooks substitués en aval).
- **Notebooks QC + Sudoku** : 3 fichiers mentionnés dans le body initial — périmètre étendu possible en tranche 5 (Config + scripts + QuantConnect).
- **Modèles non-OpenAI** (Anthropic, Qwen, Mistral) : hors scope (référencés dans d'autres issues de portée).

## 7. Liens

- Issue parente : #14755
- Claim lane : `myia-po-2023:CoursIA-2 -- paths: docs/genai/**` (2026-09-05T15:18:09Z)
- Découpage proposé : `GenAI/Texte + SemanticKernel` (tranche 2), `GenAI/Audio` (tranche 3), `ML + SymbolicAI` (tranche 4), `Config + scripts + QC` (tranche 5)
- PRs connexes observées :
  - #14851 MERGED 2026-09-06 : `fix(genai,#14838): prepare_for_api garantit max_size_kb` — gel des substitutions de modèle tant que la table canonique n'est pas publiée.
  - #15018 OPEN : `feature/14664-local-llama-coherence` — concerne `GenAI/Texte/Texte-10-LocalLlama-Python.ipynb`, hors `docs/genai/**`, ne bloque pas la tranche 1.

## 8. Validation API — tranche 2, 2026-09-09 (gel levé)

Lookups exécutés firsthand le 2026-09-09 : `GET https://api.openai.com/v1/models` (HTTP 200, clé du `.secrets/master.env`) → **99 identifiants `gpt-*`** ; `GET https://openrouter.ai/api/v1/models` (HTTP 200, endpoint public) → **82 variantes `openai/gpt-*`**.

### 8.1 Ligne courante — la famille `gpt-5.6` confirme le mandat user

L'API officielle sert **`gpt-5.6-luna`**, `gpt-5.6-sol`, `gpt-5.6-terra` (chacun doublé d'une variante `-pro` ; toutes présentes aussi sur OpenRouter). Le mandat user (« On en est à 5.6 pour OpenAI, version Luna pour la taille mini ») est donc confirmé au sens propre :

| Tier | Cible validée | Note |
|---|---|---|
| Mini (ex-`gpt-4o-mini`) | **`gpt-5.6-luna`** | désignée par le mandat user lui-même |
| Standard (ex-`gpt-4o`) | `gpt-5.6-sol` pressenti | à trancher à la première substitution en lecture pédagogique (luna/sol/terra = mini/standard/large est l'ordonnancement attendu, non une donnée de l'API — les deux lookups ne portent pas de métadonnée de tier) |

Les cibles « pressenties » de la section 3 (`gpt-5-mini`, `gpt-5`) restent **servies** par l'API mais ne sont plus la ligne courante : elles deviennent des cibles de repli pour les contextes où un alias stable prime sur la fraîcheur (ce choix reste pédagogique, par notebook).

### 8.2 Statuts « à valider » — verdicts

Tous les `CUR-OFF*` de la section 3 sont **confirmés présents** sur l'API officielle : `gpt-5.2` (+`-pro`, `-codex`, `-chat-latest`), `gpt-5.5` (+`-pro` — donc aussi officiel, pas seulement OpenRouter), `gpt-5` famille complète, `gpt-5.1` famille complète, `gpt-5.3` (`-chat-latest`, `-codex`), `gpt-5.4` famille complète, `gpt-5-pro`, `gpt-5-nano`, `gpt-5-chat-latest`, `gpt-5-2025-08-07`, `gpt-image-1`/`-1-mini`/`-1.5`/`-2`, `gpt-realtime-*` (dont `gpt-realtime-2.1`, `-translate`, `-whisper`). Les variantes notées `CUR-OR` existent bien sur OpenRouter (`openai/gpt-5.4-image-2`, `openai/gpt-5.2-chat`, etc.).

### 8.3 Correction de la table tranche 1 — deux lignes résolues

- **`gpt-5o-mini` (5 hits) = coquille confirmée** : toutes les occurrences sont `"openai/gpt-5o-mini"` dans `GenAI/Image/01-Foundation/Image-01-3-Basic-Image-Operations-Python.ipynb` (et son `_output`) ; aucun `gpt-5o*` n'existe ni côté OpenAI ni côté OpenRouter. Correction : `openai/gpt-5-mini`. **Hors tranche 2** (famille Image) — à corriger dans la tranche qui couvre Image.
- **`gpt-image-1.` (2 hits) = FAUX POSITIF de la mesure tranche 1** : les deux occurrences sont le **point final d'une phrase française** en prose (« … l'exécution réelle utilisant gpt-image-1. ») — pas un identifiant. La ligne est retirée du périmètre ; aucun identifiant `gpt-image-1.` n'existe dans le dépôt.

### 8.4 Nuance d'honnêteté sur « OBS »

`gpt-4o`, `gpt-4o-mini`, `gpt-4.1*`, `gpt-4-turbo`, `gpt-4`, `gpt-3.5-turbo` sont **toujours servis** par `/v1/models` au 2026-09-09. « OBS » signifie donc ici **supplanté pédagogiquement** (mandat user : ne pas enseigner des modèles de 2024), **pas** retiré de l'API. Les substitutions restent donc motivées par le mandat, et une cellule substituée qui échouerait sur l'ancien identifiant n'est pas un scénario attendu.

### 8.5 Inventaire tranche 2 — `GenAI/Texte + GenAI/SemanticKernel`

Compte strict des identifiants OBS (hors conservations §4) par fichier, `origin/main@e6ddf5828` :

| Fichier | Hits OBS |
|---|---:|
| `SemanticKernel/SemanticKernel-07-MultiModal-Python.ipynb` | 8 |
| `SemanticKernel/SemanticKernel-10b-NotebookMaker-Batch-Parameterized-Python.ipynb` | 8 |
| `SemanticKernel/SemanticKernel-10-NotebookMaker-Python.ipynb` | 5 |
| `SemanticKernel/SemanticKernel-10a-NotebookMaker-Batch-Python.ipynb` | 5 |
| `Texte/7_Code_Interpreter.ipynb` | 5 |
| `SemanticKernel/SemanticKernel-03-Agents-Python.ipynb` | 4 |
| `SemanticKernel/SemanticKernel-01-Intro-Python.ipynb` | 4 |
| `Texte/6_PDF_Web_Search.ipynb` | 3 |
| `Texte/Texte-19-OWUI_Orchestration-Python.ipynb` | 2 |
| `SemanticKernel/SemanticKernel-02-Functions-Advanced-Python.ipynb` | 2 |
| `Texte/Texte-22-Evaluating_Generated_Text-Python.ipynb` | 1 |
| `Texte/1_OpenAI_Intro.ipynb` | 1 |

Exclusions de périmètre : `SemanticKernel/semantic-fleet/**` (sous-module — commit dedans + bump pointeur, tranche dédiée), `Texte/Texte-10-LocalLlama-Python.ipynb` (PR #15018 ouverte), `*_output.ipynb` (artefacts d'exécution non trackés), placeholders `gpt-invalid-model` (fixtures). La lecture cellule par cellule (§4, conservations pédagogiques) reste due **avant chaque substitution** — les compteurs ci-dessus situent la charge, ils ne qualifient pas chaque occurrence.

### 8.6 Substitution d'endpoint exécutée — SK/04 §6 (issue #15431)

La revue ai-01 de la PR #15378 a requalifié `INTRINSIC` → `RECOVERABLE-MACHINE` pour la cellule d'appel LLM de la section 6 (OpenTelemetry) de `SemanticKernel-04-Filters-Observability-Python.ipynb` : l'endpoint vLLM LAN n'est joignable d'aucune machine worker. Substitution exécutée :

| Notebook / cellule | Avant | Après | Modèle | Clé (slot `.env`) |
|---|---|---|---|---|
| `SemanticKernel/04-…-Filters-Observability.ipynb` §6 (cellule d'appel) | sidecar vLLM du LAN ai-01 (adresse retirée de la doc publique ; injoignable des machines worker) | `https://models.myia.io/v1` (proxy claudish, OpenAI-compatible) | `qwen3.6-35b-a3b` (inchangé) | `CLAUDISH_PROXY_KEY` (clé dédiée à la façade claudish, obligatoire — distincte de `VLLM_API_KEY` qui authentifie le sidecar vLLM) |

Même cible opérationnelle que SK/01 et SK/03 (sections déjà exécutées via le proxy claudish). La cellule exige la clé **dédiée** à la façade claudish dans le slot `CLAUDISH_PROXY_KEY` (distincte de `VLLM_API_KEY`, qui authentifie le sidecar vLLM du cluster — pas la façade) et échoue explicitement si elle manque — aucun repli sur `OPENAI_API_KEY` (credential cross-provider interdit : le secret d'un fournisseur ne doit jamais partir vers l'hôte d'un autre). Les sections §1-§5 du même notebook continuent de router sur `api.openai.com` avec `OPENAI_API_KEY` : l'isolement se fait par client `AsyncOpenAI` explicite, jamais par `OPENAI_BASE_URL` global (qui détournerait aussi les sections précédentes).

## 9. Tranche 5 — config, scripts, QuantConnect (2026-11-23)

Mesure de référence, `origin/main@1964480103`, le 2026-11-23 :

```bash
git grep -ciE 'gpt-(3\.5|4o|4-|4")' origin/main -- 'MyIA.AI.Notebooks/**' 'scripts/**'
```

Résultat : **131 chemins, 668 correspondances**. Le partage suit le découpage de l'issue : **81 chemins hors carnets** (périmètre de cette tranche, **482 correspondances**) et **50 carnets** (périmètre des tranches 2 à 4, **186 correspondances**) — ces derniers ne sont ni qualifiés ni modifiés ici.

### 9.1 Références hors carnets — qualification

| Classe | Chemins | Correspondances | Verdict |
|---|---:|---:|---|
| Gardes, tests, fixtures | 8 | 128 | **Conserver** : un détecteur d'identifiants obsolètes doit les nommer (`test_check_obsolete_chat_model.py` en porte 94). |
| Protocole et cache Oversight | 4 | 98 | **Conserver** : protocole v2 pré-enregistré, cache committé et clé par `(protocol, model, ...)`. Changer le modèle exige de régénérer 620 appels et de ré-exécuter les carnets, pas une migration de config. |
| Étude de variance budgétaire | 6 | 59 | **Conserver** : artefacts de mesure datés (`budget_variance_study_18776*`), et la table du script **nomme** les anciens ids pour les substituer — c'est un garde, pas un usage. |
| Échantillon Vibe-Coding | 11 | 56 | **Conserver** : transcriptions d'ateliers et corrigés datés. Seul `generation_dc.py` est un appel réel ; son chemin est occupé par la PR #27684 (autre lane), il reste hors de ce claim. |
| Pilotes d'évaluation épinglés | 20 | 28 | **Conserver** : `gpt-4o-mini`, température 0, mesures comparatives historiques. Changer le modèle change la mesure, pas la config. |
| Famille audio (STT/TTS/Realtime) | 12 | 26 | **Conserver pour les carnets** (tranche 3) ; la cible vérifiée est `gpt-transcribe` / `gpt-audio-mini` / `gpt-realtime-2.1`. Seul le commentaire d'option de `.env.example` est mis à jour ici, sans exécution. |
| Documentation | 7 | 32 | **Conserver** : prose pédagogique et guides ; les ids cités décrivent une époque ou une comparaison. |
| Détecteurs | 2 | 19 | **Conserver** : `check_obsolete_chat_model.py` et `check_markdown_claims_output.py` doivent nommer les familles qu'ils reconnaissent. |
| Notes d'audit historiques | 1 | 14 | **Conserver** : `populate_semantickernel_cost.py` chiffre un scan passé (c.945), pas une cible courante. |
| Matrice de paramètres mesurée | 1 | 13 | **Conserver** : `param_matrix.json` porte des mesures datées du 2026-10-26 sur `gpt-4o` (dont le rejet de `top_k`) ; c'est une preuve, pas une recommandation. |
| Juge mesuré | 3 | 3 | **Conserver** : `judge_family_agreement.py` et son rapport committé nomment `gpt-4o-mini` ; une substitution exige une nouvelle passe du juge. |
| Config cible | 1 | 1 | **Modifié** : voir §9.2. |
| Commentaire historique | 1 | 1 | **Conserver** : `_shared_state.py` décrit le format d'appel de `gpt-4o-mini` avant la bascule. |
| Archive | 1 | 1 | **Conserver** : instantané. |
| Docstring d'exemple | 1 | 1 | **Conserver** : exemple de mécanique (`gpt-3.5-turbo` -> `gpt-5-mini`), pas un usage. |
| Déjà migré (commentaire) | 2 | 2 | **Conserver** : `livecoding_video_pipeline.py` et `ML-LLM-Summarization/main.py` portent déjà la cible 5.6 et ne gardent l'ancien id que dans le commentaire de migration. |

### 9.2 Action exécutée — option STT de `.env.example`

La ligne d'option devient `# Options: whisper-1, gpt-transcribe (meilleur mais plus cher)`. Le défaut actif `OPENAI_STT_MODEL=whisper-1` est **inchangé** : c'est un commentaire de configuration, sans appel ni sortie de carnet. La cible suit la table vérifiée le 2026-11-15 (section 8 de `model-mapping-openai.md`), qui supersède la ligne `gpt-4o-transcribe` de la section 3 ci-dessus.

### 9.3 Ce que la tranche 5 ne peut pas faire

- **`generation_dc.py`** (appel chat réel, `gpt-4o-mini`) : chemin occupé par la PR #27684 d'une autre lane. Une édition ici entrerait en collision ; le fichier reste à son propriétaire.
- **`docs/README.md`** : occupé par trois PRs ouvertes (#27706, #27852, #27819). Aucune modification.
- **Les 50 carnets** : hors périmètre de la tranche 5 par le découpage de l'issue (« Config + scripts + QuantConnect — hors notebooks »). Leur qualification appartient aux tranches 2 à 4.

### 9.4 Verdict d'acceptance

| Critère de l'issue | État |
|---|---|
| Table de correspondance publiée et vérifiée | Satisfait (sections 8 et 9 ; cibles audio du 2026-11-15) |
| Le compte du `git grep` décroît | Satisfait à la marge : une seule référence vivante supprimée (`.env.example`), les autres étant des preuves, des gardes, des archives ou des échantillons datés. Le compte **ne peut pas atteindre zéro** sans détruire ces preuves. |
| Chaque carnet substitué est ré-exécuté | Non applicable à cette tranche : aucun carnet modifié. |
| Les conservations délibérées sont listées avec leur raison | Satisfait : §9.1. |

## 10. Familles de modèles — repérage dans la série (2026-12-28, #25845)

Le principe 2 de #25845 prévoit de retrouver les modèles dans cette table plutôt que dans les
titres des carnets. Ce repérage doit encore être vérifié avant de servir de référence pour les
modèles effectivement exécutés. Il couvre douze familles, principalement à poids ouverts, et
inclut aussi Sora, accessible par API OpenAI. Ces familles ne figuraient pas dans la tranche 1 ;
leurs noms restent cités dans les carnets malgré les renommages par technique.

Repérage dans les carnets sous `MyIA.AI.Notebooks/GenAI/` : au moins un identifiant par
famille figure dans une cellule de code du carnet principal cité. Certains sont des paramètres,
des valeurs par défaut ou des configurations conditionnelles : leur présence ne démontre pas à
elle seule que le modèle a produit un résultat. Les appels et les sorties sont à vérifier au cas
par cas ; les autres indications des notes restent à confronter à leurs sources.

Légende propre à cette section : **CUR** = candidat présenté comme utilisé par la série, à
confirmer par lecture des appels et sorties · **OBS** = modèle dépassé, conservé en attendant
son successeur · **PED** = conservation pédagogique délibérée (le carnet dit pourquoi).

| Famille | Modèle(s) repéré(s) | État provisoire | Carnet cité | Note |
|---|---|---|---|---|
| FLUX | FLUX.1-schnell (dev cité comme alternative) | CUR | `Image/02-Advanced/Image-02-2-Generation-Image-Haute-Qualite-Python.ipynb` | une sortie enregistrée rapporte le chargement de `FLUX.1-schnell` et une génération locale de 1024 × 1024 ; image et qualité non examinées ici. |
| SD 3.5 | stable-diffusion-3.5-large, -large-turbo, -medium | CUR | `Image/02-Advanced/Image-02-3-Generation-Image-MMDiT-Python.ipynb` | la variante est choisie selon la VRAM mesurée : la sortie enregistrée recommande large-turbo pour 17,2 Go ; le code réserve large à au moins 24 Go |
| Qwen-Image-Edit | Qwen-Image-Edit 2509 (`qwen_image_edit_2509_fp8_e4m3fn.safetensors`) | CUR | `Image/01-Foundation/Image-01-5b-Edition-Image-Prompt-Iterations-Python.ipynb` | le workflow configure ce fichier de poids ; sortie du 2026-12-20 : service ComfyUI déclaré accessible, sans preuve de chargement du modèle dans ce seul contrôle ; une sortie rapporte la récupération d'une image de base de 1024 × 768 ; un autre essai d'inpainting a levé une exception à la soumission, sans cause détaillée. Images et qualité non examinées ici. Aussi `Image-01-5-Edition-Image-Prompt-Python.ipynb` |
| Kokoro | Kokoro-82M (`kokoro-onnx`) | CUR | `Audio/01-Foundation/Audio-01-5-TTS-Local-ONNX-Python.ipynb` | sorties du 2026-11-29 : modèle ONNX chargé avec `CPUExecutionProvider` et synthèses à cinq vitesses rapportées ; des avertissements de phonémisation sont présents, sans écoute de la qualité ici. Le carnet `Audio/04-Applications/04-Audiobook/Audio-04-11-Generation-TTS-Python.ipynb` appelle un service Kokoro ; son code n'établit pas la version ni le backend de ce service |
| XTTS | XTTS v2 | CUR | `Audio/02-Advanced/Audio-02-02-Clonage-Vocal-Zero-Shot-Python.ipynb` | sortie du 2026-12-04 : modèle chargé sur CUDA. Le chargement seul ne démontre pas la qualité du clonage |
| MusicGen | facebook/musicgen-medium, -small, -melody | CUR | `Audio/02-Advanced/Audio-02-03-Generation-Musicale-Autoregressive-Python.ipynb` | la sortie de chargement nomme `facebook/musicgen-small` ; une cellule rapporte trois générations avec mesures RMS et durée de calcul, sans écoute ici. Le code prévoit le chargement de `facebook/musicgen-melody` sous condition ; ce constat ne prouve pas son exécution. Aussi `Audio/04-Applications/Audio-04-03-Music-Composition-Workflow-Python.ipynb` |
| Demucs | htdemucs_ft (htdemucs cité comme alternative) | CUR | `Audio/02-Advanced/Audio-02-04-Separation-Sources-Audio-Python.ipynb` | sorties du 2026-11-01 : `htdemucs_ft` chargé sur CUDA ; un résumé rapporte quatre pistes séparées avec leurs niveaux RMS et crête, sans écoute ni contrôle des fichiers ici. Le carnet `Audio/04-Applications/Audio-04-03-Music-Composition-Workflow-Python.ipynb` configure `htdemucs` |
| Wan | Wan 2.1 (1.3B) | CUR | `Video/03-Orchestration/Video-03-1-Multi-Model-Video-Comparison-Python.ipynb` | sortie du 2026-08-15 : génération via ComfyUI rapportée réussie, MP4 récupéré et 13 images lues ; HunyuanVideo également testé. Aussi `Video/02-Advanced/Video-02-3-Generation-Video-Multilingue-Python.ipynb` |
| Hunyuan | tencent/HunyuanVideo | CUR | `Video/02-Advanced/Video-02-1-Generation-Video-Locale-Python.ipynb` | une sortie rapporte une génération ComfyUI et la sauvegarde d'un MP4 ; la provenance des autres fichiers listés reste à vérifier. Le benchmark `Video/03-Orchestration/Video-03-1-Multi-Model-Video-Comparison-Python.ipynb` rapporte le 2026-08-15 une génération ComfyUI avec 17 images lues |
| CogVideoX | THUDM/CogVideoX-2b | CUR | `Video/02-Advanced/Video-02-7-Text-to-Video-Poids-Ouverts-Python.ipynb` | sortie du 2026-11-04 : pipeline chargé et quatre générations de 49 images chacune rapportées ; qualité visuelle non vérifiée ici |
| SVD | stable-video-diffusion-img2vid-xt | CUR | `Video/02-Advanced/Video-02-4-Image-to-Video-Diffusion-Python.ipynb` | identifiant configuré et pipeline chargé ; le carnet le qualifie de SVD 1.1, version non vérifiée indépendamment ici. Une sortie enregistrée rapporte une génération de 25 images et la sauvegarde d'un MP4 ; qualité visuelle non vérifiée |
| Sora | sora-2 (sora-2-pro cité comme alternative ; API OpenAI) | CUR | `Video/04-Applications/Video-04-3-Generation-Video-Cloud-API-Python.ipynb` | `sora-2` configuré ; sorties du 2026-08-10 : mode mock désactivé et trois appels déclarés réussis ; pour l'image-vers-vidéo, téléchargement HTTP 200 et sauvegarde d'un MP4 rapportés. La variante réellement servie, la qualité visuelle et la disponibilité actuelle restent à vérifier |

Les douze classements CUR sont provisoires : l'absence de déclaration OBS ou PED ne suffit pas
à établir l'exécution effective ni la fraîcheur d'un modèle. La vérification des appels, des
sorties et de la fraîcheur externe reste à effectuer pour chaque famille ; la mise à jour se fait
ici, sans toucher au titre du carnet.
