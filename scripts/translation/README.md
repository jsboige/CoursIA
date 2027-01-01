# Scripts de synchro traduction (Epic #4957 / #1650)

Infrastructure de synchronisation multilingue pour les notebooks pédagogiques. Trois couches : **T1/T2** (alignement — maintiennent le CSV source de vérité `fr` et détectent le drift) + **T3** (`translate_csv.py`, fork Argumentum `translate_game_rules.py`, moteur de traduction gated). Mapping complet Argumentum → CoursIA : [`docs/translation/argumentum-fork-mapping.md`](../../docs/translation/argumentum-fork-mapping.md).

## Workflow en 3 couches (T1 → T2 → T3)

| Couche | Script | Rôle | Statut |
|--------|--------|------|--------|
| **T1** | `extract_cells_to_csv.py` | Extrait les cellules des notebooks vers le CSV (langue pivot `fr`) | Livré |
| **T2** | `check_translation_sync.py` | Détecte le drift (source modifiée / trad éditée / cellule supprimée) | Livré (non-bloquant, CI) |
| **T3** | `translate_csv.py` | Traduit les cellules `text_fr` vers les 7 langues cibles (`text_<lang>` + `hash_<lang>`) | Moteur livré ([#6976](https://github.com/jsboige/CoursIA/pull/6976)) + activation **env-controlled** (grain D [#10043](https://github.com/jsboige/CoursIA/issues/10043), umbrella [#10038](https://github.com/jsboige/CoursIA/issues/10038)) : gate `TRANSLATE_ENABLED` (off par défaut) + `--dry-run` défaut + cap `--max-cells`. Premier `--apply` réel = mandat user (clé API env, [#6949](https://github.com/jsboige/CoursIA/issues/6949)) |

## Issue #6949 — Status de clôture (2026-07-22, c.757)

**Issue #6949 — fork Argumentum vers CoursIA (T1/T2 + T3 gated) — CLOSED (livrable court-terme expédié).**

Les deux PRs annoncées dans le scope de l'issue (#6949 § « 2 PRs ») sont MERGED sur `main` :

| PR | Commit merge | Livrable |
|----|--------------|----------|
| [#6976](https://github.com/jsboige/CoursIA/pull/6976) | `84ba7ac70` | `scripts/translation/translate_csv.py` — moteur T3 fork Argumentum, **14 tests**, `ENABLED=False` + `--dry-run` (double garde, activation après GO user) |
| [#6980](https://github.com/jsboige/CoursIA/pull/6980) | `fb9bff827` | `docs/translation/argumentum-fork-mapping.md` + README T3 status — justification fork vs laisser, mapping schéma Argumentum → CoursIA, lessons gpt-5.5 |

Travaux d'harmonisation shipped post-issue (PRs additionnelles non-comptées dans le scope original mais traçables à #6949) :

- [#7615](https://github.com/jsboige/CoursIA/pull/7615) — provider-keys test env-hermetic (secrets hygiene, leçon pool args).
- [#7714](https://github.com/jsboige/CoursIA/pull/7714) — verdict `WRONG_SCRIPT` (5e classe Argumentum alignée, c.734).
- [#7731](https://github.com/jsboige/CoursIA/pull/7731) — verdict `FR_CONTAM` (4e classe Argumentum alignée, c.738).

**Hors-scope explicite** (gated) :
- **Activation T3** — le **mécanisme** (gate `TRANSLATE_ENABLED` env, cap `--max-cells`, dégradation propre, cache `src_hash`) est livré par le grain D [#10043](https://github.com/jsboige/CoursIA/issues/10043) de l'umbrella [#10038](https://github.com/jsboige/CoursIA/issues/10038) ; le moteur reste **gated** (off par défaut). Le **premier run `--apply` réel** = mandat user (clé `OPENAI_API_KEY` env + GO), déclencheur Phase 1 de l'épic [#1650](https://github.com/jsboige/CoursIA/issues/1650) : la pre-flight account (coût API prod, choix LLM prod, stratégie de quota) sort du périmètre d'une PR de code.
- **T4 — re-import CSV → notebooks traduits** (papermill `--language <lang>`) — travail post-activation, dépendant du retour d'expérience du premier run T3 réel.

Cible de revue cross-doc (à matérialiser au merge de la PR de clôture c.757) : `docs/translation/argumentum-fork-mapping.md` porte la même déclaration de clôture.

## Schéma CSV (ratified #4957 §1)

`translations/<famille>/<série>.csv` — une ligne par cellule de notebook :

```
notebook, cell_id, cell_type, src_lang, src_hash,
text_fr, text_en, text_es, text_ar, text_fa, text_zh, text_ru, text_pt,
hash_fr, hash_en, hash_es, hash_ar, hash_fa, hash_zh, hash_ru, hash_pt
```

- `cell_id` = id nbformat stable (cellules sans id sont ignorées)
- `src_hash` = sha256(16) du texte normalisé (rstrip/ligne + strip newline terminal → pas de faux-drift cosmétique)
- Colonnes pivot (`fr`) remplies à l'extraction T1 ; colonnes cibles remplies par le moteur Argumentum en T3
- Le couple `(src_hash, hash_<lang>)` détecte le drift dans les **deux sens**

## extract_cells_to_csv.py (T1)

```bash
# Extraire le CSV initial d'une série (langue pivot fr, #1650 Phase 0.5)
python scripts/translation/extract_cells_to_csv.py MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/ \
    -o translations/symbolicai/argumentanalysis.csv

# Un seul notebook (POC / review du schéma)
python scripts/translation/extract_cells_to_csv.py notebook.ipynb -o poc.csv
```

Exclut `_output.ipynb` (sorties Papermill) et `_agent.ipynb` (auto-générées). Déterministe (re-extract byte-identique).

## check_translation_sync.py (T2)

Détecte le drift entre les notebooks courants et le CSV. **Non-bloquant** (mode CI `--check` : exit 0 même si drift ; le rapport va sur stderr + JSON stdout). Verdicts :

| Verdict | Sens |
|---------|------|
| `IN_SYNC` | src_hash et hash_<lang> matchent les notebooks courants |
| `SRC_DRIFT` | le notebook source a bougé depuis la dernière synchro → retraduction requise |
| `TRAD_DRIFT` | une traduction a été éditée à la main sans repercussion sur le CSV |
| `MISSING_LANG` | le notebook `xxx_<lang>.ipynb` n'existe plus alors qu'un hash était déposé |
| `ORPHAN_ROW` | la ligne CSV référence un `cell_id` absent du notebook source (cellule supprimée) |
| `FR_CONTAM` | la traduction `xxx_<lang>.ipynb` est **identique au source fr** (non traduite, français leaké) — Argumentum 5-classes (4e), garde `len>=4` (#6949) |

```bash
# Vérifier un CSV (exit 1 si drift)
python scripts/translation/check_translation_sync.py translations/symbolicai/argumentanalysis.csv

# Vérifier tous les CSV (mode CI non-bloquant, exit 0)
python scripts/translation/check_translation_sync.py translations/ --check
```

En phase POC (T1, seule la colonne pivot est remplie), le script ne remonte que du `SRC_DRIFT` éventuel ; l'absence de traductions déposées n'est pas un drift (c'est l'état attendu pré-T3). Le pivot (`fr`) étant le notebook source lui-même, sa cohérence est couverte par `SRC_DRIFT` — pas de faux `MISSING_LANG` sur le pivot.

**Advisory resync-only** (`scripts/translation/check_resync_only.py`, #6949 second half) : un PR qui ne touche QUE `translations/**/*.csv` ET n'ajoute aucun contenu `text_<lang>`/`hash_<lang>` (lang ∈ {en,es,ar,fa,zh,ru,pt}) est signalé `::notice` non-bloquant (cf [ruling coordinateur 2026-07-28](https://github.com/jsboige/CoursIA/issues/6949#issuecomment-2328497962) — « plus de PR resync-only jusqu'au GO moteur »). Le pivot `text_fr`/`hash_fr` reste autorisé (but légitime du resync).

**Harmonisation taxonomie Argumentum (#6949)** : ce script couvre désormais 4 des 5 classes de drift du fork `multilingual-drift-audit.py` — `MISSING`/`ORPHAN` (MISSING_LANG/ORPHAN_ROW), `WRONG_SCRIPT` (script Unicode attendu absent, c.734 #7714), `FR_CONTAM` (c.738). La 5e classe `COGNATE` (noms propres / faux-amis légitimement répétés, `kind == "name"`, **informationnelle** — hors `total_drift` dans le fork) est **N/A** par construction : notre modèle est cell-based (pas de distinction name/prose).

## translate_csv.py (T3) et ses modules

`translate_csv.py` est la ligne de commande de la couche T3. Depuis #35372, le fournisseur Anthropic s'y ajoute et le moteur se lit en cinq modules :

| Module | Rôle |
|--------|------|
| `translate_csv.py` | ligne de commande : plan, gate (`TRANSLATE_ENABLED` + `--apply` + clé), passe unitaire OpenAI ou Anthropic |
| `translate_prompts.py` | consignes de traduction et budget de sortie, communs à la passe unitaire et au lot |
| `translate_rows.py` | contrat des lignes CSV : schéma, empreinte, lecture / écriture, lignes `verbatim` |
| `translate_batch.py` | dépôt d'un lot API Batch, relève de ses résultats et pose sur le CSV |
| `anthropic_provider.py` | transport Anthropic (Messages API, Batch API) et compteur de dépense |
| `check_code_translation.py` | contrôle mécanique des cellules de code traduites (Python par `ast`, autres langages par lexeur) |

Le contrat de `translate_csv.py` (schéma, empreinte, I/O, noms de langues) reste réexporté par lui : ses importateurs ne changent pas.

### Fournisseur Anthropic et API Batch (#35372)

- **Clé** : `ANTHROPIC_API_KEY`, lue dans l'environnement seul. **Adresse** : constante explicite `https://api.anthropic.com` — la variable `ANTHROPIC_BASE_URL` de l'environnement n'est jamais lue. **Modèle** : `claude-haiku-5-5` (`--model` pour un autre).
- **Gate** : celle de la voie OpenAI, sans changement (`TRANSLATE_ENABLED` + `--apply` + clé).
- **Lot** : `--batch submit --apply` dépose un lot et s'arrête (appel payant, gate) ; `--batch status` lit son état ; `--batch collect` relève les résultats et les pose sur le CSV (hors gate, clé requise, rien n'est repayé). L'état du lot est `<csv>.batch-state.json` (`--batch-state`).
- **Relève** : une réponse n'est posée que si elle est entière (`stop_reason == end_turn`) et si sa ligne unique est retrouvée par `(notebook, cell_id)` avec le `src_hash` et le type de cellule du dépôt. Une identité dupliquée suspend la relève ; pour une ligne présente dont la source correspond encore, un type modifié ou un ancien état sans type attesté la suspend aussi avant tout accès au lot. Les lignes absentes ou de source modifiée sont comptées en échec sans bloquer les autres. L'état et les résultats payés du lot suspendu sont conservés pour une reprise après vérification. Le lot n'est marqué relevé qu'après l'écriture du CSV : une relève interrompue se rejoue et le lot payé n'est compté qu'une fois. Un nouveau lot ne remplace jamais un lot non relevé.
- **Coupures** : l'état d'intention du dépôt (`status: submitting`, sans `batch_id`) est écrit avant l'appel payant ; un arrêt entre le dépôt et l'écriture de l'identifiant refuse un second dépôt au lieu de payer deux lots (le lot se retrouve par `GET /v1/messages/batches`, son identifiant s'écrit dans l'état). Le lot est inscrit dans `billed_batches` du compteur avant `save_spend` : une relève coupée entre le compteur et l'état ne refacture pas le lot.
- **Compteur de dépense** : `<csv>.spend.json` (`--spend-file`) cumule appels, jetons entrée / sortie et coût USD estimé. Un compteur illisible suspend la passe. `--max-cost-usd` arrête la passe unitaire après un appel ou interdit un nouveau lot si le seuil est déjà atteint : **ce n'est pas un plafond garanti**, un appel ou un lot entier peut le dépasser. Refusé sur la voie OpenAI, dont l'usage n'est pas converti en USD.
- **Barème** : Haiku 5.5 coûte par défaut 0,10 / 0,50 USD par million de jetons d'entrée / sortie ; au-delà de 100 000 jetons d'entrée par requête, ces tarifs sont multipliés par cinq. Source : [tarifs Anthropic](https://platform.claude.com/docs/en/about-claude/pricing), relevé le 30 décembre 2026 ; un lot est compté à moitié prix. Les options `--price-in` et `--price-out` fixent chacune un tarif constant, y compris au-delà du seuil ; un autre modèle exige les deux tarifs explicites. Le cache écrit est estimé au tarif une heure. Cette estimation n'est pas une facture.
- `<csv>.spend.json` et `<csv>.batch-state.json` sont ignorés par Git.

```bash
python scripts/translation/translate_csv.py --csv x.csv --provider anthropic --apply --max-cost-usd 5   # Messages API
python scripts/translation/translate_csv.py --csv x.csv --batch submit                                # essai à blanc : ni clé ni gate
python scripts/translation/translate_csv.py --csv x.csv --batch submit --apply                        # lot déposé, puis arrêt (gate)
python scripts/translation/translate_csv.py --csv x.csv --batch status                                # état du lot
python scripts/translation/translate_csv.py --csv x.csv --batch collect                               # relève : ne repaie rien
```

Limite connue : un plan vide ne dépose rien et n'écrit rien ; les lignes `verbatim` d'un CSV qui n'a plus aucune cellule à traduire reçoivent leurs copies par la passe unitaire (`--provider anthropic --apply`).

Tests : `scripts/translation/tests/test_anthropic_provider.py` (fournisseur, compteur, passe unitaire) et `scripts/translation/tests/test_translate_batch.py` (lot), sans réseau.

### Cellules de code (`--include-code`)

Les cellules `cell_type == "code"` ne reçoivent plus la consigne du texte : `translate_prompts.code_messages` ne demande de traduire que les commentaires et les chaînes affichées (`print`, `display`, `Console.WriteLine`, `println!`, docstrings) et interdit de toucher à la logique, aux identifiants, aux clés de données, aux chaînes non affichées, aux directives (`#r "nuget: ..."`…) et aux trous d'interpolation. Le sélecteur `messages_for(cell_type, ...)` choisit la consigne, dans la passe unitaire comme au dépôt d'un lot.

**Restriction temporaire :** seules les cellules des carnets au suffixe `-Python` sont admises dans un plan ou un dépôt ; C#, Rust, Lean et les familles inconnues provoquent une erreur avant tout appel. Un lot déjà déposé qui contient une cellule refusée dont la source correspond encore n'est pas relevé et son état reste intact. Le suffixe est une déclaration, pas une preuve du noyau réel.

Avant écriture dans le CSV, la garde `check_code_translation` compare les arbres Python normalisés et conserve les chaînes hors positions affichables. Elle ne prouve pas le sens des chaînes affichées : une unité peut notamment changer ; une revue humaine reste nécessaire. La CLI expose aussi un lexeur pour d'autres langages, dont le résultat ne garantit pas la préservation sémantique. Elle compare deux notebooks ou le CSV pivot :

```bash
python scripts/translation/check_code_translation.py --before avant.ipynb --after apres.ipynb
python scripts/translation/check_code_translation.py --csv pivot.csv --lang auto --to en
```

Exit 0 si tout est conforme, 1 sinon, 2 si usage ou entrée invalide. Tests : `scripts/translation/tests/test_check_code_translation.py`, sans réseau.

## remap_renamed_notebooks.py (rattachement des carnets déplacés, #30716)

Les CSV rattachent chaque ligne à un **chemin complet de carnet**. La réorganisation des séries (#29556, #28764) déplace beaucoup de carnets ; les CSV ne suivent pas, et les traductions faites pointent alors vers des chemins disparus.

| Mode | Effet |
|------|-------|
| défaut (`--base` / `--head`) | détecte les renommages (`git diff -M --name-status <base>...<head>`), réécrit la colonne `notebook` des lignes concernées, déplace le jumeau `_<lang>.ipynb` resté en place |
| `--repair-main` | rattache les orphelins **déjà présents** : par renommage trouvé dans l'historique, ou par **preuve par identifiants de cellule** (le `cell_id` est l'identifiant stable nbformat : il survit à un déplacement) |

```bash
# Mesure seule (rien n'est écrit)
python scripts/translation/remap_renamed_notebooks.py --repair-main

# Application
python scripts/translation/remap_renamed_notebooks.py --base origin/main --apply
```

Règles :

- **Sec par défaut** : `--apply` est requis pour écrire.
- **Tout ou rien** : un fichier dont le round-trip CSV n'est pas **byte-identique** est refusé, et le refus porte sur l'ensemble — rien n'est écrit.
- **Rien n'est deviné** : un orphelin n'est rattaché que par une preuve (renommage d'historique, ou identifiants de cellule partagés avec un **unique** carnet courant). Deux carnets se partageant ces identifiants = carnet découpé : l'orphelin est listé avec sa cause, non tranché.

**État au 22/12/2026** (grain 3, #30716) : le résidu mesuré sur `origin/main` a été traité **par ligne**, preuve `cell_id` + `src_hash` courant (canonique par chaîne de renommages quand plusieurs carnets portent le `cell_id`) ; les lignes sans candidat ont été retirées dans un commit séparé, liste nominative sur l'issue. Cette mesure décrit la tête du 22/12 : un déplacement ou une fusion ultérieurs peut recréer des chemins orphelins. **Aucun chiffre figé ici** : l'état d'une tête donnée se reproduit par `python scripts/translation/remap_renamed_notebooks.py --repair-main --json` (rapport par carnet et par CSV, avec cause). Les renommages de schéma (ex. `App-1-NQueens` → `App-01-NQueens-Python`) ne sont pas des renommages git, l'historique ne les voit pas — la preuve par identifiant de cellule les rattache.

Tests : `scripts/translation/tests/test_remap_renamed_notebooks.py`.

## CI

**Sens retour dépôt de langue → hub** (`sync_csv_from_twin.py`, mode « PR entière », Epic #29530) : `--twin-root <CoursIA-<lang>> --pivot-root <hub> [jumeaux | --changed liste] [--apply]` parcourt les jumeaux `_<lang>.ipynb` modifiés, retrouve leur pivot (suffixe retiré) et le CSV qui les référence (`translations/**/*.csv`, colonne `notebook`, chemin complet). Verdicts par cellule : `ALIGNED` (markdown corrigé, pivot inchangé), `PIVOT_DRIFT` (pivot modifié depuis la génération, rien écrit, décision humaine), `CODE_DIFF` (cellule de code différente du pivot : jamais recopiée, portage manuel ; l'organe ne distingue pas encore une traduction du code d'une correction de fond), `TWIN_ONLY_CELL` ; par carnet : `NO_CSV`. Sec par défaut ; `--apply` écrit les CSV du lot en tout-ou-rien (un round-trip non byte-identique refuse tout). Le mode un couple (`--csv/--pivot/--twin`) est inchangé.

Le workflow `.github/workflows/translation-drift.yml` tourne sur les PR touchant les notebooks ou `translations/` : il exécute `check_translation_sync.py --check` et surface le drift sous forme d'annotation `notice` (non-bloquant, read-only — même philosophie que `catalog-drift.yml`). La resync elle-même (T3) n'est JAMAIS auto-commitée en CI : elle est proposée par la détection et exécutée manuellement par un agent (moteur Argumentum, #4957 §3).

## generate_localized_repo.py (dépôts localisés, Epic #29530)

Construit l'arbre d'un dépôt de langue `CoursIA-<lang>` **hors du hub**, en rendant chaque notebook du périmètre par T4 (`render_notebook.render`, importé) et en copiant les ressources non traduites (`MyIA.AI.Notebooks/` hors `.ipynb`, `docker-configurations/`, `LICENSE`, `THIRD_PARTY_NOTICES.md`). Le harnais (`.claude/`, scripts de coordination, CSV) n'y entre pas. Plan complet : `docs/reference/localized-repos-generation-plan.md` (livré par une PR séparée de l'Epic).

```bash
# Dry-run (défaut) : rapport de couverture par série et coût d'une génération complète
python scripts/translation/generate_localized_repo.py --lang en

# Écriture réelle, cible HORS du hub ; rapport JSON dans un fichier
python scripts/translation/generate_localized_repo.py --lang en --out D:/tmp/CoursIA-en --report rapport.json
```

Règles :

- **Il ne traduit pas.** Un notebook dont une cellule markdown n'a pas de `text_<lang>` est sauté avec le motif `missing_translation` et ses cellules manquantes sont comptées (seuil 100 %, même borne que `--min-coverage 1.0` de T4). Traduire est le travail de T3.
- **Refus (exit 2, rien n'est écrit)** : `--out` ou `--report` à l'intérieur du hub, langue hors `TARGET_LANGS` ou sans colonne `text_<lang>` dans aucun CSV, contrôle `check_perimeter.py` en échec.
- **Jamais** de réseau, de moteur LLM, de `git init`, ni d'écriture dans le hub.
- Motifs de saut : `lang_out_of_perimeter`, `source_missing`, `missing_translation`, `orphan_rows` (T4 refuse le rendu), `source_is_twin`, `render_error`.
- Le rapport (JSON sur stdout avec `--json`, ou dans `--report`) porte par série : carnets référencés, dans le périmètre, rendus, sautés par motif, cellules sans traduction ; et globalement : nombre d'exécutions de rendu, fichiers à copier, temps écoulé.

**Gabarits contributeur** (fille 7 de l'Epic, circuit décrit dans [`docs/reference/localized-repos-contribution-circuit.md`](../../docs/reference/localized-repos-contribution-circuit.md)) : l'organe émet `CONTRIBUTING.md` et `AGENTS.md` à la racine du dépôt de langue, copiés depuis `scripts/translation/templates/child-repo/`. Ils disent au contributeur — et à son assistant — que la prose et le code traduit se corrigent dans l'édition, qu'une correction de fond du code (formule, paramètre, cellule cassée) se fait au pivot français, et qu'un nouveau carnet s'adopte au hub avant d'être traduit. Un gabarit absent **refuse** la génération en mode écriture (`--out` : exit 2, rien n'est écrit) ; en dry-run, il est annoncé dans le rapport (champ `templates_missing`, ligne `gabarits absents (non emis)`) sans interrompre l'exécution. Le rapport les annonce séparément du décompte des fichiers copiés (champ `templates`).

## Voir aussi

- Issue [#4957](../../../issues/4957) — design de l'infrastructure (schéma, sémantique drift, séquencement T0→T3)
- Epic [#1650](../../../issues/1650) — traduction multilingue du dépôt
