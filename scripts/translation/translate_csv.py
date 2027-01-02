#!/usr/bin/env python3
"""T3 — Moteur de traduction des cellules de notebooks (FR source -> 7 langues cibles).

FORK depuis Argumentum `tools/dnn_i18n/translate_game_rules.py` (gpt-5.5, 193 LOC,
commit submodule 7e72f3e5d), adapte au schéma CSV CoursIA (Epic #4957 / #1650).
Voir issue #6949 (PR #2/2) pour le mapping Argumentum -> CoursIA et la motivation
(arrêt des resync CSV "dans le vide" : sans ce moteur, les PRs de drift T1/T2
produisent 0 cellule traduite en 7 langues cibles).

Couches : T1 (extract_cells_to_csv.py) + T2 (check_translation_sync.py) sont
livrées ; ce script est la couche T3 (gated). Il lit un CSV `translations/<famille>/
<série>.csv`, traduit les cellules `text_fr` vers les langues cibles dont la colonne
`text_<lang>` est vide, et réécrit le CSV avec `text_<lang>` + `hash_<lang>` cohérent
avec T2 (hash_<lang> = cell_hash(text_<lang>), même normalize que T1/T2).

Sécurité (HARD) :
  - `ENABLED` contrôlé par la variable d'environnement `TRANSLATE_ENABLED`
    (`1`/`true`/`yes`/`on`). Défaut : inactif. Même avec `--apply`, le moteur
    refuse d'appeler l'API tant que `TRANSLATE_ENABLED` n'est pas activé. Triple
    gate : `TRANSLATE_ENABLED=1` (env, CI-callable sans monkeypatch — grain D
    #10043) + --apply + clé env. Fini l'activation in-memory par importlib (#10032).
  - `--dry-run` est le mode défaut (no API, no mutation) : imprime le plan de
    traduction (cellules markdown x langues = N appels).
  - Les clés API viennent UNIQUEMENT de l'environnement (`OPENAI_API_KEY`,
    `OPENROUTER_API_KEY` optionnel). Aucun littéral, aucun fichier `.keys/`,
    aucun `os.getenv("KEY", "<défaut>")` (secrets-hygiene.md règle 1-3).

Fournisseur Anthropic et API Batch (#35372, étape 1) :
  - `--provider anthropic` : Messages API, clé ANTHROPIC_API_KEY (env seule),
    adresse explicite https://api.anthropic.com (la variable ANTHROPIC_BASE_URL
    de l'environnement n'est jamais lue), modèle claude-haiku-5-5 ;
  - `--batch submit|status|collect` : lot facturé à moitié prix. Le moteur
    dépose le lot puis s'arrête ; la relève lit ses résultats sans rien
    repayer. Appel payant : même gate (`TRANSLATE_ENABLED` + `--apply`) ;
  - `--spend-file` / `--max-cost-usd` : jetons facturés (entrée, sortie) et
    coût USD tenus dans un fichier JSON, arrêt au plafond ;
  - une réponse n'est posée que si elle est entière (`stop_reason == end_turn`).

Modules : `anthropic_provider.py` (transport, lot, compteur de dépense),
`translate_prompts.py` (consignes, budget de sortie — lues aussi par l'API
Batch), `translate_batch.py` (dépôt, relève d'un lot et pose de ses réponses),
`translate_rows.py` (contrat des lignes CSV : schéma, empreinte, I/O, lignes
`verbatim`).

gpt-5.5 specifics (verified Argumentum #499 pilot, 2026-06-16) :
  - Pas de `temperature` (HTTP 400 sur reasoning models).
  - `max_completion_tokens` (PAS `max_tokens`), floor 1500 / cap 8000, sized au
    champ. `reasoning_effort=low`.
  - OpenAI direct en primaire, OpenRouter en fallback 401/429.

Usage :
  python translate_csv.py --csv translations/iit/iit.csv                  # dry-run plan
  python translate_csv.py --csv x.csv --smoke                              # dry-run 1 cell x 7 langs
  python translate_csv.py --csv x.csv --lang en                            # dry-run 1 langue
  python translate_csv.py --csv x.csv --apply                              # GATED (TRANSLATE_ENABLED inactif) -> no-op
  # (activation : TRANSLATE_ENABLED=1 + OPENAI_API_KEY env + --apply ; CI-callable)
  python translate_csv.py --csv x.csv --apply --max-cells 50               # cap dur : 50 traductions max/passe
  # Fournisseur Anthropic et API Batch (#35372) — même gate que ci-dessus :
  python translate_csv.py --csv x.csv --provider anthropic --apply             # Messages API
  python translate_csv.py --csv x.csv --batch submit --apply --max-cost-usd 5  # lot déposé, puis arrêt
  python translate_csv.py --csv x.csv --batch status                            # état du lot (hors gate)
  python translate_csv.py --csv x.csv --batch collect                           # relève : ne repaie rien
"""
import argparse
import json
import os
import sys
import tempfile
import time
import urllib.error
import urllib.request
from pathlib import Path

# Sibling import: ``check_perimeter`` owns the SINGLE source of truth for the
# ordered target-language universe (#10109). This script's directory is on
# ``sys.path`` when run as ``python scripts/translation/translate_csv.py``;
# the explicit insert also covers ``python -m`` and pytest invocation.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_code_translation import (  # noqa: E402
    compare_code_cell, detect_code_language, language_from_notebook,
    require_supported_code_row,
)
from check_perimeter import TARGET_LANGS  # noqa: E402
from anthropic_provider import (  # noqa: E402
    ANTHROPIC_BASE_URL, DEFAULT_MODEL as ANTHROPIC_DEFAULT_MODEL,
    DEFAULT_PRICE_IN_USD_PER_MTOK, DEFAULT_PRICE_OUT_USD_PER_MTOK, KEY_MISSING,
    STOP_REASON_COMPLETE, anthropic_key, call_messages, cap_reached, load_spend, record_usage,
    resolve_prices, save_spend, validate_usage,
)
from translate_batch import run_batch_cli  # noqa: E402
# LANG_NAMES est réexporté : il restait l'API de ce module pour les noms affichés.
from translate_prompts import (  # noqa: E402,F401
    LANG_NAMES, code_messages, markdown_messages, max_tokens_for, messages_for,
)
# Contrat des lignes CSV (schéma, empreinte, I/O, lignes verbatim) : sorti de
# ce module, réexporté.
from translate_rows import (  # noqa: E402,F401
    CSV_COLUMNS, VERBATIM_POLICY, cell_hash, load_csv, normalize, verbatim_copies, write_csv,
)

# ----------------------------------------------------------------------------
# Gate de sécurité (HARD). Inactif par défaut ; activé par la variable
# d'environnement TRANSLATE_ENABLED (grain D #10043). CI-callable sans
# monkeypatch : `TRANSLATE_ENABLED=1 python translate_csv.py --csv x --apply`.
# Triple gate : env flag + --apply + clé API env. GO user = umbrella #10038.
# ----------------------------------------------------------------------------
class SpendPersistenceError(RuntimeError):
    """Une réponse potentiellement facturée n'a pas pu être enregistrée."""


class CodeTranslationError(ValueError):
    """La traduction d'une cellule de code a été refusée par la garde."""


_TRUTHY = ("1", "true", "yes", "on")


def _enabled_from_env() -> bool:
    """Lit la gate d'activation depuis l'env (TRANSLATE_ENABLED). Défaut : off.

    Résout le cran de sûreté posé pendant le développement (ENABLED=False en
    source) en une activation CI-callable sans monkeypatch : la CI positionne
    ``TRANSLATE_ENABLED=1`` dans son env, au lieu d'éditer la source en mémoire
    via ``importlib`` (workaround de #10032, désormais inutile).
    """
    return os.getenv("TRANSLATE_ENABLED", "").strip().lower() in _TRUTHY


ENABLED = _enabled_from_env()

# The 7 target languages, in the canonical order owned by ``check_perimeter``
# (#10109). A local divergent copy previously listed ``en ru pt es ar fa zh``
# -- a permutation that silently swaps translations the moment any positional
# access traverses it. Consume the single source instead.
TARGETS = list(TARGET_LANGS)

# Modèle + endpoints par défaut (overridable via --model / --base-url / env).
DEFAULT_MODEL = os.environ.get("TRANSLATE_MODEL", "gpt-5.5")
DEFAULT_BASE_URL = os.environ.get("OPENAI_BASE_URL", "https://api.openai.com/v1")
OPENROUTER_BASE_URL = "https://openrouter.ai/api/v1"
OPENROUTER_MODEL = os.environ.get("TRANSLATE_MODEL_OPENROUTER", "openai/gpt-5.5")


# ----------------------------------------------------------------------------
# Appel LLM — fork de Argumentum call_chat. Clés env uniquement.
# ----------------------------------------------------------------------------
def _provider_keys() -> list[tuple[str, str, str]]:
    """Construit la liste des providers (model, key, base_url) depuis l'environnement.

    Primaire OpenAI (OPENAI_API_KEY). Fallback OpenRouter (OPENROUTER_API_KEY)
    si présent. Aucune clé -> liste vide (l'appelant lèvera une erreur claire).
    """
    providers = []
    k = os.getenv("OPENAI_API_KEY")
    if k:
        providers.append((DEFAULT_MODEL, k, DEFAULT_BASE_URL))
    k2 = os.getenv("OPENROUTER_API_KEY")
    if k2:
        providers.append((OPENROUTER_MODEL, k2, OPENROUTER_BASE_URL))
    return providers


def call_chat(messages, model, key, base_url, max_tokens, reasoning_effort="low", timeout=240):
    """Appel Chat Completions. Retourne (content, dt, reasoning_tokens).

    gpt-5.5 : pas de `temperature`, `max_completion_tokens` (pas `max_tokens`),
    `reasoning_effort=low`. Fork direct de Argumentum (verified #499 pilot).
    """
    body = {"model": model, "messages": messages, "max_completion_tokens": max_tokens}
    if reasoning_effort:
        body["reasoning_effort"] = reasoning_effort
    data = json.dumps(body).encode("utf-8")
    req = urllib.request.Request(
        base_url.rstrip("/") + "/chat/completions",
        data=data,
        headers={"Authorization": "Bearer " + key, "Content-Type": "application/json"},
    )
    t0 = time.time()
    with urllib.request.urlopen(req, timeout=timeout) as r:
        resp = json.loads(r.read())
    dt = time.time() - t0
    content = resp["choices"][0]["message"]["content"]
    rt = resp.get("usage", {}).get("completion_tokens_details", {}).get("reasoning_tokens", 0)
    return content, dt, rt


def _check_code_cell(fr_text: str, out: str, cell_type: str, notebook: str = "") -> None:
    """Garde mécanique des cellules de code (#35372, étape 2).

    Lève ``ValueError`` avec le premier écart si la traduction change la
    logique, les noms ou les clés de données : la cellule reste à traduire
    et rien n'est écrit, comme pour une réponse tronquée. La langue vient
    d'abord du suffixe de famille du carnet, puis de l'heuristique du texte.
    """
    if cell_type != "code":
        return
    lang = language_from_notebook(notebook) or detect_code_language(fr_text)
    ok, errors = compare_code_cell(lang, fr_text, out)
    if not ok:
        raise CodeTranslationError(f"contrôle des cellules de code refusé : "
                         f"{errors[0] if errors else 'écart inconnu'} "
                         f"— cellule laissée à traduire")


def translate_markdown(fr_text, target_lang, model, key, base_url,
                       max_tokens_cap=8000, max_tokens_floor=1500,
                       cell_type="markdown"):
    """Traduit une cellule markdown FR vers une langue cible. Retourne (html, dt, rt).

    Prompt adapté d'Argumentum (HTML prose) -> markdown pédagogique CoursIA :
    préserve fences de code, inline code, math ($...$), structure markdown
    (headings, listes, liens). Rendu natif dans la langue cible (Cyrillic / CJK /
    arabe). Le code lui-même n'est PAS traduit (seul le prose markdown l'est).
    Consignes et budget de sortie : `translate_prompts` (communs à l'API Batch).
    """
    max_tokens = max_tokens_for(fr_text, max_tokens_cap, max_tokens_floor, cell_type)
    sys_msg, user_msg = messages_for(cell_type, fr_text, target_lang)
    msgs = [{"role": "system", "content": sys_msg}, {"role": "user", "content": user_msg}]
    return call_chat(msgs, model, key, base_url, max_tokens)


def translate_markdown_anthropic(fr_text, target_lang, model=None, key=None, base_url=None,
                                 max_tokens_cap=8000, max_tokens_floor=1500,
                                 cell_type="markdown"):
    """Traduit une cellule markdown FR par l'API Messages Anthropic. Retourne (texte, dt, usage).

    Mêmes consignes et même budget de sortie que ``translate_markdown``. Clé
    ANTHROPIC_API_KEY (env seule), adresse explicite : la variable
    ANTHROPIC_BASE_URL de l'environnement n'est jamais lue (#35372).
    ``usage`` porte les jetons facturés et le ``stop_reason`` de la réponse.
    """
    model = model or ANTHROPIC_DEFAULT_MODEL
    key = key or anthropic_key()
    if not key:
        raise ValueError(KEY_MISSING)
    max_tokens = max_tokens_for(fr_text, max_tokens_cap, max_tokens_floor, cell_type)
    sys_msg, user_msg = messages_for(cell_type, fr_text, target_lang)
    return call_messages(sys_msg, user_msg, model, key, max_tokens,
                         base_url or ANTHROPIC_BASE_URL)


# ----------------------------------------------------------------------------
# Plan de traduction — cellules éligibles.
# ----------------------------------------------------------------------------
def translation_plan(rows, langs, include_code=False, drifted=None):
    """Yield (row_index, lang) pour chaque cellule éligible x langue cible.

    Éligibilité (filtres cumulatifs) :
      - cell_type == 'markdown' (ou 'code' si include_code) ;
      - text_fr non vide ;
      - **soit** ``text_<lang>`` vide (cible à produire — sert aussi de cache/resume),
        **soit** ``(row_index, lang) in drifted`` (source FR modifiée depuis
        l'extraction CSV, le contenu cible existant est périmé et doit être
        régénéré — goulot d'intégration T3 ↔ T2 #10287).

    Args:
        rows: lignes CSV chargées (DictReader).
        langs: liste des langues cibles.
        include_code: inclure les cellules ``code`` (defaut False).
        drifted: ``None`` (comportement legacy : cible vide uniquement) ou
            ``set[(int, str)]`` de paires ``(row_index, lang)`` dont la source
            FR a dérivé. Computé par l'appelant (qui a accès au disque) via
            ``compute_drift_from_notebooks()`` — la fonction reste **pure**,
            pas d'I/O notebook ici (acceptance #10287 critère 2).

    Yields:
        ``(row_index, lang)`` — tuples éligibles.
    """
    for i, row in enumerate(rows):
        ctype = row.get("cell_type", "")
        if ctype == "code" and not include_code:
            continue
        if ctype not in ("markdown", "code"):
            continue
        fr = row.get("text_fr", "")
        if not fr.strip():
            continue
        # #10326 preserve-verbatim: a row marked ``verbatim`` is never eligible,
        # even if its target is empty -- the source FR IS the deliverable for
        # every lang (literary citation, idiomatic example, prompt to reproduce).
        # Short-circuit BEFORE the target_empty/drifted test so an empty verbatim
        # target is not sent to the LLM on the first pass.
        if row.get("translate_policy", "").strip() == VERBATIM_POLICY:
            continue
        for lang in langs:
            target_empty = not row.get(f"text_{lang}", "").strip()
            if target_empty or (drifted is not None and (i, lang) in drifted):
                require_supported_code_row(row)
                yield i, lang


def compute_drift_from_notebooks(rows, repo_root=None):
    """Identifie les row indices dont le ``src_hash`` ne match plus la source FR courante.

    Lit les ``.ipynb`` référencés par les lignes du CSV, compare
    ``cell_hash(cell_source_fr_actual)`` au ``row["src_hash"]`` extrait. Retourne
    les indices dont le hash diffère (= « SRC_DRIFT » au sens T2). Une lecture
    manquante ou un JSON cassé est traitée comme **non-drift** (skip défensif,
    comme ``check_translation_sync.py`` T2) — la vérité disque prime, l'absence
    d'info ne déclare pas un drift.

    Args:
        rows: lignes CSV chargées.
        repo_root: racine du dépôt. ``None`` → auto-détection via le chemin
            CSV (le repo contient ``scripts/translation/translate_csv.py``).

    Returns:
        ``set[int]`` — indices des lignes dont la source FR a dérivé.
    """
    if repo_root is None:
        repo_root = _detect_repo_root(rows)
    if repo_root is None:
        return set()

    # Cache (path, cell_id) -> source FR pour éviter de relire N fois le même notebook.
    notebook_cache: dict[tuple[str, str], str | None] = {}

    drifted_indices: set[int] = set()
    for i, row in enumerate(rows):
        csv_src_hash = row.get("src_hash", "").strip()
        if not csv_src_hash:
            # Pas de hash d'extraction → T2 ne peut pas conclure, on ne déclare pas drift.
            continue
        nb_rel = row.get("notebook", "").strip()
        cell_id = row.get("cell_id", "").strip()
        if not nb_rel or not cell_id:
            continue
        key = (nb_rel, cell_id)
        if key not in notebook_cache:
            notebook_cache[key] = _read_cell_source(nb_rel, cell_id, repo_root)
        actual = notebook_cache[key]
        if actual is None:
            continue  # cellule introuvable → skip défensif, pas drift
        if cell_hash(actual) != csv_src_hash:
            drifted_indices.add(i)
    return drifted_indices


def _detect_repo_root(rows) -> Path | None:
    """Détecte la racine du dépôt (contenant ``scripts/translation/``).

    On cherche d'abord depuis ``cwd``, puis en remontant les ancêtres (cas
    worktree où ``cwd`` peut être n'importe où). ``rows`` est conservé dans la
    signature pour permettre un affinement futur (chemin absolu d'un notebook
    comme heuristique) — aujourd'hui cwd suffit.
    """
    del rows  # noqa: F811 - unused parameter kept for future heuristic
    cwd = Path.cwd()
    if (cwd / "scripts" / "translation").is_dir():
        return cwd
    for ancestor in cwd.parents:
        if (ancestor / "scripts" / "translation").is_dir():
            return ancestor
    return None


def _read_cell_source(notebook_rel: str, cell_id: str, repo_root: Path) -> str | None:
    """Lit le source FR actuel d'une cellule depuis son notebook. None si KO.

    Lecture défensive : notebook introuvable, JSON cassé, cellule absente → None.
    On **ne lève pas** : T2 a le même comportement et l'absence d'info ne déclare
    pas un drift (cf acceptance #10287 — pas d'effet de bord silencieux sur
    ``text_<lang>``).
    """
    nb_path = repo_root / notebook_rel
    try:
        with open(nb_path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError):
        return None
    for cell in nb.get("cells", []):
        if cell.get("id") == cell_id:
            src = cell.get("source", "")
            if isinstance(src, list):
                return "".join(src)
            return src or ""
    return None


def write_unit_csv_safely(out_path, rows):
    """Écrit à côté de la cible et conserve le temporaire en cas d'échec."""
    directory = os.path.dirname(os.path.abspath(out_path))
    fd, temporary = tempfile.mkstemp(prefix=".unit-translate-", suffix=".csv", dir=directory)
    os.close(fd)
    try:
        write_csv(temporary, rows)
        with open(temporary, "rb+") as saved:
            os.fsync(saved.fileno())
        os.replace(temporary, out_path)
    except Exception:
        print(f"[write] écriture interrompue ; fichier temporaire conservé : {temporary}",
              file=sys.stderr)
        raise


def run_translations(rows, langs, include_code, out_path, smoke, limit=None, drifted=None,
                     provider="openai", model=None, spend_file=None, max_cost_usd=None,
                     price_in=None, price_out=None):
    """Exécute les traductions live (ENABLED doit être True). Mutate rows in place.

    Écrit le CSV incrémentalement après chaque cellule (resume-safe : un run
    interrompu reprend où il s'est arrêté grâce au cache text_<lang>).

    Args:
        drifted: ``set[(int, str)]`` — paires éligibles dont la source FR a
            dérivé. Si ``None``, comportement legacy (cible vide uniquement).
            Computé upstream dans ``main()`` via ``compute_drift_from_notebooks()``
            — ``run_translations`` reste pure sur le CSV (acceptance #10287).
        provider: ``"openai"`` (défaut, comportement inchangé) ou ``"anthropic"``
            (API Messages, clé ANTHROPIC_API_KEY, modèle claude-haiku-5-5).
        model: modèle du fournisseur anthropic (défaut : claude-haiku-5-5).
            Sans effet sur la voie OpenAI, qui lit ses constantes de module.
        spend_file: compteur de dépense JSON (jetons facturés + coût USD),
            fournisseur anthropic seul. Lu au début, réécrit après chaque appel.
        max_cost_usd: plafond de dépense cumulée ; la passe s'arrête dès que le
            compteur l'atteint (``None`` = pas de plafond). Fournisseur
            anthropic seul : l'usage OpenAI n'est pas converti en USD.
        price_in / price_out: barème USD par million de jetons (entrée, sortie).
    """
    extra_columns = {column for row in rows for column in row if column not in CSV_COLUMNS}
    if extra_columns:
        raise ValueError("colonnes non prises en charge : traduction suspendue pour préserver le CSV")
    if max_cost_usd is not None and provider != "anthropic":
        raise ValueError(
            "max_cost_usd vaut pour le fournisseur anthropic seul : l'usage OpenAI "
            "n'est pas converti en USD, un plafond serait sans effet.")
    if provider == "anthropic" and max_cost_usd is not None and not spend_file:
        raise ValueError("max_cost_usd exige un fichier de dépense ; aucun appel effectué")
    if provider == "anthropic":
        key = anthropic_key()
        if not key:
            raise ValueError(KEY_MISSING)
        selected_model = model or ANTHROPIC_DEFAULT_MODEL
        price_in, price_out, default_in, default_out = resolve_prices(
            selected_model, price_in, price_out)
        providers = [(selected_model, key, ANTHROPIC_BASE_URL)]
    else:
        providers = _provider_keys()
        if not providers:
            raise ValueError(
                "Aucune clé API trouvée. Définir OPENAI_API_KEY (et optionnellement "
                "OPENROUTER_API_KEY) dans l'environnement. Jamais de littéral inline "
                "(secrets-hygiene.md).")
    spend = load_spend(spend_file) if (provider == "anthropic" and spend_file) else None

    plan = list(translation_plan(rows, langs, include_code, drifted=drifted))
    if smoke:
        # 1 cellule x toutes les langues demandées (premier markdown trouvé).
        first_idx = next((i for i, _ in plan), None)
        plan = [(i, lang) for i, lang in plan if i == first_idx] if first_idx is not None else []
    if limit:
        plan = plan[:limit]
    total = len(plan)
    print(f"[plan] {total} traductions à produire ({len(langs)} langue(s))", file=sys.stderr)

    # #10326 preserve-verbatim (acceptance crit 1 + 5): a row marked ``verbatim``
    # is never sent to the LLM. T3's contract for it is ``text_<lang> := text_fr``
    # -- the source FR IS the deliverable for every lang (literary citation,
    # idiomatic example, prompt to reproduce). We copy FR into each target here
    # (no LLM call) and log every preserved cell so the count is visible, never
    # silent. Safe at the CSV layer: parity (FR_CONTAM) runs on RENDERED _en
    # notebooks (T4 pipeline, follow-up) not on the raw CSV, and sync drift is
    # keyed on src_hash (unchanged). The rows were excluded from the plan above.
    # Les copies elles-mêmes sont dans translate_rows : la relève d'un lot
    # pose la même chose (translate_batch.batch_collect).
    verbatim = verbatim_copies(rows, langs)
    for r in verbatim:
        print(f"[verbatim] {r.get('notebook','').split('/')[-1]} "
              f"{r.get('cell_id','')[:8]} preserved (translate_policy=verbatim, "
              f"text_<lang> := text_fr, no LLM call)", file=sys.stderr)
    if verbatim:
        print(f"[verbatim] {len(verbatim)} cellule(s) préservée(s) — "
              f"aucune traduction (#10326)", file=sys.stderr)
        # Persist the text_<lang> := text_fr copies even when the plan is empty
        # (all cells verbatim): the resume-safe write_csv inside the plan loop
        # never runs in that case, so the copies would stay in memory only.
        write_unit_csv_safely(out_path, rows)

    if spend is not None and cap_reached(spend, max_cost_usd):
        print(f"[cap] plafond de dépense déjà atteint ({spend['cost_usd']:.4f} USD >= "
              f"{max_cost_usd} USD) : aucun appel.", file=sys.stderr)
        return 0, 0

    done = fails = 0
    for idx, lang in plan:
        fr = rows[idx]["text_fr"]
        # src_hash courant : la traduction qu'on s'apprete a poser est
        # coherente avec ce pivot — on le trace dans src_hash_<lang>
        # (#20836) pour qu'un futur SRC_DRIFT signale STALE_TRAD sur
        # cette ligne.
        current_src_hash = rows[idx].get("src_hash", "")
        ok = False
        guard_refusal = False
        for attempt, (model, key, base) in enumerate(providers):
            try:
                if provider == "anthropic":
                    out, dt, usage = translate_markdown_anthropic(
                        fr, lang, model, key, base,
                        cell_type=rows[idx].get("cell_type", "markdown"))
                    if spend is not None:
                        try:
                            validate_usage(usage)
                            record_usage(spend, usage, price_in, price_out, model=model,
                                         default_in=default_in, default_out=default_out)
                            save_spend(spend_file, spend)
                        except Exception as exc:
                            raise SpendPersistenceError(
                                "réponse potentiellement facturée mais compteur non enregistré ; "
                                "arrêt immédiat, vérifier la facturation avant reprise"
                            ) from exc
                    rt = int(usage.get("output_tokens", 0) or 0)
                    if usage.get("stop_reason") != STOP_REASON_COMPLETE or not out.strip():
                        raise ValueError(
                            f"réponse tronquée ou vide (stop_reason={usage.get('stop_reason')}) "
                            f": cellule laissée à traduire")
                else:
                    out, dt, rt = translate_markdown(
                        fr, lang, model, key, base,
                        cell_type=rows[idx].get("cell_type", "markdown"))
                _check_code_cell(fr, out.strip(),
                                 rows[idx].get("cell_type", "markdown"),
                                 rows[idx].get("notebook", ""))
                rows[idx][f"text_{lang}"] = out.strip()
                rows[idx][f"hash_{lang}"] = cell_hash(rows[idx][f"text_{lang}"])
                if current_src_hash:
                    rows[idx][f"src_hash_{lang}"] = current_src_hash
                ok = True
                done += 1
                nb = rows[idx]["notebook"].split("/")[-1]
                cid = rows[idx]["cell_id"][:8]
                print(f"  [{done}/{total}] {nb} {cid}->{lang} "
                      f"({len(out)}c, {dt:.1f}s, rt={rt}) via {model}", file=sys.stderr)
                break
            except SpendPersistenceError:
                raise
            except CodeTranslationError as exc:
                guard_refusal = True
                print(f"  [guard] cell[{idx}]->{lang} : {exc}", file=sys.stderr)
                break
            except urllib.error.HTTPError as e:
                body = e.read().decode("utf-8", "replace")[:200]
                print(f"  [warn] {nb if 'nb' in dir() else idx} {lang} {model} "
                      f"HTTP {e.code}: {body}", file=sys.stderr)
                if e.code in (401, 429) and attempt < len(providers) - 1:
                    print("  [fallback] switching provider", file=sys.stderr)
                    continue
                time.sleep(3)
            except Exception as e:  # noqa: BLE001 - réseau, robustesse avant tout
                print(f"  [warn] cell[{idx}] ->{lang} {model} ERR "
                      f"{type(e).__name__}: {e}", file=sys.stderr)
                time.sleep(3)
        if not ok:
            fails += 1
            if not guard_refusal:
                print(f"  [FAIL] cell[{idx}]->{lang} all providers exhausted", file=sys.stderr)
        write_unit_csv_safely(out_path, rows)  # persiste après chaque cellule
        if spend is not None and cap_reached(spend, max_cost_usd):
            print(f"[cap] plafond de dépense atteint ({spend['cost_usd']:.4f} USD >= "
                  f"{max_cost_usd} USD) : passe arrêtée, {total - done - fails} "
                  f"traduction(s) restante(s).", file=sys.stderr)
            break
        time.sleep(0.5)

    if spend is not None:
        print(f"[spend] {spend['calls']} appel(s), {spend['input_tokens']} jetons entrée, "
              f"{spend['output_tokens']} jetons sortie, {spend['cost_usd']:.4f} USD "
              f"(barème {price_in}/{price_out} USD par M jetons) -> {spend_file}",
              file=sys.stderr)

    print(f"\n[done] {done} traduites, {fails} échecs -> {out_path}", file=sys.stderr)
    return done, fails


def main() -> int:
    ap = argparse.ArgumentParser(description="T3 moteur traduction CSV (fork Argumentum, #6949)")
    ap.add_argument("--csv", required=True, help="CSV translations à traduire")
    ap.add_argument("--out", help="CSV de sortie (défaut = --csv, in-place)")
    ap.add_argument("--lang", help="une seule langue cible (sinon les 7)")
    ap.add_argument("--all", action="store_true", help="toutes les langues cibles")
    ap.add_argument("--smoke", action="store_true", help="1 cellule x langues (POC)")
    ap.add_argument("--apply", action="store_true",
                    help="applique réellement (défaut = dry-run plan seul)")
    ap.add_argument("--include-code", action="store_true",
                    help="traduit aussi les cellules code (défaut = markdown seul ; "
                         "la traduction des commentaires de code est un refinement T3)")
    ap.add_argument("--model", default=None,
                    help=f"modèle (défaut {DEFAULT_MODEL} ; {ANTHROPIC_DEFAULT_MODEL} avec "
                         "--provider anthropic)")
    # Fournisseur Anthropic et API Batch (#35372).
    ap.add_argument("--provider", choices=("openai", "anthropic"), default="openai",
                    help="fournisseur des appels (défaut openai ; anthropic = API Messages, "
                         "clé ANTHROPIC_API_KEY en env, adresse explicite)")
    ap.add_argument("--batch", choices=("submit", "status", "collect"), default=None,
                    help="API Batch Anthropic, facturée à moitié prix (implique "
                         "--provider anthropic) : submit dépose un lot puis s'arrête "
                         "(appel payant : gate), status lit son état, collect relève ses "
                         "résultats sans déposer un nouveau lot")
    ap.add_argument("--batch-state", default=None,
                    help="fichier d'état du lot (défaut : <csv>.batch-state.json)")
    ap.add_argument("--spend-file", default=None,
                    help="compteur JSON : usage déclaré et estimation du coût USD "
                         "(défaut : <csv>.spend.json)")
    ap.add_argument("--max-cost-usd", type=float, default=None,
                    help="seuil du compteur local en USD : arrête les nouveaux appels "
                         "une fois atteint ; ne garantit pas un plafond de facturation "
                         "(défaut : aucun)")
    ap.add_argument("--price-in", type=float, default=None,
                    help="tarif fixe d'entrée en USD par million de jetons")
    ap.add_argument("--price-out", type=float, default=None,
                    help="tarif fixe de sortie en USD par million de jetons")
    ap.add_argument("--base-url", default=DEFAULT_BASE_URL, help="endpoint primaire")
    ap.add_argument("--max-cells", type=int, default=300,
                    help="cap du nombre de traductions par exécution (défaut 300, grain D "
                         "#10043) : limite le nombre de requêtes prévues, sans garantir "
                         "un plafond de facturation. Neutre sur la gate.")
    ap.add_argument("--limit", type=int, default=None,
                    help="[deprecated, alias de --max-cells] surcharge le cap si donné (backward "
                         "compat #10032). Préférer --max-cells.")
    args = ap.parse_args()

    # --batch est l'API Batch Anthropic : le fournisseur et son modèle suivent.
    if args.batch:
        args.provider = "anthropic"
    if args.model is None:
        args.model = ANTHROPIC_DEFAULT_MODEL if args.provider == "anthropic" else DEFAULT_MODEL
    # Le compteur de dépense lit l'usage rendu par l'API Messages : un plafond
    # sur la voie OpenAI ne mesurerait rien.
    if args.max_cost_usd is not None and args.provider != "anthropic":
        ap.error("--max-cost-usd vaut pour --provider anthropic.")
    if args.batch and args.out:
        ap.error("--batch travaille sur le CSV du dépôt : --out ne s'applique pas.")

    # Cap effectif : --limit (deprecated alias) surcharge --max-cells sinon (grain D #10043).
    effective_cap = args.limit if args.limit is not None else args.max_cells

    out_path = args.out or args.csv
    rows = load_csv(args.csv)
    n_md = sum(1 for r in rows if r.get("cell_type") == "markdown")
    n_code = sum(1 for r in rows if r.get("cell_type") == "code")
    print(f"[load] {len(rows)} lignes ({n_md} markdown, {n_code} code)", file=sys.stderr)

    if args.lang:
        langs = [args.lang]
    elif args.all or args.smoke:
        langs = list(TARGETS)
    else:
        langs = list(TARGETS)  # dry-run default = plan complet sur les 7 langues

    # Compute drift depuis les notebooks (cf #10287) — la dérive est injectée
    # dans translation_plan() pour qu'une cellule ``text_<lang>`` non-vide
    # dont la source FR a changé devienne éligible à retraduction.
    # Erreurs de lecture (notebook introuvable, JSON cassé) → skip défensif.
    drifted_indices = compute_drift_from_notebooks(rows)
    drifted_pairs = {(i, lang) for i in drifted_indices for lang in langs}
    if drifted_pairs:
        print(f"[drift] {len(drifted_indices)} cellule(s) FR modifiée(s) "
              f"depuis l'extraction CSV ({len(drifted_pairs)} paires "
              f"cel. x langue éligibles à retraduction) — #10287", file=sys.stderr)

    # La relève et le statut portent sur le lot existant, non sur un nouveau plan.
    plan = [] if args.batch in ("collect", "status") else list(
        translation_plan(rows, langs, args.include_code, drifted=drifted_pairs))
    if args.smoke:
        first_idx = next((i for i, _ in plan), None)
        plan = [(i, lang) for i, lang in plan if i == first_idx] if first_idx is not None else []

    # dry-run : plan COMPLET (informatif) + cap appliqué en --apply (grain D #10043).
    if args.batch not in ("collect", "status"):
        print(f"[plan] {len(plan)} traductions nécessaires "
              f"({len(langs)} langue(s), include_code={args.include_code})", file=sys.stderr)
    if len(plan) > effective_cap and not args.smoke:
        print(f"[cap] --apply sera borné à {effective_cap} traductions (--max-cells) ; "
              f"{len(plan) - effective_cap} attendront une passe ultérieure.", file=sys.stderr)

    spend_file = args.spend_file or (args.csv + ".spend.json")
    batch_state = args.batch_state or (args.csv + ".batch-state.json")
    if args.batch:
        return run_batch_cli(args, rows, out_path, plan, effective_cap, batch_state,
                             spend_file, enabled=ENABLED, langs=langs)

    if not args.apply:
        print("[dry-run] aucune mutation, aucun appel API. Passe --apply pour exécuter "
              "(gated par ENABLED).", file=sys.stderr)
        # Détaille un échantillon du plan (5 premières cellules).
        sample = plan[:5]
        for i, lang in sample:
            nb = rows[i]["notebook"].split("/")[-1]
            print(f"  - {nb} cell[{rows[i]['cell_id'][:8]}] ->{lang} "
                  f"({len(rows[i]['text_fr'])}c FR)", file=sys.stderr)
        if len(plan) > 5:
            print(f"  ... +{len(plan) - 5} autres", file=sys.stderr)
        return 0

    # --apply : gate de sécurité ENABLED (env TRANSLATE_ENABLED, grain D #10043).
    if not ENABLED:
        print("[GATED] TRANSLATE_ENABLED inactif. Le moteur T3 n'appelle pas l'API, "
              "ne mute rien. Activation CI-callable (sans monkeypatch) : "
              "`TRANSLATE_ENABLED=1 python translate_csv.py --csv x --apply` + clé "
              "OPENAI_API_KEY env (ANTHROPIC_API_KEY avec --provider anthropic). "
              "GO user = umbrella #10038.", file=sys.stderr)
        return 0

    result = run_translations(rows, langs, args.include_code, out_path, args.smoke, effective_cap,
                              drifted=drifted_pairs, provider=args.provider, model=args.model,
                              spend_file=spend_file, max_cost_usd=args.max_cost_usd,
                              price_in=args.price_in, price_out=args.price_out)
    return 0 if result[1] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
