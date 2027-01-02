#!/usr/bin/env python3
"""API Batch Anthropic du moteur T3 (#35372, étape 1) : dépôt d'un lot, relève.

Un lot est facturé la moitié du prix d'un appel unitaire (`BATCH_DISCOUNT`)
mais ne rend rien tout de suite. Le moteur le dépose, s'arrête, puis relève
ses résultats dans une passe ultérieure sans déposer un nouveau lot ; la
facturation du fournisseur n'est pas vérifiée. L'état du lot
(fichier `--batch-state`) garde l'identifiant du lot, le barème appliqué et,
pour chaque requête, la ligne visée — `notebook`, `cell_id`, `src_hash`.

Deux règles protègent un lot payé :

  - **une ligne n'est retrouvée que par `(notebook, cell_id)` et si elle porte
    le `src_hash` du dépôt**. T1 peut réextraire le CSV entre le dépôt et la
    relève (cellule modifiée, ligne déplacée) : une traduction périmée n'est
    jamais posée sur une autre cellule ;
  - **le lot n'est marqué relevé qu'après l'écriture du CSV**. Une relève
    interrompue avant l'écriture se rejoue : les résultats se relisent
    sans nouveau dépôt ; le compteur local évite de les compter deux fois
    lors d'une reprise séquentielle lorsque son écriture a réussi.

Une réponse n'est posée que si elle est entière (`stop_reason == end_turn`).
Un nouveau lot ne remplace jamais l'état d'un lot qui n'a pas été relevé.

L'état d'intention du dépôt (`status: submitting`, sans `batch_id`) est écrit
avant ``create_batch`` ; une interruption peut laisser le dépôt et la
facturation incertains. Lors de la relève, le lot est inscrit dans
``billed_batches`` avant la sauvegarde du compteur, puis l'état porte
``billed``. Cela évite un double comptage local lors d'une reprise séquentielle
si les écritures réussissent ; ce n'est pas une garantie de facturation.
L'état de lot porte ``price_basis: assumed`` en regard du barème par défaut.
La relève pose aussi les lignes `verbatim` (`text_<lang> := text_fr`, aucun
appel), comme la passe unitaire : sans ces copies, le rendu T4 sauterait le
carnet pour une traduction manquante. Un plan vide ne dépose rien et n'écrit
rien : ces lignes-là relèvent alors de la passe unitaire.

`run_batch_cli` exécute `--batch {submit,status,collect}` pour
`translate_csv.main` : déposer un lot est un appel payant et passe par la même
gate que la passe unitaire (`TRANSLATE_ENABLED` + `--apply`) ; lire l'état d'un
lot et le relever restent hors gate et ne déposent pas de nouveau lot.
"""
from __future__ import annotations

import hashlib
import json
import os
import sys
import tempfile
import time

from anthropic_provider import (
    ANTHROPIC_BASE_URL, BATCH_DISCOUNT, DEFAULT_MODEL, DEFAULT_PRICE_IN_USD_PER_MTOK,
    DEFAULT_PRICE_OUT_USD_PER_MTOK, KEY_MISSING, STOP_REASON_COMPLETE, anthropic_key,
    batch_billed, batch_ended, cap_reached, create_batch, fetch_batch_results, get_batch,
    load_spend, mark_batch_billed, record_usage, resolve_prices, result_text_and_usage, save_spend,
    validate_usage,
)
from check_code_translation import (
    compare_code_cell, detect_code_language, language_from_notebook,
    require_supported_code_row,
)
from translate_prompts import max_tokens_for, messages_for
from translate_rows import (
    CSV_COLUMNS, VERBATIM_POLICY, cell_hash, validate_verbatim_sources, verbatim_copies,
    write_csv,
)

# Statut de l'état de lot : intention écrite avant l'appel payant, puis déposé.
SUBMITTING = "submitting"
# Barème par défaut supposé (voir anthropic_provider) : recopié dans l'état de lot.
PRICE_BASIS = "assumed"


def batch_custom_id(idx, lang) -> str:
    """Identifiant d'une requête de lot : ``c<index de ligne>-<langue>``.

    Unique dans un lot ; il ne sert qu'à retrouver la réponse. La ligne visée
    est identifiée par (`notebook`, `cell_id`), jamais par cet index.
    """
    return f"c{idx}-{lang}"


def build_batch_requests(rows, plan, model=None, max_tokens_cap=8000, max_tokens_floor=1500):
    """Requêtes Messages d'un lot : une par paire (ligne, langue) du plan.

    Mêmes consignes et même budget de sortie que la passe unitaire
    (`translate_prompts`) : les deux voies demandent la même chose au modèle.
    """
    model = model or DEFAULT_MODEL
    requests = []
    for idx, lang in plan:
        fr = rows[idx]["text_fr"]
        sys_msg, user_msg = messages_for(rows[idx].get("cell_type", "markdown"),
                                         fr, lang)
        requests.append({
            "custom_id": batch_custom_id(idx, lang),
            "params": {
                "model": model,
                "max_tokens": max_tokens_for(fr, max_tokens_cap, max_tokens_floor,
                                             rows[idx].get("cell_type", "markdown")),
                "system": sys_msg,
                "messages": [{"role": "user", "content": user_msg}],
            },
        })
    return requests


def write_batch_state(state_path, state) -> None:
    """Écrit l'état par fichier temporaire puis remplacement : jamais tronqué."""
    tmp = f"{state_path}.tmp"
    with open(tmp, "w", encoding="utf-8", newline="\n") as f:
        json.dump(state, f, indent=2, ensure_ascii=False)
        f.write("\n")
    os.replace(tmp, state_path)



def load_batch_state(state_path) -> dict:
    """Lit l'état d'un lot (``--batch-state``)."""
    with open(state_path, encoding="utf-8") as f:
        return json.load(f)


def already_collected(state_path) -> bool:
    """Vrai si le lot décrit par ce fichier d'état a déjà été relevé."""
    return bool(load_batch_state(state_path).get("collected"))


def target_snapshot(row: dict, lang: str) -> str:
    """Empreinte exacte du texte cible et de ses métadonnées au dépôt."""
    values = [row.get(f"{field}_{lang}", "") for field in ("text", "hash", "src_hash")]
    serialized = json.dumps(values, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(serialized.encode("utf-8")).hexdigest()


def submit_batch(rows, plan, state_path, key, model=None, base_url=None,
                 price_in=None, price_out=None) -> dict:
    """Dépose un lot et écrit son état. Retourne l'objet lot rendu par l'API.

    Le dépôt peut entraîner une facturation : l'appelant vérifie la gate
    (`TRANSLATE_ENABLED` + `--apply`) et le seuil de dépenses avant l'appel.
    Ce seuil ne garantit pas un plafond strict avant facturation.

    L'état d'intention (`status: submitting`, sans `batch_id`) est écrit avant
    ``create_batch``. Après une interruption, il empêche un nouveau dépôt avec
    ce même fichier d'état ; l'existence et la facturation du lot peuvent rester
    incertaines. La réconciliation est manuelle, notamment via
    ``GET /v1/messages/batches``.
    """
    if os.path.exists(state_path):
        previous = load_batch_state(state_path)
        if previous.get("status") == SUBMITTING and not previous.get("batch_id"):
            raise ValueError(
                f"dépôt interrompu sans identifiant de lot (état {state_path}, "
                f"{previous.get('count')} requête(s) le {previous.get('submitted_at')}) : "
                "retrouver le lot (GET /v1/messages/batches) et écrire son batch_id "
                "dans l'état, ou nommer un autre fichier d'état (--batch-state).")
        if not previous.get("collected"):
            raise ValueError(
                f"un lot non relevé est déjà déposé ({previous.get('batch_id')}, état "
                f"{state_path}) : le relever (--batch collect), ou nommer un autre "
                f"fichier d'état (--batch-state).")
    plan = list(plan)
    if not plan:
        raise ValueError("impossible de déposer un lot vide")
    extra_columns = {column for row in rows for column in row if column not in CSV_COLUMNS}
    if extra_columns:
        raise ValueError("colonnes non prises en charge : dépôt suspendu pour préserver le CSV")
    identities = set()
    duplicate_identities = set()
    for row in rows:
        identity = (row.get("notebook"), row.get("cell_id"))
        if identity in identities:
            duplicate_identities.add(identity)
        identities.add(identity)
    identifiers = set()
    for idx, lang in plan:
        if type(idx) is not int or not 0 <= idx < len(rows):
            raise ValueError(f"indice de ligne invalide dans le plan : {idx!r}")
        if not isinstance(lang, str) or not lang:
            raise ValueError("langue invalide dans le plan")
        identity = (rows[idx].get("notebook"), rows[idx].get("cell_id"))
        if identity in duplicate_identities:
            raise ValueError(f"ligne de lot ambiguë : identité dupliquée {identity}")
        identifier = batch_custom_id(idx, lang)
        if identifier in identifiers:
            raise ValueError(f"requête dupliquée dans le plan : {identifier}")
        identifiers.add(identifier)
        if rows[idx].get("src_hash") != cell_hash(rows[idx].get("text_fr", "")):
            raise ValueError("empreinte source incohérente : dépôt suspendu avant appel")
        require_supported_code_row(rows[idx])
    model = model or DEFAULT_MODEL
    price_in, price_out, default_in, default_out = resolve_prices(model, price_in, price_out)
    requests = build_batch_requests(rows, plan, model)
    state = {
        "status": SUBMITTING,
        "model": model,
        "count": len(requests),
        "submitted_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "price_in": price_in,
        "price_out": price_out,
        "price_default_in": default_in,
        "price_default_out": default_out,
        "price_basis": PRICE_BASIS,
        "collected": False,
        # Une entrée par requête : la ligne visée au moment du dépôt.
        "requests": [
            {"custom_id": batch_custom_id(idx, lang), "idx": int(idx), "lang": lang,
             "notebook": rows[idx].get("notebook", ""),
             "cell_id": rows[idx].get("cell_id", ""),
             "src_hash": rows[idx].get("src_hash", ""),
             "cell_type": rows[idx].get("cell_type", ""),
             "source_snapshot": hashlib.sha256(
                 rows[idx].get("text_fr", "").encode("utf-8")
             ).hexdigest(),
             "target_snapshot": target_snapshot(rows[idx], lang)}
            for idx, lang in plan
        ],
    }
    write_batch_state(state_path, state)
    batch = create_batch(requests, key, base_url or ANTHROPIC_BASE_URL)
    if not batch.get("id"):
        raise ValueError(f"lot déposé sans identifiant : {str(batch)[:200]}")
    state.update(batch_id=batch["id"], status="submitted")
    write_batch_state(state_path, state)
    print(f"[batch] lot déposé : {batch['id']} ({len(requests)} requêtes, modèle {model}) "
          f"-> état {state_path}", file=sys.stderr)
    return batch


def _state_requests(state: dict) -> list:
    """Refuse un état incomplet avant toute consultation distante."""
    requests = state.get("requests")
    if not isinstance(requests, list):
        raise ValueError("état de lot sans liste de requêtes : relève suspendue ; état conservé")
    ids = set()
    for request in requests:
        if not isinstance(request, dict) or not isinstance(request.get("custom_id"), str):
            raise ValueError("requête de lot sans identifiant valide : état conservé")
        custom_id = request["custom_id"]
        if not custom_id or custom_id in ids:
            raise ValueError("identifiant de requête vide ou dupliqué : état conservé")
        if not isinstance(request.get("lang"), str) or not request["lang"]:
            raise ValueError("requête de lot sans langue valide : état conservé")
        ids.add(custom_id)
    return requests


def fetch_collected(state_path, key, base_url=None, spend_file=None):
    """Relève un lot terminé et estime son usage localement. Retourne une liste ou ``None``.

    ``None`` : lot non terminé, ou déjà relevé. Aucun nouveau lot n'est déposé ;
    la facturation du fournisseur n'est pas vérifiée par cette fonction.
    Sinon, une entrée par requête déposée : ``(requête, texte, usage)``. Le
    texte vaut ``None`` quand la requête a échoué. L'usage vaut
    ``{input_tokens, output_tokens, stop_reason}`` quand la requête a réussi.

    Le lot n'est PAS marqué relevé ici : l'appelant le marque
    (`mark_collected`) une fois le CSV écrit.
    """
    state = load_batch_state(state_path)
    batch_id = state.get("batch_id")
    if not batch_id:
        raise ValueError("état de lot sans identifiant : retrouver le lot "
                         "avant toute relève ; état conservé")
    if state.get("collected"):
        print(f"[batch] lot {batch_id} déjà relevé ({state_path}) : rien à refaire.",
              file=sys.stderr)
        return None
    requests = _state_requests(state)
    if spend_file and not state.get("billed") and state.get("model") == "claude-haiku-5-5":
        if any(type(state.get(name)) is not bool for name in
               ("price_default_in", "price_default_out")):
            raise ValueError("état de lot sans origine des tarifs Haiku : "
                             "comptabilité suspendue ; état conservé")
    base_url = base_url or ANTHROPIC_BASE_URL
    batch = get_batch(batch_id, key, base_url)
    if not batch_ended(batch):
        print(f"[batch] lot {batch_id} non terminé : {batch.get('processing_status')} "
              f"{batch.get('request_counts', {})}", file=sys.stderr)
        return None
    results = fetch_batch_results(batch_id, key, base_url)
    expected_ids = {request["custom_id"] for request in requests}
    by_cid = {}
    for line in results:
        if not isinstance(line, dict):
            raise ValueError("résultat de lot invalide : relève suspendue ; état conservé")
        custom_id = line.get("custom_id")
        if not isinstance(custom_id, str) or custom_id not in expected_ids or custom_id in by_cid:
            raise ValueError("identifiant de résultat inconnu ou dupliqué : relève suspendue ; état conservé")
        result = line.get("result")
        if not isinstance(result, dict) or result.get("type") not in (
                "succeeded", "errored", "canceled", "expired"):
            raise ValueError("résultat de lot mal formé : relève suspendue ; état conservé")
        if result["type"] == "succeeded":
            message = result.get("message")
            if not isinstance(message, dict):
                raise ValueError("message de lot absent : relève suspendue ; état conservé")
            validate_usage(message.get("usage"))
        by_cid[custom_id] = line
    if set(by_cid) != expected_ids:
        raise ValueError("résultats de lot incomplets : relève suspendue ; état conservé")
    # La comptabilité locale utilise ``billed_batches`` pour éviter de compter
    # deux fois un même lot lors d'une reprise séquentielle. Elle ne prouve ni
    # la facturation du fournisseur ni la sûreté d'accès concurrents.
    billed = bool(state.get("billed"))
    spend = None
    if spend_file and not billed:
        spend = load_spend(spend_file)
        if batch_billed(spend, batch_id):
            billed, spend = True, None
    collected = []
    for req in requests:
        line = by_cid.get(req["custom_id"])
        _, text, usage = result_text_and_usage(line) if line is not None else (None, None, {})
        if text is not None and spend is not None:
            record_usage(spend, usage, state["price_in"], state["price_out"],
                         batch=True, model=state.get("model"),
                         default_in=state.get("price_default_in", False),
                         default_out=state.get("price_default_out", False))
        collected.append((req, text, usage))
    if spend is not None:
        mark_batch_billed(spend, batch_id)
        save_spend(spend_file, spend)
        print(f"[spend] lot {batch_id} : {spend['cost_usd']:.4f} USD cumulés "
              f"({spend['input_tokens']} entrée, {spend['output_tokens']} sortie, barème supposé "
              f"{state['price_in']}/{state['price_out']} USD par M jetons, remise lot "
              f"{BATCH_DISCOUNT:g}) -> {spend_file}", file=sys.stderr)
        state["billed"] = True
        write_batch_state(state_path, state)
    elif billed and not state.get("billed"):
        # Compteur déjà écrit par une relève interrompue : rien n'est recompté,
        # l'état rattrape la marque.
        state["billed"] = True
        write_batch_state(state_path, state)
    return collected


def mark_collected(state_path) -> None:
    """Marque le lot relevé : une relève ultérieure ne le relit plus."""
    state = load_batch_state(state_path)
    state["collected"] = True
    write_batch_state(state_path, state)


# ----------------------------------------------------------------------------
# Côté CSV : le lot derrière la gate et le plafond, puis ses réponses posées
# sur les lignes du CSV.
# ----------------------------------------------------------------------------
def batch_submit(rows, plan, state_path, key=None, model=None, base_url=None,
                 max_cost_usd=None, spend_file=None,
                 price_in=None, price_out=None):
    """Dépose un lot et écrit son état. Retourne le lot, ou ``None`` si rien n'est déposé.

    Dépôt d'un lot = appel payant : la gate (``TRANSLATE_ENABLED`` + ``--apply``)
    est vérifiée en amont, dans ``run_batch_cli``. Le plafond interdit seulement
    de déposer un nouveau lot quand la dépense cumulée l'a atteint. La fonction
    dépose exactement le ``plan`` qu'on lui passe : la borne par lot
    (``--max-cells``) est appliquée par l'appelant, ``run_batch_cli``, qui passe
    ``plan[:cap]``.
    """
    if max_cost_usd is not None and not spend_file:
        raise ValueError("max_cost_usd exige un fichier de dépense ; aucun lot déposé")
    key = key or anthropic_key()
    if not key:
        raise ValueError(KEY_MISSING)
    plan = list(plan)
    if not plan:
        print("[batch] rien à déposer (plan vide).", file=sys.stderr)
        return None
    if spend_file and max_cost_usd is not None:
        spend = load_spend(spend_file)
        if cap_reached(spend, max_cost_usd):
            print(f"[cap] plafond de dépense déjà atteint ({spend['cost_usd']:.4f} USD >= "
                  f"{max_cost_usd} USD) : aucun lot déposé.", file=sys.stderr)
            return None
    return submit_batch(rows, plan, state_path, key, model, base_url, price_in, price_out)


def batch_collect(rows, state_path, out_path, key=None, base_url=None, spend_file=None,
                  langs=()):
    """Relève un lot terminé et pose ses réponses sur les lignes du CSV.

    Retourne ``(done, fails)`` quand le lot est terminé (ou déjà relevé) et
    ``None`` s'il ne l'est pas encore. La relève ne dépose pas de nouveau lot ;
    elle ne vérifie pas la facturation du fournisseur. Une
    réponse n'est posée que si sa ligne porte le ``src_hash`` du dépôt et si
    elle est entière ; les autres restent à traduire. ``langs`` : langues des
    lignes ``verbatim`` posées dans le même écrit (aucun appel).
    """
    key = key or anthropic_key()
    if not key:
        raise ValueError(KEY_MISSING)
    state = load_batch_state(state_path)
    if not state.get("batch_id"):
        raise ValueError("état de lot sans identifiant : retrouver le lot "
                         "avant toute relève ; état conservé")
    if state.get("collected"):
        print(f"[batch] lot déjà relevé ({state_path}) : rien à refaire.", file=sys.stderr)
        return 0, 0
    if not rows:
        raise ValueError("CSV sans lignes : relève suspendue pour préserver son en-tête")
    extra_columns = {column for row in rows for column in row if column not in CSV_COLUMNS}
    if extra_columns:
        raise ValueError("colonnes non prises en charge : relève suspendue pour préserver le CSV")
    index = {}
    duplicates = set()
    for i, row in enumerate(rows):
        identity = (row.get("notebook"), row.get("cell_id"))
        if identity in index:
            duplicates.add(identity)
        index[identity] = i
    for request in _state_requests(state):
        identity = (request.get("notebook"), request.get("cell_id"))
        if identity in duplicates:
            raise ValueError(f"ligne de lot ambiguë : identité dupliquée {identity}")
        idx = index.get(identity)
        if (idx is not None and request.get("src_hash")
                and rows[idx].get("src_hash") == request["src_hash"]):
            deposited_type = request.get("cell_type")
            if deposited_type not in ("code", "markdown"):
                raise ValueError("lot ancien sans type de cellule attesté : relève suspendue")
            if deposited_type != rows[idx].get("cell_type"):
                raise ValueError(f"type de cellule modifié depuis le dépôt : {identity}")
            require_supported_code_row(rows[idx])
    validate_verbatim_sources(rows, langs)
    collected = fetch_collected(state_path, key, base_url, spend_file)
    if collected is None:
        return None
    done = fails = 0
    rejected = []
    for req, text, usage in collected:
        idx = index.get((req.get("notebook"), req.get("cell_id")))
        source_snapshot = req.get("source_snapshot")
        source_changed = (
            idx is not None and source_snapshot is not None
            and hashlib.sha256(rows[idx].get("text_fr", "").encode("utf-8")).hexdigest()
            != source_snapshot
        )
        if (idx is None or not req.get("src_hash")
                or rows[idx].get("src_hash") != req["src_hash"] or source_changed):
            # La ligne a bougé ou sa source a changé depuis le dépôt (T1 a pu
            # réextraire le CSV) : la traduction ne va sur aucune autre cellule.
            fails += 1
            rejected.append({"request": req, "text": text, "usage": usage,
                             "reason": "source_changed_or_missing"})
            print(f"  [FAIL] lot {req['custom_id']} : ligne absente ou source modifiée "
                  f"depuis le dépôt ({str(req.get('notebook', '')).split('/')[-1]} "
                  f"{str(req.get('cell_id', ''))[:8]})->{req['lang']}", file=sys.stderr)
            continue
        if usage.get("stop_reason") != STOP_REASON_COMPLETE or not (text or "").strip():
            fails += 1
            rejected.append({"request": req, "text": text, "usage": usage,
                             "reason": "incomplete_or_failed"})
            print(f"  [FAIL] lot {req['custom_id']} : requête en échec, réponse tronquée "
                  f"ou vide (stop_reason={usage.get('stop_reason')})->{req['lang']}",
                  file=sys.stderr)
            continue
        row = rows[idx]
        if row.get("translate_policy", "").strip() == VERBATIM_POLICY:
            fails += 1
            rejected.append({"request": req, "text": text, "usage": usage,
                             "reason": "became_verbatim"})
            print(f"  [FAIL] lot {req['custom_id']} : ligne devenue verbatim depuis le dépôt",
                  file=sys.stderr)
            continue
        if row.get("cell_type") == "code":
            lang = language_from_notebook(row.get("notebook", "")) \
                or detect_code_language(row.get("text_fr", ""))
            ok, errors = compare_code_cell(lang, row.get("text_fr", ""), text.strip())
            if not ok:
                fails += 1
                rejected.append({"request": req, "text": text, "usage": usage,
                                 "reason": "code_guard", "errors": errors})
                print(f"[guard] {str(req.get('notebook', '')).split('/')[-1]} "
                      f"{str(req.get('cell_id', ''))[:8]} refusée: "
                      f"{errors[0] if errors else 'écart inconnu'}", file=sys.stderr)
                continue
        lang = req["lang"]
        translated = text.strip()
        already_applied = (row.get(f"text_{lang}", "") == translated
                           and row.get(f"hash_{lang}", "") == cell_hash(translated)
                           and row.get(f"src_hash_{lang}", "") == req["src_hash"])
        before = req.get("target_snapshot")
        # Un état ancien n'atteste pas l'ancienne cible : seule une cible vide
        # peut être remplacée. Une reprise déjà appliquée est idempotente.
        expected = before if isinstance(before, str) else target_snapshot({}, lang)
        if not already_applied and target_snapshot(row, lang) != expected:
            fails += 1
            rejected.append({"request": req, "text": text, "usage": usage,
                             "reason": "target_changed"})
            print(f"  [FAIL] lot {req['custom_id']} : cible modifiée depuis le dépôt "
                  "ou état ancien sans cible attestée", file=sys.stderr)
            continue
        row[f"text_{lang}"] = translated
        row[f"hash_{lang}"] = cell_hash(translated)
        row[f"src_hash_{lang}"] = req["src_hash"]
        done += 1
    # Conserver les réponses écartées avant de marquer le lot relevé. Le
    # fichier unique contient potentiellement du texte sensible du corpus.
    if rejected:
        directory = os.path.dirname(os.path.abspath(state_path))
        fd, temporary = tempfile.mkstemp(prefix=".batch-pending-", suffix=".batch-state.json",
                                         dir=directory)
        archive = os.path.join(directory, os.path.basename(temporary).replace(
            ".batch-pending-", ".batch-rejected-", 1))
        try:
            with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as saved:
                json.dump({"batch_id": state["batch_id"], "rejected": rejected},
                          saved, ensure_ascii=False, indent=2)
                saved.write("\n")
                saved.flush()
                os.fsync(saved.fileno())
            os.replace(temporary, archive)
        except Exception:
            print(f"[batch] archivage interrompu ; fichier potentiellement incomplet conservé : {temporary}",
                  file=sys.stderr)
            raise
        print(f"[batch] réponses écartées conservées (contenu potentiellement sensible) : "
              f"{archive}", file=sys.stderr)
    # Même règle que la passe unitaire pour les lignes verbatim.
    verbatim_copies(rows, langs)
    # Le fichier temporaire partage le répertoire cible pour permettre le
    # remplacement atomique ; en cas d'échec, il est conservé pour examen.
    directory = os.path.dirname(os.path.abspath(out_path))
    fd, temporary = tempfile.mkstemp(prefix=".batch-collect-", suffix=".csv", dir=directory)
    os.close(fd)
    try:
        write_csv(temporary, rows)
        with open(temporary, "rb+") as saved:
            os.fsync(saved.fileno())
        os.replace(temporary, out_path)
    except Exception:
        print(f"[batch] écriture interrompue ; fichier temporaire conservé : {temporary}",
              file=sys.stderr)
        raise
    # Le lot n'est marqué relevé qu'après l'écriture : une relève interrompue
    # avant l'écriture se rejoue sans déposer un nouveau lot.
    mark_collected(state_path)
    print(f"[done] lot : {done} traduites, {fails} échecs -> {out_path}", file=sys.stderr)
    return done, fails


def run_batch_cli(args, rows, out_path, plan, cap, state_path, spend_file, enabled=False,
                  langs=()):
    """Exécute ``--batch {submit,status,collect}``. Retourne le code de sortie.

    ``submit --apply`` rend 0 quand un lot est déposé, complet ou borné par
    ``--max-cells`` : les requêtes au-delà du plafond attendent une passe
    ultérieure, et la ligne ``[cap]`` sur la sortie d'erreur dit combien. Un
    appelant scripté peut comparer ``count`` de l'état déposé à son plan.
    """
    selected = plan[:cap]
    if args.batch == "submit" and not args.apply:
        # Essai à blanc : ni clé ni gate, aucun appel — le nombre de requêtes suffit.
        print(f"[dry-run] --batch submit sans --apply : aucun lot déposé "
              f"({len(selected)} requête(s) auraient été déposées).", file=sys.stderr)
        return 0
    key = anthropic_key()
    if not key:
        raise ValueError(KEY_MISSING)
    if args.batch == "status":
        if not os.path.exists(state_path):
            print(f"[batch] aucun lot déposé (état {state_path} absent).", file=sys.stderr)
            return 2
        state = load_batch_state(state_path)
        if not state.get("batch_id"):
            print("[batch] dépôt interrompu sans identifiant : retrouver le lot "
                  "avant toute relève ; état conservé.", file=sys.stderr)
            return 2
        batch = get_batch(state["batch_id"], key)
        print(f"[batch] {state['batch_id']} : {batch.get('processing_status')} "
              f"{batch.get('request_counts', {})}", file=sys.stderr)
        return 0
    if args.batch == "collect":
        result = batch_collect(rows, state_path, out_path, key=key, spend_file=spend_file,
                               langs=langs)
        return 2 if result is None else (0 if result[1] == 0 else 1)
    # submit avec --apply : appel payant -> même gate que la passe unitaire.
    if not enabled:
        print("[GATED] TRANSLATE_ENABLED inactif : aucun lot déposé. Activation : "
              "`TRANSLATE_ENABLED=1 python translate_csv.py --csv x --batch submit "
              "--apply` + clé ANTHROPIC_API_KEY env.", file=sys.stderr)
        return 0
    if len(selected) < len(plan):
        print(f"[cap] lot borné à {cap} requêtes (--max-cells) ; "
              f"{len(plan) - len(selected)} attendront une passe ultérieure.", file=sys.stderr)
    batch_submit(rows, selected, state_path, key, model=args.model, spend_file=spend_file,
                 max_cost_usd=args.max_cost_usd, price_in=args.price_in,
                 price_out=args.price_out)
    return 0
