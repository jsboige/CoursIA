#!/usr/bin/env python3
"""API Batch Anthropic du moteur T3 (#35372, étape 1) : dépôt d'un lot, relève.

Un lot est facturé la moitié du prix d'un appel unitaire (`BATCH_DISCOUNT`)
mais ne rend rien tout de suite. Le moteur le dépose, s'arrête, puis relève
ses résultats dans une passe ultérieure sans rien repayer : l'état du lot
(fichier `--batch-state`) garde l'identifiant du lot, le barème appliqué et,
pour chaque requête, la ligne visée — `notebook`, `cell_id`, `src_hash`.

Deux règles protègent un lot payé :

  - **une ligne n'est retrouvée que par `(notebook, cell_id)` et si elle porte
    le `src_hash` du dépôt**. T1 peut réextraire le CSV entre le dépôt et la
    relève (cellule modifiée, ligne déplacée) : une traduction périmée n'est
    jamais posée sur une autre cellule ;
  - **le lot n'est marqué relevé qu'après l'écriture du CSV**. Une relève
    interrompue avant l'écriture se rejoue : les résultats se relisent
    gratuitement et le compteur de dépense ne les compte pas deux fois
    (l'état porte ``billed`` dès la facturation).

Une réponse n'est posée que si elle est entière (`stop_reason == end_turn`).
Un nouveau lot ne remplace jamais l'état d'un lot qui n'a pas été relevé.

Les deux écritures qui suivent un point de non-retour sont protégées. L'état
d'intention du dépôt (`status: submitting`, sans `batch_id`) est écrit avant
l'appel payant ``create_batch`` ; le lot est inscrit dans ``billed_batches``
du compteur avant ``save_spend``, et la marque ``billed`` de l'état n'est plus
qu'un rappel : un arrêt entre les deux écritures ne refacture pas le lot.
L'état de lot porte ``price_basis: assumed`` en regard du barème par défaut.
La relève pose aussi les lignes `verbatim` (`text_<lang> := text_fr`, aucun
appel), comme la passe unitaire : sans ces copies, le rendu T4 sauterait le
carnet pour une traduction manquante. Un plan vide ne dépose rien et n'écrit
rien : ces lignes-là relèvent alors de la passe unitaire.

`run_batch_cli` exécute `--batch {submit,status,collect}` pour
`translate_csv.main` : déposer un lot est un appel payant et passe par la même
gate que la passe unitaire (`TRANSLATE_ENABLED` + `--apply`) ; lire l'état d'un
lot et le relever ne paient rien et restent hors gate.
"""
from __future__ import annotations

import json
import os
import sys
import time

from anthropic_provider import (
    ANTHROPIC_BASE_URL, BATCH_DISCOUNT, DEFAULT_MODEL, DEFAULT_PRICE_IN_USD_PER_MTOK,
    DEFAULT_PRICE_OUT_USD_PER_MTOK, KEY_MISSING, STOP_REASON_COMPLETE, anthropic_key,
    batch_billed, batch_ended, cap_reached, create_batch, fetch_batch_results, get_batch,
    load_spend, mark_batch_billed, record_usage, result_text_and_usage, save_spend,
)
from check_code_translation import (
    compare_code_cell, detect_code_language, language_from_notebook,
)
from translate_prompts import max_tokens_for, messages_for
from translate_rows import cell_hash, verbatim_copies, write_csv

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
                "max_tokens": max_tokens_for(fr, max_tokens_cap, max_tokens_floor),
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


def submit_batch(rows, plan, state_path, key, model=None, base_url=None,
                 price_in=DEFAULT_PRICE_IN_USD_PER_MTOK,
                 price_out=DEFAULT_PRICE_OUT_USD_PER_MTOK) -> dict:
    """Dépose un lot et écrit son état. Retourne l'objet lot rendu par l'API.

    Le lot est facturé à sa création : l'appelant vérifie la gate
    (`TRANSLATE_ENABLED` + `--apply`) et le plafond avant d'appeler.

    L'état d'intention (`status: submitting`, sans `batch_id`) est écrit avant
    l'appel payant ``create_batch`` : un arrêt entre le dépôt et l'écriture de
    l'identifiant laisse une trace qui refuse un second dépôt au lieu de payer
    deux lots. Le lot se retrouve par ``GET /v1/messages/batches`` et son
    identifiant s'écrit dans l'état, champ ``batch_id``.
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
    model = model or DEFAULT_MODEL
    requests = build_batch_requests(rows, plan, model)
    state = {
        "status": SUBMITTING,
        "model": model,
        "count": len(requests),
        "submitted_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "price_in": price_in,
        "price_out": price_out,
        "price_basis": PRICE_BASIS,
        "collected": False,
        # Une entrée par requête : la ligne visée au moment du dépôt.
        "requests": [
            {"custom_id": batch_custom_id(idx, lang), "idx": int(idx), "lang": lang,
             "notebook": rows[idx].get("notebook", ""),
             "cell_id": rows[idx].get("cell_id", ""),
             "src_hash": rows[idx].get("src_hash", "")}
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


def fetch_collected(state_path, key, base_url=None, spend_file=None):
    """Relève un lot terminé et facture son usage. Retourne une liste ou ``None``.

    ``None`` : lot non terminé, ou déjà relevé (rien n'est refait ni repayé).
    Sinon, une entrée par requête déposée : ``(requête, texte, usage)``. Le
    texte vaut ``None`` quand la requête a échoué. L'usage vaut
    ``{input_tokens, output_tokens, stop_reason}`` quand la requête a réussi.

    Le lot n'est PAS marqué relevé ici : l'appelant le marque
    (`mark_collected`) une fois le CSV écrit.
    """
    state = load_batch_state(state_path)
    if state.get("collected"):
        print(f"[batch] lot {state['batch_id']} déjà relevé ({state_path}) : rien à refaire.",
              file=sys.stderr)
        return None
    base_url = base_url or ANTHROPIC_BASE_URL
    batch_id = state["batch_id"]
    batch = get_batch(batch_id, key, base_url)
    if not batch_ended(batch):
        print(f"[batch] lot {batch_id} non terminé : {batch.get('processing_status')} "
              f"{batch.get('request_counts', {})}", file=sys.stderr)
        return None
    by_cid = {line.get("custom_id"): line
              for line in fetch_batch_results(batch_id, key, base_url)}
    # Un lot payé n'est compté qu'une fois : le compteur porte le lot dans
    # ``billed_batches`` (écrit avant ``save_spend``), l'état porte ``billed``.
    # Un arrêt entre les deux écritures ne refacture donc pas le lot.
    billed = bool(state.get("billed"))
    spend = None
    if spend_file and not billed:
        spend = load_spend(spend_file)
        if batch_billed(spend, batch_id):
            billed, spend = True, None
    collected = []
    for req in state["requests"]:
        line = by_cid.get(req["custom_id"])
        _, text, usage = result_text_and_usage(line) if line is not None else (None, None, {})
        if text is not None and spend is not None:
            record_usage(spend, usage, state["price_in"], state["price_out"], batch=True)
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
                 price_in=DEFAULT_PRICE_IN_USD_PER_MTOK,
                 price_out=DEFAULT_PRICE_OUT_USD_PER_MTOK):
    """Dépose un lot et écrit son état. Retourne le lot, ou ``None`` si rien n'est déposé.

    Dépôt d'un lot = appel payant : la gate (``TRANSLATE_ENABLED`` + ``--apply``)
    est vérifiée en amont, dans ``run_batch_cli``. Le plafond interdit seulement
    de déposer un nouveau lot quand la dépense cumulée l'a atteint. La fonction
    dépose exactement le ``plan`` qu'on lui passe : la borne par lot
    (``--max-cells``) est appliquée par l'appelant, ``run_batch_cli``, qui passe
    ``plan[:cap]``.
    """
    key = key or anthropic_key()
    if not key:
        raise ValueError(KEY_MISSING)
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
    ``None`` s'il ne l'est pas encore — rien n'est repayé dans aucun cas. Une
    réponse n'est posée que si sa ligne porte le ``src_hash`` du dépôt et si
    elle est entière ; les autres restent à traduire. ``langs`` : langues des
    lignes ``verbatim`` posées dans le même écrit (aucun appel).
    """
    key = key or anthropic_key()
    if not key:
        raise ValueError(KEY_MISSING)
    if already_collected(state_path):
        print(f"[batch] lot déjà relevé ({state_path}) : rien à refaire.", file=sys.stderr)
        return 0, 0
    collected = fetch_collected(state_path, key, base_url, spend_file)
    if collected is None:
        return None
    index = {(r.get("notebook"), r.get("cell_id")): i for i, r in enumerate(rows)}
    done = fails = 0
    for req, text, usage in collected:
        idx = index.get((req.get("notebook"), req.get("cell_id")))
        if idx is None or not req.get("src_hash") or rows[idx].get("src_hash") != req["src_hash"]:
            # La ligne a bougé ou sa source a changé depuis le dépôt (T1 a pu
            # réextraire le CSV) : la traduction ne va sur aucune autre cellule.
            fails += 1
            print(f"  [FAIL] lot {req['custom_id']} : ligne absente ou source modifiée "
                  f"depuis le dépôt ({str(req.get('notebook', '')).split('/')[-1]} "
                  f"{str(req.get('cell_id', ''))[:8]})->{req['lang']}", file=sys.stderr)
            continue
        if usage.get("stop_reason") != STOP_REASON_COMPLETE or not (text or "").strip():
            fails += 1
            print(f"  [FAIL] lot {req['custom_id']} : requête en échec, réponse tronquée "
                  f"ou vide (stop_reason={usage.get('stop_reason')})->{req['lang']}",
                  file=sys.stderr)
            continue
        row = rows[idx]
        if row.get("cell_type") == "code":
            lang = language_from_notebook(row.get("notebook", "")) \
                or detect_code_language(row.get("text_fr", ""))
            ok, errors = compare_code_cell(lang, row.get("text_fr", ""), text.strip())
            if not ok:
                fails += 1
                print(f"[guard] {str(req.get('notebook', '')).split('/')[-1]} "
                      f"{str(req.get('cell_id', ''))[:8]} refusée: "
                      f"{errors[0] if errors else 'écart inconnu'}", file=sys.stderr)
                continue
        row[f"text_{req['lang']}"] = text.strip()
        row[f"hash_{req['lang']}"] = cell_hash(row[f"text_{req['lang']}"])
        row[f"src_hash_{req['lang']}"] = req["src_hash"]
        done += 1
    # Même règle que la passe unitaire pour les lignes verbatim.
    verbatim_copies(rows, langs)
    write_csv(out_path, rows)
    # Le lot n'est marqué relevé qu'après l'écriture : une relève interrompue
    # avant l'écriture se rejoue, les résultats se relisent gratuitement.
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
