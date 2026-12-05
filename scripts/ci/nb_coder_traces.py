"""Lecture et normalisation des traces nb-coder (tokens et verdicts)."""
from __future__ import annotations

import json
from typing import Any

NON_MESURE = "non mesuré"


def lire_traces(chemin: str | None) -> tuple[dict, str]:
    """Lit les traces du driver et du relais.

    Rend `(index, provenance)`. L'index associe un nom de modèle à
    `{"tokens": …, "refus": …}` — chaque valeur porte **le chemin** de sa
    source. Un fichier absent ou muet rend un index vide : la cellule portera
    « non mesuré », jamais un zéro.
    """
    if not chemin:
        return {}, "aucune trace fournie (--traces absent)"
    try:
        with open(chemin, encoding="utf-8") as flux:
            brut = flux.read()
    except OSError as exc:
        return {}, f"trace illisible : {exc}"
    index: dict[str, dict] = {}
    try:
        enregistre = json.loads(brut)
        lignes = enregistre if isinstance(enregistre, list) else [enregistre]
    except json.JSONDecodeError:
        lignes = []
        for ligne in brut.splitlines():
            ligne = ligne.strip()
            if not ligne:
                continue
            try:
                lignes.append(json.loads(ligne))
            except json.JSONDecodeError:
                continue
    for enregistrement in lignes:
        if not isinstance(enregistrement, dict):
            continue
        # Le driver stocke un résumé par PR : `verify` porte le verdict et le
        # modèle du vérificateur ; `calls[]` porte les appels de production
        # (modèle d'entrée + compteurs UsageMeter). On transforme ces vraies
        # structures en lignes normalisées, en gardant leur provenance fichier.
        records = []
        verification = enregistrement.get("verify")
        if isinstance(verification, dict) and verification:
            records.append({**verification, "issue": enregistrement.get("issue"), "_role": "verify"})
        appels = enregistrement.get("calls")
        if isinstance(appels, list):
            records.extend({**appel, "issue": enregistrement.get("issue"), "_role": "call"}
                           for appel in appels if isinstance(appel, dict))
        if not records:
            # Forme du résumé driver : model_used + usage du vérificateur en
            # premier niveau, appels de production dans calls[].
            if enregistrement.get("model_used") or enregistrement.get("usage"):
                records.append({
                    "model_used": enregistrement.get("model_used"),
                    "usage": enregistrement.get("usage"),
                    "verdict": enregistrement.get("verdict"),
                    "issue": enregistrement.get("issue"),
                    "_role": "verify",
                })
            else:
                records = [enregistrement]
        for record in records:
            _ajouter_trace(index, record, chemin)
    agrégé: dict[str, dict] = {}
    for (_issue, modele), entree in index.items():
        cible = agrégé.setdefault(modele, {
            # Comme dans l'index par issue : aucun compteur lu => `None`.
            "tokens": None, "tokens_mesures": 0, "tokens_source": chemin,
            "refus": None, "refus_source": f"{NON_MESURE} ({chemin})",
            "refus_mesure": 0, "runs": [],
        })
        if entree["tokens"] is not None:
            cible["tokens"] = (cible["tokens"] or 0) + entree["tokens"]
            cible["tokens_mesures"] += entree["tokens_mesures"]
        cible["runs"].extend(entree["runs"])
        if entree["refus_mesure"]:
            cible["refus"] = bool(cible["refus"]) or bool(entree["refus"])
            cible["refus_mesure"] += entree["refus_mesure"]
            cible["refus_source"] = chemin
    index.update(agrégé)
    return index, chemin


def _ajouter_trace(index: dict, enregistrement: dict, chemin: str) -> None:
    modele = (enregistrement.get("model") or enregistrement.get("model_used")
              or enregistrement.get("served_model"))
    issue = enregistrement.get("issue")
    if not modele or issue is None:
        return
    cle = (int(issue), str(modele))
    entree = index.setdefault(cle, {
        # `tokens` reste `None` tant qu'aucun compteur n'a été lu : une trace
        # muette ne doit JAMAIS produire un zéro (le zéro se lirait « ce modèle
        # n'a consommé aucun token »).
        "tokens": None,
        "tokens_mesures": 0,
        "tokens_source": chemin,
        "refus": None,
        "refus_source": f"{NON_MESURE} ({chemin})",
        "refus_mesure": 0,
        "runs": [],
    })
    usage = enregistrement.get("usage")
    tokens = enregistrement.get("tokens")
    if tokens is None and isinstance(usage, dict):
        prompt = usage.get("prompt_tokens")
        completion = usage.get("completion_tokens")
        total = usage.get("total_tokens")
        if isinstance(total, int):
            tokens = total
        elif isinstance(prompt, int) and isinstance(completion, int):
            tokens = prompt + completion
    if tokens is None and isinstance(usage, dict):
        for cle_usage in ("generation_tokens_total", "engine_tokens_delta"):
            valeur = usage.get(cle_usage)
            if isinstance(valeur, int):
                tokens = valeur
                break
    if tokens is None:
        for cle_usage in ("generation_tokens_total", "engine_tokens_delta"):
            valeur = enregistrement.get(cle_usage)
            if isinstance(valeur, int):
                tokens = valeur
                break
    if tokens is not None:
        entree["tokens"] = (entree["tokens"] or 0) + tokens
        entree["tokens_mesures"] += 1

    verdict = enregistrement.get("verdict")
    refus = None
    if verdict is not None:
        statut = str(verdict).strip().lower()
        if statut in {"approve", "approved", "accept", "accepted", "ok", "pass", "passed"}:
            refus = False
        elif statut in {"reject", "rejected", "changes_requested", "error", "failed", "fail"}:
            refus = True
    elif isinstance(enregistrement.get("refus"), bool):
        refus = enregistrement["refus"]
    if refus is not None:
        entree["refus"] = bool(entree["refus"]) or refus
        entree["refus_source"] = chemin
        entree["refus_mesure"] += 1
    entree["runs"].append({
        "issue": int(issue), "verdict": verdict, "refus": refus,
        "tokens": tokens, "role": enregistrement.get("_role"), "source": chemin,
    })
    entree["trace_source"] = chemin
