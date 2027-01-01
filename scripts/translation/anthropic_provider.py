#!/usr/bin/env python3
"""Fournisseur Anthropic du moteur T3 de traduction (#35372, étape 1).

Trois pièces, stdlib seulement :

  - **Messages API** (`POST /v1/messages`) : appel unitaire, texte et usage ;
  - **Batch API** (`POST /v1/messages/batches`, `GET .../{id}`,
    `GET .../{id}/results`) : dépôt d'un lot, état, relève JSONL. Un lot est
    facturé la moitié du prix d'un appel unitaire (constante `BATCH_DISCOUNT`) ;
  - **compteur de dépense** : jetons facturés (entrée, sortie) et coût en USD,
    tenus dans un fichier JSON, arrêt au plafond passé en argument.

Adresse **explicite** : la base est la constante `ANTHROPIC_BASE_URL`
(`https://api.anthropic.com`). La variable `ANTHROPIC_BASE_URL` de
l'environnement n'est JAMAIS lue : sur les postes de la flotte elle peut
pointer ailleurs. Clé : `ANTHROPIC_API_KEY`, lue dans l'environnement seul
(secrets-hygiene.md : aucun littéral, aucun défaut).

Barème par défaut : Haiku 5.5, surchargeable par `--price-in` / `--price-out`.
Le palier long est appliqué aux tarifs par défaut pour ce modèle. Le compteur
est une estimation, pas une facture ni une garantie de plafond avant appel.

Réponses incomplètes : l'usage rendu porte aussi `stop_reason`. L'appelant ne
garde une réponse que si elle vaut `end_turn` ; une réponse tronquée
(`max_tokens`) ou refusée est consommée et facturée, mais jamais posée comme
si elle était finie.
"""
from __future__ import annotations

import json
import math
import os
import tempfile
import time
import urllib.request

# Adresse explicite : la variable d'environnement ANTHROPIC_BASE_URL n'est pas lue.
ANTHROPIC_BASE_URL = "https://api.anthropic.com"
ANTHROPIC_VERSION = "2023-06-01"
DEFAULT_MODEL = os.environ.get("TRANSLATE_MODEL_ANTHROPIC", "claude-haiku-5-5")

# Haiku 5.5, USD par million de jetons, tarif jusqu'à 100 000 jetons d'entrée.
# https://platform.claude.com/docs/en/about-claude/pricing (relevé 2026-12-30).
DEFAULT_PRICE_IN_USD_PER_MTOK = 0.1
DEFAULT_PRICE_OUT_USD_PER_MTOK = 0.5
# API Batch : moitié du prix (constante de politique, pas une remise négociée).
BATCH_DISCOUNT = 0.5

# Seul arrêt qui livre une réponse entière. Les autres valeurs de stop_reason
# (max_tokens, refusal, stop_sequence, tool_use...) laissent la cellule à traduire.
STOP_REASON_COMPLETE = "end_turn"

# Clé absente : même formulation que la voie OpenAI de ``translate_csv.run_translations``.
KEY_MISSING = ("Aucune clé API trouvée. Définir ANTHROPIC_API_KEY dans l'environnement. "
               "Jamais de littéral inline (secrets-hygiene.md).")


def anthropic_key() -> str | None:
    """Clé Anthropic lue dans l'environnement seul (None si absente)."""
    return os.getenv("ANTHROPIC_API_KEY") or None


def _text_of(content: list) -> str:
    """Concatène les blocs de texte d'une réponse (`content[].text`)."""
    return "".join(b.get("text", "") for b in content or [] if b.get("type") == "text")


def validate_usage(usage: dict) -> None:
    """Refuse une comptabilité incomplète ou mal formée après une réponse."""
    required = ("input_tokens", "output_tokens")
    optional = ("cache_read_input_tokens", "cache_creation_input_tokens")
    if not isinstance(usage, dict):
        raise ValueError("usage de jetons invalide")
    for key in required + optional:
        if key not in usage and key in optional:
            continue
        value = usage.get(key)
        if type(value) is not int or value < 0:
            raise ValueError(f"usage de jetons invalide ou absent : {key}")


def _usage_of(message: dict) -> dict:
    """Usage d'une réponse, complété par son `stop_reason` (jetons + arrêt)."""
    usage = dict((message.get("usage") or {}))
    usage["stop_reason"] = message.get("stop_reason")
    return usage


def _request(url: str, payload: dict | None, key: str, timeout: int = 240) -> str:
    """Requête HTTP JSON vers l'API Anthropic. Retourne le corps texte."""
    data = None if payload is None else json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=data,
        method="GET" if payload is None else "POST",
        headers={
            "x-api-key": key,
            "anthropic-version": ANTHROPIC_VERSION,
            "content-type": "application/json",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read().decode("utf-8")


def call_messages(system: str, user: str, model: str, key: str, max_tokens: int,
                  base_url: str = ANTHROPIC_BASE_URL, timeout: int = 240):
    """Messages API unitaire. Retourne ``(texte, dt, usage)``.

    ``usage`` vaut ``{"input_tokens", "output_tokens", "stop_reason"}``.
    """
    payload = {
        "model": model,
        "max_tokens": max_tokens,
        "system": system,
        "messages": [{"role": "user", "content": user}],
    }
    t0 = time.time()
    body = _request(base_url.rstrip("/") + "/v1/messages", payload, key, timeout)
    dt = time.time() - t0
    resp = json.loads(body)
    return _text_of(resp.get("content")), dt, _usage_of(resp)


def create_batch(requests: list[dict], key: str, base_url: str = ANTHROPIC_BASE_URL,
                 timeout: int = 120) -> dict:
    """Dépose un lot de requêtes Messages. Retourne l'objet lot (id, processing_status)."""
    return json.loads(_request(base_url.rstrip("/") + "/v1/messages/batches",
                               {"requests": requests}, key, timeout))


def get_batch(batch_id: str, key: str, base_url: str = ANTHROPIC_BASE_URL,
              timeout: int = 120) -> dict:
    """État d'un lot (`GET /v1/messages/batches/{id}`)."""
    return json.loads(_request(f"{base_url.rstrip('/')}/v1/messages/batches/{batch_id}",
                               None, key, timeout))


def batch_ended(batch: dict) -> bool:
    """Vrai quand le lot est terminé (`processing_status == "ended"`)."""
    return batch.get("processing_status") == "ended"


def results_url(batch_id: str, base_url: str = ANTHROPIC_BASE_URL) -> str:
    """URL des résultats, construite sur la base explicite (jamais sur results_url du lot)."""
    return f"{base_url.rstrip('/')}/v1/messages/batches/{batch_id}/results"


def fetch_batch_results(batch_id: str, key: str, base_url: str = ANTHROPIC_BASE_URL,
                        timeout: int = 300) -> list[dict]:
    """Lit le JSONL des résultats d'un lot terminé. Retourne les lignes décodées."""
    body = _request(results_url(batch_id, base_url), None, key, timeout)
    return [json.loads(line) for line in body.splitlines() if line.strip()]


def result_text_and_usage(line: dict):
    """``(custom_id, texte ou None, usage)`` pour une ligne de résultat de lot.

    ``None`` quand la requête a échoué : une requête en échec ne porte aucun
    message, donc rien à poser.
    """
    cid = line.get("custom_id")
    res = line.get("result") or {}
    if res.get("type") != "succeeded":
        return cid, None, {}
    msg = res.get("message") or {}
    return cid, _text_of(msg.get("content")), _usage_of(msg)


def result_error_type(line: dict):
    """Type d'erreur d'une requête de lot en échec (None si elle a réussi)."""
    res = line.get("result") or {}
    if res.get("type") == "succeeded":
        return None
    return (res.get("error") or {}).get("type") or res.get("type")


# ----------------------------------------------------------------------------
# Compteur de dépense (fichier JSON : jetons facturés + coût USD).
# ----------------------------------------------------------------------------
def new_spend() -> dict:
    return {"calls": 0, "input_tokens": 0, "output_tokens": 0, "cost_usd": 0.0}


def load_spend(path: str) -> dict:
    """Lit le compteur ; seul un fichier absent crée un compteur neuf.

    Un compteur illisible ou invalide suspend la passe pour préserver son état.
    Les anciens compteurs sans ``billed_batches`` restent lisibles.
    """
    try:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
    except FileNotFoundError:
        return new_spend()
    except (OSError, ValueError) as exc:
        raise ValueError(f"compteur de dépense illisible : {path}") from exc
    if not isinstance(data, dict):
        raise ValueError(f"compteur de dépense invalide : {path}")
    out = new_spend()
    if not all(key in data for key in out):
        raise ValueError(f"compteur de dépense incomplet : {path}")
    for key in out:
        value = data[key]
        if (type(value) not in (int, float) or not math.isfinite(value)
                or value < 0 or (key != "cost_usd" and type(value) is not int)):
            raise ValueError(f"champ {key} invalide dans le compteur : {path}")
        out[key] = value
    billed = data.get("billed_batches", [])
    if not isinstance(billed, list) or not all(isinstance(x, str) for x in billed):
        raise ValueError(f"billed_batches invalide dans le compteur : {path}")
    if "billed_batches" in data:
        out["billed_batches"] = list(billed)
    return {**data, **out}


def save_spend(path: str, spend: dict) -> None:
    """Remplace le compteur seulement après écriture complète du nouveau contenu."""
    directory = os.path.dirname(os.path.abspath(path))
    tmp_path = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", newline="\n",
                                         dir=directory, delete=False) as f:
            tmp_path = f.name
            json.dump(spend, f, indent=2, ensure_ascii=False)
            f.write("\n")
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp_path, path)
        tmp_path = None
    finally:
        if tmp_path is not None:
            os.unlink(tmp_path)


def cost_usd(input_tokens: int, output_tokens: int, price_in: float, price_out: float,
             batch: bool = False) -> float:
    """Coût en USD ; ``batch=True`` applique `BATCH_DISCOUNT`."""
    rate = BATCH_DISCOUNT if batch else 1.0
    return rate * (input_tokens * price_in + output_tokens * price_out) / 1_000_000.0


def resolve_prices(model: str, price_in: float | None, price_out: float | None) -> tuple:
    """Résout les tarifs et signale les composantes utilisant le barème Haiku."""
    default_in, default_out = price_in is None, price_out is None
    if model != "claude-haiku-5-5" and (default_in or default_out):
        raise ValueError("modèle Anthropic non tarifé : fournir --price-in et --price-out")
    price_in = DEFAULT_PRICE_IN_USD_PER_MTOK if default_in else price_in
    price_out = DEFAULT_PRICE_OUT_USD_PER_MTOK if default_out else price_out
    if any(not math.isfinite(p) or p <= 0 for p in (price_in, price_out)):
        raise ValueError("tarifs Anthropic invalides : valeurs finies et positives requises")
    return price_in, price_out, default_in, default_out


def record_usage(spend: dict, usage: dict, price_in: float, price_out: float,
                 batch: bool = False, model: str | None = None,
                 default_in: bool = False, default_out: bool = False) -> dict:
    """Ajoute l'usage au compteur, y compris celui d'une réponse incomplète.

    Le palier long Haiku 5.5 s'applique à toute la requête ; les tarifs
    personnalisés sont laissés à l'appelant. Les écritures de cache sont
    estimées au tarif une heure, par prudence, si leur durée est inconnue.
    """
    it = int(usage.get("input_tokens", 0) or 0)
    ot = int(usage.get("output_tokens", 0) or 0)
    cached = int(usage.get("cache_read_input_tokens", 0) or 0)
    written = int(usage.get("cache_creation_input_tokens", 0) or 0)
    if model == "claude-haiku-5-5" and it + cached + written > 100_000:
        if default_in:
            price_in *= 5
        if default_out:
            price_out *= 5
    spend["calls"] = int(spend.get("calls", 0)) + 1
    spend["input_tokens"] = int(spend.get("input_tokens", 0)) + it + cached + written
    spend["output_tokens"] = int(spend.get("output_tokens", 0)) + ot
    cost = cost_usd(it, ot, price_in, price_out, batch)
    cost += cost_usd(cached, 0, price_in * 0.1, price_out, batch)
    cost += cost_usd(written, 0, price_in * 2, price_out, batch)
    # Ne pas arrondir chaque appel : les fractions de microdollar s'accumulent.
    spend["cost_usd"] = math.fsum((float(spend.get("cost_usd", 0.0)), cost))
    return spend


def batch_billed(spend: dict, batch_id: str) -> bool:
    """Vrai si ce lot figure déjà dans le compteur (``billed_batches``)."""
    return batch_id in (spend.get("billed_batches") or [])


def mark_batch_billed(spend: dict, batch_id: str) -> dict:
    """Inscrit ``batch_id`` dans ``billed_batches`` (sans doublon), avant ``save_spend``.

    Marque d'idempotence d'un lot facturé : une relève rejouée après l'écriture
    du compteur mais avant celle de l'état ne recompte pas le lot.
    """
    billed = list(spend.get("billed_batches") or [])
    if batch_id not in billed:
        billed.append(batch_id)
    spend["billed_batches"] = billed
    return spend


def cap_reached(spend: dict, max_cost_usd: float | None) -> bool:
    """Vrai quand le plafond est atteint (``None`` = pas de plafond)."""
    return max_cost_usd is not None and float(spend.get("cost_usd", 0.0)) >= float(max_cost_usd)
