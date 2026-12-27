#!/usr/bin/env python3
"""Routage de la passerelle TTS multi-modeles -- les decisions, sans dependance.

Ce module ne s'appuie que sur la bibliotheque standard. Il est utilise par
`app.py` (qui, lui, a besoin de FastAPI et httpx), mais aussi charge tel quel
par le test de la route (`tests/test_tts_gateway_zonos3_route.py`) : ce test
est joue par la jambe « Scripts Tests (CPU) », ou ni fastapi ni httpx ne sont
installes. Un import qui echoue a la collection arreterait la collecte de
toute la jambe.

Le routage est ici, et non dans `app.py`, pour que la table des prefixes et
la politique des en-tetes soient verifiables sans demarrer de service.

Mesures et decisions associees : issue #25835 (tranche 4), la mesure
d'atteinte du service depuis le conteneur de la passerelle est dans le
README de `tts-zonos3`.
"""

from __future__ import annotations

import json
from typing import Mapping

# Service par defaut : la passerelle reste compatible avec l'API OpenAI,
# la route `/v1/audio/speech` tombe sur Kokoro.
DEFAULT_SERVICE = "kokoro"

# Prefixe de chemin -> service. Les prefixes sont testes dans cet ordre ;
# un chemin qui n'en porte aucun tombe sur le service par defaut.
SERVICE_PREFIXES = (
    ("tada/", "tada"),
    ("qwen/", "qwen"),
    ("zonos3/", "zonos3"),
)

# En-tetes de reponse que la passerelle rend au client. `x-seed` porte la
# graine reellement utilisee par ZONOS3 : sans elle, l'appelant ne peut pas
# rejouer une synthese a l'identique.
RELAYED_RESPONSE_HEADERS = ("x-seed",)

# En-tetes de requete qui ne sont jamais transmis a un service amont.
# `host` designate l'amont, pas le client : c'est l'URL qui le fixe.
HOP_BY_HOP_REQUEST_HEADERS = ("host",)


def resolve_upstream(path: str) -> tuple[str, str]:
    """Rend (service, chemin amont) pour un chemin de la passerelle.

    Le chemin recu est celui de la requete, sans la barre initiale :
    `/qwen/v1/audio/speech` est recu comme `qwen/v1/audio/speech`.
    """
    for prefix, service in SERVICE_PREFIXES:
        if path.startswith(prefix):
            return service, "/" + path[len(prefix):]
    return DEFAULT_SERVICE, "/" + path


def zonos3_upstream_headers(
    client_headers: Mapping[str, str], access_token: str
) -> dict[str, str]:
    """En-tetes de la requete envoyee au service ZONOS3.

    L'en-tete `Authorization` du client n'est pas transmis : il porte la cle
    de la passerelle (`TTS_GATEWAY_API_KEY`), pas le jeton du service. Le
    serveur ZONOS3 rend `403` sur toute route des que `ZONOS3_ACCESS_TOKEN`
    est arme -- cle de la passerelle presentee, il rendrait `403` de meme.
    La route presente donc le jeton du service quand il y en a un, et n'en
    presente aucun sinon.
    """
    headers = {
        name: value
        for name, value in client_headers.items()
        if name.lower() not in HOP_BY_HOP_REQUEST_HEADERS
        and name.lower() != "authorization"
    }
    if access_token:
        headers["authorization"] = f"Bearer {access_token}"
    return headers


def relayed_response_headers(upstream_headers: Mapping[str, str]) -> dict[str, str]:
    """En-tetes de reponse a rendre au client (liste blanche).

    Seuls les en-tetes nommes dans `RELAYED_RESPONSE_HEADERS` passent ; le
    reste de la reponse de l'amont n'est pas expose.
    """
    lowered = {name.lower(): value for name, value in upstream_headers.items()}
    return {name: lowered[name] for name in RELAYED_RESPONSE_HEADERS if name in lowered}


def decode_json_body(content: bytes) -> tuple[bool, object]:
    """Rend (est_json, valeur) pour un corps de reponse amont.

    Un corps qui n'est pas du JSON n'est pas une erreur : le runtime ZONOS3
    repond `Access denied` en `text/plain` sur un acces refuse, et ce corps
    doit pouvoir etre relaye tel quel, avec le statut de l'amont.
    """
    try:
        return True, json.loads(content)
    except ValueError:
        return False, None
