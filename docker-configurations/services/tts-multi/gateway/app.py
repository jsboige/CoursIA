#!/usr/bin/env python3
"""
Multi-Model TTS Gateway - Routes requests to appropriate TTS model

Path routing:
- /v1/audio/speech -> Kokoro (default, backward compatible)
- /tada/v1/audio/speech -> TADA 3B ML
- /qwen/v1/audio/speech -> Qwen3 TTS
- /zonos3/* -> ZONOS3-Mini (service on demand, token and seed handled)
"""

import os
import sys
import json
import logging
from fastapi import FastAPI, HTTPException, Request
from fastapi.responses import StreamingResponse, JSONResponse, Response
import httpx
from typing import Optional

# Le module de routage est un fichier voisin : on rend son chemin explicite,
# quel que soit le lanceur (uvicorn, python app.py). L'import est pose avant
# l'insertion du volume partage (/app/shared), pour que ce volume ne puisse
# pas masquer ce fichier.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import routing

# Auth middleware support (shared module mounted at /app/shared)
if os.path.exists("/app/shared/auth_middleware.py"):
    sys.path.insert(0, "/app/shared")
    from auth_middleware import setup_auth

# Configuration
KOKORO_SERVICE_URL = os.getenv("KOKORO_SERVICE_URL", "http://tts-kokoro:8000")
TADA_SERVICE_URL = os.getenv("TADA_SERVICE_URL", "http://tts-tada:8000")
QWEN_SERVICE_URL = os.getenv("QWEN_SERVICE_URL", "http://tts-qwen:8000")
# ZONOS3-Mini vit dans un compose distinct, sur son propre reseau, et son
# cycle de vie est « a la demande » (restart: "no"). La passerelle l'atteint
# donc par le port publie sur la boucle locale de l'hote, et non par son
# reseau : le rendre membre de `tts-network` lierait sa resurrection a la
# presence du projet compose de la passerelle.
# Mesure d'atteinte (2026-11-30, depuis le conteneur de la passerelle) :
# TCP `host.docker.internal:1919` joignable, `GET /v2/health` -> 200.
ZONOS3_SERVICE_URL = os.getenv(
    "ZONOS3_SERVICE_URL", "http://host.docker.internal:1919"
)
# Jeton du service ZONOS3. Vide = le service n'en exige pas. Quand il est
# arme, le serveur rend 403 sur toute route sans `Authorization: Bearer`, et
# la route `/zonos3/*` le presente a sa place (jamais la cle de la
# passerelle, qui n'est pas celle du service).
ZONOS3_ACCESS_TOKEN = os.getenv("ZONOS3_ACCESS_TOKEN", "")

# Configure logging
logging.basicConfig(level=logging.INFO)
logger = logging.getLogger(__name__)

# Voice mapping: OpenAI voice names -> model-specific voice names
QWEN_VOICE_MAP = {
    "alloy": "serena",
    "echo": "aiden",
    "fable": "vivian",
    "onyx": "dylan",
    "nova": "ono_anna",
    "shimmer": "sohee",
}

app = FastAPI(
    title="Multi-Model TTS Gateway",
    description="OpenAI-compatible TTS API with 3 models: Kokoro, TADA, Qwen3",
    version="1.0.0"
)

# Setup auth if available
try:
    setup_auth(app)
except Exception:
    logger.warning("Auth middleware not available - gateway running without auth")

# Async HTTP client for upstream requests
client = httpx.AsyncClient(timeout=300.0)


@app.get("/health")
async def health_check():
    """Health check endpoint."""
    return {"status": "healthy", "models": ["kokoro", "tada", "qwen"]}


@app.get("/v1/models")
async def list_models():
    """List available TTS models (OpenAI-compatible format)."""
    return {
        "object": "list",
        "data": [
            {
                "id": "kokoro",
                "name": "Kokoro TTS",
                "description": "Fast, lightweight TTS model (default)",
                "path": "/v1/audio/speech"
            },
            {
                "id": "tada",
                "name": "TADA 3B ML",
                "description": "HumeAI's advanced TTS model",
                "path": "/tada/v1/audio/speech"
            },
            {
                "id": "qwen3",
                "name": "Qwen3 TTS",
                "description": "Qwen's high-quality TTS with custom voice",
                "path": "/qwen/v1/audio/speech"
            }
        ]
    }


@app.get("/v1/voices")
async def list_voices():
    """List available voices (OpenAI-compatible format)."""
    return {
        "voices": [
            {"id": "alloy", "name": "Alloy", "models": ["kokoro", "tada", "qwen"]},
            {"id": "echo", "name": "Echo", "models": ["kokoro", "tada", "qwen"]},
            {"id": "fable", "name": "Fable", "models": ["kokoro", "tada", "qwen"]},
            {"id": "onyx", "name": "Onyx", "models": ["kokoro", "tada", "qwen"]},
            {"id": "nova", "name": "Nova", "models": ["kokoro", "tada", "qwen"]},
            {"id": "shimmer", "name": "Shimmer", "models": ["kokoro", "tada", "qwen"]},
        ]
    }


def remap_voice_for_qwen(body: bytes) -> bytes:
    """Remap OpenAI voice names to Qwen3 native voice names in request body."""
    try:
        data = json.loads(body)
        voice = data.get("voice", "")
        if voice in QWEN_VOICE_MAP:
            data["voice"] = QWEN_VOICE_MAP[voice]
            logger.info(f"Remapped voice '{voice}' -> '{data['voice']}' for Qwen3")
            return json.dumps(data).encode("utf-8")
    except (json.JSONDecodeError, AttributeError):
        pass
    return body


async def proxy_request(
    request: Request,
    service_url: str,
    path: str,
    transform_body=None,
    upstream_headers=None,
    relayed_headers=()
):
    """Proxy request to upstream TTS service.

    `upstream_headers` remplace les en-tetes deduits de la requete cliente
    (route ZONOS3 : le jeton du service se presente a la place de la cle de
    la passerelle). `relayed_headers` nomme les en-tetes de reponse de
    l'amont a rendre au client.
    """
    upstream_url = f"{service_url}{path}"

    # Forward headers
    if upstream_headers is None:
        headers = dict(request.headers)
        headers.pop("host", None)  # Remove host header
    else:
        headers = dict(upstream_headers)

    # Get request body
    body = await request.body()

    # Apply body transformation if needed
    if transform_body and request.method == "POST":
        body = transform_body(body)
        # Update content-length after transformation
        headers["content-length"] = str(len(body))

    logger.info(f"Proxying {request.method} {upstream_url}")

    try:
        # Proxy the request
        response = await client.request(
            method=request.method,
            url=upstream_url,
            headers=headers,
            content=body,
            params=request.query_params
        )

        content_type = response.headers.get("content-type", "")

        # Handle audio responses - return raw bytes directly
        if "audio" in content_type:
            response_headers = {
                "content-disposition": response.headers.get(
                    "content-disposition", 'attachment; filename="speech.wav"'
                )
            }
            # En-tetes de reponse relays (liste blanche) : `X-Seed` porte la
            # graine reellement utilisee par ZONOS3, c'est elle que l'appelant
            # doit pouvoir relire pour rejouer la meme synthese.
            for name in relayed_headers:
                value = response.headers.get(name)
                if value is not None:
                    response_headers[name] = value
            return Response(
                content=response.content,
                status_code=response.status_code,
                media_type=content_type,
                headers=response_headers
            )
        else:
            # Handle JSON responses. A body that is not JSON (an error page
            # of the service, the `Access denied` of the ZONOS3 runtime) is
            # relayed as is, with the status of the upstream: a 403 stays a
            # readable 403, it is not turned into a 500 of the gateway.
            is_json, payload = routing.decode_json_body(response.content)
            if not is_json:
                # Le type de media est repris sans ses parametres : la
                # passerelle les ajoute elle-meme (un `charset` duplique dans
                # l'en-tete ne veut rien dire).
                media_type = content_type.split(";")[0].strip() or "text/plain"
                return Response(
                    content=response.content,
                    status_code=response.status_code,
                    media_type=media_type,
                    headers=routing.relayed_response_headers(response.headers)
                    if relayed_headers else None
                )
            return JSONResponse(
                content=payload,
                status_code=response.status_code,
                headers=routing.relayed_response_headers(response.headers)
                if relayed_headers else None
            )

    except httpx.RequestError as e:
        logger.error(f"Upstream request failed: {e}")
        raise HTTPException(status_code=503, detail=f"Service unavailable: {str(e)}")


@app.api_route("/{path:path}", methods=["GET", "POST"])
async def gateway_handler(request: Request, path: str):
    """
    Route requests to appropriate TTS service based on path prefix.

    Path patterns:
    - /tada/* -> TADA service
    - /qwen/* -> Qwen service (with voice name remapping)
    - /zonos3/* -> ZONOS3 service (service token presented, X-Seed relayed)
    - /v1/*, /* -> Kokoro service (default)
    """
    service, upstream_path = routing.resolve_upstream(path)

    if service == "qwen":
        # Voice remapping: OpenAI alias -> Qwen3 native speaker name
        return await proxy_request(
            request, QWEN_SERVICE_URL, upstream_path,
            transform_body=remap_voice_for_qwen
        )

    elif service == "zonos3":
        # Le jeton du service est presente a la place de la cle de la
        # passerelle, et l'en-tete `X-Seed` de la reponse est rendu au client.
        return await proxy_request(
            request, ZONOS3_SERVICE_URL, upstream_path,
            upstream_headers=routing.zonos3_upstream_headers(
                request.headers, ZONOS3_ACCESS_TOKEN
            ),
            relayed_headers=routing.RELAYED_RESPONSE_HEADERS
        )

    elif service == "tada":
        return await proxy_request(request, TADA_SERVICE_URL, upstream_path)

    else:
        # Default to Kokoro service
        return await proxy_request(request, KOKORO_SERVICE_URL, upstream_path)


if __name__ == "__main__":
    import uvicorn
    uvicorn.run(app, host="0.0.0.0", port=8000)
