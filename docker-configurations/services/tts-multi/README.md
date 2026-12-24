# Multi-Model TTS Service

OpenAI-compatible TTS API with 3 models: Kokoro, TADA 3B ML, and Qwen3 TTS.

## Architecture

```
┌─────────────────────────────────────────────────────────────┐
│                    Gateway (Port 8196)                      │
│  Routes requests to appropriate model based on path prefix  │
└─────────────────────────────────────────────────────────────┘
           │                    │                    │
           ▼                    ▼                    ▼
    ┌──────────┐         ┌──────────┐         ┌──────────┐
    │ Kokoro   │         │   TADA   │         │  Qwen3   │
    │  :8000   │         │  :8000   │         │  :8000   │
    │ Internal │         │ Internal │         │ Internal │
    └──────────┘         └──────────┘         └──────────┘
```

## Path Routing

| Path | Model | Description |
|------|-------|-------------|
| `/v1/audio/speech` | Kokoro | Default, backward compatible |
| `/tada/v1/audio/speech` | TADA 3B ML | HumeAI's advanced TTS |
| `/qwen/v1/audio/speech` | Qwen3 TTS | Qwen's high-quality TTS |
| `/zonos3/*` | ZONOS3-Mini | Service distinct, demarre a la demande (voir plus bas) |

## ZONOS3-Mini (service externe, route `/zonos3/*`)

ZONOS3-Mini n'est pas un modele de ce compose : il vit dans
`docker-configurations/services/tts-zonos3/`, sur son propre reseau, et son cycle de vie
est « a la demande » (`restart: "no"` — le runtime ne sait pas mettre le modele en veille,
donc le conteneur ne reside que le temps qu'on le laisse tourner).

La passerelle l'atteint par un **port publie sur l'hote**, et non par
son reseau : le rendre membre de `tts-network` lierait sa resurrection a la presence du
projet compose de la passerelle.

| Variable | Defaut | Role |
|----------|--------|------|
| `ZONOS3_SERVICE_URL` | `http://host.docker.internal:1919` | URL du service, vue depuis le conteneur de la passerelle |
| `ZONOS3_ACCESS_TOKEN` | vide | Jeton du service, presente par la route quand il est arme |

Sous Docker Engine (Linux), `host.docker.internal` n'existe pas de lui-meme et le port
publie sur la boucle locale n'est pas joignable d'un conteneur. Demarrer la passerelle
avec sa surcharge :

```bash
docker compose -f docker-compose.yml -f docker-compose-linux.yml up -d
```

et ZONOS3 avec la sienne : section « Demarrage » de
[`../tts-zonos3/README.md`](../tts-zonos3/README.md). Docker Desktop n'a besoin d'aucune
des deux.

**Mesure d'atteinte (2026-11-30, depuis le conteneur de la passerelle)** : TCP
`host.docker.internal:1919` joignable, `GET /v2/health` -> 200 `{"status":"ok"}`,
`GET /v2/speakers` -> 27 voix, `POST /v2/generate` -> 200 `audio/wav` (52 964 octets) avec
l'en-tete `X-Seed: 42`.

**Sous Docker Engine (2026-12-22, images de remplacement, sans le vrai service)** : sans
surcharge, `no such host` ; avec celle de la passerelle seule, `connection refused` ; avec
les deux, 200.

**Deux reglages que la route impose, et qui ne sont pas des commodites :**

- **Le jeton du service remplace la cle de la passerelle.** Le serveur ZONOS3 rend `403`
  sur toute route des que `ZONOS3_ACCESS_TOKEN` est arme. L'en-tete `Authorization` du
  client de la passerelle porte la cle de la passerelle (`TTS_GATEWAY_API_KEY`), pas celle
  du service : la route la retire et presente le jeton du service a la place.
- **`X-Seed` est rendu au client.** Cet en-tete porte la graine reellement utilisee par
  ZONOS3 ; sans lui, l'appelant ne peut pas rejouer une synthese a l'identique.

Le service doit tourner avant l'appel (`docker compose -f ../tts-zonos3/docker-compose.yml up -d`,
`ZONOS3_MODELS_PATH` obligatoire — cf. le README du service ; sous Linux, ajouter
`-f ../tts-zonos3/docker-compose-linux.yml`). Amont injoignable, la
passerelle rend `503 Service unavailable` (chemin `httpx.RequestError` de `proxy_request`).

## Models

### Kokoro TTS
- **Model**: Kokoro v0.19
- **VRAM**: ~2GB
- **Speed**: Fast
- **Voices**: 6 (af_sky, am_adam, af_bella, am_michael, af_nova, af_sarah)

### TADA 3B ML
- **Model**: HumeAI/tada-3b-ml
- **VRAM**: ~6GB
- **Speed**: Medium
- **Voices**: 1 (default)

### Qwen3 TTS
- **Model**: Qwen/Qwen3-TTS-12Hz-1.7B-CustomVoice
- **VRAM**: ~4GB
- **Speed**: Medium
- **Voices**: speakers natifs CustomVoice en snake_case (`serena`, `aiden`, `vivian`, …) ; alias OpenAI acceptes via remappage gateway (`alloy`, `echo`, `fable`, `onyx`, `nova`, `shimmer`)

## Setup

1. **Copy environment file**:
   ```bash
   cp .env.example .env
   ```

2. **Edit .env** to configure GPU IDs and paths:
   ```bash
   KOKORO_GPU_ID=1
   TADA_GPU_ID=1
   QWEN_GPU_ID=1
   ```

**Sous Linux**, avant le premier demarrage, creer le dossier monte (sinon Docker le cree
au nom de root) et le donner a l'uid 1000 des conteneurs, depuis ce dossier :

```bash
mkdir -p models && sudo chown 1000:1000 models
```

3. **Start services**:
   ```bash
   docker compose up -d
   ```

4. **Check status**:
   ```bash
   docker compose ps
   docker compose logs -f
   ```

## Usage Examples

### Using Kokoro (default)
```python
import requests

response = requests.post(
    "http://localhost:8196/v1/audio/speech",
    json={
        "model": "kokoro",
        "input": "Hello, world!",
        "voice": "alloy"
    }
)

with open("kokoro_speech.wav", "wb") as f:
    f.write(response.content)
```

### Using TADA
```python
response = requests.post(
    "http://localhost:8196/tada/v1/audio/speech",
    json={
        "model": "tada",
        "input": "Hello, world!",
        "voice": "alloy"
    }
)
```

### Using Qwen3 (CustomVoice)
```python
response = requests.post(
    "http://localhost:8196/qwen/v1/audio/speech",
    headers={"Authorization": "Bearer <API_KEY>"},  # variable API_KEY du .env tts-multi
    json={
        "model": "Qwen/Qwen3-TTS-12Hz-1.7B-CustomVoice",
        "input": "Bonjour le monde !",
        "voice": "serena",           # speaker natif CustomVoice (snake_case)
        "language": "French",
        "response_format": "wav"
    }
)
```

**Forme vérifiée en live** (2026-10-17) : cette requête exacte rend HTTP 200 avec un WAV PCM 16-bit mono 24 kHz. Points mesurés :

- le champ `model` prend l'identifiant complet `Qwen/Qwen3-TTS-12Hz-1.7B-CustomVoice`, pas un alias court ;
- les speakers natifs CustomVoice s'écrivent en snake_case (`serena`, `aiden`, `vivian`) ; les alias OpenAI (`alloy`, `echo`, …) passent par la table de remappage du gateway (`remap_voice_for_qwen`) ;
- `language` est respecté (`French` pour le narrateur français) ;
- l'authentification est Bearer sur la variable `API_KEY` du service.

## API Endpoints

### Gateway (Port 8196)

- `GET /health` - Health check
- `GET /v1/models` - List available models
- `GET /v1/voices` - List available voices
- `POST /v1/audio/speech` - Generate speech (Kokoro)
- `POST /tada/v1/audio/speech` - Generate speech (TADA)
- `POST /qwen/v1/audio/speech` - Generate speech (Qwen3)
- `POST /zonos3/v2/generate` - Generate speech (ZONOS3-Mini, service demarre a la demande)

### Individual Services (Internal, Port 8000)

Each TTS service exposes the same endpoints internally:
- `GET /health` - Service health check
- `GET /v1/models` - Model info
- `GET /v1/voices` - Available voices
- `POST /v1/audio/speech` - Generate speech

## GPU Allocation

Default configuration (adjust in .env):
- All models on GPU 1 (RTX 3090, 24GB)
- Total VRAM: ~12GB (Kokoro 2GB + TADA 6GB + Qwen3 4GB)

For separate GPUs:
```bash
KOKORO_GPU_ID=0  # RTX 3080 Ti, 16GB
TADA_GPU_ID=1    # RTX 3090, 24GB
QWEN_GPU_ID=1    # RTX 3090, 24GB
```

## Model Management

### Lazy Loading
Models are loaded on first request and unloaded after idle timeout (default: 1200s).

### Preload All Models
Set `PRELOAD_MODEL=true` in .env to load all models on startup.

### Adjust Idle Timeout
```bash
IDLE_TIMEOUT=1800  # 30 minutes
```

## Troubleshooting

### Check GPU Usage
```bash
nvidia-smi
```

### View Logs
```bash
docker compose logs -f tts-gateway
docker compose logs -f tts-kokoro
docker compose logs -f tts-tada
docker compose logs -f tts-qwen
```

### Restart Services
```bash
docker compose restart tts-gateway
docker compose restart tts-tada
docker compose restart tts-qwen
```

### Rebuild Services
```bash
docker compose up -d --build
```

## Integration with Notebooks

Update `MyIA.AI.Notebooks/GenAI/Audio/.env`:
```bash
# Multi-Model TTS Gateway
TTS_API_URL=http://localhost:8196
TTS_API_MODELS=kokoro,tada,qwen3

# Model-specific endpoints (optional)
KOKORO_TTS_URL=http://localhost:8196/v1/audio/speech
TADA_TTS_URL=http://localhost:8196/tada/v1/audio/speech
QWEN_TTS_URL=http://localhost:8196/qwen/v1/audio/speech
```

Pour le client CustomVoice (`prosody_lab/qwen_tts_client.py`, série Audio v4), deux variables sont **obligatoires** — les défauts embarqués du client prédatent le routage par chemin du gateway :

```bash
# Le prefix /qwen est OBLIGATOIRE : sans lui, la requete tombe sur Kokoro
# (route par defaut du gateway) et rend une voix anglaise silencieusement.
QWEN_GATEWAY_URL=http://localhost:8196/qwen
# Le modele servi par tts-qwen est CustomVoice ; l'identifiant VoiceDesign
# pris par defaut par le client n'est pas servi par ce conteneur.
QWEN_MODEL=Qwen/Qwen3-TTS-12Hz-1.7B-CustomVoice
```

Sans ces deux surcharges, un appel « Qwen » du client aboutit à Kokoro sans aucune erreur — risque de regression documente dans #19454 (la docstring « verified live sans prefix /qwen » du client decrit un deploiement direct-vLLM anterieur au gateway-proxy).

## Voice Mapping

| OpenAI Voice | Kokoro | TADA | Qwen3 |
|--------------|--------|------|-------|
| alloy | af_sky | default | serena |
| echo | am_adam | default | aiden |
| fable | af_bella | default | vivian |
| onyx | am_michael | default | dylan |
| nova | af_nova | default | ono_anna |
| shimmer | af_sarah | default | sohee |
