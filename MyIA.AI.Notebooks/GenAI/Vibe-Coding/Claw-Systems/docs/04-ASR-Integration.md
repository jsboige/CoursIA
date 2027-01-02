# Intégration ASR — Transcription vocale pour agents IA

> **État de cette page (relue le 31 décembre 2026).** Le pipeline est en service dans
> NanoClaw v2, côté hôte. Trois points de la version de juillet étaient devenus faux ou
> invérifiables : la machine hôte, le modèle que le client demande réellement, et un
> tableau de performance sans mesure derrière lui. Ils sont corrigés ou signalés
> ci-dessous ; les recettes d'appel sont conservées. Les parties nouvelles de la page
> ne portent ni adresse ni secret nouveaux.

## Vue d'ensemble

L'intégration ASR (Automatic Speech Recognition) permet aux agents IA de traiter des messages vocaux. Le pipeline utilise un endpoint Whisper heberge sur l'infrastructure locale.

Dans NanoClaw v2, la transcription se fait **côté hôte**, avant routage : l'agent ne
manipule jamais l'audio, il reçoit le texte.

## Architecture

```
Telegram (message vocal .ogg)
  → NanoClaw (hôte)
    → type MIME déduit de l'extension (pas de conversion de format)
    → POST <endpoint ASR>/audio/transcriptions
    → Texte transcrit
  → routage : le message porte « [Voice: <transcript>] »
  → LLM (traitement du texte)
  → Reponse Telegram
```

Le transcript est ajouté au texte du message que lit l'agent et, en parallèle, renvoyé
sur le canal par un écho (l'expéditeur voit que son message vocal a été compris).

## Le client de production

Le client est `src/transcription.ts` (correctif #12 du fork, appelé depuis le pont Chat
SDK de l'hôte). Lu dans le code le 31/12/2026 :

- **Activation.** La transcription n'est active que si `ASR_BASE_URL` **et**
  `ASR_API_KEY` sont tous deux renseignés. Sinon la fonction rend `null` sans appel
  réseau.
- **Requête.** `POST <ASR_BASE_URL>/audio/transcriptions`, authentification par jeton
  porteur, envoi multiparte depuis la mémoire (aucun aller-retour disque). Le corps
  porte `file` (avec son type MIME), `model`, et, s'ils sont renseignés, `language` et
  `prompt`. Aucun délai maximal n'est posé sur la requête.
- **Réponse.** JSON, champ `text`. Un texte vide est journalisé et rend `null`.
- **Réessais** (correctif #20) : trois tentatives au plus, seulement sur erreur réseau
  et sur réponse 5xx, avec une temporisation de 200 ms puis 600 ms. Une réponse 4xx ne
  se réessaie pas.
- **Échec** : après épuisement, `null`. Le message continue sa route sans transcript —
  l'agent ne sait pas qu'il y avait un vocal.

Types MIME déduits de l'extension : `.ogg` et `.oga` (`audio/ogg`), `.opus`
(`audio/opus`), `.mp3` (`audio/mpeg`), `.wav` (`audio/wav`), `.m4a` (`audio/mp4`),
`.flac` (`audio/flac`) ; toute autre extension part en `application/octet-stream`.

## Endpoint ASR

**URL** : `https://whisper-api.myia.io/v1/audio/transcriptions`

**Modèle** : l'endpoint annonce `large-v3-turbo` (son endpoint de santé, lu le
31/12/2026). La page de juillet précisait « faster-whisper » : c'est le moteur annoncé
alors, non revérifié.

**Hébergement** : la version de juillet indiquait une machine du cluster équipée d'une
RTX 3090. Ce que l'endpoint de santé rend le 31/12/2026 à 14:00 UTC ne correspond pas à
cette description :

```json
{"status":"healthy","model":"large-v3-turbo","device":"cuda","cuda_available":true,"gpu_name":"NVIDIA GeForce RTX 3080 Ti Laptop GPU","gpu_memory_gb":13.32,"model_loaded":false,"idle_seconds":348187.0,"idle_timeout":1200}
```

Soit le service a changé de machine depuis juillet, soit la ligne d'origine était
inexacte. La lane NanoClaw ne voit que l'endpoint, pas la machine : le point reste à
trancher par qui l'administre.

Ce même endpoint dit deux choses utiles à l'exploitation :

- **Le modèle est déchargé après vingt minutes d'inactivité** (`idle_timeout: 1200`).
  La première requête qui suit paie un démarrage à froid. Mesuré le 31/12/2026 à
  14:27 UTC, avec une seconde de silence : quinze secondes pour la première requête
  après quatre jours d'inactivité, moins d'une seconde pour celle d'après. Une latence
  élevée sur un message vocal isolé n'est donc pas une panne.
- **`idle_seconds` mesure l'inactivité.** Au moment de la lecture, il valait près de
  quatre jours : aucune transcription n'avait été demandée depuis le 27/12/2026. C'est
  un voyant d'usage, pas seulement de santé.

**Compatibilité** : API compatible OpenAI Whisper. Mesuré le 31/12/2026 à 14:27 UTC,
toujours avec une seconde de silence : `model=whisper-1`, `model=large-v3-turbo` et
`model` absent répondent tous trois `200`. Sans `language`, la réponse est rendue en
`en` — d'où l'intérêt de `ASR_LANGUAGE=fr` en production.

### Formats supportes

| Format | Extension | Note |
|--------|-----------|------|
| OGG Opus | `.ogg`, `.oga` | Format natif Telegram |
| Opus | `.opus` | Brut |
| WAV PCM | `.wav` | Non compresse |
| MP3 | `.mp3` | Comprime |
| FLAC | `.flac` | Sans perte |
| M4A | `.m4a` | Apple |

### Paramètres

Ce que le client NanoClaw envoie réellement :

| Paramètre | Envoyé | Valeur en production (31/12/2026) |
|-----------|--------|-----------------------------------|
| `file` | oui | Le message vocal, avec son type MIME |
| `model` | oui | `ASR_MODEL`, par défaut `whisper-1` côté client. La production n'a pas de clé `ASR_MODEL` : elle demande donc `whisper-1`, un nom que l'endpoint accepte alors qu'il s'annonce lui-même `large-v3-turbo` |
| `language` | si `ASR_LANGUAGE` est renseigné | `fr` — sans lui, l'endpoint répond en `en` |
| `prompt` | si `ASR_PROMPT` est renseigné | renseigné (aide au vocabulaire) |
| `response_format`, `temperature` | non | Le client lit du JSON et laisse le serveur sur ses défauts |

La version de juillet donnait `large-v3-turbo` comme valeur par défaut de `model` :
c'est le défaut côté client qui est `whisper-1`.

### Exemples

Les recettes ci-dessous sont celles de juillet, conservées telles quelles pour un test
manuel. Elles demandent `large-v3-turbo`, là où le client de production demande
`whisper-1`.

**cURL :**

```bash
curl -X POST https://whisper-api.myia.io/v1/audio/transcriptions \
  -F "file=@message_vocal.ogg" \
  -F "model=large-v3-turbo" \
  -F "language=fr"
```

**Python :**

```python
import requests

def transcribe(audio_path: str, language: str = "fr") -> str:
    response = requests.post(
        "https://whisper-api.myia.io/v1/audio/transcriptions",
        files={"file": open(audio_path, "rb")},
        data={"model": "large-v3-turbo", "language": language},
        timeout=30
    )
    response.raise_for_status()
    return response.json()["text"]
```

**Réponse :**

```json
{
  "text": "Bonjour, peux-tu me resumer les dernieres nouvelles ?",
  "language": "fr",
  "duration": 3.2
}
```

## Mesures et lecture des pannes

**La mesure qui a fondé le réessai (10 mai 2026, correctif #20).** Sur une journée, le
même endpoint a produit 142 transcriptions réussies, cinq erreurs réseau
(`fetch failed`) et deux erreurs 500. Avant le correctif, chaque échec était silencieux
pour l'utilisateur : pas d'écho, pas de transcript, le bot semblait ignorer le message
vocal. Le réessai couvre exactement ces deux classes d'échec.

**Lire un échec.** Lignes de journal à distinguer :

| Journal | Signification | Lecture |
|---|---|---|
| `Transcription network error` | La requête n'a pas abouti : DNS, TLS, connexion | Côté réseau entre l'hôte et l'endpoint, ou endpoint arrêté |
| `Transcription request failed` avec `status=5xx` | L'endpoint a répondu par une erreur serveur | Côté serveur ASR |
| `Transcription request failed` avec `status=4xx` | Rejet franc : jeton, format | Configuration — pas de réessai, à corriger |

**Latence.** La version de juillet portait un tableau de latence par durée d'audio
(cinq secondes d'audio en environ une seconde, jusqu'à cinq minutes en vingt secondes).
Aucune mesure conservée ne le soutient et il n'a pas été reproduit le 31/12/2026 : à ne
pas citer sans une nouvelle mesure. Ce qui est mesuré, c'est le démarrage à froid après
une longue inactivité (quinze secondes, voir plus haut).

## Monitoring

Vérifier la sante du service :

```bash
# Health check basique
curl -s https://whisper-api.myia.io/health

# Test fonctionnel
curl -X POST https://whisper-api.myia.io/v1/audio/transcriptions \
  -F "file=@test.wav" -F "model=large-v3-turbo"
```

L'endpoint de santé rend l'état, le modèle, l'appareil et sa mémoire, le chargement du
modèle, l'inactivité depuis la dernière requête et son seuil de déchargement. Un
`"status":"healthy"` avec `"model_loaded":false` est l'état normal d'un service au
repos — pas une panne. Il exige le jeton porteur comme les transcriptions : sans lui,
il répond `Missing or invalid Authorization header` (mesuré le 31/12/2026).

## Intégration dans un agent

Les deux schémas ci-dessous sont des patrons d'appel génériques, pour un agent écrit en
Python. Le client de production de NanoClaw est celui décrit en tête de page.

### Pattern recommande

```python
async def handle_voice_message(audio_bytes: bytes, format: str = "ogg") -> str:
    """Transcrit un message vocal via l'ASR."""
    files = {"file": (f"voice.{format}", audio_bytes)}
    data = {"model": "large-v3-turbo", "language": "fr"}

    async with httpx.AsyncClient() as client:
        response = await client.post(
            ASR_ENDPOINT,
            files=files,
            data=data,
            timeout=30.0
        )
        response.raise_for_status()
        return response.json()["text"]
```

### Gestion d'erreur

```python
async def safe_transcribe(audio_bytes: bytes) -> str | None:
    try:
        text = await handle_voice_message(audio_bytes)
        return text
    except httpx.TimeoutException:
        return "[Transcription indisponible - timeout]"
    except httpx.HTTPStatusError as e:
        return f"[Erreur ASR: {e.response.status_code}]"
    except Exception:
        return "[Transcription echouee]"
```

## Voir aussi

- [02 — Architecture NanoClaw](02-NanoClaw-Architecture.md)
- [03 — Guide de déploiement](03-NanoClaw-Deploy.md)
- [J1 — Journal d'exploitation](J1-NanoClaw-Journal-Exploitation.md)
- [GenAI Audio](../../../Audio/) — Notebooks sur le traitement audio
