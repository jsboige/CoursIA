#!/usr/bin/env python3
"""
Audio Helpers - Utilitaires pour les notebooks Audio, Speech & Musique
Fonctionnalites : chargement/playback audio, visualisation, wrappers STT/TTS
"""

import os
import io
import logging
from pathlib import Path
from typing import Optional, Tuple, Dict, Any

import numpy as np

logger = logging.getLogger('genai_coursia.audio')


# ============================================================================
# Chargement et sauvegarde audio
# ============================================================================

def load_audio(path: str, sr: Optional[int] = None) -> Tuple[np.ndarray, int]:
    """Charge un fichier audio et retourne (data, sample_rate).

    Args:
        path: Chemin vers le fichier audio
        sr: Sample rate cible (None = natif)

    Returns:
        Tuple (numpy array, sample rate)
    """
    import librosa
    data, sample_rate = librosa.load(path, sr=sr)
    return data, sample_rate


def save_audio(data: np.ndarray, sr: int, path: str, format: Optional[str] = None):
    """Sauvegarde des donnees audio dans un fichier.

    Args:
        data: Numpy array des echantillons
        sr: Sample rate
        path: Chemin de sortie
        format: Format (wav, mp3, flac, ogg). Auto-detecte depuis l'extension si None.
    """
    if sr <= 0:
        raise ValueError(f"sr must be positive, got {sr}")

    import soundfile as sf
    output_path = Path(path)
    output_path.parent.mkdir(parents=True, exist_ok=True)
    sf.write(str(output_path), data, sr, format=format)
    logger.info(f"Audio sauvegarde : {output_path} ({len(data)/sr:.1f}s, {sr}Hz)")


def play_audio(data: np.ndarray, sr: int, keep_wav: bool = False):
    """Joue un audio dans un notebook Jupyter via le bundle MIME partage.

    Le son passe par le meme chemin que `display_audio_array` : publie en MP3
    quand l'encodeur est disponible, en WAV sinon (#35458).

    Args:
        data: Numpy array des echantillons
        sr: Sample rate
        keep_wav: Publier le WAV d'origine (echantillon exact necessaire)
    """
    display_audio_array(data, sr, keep_wav=keep_wav)


def play_audio_file(path: str, keep_wav: bool = False):
    """Joue un fichier audio dans un notebook Jupyter via le bundle MIME partage.

    Args:
        path: Chemin vers le fichier audio
        keep_wav: Publier le WAV d'origine (echantillon exact necessaire)
    """
    display_audio_file(path, keep_wav=keep_wav)


# ============================================================================
# Visualisation audio
# ============================================================================

def plot_waveform(data: np.ndarray, sr: int, title: str = "Forme d'onde",
                  figsize: Tuple[int, int] = (12, 3)):
    """Affiche la forme d'onde d'un signal audio.

    Args:
        data: Numpy array des echantillons
        sr: Sample rate
        title: Titre du graphique
        figsize: Taille de la figure
    """
    import matplotlib.pyplot as plt
    import librosa.display

    fig, ax = plt.subplots(figsize=figsize)
    librosa.display.waveshow(data, sr=sr, ax=ax)
    ax.set_title(title)
    ax.set_xlabel("Temps (s)")
    ax.set_ylabel("Amplitude")
    plt.tight_layout()
    plt.show()


def plot_spectrogram(data: np.ndarray, sr: int, title: str = "Spectrogramme",
                     figsize: Tuple[int, int] = (12, 4)):
    """Affiche le spectrogramme mel d'un signal audio.

    Args:
        data: Numpy array des echantillons
        sr: Sample rate
        title: Titre du graphique
        figsize: Taille de la figure
    """
    import matplotlib.pyplot as plt
    import librosa
    import librosa.display

    fig, ax = plt.subplots(figsize=figsize)
    S = librosa.feature.melspectrogram(y=data, sr=sr, n_mels=128)
    S_dB = librosa.power_to_db(S, ref=np.max)
    img = librosa.display.specshow(S_dB, x_axis='time', y_axis='mel',
                                    sr=sr, ax=ax)
    fig.colorbar(img, ax=ax, format='%+2.0f dB')
    ax.set_title(title)
    plt.tight_layout()
    plt.show()


def plot_mfcc(data: np.ndarray, sr: int, n_mfcc: int = 13,
              title: str = "MFCC", figsize: Tuple[int, int] = (12, 4)):
    """Affiche les coefficients MFCC d'un signal audio.

    Args:
        data: Numpy array des echantillons
        sr: Sample rate
        n_mfcc: Nombre de coefficients MFCC
        title: Titre du graphique
        figsize: Taille de la figure
    """
    import matplotlib.pyplot as plt
    import librosa
    import librosa.display

    fig, ax = plt.subplots(figsize=figsize)
    mfccs = librosa.feature.mfcc(y=data, sr=sr, n_mfcc=n_mfcc)
    img = librosa.display.specshow(mfccs, x_axis='time', ax=ax)
    fig.colorbar(img, ax=ax)
    ax.set_title(title)
    ax.set_ylabel("Coefficient MFCC")
    plt.tight_layout()
    plt.show()


# ============================================================================
# Wrappers STT (Speech-to-Text)
# ============================================================================

def transcribe_openai(audio_path: str, model: str = "whisper-1",
                      language: Optional[str] = None,
                      response_format: str = "json") -> Dict[str, Any]:
    """Transcription audio via l'API OpenAI Whisper.

    Args:
        audio_path: Chemin vers le fichier audio
        model: Modele STT (whisper-1, gpt-transcribe)
        language: Code langue ISO 639-1 (None = auto-detection)
        response_format: Format de reponse (json, text, srt, vtt, verbose_json)

    Returns:
        Dict avec le texte transcrit et les metadonnees
    """
    from openai import OpenAI
    client = OpenAI()

    with open(audio_path, "rb") as audio_file:
        kwargs = {
            "model": model,
            "file": audio_file,
            "response_format": response_format,
        }
        if language:
            kwargs["language"] = language

        transcript = client.audio.transcriptions.create(**kwargs)

    if response_format == "json" or response_format == "verbose_json":
        return {"text": transcript.text, "raw": transcript}
    return {"text": str(transcript), "raw": transcript}


def transcribe_local(audio_path: str, model_size: str = "large-v3-turbo",
                     language: Optional[str] = None,
                     device: str = "cuda") -> Dict[str, Any]:
    """Transcription audio avec Whisper local (faster-whisper).

    Args:
        audio_path: Chemin vers le fichier audio
        model_size: Taille du modele Whisper
        language: Code langue (None = auto-detection)
        device: Device (cuda, cpu)

    Returns:
        Dict avec le texte, les segments et les metadonnees
    """
    from faster_whisper import WhisperModel
    model = WhisperModel(model_size, device=device, compute_type="float16")

    segments, info = model.transcribe(audio_path, language=language)
    segments_list = list(segments)

    text = " ".join([s.text.strip() for s in segments_list])
    return {
        "text": text,
        "language": info.language,
        "language_probability": info.language_probability,
        "duration": info.duration,
        "segments": [
            {
                "start": s.start,
                "end": s.end,
                "text": s.text.strip(),
                "confidence": s.avg_logprob,
            }
            for s in segments_list
        ],
    }


def transcribe_api(audio_path: str, api_url: Optional[str] = None,
                   api_key: Optional[str] = None,
                   language: Optional[str] = None,
                   service: str = "whisper") -> Dict[str, Any]:
    """Transcription audio via un service STT local (API HTTP).

    Services disponibles sur po-2023 :
      - whisper (port 8190) : faster-whisper large-v3-turbo
      - qwen (port 8195) : Qwen ASR, 30 langues
      - funasr (port 8194) : FunASR (Alibaba)

    Les URLs et cles sont lues depuis le .env GenAI si non fournies :
      WHISPER_API_URL / WHISPER_API_KEY
      QWEN_ASR_API_URL / QWEN_ASR_API_KEY
      FUNASR_API_URL / FUNASR_API_KEY

    Args:
        audio_path: Chemin vers le fichier audio
        api_url: URL du service (si None, lu depuis .env)
        api_key: Cle API (si None, lu depuis .env)
        language: Code langue ISO 639-1 (None = auto-detection)
        service: Nom du service ("whisper", "qwen", "funasr")

    Returns:
        Dict avec le texte transcrit et les metadonnees
    """
    from dotenv import load_dotenv
    load_dotenv(Path(__file__).resolve().parents[2] / ".env")

    service_upper = {"whisper": "WHISPER", "qwen": "QWEN_ASR", "funasr": "FUNASR"}
    prefix = service_upper.get(service, "WHISPER")

    if api_url is None:
        api_url = os.getenv(f"{prefix}_API_URL", f"http://localhost:8190")
    if api_key is None:
        api_key = os.getenv(f"{prefix}_API_KEY", "")

    import requests

    with open(audio_path, "rb") as f:
        files = {"file": (Path(audio_path).name, f)}
        data = {}
        if language:
            data["language"] = language

        headers = {}
        if api_key:
            headers["Authorization"] = f"Bearer {api_key}"

        response = requests.post(
            f"{api_url}/v1/audio/transcriptions",
            files=files,
            data=data,
            headers=headers,
            timeout=120,
        )

    response.raise_for_status()
    result = response.json()

    return {
        "text": result.get("text", ""),
        "service": service,
        "language": result.get("language", language),
        "duration": result.get("duration"),
        "raw": result,
    }


# ============================================================================
# Wrappers TTS (Text-to-Speech)
# ============================================================================

def synthesize_openai(text: str, voice: str = "alloy", model: str = "tts-1",
                      output_path: Optional[str] = None,
                      response_format: str = "mp3") -> bytes:
    """Synthese vocale via l'API OpenAI TTS.

    Args:
        text: Texte a synthetiser
        voice: Voix (alloy, echo, fable, onyx, nova, shimmer)
        model: Modele TTS (tts-1, tts-1-hd)
        output_path: Chemin de sauvegarde (optionnel)
        response_format: Format (mp3, opus, aac, flac, wav, pcm)

    Returns:
        Bytes du fichier audio genere
    """
    from openai import OpenAI
    client = OpenAI()

    response = client.audio.speech.create(
        model=model,
        voice=voice,
        input=text,
        response_format=response_format,
    )

    audio_bytes = response.content

    if output_path:
        Path(output_path).parent.mkdir(parents=True, exist_ok=True)
        with open(output_path, "wb") as f:
            f.write(audio_bytes)
        logger.info(f"Audio TTS sauvegarde : {output_path}")

    return audio_bytes


def synthesize_tts_api(text: str, api_url: Optional[str] = None,
                       api_key: Optional[str] = None,
                       voice: Optional[str] = None,
                       model: str = "kokoro",
                       output_path: Optional[str] = None) -> bytes:
    """Synthese vocale via le gateway TTS local (Kokoro/TADA/Qwen3).

    Le gateway TTS (port 8191) expose 3 modeles :
      - kokoro (rapide, leger) : /v1/audio/speech
      - tada (HumeAI, avance) : /tada/v1/audio/speech
      - qwen3 (haute qualite) : /qwen/v1/audio/speech

    Les URLs et cles sont lues depuis le .env GenAI si non fournies.

    Args:
        text: Texte a synthetiser
        api_url: URL du gateway TTS (si None, lu depuis TTS_API_URL)
        api_key: Cle API (si None, lu depuis TTS_API_KEY)
        voice: Voix a utiliser (depend du modele)
        model: Modele TTS ("kokoro", "tada", "qwen3")
        output_path: Chemin de sauvegarde (optionnel)

    Returns:
        Bytes du fichier audio genere
    """
    from dotenv import load_dotenv
    load_dotenv(Path(__file__).resolve().parents[2] / ".env")

    if api_url is None:
        api_url = os.getenv("TTS_API_URL", "http://localhost:8191")
    if api_key is None:
        api_key = os.getenv("TTS_API_KEY", "")

    import requests

    model_paths = {
        "kokoro": "/v1/audio/speech",
        "tada": "/tada/v1/audio/speech",
        "qwen3": "/qwen/v1/audio/speech",
    }
    path = model_paths.get(model, "/v1/audio/speech")

    payload = {"input": text, "model": model}
    if voice:
        payload["voice"] = voice

    headers = {"Content-Type": "application/json"}
    if api_key:
        headers["Authorization"] = f"Bearer {api_key}"

    response = requests.post(
        f"{api_url}{path}",
        json=payload,
        headers=headers,
        timeout=60,
    )
    response.raise_for_status()

    audio_bytes = response.content

    if output_path:
        Path(output_path).parent.mkdir(parents=True, exist_ok=True)
        with open(output_path, "wb") as f:
            f.write(audio_bytes)
        logger.info(f"Audio TTS local sauvegarde : {output_path}")

    return audio_bytes


def play_audio_bytes(audio_bytes: bytes, format: str = "mp3", keep_wav: bool = False):
    """Joue des bytes audio dans un notebook Jupyter via le bundle MIME partage.

    Le type publie est deduit des octets eux-memes ; `format` n'est qu'un
    indice et ne force pas l'encodage. Un flux WAV est reencode en MP3 quand
    l'encodeur est disponible (#35458).

    Args:
        audio_bytes: Donnees audio brutes
        format: Format audio attendu (mp3, wav, etc.)
        keep_wav: Publier le WAV d'origine (echantillon exact necessaire)
    """
    display_audio_bundle(audio_bytes, keep_wav=keep_wav)


# ============================================================================
# Publication MIME bundle audio (cle data audio/* dans le JSON du notebook)
# ============================================================================
# `display(Audio(...))` ne publie qu'un embed HTML sur IPython >= 9 : la sortie
# committee ne porte jamais de cle `audio/*`, ce qui fait tomber le notebook
# sous le predicat #10996 ("aucun media audio/* committe"). On publie ici le
# bundle MIME complet (audio/* + text/html + text/plain) via display(raw=True)
# pour que le media rendu soit verifiable dans le JSON.

AUDIO_MIME_BY_SUFFIX = {
    ".wav": "audio/wav",
    ".mp3": "audio/mpeg",
    ".ogg": "audio/ogg",
    ".flac": "audio/flac",
    ".m4a": "audio/mp4",
    ".aac": "audio/aac",
    ".webm": "audio/webm",
}


def _sniff_audio_mimetype(audio_bytes: bytes) -> str:
    """Detecte le MIME d'un flux audio a partir de ses octets (WAV / MP3)."""
    if audio_bytes[:4] == b"RIFF" and audio_bytes[8:12] == b"WAVE":
        return "audio/wav"
    if audio_bytes[:3] == b"ID3":
        return "audio/mpeg"
    if len(audio_bytes) > 2 and audio_bytes[0] == 0xFF and (audio_bytes[1] & 0xE0) == 0xE0:
        return "audio/mpeg"
    return "audio/mpeg"


# ---------------------------------------------------------------------------
# Encodage MP3 : publier le son compresse (#35458)
# ---------------------------------------------------------------------------
# Un WAV non compresse pese environ dix fois le poids du meme son en MP3, et
# le bundle `audio/*` est ecrit deux fois dans le JSON du carnet (cle
# `audio/*` + HTML de la meme sortie). `soundfile` sait ecrire du MP3 quand
# libsndfile est >= 1.1 ; sinon le WAV est conserve et une ligne le dit. Le
# WAV reste disponible par `keep_wav=True` pour les carnets ou l'echantillon
# exact compte (mesure de spectre, separation de sources).

_MP3_ENCODING_AVAILABLE: Optional[bool] = None


def mp3_encoding_available() -> bool:
    """Vrai si `soundfile` sait encoder en MP3 sur cette machine.

    Le resultat est memorise : la detection passe par `available_formats()`,
    qui interroge la bibliotheque native.
    """
    global _MP3_ENCODING_AVAILABLE
    if _MP3_ENCODING_AVAILABLE is None:
        try:
            import soundfile as sf
            _MP3_ENCODING_AVAILABLE = "MP3" in sf.available_formats()
        except Exception as exc:  # soundfile absent ou illisible
            logger.warning("Detection de l'encodeur MP3 impossible : %s", exc)
            _MP3_ENCODING_AVAILABLE = False
    return _MP3_ENCODING_AVAILABLE


def wav_bytes_to_mp3(wav_bytes: bytes) -> Optional[bytes]:
    """Reencode un flux WAV en MP3. None si l'encodage est indisponible.

    L'echantillonnage et le nombre de canaux sont conserves ; seul
    l'encodage change (MP3 est avec perte, d'ou `keep_wav`).
    """
    if not mp3_encoding_available():
        return None
    try:
        import io

        import soundfile as sf

        samples, sr = sf.read(io.BytesIO(wav_bytes))
        buffer = io.BytesIO()
        sf.write(buffer, samples, sr, format="MP3")
        return buffer.getvalue()
    except Exception as exc:
        logger.warning("Encodage MP3 impossible (%s) : le WAV est conserve.", exc)
        return None


def display_audio_bundle(audio_bytes: bytes, mimetype: Optional[str] = None,
                         autoplay: bool = False, keep_wav: bool = False):
    """Publie des bytes audio en bundle MIME complet (audio/* + text/html).

    Un flux WAV est reencode en MP3 quand `soundfile` le permet : le carnet
    s'allege d'un facteur cinq a dix (#35458). `keep_wav=True` garde le WAV
    d'origine (echantillon exact necessaire). Si l'encodeur MP3 manque, le
    WAV est publie tel quel et une ligne le dit.

    Args:
        audio_bytes: Donnees audio brutes (WAV, MP3, ...)
        mimetype: Type MIME explicite (None = sniffing automatique)
        autoplay: Lecture automatique dans le navigateur
        keep_wav: Ne pas reencoder en MP3
    """
    import base64
    from IPython.display import display

    if not mimetype:
        mimetype = _sniff_audio_mimetype(audio_bytes)
    if mimetype == "audio/wav" and not keep_wav:
        mp3_bytes = wav_bytes_to_mp3(audio_bytes)
        if mp3_bytes:
            logger.info("Audio publie en MP3 : %d octets WAV -> %d octets MP3",
                        len(audio_bytes), len(mp3_bytes))
            audio_bytes = mp3_bytes
            mimetype = "audio/mpeg"
        else:
            print("[audio] Encodage MP3 indisponible sur cette machine : "
                  "le WAV est publie tel quel.")
    b64 = base64.b64encode(audio_bytes).decode("ascii")
    autoplay_attr = " autoplay" if autoplay else ""
    html = (
        f'<audio controls="controls"{autoplay_attr}>'
        f'<source src="data:{mimetype};base64,{b64}" type="{mimetype}" />'
        "Your browser does not support the audio element.</audio>"
    )
    display({
        mimetype: b64,
        "text/html": html,
        "text/plain": f"<audio embedded ({mimetype}, {len(audio_bytes)} bytes)>",
    }, raw=True)


def display_audio_file(path: str, autoplay: bool = False, keep_wav: bool = False):
    """Lit un fichier audio sur disque et publie un bundle MIME audio/*.

    Args:
        path: Chemin vers le fichier audio (le MIME est deduit de l'extension)
        autoplay: Lecture automatique dans le navigateur
        keep_wav: Publier le WAV d'origine (echantillon exact necessaire)
    """
    path = Path(path)
    audio_bytes = path.read_bytes()
    mimetype = AUDIO_MIME_BY_SUFFIX.get(path.suffix.lower())
    if not mimetype:
        mimetype = _sniff_audio_mimetype(audio_bytes)
    display_audio_bundle(audio_bytes, mimetype=mimetype, autoplay=autoplay,
                         keep_wav=keep_wav)


def display_audio_array(samples, rate: int, autoplay: bool = False,
                        keep_wav: bool = False):
    """Encode un tableau numpy et publie un bundle MIME audio/*.

    Le tableau est encode en WAV puis, sauf `keep_wav=True`, reencode en MP3
    par `display_audio_bundle` quand l'encodeur est disponible (#35458).

    Args:
        samples: Tableau numpy (int16 ou float dans [-1, 1]), mono ou stereo
        rate: Sample rate
        autoplay: Lecture automatique dans le navigateur
        keep_wav: Publier le WAV (echantillon exact necessaire)
    """
    import io
    import wave

    import numpy as np

    arr = np.asarray(samples)
    if arr.ndim == 2 and arr.shape[0] > arr.shape[1] and arr.shape[1] <= 8:
        # Convention soundfile/librosa (frames, channels) -> torchaudio (channels, frames)
        arr = arr.T
    if arr.dtype.kind == "f":
        arr = np.clip(arr, -1.0, 1.0)
        arr = (arr * 32767.0).astype(np.int16)
    elif arr.dtype != np.int16:
        arr = arr.astype(np.int16)
    if arr.ndim == 2:
        channels = arr.shape[0]
        frames = arr.T.tobytes()
    else:
        channels = 1
        frames = arr.tobytes()

    buf = io.BytesIO()
    with wave.open(buf, "wb") as w:
        w.setnchannels(channels)
        w.setsampwidth(2)
        w.setframerate(rate)
        w.writeframes(frames)
    display_audio_bundle(buf.getvalue(), mimetype="audio/wav", autoplay=autoplay,
                         keep_wav=keep_wav)


# ============================================================================
# Utilitaires
# ============================================================================

def get_audio_info(path: str) -> Dict[str, Any]:
    """Retourne les metadonnees d'un fichier audio.

    Args:
        path: Chemin vers le fichier audio

    Returns:
        Dict avec duree, sample_rate, channels, format, etc.
    """
    import soundfile as sf
    info = sf.info(str(path))
    return {
        "path": str(path),
        "duration_seconds": info.duration,
        "sample_rate": info.samplerate,
        "channels": info.channels,
        "frames": info.frames,
        "format": info.format,
        "subtype": info.subtype,
    }


def convert_audio(input_path: str, output_path: str,
                  target_sr: Optional[int] = None):
    """Convertit un fichier audio vers un autre format.

    Args:
        input_path: Chemin source
        output_path: Chemin destination (le format est deduit de l'extension)
        target_sr: Sample rate cible (None = conserve l'original)
    """
    from pydub import AudioSegment

    audio = AudioSegment.from_file(input_path)
    if target_sr:
        audio = audio.set_frame_rate(target_sr)

    output_format = Path(output_path).suffix.lstrip('.')
    Path(output_path).parent.mkdir(parents=True, exist_ok=True)
    audio.export(output_path, format=output_format)
    logger.info(f"Audio converti : {input_path} -> {output_path}")


def estimate_audio_duration(text: str, words_per_minute: int = 150) -> float:
    """Estime la duree d'un texte parle en secondes.

    Args:
        text: Texte a estimer
        words_per_minute: Vitesse de parole estimee

    Returns:
        Duree estimee en secondes
    """
    if words_per_minute <= 0:
        raise ValueError(f"words_per_minute must be positive, got {words_per_minute}")

    word_count = len(text.split())
    return (word_count / words_per_minute) * 60
