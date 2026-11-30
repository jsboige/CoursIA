"""FishAudio S2-Pro TTS client for the v4 audiobook pipeline.

Wraps the FishAudio Docker service (port 8197) with:
- Text-to-speech synthesis (``/v1/tts``)
- Voice reference management (``/v1/references/*``)
- Thermal GPU monitoring (reused from v3)
"""
from __future__ import annotations

import logging
import os
import subprocess
import time
from pathlib import Path

import requests
from dotenv import load_dotenv

# ---------------------------------------------------------------------------
# Environment & constants
# ---------------------------------------------------------------------------

_GENAI_DIR = Path(__file__).resolve().parents[2]  # GenAI/
load_dotenv(_GENAI_DIR / ".env")

FISHAUDIO_URL: str = os.getenv("FISHAUDIO_URL", "http://localhost:8197")
OUTPUT_DIR: Path = Path(__file__).resolve().parent / "outputs" / "tts_v4"
OUTPUT_DIR.mkdir(exist_ok=True, parents=True)

logger = logging.getLogger(__name__)

# ---------------------------------------------------------------------------
# TTS synthesis
# ---------------------------------------------------------------------------


def fishaudio_tts(
    text: str,
    reference_id: str = "",
    seed: int = 42,
    temperature: float = 0.7,
    top_p: float = 0.9,
    format: str = "mp3",
    timeout: int = 600,
) -> bytes | None:
    """Synthesize speech via ``POST /v1/tts``.

    Returns raw audio bytes on success, ``None`` on failure.
    Raises ``requests.HTTPError`` on non-2xx responses.
    """
    payload: dict = {
        "text": text,
        "seed": seed,
        "temperature": temperature,
        "top_p": top_p,
        "format": format,
    }
    if reference_id:
        payload["reference_id"] = reference_id

    try:
        resp = requests.post(
            f"{FISHAUDIO_URL}/v1/tts",
            json=payload,
            timeout=timeout,
        )
        resp.raise_for_status()
        return resp.content
    except requests.RequestException as exc:
        logger.error("FishAudio TTS error: %s", exc)
        return None


# ---------------------------------------------------------------------------
# Voice reference management
# ---------------------------------------------------------------------------


def upload_reference(reference_id: str, audio_path: str, text: str) -> bool:
    """Upload a voice reference via ``POST /v1/references/add``.

    Returns ``True`` on success.  HTTP 409 ("already exists") is treated
    as idempotent success so re-running P1 does not regress prior clones.
    On any failure, response status + body are logged for diagnosis.
    """
    try:
        with open(audio_path, "rb") as audio_file:
            resp = requests.post(
                f"{FISHAUDIO_URL}/v1/references/add",
                data={"id": reference_id, "text": text},
                files={
                    "audio": (
                        Path(audio_path).name,
                        audio_file,
                        "audio/mpeg",
                    )
                },
                timeout=60,
            )
        if resp.ok:
            logger.info("Uploaded reference '%s'", reference_id)
            return True
        if resp.status_code == 409:
            logger.info(
                "Reference '%s' already exists on server (idempotent)",
                reference_id,
            )
            return True
        body = resp.text[:500] if resp.text else "<empty>"
        logger.error(
            "Upload reference '%s' failed: status=%d body=%s",
            reference_id, resp.status_code, body,
        )
        return False
    except requests.RequestException as exc:
        body = "<no response>"
        status: int | None = None
        if hasattr(exc, "response") and exc.response is not None:
            body = exc.response.text[:500]
            status = exc.response.status_code
        logger.error(
            "Upload reference '%s' error: status=%s body=%s exc=%s",
            reference_id, status, body, exc,
        )
        return False


def list_references() -> dict:
    """List all voice references via ``GET /v1/references/list``.

    Requests JSON explicitly because the FishAudio server defaults to
    msgpack which silently breaks ``resp.json()``.  Returns the parsed
    dict ``{"success": bool, "reference_ids": [str], "message": str}``
    or an empty dict on failure.
    """
    try:
        resp = requests.get(
            f"{FISHAUDIO_URL}/v1/references/list",
            headers={"Accept": "application/json"},
            timeout=30,
        )
        resp.raise_for_status()
        return resp.json()  # type: ignore[no-any-return]
    except requests.RequestException as exc:
        logger.error("List references error: %s", exc)
        return {}


def delete_reference(reference_id: str) -> bool:
    """Delete a voice reference via ``DELETE /v1/references/{id}``."""
    try:
        resp = requests.delete(
            f"{FISHAUDIO_URL}/v1/references/{reference_id}",
            timeout=30,
        )
        resp.raise_for_status()
        logger.info("Deleted reference '%s'", reference_id)
        return True
    except requests.RequestException as exc:
        logger.error("Delete reference error: %s", exc)
        return False


# ---------------------------------------------------------------------------
# Thermal GPU monitoring (reused from v3)
# ---------------------------------------------------------------------------


def get_gpu_temp() -> int:
    """Return GPU1 (index 1) temperature in Celsius via ``nvidia-smi``.

    Falls back to GPU0 if only one GPU is present.  Returns 0 on failure.
    """
    try:
        result = subprocess.run(
            [
                "nvidia-smi",
                "--query-gpu=temperature.gpu",
                "--format=csv,noheader,nounits",
            ],
            capture_output=True,
            text=True, encoding="utf-8", errors="replace",
            timeout=5,
        )
        temps = [
            int(t.strip())
            for t in result.stdout.strip().split("\n")
            if t.strip()
        ]
        return temps[1] if len(temps) > 1 else temps[0] if temps else 0
    except Exception:
        return 0


def thermal_wait(max_temp: int = 82, cool_sleep: int = 20) -> int:
    """Sleep if GPU temperature exceeds *max_temp*.

    Returns the current temperature (after optional cooldown).
    """
    temp = get_gpu_temp()
    if temp > max_temp:
        logger.info(
            "GPU %dC > %dC, cooling %ds...", temp, max_temp, cool_sleep
        )
        time.sleep(cool_sleep)
    return temp


def thermal_backoff(
    target_temp: int = 72,
    max_temp: int = 80,
    base_sleep: float = 3.0,
    max_sleep: float = 30.0,
    max_cooldown_cycles: int = 30,
) -> int:
    """Adaptive thermal pause between TTS generations.

    Strategy (similar to QC training thermal management):
      - Below *target_temp*: minimal pause (base_sleep) to maintain airflow.
      - Between *target_temp* and *max_temp*: progressive backoff,
        scaling from base_sleep to max_sleep linearly with temperature.
      - Above *max_temp*: full max_sleep cooldown and re-check, bounded
        by *max_cooldown_cycles* (a stuck sensor or permanently
        throttled GPU must not hang the pipeline forever).

    Returns current GPU temperature after the pause.
    """
    temp = get_gpu_temp()
    if temp == 0:
        # nvidia-smi unavailable (unlikely on this machine) — no pause
        return 0

    if temp <= target_temp:
        # Light pause — keeps GPU from heat-soaking between bursts
        time.sleep(base_sleep)
    elif temp <= max_temp:
        # Progressive backoff: scale sleep from base_sleep to max_sleep
        ratio = (temp - target_temp) / (max_temp - target_temp)
        sleep_time = base_sleep + ratio * (max_sleep - base_sleep)
        logger.info(
            "GPU %dC (warm), throttling %.1fs (ratio %.0f%%)...",
            temp, sleep_time, ratio * 100,
        )
        time.sleep(sleep_time)
    else:
        # Over threshold — bounded cooldown until temperature drops
        for _ in range(max_cooldown_cycles):
            if temp <= target_temp:
                break
            logger.info(
                "GPU %dC > %dC, cooling %ds...",
                temp, max_temp, int(max_sleep),
            )
            time.sleep(max_sleep)
            temp = get_gpu_temp()
        else:
            logger.warning(
                "GPU still %dC after %d cooldown cycles (%ds total) — "
                "proceeding throttled rather than hanging",
                temp, max_cooldown_cycles,
                int(max_cooldown_cycles * max_sleep),
            )

    return temp


# ---------------------------------------------------------------------------
# Audio duration
# ---------------------------------------------------------------------------

# MPEG audio decoding, reduced to what summing frame durations needs. Two
# encoders share this module's output (#19694): the narrator engines export
# 192 kbps CBR, the FishAudio service returns variable-bitrate MP3 (about
# 85 kbps on Boule de Suif seg 19, 2026-11-28), so a byte-length estimate
# cannot serve both -- it announced 4,548 s for a 10,31 s segment. Bitrates
# in kbps, indexed by the header's 4-bit bitrate index (0 "free" and 15
# "reserved" are rejected); version 1 is MPEG-1, version 2 covers MPEG-2
# and MPEG-2.5, which share a table; layer 1/2/3 is Layer I/II/III.
_MP3_BITRATES_KBPS: dict[tuple[int, int], tuple[int, ...]] = {
    (1, 1): (0, 32, 64, 96, 128, 160, 192, 224, 256, 288, 320, 352, 384, 416, 448),
    (1, 2): (0, 32, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 384),
    (1, 3): (0, 32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320),
    (2, 1): (0, 32, 48, 56, 64, 80, 96, 112, 128, 144, 160, 176, 192, 224, 256),
    (2, 2): (0, 8, 16, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128, 144, 160),
    (2, 3): (0, 8, 16, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128, 144, 160),
}
# Sample-rate index -> rates, by the header's 2-bit version field.
_MP3_SAMPLE_RATES: dict[int, tuple[int, int, int]] = {
    3: (44100, 48000, 32000),  # MPEG-1
    2: (22050, 24000, 16000),  # MPEG-2
    0: (11025, 12000, 8000),   # MPEG-2.5
}
# Trailing metadata that may follow the last frame (ID3v1, ID3v2 footer).
_MP3_TRAILING_TAGS = (b"TAG", b"3DI", b"APETAGEX")
# A stream with no frame in its first MiB is not scanned further.
_MP3_MAX_FIRST_FRAME_OFFSET = 1_048_576


def _mp3_frame(data: bytes, offset: int) -> tuple[int, int, int] | None:
    """Length in bytes, sample rate and sample count of the frame at ``offset``.

    ``None`` when no valid MPEG audio frame header starts there: wrong sync
    word, reserved version or layer, free or reserved bitrate index, reserved
    sample rate. The tables cover the whole MPEG-1/2/2.5 family even though
    only Layer III is rendered here -- a header this function misreads would
    shift every later frame, so nothing is assumed about the encoder.
    """
    if offset + 4 > len(data):
        return None
    b1, b2 = data[offset + 1], data[offset + 2]
    if data[offset] != 0xFF or (b1 & 0xE0) != 0xE0:
        return None
    version = (b1 >> 3) & 0x03    # 3 = MPEG-1, 2 = MPEG-2, 0 = MPEG-2.5
    layer_bits = (b1 >> 1) & 0x03  # 3 = Layer I, 2 = Layer II, 1 = Layer III
    bitrate_index = b2 >> 4
    rate_index = (b2 >> 2) & 0x03
    if (
        version == 1  # reserved
        or layer_bits == 0  # reserved
        or bitrate_index in (0, 15)  # free / reserved
        or rate_index == 3  # reserved
    ):
        return None
    layer = 4 - layer_bits
    mpeg1 = version == 3
    bitrate = _MP3_BITRATES_KBPS[(1 if mpeg1 else 2, layer)][bitrate_index] * 1000
    sample_rate = _MP3_SAMPLE_RATES[version][rate_index]
    padding = (b2 >> 1) & 0x01
    if layer == 1:
        length = (12 * bitrate // sample_rate + padding) * 4
        samples = 384
    elif layer == 3 and not mpeg1:
        length = 72 * bitrate // sample_rate + padding
        samples = 576
    else:
        length = 144 * bitrate // sample_rate + padding
        samples = 1152
    return length, sample_rate, samples


def _mp3_frames_duration(data: bytes) -> float | None:
    """Duration summed over the MPEG frames of ``data``, or ``None`` if none parse.

    A frame is accepted only when another valid header starts exactly where
    it ends (or the stream stops there): that lookahead is what keeps a sync
    word inside frame data from being counted. The first frame is skipped
    when it is a Xing/Info/VBRI header frame -- stream metadata carries no
    audio, although it does carry a valid header. A single accepted frame is
    returned as ``None`` too: it is one false sync word inside foreign data,
    not a stream.
    """
    # An ID3v2 tag sits before the first frame; its size is a syncsafe int
    # (7 bits per byte), plus 10 bytes for the tag and 10 for its footer.
    offset = 0
    if len(data) >= 10 and data[:3] == b"ID3":
        size = 0
        for byte in data[6:10]:
            size = (size << 7) | (byte & 0x7F)
        offset = 10 + size + (10 if data[5] & 0x10 else 0)
    first_frame_limit = min(len(data), offset + _MP3_MAX_FIRST_FRAME_OFFSET)

    seconds = 0.0
    frames = 0
    while offset + 4 <= len(data):
        frame = _mp3_frame(data, offset)
        if frame is None or (frames == 0 and offset > first_frame_limit):
            # Resynchronise: find() scans at C speed, unlike a byte-by-byte
            # walk over input that is not MP3 at all.
            offset = data.find(b"\xff", offset + 1)
            if offset < 0:
                break
            continue
        length, sample_rate, samples = frame
        following = offset + length
        if following > len(data):
            # A truncated last frame still declares its samples; before the
            # first accepted frame, a header that overruns is not a stream.
            if frames == 0:
                break
        elif following + 4 <= len(data):
            if data[following:following + 3] not in _MP3_TRAILING_TAGS and (
                _mp3_frame(data, following) is None
            ):
                offset = data.find(b"\xff", offset + 1)
                if offset < 0:
                    break
                continue
        if frames == 0:
            head = data[offset + 4:offset + 64]
            if b"Xing" in head or b"Info" in head or b"VBRI" in head:
                offset = following
                continue
        seconds += samples / sample_rate
        frames += 1
        offset = following
    # A lone accepted frame is not a stream: non-MPEG data renamed .mp3 can
    # carry one false sync word (measured 2026-11-30 -- a 23,16 s WAV payload
    # answered 0,008 s). Two chained frames are the smallest real stream.
    return seconds if frames >= 2 else None


def audio_duration_mp3(mp3_bytes: bytes) -> float:
    """Duration of an MP3 stream, summed over its MPEG audio frames.

    Each frame header carries its own bitrate, so the result holds for the
    192 kbps CBR exports of the narrator engines and for the variable-bitrate
    MP3 of the FishAudio service alike (#19694). Input in which fewer than two
    frames parse -- a stub in a test, a truncated response, a non-MPEG payload
    renamed ``.mp3`` -- falls back to the historical ``len(bytes) * 8 /
    192_000`` estimate, which is exact for a 192 kbps CBR stream and only an
    estimate for anything else.
    """
    if not mp3_bytes:
        return 0.0
    frames_duration = _mp3_frames_duration(mp3_bytes)
    if frames_duration is None:
        return len(mp3_bytes) * 8 / 192_000
    return frames_duration


# ---------------------------------------------------------------------------
# Batch TTS with ThreadPoolExecutor
# ---------------------------------------------------------------------------


def fishaudio_tts_batch(
    requests: list[dict],
    max_workers: int = 4,
) -> list[bytes | None]:
    """Synthesize multiple texts concurrently via ``POST /v1/tts``.

    Parameters
    ----------
    requests:
        List of payload dicts (same kwargs as :func:`fishaudio_tts`).
    max_workers:
        Number of concurrent threads. The FishAudio server queues
        requests internally, so 3-4 workers saturate a single GPU well.

    Returns list of audio bytes (or ``None`` for failures), same order as input.
    """
    from concurrent.futures import ThreadPoolExecutor, as_completed

    results: list[bytes | None] = [None] * len(requests)

    def _call(idx: int, payload: dict) -> tuple[int, bytes | None]:
        audio = fishaudio_tts(**payload)
        return idx, audio

    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        futures = {
            pool.submit(_call, i, req): i for i, req in enumerate(requests)
        }
        for future in as_completed(futures):
            idx, audio = future.result()
            results[idx] = audio

    return results
