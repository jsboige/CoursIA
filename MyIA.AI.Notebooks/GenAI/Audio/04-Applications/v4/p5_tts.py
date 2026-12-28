"""P5 — TTS Generation for the v4 audiobook pipeline.

Generates MP3 audio for each annotated segment using FishAudio S2-Pro
with cloned voice references from P1.

Uses concurrent batch processing (ThreadPoolExecutor) to saturate the
FishAudio server and reduce generation time from ~19h (sequential) to
~3-4h.
"""
from __future__ import annotations

import base64
import hashlib
import io
import json
import logging
import os
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
import re
import contextlib
import tempfile

logger = logging.getLogger(__name__)

import requests
from dotenv import load_dotenv

from .schemas import AnnotatedSegment, AnnotatedBatch, TTSResult
from .p1_voice_cloning import SPEAKER_TO_VOICE, FIGURANT_RAW_VOICE_OVERRIDE
from .fishaudio_client import (
    fishaudio_tts,
    thermal_wait,
    thermal_backoff,
    audio_duration_mp3,
    OUTPUT_DIR,
)

BASE_DIR = Path(__file__).parent
TTS_DIR = OUTPUT_DIR
TTS_DIR.mkdir(exist_ok=True, parents=True)

_MAX_TTS_CHARS = 500  # Truncation limit for the composed text
_BATCH_SIZE = 8
_MAX_WORKERS = 1  # FishAudio S2-Pro is single-threaded; concurrent requests cause timeouts
_MAX_PREFIX_TAGS = 4  # Max prosody tags prepended before segment text.

# ---------------------------------------------------------------------------
# F6 — Narrator routing to Qwen3-TTS VoiceDesign (Issue #15002, EPIC #1028)
# ---------------------------------------------------------------------------
# The FishAudio S2-Pro narrator clone (v4_narrator_male_neutral) renders as a
# monotone bourdon ("DRONE" verdict) on Boule de Suif, which motivated routing
# narrator segments to the Qwen3-TTS VoiceDesign task on the self-hosted
# gateway :8196 (issue #15002: EXPRESSIVE prosody, ~110 Hz, motion >= 2.0
# st/syll). The full run however exposed the flip side, measured in #19454:
# the Qwen narrator catastrophically degrades literary French (WER ~0.52,
# "Quelksons avion de Gros, Intererts"), and no gateway voice fixes it
# (kokoro 0.44-0.73 same distortions), while the FishAudio narrator clone
# transcribes near-perfectly on the same witness segments (WER 0.000-0.067,
# better than the 0.097 historical baseline). A monotone but intelligible
# narrator dominates an expressive but unintelligible one.
#
# Activation: env flag NARRATOR_QWEN_ROUTING (default "0" since #19454 =
# FishAudio narrator clone). Set "1" to route narrator segments to Qwen
# VoiceDesign (EXPRESSIVE prosody, degraded French WER).
#
# Failure contract: if the gateway is unreachable / 4xx, the narrator branch
# raises NarratorQwenUnavailable, and `_synthesize_batch` re-raises it instead
# of absorbing it into a survivable status="failed" record — that tolerant
# path is reserved for FishAudio transients. The pass therefore ABORTS: we do
# NOT silently fall back to FishAudio (that would defeat the measurement in
# #1028), and we do not emit an audiobook whose narrator segments are simply
# missing. Acceptance #6 of #15002.
_NARRATOR_QWEN_ROUTING: bool = os.getenv("NARRATOR_QWEN_ROUTING", "0") == "1"
_QWEN_NARRATOR_REFERENCE_ID: str = "qwen-voicedesign-narrator-fr-literary"

# Phase 1 of the narrator pivot (#19692): a second candidate engine,
# CosyVoice3 (Fun-CosyVoice3-0.5B-2512, Apache-2.0), synthesizes the narrator
# chunked-by-sentence behind its own flag. Flag "0": the narrator default is
# the FishAudio clone since the #19454 WER measurement (Qwen VoiceDesign had
# been the default engine of #15002); CosyVoice3 goes through the
# association's listening to pick the final engine (#17586). Engines are
# exclusive: both flags ON raises a configuration error, never a silent
# precedence (same no-silent-swap contract as #15002 acceptance 6).
_NARRATOR_COSYVOICE3_ROUTING: bool = os.getenv("NARRATOR_COSYVOICE3_ROUTING", "0") == "1"
# The "-v2" suffix is not decoration: this sentinel is bumped whenever a
# change can alter the AUDIO of an already-rendered segment, so the batch
# cache cannot keep serving a stale MP3 for it (#19692). v2 = the
# degenerate-render guard. The pre-guard run had written 9 narrator MP3s of
# ~0.10 s -- one speech token, up to 560 chars/s -- while reporting them as
# generated; a cached segment never enters _synthesize_narrator_cosyvoice3,
# so no guard placed there can ever see them. v3 = the tag-strip
# fix (be7aa641d5): _strip_brackets_for_qwen now replaces a tag with a
# space instead of eating it with the following whitespace. The composed
# text (tags included) is unchanged, so its hash -- the other cache key --
# cannot see the fix; only this sentinel re-renders the glued narrators
# (measured: 16/20 sampled segments carried omissions traced to glue
# points like "route,[short pause] quand" -> "route,quand"). v4 = the
# attack guard (#19739): a chunk that passes the duration floor can still
# start mid-text (onset-drop), and the guard re-rolls it -- segments the
# pre-guard run shipped with a dropped attack must not stay cached as
# "generated".
_CV3_NARRATOR_REFERENCE_ID: str = "cosyvoice3-zeroshot-narrator-fr-v4"

# Engine -> reference_id sentinel. The narrator cache is keyed on it
# (#19692): an MP3 rendered by one engine is never served for another.
_NARRATOR_ENGINE_REFERENCE_IDS: dict[str, str] = {
    "qwen_voicedesign": _QWEN_NARRATOR_REFERENCE_ID,
    "cosyvoice3": _CV3_NARRATOR_REFERENCE_ID,
    # v2: the ZONOS3 request changed (served French speaker id, `fr_fr`,
    # non-streaming, doses centred on the served calibration, text sent
    # without any bracket prefix), so an MP3 cached under v1 is not what
    # this code renders.
    "zonos3": "zonos3-zeroshot-narrator-fr-v2",
}

# ---------------------------------------------------------------------------
# Phase A0 (#25835) — Narrator routing to ZONOS3 Mini (Zyphra)
# ---------------------------------------------------------------------------
# ZONOS3 Mini is the fifth engine on the narrator seam. What it adds over
# the four others is **continuous prosodic control**: the runtime serves
# measured *direction vectors* (the `mood` bundle folds them into
# valence / arousal / dominance / loudness / tempo / clarity /
# articulation) applied through the `controls` map of `POST /v2/generate`,
# optionally scoped to a span of the text via `control_spans`. The four
# existing engines are driven by discrete instructions (bracket tags for
# FishAudio, a prompt for Qwen VoiceDesign) — a continuity the narrator
# annotation layer cannot express.
#
# The steering vocabulary is *bundle dependent*: what can be steered is
# read at runtime from `GET /v2/controls`, and an axis the served
# checkpoint does not expose degrades to its FishAudio tag rather than
# being silently dropped (`v4/zonos3_steering.py`).
#
# This branch stays OFF by default (NARRATOR_ZONOS3_ROUTING=0) until the
# bench run has produced the measured numbers the issue asks for (WER /
# RTF / VRAM on `extract_C`). The no-silent-swap contract of #15002
# acceptance 6 carries over: any wake failure, 4xx/5xx, an empty render,
# a degenerate short render or a render cut at the request ceiling raises
# NarratorZonos3Unavailable.
_NARRATOR_ZONOS3_ROUTING: bool = os.getenv("NARRATOR_ZONOS3_ROUTING", "0") == "1"
# Speaker embedding id the delivered service serves for French ("Gaspard
# fr M 1", the French default voice of `GET /v2/speakers`).  The id is not
# a free label: one the server does not list is answered 400.
_ZONOS3_DEFAULT_SPEAKER_ID: str = "default_517319c805b927e9"
# Zero-shot cloning from a raw reference clip: the path to the reference
# clip, or an empty string to use the speaker embedding id instead.  A
# raw clip needs the service's `raw-reference` weights, outside the
# minimal set it fetches by default (its README, section « Poids : jeu
# minimal »), so cloning is an explicit opt-in, not the default path.
_ZONOS3_NARRATOR_REFERENCE_CLIP: str = os.getenv(
    "NARRATOR_ZONOS3_REFERENCE_CLIP", ""
)
# Served speaker embedding id, used when no raw clip is configured.
_ZONOS3_NARRATOR_REFERENCE_ID: str = os.getenv(
    "NARRATOR_ZONOS3_REFERENCE_ID", _ZONOS3_DEFAULT_SPEAKER_ID
)

# ---------------------------------------------------------------------------
# Phase 2 (#17586 acceptance) — Narrator routing to Qwen3-TTS CustomVoice
# ---------------------------------------------------------------------------
# User confirmed voice B at 09:10Z on 15/10. The CustomVoice 1.7B checkpoint
# is a 24 GB VRAM model (12 Hz codec), too large for the bakeoff_small lane
# (8 GB card on po-2027). The render runs on the bakeoff_large side
# (po-2023, RTX 3090 24 GB) and is exposed via the self-hosted TTS gateway.
#
# Status as of #21145 (2026-10-19): the public endpoint `tts-api.myia.io/v1`
# is live and auth-gated (`/health` healthy, `/v1/*` 401 without bearer,
# probed from po-2025). The CustomVoice HTTP call is IMPLEMENTED in
# `_synthesize_narrator_customvoice`: chunked render via
# `prosody_lab.qwen_tts_client.qwen_tts_customvoice_chunked` (sentence
# chunks, silence gap, single WAV), WAV->MP3 at 192 kbps — the transport
# parallel of the VoiceDesign narrator call on the same socket. Point
# NARRATOR_CUSTOMVOICE_GATEWAY_URL at the published URL to activate the
# call; TTS_GATEWAY_API_KEY carries the bearer (client env).
#
# This branch stays OFF by default (NARRATOR_CUSTOMVOICE_ROUTING=0) until
# the user (or ai-01) validates a sample chapter end-to-end. The
# no-silent-swap contract of #15002 acceptance 6 carries over: any HTTP
# call that returns 4xx/5xx, short audio, or an undefined endpoint raises
# NarratorCustomVoiceUnavailable, and _synthesize_batch re-raises instead
# of absorbing it into a survivable status="failed" record.
_NARRATOR_CUSTOMVOICE_ROUTING: bool = os.getenv("NARRATOR_CUSTOMVOICE_ROUTING", "0") == "1"
_CUSTOMVOICE_NARRATOR_SPEAKER: str = os.getenv("NARRATOR_CUSTOMVOICE_SPEAKER", "serena")
# Served model id on the published gateway (GET /v1/models with the bearer
# returns exactly ["kokoro", "tada", "qwen3"], measured 19/10 #21145) — NOT
# the VoiceDesign checkpoint name the client defaults to. Override via env
# if ops renames the served id.
_CUSTOMVOICE_SERVED_MODEL: str = os.getenv("NARRATOR_CUSTOMVOICE_MODEL", "qwen3")
# Consigne de voix par defaut : AUCUNE. Le rendu valide par l'Association
# Bibliotheques Sonores est CustomVoice NEUTRE (mesure dans
# `A0C-qwen3tts-customvoice-neutral-metrics.json` sur GDrive) -- `speaker=serena`,
# `language=French`, `instruct=None`. Pas de consigne 'voix posee, debit lent...'
# transmise tant que personne ne l'a ecoutee sur ce moteur. Une surcharge
# ulterieure reste possible via la variable d'environnement
# NARRATOR_CUSTOMVOICE_INSTRUCTIONS (env var, pas constante en dur).
# Voir la revue ai-01 sur la tete 2f42b21721 (c.2180, DM ai01-c2180-20925-reserve-20261016).
_CUSTOMVOICE_NARRATOR_INSTRUCTIONS: str | None = (
    os.getenv("NARRATOR_CUSTOMVOICE_INSTRUCTIONS") or None
)


def _customvoice_narrator_reference_id(speaker: str) -> str:
    """Sentinelle de cache de la route CustomVoice : elle encode le speaker,
    pour que re-pointer NARRATOR_CUSTOMVOICE_SPEAKER invalide le cache sans
    bump manuel (un MP3 rendu par une autre voix ne doit jamais etre resservi).

    La sentinelle statique d'origine ("qwen3tts-customvoice-narrator-fr-B-v1")
    annonçait un locuteur "B" alors que le rendu par défaut est "serena" :
    la cle de cache n'identifiait donc pas la voix rendue.
    """
    return f"qwen3tts-customvoice-{speaker}-narrateur-fr-v1"


_CUSTOMVOICE_NARRATOR_REFERENCE_ID: str = _customvoice_narrator_reference_id(
    _CUSTOMVOICE_NARRATOR_SPEAKER
)

_NARRATOR_ENGINE_REFERENCE_IDS["customvoice"] = _CUSTOMVOICE_NARRATOR_REFERENCE_ID


class NarratorCustomVoiceUnavailable(RuntimeError):
    """Raised when Qwen3-TTS CustomVoice cannot synthesize a narrator segment
    (gateway endpoint undefined, unreachable, 4xx/5xx, or inference failure).
    Same contract as NarratorQwenUnavailable and NarratorCosyVoice3Unavailable:
    hard failure, never a silent fall back to FishAudio (#15002 acceptance 6).
    """


# Short-audio floor for CustomVoice (#21145): same gross-backstop reasoning
# as the CV3 degenerate-render guard (#19692) — legitimate French speech tops
# out well under 40 chars/s, so a whole-segment WAV under this floor is a
# degenerate render, not fast speech.
_CUSTOMVOICE_MIN_CHARS_PER_SEC = 40.0
_CUSTOMVOICE_MIN_ABS_S = 0.20


def _customvoice_min_expected_s(text: str) -> float:
    """Shortest audio that could plausibly hold `text` (CustomVoice)."""
    return max(
        _CUSTOMVOICE_MIN_ABS_S, len(text) / _CUSTOMVOICE_MIN_CHARS_PER_SEC
    )


def _synthesize_narrator_customvoice(
    seg: AnnotatedSegment,
    fishaudio_text: str,
    mp3_path: Path,
    seed: int,
    text_hash: str,
) -> TTSResult:
    """Synthesize a narrator segment via Qwen3-TTS CustomVoice 1.7B (voice B).

    Live HTTP call against the published gateway route (#21145, successor
    of the wiring skeleton #20925): chunked CustomVoice render via the
    prosody_lab client (sentence chunks, silence gap, single WAV), then
    WAV->MP3 at 192 kbps -- the exact transport parallel of the
    VoiceDesign narrator path on the same socket. The no-silent-swap
    contract of #15002 acceptance 6 carries over: an undefined endpoint,
    a 4xx/5xx (the client returns None), a failed chunk, or a short-audio
    render below the char-derived floor all surface as
    NarratorCustomVoiceUnavailable here, and `_synthesize_batch`
    re-raises instead of absorbing it into a survivable status="failed"
    record.
    """
    endpoint = os.getenv("NARRATOR_CUSTOMVOICE_GATEWAY_URL", "")
    if not endpoint:
        raise NarratorCustomVoiceUnavailable(
            f"seg {seg.seg_index}: NARRATOR_CUSTOMVOICE_GATEWAY_URL is not "
            f"defined; the CustomVoice branch is wired but awaits ops to "
            f"publish the custom-voice route on the self-hosted TTS "
            f"gateway (tts-api.myia.io/v1, HTTP 200 on /v1/models as of "
            f"c.1672 2026-10-15)."
        )

    plain_text = _strip_brackets_for_qwen(fishaudio_text)
    if not plain_text:
        raise NarratorCustomVoiceUnavailable(
            f"seg {seg.seg_index}: empty text after stripping brackets"
        )

    # Imported here (not at module top) so hermetic tests need neither the
    # gateway nor pydub — the guards above run network-free.
    from .prosody_lab.qwen_tts_client import qwen_tts_customvoice_chunked

    # The client appends "/v1/audio/speech" itself; accept the documented
    # ".../v1" endpoint form too instead of producing a /v1/v1 URL.
    base_url = endpoint.rstrip("/")
    if base_url.endswith("/v1"):
        base_url = base_url[: -len("/v1")]

    # Attack guard (#19739): the chunked render concatenates sentence chunks,
    # and a chunk can start mid-text (onset-drop) without any duration check
    # seeing it -- only the ASR can. Same organ and same hard-failure
    # contract as the CV3 narrator path: a chunk whose attack could not be
    # obtained is re-rendered, and the passage is refused if the attack is
    # still missing. The lever here is the re-render (the gateway takes no
    # seed and samples at temperature 0.9), not the CV3 seeded re-roll.
    attack_report: dict = {}

    wav_bytes = qwen_tts_customvoice_chunked(
        plain_text,
        voice=_CUSTOMVOICE_NARRATOR_SPEAKER,
        instructions=_CUSTOMVOICE_NARRATOR_INSTRUCTIONS or "",
        language="French",
        speed=1.0,
        max_chars=_MAX_CHUNK_CHARS,
        per_chunk_timeout=290,
        gap_ms=120,
        base_url=base_url,
        model=_CUSTOMVOICE_SERVED_MODEL,
        attack_guard=True,
        attack_report=attack_report,
    )
    if not wav_bytes:
        raise NarratorCustomVoiceUnavailable(
            f"seg {seg.seg_index}: CustomVoice gateway returned no audio "
            f"(unreachable, 4xx/5xx, a failed chunk, or an attack the guard "
            f"could not obtain after {attack_report.get('attempts', 0)} "
            f"render(s) on chunk {attack_report.get('aborted_chunk')}) "
            f"at {endpoint}"
        )

    try:
        from pydub import AudioSegment

        audio = AudioSegment.from_file(io.BytesIO(wav_bytes), format="wav")
    except Exception as exc:  # pragma: no cover — pydub/ffmpeg missing
        raise NarratorCustomVoiceUnavailable(
            f"seg {seg.seg_index}: CustomVoice WAV decode failed: {exc}"
        ) from exc

    # Short-audio guard (same gross-backstop logic as the CV3 degenerate
    # render guard, #19692): a WAV under the char-derived floor is a
    # degenerate render, not fast speech, and must not become a silent
    # short MP3.
    duration_s = len(audio) / 1000.0
    floor_s = _customvoice_min_expected_s(plain_text)
    if duration_s < floor_s:
        raise NarratorCustomVoiceUnavailable(
            f"seg {seg.seg_index}: CustomVoice short audio {duration_s:.2f}s "
            f"< floor {floor_s:.2f}s for {len(plain_text)} chars"
        )

    try:
        buf = io.BytesIO()
        audio.export(buf, format="mp3", bitrate="192k")
        mp3_bytes = buf.getvalue()
    except Exception as exc:  # pragma: no cover — pydub/ffmpeg missing
        raise NarratorCustomVoiceUnavailable(
            f"seg {seg.seg_index}: WAV->MP3 conversion failed: {exc}"
        ) from exc

    mp3_path.write_bytes(mp3_bytes)
    duration = audio_duration_mp3(mp3_bytes)

    logger.info(
        "[CustomVoice] seg %s: %d chars, %.1fs audio at %s",
        seg.seg_index, len(plain_text), duration, endpoint,
    )

    return TTSResult(
        seg_index=seg.seg_index,
        speaker=seg.speaker,
        reference_id=_CUSTOMVOICE_NARRATOR_REFERENCE_ID,
        mp3_path=str(mp3_path),
        duration_s=duration,
        seed=seed,
        engine="customvoice",
        status="generated",
        attempts=1,
        text_hash=text_hash,
    )

# VoiceDesign `instructions` prompt — describes the desired voice and delivery
# for a 19th-century French audiobook narrator. Tuned from prosody_lab A/B
# measurements (Issue #11624 / #1028, melody partition verdict EXPRESSIVE).
# Must stay <= 500 chars (server-side cap, enforced by qwen_tts_client).
_QWEN_NARRATOR_INSTRUCTIONS: str = (
    "Une voix masculine francaise, posee, legerement grave, avec une "
    "ironie douce et distante, un rythme mesure et une prosodie expressive "
    "du XIXe siecle, registre audiobook litteraire de Maupassant, "
    "ni monotone ni theatrale."
)
# S2-Pro processes bracketed tags sequentially; beyond ~4, later tags tend to
# be ignored or to degrade prosody quality (observed during Act 2 multi-tag
# testing, session 25/05/2026). The cap also keeps the prefix short enough
# that S2-Pro interprets it as instruction rather than vocalizing it.

# F1 (Issue #1600): S2-Pro accepts free-form natural language in [brackets]
# (per fish.audio blog). Collapsing 16 descriptive tags to 4 official tags
# destroyed prosody diversity. Keep empty — free-form tags pass through.
_NON_OFFICIAL_TAG_MAP: dict[str, str] = {}


def _text_hash(text: str) -> str:
    return hashlib.md5(text.encode()).hexdigest()[:12]


# ---------------------------------------------------------------------------
# F5 — Dramatic prompt translation (prosody regression fix)
# ---------------------------------------------------------------------------
# P4 produces rich French dramatic prompts (avg 186 chars) like:
#   "Le récit s'ouvre sobrement... Installez une voix posée, sans émotion"
# S2-Pro vocalizes French text in brackets (WER #1277/#1485). We translate
# these prompts to short English instructions S2-Pro interprets rather than
# reads aloud.
#
# Two strategies:
#   1. LLM batch translation (preferred, cached in dramatic_translations.json)
#   2. Keyword-based heuristic fallback (no LLM cost, deterministic)

# Global cache: seg_index → English instruction string
_dramatic_translations: dict[int, str] = {}

# LLM batch size for translation (chat mini du mapping, #14755)
_TRANSLATION_BATCH_SIZE = 40

_DRAMATIC_KEYWORD_MAP: list[tuple[list[str], str]] = [
    # (French keywords, English S2-Pro instruction)
    # Order matters: first match wins. More specific patterns first.
    (["ironie", "ironique", "sarcast"], "ironic and dry, with a smirk"),
    (["murmur", "chuchot"], "whispering, conspiratorial"),
    (["suspen", "attente", "retenue"], "building suspense, slow and tense"),
    (["menace", "menaç", "violent", "sauvage"], "dark and menacing, low and slow"),
    (["colère", "courrouc", "furieux", "rage"], "angry, voice rising"),
    (["peur", "terrif", "effroi", "angoiss", "panique"], "fearful, voice trembling"),
    (["triste", "tristess", "désol", "chagrin", "mélancol"], "sad, voice dropping"),
    (["douleur", "souffran", "déchir"], "pained, voice breaking"),
    (["amer", "amertume", "rancun", "rancœur"], "bitter and resentful"),
    (["rage", "fureur"], "furious, barely contained"),
    (["tendu", "tension", "nerf"], "tense, voice tight"),
    (["froid", "glac", "glacé"], "cold and detached, clinical"),
    (["calme", "serein", "paisib", "apais"], "calm and measured, steady pace"),
    (["lent", "lenteur", "ralenti"], "slow and deliberate, weighing each word"),
    (["douc", "tendre", "affectueux"], "soft and gentle, warm tone"),
    (["fort", "puissant", "violemment"], "loud and forceful, commanding"),
    (["posée", "sobriété", " sobre"], "composed and neutral, even pace"),
    (["fatigu", "épuis", "las", "lass"], "weary, voice trailing off"),
    (["résign", "abandon", "défait"], "resigned, quiet acceptance"),
    (["excit", "vif", "animé", "exalt"], "excited, quickening pace"),
    (["sec", "sèchement", "coupant"], "dry and clipped, no warmth"),
    (["chaud", "chaleureux", "bonhom"], "warm and friendly, inviting"),
    (["lourd", "pesant", "accabl"], "heavy and oppressive, slow rhythm"),
    (["emphat", "solennel"], "emphatic and deliberate, each word clear"),
    (["moqueur", "railleur", "dédain", "mépris"], "mocking and contemptuous"),
    (["souffl", "essouffl"], "breathless, hurried"),
    (["brave", "courage", "héroï"], "brave and determined, steady voice"),
    (["souri", "joie", "riant", "gaieté"], "light and cheerful, smiling tone"),
    (["contemplat", "rêverie", "lointain"], "contemplative, dreamy and distant"),
    (["pressé", "urgent", "précipit"], "urgent, speaking fast"),
    (["ferme", "détermin", "résolu"], "firm and resolute, unwavering"),
]

# Vocal reinforcement map: adds an official S2-Pro tag alongside the
# dramatic instruction to amplify the prosody effect.  Based on
# spectrographic A/B testing (session 31/05/2026):
#   - [sad] alone: +22% ZCR (subtle)
#   - [sad] + [whispering]: -47% RMS (clearly audible)
#   - [angry] + [shouting]: +702% RMS (massive)
# Maps dramatic instruction substrings → official tag to inject.
_VOCAL_REINFORCEMENT_MAP: list[tuple[list[str], str]] = [
    # (substrings of translated instruction, official S2-Pro tag)
    (["sad", "dropping", "sorrow"], "whispering"),
    (["angry", "furious", "rage"], "loud voice"),
    (["fearful", "trembling", "afraid"], "whispering"),
    (["excited", "quickening"], "emphasis"),
    (["whispering", "conspiratorial"], "whispering"),
    (["shouting", "forceful", "commanding"], "shouting"),
    (["sobbing", "crying", "break"], "sigh"),
    (["menacing", "dark", "low"], "low voice"),
    (["cold", "detached", "clinical"], "low voice"),
    (["ironic", "smirk", "mocking", "contemptuous"], "emphasis"),
    (["weary", "trailing", "resigned"], "sigh"),
    (["breathless", "hurried"], "panting"),
    (["emphatic", "deliberate"], "emphasis"),
    (["gentle", "warm", "soft"], "soft voice"),
]


def _translate_dramatic_prompt(prompt: str) -> str | None:
    """Translate a French dramatic prompt to a short English S2-Pro instruction.

    Returns a string of ≤60 chars suitable for use inside [brackets], or None
    if no matching pattern is found.  The translation is keyword-based (no LLM
    call) and deterministic — same prompt always produces the same instruction.
    """
    if not prompt:
        return None
    lower = prompt.lower()
    for keywords, instruction in _DRAMATIC_KEYWORD_MAP:
        for kw in keywords:
            if kw in lower:
                return instruction
    return None


def _get_dramatic_instruction(seg_index: int, prompt: str) -> str | None:
    """Get the translated dramatic instruction for a segment.

    Checks the LLM cache first, falls back to keyword matching.
    """
    if seg_index in _dramatic_translations:
        return _dramatic_translations[seg_index]
    return _translate_dramatic_prompt(prompt)


def _get_vocal_reinforcement(instruction: str) -> str | None:
    """Return an official S2-Pro tag that reinforces a dramatic instruction.

    Based on spectrographic A/B testing: combining an emotion instruction
    with a vocal-style tag amplifies the prosody effect.  For example,
    "sad, voice dropping" → [whispering] produces -47% RMS (vs -16% for
    [sad] alone on the same cloned voice).

    Returns the tag name (e.g. "whispering") or None if no reinforcement
    matches.
    """
    if not instruction:
        return None
    lower = instruction.lower()
    for substrings, tag in _VOCAL_REINFORCEMENT_MAP:
        for sub in substrings:
            if sub in lower:
                return tag
    return None


def _translate_prompts_batch(
    segments: list[AnnotatedSegment],
) -> dict[int, str]:
    """Translate all dramatic prompts via LLM (chat mini du mapping, #14755) in batches.

    Returns {seg_index: english_instruction} mapping.  Results are cached
    to ``outputs/dramatic_translations.json`` — subsequent runs skip the LLM.
    """
    cache_path = BASE_DIR / "outputs" / "dramatic_translations.json"
    if cache_path.exists():
        try:
            cached = json.loads(cache_path.read_text(encoding="utf-8"))
            logger.info("Loaded %d cached dramatic translations", len(cached))
            return {int(k): v for k, v in cached.items()}
        except (json.JSONDecodeError, ValueError):
            logger.warning("Corrupt translations cache, regenerating")

    translations: dict[int, str] = {}
    prompts_to_translate: list[tuple[int, str]] = []
    for seg in segments:
        if seg.dramatic_prompt:
            prompts_to_translate.append((seg.seg_index, seg.dramatic_prompt))

    if not prompts_to_translate:
        return translations

    try:
        from openai import OpenAI
        import os

        client = OpenAI()  # OPENAI_API_KEY / OPENAI_BASE_URL depuis l'environnement
        # #14755 : gpt-4o-mini (OBS 2024) -> gpt-5.6-luna (mini du mapping)
        model = os.getenv("TRANSLATION_MODEL", "gpt-5.6-luna")

        system_msg = (
            "You are a voice direction translator. Convert French dramatic "
            "prompts for audiobook narration into SHORT English voice "
            "instructions for TTS. Each instruction must be ≤60 characters, "
            "in plain English (no brackets), describing HOW the narrator "
            "should sound. Examples:\n"
            "- 'calm and measured, steady pace'\n"
            "- 'building suspense, slow and tense'\n"
            "- 'ironic and dry, with a smirk'\n"
            "- 'cold and detached, clinical'\n"
            "- 'weary, voice trailing off'\n\n"
            "Return a JSON object mapping segment index to instruction. "
            "Example: {\"0\": \"composed and neutral, even pace\", \"1\": ...}"
        )

        total_batches = (
            len(prompts_to_translate) + _TRANSLATION_BATCH_SIZE - 1
        ) // _TRANSLATION_BATCH_SIZE
        print(
            f"  [P5] Translating {len(prompts_to_translate)} dramatic prompts "
            f"via {model} ({total_batches} batches)..."
        )

        for batch_idx in range(total_batches):
            start = batch_idx * _TRANSLATION_BATCH_SIZE
            end = min(start + _TRANSLATION_BATCH_SIZE, len(prompts_to_translate))
            batch_items = prompts_to_translate[start:end]

            user_msg = "Translate these dramatic prompts:\n"
            for idx, prompt in batch_items:
                user_msg += f'\n{idx}: "{prompt}"'

            try:
                resp = client.chat.completions.create(
                    model=model,
                    messages=[
                        {"role": "system", "content": system_msg},
                        {"role": "user", "content": user_msg},
                    ],
                    response_format={"type": "json_object"},
                )
                batch_result = json.loads(resp.choices[0].message.content)
                for k, v in batch_result.items():
                    idx = int(k)
                    instruction = str(v).strip()
                    if instruction and len(instruction) <= 80:
                        translations[idx] = instruction
                    elif instruction:
                        # Truncate to 60 chars at word boundary
                        truncated = instruction[:60].rsplit(" ", 1)[0]
                        translations[idx] = truncated
                print(
                    f"    Batch {batch_idx + 1}/{total_batches}: "
                    f"{len(batch_result)} translations"
                )
            except Exception as exc:
                logger.error(
                    "LLM translation batch %d failed: %s", batch_idx + 1, exc
                )
                # Fall back to keyword matching for this batch
                for idx, prompt in batch_items:
                    kw = _translate_dramatic_prompt(prompt)
                    if kw:
                        translations[idx] = kw

    except ImportError:
        logger.warning("openai not available, using keyword fallback")
        for idx, prompt in prompts_to_translate:
            kw = _translate_dramatic_prompt(prompt)
            if kw:
                translations[idx] = kw

    # Cache results
    cache_path.parent.mkdir(exist_ok=True, parents=True)
    cache_path.write_text(
        json.dumps(translations, indent=2, ensure_ascii=False),
        encoding="utf-8",
    )
    print(f"  [P5] Cached {len(translations)} dramatic translations")

    return translations


def _extract_prefix_tags(prefix: str) -> list[str]:
    """Extract prosody tags from a natural-language prefix for S2-Pro.

    Strategy:
      1. If any official English tag substring is present → use those (up to 3).
      2. Otherwise → wrap the whole prefix as ONE free-form bracketed tag,
         provided it is short enough to be interpreted (not vocalized).
    """
    from .schemas import ALL_PROSODY_TAGS

    lower = prefix.lower().strip()
    if not lower:
        return []
    official: list[str] = []
    for tag in sorted(ALL_PROSODY_TAGS, key=len, reverse=True):
        if tag in lower:
            official.append(tag)
    if official:
        return official[:3]
    # Free-form fallback: keep prefix as a single bracketed instruction.
    # S2-Pro tolerates up to ~80 chars of natural language inside []
    # (per fish.audio blog examples: "speaking slowly, almost hesitant" ~50 chars).
    # Longer instructions risk being vocalized literally rather than interpreted.
    cleaned = lower.rstrip(".,:; ").strip()
    if 0 < len(cleaned) <= 80:
        return [cleaned]
    return []


# Backwards-compatible alias (kept for callers; new logic above).
import warnings as _warnings


def _extract_official_tags(prefix: str) -> list[str]:
    """Deprecated alias for _extract_prefix_tags.

    Behaviour changed: this now extracts free-form tags in addition to
    official ones (F2 fix, Issue #1600).
    """
    _warnings.warn(
        "_extract_official_tags is deprecated; use _extract_prefix_tags. "
        "Behaviour changed: now extracts free-form tags too (F2, #1600).",
        DeprecationWarning,
        stacklevel=2,
    )
    return _extract_prefix_tags(prefix)


def _compose_tts_text(seg: AnnotatedSegment) -> str:
    """Compose the final TTS text for S2-Pro.

    F5 (prosody regression fix): dramatic_prompt (French, ~186 chars avg) cannot
    go in brackets directly — S2-Pro vocalizes French text (WER #1277/#1485).
    Instead, we translate the dramatic intent to a short English instruction
    that S2-Pro interprets as a voice direction.

    Composition order:
    1. Translated dramatic_prompt → short English [instruction]
    2. Vocal reinforcement tag (official S2-Pro tag that amplifies the emotion)
    3. Official tags from tts_context_prefix (if any)
    4. The annotated text with normalized inline tags
    """
    prefix_parts: list[str] = []
    seen_tags: set[str] = set()  # Track tags already added to avoid duplicates

    # F5: translate dramatic prompt to short English instruction
    translated: str | None = None
    if seg.dramatic_prompt:
        translated = _get_dramatic_instruction(seg.seg_index, seg.dramatic_prompt)
        if translated:
            prefix_parts.append(f"[{translated}]")

    # Vocal reinforcement: add an official S2-Pro tag that amplifies
    # the dramatic instruction's effect on cloned voices.
    if translated:
        vocal_tag = _get_vocal_reinforcement(translated)
        if vocal_tag:
            seen_tags.add(vocal_tag)
            prefix_parts.append(f"[{vocal_tag}]")

    # Add official tags from tts_context_prefix (if any)
    if seg.tts_context_prefix:
        for tag in _extract_prefix_tags(seg.tts_context_prefix):
            if tag not in seen_tags:
                prefix_parts.append(f"[{tag}]")
                seen_tags.add(tag)
            if len(prefix_parts) >= _MAX_PREFIX_TAGS:
                break

    prefix_block = " ".join(prefix_parts)
    if prefix_block:
        prefix_block = prefix_block + " "
    result_parts = [prefix_block] if prefix_block else []

    base_text = seg.fishaudio_text or seg.annotated_text or seg.text
    base_text = _normalize_tags(base_text)

    # Remove duplicate official tags from base text that are already in prefix.
    # S2-Pro processes tags sequentially; duplicate tags are redundant and waste
    # the prefix slot budget (_MAX_PREFIX_TAGS).
    from .schemas import ALL_PROSODY_TAGS as _ALL_TAGS
    for tag in seen_tags:
        if tag in _ALL_TAGS:
            base_text = base_text.replace(f"[{tag}] ", "", 1)

    # Inject mid-segment prosody tags for long texts (>200 chars)
    # S2-Pro tags affect what follows them, so inserting at punctuation
    # boundaries creates natural variation within a single segment.
    if len(base_text) > 200:
        base_text = _inject_mid_segment_tags(base_text)

    result_parts.append(base_text)
    result = " ".join(result_parts)

    # CRITICAL: ensure space after every ] — S2-Pro ignores tags without trailing space
    result = re.sub(r"\](?=\S)", "] ", result)

    # The 500-char cap is an S2-Pro input limit, not a pipeline one. A
    # narrator rerouted to CosyVoice3 is bounded per-chunk by
    # _chunk_narration instead: truncating here would silently drop the
    # tail of every long narration (#19692 phase 1, measured: seg 1,
    # 981 chars of fishaudio_text -> ~440 rendered, 17.8 s of audio for
    # a 950-char segment). The default (FishAudio and Qwen) is unchanged.
    if len(result) > _MAX_TTS_CHARS and not _should_route_narrator_to(
        "cosyvoice3", seg
    ):
        result = result[:_MAX_TTS_CHARS].rsplit(" ", 1)[0] + "..."

    return result


def _inject_mid_segment_tags(text: str) -> str:
    """Insert prosody variation tags at natural punctuation boundaries.

    S2-Pro tags affect what FOLLOWS them. By inserting tags at sentence
    boundaries, we create prosody variation within a single long segment.
    Strategy:
    - After semicolons: [short pause] (natural breath point)
    - Before exclamations: [emphasis]
    - After ellipsis (...): [pause] (dramatic beat)
    - Every ~3rd sentence boundary: [short pause] (pacing variation)
    Only injects if there isn't already a tag nearby (within 20 chars).
    """
    result = text
    injections: list[tuple[int, str]] = []

    # Count existing tags to avoid over-tagging
    existing_tag_count = len(re.findall(r"\[[^\]]+\]", text))

    # After semicolons followed by space: [short pause]
    for m in re.finditer(r";\s+", result):
        pos = m.end()
        if not _has_nearby_tag(result, pos):
            injections.append((pos, "[short pause] "))

    # After ellipsis: [pause]
    for m in re.finditer(r"\.\.\.\s*", result):
        pos = m.end()
        if not _has_nearby_tag(result, pos):
            injections.append((pos, "[pause] "))

    # Before exclamation marks (on sentences ending with !):
    for m in re.finditer(r"!\s", result):
        # Insert emphasis before the exclamation sentence
        sentence_start = result.rfind(". ", 0, m.start())
        if sentence_start == -1:
            sentence_start = 0
        else:
            sentence_start += 2
        if not _has_nearby_tag(result, sentence_start):
            injections.append((sentence_start, "[emphasis] "))

    # Apply injections in reverse order to preserve positions
    for pos, tag in sorted(injections, key=lambda x: -x[0]):
        total_tags = existing_tag_count + len(injections)
        if total_tags <= 8:  # Cap total tags to avoid over-tagging
            result = result[:pos] + tag + result[pos:]

    return result


def _has_nearby_tag(text: str, pos: int, window: int = 25) -> bool:
    """Check if there's already a [tag] within `window` chars of position."""
    start = max(0, pos - window)
    end = min(len(text), pos + window)
    return bool(re.search(r"\[[^\]]+\]", text[start:end]))


def _normalize_tags(text: str) -> str:
    """Normalize inline tags in text for FishAudio S2-Pro.

    1. Convert (parenthetical voice instructions) to [brackets]
    2. Map known non-official tags to closest official equivalent
    3. REMOVE free-form / natural-language tags — S2-Pro vocalizes them
    4. Ensure space after every ]
    """
    text = _sanitize_voice_instructions(text)

    def _normalize_one(match: re.Match) -> str:
        content = match.group(1).strip()
        lower = content.lower()
        from .schemas import ALL_PROSODY_TAGS
        if lower in ALL_PROSODY_TAGS:
            return f"[{lower}] "
        if lower in _NON_OFFICIAL_TAG_MAP:
            mapped = _NON_OFFICIAL_TAG_MAP[lower]
            if mapped in ALL_PROSODY_TAGS:
                return f"[{mapped}] "
        # Free-form tag — S2-Pro VOCALIZES it (proven WER #1277/#1485).
        # Remove it entirely to prevent extra spoken words.
        return ""

    text = re.sub(r"\[([^\]]+)\]", _normalize_one, text)
    return text


def _sanitize_voice_instructions(text: str) -> str:
    """Convert parenthetical voice instructions to FishAudio S2-Pro bracket syntax.

    S2-Pro speaks parenthetical text literally. Voice instructions must be
    in [brackets]. This converts known instruction patterns from legacy outputs:
      (whispering) -> [whispering]
      (sad) -> [sad]
      (laughing) -> [laughing]
    Preserves legitimate parenthetical content in the narrative text.
    """
    _KNOWN_INSTRUCTIONS = [
        # Official S2-Pro tags (from fish.audio blog)
        # Breathing & vocal reactions
        "clears throat", "inhale", "inhalation", "exhale", "sigh",
        "panting", "breathing", "gasp",
        # Vocal sounds
        "groan", "moaning", "sobbing", "crying", "laughing",
        "chuckling", "giggle",
        # Pacing
        "pause", "short pause", "long pause",
        # Voice style
        "whispering", "whispering voice", "soft voice", "low voice",
        "loud voice", "shouting",
        # Emotion (3 official + free-form)
        "excited", "angry", "sad",
        # Other official
        "emphasis", "rustling sound",
        # Common free-form descriptions (S2-Pro accepts natural language)
        "happy", "calm", "nervous", "confident", "surprised",
        "scared", "worried", "sarcastic", "contemptuous", "anxious",
        "indifferent", "uncertain", "confused", "disappointed",
        "regretful", "guilty", "hopeful", "nostalgic", "lonely",
        "bored", "determined", "resigned", "compassionate",
        "disdainful", "empathetic",
        # Legacy patterns from previous pipeline runs (backward compat)
        "in a cold tone", "in a warm tone",
        "in a smooth, ingratiating tone",
        "indignantly", "mockingly", "angrily",
        "sadly", "nervously", "excitedly",
        "gently", "firmly", "timidly",
        "taking a breath", "speaking slowly", "speaking quickly",
    ]
    result = text
    for instr in _KNOWN_INSTRUCTIONS:
        result = result.replace(f"({instr})", f"[{instr}]")
    return result


def _resolve_voice(seg: AnnotatedSegment) -> str:
    """Resolve the FishAudio reference_id for a segment.

    For figurants, checks FIGURANT_RAW_VOICE_OVERRIDE using speaker_raw
    to pick a more appropriate voice than the default gruff male.
    """
    if seg.speaker == "figurant" and seg.speaker_raw:
        override = FIGURANT_RAW_VOICE_OVERRIDE.get(seg.speaker_raw.lower().strip())
        if override:
            return override
    return SPEAKER_TO_VOICE.get(seg.speaker, "v4_narrator_male_neutral")


_MAX_CHUNK_CHARS = 220  # ~40 words in French; safe for FishAudio with tags


def _split_long_text(text: str, max_chars: int = _MAX_CHUNK_CHARS) -> list[str]:
    """Split text into chunks safe for FishAudio S2-Pro (~220 chars each).

    Multi-strategy splitting for French text that may lack sentence-ending
    punctuation at convenient positions:
      1. Prefer sentence boundaries (. ! ? ;)
      2. Fall back to commas/colons
      3. Last resort: split at space nearest to target length
    """
    if len(text) <= max_chars:
        return [text]

    chunks: list[str] = []
    remaining = text

    while len(remaining) > max_chars:
        # Find the best split point in the range [max_chars*0.5, max_chars*1.2]
        search_start = max_chars // 2
        search_end = min(len(remaining), int(max_chars * 1.2))
        window = remaining[search_start:search_end]

        split_pos = -1

        # Strategy 1: sentence-ending punctuation (. ! ? ;)
        for punct in (". ", "! ", "? ", "; "):
            idx = window.rfind(punct)
            if idx != -1:
                candidate = search_start + idx + len(punct)
                if split_pos == -1 or candidate > split_pos:
                    split_pos = candidate

        # Strategy 2: comma or colon (sub-sentence break)
        if split_pos == -1:
            for punct in (", ", ": ", " — ", " – "):
                idx = window.rfind(punct)
                if idx != -1:
                    candidate = search_start + idx + len(punct)
                    if split_pos == -1 or candidate > split_pos:
                        split_pos = candidate

        # Strategy 3: nearest space to max_chars
        if split_pos == -1:
            space_pos = remaining.rfind(" ", search_start, search_end)
            if space_pos != -1:
                split_pos = space_pos + 1
            else:
                split_pos = max_chars

        chunks.append(remaining[:split_pos].strip())
        remaining = remaining[split_pos:].strip()

    if remaining:
        chunks.append(remaining)

    return chunks if chunks else [text]


def _concat_audio_parts(audio_parts: list[bytes]) -> bytes:
    """Concatenate multiple MP3 chunks into a single MP3."""
    if len(audio_parts) == 1:
        return audio_parts[0]

    try:
        import io

        from pydub import AudioSegment

        combined = AudioSegment.from_file(
            io.BytesIO(audio_parts[0]), format="mp3"
        )
        for part in audio_parts[1:]:
            combined += AudioSegment.from_file(io.BytesIO(part), format="mp3")
        buf = io.BytesIO()
        combined.export(buf, format="mp3", bitrate="192k")
        return buf.getvalue()
    except ImportError:
        return b"".join(audio_parts)


# ---------------------------------------------------------------------------
# #19694 criterion 4 — Hybrid Fish route: batch narration through audio.cpp
# ---------------------------------------------------------------------------
# Decision ai-01 (2026-11-24): the same S2-Pro model is served two ways.
# Batch narration goes through the local audio.cpp server (GGUF weights,
# OpenAI-compatible /v1/audio/speech, no external API); the expressive path
# -- the theatrical turns -- stays on the FishAudio service (:8197). The two
# routes differ by the segment's `type`: on Boule de Suif, 265 narration
# segments against 114 dialogue + 6 thought. `dramatic_ref` and `tags_used`
# cannot be the discriminator: all 385 segments carry both.
#
# Text: the audio.cpp server receives the same tagged text as the service,
# so the route strips no tag. Measured on Boule de Suif seg 19 (2026-11-28):
# neither engine vocalizes the tags -- whisper large-v3-turbo WER 0.0 on 32
# words against the untagged text, with and without tags on audio.cpp.
#
# Activation: env flag AUDIOCPP_FISH_ROUTING (default "0" -- the FishAudio
# service stays the only route until a run opts in), with
# AUDIOCPP_FISH_BASE_URL and AUDIOCPP_FISH_MODEL (the server-side entry id).
#
# Failure contract: an audio.cpp render that fails (server down, non-2xx,
# unusable reference, empty body) sends the WHOLE segment back to the
# FishAudio service. A segment is never assembled from two engines (a change
# of timbre mid-segment is audible), and the fallback is logged and counted
# -- never silent.
_AUDIOCPP_FISH_ROUTING: bool = os.getenv("AUDIOCPP_FISH_ROUTING", "0") == "1"
_AUDIOCPP_FISH_BASE_URL: str = os.getenv(
    "AUDIOCPP_FISH_BASE_URL", "http://127.0.0.1:8198"
).rstrip("/")
_AUDIOCPP_FISH_MODEL: str = os.getenv("AUDIOCPP_FISH_MODEL", "fish-s2-pro")
# P1's voice references: reference_id -> sample audio + transcript. The P1
# manifest records absolute paths, which break on any other checkout, so the
# sample is also looked up beside the manifest.
_AUDIOCPP_REFERENCE_MANIFEST = (
    BASE_DIR / "outputs" / "fishaudio_references" / "manifest.json"
)
# Server limit on an inline reference (``voice_ref`` of type base64): 5 MiB
# of decoded audio.
_AUDIOCPP_MAX_INLINE_REFERENCE_BYTES = 5 * 1024 * 1024

_ROUTE_FISHAUDIO = "fishaudio"
_ROUTE_AUDIOCPP = "audiocpp"
# Cache key prefix of an audio.cpp render. Like the narrator engines'
# reference_id sentinel (#19692), it stops the batch cache from serving an
# MP3 rendered by one engine for the other when the flag is flipped.
_AUDIOCPP_CACHE_PREFIX = "audiocpp-fish:"

# seg_index -> number of audio.cpp renders spent before the fallback.
_AUDIOCPP_FALLBACKS: dict[int, int] = {}
# (sample path, mtime_ns, size) -> base64 WAV of a P1 reference.
_AUDIOCPP_WAV_CACHE: dict[tuple[str, int, int], str] = {}


def audiocpp_fallbacks() -> dict[int, int]:
    """Segments of this process that fell back to the FishAudio service.

    Maps ``seg_index`` to the number of audio.cpp renders that failed for it.
    ``TTSResult.engine`` names the engine each delivered segment was rendered
    by; this counter is what tells a fallback apart from a segment that went
    to the service from the start. A test clears it through
    ``_AUDIOCPP_FALLBACKS``.
    """
    return dict(_AUDIOCPP_FALLBACKS)


def _fishaudio_route(seg: AnnotatedSegment) -> str:
    """Engine that renders a Fish-path segment (#19694 criterion 4).

    Narration goes to audio.cpp when the flag is on; dialogue and thought
    (the theatrical turns) stay on the FishAudio service. A narrator engine
    flag (Qwen, CosyVoice3, ...) owns narrator segments before this seam, so
    the hybrid never claims a segment those engines render.
    """
    if not _AUDIOCPP_FISH_ROUTING or seg.type != "narration":
        return _ROUTE_FISHAUDIO
    if _selected_narrator_engine() is not None:
        return _ROUTE_FISHAUDIO
    return _ROUTE_AUDIOCPP


def _segment_engine(seg: AnnotatedSegment) -> str:
    """Engine the dispatch selects for ``seg`` (#19694): the ``engine`` stamp.

    Mirrors :func:`_synthesize_segment` -- the selected narrator engine owns a
    narrator segment, every other segment takes the Fish path and its route.
    Raises the same ``ValueError`` as the dispatch when two narrator flags
    are active.
    """
    if seg.speaker == "narrateur":
        engine = _selected_narrator_engine()
        if engine is not None:
            return engine
    return _fishaudio_route(seg)


def _fishaudio_cache_hash(route: str, text: str) -> str:
    """Cache key of a Fish-path segment, made engine-aware.

    With the flag flipped, a stored hash from the other engine never matches:
    the segment is re-rendered instead of being served as the wrong engine.
    """
    if route == _ROUTE_AUDIOCPP:
        return _text_hash(f"{_AUDIOCPP_CACHE_PREFIX}{text}")
    return _text_hash(text)


def _mp3_to_wav_base64(path: Path) -> str | None:
    """A P1 reference sample as base64 WAV, or ``None`` when unusable."""
    try:
        from pydub import AudioSegment

        buf = io.BytesIO()
        AudioSegment.from_file(str(path)).export(buf, format="wav")
        wav = buf.getvalue()
    except Exception as exc:  # pydub/ffmpeg missing, unreadable sample
        logger.warning(
            "audio.cpp: reference '%s' could not be converted to WAV: %s",
            path.name, exc,
        )
        return None
    if len(wav) > _AUDIOCPP_MAX_INLINE_REFERENCE_BYTES:
        logger.warning(
            "audio.cpp: reference '%s' is %d bytes as WAV, over the %d the "
            "server accepts inline",
            path.name, len(wav), _AUDIOCPP_MAX_INLINE_REFERENCE_BYTES,
        )
        return None
    return base64.b64encode(wav).decode("ascii")


def _audiocpp_reference(reference_id: str) -> tuple[str, str] | None:
    """Cloning reference of ``reference_id``: ``(base64 WAV, transcript)``.

    ``None`` when the reference cannot be inlined (no manifest, unknown id,
    unreadable sample, over the server's limit). The caller then fails the
    render and the segment falls back to the FishAudio service.
    """
    manifest = _AUDIOCPP_REFERENCE_MANIFEST
    if not manifest.exists():
        logger.warning("audio.cpp: reference manifest not found at %s", manifest)
        return None
    try:
        entries = json.loads(manifest.read_text(encoding="utf-8"))
        entry = next(
            (
                e for e in entries
                if isinstance(e, dict) and e.get("reference_id") == reference_id
            ),
            None,
        )
    except (json.JSONDecodeError, OSError, AttributeError, TypeError) as exc:
        logger.warning("audio.cpp: reference manifest unreadable: %s", exc)
        return None
    if entry is None:
        logger.warning(
            "audio.cpp: reference '%s' is absent from the P1 manifest", reference_id
        )
        return None

    recorded = Path(str(entry.get("sample_mp3_path", "")))
    sample = recorded if recorded.is_file() else (
        manifest.parent / "samples" / f"{reference_id}.mp3"
    )
    if not sample.is_file():
        logger.warning(
            "audio.cpp: sample audio of reference '%s' not found (tried %s)",
            reference_id, sample,
        )
        return None

    try:
        stat = sample.stat()
    except OSError as exc:
        logger.warning("audio.cpp: sample '%s' unreadable: %s", sample, exc)
        return None
    key = (str(sample), stat.st_mtime_ns, stat.st_size)
    wav_b64 = _AUDIOCPP_WAV_CACHE.get(key)
    if wav_b64 is None:
        wav_b64 = _mp3_to_wav_base64(sample)
        if wav_b64 is None:
            return None
        _AUDIOCPP_WAV_CACHE[key] = wav_b64
    return wav_b64, str(entry.get("sample_text", ""))


def _wav_to_mp3(wav_bytes: bytes) -> bytes | None:
    """MP3 at 192 kbps from WAV bytes, or ``None`` when they are not audio.

    The pipeline's file contract and its duration estimate both assume that
    bitrate, as on the other narrator paths.
    """
    if not wav_bytes:
        return None
    try:
        from pydub import AudioSegment

        buf = io.BytesIO()
        AudioSegment.from_file(io.BytesIO(wav_bytes), format="wav").export(
            buf, format="mp3", bitrate="192k"
        )
        return buf.getvalue()
    except Exception as exc:  # pragma: no cover — pydub/ffmpeg missing
        logger.error("audio.cpp: WAV->MP3 conversion failed: %s", exc)
        return None


def audiocpp_fish_audio(
    text: str,
    reference_id: str = "",
    seed: int = 42,
    temperature: float = 0.7,
    top_p: float = 0.9,
    format: str = "mp3",
    timeout: int = 600,
) -> bytes | None:
    """Synthesize speech through the local audio.cpp server (S2-Pro GGUF).

    Same contract as :func:`fishaudio_tts` -- MP3 bytes on success, ``None``
    on failure -- so the Fish path renders a chunk with either engine. The
    request is the OpenAI-compatible ``POST /v1/audio/speech``; the voice is
    the P1 reference of ``reference_id``, inlined as WAV because the server
    holds no reference library of ours. The server answers WAV.
    """
    if format != "mp3":
        raise ValueError(f"audiocpp_fish_audio renders MP3 only, not {format!r}")
    reference = _audiocpp_reference(reference_id)
    if reference is None:
        return None
    wav_b64, reference_text = reference
    payload: dict = {
        "model": _AUDIOCPP_FISH_MODEL,
        "input": text,
        "response_format": "wav",
        "seed": seed,
        "voice_ref": {"type": "base64", "data": wav_b64},
        "reference_text": reference_text,
        "options": {"temperature": temperature, "top_p": top_p},
    }
    try:
        resp = requests.post(
            f"{_AUDIOCPP_FISH_BASE_URL}/v1/audio/speech",
            json=payload,
            timeout=timeout,
        )
        resp.raise_for_status()
        wav_bytes = resp.content
    except requests.HTTPError as exc:
        body = exc.response.text[:300] if exc.response is not None else "<no response>"
        logger.error("audio.cpp speech error: %s body=%s", exc, body)
        return None
    except requests.RequestException as exc:
        logger.error("audio.cpp speech error: %s", exc)
        return None
    return _wav_to_mp3(wav_bytes)


def _fishaudio_fallback_to_service(
    seg: AnnotatedSegment,
    fishaudio_text: str,
    reference_id: str,
    seed: int,
    mp3_path: Path,
    *,
    failed_chunks: int,
    attempts: int,
) -> TTSResult:
    """Re-render a whole segment on the FishAudio service after audio.cpp failed.

    The fallback is recorded -- log, console, :func:`audiocpp_fallbacks` --
    and the segment is cached under the service's key, so the next audio.cpp
    run tries it again instead of serving the service's audio as an
    audio.cpp render.
    """
    _AUDIOCPP_FALLBACKS[seg.seg_index] = attempts
    logger.warning(
        "[P5] seg %s: audio.cpp route failed (%d chunk(s), %d render(s)) - "
        "the whole segment goes back to the FishAudio service",
        seg.seg_index, failed_chunks, attempts,
    )
    print(
        f"  [P5] seg {seg.seg_index} audio.cpp FAILED: {failed_chunks} "
        f"chunk(s) - falling back to FishAudio for the whole segment"
    )
    return _synthesize_fishaudio_path(
        seg=seg,
        fishaudio_text=fishaudio_text,
        reference_id=reference_id,
        seed=seed,
        mp3_path=mp3_path,
        current_hash=_text_hash(fishaudio_text),
        _route=_ROUTE_FISHAUDIO,
    )


def _synthesize_fishaudio_path(
    seg: AnnotatedSegment,
    fishaudio_text: str,
    reference_id: str,
    seed: int,
    mp3_path: Path,
    current_hash: str,
    _route: str | None = None,
) -> TTSResult:
    """Legacy FishAudio S2-Pro synthesis path (Issue #1600 / F4 mapping).

    Extracted from _synthesize_segment on 2026-09-07 (Issue #15002) so the
    narrator-routing branch can delegate to it from tests without touching
    the Qwen gateway. Non-narrator speakers always go through this path.

    #19694: the same model is rendered by one of two engines, chosen per
    segment by :func:`_fishaudio_route` -- ``audiocpp_fish_audio`` (local
    audio.cpp server) or ``fishaudio_tts`` (FishAudio service). ``_route``
    is given only by the fallback re-entry.
    """
    route = _fishaudio_route(seg) if _route is None else _route
    if route == _ROUTE_AUDIOCPP:
        current_hash = _fishaudio_cache_hash(route, fishaudio_text)

    if mp3_path.exists():
        # Check if TTS text changed since last generation
        cached_hash = ""
        results_path = BASE_DIR / "outputs" / "tts_results.json"
        if results_path.exists():
            try:
                results_data = json.loads(results_path.read_text(encoding="utf-8"))
                for r in results_data:
                    if r.get("seg_index") == seg.seg_index:
                        cached_hash = r.get("text_hash", "")
                        break
            except (json.JSONDecodeError, KeyError):
                pass

        if cached_hash == current_hash:
            size = mp3_path.stat().st_size
            duration = audio_duration_mp3(mp3_path.read_bytes()) if size > 0 else 0.0
            return TTSResult(
                seg_index=seg.seg_index,
                speaker=seg.speaker,
                reference_id=reference_id,
                mp3_path=str(mp3_path),
                duration_s=duration,
                seed=seed,
                engine=route,
                status="cached",
                attempts=0,
                text_hash=current_hash,
            )
        # Text changed — delete stale MP3 and regenerate
        print(f"    [P5] seg {seg.seg_index}: text changed, regenerating")
        mp3_path.unlink(missing_ok=True)

    chunks = _split_long_text(fishaudio_text)

    # Extract the leading tag prefix (e.g. "[emphasis] ") to prepend to each chunk.
    # This ensures every chunk carries the segment's prosody tag.
    tag_prefix = ""
    tag_match = re.match(r"(\[[^\]]+\]\s+)+", fishaudio_text)
    if tag_match:
        tag_prefix = tag_match.group(0)
        # Remove tag prefix from chunks (it's only in the first one)
        if chunks:
            chunks[0] = chunks[0][len(tag_prefix):].strip()

    # F4 (Issue #1600): modulate temperature by P3 dramatic tension instead of
    # hardcoded 0.7. Low tension → more controlled delivery (~0.5), high
    # tension → more expressive variation (~0.9). Voice identity remains stable
    # because reference_id + seed are unchanged; only sampling diversity moves.
    #
    # Rationale for the linear mapping and range:
    #   - S2-Pro default temperature is 0.7 (neutral). Values < 0.5 produce
    #     near-identical outputs across seeds (observed during WER testing,
    #     session 23/05/2026, Act 1 narrator segments). Values > 0.95 produce
    #     unstable prosody with occasional word drops.
    #   - The range [0.4, 0.95] was chosen to avoid these extremes while giving
    #     meaningful variation. The slope 0.04/point maps tension 0→0.5 and
    #     tension 10→0.9, centered around the S2-Pro default.
    #   - This is a FIRST-PASS heuristic. Empirical validation via WER on a
    #     held-out set (e.g. Act 3 segments) would strengthen confidence.
    tension = 5
    if seg.dramatic_ref is not None:
        tension = max(0, min(10, seg.dramatic_ref.tension_0_10))
    temperature = max(0.4, min(0.95, 0.5 + 0.04 * tension))

    # Build TTS requests for each chunk, prepending the tag prefix
    tts_requests = []
    for chunk in chunks:
        chunk_text = f"{tag_prefix}{chunk}" if tag_prefix else chunk
        tts_requests.append({
            "text": chunk_text,
            "reference_id": reference_id,
            "seed": seed,
            "temperature": temperature,
            "top_p": 0.9,
            "format": "mp3",
            "timeout": 300,
        })

    # Thermal backoff: pause between segments to prevent GPU overheating.
    # target 72C = light 3s pause, up to 30s pause at 80C+, full cooldown above.
    thermal_backoff(target_temp=72, max_temp=80, base_sleep=3.0, max_sleep=30.0)

    # #19694: every chunk of the segment goes through ONE engine.
    render = audiocpp_fish_audio if route == _ROUTE_AUDIOCPP else fishaudio_tts

    # If single chunk, use direct call
    if len(tts_requests) == 1:
        audio = render(**tts_requests[0])
        attempts = 1
        if audio is None:
            thermal_wait()
            audio = render(**tts_requests[0])
            attempts = 2
        audio_parts = [audio] if audio else []
    else:
        # Multi-chunk: synthesize SEQUENTIALLY (FishAudio is single-threaded)
        audio_results: list[bytes | None] = []
        attempts = 0
        failed_chunks: list[int] = []
        for i, req in enumerate(tts_requests, start=1):
            audio = render(**req)
            attempts += 1
            if audio is None:
                thermal_wait()
                audio = render(**req)
                attempts += 1
            if not audio:
                # A falsy render is a failed render: the single-chunk branch
                # below already treats an empty body as a failure ("[audio] if
                # audio else []"), so b"" must not count as a delivered chunk.
                failed_chunks.append(i)
            audio_results.append(audio)

        if failed_chunks:
            if route == _ROUTE_AUDIOCPP:
                # #19694: the audio.cpp route is the one with a substitute.
                # The service re-renders the whole segment; mixing the two
                # engines inside one segment would change timbre mid-passage.
                return _fishaudio_fallback_to_service(
                    seg, fishaudio_text, reference_id, seed, mp3_path,
                    failed_chunks=len(failed_chunks), attempts=attempts,
                )
            # A failed chunk used to be silently DROPPED: the remaining chunks
            # were concatenated, the segment was written and reported
            # "generated", and the audiobook simply lost up to ~220 characters
            # of dialogue with nothing anywhere saying so. That is the exact
            # opposite of the contract the other render paths hold -- the Qwen
            # client returns None "so a partial passage is never silently
            # measured", and the single-chunk branch here fails the segment.
            # A missing segment is visible in the report; a hole is not, so
            # the segment fails as a whole when any of its chunks failed.
            logger.error(
                "[P5] seg %s: %d chunk(s) failed (%s) - segment failed, "
                "no partial passage is shipped",
                seg.seg_index, len(failed_chunks), failed_chunks,
            )
            print(
                f"  [P5] seg {seg.seg_index} FAILED: {len(failed_chunks)} "
                f"chunk(s) failed {failed_chunks} of {len(tts_requests)} - "
                f"no partial passage is shipped"
            )
            return TTSResult(
                seg_index=seg.seg_index,
                speaker=seg.speaker,
                reference_id=reference_id,
                mp3_path="",
                duration_s=0.0,
                seed=seed,
                engine=route,
                status="failed",
                attempts=attempts,
                text_hash=current_hash,
            )

        audio_parts = [a for a in audio_results if a is not None]

    if not audio_parts:
        if route == _ROUTE_AUDIOCPP:
            return _fishaudio_fallback_to_service(
                seg, fishaudio_text, reference_id, seed, mp3_path,
                failed_chunks=1, attempts=attempts,
            )
        return TTSResult(
            seg_index=seg.seg_index,
            speaker=seg.speaker,
            reference_id=reference_id,
            mp3_path="",
            duration_s=0.0,
            seed=seed,
            engine=route,
            status="failed",
            attempts=attempts,
            text_hash=current_hash,
        )

    final_audio = _concat_audio_parts(audio_parts)
    mp3_path.write_bytes(final_audio)
    duration = audio_duration_mp3(final_audio)

    return TTSResult(
        seg_index=seg.seg_index,
        speaker=seg.speaker,
        reference_id=reference_id,
        mp3_path=str(mp3_path),
        duration_s=duration,
        seed=seed,
        engine=route,
        status="generated",
        attempts=attempts,
        text_hash=current_hash,
    )


def _synthesize_segment(seg: AnnotatedSegment, fishaudio_text: str) -> TTSResult:
    """Synthesize a single segment, dispatching narrateur -> Qwen VoiceDesign.

    F6 (Issue #15002): narrator segments are routed to Qwen3-TTS VoiceDesign
    when NARRATOR_QWEN_ROUTING is ON (default "0" since the #19454 WER
    measurement — the Qwen narrator degrades literary French to ~0.52 WER
    while the FishAudio clone stays at 0.000-0.067). Every other speaker
    stays on the legacy FishAudio S2-Pro path. On Qwen gateway failure the
    narrator branch raises NarratorQwenUnavailable — there is no silent
    fallback to FishAudio (acceptance #6 of #15002).
    """
    reference_id = _resolve_voice(seg)
    seed = 42 + seg.seg_index
    mp3_path = TTS_DIR / f"seg_{seg.seg_index:04d}_{seg.speaker}.mp3"
    current_hash = _text_hash(fishaudio_text)

    # F6 (#15002) / phase 1 (#19692): narrator-only routing to the selected
    # alternate engine (Qwen VoiceDesign by default, CosyVoice3 behind its
    # flag). Runs BEFORE the cache check so a stale FishAudio MP3 cannot
    # shadow a narrator reroute.
    if _should_route_narrator_to("qwen_voicedesign", seg):
        return _synthesize_narrator_qwen(
            seg=seg,
            fishaudio_text=fishaudio_text,
            mp3_path=mp3_path,
            seed=seed,
            text_hash=current_hash,
        )
    if _should_route_narrator_to("cosyvoice3", seg):
        return _synthesize_narrator_cosyvoice3(
            seg=seg,
            fishaudio_text=fishaudio_text,
            mp3_path=mp3_path,
            seed=seed,
            text_hash=current_hash,
        )
    if _should_route_narrator_to("customvoice", seg):
        return _synthesize_narrator_customvoice(
            seg=seg,
            fishaudio_text=fishaudio_text,
            mp3_path=mp3_path,
            seed=seed,
            text_hash=current_hash,
        )
    if _should_route_narrator_to("zonos3", seg):
        return _synthesize_narrator_zonos3(
            seg=seg,
            fishaudio_text=fishaudio_text,
            mp3_path=mp3_path,
            seed=seed,
            text_hash=current_hash,
        )

    return _synthesize_fishaudio_path(
        seg=seg,
        fishaudio_text=fishaudio_text,
        reference_id=reference_id,
        seed=seed,
        mp3_path=mp3_path,
        current_hash=current_hash,
    )


# ---------------------------------------------------------------------------
# F6 — Narrator routing to Qwen3-TTS VoiceDesign (Issue #15002)
# ---------------------------------------------------------------------------

class NarratorQwenUnavailable(RuntimeError):
    """Raised when the Qwen3-TTS gateway is unreachable or returns audio of
    unexpected shape. The pipeline surfaces this as a hard failure per
    acceptance #6 of #15002 — we never silently swap back to FishAudio
    because that would mask the regression #1028 measured.
    """


def _strip_brackets_for_qwen(text: str) -> str:
    """Strip FishAudio S2-Pro bracket tags before sending to Qwen VoiceDesign.

    VoiceDesign does NOT interpret [whispering]/[sad]/[emphasis] — it
    receives a single `instructions` prompt and renders the `input` text as
    natural speech. Brackets would either be ignored or, worse, vocalized
    (S2-Pro regression #1277/#1485 — WER explosion on bracket text).
    """
    # Replace bracket tags with a SPACE, never with nothing: the old
    # pattern ate the tag and its trailing whitespace, gluing the
    # neighbouring words ("route,[short pause] quand" -> "route,quand",
    # "neige[pause] et" -> "neigeet"). The glued punctuation corrupts the
    # plain-text engines' rendering -- measured #19692: CosyVoice3 fed a
    # glued run-on omits everything before the glue point (seg 57: the
    # audio starts at "quand", the first clause never spoken; same
    # signature on segs 19/38/76) -- and it hides sentence boundaries
    # from the CV3 chunker, un-chunking text the chunking was built to
    # bound.
    text = re.sub(r"\[[^\]]+\]", " ", text)
    return re.sub(r"\s+", " ", text).strip()


def _synthesize_narrator_qwen(
    seg: AnnotatedSegment,
    fishaudio_text: str,
    mp3_path: Path,
    seed: int,
    text_hash: str,
) -> TTSResult:
    """Synthesize a narrator segment via Qwen3-TTS VoiceDesign (port :8196).

    Returns a TTSResult with status="generated" on success or
    status="failed" on Qwen gateway failure (never silently falls back to
    FishAudio — see NarratorQwenUnavailable for the rationale).
    """
    # Imported here (not at module top) so that this module remains usable
    # even if the prosody_lab package is absent in a slim environment.
    from .prosody_lab.qwen_tts_client import qwen_tts_voicedesign_chunked

    plain_text = _strip_brackets_for_qwen(fishaudio_text)
    if not plain_text:
        raise NarratorQwenUnavailable(
            f"seg {seg.seg_index}: empty text after stripping brackets"
        )

    # Attack guard (#19739): same organ and same hard-failure contract as the
    # CV3 narrator path -- a chunk that starts mid-text loses its attack and
    # only the ASR sees it. The lever is the re-render (no seed on this
    # transport), and the passage is refused if the attack is still missing.
    attack_report: dict = {}

    wav_bytes = qwen_tts_voicedesign_chunked(
        plain_text,
        instructions=_QWEN_NARRATOR_INSTRUCTIONS,
        language="French",
        speed=1.0,
        max_chars=_MAX_CHUNK_CHARS,
        per_chunk_timeout=290,
        gap_ms=120,
        attack_guard=True,
        attack_report=attack_report,
    )
    if not wav_bytes:
        raise NarratorQwenUnavailable(
            f"seg {seg.seg_index}: Qwen returned None (gateway unreachable, "
            f"render failed, or an attack the guard could not obtain after "
            f"{attack_report.get('attempts', 0)} render(s) on chunk "
            f"{attack_report.get('aborted_chunk')})"
        )

    # VoiceDesign returns WAV; downstream pipeline writes MP3 (same naming
    # convention as FishAudio path). Convert via pydub at 192 kbps to match.
    try:
        from pydub import AudioSegment
        audio = AudioSegment.from_file(io.BytesIO(wav_bytes), format="wav")
        buf = io.BytesIO()
        audio.export(buf, format="mp3", bitrate="192k")
        mp3_bytes = buf.getvalue()
    except Exception as exc:  # pragma: no cover — pydub/ffmpeg missing
        raise NarratorQwenUnavailable(
            f"seg {seg.seg_index}: WAV->MP3 conversion failed: {exc}"
        ) from exc

    mp3_path.write_bytes(mp3_bytes)
    duration = audio_duration_mp3(mp3_bytes)

    return TTSResult(
        seg_index=seg.seg_index,
        speaker=seg.speaker,
        reference_id=_QWEN_NARRATOR_REFERENCE_ID,
        mp3_path=str(mp3_path),
        duration_s=duration,
        seed=seed,
        engine="qwen_voicedesign",
        status="generated",
        attempts=1,
        text_hash=text_hash,
    )


# ---------------------------------------------------------------------------
# Phase A0 (#25835) — Narrator routing to ZONOS3 Mini
# ---------------------------------------------------------------------------

class NarratorZonos3Unavailable(RuntimeError):
    """Raised when ZONOS3 Mini cannot synthesize a narrator segment
    (service not woken, unreachable, 4xx/5xx, an empty render, a
    degenerate short render, or a render cut at the one-request
    ceiling). Same contract as the three other narrator engines
    (#15002 acceptance 6): hard failure, never a silent fall back to
    FishAudio.
    """


# Short-audio floor for ZONOS3 (same gross-backstop logic as the CV3 and
# CustomVoice degenerate-render guards): legitimate French speech tops out
# well under 40 chars/s, so a whole-segment render under this floor is a
# degenerate render, not fast speech.
_ZONOS3_MIN_CHARS_PER_SEC = 40.0
_ZONOS3_MIN_ABS_S = 0.20


def _zonos3_min_expected_s(text: str) -> float:
    """Shortest audio that could plausibly hold `text` (ZONOS3)."""
    return max(_ZONOS3_MIN_ABS_S, len(text) / _ZONOS3_MIN_CHARS_PER_SEC)


def _synthesize_narrator_zonos3(
    seg: AnnotatedSegment,
    fishaudio_text: str,
    mp3_path: Path,
    seed: int,
    text_hash: str,
) -> TTSResult:
    """Synthesize a narrator segment via ZONOS3 Mini (`POST /v2/generate`).

    The segment's FishAudio bracket tags are stripped: ZONOS3 reads the
    request text literally and has no tag grammar.  The continuous
    steering comes from the annotation sidecar, resolved by
    `v4.zonos3_steering` against the directions the served bundle
    actually exposes, with the doses centred on the served calibration;
    `control_spans` offsets are code points of the stripped text.  An axis
    the bundle cannot steer is reported as degraded — its FishAudio tag is
    named in the log, never re-injected into the text.

    The container does not stay resident, so the service is woken first.
    Any wake failure, transport failure, empty render, degenerate short
    render, or render cut at the one-request ceiling raises
    NarratorZonos3Unavailable.
    """
    plain_text = _strip_brackets_for_qwen(fishaudio_text)
    if not plain_text:
        raise NarratorZonos3Unavailable(
            f"seg {seg.seg_index}: empty text after stripping brackets"
        )

    # Imported here (not at module top) so hermetic tests need neither the
    # ZONOS3 service nor pydub — the guards above run network-free.
    from .zonos3_client import (
        FRAME_SECONDS,
        MAX_RENDER_SECONDS,
        audio_duration_wav,
        zonos3_controls,
        zonos3_ensure_up,
        zonos3_tts,
    )
    from .zonos3_steering import fallback_text, resolve_steering

    # Wake before reading the bundle or rendering: a stopped container
    # answers nothing, and a silent fall back to another engine would be
    # the failure #15002 acceptance 6 forbids.
    if not zonos3_ensure_up():
        raise NarratorZonos3Unavailable(
            f"seg {seg.seg_index}: ZONOS3 service could not be woken "
            f"(container tts-zonos3 not healthy)"
        )

    # Resolve the segment's steering against what the server serves. The
    # controls index is read live so the request only steers directions
    # the loaded bundle exposes, at doses centred on its own calibration.
    controls_index = zonos3_controls()
    if not controls_index:
        logger.warning(
            "seg %s: ZONOS3 /v2/controls unreadable — no axis steered on "
            "this render",
            seg.seg_index,
        )
    annotations = _zonos3_annotations_for_segment(seg)
    resolution = resolve_steering(annotations, controls_index)

    # An axis the bundle cannot steer is reported, with the tag its intent
    # is left to.  The tag is NOT put into the text: ZONOS3 renders what it
    # is given (measured: a bracketed prefix lengthened the render by 0.87 s
    # at the same seed).
    if resolution.is_degraded:
        logger.warning(
            "seg %s: ZONOS3 axes not steered: %s (FishAudio tags left out "
            "of the text: %s)",
            seg.seg_index,
            resolution.degraded_axes,
            fallback_text(resolution.fallback_tags) or "none",
        )
    text = plain_text

    audio, seed_used = zonos3_tts(
        text,
        reference_id=_ZONOS3_NARRATOR_REFERENCE_ID,
        reference_audio_path=_ZONOS3_NARRATOR_REFERENCE_CLIP,
        seed=seed,
        controls=resolution.controls or None,
        control_spans=resolution.control_spans or None,
    )
    if not audio:
        raise NarratorZonos3Unavailable(
            f"seg {seg.seg_index}: ZONOS3 returned no audio (service "
            f"unreachable, 4xx/5xx, or a render failure)"
        )

    # Duration is read from the WAV header (the M4B chaptering step
    # consumes it); a render under the char-derived floor is degenerate.
    duration_s = audio_duration_wav(audio)
    floor_s = _zonos3_min_expected_s(plain_text)
    # A 0s render is degenerate too: it must fail, not pass as "generated".
    if duration_s < floor_s:
        raise NarratorZonos3Unavailable(
            f"seg {seg.seg_index}: ZONOS3 render {duration_s:.2f}s is under "
            f"the plausibility floor {floor_s:.2f}s for {len(plain_text)} "
            f"chars — degenerate render, not fast speech"
        )

    # The server cuts a render at its frame budget without any signal
    # (measured 2026-11-27: 1 991 audio frames = 132.733 s, and a longer
    # text lands exactly there).  A render at the ceiling was cut, so the
    # segment cannot ship as rendered.
    ceiling_s = MAX_RENDER_SECONDS - 2 * FRAME_SECONDS
    if duration_s >= ceiling_s:
        raise NarratorZonos3Unavailable(
            f"seg {seg.seg_index}: ZONOS3 render reached the one-request "
            f"ceiling ({duration_s:.3f}s >= {ceiling_s:.3f}s) for "
            f"{len(text)} chars — the text was cut, split the segment"
        )

    # Write the rendered audio: the narrator engine contract is an MP3 at
    # 192 kbps (matching the other narrator paths). Convert when pydub is
    # available, otherwise keep the WAV. `written_path` tracks the file that
    # is actually on disk so the result never points at a .mp3 that was
    # never written (a missing pydub writes a .wav, not the .mp3).
    written_path = mp3_path
    try:
        from pydub import AudioSegment

        audio_segment = AudioSegment.from_file(io.BytesIO(audio), format="wav")
        buffer = io.BytesIO()
        audio_segment.export(buffer, format="mp3", bitrate="192k")
        written_path.write_bytes(buffer.getvalue())
    except Exception:  # pragma: no cover — pydub/ffmpeg missing
        written_path = mp3_path.with_suffix(".wav")
        written_path.write_bytes(audio)

    return TTSResult(
        seg_index=seg.seg_index,
        speaker=seg.speaker,
        reference_id=_NARRATOR_ENGINE_REFERENCE_IDS["zonos3"],
        mp3_path=str(written_path),
        duration_s=duration_s,
        # The seed the runtime reports in X-Seed is the one recorded in
        # the manifest (acceptance #6: captured, never invented). When the
        # header is absent the field stays None — substituting the requested
        # seed here would record a value the runtime never reported.
        seed=seed_used,
        engine="zonos3",
        status="generated",
        attempts=1,
        text_hash=text_hash,
    )


def _zonos3_annotations_for_segment(seg: AnnotatedSegment) -> list:
    """Derive ZONOS3 steering annotations for a segment.

    The rich source is the annotation sidecar written by P4
    (`p4_annotation.py`), which this reads when present. In the absence
    of a sidecar entry, the segment's FishAudio tags seed a conservative,
    rule-derived annotation so the engine is never left un-steered: the
    mapping is the one declared in `zonos3_steering.AXIS_MAPPINGS`, and
    the source is recorded as "rule" so a disputed render can be traced
    back to a rule, not to a silent LLM call.
    """
    sidecar = _load_zonos3_sidecar()
    # A sidecar hit means the LLM/human decided; use it verbatim.
    sidecar_entries = sidecar.for_segment(seg.seg_index)
    if sidecar_entries:
        return sidecar_entries

    # Rule fallback: map the segment's FishAudio tags to the nearest axis
    # (the deterministic bridge shared with P4's sidecar writer).
    from .zonos3_steering import annotations_from_tags

    return annotations_from_tags(seg.seg_index, seg.tags_used)


def _load_zonos3_sidecar():
    """Load the P4 annotation sidecar, or an empty batch if absent.

    The sidecar is written beside the FishAudio tag output by
    `p4_annotation.py`; reading it here (rather than threading it
    through the call stack) keeps the narrator branch self-contained.
    A missing sidecar is not an error: the rule fallback then applies.
    """
    from .schemas import Zonos3AnnotationBatch

    path = BASE_DIR / "outputs" / "zonos3_annotations_v4.json"
    if not path.exists():
        return Zonos3AnnotationBatch()
    try:
        import json as _json

        return Zonos3AnnotationBatch.model_validate(_json.loads(path.read_text()))
    except Exception as exc:
        logger.warning("Could not read ZONOS3 sidecar at %s: %s", path, exc)
        return Zonos3AnnotationBatch()


def _narrator_engine_flags() -> dict[str, bool]:
    """Narrator engine activation flags, one entry per candidate engine."""
    return {
        "qwen_voicedesign": _NARRATOR_QWEN_ROUTING,
        "cosyvoice3": _NARRATOR_COSYVOICE3_ROUTING,
        "customvoice": _NARRATOR_CUSTOMVOICE_ROUTING,
        "zonos3": _NARRATOR_ZONOS3_ROUTING,
    }


def _selected_narrator_engine() -> str | None:
    """The single active narrator engine, or None (legacy FishAudio path).

    Two active flags is a configuration error: raising beats an undocumented
    precedence that would silently change the rendered voice (#15002
    acceptance 6 — no silent engine swap).
    """
    active = [engine for engine, on in _narrator_engine_flags().items() if on]
    if len(active) > 1:
        raise ValueError(
            "narrator engine flags are exclusive: "
            + ", ".join(f"{e}={on}" for e, on in _narrator_engine_flags().items())
        )
    return active[0] if active else None


def _should_route_narrator_to(engine: str, seg: AnnotatedSegment) -> bool:
    """Decide whether a narrator segment routes to `engine`.

    Engine-independent successor of _should_route_narrator_to_qwen (#19692
    acceptance 4): routing stays explicit, testable, and limited to the
    narrator (acceptance #1 of #15002). All other speakers stay on FishAudio
    clone whatever the flags.
    """
    return seg.speaker == "narrateur" and _selected_narrator_engine() == engine


# ---------------------------------------------------------------------------
# Phase 1 (#19692) — Narrator routing to CosyVoice3, chunked by sentence
# ---------------------------------------------------------------------------
# Measured on the A0C bench (#17586): the unchunked CosyVoice3 render omits
# whole sentences (absent under 3/3 ASRs), and the chunked re-render recovers
# the targeted segments but moves losses to chunk onsets — which is exactly
# why p7_verify counts missing >=3-word segments instead of trusting the mean
# WER (c.6035598289).

class NarratorCosyVoice3Unavailable(RuntimeError):
    """Raised when CosyVoice3 cannot synthesize a narrator segment (model
    missing, inference failure, conversion failure). Same contract as
    NarratorQwenUnavailable: hard failure, never a silent fall back to
    FishAudio (#15002 acceptance 6)."""


# Chunker spec = the one measured on the A0C bench (#17586, suite 1 Zonos /
# suite 2 CosyVoice3): <=280 chars, sentence boundaries, clause fallback.
_CV3_MAX_CHUNK_CHARS = 280
_CV3_PAUSE_S = 0.25  # silence between chunks

# Degenerate-render guard (#19692). CosyVoice3 can return from
# `inference_zero_shot` having emitted a single speech token: the caller gets
# a well-formed WAV of exactly 1/25 s -- CosyVoice's own `token_hop_len` --
# with no error at all. Slightly longer inputs crash instead, in the f0
# predictor, because the mel is shorter than its first conv1d kernel. The two
# faces are ONE event, so a duration floor catches both and a re-roll clears
# both.
#
# Measured on the run-5 corpus (2026-10-07): the slowest 5% of the 257
# legitimate narrator segments run at 15.4 chars/s (median 20.1), while the 9
# silently degenerate ones ran at 108-560 chars/s -- one of them 57 chars in
# 0.10 s. A 40 chars/s floor sits 2.6x under the slowest legitimate segment
# and 2.7x over the fastest degenerate one; the absolute term keeps a
# two-character chunk from being judged by a ratio alone.
#
# The degeneracy is a function of (text, SEED), not of the text: across 3
# failing texts x 5 alternate seeds, 17 of 18 renders came back at a
# plausible duration for the same text. Hence a re-roll rather than a text
# transformation -- and note the corollary, that no chunking rule could have
# fixed it, since the failing texts spanned 1 to 7 tokens while a 7-token
# input failed and a 4-token one succeeded.
#
# NOT transferable to the cache path: these floors are WAV durations, and an
# MP3 carries ~0.1 s of tag and final-frame padding, so the same check applied
# to a cached MP3 would re-render a legitimately short "--Non." on every run.
#
# Where 40 comes from, measured over the 270-narrator artifact and NOT derived
# from a ratio anyone liked (#19692):
#   * legitimate narrator speech: p05 15.3, median 20.1, highest 38.9 chars/s
#   * segments between 43.1 and 69 chars/s (eight of them transcribed by ASR)
#     are ALL defective: seg 158 reads 3 words where the text has 12, seg 227
#     79 where it has 156 -- partial degeneration, not fast speech
#   * gross degenerates (one token): 99 to 560 chars/s
# The corpus has NOTHING between 38.9 and 43.1, so the floor sits in an
# empirically empty band rather than in the middle of a population. Its
# margins are therefore thin on both sides (1.03x above the fastest legitimate,
# 1.08x under the slowest defective) and that is stated rather than dressed up:
# this floor is a GROSS backstop, not the fidelity organ. Fidelity is p7's
# omission control, which votes three ASRs and is what the gate reads.
_CV3_MIN_CHARS_PER_SEC = 40.0
_CV3_MIN_ABS_S = 0.20
# Five, not one: an alternate seed is not a guaranteed good seed. Measured
# over 8 texts x 6 seeds, seed 7 degenerated on a text that seed 42 rendered
# fine, and seed 43 on another -- so every attempt has to be checked against
# the floor rather than the first re-roll trusted. At ~5% per-attempt
# degeneracy off the unlucky seed, five attempts leave ~3e-7 per chunk, and a
# healthy chunk still leaves the loop on its first pass.
_CV3_RENDER_ATTEMPTS = 5
# attempt 0 reproduces the pre-guard seed exactly, so a healthy chunk renders
# bit-identically and only a degenerate one is perturbed.
_CV3_RETRY_SEED_STRIDE = 104_729  # prime, unrelated to seed + seg_index

# Attack guard (#19739, phase 2): a chunk that passes the duration floor can
# still start mid-text -- the onset-drop measured in phase 1 (PR #19699) is
# seed-dependent and invisible to any duration check (the chars/s bands of
# clean and omitting renders overlap fully), so only the ASR can see it. The
# verdict organ is v4.attack_guard (delivered by #21459); this loop is where
# it plugs in: a floor-passing render is accepted only if the ASR hears the
# chunk's first words, otherwise the same spaced-seed re-roll that answers a
# degenerate render answers the dropped attack. V4_ATTACK_GUARD=off restores
# the pre-guard acceptance (one ASR call less) -- that is the A/B arm the
# measured comparison needs, not a production mode: a run with the guard off
# ships the onset-drop the issue exists to close.
_ATTACK_GUARD_ENV = "V4_ATTACK_GUARD"
_ATTACK_GUARD_ASR_BASE_URL_ENV = "V4_ASR_BASE_URL"
# Same endpoint and model as the omission organ p7 (localhost:8190,
# large-v3-turbo): the guard must measure exactly what p7 measures, so an
# "attack dropped" verdict and a p7 omission span cannot diverge.
_ATTACK_GUARD_ASR_BASE_URL = "http://localhost:8190"


def _attack_guard_enabled() -> bool:
    """V4_ATTACK_GUARD reads on, off, 0/1 -- default ON (the correction is the
    phase-2 deliverable, not an opt-in)."""
    return os.getenv(_ATTACK_GUARD_ENV, "on").strip().lower() not in {
        "0", "off", "no", "false",
    }


def _resolve_attack_asr():
    """wav path -> transcript, on the organ's http client (asr_http).

    The callable is resolved per segment, not at import: tests inject their
    own, and the run can point V4_ASR_BASE_URL at the Whisper server of the
    machine that carries the services.
    """
    from .attack_guard import asr_http

    base_url = os.getenv(
        _ATTACK_GUARD_ASR_BASE_URL_ENV, _ATTACK_GUARD_ASR_BASE_URL
    )

    def _transcribe(wav_path) -> str:
        return asr_http({"audio": str(wav_path)}, base_url=base_url)

    return _transcribe


def _cv3_attack_verdict(candidate, sr, chunk, chunk_index, chunk_seed, asr_fn, tmp_dir):
    """Floor passed -- does the ASR hear the chunk's first words? (#19739)

    Writes the candidate to a scratch wav (the organ's clients read a file),
    transcribes it with the injected asr_fn and delegates the verdict to
    attack_guard.evaluate_chunk. Returns the organ's verdict dict; the caller
    decides what a dropped attack costs.
    """
    import torchaudio

    from .attack_guard import evaluate_chunk

    wav_path = Path(tmp_dir) / f"chunk_{chunk_index}_attack.wav"
    torchaudio.save(str(wav_path), candidate, sr, format="wav")
    transcript = asr_fn(wav_path)
    return evaluate_chunk(
        {
            "chunk_index": chunk_index,
            "text": chunk,
            "seed": chunk_seed,
            "engine": "cosyvoice3",
            "audio": str(wav_path),
        },
        transcript,
    )

# CosyVoice3 AutoModel: ~3.4 GB VRAM, tens of seconds to load — one instance
# per process, not per segment.
_CV3_MODEL_CACHE: dict[str, object] = {}

# The re-roll above treats the symptom; this repairs the cause. Upstream's
# non-vLLM decoder protects its first `min_len` steps against an early stop
# token, but masks only ONE of the three ids it breaks on (#19692):
#
#     self.stop_token_ids = [speech_token_size + i for i in range(3)]
#
#     def sampling_ids(self, weighted_scores, decoded_tokens, sampling, ignore_eos=True):
#         if ignore_eos is True:
#             weighted_scores[self.speech_token_size] = -float('inf')
#         ...
#
#     top_ids = self.sampling_ids(..., ignore_eos=True if i < min_len else False)
#     if top_ids in self.stop_token_ids:      # ANY of the three breaks the loop
#         break
#
# `speech_token_size` IS `stop_token_ids[0]`, so ids 1 and 2 stay samplable
# inside the protected prefix: the floor leaks, and a render ends after a
# single speech token -- 1/25 s = 0.04 s, CosyVoice's token_hop_len. This is
# not a short-text effect and not a seed effect. `min_len` is never even 0
# here: the decoder concatenates prompt_text and adds its length back
# (`text_len += prompt_text_len`), so `min_len == 2 x tokens(tts_text)`, i.e.
# 10 for "Il demanda:" -- a text whose own measured render stopped at exactly
# one token. The floor was armed; two ids walked through it.
#
# The vLLM branch has no such hole (`SamplingParams(min_tokens=min_len)`
# applies to every id in `stop_token_ids`), which is the shape this patch
# restores to the branch we actually run. Patching the loaded sampler rather
# than vendoring a fork keeps the reuse organ-first (#17586): the upstream
# tree stays exactly as installed, and a CosyVoice upgrade that moves these
# attributes fails loudly at load instead of silently rendering unguarded.
_CV3_STOP_FLOOR_FLAG = "_v4_stop_floor_patched"
# The decoder sits two levels down from the object `load_model()` returns:
# `AutoModel()` is a FACTORY that returns `CosyVoice3(...)`, whose `__init__`
# sets `self.model = CosyVoice3Model(...)`, whose own `__init__` sets
# `self.llm = CosyVoice3LM(...)` — and it is the LM that carries
# `sampling_ids` / `stop_token_ids`. Measured, not inferred: a first version of
# this patch addressed `model.llm` and raised on all nine probe segments, for a
# full GPU run of learning nothing (#19692).
_CV3_DECODER_PATH = "model.llm"


def _cv3_decoder(model):
    """Return the CosyVoice3 LM, or raise naming the shape actually observed.

    The diagnosis carries the observed types and attribute names on purpose:
    a vague "no decoder" costs another GPU run to localise, which is exactly
    what the first attempt at this patch spent.
    """
    inner = getattr(model, "model", None)
    llm = getattr(inner, "llm", None) if inner is not None else None
    if llm is None:
        outer_attrs = sorted(vars(model)) if hasattr(model, "__dict__") else []
        inner_attrs = (
            sorted(vars(inner))
            if inner is not None and hasattr(inner, "__dict__")
            else []
        )
        raise NarratorCosyVoice3Unavailable(
            f"CosyVoice3 decoder not found at `{_CV3_DECODER_PATH}`: the loaded "
            f"object is {type(model).__name__}{outer_attrs}, its `.model` is "
            f"{type(inner).__name__ if inner is not None else None}{inner_attrs} "
            "-- the stop-token floor patch cannot be applied; refusing to "
            "render unguarded (#19692)"
        )
    return llm


def _patch_cv3_stop_token_floor(model) -> str:
    """Mask every stop id CosyVoice3 breaks on, for its whole min_len prefix.

    Returns "patched" or "already-patched". Raises
    NarratorCosyVoice3Unavailable when the decoder lacks the attributes the
    patch relies on — a silent skip would mean rendering with the leak still
    open, which is the failure this patch exists to close.
    """
    llm = _cv3_decoder(model)
    missing = [
        name for name in ("sampling_ids", "stop_token_ids") if not hasattr(llm, name)
    ]
    if missing:
        raise NarratorCosyVoice3Unavailable(
            "CosyVoice3 decoder without " + " / ".join(missing) + ": the "
            "stop-token floor patch cannot be applied; refusing to render "
            "unguarded (#19692)"
        )
    if getattr(llm, _CV3_STOP_FLOOR_FLAG, False):
        return "already-patched"

    stop_ids = [int(i) for i in llm.stop_token_ids]
    original = llm.sampling_ids

    def sampling_ids(weighted_scores, decoded_tokens, sampling, ignore_eos=True):
        if ignore_eos:
            for stop_id in stop_ids:
                weighted_scores[stop_id] = -float("inf")
        return original(weighted_scores, decoded_tokens, sampling, ignore_eos=False)

    llm.sampling_ids = sampling_ids
    setattr(llm, _CV3_STOP_FLOOR_FLAG, True)
    return "patched"


def _get_cv3_client():
    """Return the bakeoff CosyVoice3 client module, loaded once.

    The module is loaded DIRECTLY from its file: bakeoff_large/__init__.py
    is markdown prose (documentation), not valid Python — a package import
    of prosody_lab.bakeoff_large crashes on it with a SyntaxError. Same
    organ-first reuse as the A0C bench (#17586), which dodged the same file
    by importing clients.cosyvoice3 off sys.path.
    """
    if "client" not in _CV3_MODEL_CACHE:
        import importlib.util

        cv3_path = (
            Path(__file__).parent
            / "prosody_lab"
            / "bakeoff_large"
            / "clients"
            / "cosyvoice3.py"
        )
        spec = importlib.util.spec_from_file_location("cv3_bakeoff_client", cv3_path)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        _CV3_MODEL_CACHE["client"] = module
    return _CV3_MODEL_CACHE["client"]


def _load_cv3_model():
    """Load the CosyVoice3 AutoModel once per process (organ-first reuse of
    the prosody_lab bakeoff client, measured on #17586).

    The decoder is patched on the way out — `_patch_cv3_stop_token_floor`
    closes the leaky `min_len` floor at its source, so a segment renders at
    the length its text implies instead of stopping after one speech token
    (#19692). The status line is logged once, which is what makes the patch
    verifiable in the measured run's log rather than assumed.
    """
    if "stop_floor_error" in _CV3_MODEL_CACHE:
        # The refusal is cached too. Without this the model is reloaded (~16 s)
        # for every segment only to fail identically -- measured: a failing
        # patch cost six reloads in a nine-segment probe, so a 269-segment run
        # would have burned most of an hour before reporting anything.
        raise NarratorCosyVoice3Unavailable(_CV3_MODEL_CACHE["stop_floor_error"])
    if "model" not in _CV3_MODEL_CACHE:
        model = _get_cv3_client().load_model()
        try:
            status = _patch_cv3_stop_token_floor(model)
        except NarratorCosyVoice3Unavailable as exc:
            _CV3_MODEL_CACHE["stop_floor_error"] = str(exc)
            raise
        _CV3_MODEL_CACHE["stop_floor"] = status
        logger.info("[CV3] stop-token floor patch: %s", status)
        _CV3_MODEL_CACHE["model"] = model
    return _CV3_MODEL_CACHE["model"]


def _chunk_narration(text: str, max_chars: int = _CV3_MAX_CHUNK_CHARS) -> list[str]:
    """Split narration into <=max_chars chunks at sentence boundaries.

    Spec = the chunker measured on the A0C bench (#17586): split after
    . ! ?, clause fallback (, ; :) for over-long sentences, greedy whole-unit
    grouping, never a cut mid-word. Identity is asserted — the chunks
    reassemble to the source — so chunking can never itself drop text: the
    omission class of #19692 lives in the model, not the chunker.
    """
    sentence_re = re.compile(r"(?<=[.!?])\s+")
    clause_re = re.compile(r"(?<=[,;:])\s+")
    text = text.strip()
    if not text:
        return []

    units: list[str] = []
    for sentence in (s.strip() for s in sentence_re.split(text) if s.strip()):
        if len(sentence) <= max_chars:
            units.append(sentence)
            continue
        clauses = [c.strip() for c in clause_re.split(sentence) if c.strip()]
        if any(len(c) > max_chars for c in clauses):
            raise ValueError(
                f"clause > {max_chars} chars; mid-word split forbidden: {sentence[:60]}"
            )
        units.extend(clauses)

    chunks: list[str] = []
    current = ""
    for unit in units:
        candidate = f"{current} {unit}".strip() if current else unit
        if len(candidate) <= max_chars:
            current = candidate
        else:
            if current:
                chunks.append(current)
            current = unit
    if current:
        chunks.append(current)

    def _norm_ws(s: str) -> str:
        return re.sub(r"\s+", " ", s).strip()

    assert _norm_ws(" ".join(chunks)) == _norm_ws(text), "chunking lost text"
    return chunks


def _cv3_min_expected_s(text: str) -> float:
    """Shortest audio that could plausibly hold `text` (#19692).

    A render below this floor is a degenerate CosyVoice3 output, not fast
    speech: see _CV3_MIN_CHARS_PER_SEC for the measurement (legitimate speech
    tops out at 38.9 chars/s, the slowest ASR-confirmed defect at 43.1) and for
    why this is a gross backstop rather than the fidelity organ.
    """
    return max(_CV3_MIN_ABS_S, len(text) / _CV3_MIN_CHARS_PER_SEC)


def _synthesize_narrator_cosyvoice3(
    seg: AnnotatedSegment,
    fishaudio_text: str,
    mp3_path: Path,
    seed: int,
    text_hash: str,
) -> TTSResult:
    """Synthesize a narrator segment via CosyVoice3, chunked by sentence.

    Organ-first: model loading and the zero-shot prompt constants come from
    the prosody_lab bakeoff client (clients.cosyvoice3, #17586); the
    per-chunk orchestration (seed, pause, concat) is pipeline logic and lives
    here. Chunking bounds each inference to one sentence group so p7's
    omission control can attribute a dropped passage to a chunk onset
    instead of losing it in the mean WER.
    """
    plain_text = _strip_brackets_for_qwen(fishaudio_text)
    if not plain_text:
        raise NarratorCosyVoice3Unavailable(
            f"seg {seg.seg_index}: empty text after stripping brackets"
        )
    chunks = _chunk_narration(plain_text)
    if not chunks:
        raise NarratorCosyVoice3Unavailable(
            f"seg {seg.seg_index}: chunker returned nothing"
        )

    # Imported here (not at module top) so hermetic tests need neither torch
    # nor the CosyVoice runtime — the empty-input guard above runs torch-free.
    import time

    cv3_client = _get_cv3_client()

    import torch


    _, _, asset_wav = cv3_client._bootstrap_paths()
    model = _load_cv3_model()
    prompt_text = cv3_client.PROMPT_TEXT_ZH + cv3_client.ENDOFPROMPT
    sr = int(model.sample_rate)

    # Attack guard (#19739): on by default -- see _attack_guard_enabled. The
    # ASR callable is resolved once per segment; the scratch dir holds the
    # candidate wavs the organ's clients transcribe (system temp, never the
    # repo, and it goes away with the segment).
    attack_asr = _resolve_attack_asr() if _attack_guard_enabled() else None
    tmp_ctx = (
        tempfile.TemporaryDirectory(prefix="v4_attack_guard_")
        if attack_asr is not None
        else contextlib.nullcontext(None)
    )

    t0 = time.time()
    wavs = []
    attempts = 0
    attack_checks = 0
    attack_rerolls = 0
    with tmp_ctx as attack_tmp:
        for i, chunk in enumerate(chunks):
            floor_s = _cv3_min_expected_s(chunk)
            wav = None
            last_dur = 0.0
            last_exc: Exception | None = None
            last_attack: dict | None = None
            for attempt in range(_CV3_RENDER_ATTEMPTS):
                attempts += 1
                # attempt 0 keeps the pre-guard seed, so a healthy chunk is
                # unchanged and only a degenerate one is perturbed. The same
                # formula answers a dropped attack (attack_guard.spaced_seed).
                chunk_seed = seed + i + attempt * _CV3_RETRY_SEED_STRIDE
                torch.manual_seed(chunk_seed)
                try:
                    gen = model.inference_zero_shot(
                        chunk, prompt_text, str(asset_wav), stream=False
                    )
                    parts = [j["tts_speech"] for j in gen]
                    candidate = (
                        torch.cat(parts, dim=-1) if len(parts) > 1 else parts[0]
                    )
                except Exception as exc:  # noqa: BLE001
                    # The crash and the silent 0.04 s are the same event: too few
                    # speech tokens. Here the mel was short enough to break the f0
                    # predictor's conv1d before anything was yielded, so it is the
                    # same re-roll that answers it.
                    last_exc, last_dur = exc, 0.0
                else:
                    last_dur = candidate.shape[-1] / sr
                    if last_dur >= floor_s:
                        if attack_asr is None:
                            wav = candidate
                            break
                        attack_checks += 1
                        verdict = _cv3_attack_verdict(
                            candidate, sr, chunk, i, chunk_seed,
                            attack_asr, attack_tmp,
                        )
                        if verdict["attack_dropped"]:
                            attack_rerolls += 1
                            last_attack = verdict
                            logger.warning(
                                "[CV3] seg %s chunk %d/%d attempt %d/%d: attack "
                                "dropped (%s, %d leading word(s) lost) - re-"
                                "rolling seed (#19739)",
                                seg.seg_index, i + 1, len(chunks), attempt + 1,
                                _CV3_RENDER_ATTEMPTS, verdict["reason"],
                                verdict["n_missing_leading"],
                            )
                            continue
                        wav = candidate
                        break
                logger.warning(
                    "[CV3] seg %s chunk %d/%d attempt %d/%d: degenerate render "
                    "(%.2fs for %d chars, floor %.2fs%s) - re-rolling seed",
                    seg.seg_index, i + 1, len(chunks), attempt + 1,
                    _CV3_RENDER_ATTEMPTS, last_dur, len(chunk), floor_s,
                    f", {type(last_exc).__name__}" if last_exc else "",
                )
            if wav is None:
                # Hard failure, never a silent short MP3: the run counts it in
                # Failed, which is honest, where a 0.10 s file is not.
                if last_attack is not None and last_dur >= floor_s:
                    raise NarratorCosyVoice3Unavailable(
                        f"seg {seg.seg_index}: chunk {i + 1}/{len(chunks)} "
                        f"attack still dropped after {_CV3_RENDER_ATTEMPTS} "
                        f"attempts (last verdict: {last_attack['reason']}, "
                        f"{last_attack['n_missing_leading']} leading word(s) "
                        f"lost): {chunk[:60]!r} (#19739)"
                    )
                raise NarratorCosyVoice3Unavailable(
                    f"seg {seg.seg_index}: chunk {i + 1}/{len(chunks)} still "
                    f"degenerate after {_CV3_RENDER_ATTEMPTS} attempts (last "
                    f"{last_dur:.2f}s for {len(chunk)} chars, floor "
                    f"{floor_s:.2f}s): {chunk[:60]!r}"
                ) from last_exc
            wavs.append(wav)
    elapsed = time.time() - t0
    if attack_asr is not None:
        logger.info(
            "[CV3] seg %s: attack guard checked %d render(s), re-rolled %d (#19739)",
            seg.seg_index, attack_checks, attack_rerolls,
        )

    pause = torch.zeros(1, int(_CV3_PAUSE_S * sr))
    parts_audio: list[torch.Tensor] = []
    for i, wav in enumerate(wavs):
        if i:
            parts_audio.append(pause)
        parts_audio.append(wav)
    full = torch.cat(parts_audio, dim=-1)

    import torchaudio

    wav_buf = io.BytesIO()
    torchaudio.save(wav_buf, full, sr, format="wav")
    wav_buf.seek(0)
    try:
        from pydub import AudioSegment

        audio = AudioSegment.from_file(wav_buf, format="wav")
        buf = io.BytesIO()
        audio.export(buf, format="mp3", bitrate="192k")
        mp3_bytes = buf.getvalue()
    except Exception as exc:  # pragma: no cover — pydub/ffmpeg missing
        raise NarratorCosyVoice3Unavailable(
            f"seg {seg.seg_index}: WAV->MP3 conversion failed: {exc}"
        ) from exc

    mp3_path.write_bytes(mp3_bytes)
    duration = audio_duration_mp3(mp3_bytes)
    rtf = elapsed / duration if duration > 0 else float("inf")
    logger.info(
        "[CV3] seg %s: %d chunks, %.1fs audio, RTF %.2f",
        seg.seg_index, len(chunks), duration, rtf,
    )

    return TTSResult(
        seg_index=seg.seg_index,
        speaker=seg.speaker,
        reference_id=_CV3_NARRATOR_REFERENCE_ID,
        mp3_path=str(mp3_path),
        duration_s=duration,
        seed=seed,
        engine="cosyvoice3",
        status="generated",
        attempts=attempts,
        text_hash=text_hash,
    )


def _load_cached_hashes() -> dict[int, str]:
    """Load text hashes from tts_results.json once (O(N) not O(N²))."""
    results_path = BASE_DIR / "outputs" / "tts_results.json"
    if not results_path.exists():
        return {}
    try:
        data = json.loads(results_path.read_text(encoding="utf-8"))
        return {r["seg_index"]: r.get("text_hash", "") for r in data}
    except (json.JSONDecodeError, KeyError):
        return {}


def _load_cached_reference_ids() -> dict[int, str]:
    """Load the engine/voice sentinel (reference_id) per cached segment.

    The narrator cache is engine-aware (#19692 phase 1): a text hash alone
    cannot tell which engine rendered the MP3, so flipping
    NARRATOR_COSYVOICE3_ROUTING would silently serve the previous engine's
    audio. The reference_id sentinel can.
    """
    results_path = BASE_DIR / "outputs" / "tts_results.json"
    if not results_path.exists():
        return {}
    try:
        data = json.loads(results_path.read_text(encoding="utf-8"))
        return {r["seg_index"]: r.get("reference_id", "") for r in data}
    except (json.JSONDecodeError, KeyError):
        return {}


def _synthesize_batch(
    segments: list[tuple[AnnotatedSegment, str]],
    cached_hashes: dict[int, str] | None = None,
    cached_refs: dict[int, str] | None = None,
) -> list[TTSResult]:
    """Process a batch of segments concurrently.

    Delegates cache checking to _synthesize_segment (which does text-hash
    invalidation). Only truly cached segments skip the thread pool.
    """
    if cached_hashes is None:
        cached_hashes = {}
    if cached_refs is None:
        cached_refs = {}
    results: dict[int, TTSResult] = {}

    # Quick first pass: check which are truly cached (hash matches)
    to_generate: list[tuple[int, AnnotatedSegment, str]] = []
    for seg, text in segments:
        reference_id = _resolve_voice(seg)
        seed = 42 + seg.seg_index
        mp3_path = TTS_DIR / f"seg_{seg.seg_index:04d}_{seg.speaker}.mp3"
        # #19694: the expected hash carries the Fish-path engine, so the quick
        # pass cannot serve an MP3 rendered by the other engine as cached.
        current_hash = _fishaudio_cache_hash(_fishaudio_route(seg), text)

        cache_ok = (
            mp3_path.exists() and cached_hashes.get(seg.seg_index) == current_hash
        )
        if cache_ok and seg.speaker == "narrateur":
            # Engine-aware narrator cache (#19692): the MP3 is reusable only
            # if the engine that produced it is the selected one — a stale
            # MP3 from the previous engine must not shadow the reroute
            # (same contract as the segment-level dispatch, #15002).
            engine = _selected_narrator_engine()
            expected_ref = (
                _NARRATOR_ENGINE_REFERENCE_IDS.get(engine)
                if engine
                else _resolve_voice(seg)
            )
            if cached_refs.get(seg.seg_index) != expected_ref:
                cache_ok = False

        if cache_ok:
            size = mp3_path.stat().st_size
            duration = audio_duration_mp3(mp3_path.read_bytes()) if size > 0 else 0.0
            results[seg.seg_index] = TTSResult(
                seg_index=seg.seg_index,
                speaker=seg.speaker,
                reference_id=reference_id,
                mp3_path=str(mp3_path),
                duration_s=duration,
                seed=seed,
                engine=_segment_engine(seg),
                status="cached",
                attempts=0,
                text_hash=current_hash,
            )
            continue
        to_generate.append((seg.seg_index, seg, text))

    if not to_generate:
        return [results[seg.seg_index] for seg, _ in segments]

    # Check thermal before batch
    thermal_wait()

    # Generate uncached segments concurrently
    def _gen(item: tuple[int, AnnotatedSegment, str]) -> TTSResult:
        _, seg, text = item
        return _synthesize_segment(seg, text)

    seg_by_idx = {idx: seg for idx, seg, _ in to_generate}
    with ThreadPoolExecutor(max_workers=_MAX_WORKERS) as pool:
        futures = {pool.submit(_gen, item): item[0] for item in to_generate}
        segs_by_idx = {item[0]: item[1] for item in to_generate}
        for future in as_completed(futures):
            seg_idx = futures[future]
            try:
                results[seg_idx] = future.result()
            except (
                NarratorQwenUnavailable,
                NarratorCustomVoiceUnavailable,
                NarratorZonos3Unavailable,
            ):
                # Hard failure by contract (acceptance #6 of #15002, cf the
                # class docstring): the narrator routing exists to SURFACE the
                # Qwen regression #1028. Recording a missing narrator segment
                # as a survivable status="failed" beside FishAudio transients
                # IS the silent degradation the typed exception was created to
                # prevent -- and run()'s final guard would not catch it, since
                # that guard only fires when NOTHING at all was generated.
                # Propagate: the pass aborts instead of shipping an audiobook
                # with narrator segments missing.
                # NarratorCustomVoiceUnavailable joins the list: the
                # CustomVoice route raises its own typed error, and the
                # generic handler below would otherwise absorb it.
                # NarratorZonos3Unavailable joins the list for the same
                # reason (#25835): the ZONOS3 route raises its own typed
                # error, and the generic handler below would otherwise
                # absorb it and ship a segment as a survivable failure.
                raise
            except Exception as exc:
                # Surface the cause FIRST: a failure record that itself
                # crashes on schema validation (speaker="" against a
                # Literal) masks the original exception and kills the whole
                # run — measured while routing the narrator to CosyVoice3
                # (#19692), where the first synthesis failure took the
                # pipeline down without a usable traceback.
                logger.error(
                    "seg %s synthesis failed: %s", seg_idx, exc, exc_info=True
                )
                print(f"  [P5] seg {seg_idx} FAILED: {type(exc).__name__}: {exc}")
                try:
                    failed_engine = _segment_engine(seg_by_idx[seg_idx])
                except ValueError:
                    # Two narrator flags: the dispatch raised that same error,
                    # the one logged above. No engine was selected.
                    failed_engine = ""
                results[seg_idx] = TTSResult(
                    seg_index=seg_idx,
                    speaker=seg_by_idx[seg_idx].speaker,
                    reference_id="",
                    mp3_path="",
                    duration_s=0.0,
                    seed=0,
                    engine=failed_engine,
                    status="failed",
                    attempts=0,
                    text_hash="",
                )

    return [results[seg.seg_index] for seg, _ in segments]


def run(force: bool = False) -> Path:
    """Run P5 — TTS generation with concurrent batching.

    Returns path to tts_results.json.
    """
    results_path = BASE_DIR / "outputs" / "tts_results.json"
    annotated_path = BASE_DIR / "outputs" / "annotated_v4.json"

    if not annotated_path.exists():
        raise FileNotFoundError(
            f"annotated_v4.json not found: {annotated_path}\n"
            "Run P4 (annotation) first."
        )

    if results_path.exists() and not force:
        print(f"[P5] Cached: {results_path}")
        return results_path

    print(f"[P5] Running TTS generation (batch_size={_BATCH_SIZE}, workers={_MAX_WORKERS})...")

    batch = AnnotatedBatch.model_validate_json(
        annotated_path.read_text(encoding="utf-8")
    )
    print(f"  Loaded {len(batch.segments)} annotated segments")

    # F5: Pre-translate dramatic prompts to short English instructions.
    # Cached in outputs/dramatic_translations.json — only calls LLM once.
    global _dramatic_translations
    _dramatic_translations = _translate_prompts_batch(batch.segments)
    translated_count = len(_dramatic_translations)
    print(f"  Dramatic translations: {translated_count}/{len(batch.segments)}")

    results: list[TTSResult] = []
    generated = 0
    cached = 0
    failed = 0

    # Preload cached hashes once (O(N) instead of O(N²))
    cached_hashes = _load_cached_hashes()
    cached_refs = _load_cached_reference_ids()
    print(f"  Cache: {len(cached_hashes)} entries preloaded")

    # Process in batches for progress reporting
    total = len(batch.segments)
    for batch_start in range(0, total, _BATCH_SIZE):
        batch_end = min(batch_start + _BATCH_SIZE, total)
        batch_segs = [
            (batch.segments[i], _compose_tts_text(batch.segments[i]))
            for i in range(batch_start, batch_end)
        ]

        batch_results = _synthesize_batch(batch_segs, cached_hashes, cached_refs)
        results.extend(batch_results)

        for r in batch_results:
            if r.status == "cached":
                cached += 1
            elif r.status == "generated":
                generated += 1
            else:
                failed += 1

        if generated > 0 and generated % 50 < _BATCH_SIZE:
            print(f"  [P5] Progress: {batch_end}/{total} "
                  f"(gen={generated}, cached={cached}, fail={failed})")

        # Persist after each batch: a transient (known FishAudio timeout,
        # see _MAX_WORKERS) must cost at most one batch, never the whole
        # run -- a relaunch resumes from these per-segment text hashes.
        results_path.write_text(
            json.dumps([r.model_dump() for r in results], indent=2,
                       ensure_ascii=False),
            encoding="utf-8",
        )

    results_path.write_text(
        json.dumps([r.model_dump() for r in results], indent=2, ensure_ascii=False),
        encoding="utf-8",
    )

    total_duration = sum(r.duration_s for r in results if r.duration_s > 0)
    print(f"[P5] Done: {results_path}")
    print(f"  Generated: {generated}, Cached: {cached}, Failed: {failed}")
    print(f"  Total duration: {total_duration:.1f}s ({total_duration/60:.1f}min)")
    # #19694: which engine rendered how many segments. A pre-field manifest
    # (relaunch on an older tts_results.json through the cache) reads "".
    engines: dict[str, int] = {}
    for r in results:
        engines[r.engine] = engines.get(r.engine, 0) + 1
    print(
        "  Engines: "
        + ", ".join(f"{engine}={count}" for engine, count in sorted(engines.items()))
    )

    if generated == 0 and cached == 0 and failed > 0:
        raise RuntimeError(
            f"P5 : {failed}/{total} segments en echec, 0 generes — service TTS "
            "probablement down pendant la passe (cf. 'FishAudio TTS error' dans les "
            "logs). tts_results.json est conserve pour inspection ; relancer la "
            "passe apres restauration du service (supprimer tts_results.json)."
        )

    return results_path


if __name__ == "__main__":
    load_dotenv(Path(__file__).resolve().parent.parent.parent.parent / ".env")
    run(force="--force" in " ".join(__import__("sys").argv))
