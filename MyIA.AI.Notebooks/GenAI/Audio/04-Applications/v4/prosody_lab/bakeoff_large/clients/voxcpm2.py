"""Client VoxCPM2 pour Phase A0 #17586 bakeoff_large.

Modèle : openbmb/VoxCPM2 (Apache-2.0, FR natif, clonage de voix par wav de
référence — même voix que les autres clients du bakeoff, pour que la
comparaison porte sur la prosodie et pas sur le timbre).

Installation (env propre, règle F) :
    py -3.12 -m venv _runtime/venv-voxcpm2
    _runtime/venv-voxcpm2/Scripts/python.exe -m pip install --upgrade pip
    _runtime/venv-voxcpm2/Scripts/python.exe -m pip install torch==2.11.0 torchaudio==2.11.0 --index-url https://download.pytorch.org/whl/cu126
    _runtime/venv-voxcpm2/Scripts/python.exe -m pip install voxcpm soundfile
    # jambe WER du banc (mesurée le 2026-12-13) :
    _runtime/venv-voxcpm2/Scripts/python.exe -m pip install faster-whisper "av==14.2.0"
    # av 19 retire le kwarg `metadata_errors` que faster-whisper 1.2.1 passe a av.open :
    # sans ce pin, la mesure WER echoue en `TypeError` (verifie en source).

Les poids du modèle (4,96 Go) sont téléchargés par huggingface_hub dans le
cache HF_HOME (D:\\hf-cache\\huggingface sur po-2023).

Voix de référence : asset `zero_shot_prompt.wav` du repo CosyVoice (voix zh),
même convention que les clients cosyvoice3 et zonos — le timbre est donc
identique d'un client à l'autre, la capacité sous test est le clonage
cross-lingual zh -> FR. Le texte de la référence est celui du repo CosyVoice
(`example.py` : « 希望你以后能够做的比我还好呦。 »).

Interface uniforme (cf. __init__.py) :
    load_model(device, dtype) -> model
    synth(text, out_wav, model, language='French', **kw) -> dict

    - language : VoxCPM2 est multilingue, la langue n'est pas un paramètre de
      génération ; l'argument n'est ici qu'un contrôle de la fiche de banc
      (le texte de la source est en français).
    - speaker/instruct : non applicables à VoxCPM2 (le timbre vient du wav de
      référence) — ignorés.

CLI :
    python clients/voxcpm2.py --text "..." --out <wav> [--language French] [--device cuda]
"""
from __future__ import annotations

import argparse
import inspect
import json
import time
from pathlib import Path

import torch


DEFAULT_MODEL_ID = "openbmb/VoxCPM2"
DEFAULT_LANGUAGE = "French"

# Réglages par défaut du dépôt officiel (README VoxCPM2).
CFG_VALUE = 2.0
INFERENCE_TIMESTEPS = 10

# VoxCPM2 n'expose pas de graine sur ce chemin de generation
# (`VoxCPM._generate` : text, prompt_wav_path, prompt_text, reference_wav_path,
# cfg_value, inference_timesteps, min_len, max_len, normalize, denoise, ...) :
# la reproductibilite vient du wav archive et du JSON de mesure, pas d'une
# graine rejouee.

# Texte de la voix de référence (asset CosyVoice `zero_shot_prompt.wav`).
REFERENCE_TEXT = "希望你以后能够做的比我还好呦。"

# Fréquence d'échantillonnage de repli : la valeur réelle est relue sur le
# fichier écrit (soundfile.info) — celle-ci ne sert que si le modèle ne
# publie pas son `sample_rate`.
SR_FALLBACK = 24000


def _reference_wav() -> Path:
    """Asset de référence (voix zh) : runtime CosyVoice local, sinon le
    worktree voisin. Identique entre clients du bakeoff."""
    here = Path(__file__).resolve()
    for _ in range(10):
        if (here / "_runtime").exists():
            break
        here = here.parent
    candidates = [
        here / "_runtime" / "CosyVoice" / "asset" / "zero_shot_prompt.wav",
        here.parent / "CoursIA-17586-cosyvoice3" / "_runtime" / "CosyVoice" / "asset" / "zero_shot_prompt.wav",
        here.parent.parent / "CoursIA-17586-cosyvoice3" / "_runtime" / "CosyVoice" / "asset" / "zero_shot_prompt.wav",
    ]
    for c in candidates:
        if c.exists():
            return c
    return candidates[0]


def get_supported_languages() -> list[str]:
    """VoxCPM2 est multilingue : la fiche de banc ne declares que le francais."""
    return ["French"]


def load_model(model_id: str = DEFAULT_MODEL_ID, device: str = "cuda", dtype: str = "bf16"):
    """Charge VoxCPM2 avec mesure du pic VRAM.

    Le paramètre `dtype` du banc est non applicable : le chargeur de VoxCPM2
    décide de la précision du backbone (bf16 sur GPU) — accepté ici seulement
    pour l'interface uniforme.
    """
    from voxcpm import VoxCPM

    print(f"  [VoxCPM2] Loading {model_id} on {device}...")
    if torch.cuda.is_available():
        torch.cuda.reset_peak_memory_stats()
    t0 = time.time()
    # `device` n'est pas un argument de `from_pretrained` dans toutes les
    # versions : on ne le passe que s'il est accepté.
    params = inspect.signature(VoxCPM.from_pretrained).parameters
    kwargs = {"load_denoiser": False}
    if "device" in params:
        kwargs["device"] = device
    model = VoxCPM.from_pretrained(model_id, **kwargs)
    dt = time.time() - t0
    vram_peak_gb = torch.cuda.max_memory_allocated() / 1024**3 if torch.cuda.is_available() else 0.0
    print(f"  [VoxCPM2] Loaded in {dt:.1f}s, VRAM peak {vram_peak_gb:.2f} GB")
    return model


def _model_sample_rate(model) -> int:
    """Fréquence d'échantillonnage du modèle.

    Le wrapper `VoxCPM` expose le modèle sous `tts_model` ; c'est lui qui
    porte `sample_rate` (`out_sample_rate` de l'auto-encodeur audio).
    """
    for candidate in (model, getattr(model, "tts_model", None)):
        if candidate is None:
            continue
        for attr in ("sample_rate", "sampling_rate"):
            value = getattr(candidate, attr, None)
            if isinstance(value, (int, float)) and value > 0:
                return int(value)
    return SR_FALLBACK


def synth(
    text: str,
    out_wav: str,
    model,
    language: str = DEFAULT_LANGUAGE,
    speaker: str | None = None,  # non applicable VoxCPM2 (clonage par référence)
    instruct: str | None = None,  # non applicable VoxCPM2
    **kwargs,
) -> dict:
    """Synthèse text->wav par clonage zero-shot de la voix de référence."""
    import soundfile as sf

    ref_path = _reference_wav()
    if not ref_path.exists():
        raise FileNotFoundError(
            f"Voix de référence absente : {ref_path} — asset CosyVoice "
            "(https://raw.githubusercontent.com/FunAudioLLM/CosyVoice/main/asset/zero_shot_prompt.wav) "
            "à poser à cet emplacement."
        )

    # Signature reelle de `VoxCPM._generate` (voxcpm 2.0.3, lu dans le venv) :
    # text, prompt_wav_path, prompt_text, reference_wav_path, cfg_value,
    # inference_timesteps, min_len, max_len, normalize, denoise, ... — la
    # generation rend un tableau numpy, l'ecriture du wav est faite ici.
    gen_kwargs = {
        "text": text,
        "prompt_wav_path": str(ref_path),
        "prompt_text": REFERENCE_TEXT,
        "cfg_value": CFG_VALUE,
        "inference_timesteps": INFERENCE_TIMESTEPS,
        "normalize": True,
    }

    if torch.cuda.is_available():
        torch.cuda.reset_peak_memory_stats()
    t0 = time.time()
    wav = model.generate(**gen_kwargs)
    dt = time.time() - t0

    data = wav
    if hasattr(data, "detach"):
        data = data.detach().cpu().numpy()
    data = data.squeeze()
    sf.write(out_wav, data, _model_sample_rate(model))

    info = sf.info(out_wav)
    duration_s = float(info.frames / info.samplerate) if info.samplerate else 0.0
    rtf = dt / duration_s if duration_s > 0 else float("inf")
    vram_peak_gb = torch.cuda.max_memory_allocated() / 1024**3 if torch.cuda.is_available() else 0.0
    return {
        "model": DEFAULT_MODEL_ID,
        "language": language,
        "language_code": None,  # VoxCPM2 : multilingue, pas de code de langue
        "reference_wav": str(ref_path),
        "reference_text": REFERENCE_TEXT,
        "out_wav": str(out_wav),
        "sample_rate": int(info.samplerate),
        "duration_s": duration_s,
        "wallclock_s": float(dt),
        "rtf": float(rtf),
        "vram_peak_gb": float(vram_peak_gb),
        "n_samples": int(info.frames),
        "cfg_value": CFG_VALUE,
        "inference_timesteps": INFERENCE_TIMESTEPS,
    }


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--text", required=True, help="Texte à synthétiser")
    p.add_argument("--out", required=True, help="Chemin .wav de sortie")
    p.add_argument("--language", default=DEFAULT_LANGUAGE, choices=get_supported_languages())
    p.add_argument("--model-id", default=DEFAULT_MODEL_ID)
    p.add_argument("--device", default="cuda" if torch.cuda.is_available() else "cpu")
    p.add_argument("--dtype", default="bf16", choices=["bf16", "fp16", "fp32"])
    args = p.parse_args()

    model = load_model(args.model_id, device=args.device, dtype=args.dtype)
    result = synth(text=args.text, out_wav=args.out, model=model, language=args.language)
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
