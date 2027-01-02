"""Fit local J-lens par taille (sous-grain (c) #8236).

Reproduit la construction du lens publie 9B (neuronpedia/jacobian-lens,
Salesforce-wikitext n=458, min_chars 600) sur Qwen3-1.7B-Base,
Qwen3.5-2B-Base et Qwen3.5-9B-Base, aux profondeurs de calibration SAE
(frac 0.25/0.5) :

  1.7B (28 couches) : source_layers [7, 14]
  2B   (24 couches) : source_layers [6, 12]
  9B   (32 couches) : source_layers [8, 16]

target = logits finaux (defaut). Le checkpoint de fit est resumable
(checkpoint_path + resume=True) ; le lens final est sauvegarde via
JacobianLens.save HORS du depot (convention #8236 : les lens fits ne sont
jamais commites, seules les traces .npz le sont), puis RELU et audite : fp16
quand ce cast preserve la finitude de chaque entree, float32 sinon, et jamais
de FIT_OK sur un fichier qui contient un infini ou un NaN (cf.
``check_jlens_fit_finite.py``, issue 6 amont). Dossier : variable
``JLENS_FITS_DIR``, sinon ``C:/dev/jlens_fits`` sous Windows, sinon
``~/jlens_fits`` (cf. ``jlens_dirs.py``).

Usage :
  python fit_jlens_local.py --model Qwen/Qwen3-1.7B-Base --tag qwen3-1-7b
  python fit_jlens_local.py --model Qwen/Qwen3-1.7B-Base --tag test --n-prompts 3 --fresh
"""

import argparse
import hashlib
import json
import logging
import sys
import time
from collections.abc import Callable, Mapping
from pathlib import Path

import torch
from check_jlens_fit_finite import LensNotFiniteError, audit_jacobians
from jlens_dirs import jlens_fits_dir

MODELS = {
    "Qwen/Qwen3-1.7B-Base": [7, 14],  # 28 couches : frac 0.25 / 0.5
    "Qwen/Qwen3.5-2B-Base": [6, 12],  # 24 couches : frac 0.25 / 0.5
    "Qwen/Qwen3.5-9B-Base": [8, 16],  # 32 couches : frac 0.25 / 0.5
}
FITS_DIR = jlens_fits_dir()


def storage_plan(jacobians: Mapping[int, torch.Tensor]) -> tuple[torch.dtype, dict]:
    """Choisit le dtype d'enregistrement en jouant le cast en fp16.

    ``JacobianLens.save`` caste par ``J.to(dtype)`` : une valeur finie dont la
    magnitude depasse 65 504 devient ``inf`` (issue 6 amont). Le cast est donc
    joue ici, couche par couche, et ses pertes sont comptees : ``float16``
    quand il preserve la finitude de chaque entree, ``float32`` sinon.
    """
    n_non_finite = n_overflow = 0
    for jacobian in jacobians.values():
        finite = torch.isfinite(jacobian)
        n_non_finite += int((~finite).sum())
        n_overflow += int((finite & ~torch.isfinite(jacobian.to(torch.float16))).sum())
    dtype = torch.float32 if n_overflow else torch.float16
    return dtype, {"n_non_finite": n_non_finite, "n_fp16_overflow": n_overflow}


def save_lens_checked(
    lens, out: Path, reload_lens: Callable[[str], object]
) -> dict:
    """Enregistre la lentille, puis relit le fichier et l'audite.

    Deux refus, sans ecriture d'un verdict de reussite : un ajustement qui
    contient deja des entrees non finies n'est pas enregistre (le checkpoint
    d'ajustement reste disponible pour le diagnostic) ; un fichier relu qui en
    contient leve la meme erreur. ``reload_lens`` est le chargeur reel du
    paquet ``jlens``, passe par l'appelant.
    """
    dtype, plan = storage_plan(lens.jacobians)
    if plan["n_non_finite"]:
        raise LensNotFiniteError(
            f"{plan['n_non_finite']} entrees non finies dans l'ajustement : "
            "la lentille n'est pas enregistree."
        )
    lens.save(str(out), dtype=dtype)
    audit = audit_jacobians(reload_lens(str(out)).jacobians)
    if not audit["finite"]:
        raise LensNotFiniteError(
            f"le fichier enregistre contient {audit['n_non_finite']} entrees "
            f"non finies : {out}"
        )
    return {
        "lens_dtype": str(dtype),
        "fp16_overflow_entries": plan["n_fp16_overflow"],
        "lens_entries": audit["n_entries"],
        "lens_non_finite": audit["n_non_finite"],
        "lens_max_abs_finite": audit["max_abs_finite"],
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True, choices=sorted(MODELS))
    ap.add_argument("--tag", required=True, help="suffixe du fichier de sortie")
    ap.add_argument("--n-prompts", type=int, default=458)
    ap.add_argument("--min-chars", type=int, default=600)
    ap.add_argument("--dim-batch", type=int, default=8)
    ap.add_argument("--max-seq-len", type=int, default=128)
    ap.add_argument(
        "--fresh", action="store_true", help="ignorer un checkpoint existant"
    )
    args = ap.parse_args()

    # Progression per-prompt du fitter jlens (sinon WARNING seul = silence
    # pendant des heures sur un fit 9B ~15 h).
    logging.basicConfig(level=logging.INFO, format="%(levelname)s %(message)s")

    import jlens
    from jlens.examples import load_wikitext_prompts

    t0 = time.time()
    device = torch.device("cuda")
    print(f"[device] {torch.cuda.get_device_name(0)}", flush=True)

    from transformers import AutoModelForCausalLM, AutoTokenizer

    tok = AutoTokenizer.from_pretrained(args.model)
    hf_model = AutoModelForCausalLM.from_pretrained(
        args.model, dtype=torch.bfloat16, device_map=device
    )
    print(
        f"[load] {args.model} bf16 {time.time() - t0:.1f}s "
        f"({torch.cuda.memory_allocated() / 2**30:.2f} GiB)",
        flush=True,
    )

    model = jlens.from_hf(hf_model, tok)
    source_layers = MODELS[args.model]
    print(f"[wrap] jlens.from_hf OK, source_layers={source_layers}", flush=True)

    prompts = load_wikitext_prompts(args.n_prompts, min_chars=args.min_chars)
    print(
        f"[prompts] {len(prompts)} WikiText-103 >= {args.min_chars} chars", flush=True
    )

    FITS_DIR.mkdir(parents=True, exist_ok=True)
    ckpt = FITS_DIR / f"{args.tag}_fit_ckpt.pt"
    out = FITS_DIR / f"{args.tag}_jacobian_lens.pt"

    t1 = time.time()
    lens = jlens.fit(
        model,
        prompts,
        source_layers=source_layers,
        dim_batch=args.dim_batch,
        max_seq_len=args.max_seq_len,
        checkpoint_path=str(ckpt),
        resume=not args.fresh,
    )
    try:
        audit = save_lens_checked(lens, out, jlens.JacobianLens.load)
    except LensNotFiniteError as exc:
        sys.exit(f"ERREUR: {exc}")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    from jlens.fitting import SKIP_FIRST_N_POSITIONS

    stats = {
        "model": args.model,
        "source_layers": source_layers,
        "n_prompts": len(prompts),
        "min_chars": args.min_chars,
        "dim_batch": args.dim_batch,
        "max_seq_len": args.max_seq_len,
        "skip_first": SKIP_FIRST_N_POSITIONS,
        "d_model": lens.d_model,
        "lens_sha256": digest,
        "fit_seconds": round(time.time() - t1, 1),
        "vram_peak_gib": round(torch.cuda.max_memory_allocated() / 2**30, 2),
        "vram_total_gib": round(
            torch.cuda.get_device_properties(0).total_memory / 2**30, 2
        ),
        "lens_path": str(out),
        "lens_dtype": audit["lens_dtype"],
        "fp16_overflow_entries": audit["fp16_overflow_entries"],
        "lens_entries": audit["lens_entries"],
        "lens_non_finite": audit["lens_non_finite"],
        "lens_max_abs_finite": audit["lens_max_abs_finite"],
    }
    (FITS_DIR / f"{args.tag}_fit_stats.json").write_text(json.dumps(stats, indent=2))
    print(
        f"[fit] {stats['fit_seconds']}s, pic VRAM "
        f"{stats['vram_peak_gib']}/{stats['vram_total_gib']} GiB",
        flush=True,
    )
    print(f"[lens] {out} ({out.stat().st_size / 2**20:.1f} MiB)", flush=True)
    print(
        f"[lens] enregistre en {audit['lens_dtype']} : {audit['lens_entries']} "
        f"entrees, {audit['lens_non_finite']} non finie(s), "
        f"{audit['fp16_overflow_entries']} debordaient en fp16",
        flush=True,
    )
    print(f"[lens] {lens!r}", flush=True)
    print("FIT_OK", flush=True)


if __name__ == "__main__":
    main()
