"""Registre GPU-free de l'axe J-lens de la collection Qwen-Scope (#8236).

Jumeau de :mod:`ict.sae_scales` pour le second axe de calibration. Le
registre des sept backbones n'est pas dupliqué ici : il est **importé** de
:mod:`ict.sae_scales`, qui en reste la source unique de vérité. Ce module
apporte ce qui manquait au regard multi-échelle :

* la couverture de l'axe J-lens, mesurée à profondeur relative appariée,
  et non plus décrite en prose ;
* la **disponibilité jointe** des deux axes sur le *même* checkpoint, qui est
  le substrat du tête-à-tête fidélité × prédiction ;
* la **variante de checkpoint** : une J-lens ajustée sur `Qwen/Qwen3-8B`
  n'est pas le tête-à-tête du SAE de `Qwen/Qwen3-8B-Base` ;
* l'**asymétrie de provenance** : les traces d'ajustement local ne portent
  ni empreinte de l'artefact ni référence publiée.

Différence de schéma avec les traces de fidélité SAE : une trace J-lens ne
porte pas de clé `meta` JSON, mais des tableaux de caractères `int16`
(`meta_model`, `meta_provenance`, `meta_lens_sha256`) et des tableaux `int64`
(`meta_layers`, `meta_n_fit`, `meta_n_eval`, ...). Les clés
`meta_lens_sha256` et `meta_provenance` n'existent que sur les traces
produites après leur introduction par `scripts/extract_jlens_fidelity.py` :
leur absence signifie « ajustée localement, sans empreinte de l'artefact »,
et jamais « checksum perdu par hasard ». De même, une trace sans
`meta_quantization` a été lue en bf16 ; les lectures NF4 vivent à part, sous
`traces/nf4/` (:mod:`ict.nf4_calibration`).

Numpy uniquement : aucun téléchargement de modèle, aucun import torch. Les
backbones absents restent explicitement GPU-gated ; leur absence n'est jamais
transformée en résultat simulé.
"""

from __future__ import annotations

from pathlib import Path

import numpy as np

from .sae_scales import QWEN_SCOPE_SCALES, coverage_report as sae_coverage_report
from .sae_traces import resolve_capture_layer

__all__ = [
    "calibration_axes_report",
    "format_axes_report",
    "jlens_coverage_report",
    "scan_jlens_traces",
]


#: Ordre canonique des trois métriques d'une trace J-lens (producteur :
#: ``scripts/extract_jlens_fidelity.py``).
METRIC_NAMES = ("overlap10", "rel_l2", "kl")

_REQUIRED_KEYS = ("meta_model", "meta_layers")


def _decode_text(values: np.ndarray) -> str:
    """Décode un tableau de codes de caractères `int16` en chaîne."""
    return "".join(chr(int(code)) for code in np.asarray(values).ravel())


def _checkpoint_key(model: str) -> str:
    """Clé de rapprochement des checkpoints, suffixe ``-Base`` neutralisé.

    ``Qwen/Qwen3-8B-Base`` et ``Qwen/Qwen3-8B`` désignent la même famille de
    modèle mais **pas le même checkpoint** : les résultats proximité d'une
    sonde ajustée sur l'un ne valent pas pour l'autre. Cette clé sert
    uniquement à détecter la proximité ; la coïncidence exacte est vérifiée à
    part.
    """
    org, _, name = model.rpartition("/")
    if name.endswith("-Base"):
        name = name[: -len("-Base")]
    return f"{org}/{name}"


def scan_jlens_traces(traces_dir: str | Path) -> list[dict]:
    """Lit les métadonnées des traces J-lens sans déduire leur identité du nom.

    Seuls les fichiers ``calib_jlens_*.npz`` appartiennent à ce protocole.
    L'identité du modèle vient de ``meta_model`` : les slugs de fichier
    (``qwen3-1-7b``, ``qwen3-5-9b``...) ne disent pas si la sonde a été
    ajustée sur le checkpoint ``-Base`` ou sur sa variante.
    """
    traces = []
    for path in sorted(Path(traces_dir).glob("calib_jlens_*.npz")):
        with np.load(path, allow_pickle=False) as data:
            missing = [key for key in _REQUIRED_KEYS if key not in data.files]
            if missing:
                raise ValueError(
                    f"{path.name} : métadonnées absentes, manque {sorted(missing)}"
                )
            model = _decode_text(data["meta_model"])
            layers = sorted(
                int(layer) for layer in np.asarray(data["meta_layers"]).ravel()
            )
            lens_sha256 = (
                _decode_text(data["meta_lens_sha256"])
                if "meta_lens_sha256" in data.files
                else None
            )
            provenance = (
                _decode_text(data["meta_provenance"])
                if "meta_provenance" in data.files
                else None
            )
            quantization = (
                _decode_text(data["meta_quantization"])
                if "meta_quantization" in data.files
                else "bf16"
            )
            n_fit = (
                int(np.asarray(data["meta_n_fit"]).ravel()[0])
                if "meta_n_fit" in data.files
                else None
            )
            max_seq_len = (
                int(np.asarray(data["meta_max_seq_len"]).ravel()[0])
                if "meta_max_seq_len" in data.files
                else None
            )
            skip_first = (
                int(np.asarray(data["meta_skip_first"]).ravel()[0])
                if "meta_skip_first" in data.files
                else None
            )
            n_eval = (
                np.asarray(data["meta_n_eval"]).astype(int).tolist()
                if "meta_n_eval" in data.files
                else None
            )
            vectors: dict[str, np.ndarray] = {}
            for key in data.files:
                if "__" not in key:
                    continue
                vector = np.asarray(data[key]).astype(np.float64)
                if vector.shape != (len(METRIC_NAMES),):
                    raise ValueError(
                        f"{path.name}/{key} : jeu de métriques inattendu {vector.shape}"
                    )
                vectors[key] = vector
        published = bool(provenance) and not provenance.startswith("local_fit:")
        traces.append(
            {
                "file": path.name,
                "model": model,
                "layers": layers,
                "vectors": vectors,
                "quantization": quantization,
                "lens_sha256": lens_sha256,
                "provenance": provenance,
                "provenance_kind": "publiée" if published else "ajustement local",
                "n_fit": n_fit,
                "max_seq_len": max_seq_len,
                "skip_first": skip_first,
                "n_eval": n_eval,
            }
        )
    return traces


def jlens_coverage_report(
    traces_dir: str | Path | None = None,
    *,
    layer_frac: float = 0.5,
) -> dict:
    """Compare les traces J-lens committées aux sept backbones appariés.

    Trois statuts sont distingués : ``collectée`` (la sonde porte bien le
    checkpoint du registre), ``variante de checkpoint`` (la sonde est proche
    mais ajustée sur l'autre variante du checkpoint) et ``GPU-gated``.
    """
    if traces_dir is None:
        traces_dir = Path(__file__).resolve().parent.parent / "traces"
    traces = scan_jlens_traces(traces_dir)
    by_key: dict[str, list[dict]] = {}
    for trace in traces:
        by_key.setdefault(_checkpoint_key(trace["model"]), []).append(trace)

    rows = []
    for scale in QWEN_SCOPE_SCALES:
        expected = resolve_capture_layer(scale["n_layers"], layer_frac=layer_frac)
        key = _checkpoint_key(scale["model"])
        exact: list[str] = []
        variants: list[str] = []
        extra_depths: list[dict] = []
        incompatible: list[str] = []
        provenance_kinds: list[str] = []
        matched_layers: set[int] = set()
        lens_sha256 = None
        n_fit = None
        for trace in by_key.get(key, []):
            out_of_range = [
                layer for layer in trace["layers"] if not 0 <= layer < scale["n_layers"]
            ]
            if out_of_range:
                incompatible.append(trace["file"])
                continue
            same_checkpoint = trace["model"] == scale["model"]
            if expected["layer"] in trace["layers"]:
                (exact if same_checkpoint else variants).append(trace["file"])
                provenance_kinds.append(trace["provenance_kind"])
                matched_layers.update(trace["layers"])
                if trace["lens_sha256"]:
                    lens_sha256 = trace["lens_sha256"]
                if trace["n_fit"] is not None:
                    n_fit = trace["n_fit"]
            else:
                extra_depths.append({"file": trace["file"], "layers": trace["layers"]})
        matched = exact + variants
        if not matched:
            status = "GPU-gated"
        elif exact:
            status = "collectée"
        else:
            status = "variante de checkpoint"
        rows.append(
            {
                "model": scale["model"],
                "generation": scale["generation"],
                "architecture": scale["architecture"],
                "n_layers": scale["n_layers"],
                "target_layer": expected["layer"],
                "target_layer_frac": expected["layer_frac"],
                "collected": bool(matched),
                "exact_checkpoint": bool(exact),
                "status": status,
                "matched_traces": matched,
                "variant_traces": variants,
                "other_depths": sorted(matched_layers - {expected["layer"]}),
                "extra_depths": extra_depths,
                "incompatible_traces": incompatible,
                "provenance": (
                    "publiée" if "publiée" in provenance_kinds else "ajustement local"
                ) if matched else None,
                "lens_sha256": lens_sha256,
                "n_fit": n_fit,
            }
        )

    generation_counts = {}
    for generation in ("Qwen3", "Qwen3.5"):
        generation_rows = [row for row in rows if row["generation"] == generation]
        generation_counts[generation] = {
            "collected": sum(row["collected"] for row in generation_rows),
            "strict": sum(row["exact_checkpoint"] for row in generation_rows),
            "total": len(generation_rows),
        }
    known_keys = {_checkpoint_key(scale["model"]) for scale in QWEN_SCOPE_SCALES}
    unknown = [
        trace["file"]
        for trace in traces
        if _checkpoint_key(trace["model"]) not in known_keys
    ]
    return {
        "layer_frac_requested": layer_frac,
        "n_collected": sum(row["collected"] for row in rows),
        "n_strict": sum(row["exact_checkpoint"] for row in rows),
        "n_total": len(rows),
        "generation_counts": generation_counts,
        "rows": rows,
        "unknown_traces": unknown,
    }


def calibration_axes_report(
    traces_dir: str | Path | None = None,
    *,
    layer_frac: float = 0.5,
) -> dict:
    """Croise les deux axes de calibration et nomme la disponibilité jointe.

    Un backbone n'est comparable que si les **deux** axes sont disponibles sur
    le **même** checkpoint : c'est la colonne `tête-à-tête`. Un axe seul
    (`axe SAE seul`, `axe J-lens seul`) signale une échelle que l'étude
    courante ne peut pas croiser.
    """
    if traces_dir is None:
        traces_dir = Path(__file__).resolve().parent.parent / "traces"
    sae = sae_coverage_report(traces_dir, layer_frac=layer_frac)
    jlens = jlens_coverage_report(traces_dir, layer_frac=layer_frac)

    rows = []
    for sae_row, jlens_row in zip(sae["rows"], jlens["rows"]):
        both = sae_row["collected"] and jlens_row["collected"]
        strict = both and jlens_row["exact_checkpoint"]
        if strict:
            joint = "deux axes"
        elif both:
            joint = "deux axes, checkpoints distincts"
        elif sae_row["collected"]:
            joint = "axe SAE seul"
        elif jlens_row["collected"]:
            joint = "axe J-lens seul"
        else:
            joint = "aucun axe"
        rows.append(
            {
                "model": sae_row["model"],
                "generation": sae_row["generation"],
                "n_layers": sae_row["n_layers"],
                "target_layer": sae_row["target_layer"],
                "target_layer_frac": sae_row["target_layer_frac"],
                "sae_collected": sae_row["collected"],
                "sae_status": sae_row["status"],
                "sae_traces": sae_row["matched_traces"],
                "jlens_collected": jlens_row["collected"],
                "jlens_exact_checkpoint": jlens_row["exact_checkpoint"],
                "jlens_status": jlens_row["status"],
                "jlens_traces": jlens_row["matched_traces"],
                "jlens_variant_traces": jlens_row["variant_traces"],
                "jlens_provenance": jlens_row["provenance"],
                "joint": joint,
                "joint_strict": strict,
            }
        )

    counts = {
        "sae": sum(row["sae_collected"] for row in rows),
        "jlens": sum(row["jlens_collected"] for row in rows),
        "jlens_strict": sum(row["jlens_exact_checkpoint"] for row in rows),
        "joint": sum(row["sae_collected"] and row["jlens_collected"] for row in rows),
        "joint_strict": sum(row["joint_strict"] for row in rows),
        "total": len(rows),
    }
    return {
        "layer_frac_requested": layer_frac,
        "rows": rows,
        "counts": counts,
        "sae_report": sae,
        "jlens_report": jlens,
    }


def format_axes_report(report: dict) -> str:
    """Formate le tableau joint des deux axes pour le carnet de calibration."""
    lines = [
        "modèle                         SAE         J-lens                        deux axes",
        "---------------------------------------------------------------------",
    ]
    for row in report["rows"]:
        model = row["model"].split("/", 1)[-1]
        sae = row["sae_status"]
        jlens = row["jlens_status"]
        lines.append(f"{model:30s} {sae:11s} {jlens:29s} {row['joint']}")
        for filename in row["jlens_variant_traces"]:
            lines.append(f"  variante de checkpoint : {filename}")
        if row["jlens_provenance"] == "ajustement local":
            lines.append("  sonde ajustée localement (ni empreinte ni référence publiée)")
    counts = report["counts"]
    lines.append("---------------------------------------------------------------------")
    lines.append(
        "Axe SAE : {sae}/{total}   Axe J-lens : {jlens}/{total} "
        "(dont {jlens_strict} sur le checkpoint exact)".format(**counts)
    )
    lines.append(
        "Deux axes (toutes variantes) : {joint}/{total}   "
        "Tête-à-tête strict (même checkpoint) : {joint_strict}/{total}".format(**counts)
    )
    lines.append(
        "Les absences GPU-gated ne sont ni exécutées ni simulées dans ce notebook CPU."
    )
    return "\n".join(lines)
