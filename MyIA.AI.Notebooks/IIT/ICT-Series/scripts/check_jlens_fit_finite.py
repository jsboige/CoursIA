"""Audit de finitude d'une J-lens enregistrée (#35663, issue 6 amont).

``JacobianLens.save()`` enregistre les jacobiennes en ``torch.float16`` par
défaut et les caste par ``J.to(dtype)`` sans contrôle : toute valeur finie de
magnitude supérieure à 65 504 devient ``inf``, et un produit matriciel en aval
(transport, puis désincrustation) rend ``NaN``. ``fit_jlens_local.py`` passait
par ce chemin.

Le fichier enregistré est un dictionnaire simple, relu par
``torch.load(..., weights_only=True)`` ; aucune classe ``jlens`` n'y figure :

    {"J": {couche: J_l [d_model, d_model]}, "n_prompts": int,
     "source_layers": list[int], "d_model": int}

L'audit le lit par le même appel : ``torch`` suffit, sans GPU ni paquet
``jlens``.

Pour chaque couche, il compte les ``inf`` et les ``NaN``, relève la plus
grande magnitude finie, et compte les valeurs finies qui deviendraient non
finies si on castait le fichier en fp16 (utile pour un fichier enregistré en
bf16 ou en float32). Une couche saine ne masque jamais une couche cassée : le
verdict porte sur l'ensemble des entrées.

Usage ::
    python check_jlens_fit_finite.py qwen3-1-7b_jacobian_lens.pt
    python check_jlens_fit_finite.py --json lentille.pt

Code de sortie : ``0`` si chaque fichier est entièrement fini, ``1`` dès
qu'une entrée est infinie ou ``NaN``, ``2`` si un fichier ne peut pas être lu
(l'audit est alors incomplet, quel que soit le verdict des autres).
"""

from __future__ import annotations

import argparse
import hashlib
import json
from collections.abc import Mapping
from pathlib import Path

import torch

#: Plus grande magnitude finie représentable en ``torch.float16``.
FLOAT16_MAX = 65504.0


class LensFileError(ValueError):
    """Le fichier n'est pas une lentille enregistrée par ``JacobianLens.save``."""


class LensNotFiniteError(RuntimeError):
    """Une lentille contient des entrées infinies ou ``NaN``."""


def audit_tensor(jacobian: torch.Tensor) -> dict:
    """Bilan de finitude d'une jacobienne ``J_l``.

    Les comptes se font en ``float64`` : ``inf`` et ``NaN`` y survivent tels
    quels, et la conversion depuis fp16, bf16 ou float32 est exacte pour les
    valeurs finies. ``max_abs_finite`` vaut ``None`` quand aucune valeur n'est
    finie. ``n_fp16_overflow`` est mesuré par le cast réel en fp16, pas par un
    seuil imité : c'est le compte des entrées finies devenues non finies.
    """
    tensor = torch.as_tensor(jacobian).detach()
    if not tensor.is_floating_point():
        raise ValueError(f"jacobienne attendue en flottants, reçue en {tensor.dtype}")
    values = tensor.to(torch.float64)
    finite = torch.isfinite(values)
    magnitude = values.abs()
    n_entries = values.numel()
    n_non_finite = n_entries - int(finite.sum())
    if n_non_finite == n_entries:
        max_abs_finite = None
        n_overflow = n_tight = 0
    else:
        max_abs_finite = float(magnitude[finite].max())
        n_overflow = int((finite & ~torch.isfinite(tensor.to(torch.float16))).sum())
        n_tight = int(((magnitude >= FLOAT16_MAX / 2) & finite).sum())
    return {
        "shape": list(tensor.shape),
        "dtype": str(tensor.dtype),
        "n_entries": n_entries,
        "n_inf": int(torch.isinf(values).sum()),
        "n_nan": int(torch.isnan(values).sum()),
        "n_non_finite": n_non_finite,
        "max_abs_finite": max_abs_finite,
        "n_fp16_overflow": n_overflow,
        "n_fp16_tight": n_tight,
    }


def audit_jacobians(jacobians: Mapping[int, torch.Tensor]) -> dict:
    """Bilan de finitude d'un ensemble de jacobiennes ``{couche: J_l}``.

    ``layers`` est indexé par la couche sous forme de texte, pour que le
    bilan se sérialise en JSON sans perdre ni réordonner les clés.
    """
    if not jacobians:
        raise ValueError("aucune jacobienne à auditer")
    layers = {int(layer): audit_tensor(j) for layer, j in sorted(jacobians.items())}
    rows = list(layers.values())
    maxima = [row["max_abs_finite"] for row in rows if row["max_abs_finite"] is not None]
    n_non_finite = sum(row["n_non_finite"] for row in rows)
    return {
        "finite": n_non_finite == 0,
        "n_layers": len(layers),
        "n_entries": sum(row["n_entries"] for row in rows),
        "n_inf": sum(row["n_inf"] for row in rows),
        "n_nan": sum(row["n_nan"] for row in rows),
        "n_non_finite": n_non_finite,
        "dtypes": sorted({row["dtype"] for row in rows}),
        "max_abs_finite": max(maxima) if maxima else None,
        "n_fp16_overflow": sum(row["n_fp16_overflow"] for row in rows),
        "n_fp16_tight": sum(row["n_fp16_tight"] for row in rows),
        "layers": {str(layer): row for layer, row in layers.items()},
    }


def sha256_file(path: Path) -> str:
    """Empreinte du fichier lu, pour rattacher le verdict à l'artefact exact."""
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def load_lens_file(path: str | Path) -> dict:
    """Lit le fichier comme ``JacobianLens.load`` : même appel ``torch.load``.

    Un checkpoint d'ajustement (sortie de ``jlens.fit``) n'a pas la clé ``J`` :
    il est refusé, comme l'amont le fait.
    """
    try:
        checkpoint = torch.load(str(path), map_location="cpu", weights_only=True)
    except Exception as exc:
        raise LensFileError(
            f"{path} : fichier illisible ({type(exc).__name__}: {exc})"
        ) from exc
    if not isinstance(checkpoint, dict) or "J" not in checkpoint:
        read = sorted(checkpoint) if isinstance(checkpoint, dict) else type(checkpoint).__name__
        raise LensFileError(f"{path} n'est pas un fichier de lentille (lu : {read})")
    if not isinstance(checkpoint["J"], dict) or not checkpoint["J"]:
        raise LensFileError(f'{path} : la clé "J" ne porte pas de jacobiennes')
    return checkpoint


def audit_lens_file(path: str | Path) -> dict:
    """Bilan de finitude d'un fichier de lentille, avec son identité."""
    path = Path(path)
    checkpoint = load_lens_file(path)
    report = audit_jacobians(checkpoint["J"])
    report.update(
        {
            "file": str(path),
            "sha256": sha256_file(path),
            "size_bytes": path.stat().st_size,
            "n_prompts": checkpoint.get("n_prompts"),
            "source_layers": checkpoint.get("source_layers"),
            "d_model": checkpoint.get("d_model"),
        }
    )
    return report


def format_report(report: dict, *, all_layers: bool = False) -> str:
    """Bilan lisible : identité du fichier, totaux, couches en alerte, verdict."""
    if report["max_abs_finite"] is None:
        largest = "aucune valeur finie"
    else:
        largest = f"{report['max_abs_finite']:.6g}"
    lines = [
        f"lentille : {report['file']}",
        f"  sha256 {report['sha256'][:16]} | {report['size_bytes'] / 2**20:.1f} MiB"
        f" | n_prompts {report['n_prompts']} | couches {report['source_layers']}"
        f" | d_model {report['d_model']}",
        f"  dtype enregistré : {', '.join(report['dtypes'])}",
        f"  entrées {report['n_entries']} | infinies {report['n_inf']}"
        f" | NaN {report['n_nan']} | plus grande magnitude finie : {largest}",
    ]
    for layer, row in report["layers"].items():
        if not all_layers and not (
            row["n_non_finite"] or row["n_fp16_overflow"] or row["n_fp16_tight"]
        ):
            continue
        own = row["max_abs_finite"]
        lines.append(
            f"  couche {layer} : {row['n_entries']} entrées"
            f" | infinies {row['n_inf']} | NaN {row['n_nan']}"
            f" | plus grande magnitude finie : "
            f"{'aucune valeur finie' if own is None else format(own, '.6g')}"
            f" | débordent si cast en fp16 : {row['n_fp16_overflow']}"
        )
    if report["finite"]:
        lines.append("  VERDICT : FINI (aucune entrée infinie ni NaN)")
    else:
        lines.append(
            f"  VERDICT : NON FINI ({report['n_non_finite']} entrées non finies"
            f" sur {report['n_entries']})"
        )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("lens", nargs="+", help="fichier .pt d'une lentille enregistrée")
    parser.add_argument("--json", action="store_true", help="bilan machine au lieu du texte")
    parser.add_argument(
        "--all-layers", action="store_true", help="une ligne par couche, même saine"
    )
    args = parser.parse_args(argv)
    reports: list[dict] = []
    unreadable: list[dict] = []
    for name in args.lens:
        try:
            reports.append(audit_lens_file(name))
        except (LensFileError, ValueError) as exc:
            unreadable.append({"file": str(name), "error": str(exc)})
    if args.json:
        print(
            json.dumps(
                {
                    "all_finite": bool(reports) and all(r["finite"] for r in reports),
                    "files": reports,
                    "unreadable": unreadable,
                },
                ensure_ascii=False,
                indent=2,
            )
        )
    else:
        for report in reports:
            print(format_report(report, all_layers=args.all_layers))
        for item in unreadable:
            print(f"lentille : {item['file']}\n  ILLISIBLE : {item['error']}")
    if unreadable:
        return 2
    return 0 if all(r["finite"] for r in reports) else 1


if __name__ == "__main__":
    raise SystemExit(main())
