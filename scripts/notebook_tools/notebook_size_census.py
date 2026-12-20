"""Measure notebook source size at a Git ref without checking out the tree."""
from __future__ import annotations

import argparse
import json
import math
import re
import subprocess
import sys
from pathlib import PurePosixPath
from typing import Any

DEFAULT_ROOT = "MyIA.AI.Notebooks/"
#: Vendored third-party trees that live under the notebooks root: they are
#: course material, not notebooks authored by this repository.
VENDORED_TREES = (
    "MyIA.AI.Notebooks/QuantConnect/partner-course-quant-trading/",
)
#: The default perimeter is the notebooks root alone. Paths outside it are
#: opt-in, one by one, through --include-path.
DEFAULT_EXTRA_PATHS: tuple[str, ...] = ()
EXCLUSION_RULES = (
    "Notebook twins ending -CSharp, -Rust, or _en",
    "QuantConnect/{projects,research,ML-Training-Pipeline,kelly_lean}",
    "QuantConnect/partner-course-quant-trading (vendored course tree)",
    "Template directories and canonical Template/Notebook-Template/Workbook-Template names, bare or series-prefixed (Series-NN-), with optional Python/CSharp/Rust suffixes, gateway, _probes, archives, and _output.ipynb",
    "All other repository paths are excluded unless listed by --include-path.",
    "Behemoth, large, and small criteria are independent and may overlap.",
    "A notebook belongs to at most one primary class, by priority behemoth > large > small.",
    "Small means source load <= median / small ratio OR cells <= small cells; --small-cells -1 disables the cell criterion.",
)


def included(path: str, root: str, extra_paths: tuple[str, ...]) -> bool:
    normalized = path.replace("\\", "/")
    if any(normalized.startswith(tree) for tree in VENDORED_TREES):
        return False
    if normalized.startswith(root):
        parts = PurePosixPath(normalized).parts
        lowered = tuple(part.lower() for part in parts)
        if any(part in {"template", "gateway", "_probes", "_archive", "archives"} for part in lowered):
            return False
        if normalized.endswith("_output.ipynb"):
            return False
        stem = PurePosixPath(normalized).stem
        # Canon #31806 : les gabarits portes par une serie portent son nom
        # (`SemanticKernel-90-Notebook-Template-Python`). Le prefixe optionnel
        # est borne a `Serie-NN[a]?-` : un titre de cours finissant par le mot
        # Template (ex. `How-To-Use-A-Template`, test L92) reste INCLUS.
        if re.fullmatch(r"(?:[A-Za-z][A-Za-z0-9]*-\d{1,3}[a-z]?-)?"
                        r"(?:Template|Notebook-Template|Workbook-Template)"
                        r"(?:-(?:Python|CSharp|Rust))?",
                        stem, flags=re.IGNORECASE):
            return False
        if (len(parts) > 2 and tuple(part.lower() for part in parts[:2])
                == ("myia.ai.notebooks", "quantconnect") and any(
                    part.lower() in {"projects", "research", "ml-training-pipeline", "kelly_lean"}
                    for part in parts[2:]
                )):
            return False
        if stem.endswith(("-CSharp", "-Rust", "_en")):
            return False
        return True
    return any(normalized.startswith(prefix) if prefix.endswith("/") else normalized == prefix
               for prefix in extra_paths)


def git_bytes(args: list[str], *, input_bytes: bytes | None = None,
              cwd: str | None = None) -> bytes:
    result = subprocess.run(["git", "-c", "core.quotePath=false", *args], input=input_bytes, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, check=False, cwd=cwd)
    if result.returncode:
        raise RuntimeError(result.stderr.decode("utf-8", "replace").strip())
    return result.stdout


def source(cell: dict[str, Any]) -> str:
    value = cell.get("source", "")
    return "".join(value) if isinstance(value, list) else str(value)


def read_notebooks(ref: str, root: str, repository: str = ".",
                   extra_paths: tuple[str, ...] = DEFAULT_EXTRA_PATHS) -> list[dict[str, Any]]:
    tree = git_bytes(["ls-tree", "-r", "-z", ref], cwd=repository).split(b"\0")
    blobs: list[tuple[str, str]] = []
    for record in tree:
        if not record:
            continue
        metadata, raw_path = record.split(b"\t", 1)
        mode, kind, oid = metadata.decode("ascii").split()
        path = raw_path.decode("utf-8", "surrogateescape")
        if kind == "blob" and path.endswith(".ipynb") and included(path, root, extra_paths):
            blobs.append((oid, path))

    if not blobs:
        return []
    payload = b"".join(oid.encode("ascii") + b"\n" for oid, _ in blobs)
    stream = subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=repository)
    output, errors = stream.communicate(payload)
    if stream.returncode:
        raise RuntimeError(errors.decode("utf-8", "replace").strip())

    rows: list[dict[str, Any]] = []
    cursor = 0
    for oid, path in blobs:
        end_header = output.find(b"\n", cursor)
        if end_header < 0:
            raise RuntimeError(f"Incomplete cat-file header for {oid}")
        header = output[cursor:end_header].split()
        if len(header) != 3 or header[1] != b"blob":
            raise RuntimeError(f"Unexpected cat-file response for {oid}")
        size = int(header[2])
        start = end_header + 1
        end = start + size
        if end >= len(output) or output[end:end + 1] != b"\n":
            raise RuntimeError(f"Incomplete cat-file blob for {path}")
        cursor = end + 1
        try:
            notebook = json.loads(output[start:end])
        except (json.JSONDecodeError, UnicodeDecodeError) as exc:
            raise RuntimeError(f"Invalid notebook JSON at {path}: {exc}") from exc
        cells = notebook.get("cells", [])
        markdown = [source(cell) for cell in cells if cell.get("cell_type") == "markdown"]
        code = [source(cell) for cell in cells if cell.get("cell_type") == "code"]
        md_words = sum(len(re.findall(r"\w+", text, flags=re.UNICODE)) for text in markdown)
        code_lines = sum(sum(bool(line.strip()) for line in text.splitlines()) for text in code)
        h2 = sum(len(re.findall(r"(?m)^## ", text)) for text in markdown)
        rows.append({
            "path": path,
            "cells": len(cells),
            "markdown_cells": len(markdown),
            "code_cells": len(code),
            "markdown_words": md_words,
            "code_lines": code_lines,
            "h2_titles": h2,
            "source_load": md_words + 8 * code_lines,
            "blob_bytes": size,
        })
    return rows


def percentile(values: list[int], fraction: float) -> int:
    """Return the nearest-rank percentile used by the census."""
    ordered = sorted(values)
    return ordered[max(0, math.ceil(fraction * len(ordered)) - 1)]


def is_behemoth(row: dict[str, Any], median: int, giant_ratio: float,
                giant_cells: int) -> bool:
    return row["source_load"] >= giant_ratio * median or row["cells"] >= giant_cells


def is_large(row: dict[str, Any], p95: int, large_cells: int) -> bool:
    return row["source_load"] >= p95 or row["cells"] >= large_cells


def is_small(row: dict[str, Any], median: int, small_ratio: float,
              small_cells: int) -> bool:
    """Small means low source load or few cells.

    A negative cell threshold disables that branch and preserves historical
    charge-only behavior; zero remains an inclusive cell-count threshold.
    """
    return (is_small_by_load(row, median, small_ratio)
            or is_small_by_cells(row, small_cells))


def is_small_by_load(row: dict[str, Any], median: int, small_ratio: float) -> bool:
    return row["source_load"] <= median / small_ratio


def is_small_by_cells(row: dict[str, Any], small_cells: int) -> bool:
    return small_cells >= 0 and row["cells"] <= small_cells


def census(ref: str, root: str, verdict_path: str | None,
           giant_ratio: float, giant_cells: int, large_percentile: float,
           large_cells: int, small_ratio: float, small_cells: int,
           repository: str = ".", extra_paths: tuple[str, ...] = DEFAULT_EXTRA_PATHS) -> dict[str, Any]:
    rows = read_notebooks(ref, root, repository, extra_paths)
    loads = [row["source_load"] for row in rows]
    median = int(statistics_median(loads)) if loads else 0
    p95 = percentile(loads, large_percentile) if loads else 0
    verdicts = load_verdicts(ref, verdict_path, repository) if verdict_path else {}
    for row in rows:
        row["classes"] = classify(row, median, p95, giant_ratio, giant_cells,
                                   large_cells, small_ratio, small_cells)
        row["verdict"] = verdicts.get(row["path"])
    summary = {}
    for label in ("behemoth", "large", "small"):
        matching = [row for row in rows if row["classes"][label]]
        summary[label] = {"count": len(matching), "without_verdict": sum(not row["verdict"] for row in matching)}

    # Une seule classe par carnet, par priorite behemoth > large > small :
    # c'est cette repartition que l'Epic compte, un carnet ne peut pas
    # etre a la fois un behemoth et un carnet trop petit.
    for row in rows:
        classes = row["classes"]
        if classes["behemoth"]:
            row["primary_class"] = "behemoth"
        elif classes["large"]:
            row["primary_class"] = "large"
        elif classes["small"]:
            row["primary_class"] = "small"
        else:
            row["primary_class"] = None
    primary = {}
    for label in ("behemoth", "large", "small"):
        matching = [row for row in rows if row["primary_class"] == label]
        primary[label] = {"count": len(matching), "without_verdict": sum(not row["verdict"] for row in matching)}
    by_cells = [row for row in rows if row["classes"]["small_by_cells"]]
    return {
        "ref": ref,
        "root": root,
        "extra_paths": list(extra_paths),
        "notebook_count": len(rows),
        "median_source_load": median,
        "p95_source_load": p95,
        "thresholds": {
            "behemoth_ratio": giant_ratio, "behemoth_cells": giant_cells,
            "large_percentile": large_percentile, "large_cells": large_cells,
            "small_ratio": small_ratio, "small_cells": small_cells,
        },
        "class_rule": "Independent threshold criteria; a notebook may belong to multiple classes.",
        "primary_class_rule": "For clients requiring one label: behemoth > large > small.",
        "exclusions": list(EXCLUSION_RULES),
        "verdict_file": verdict_path,
        "classes": summary,
        "classes_primary": primary,
        "small_by_cells": {
            "count": len(by_cells),
            "without_verdict": sum(not row["verdict"] for row in by_cells),
            "paths": [row["path"] for row in by_cells],
        },
        "small_by_load": {
            "count": sum(row["classes"]["small_by_load"] for row in rows),
            "without_verdict": sum(not row["verdict"] for row in rows
                                    if row["classes"]["small_by_load"]),
            "paths": [row["path"] for row in rows if row["classes"]["small_by_load"]],
        },
        "notebooks": rows,
    }


def statistics_median(values: list[int]) -> float:
    """Return the median; an even population averages its two central values.

    The caller truncates the result to an integer (see `census`), so an even
    population keeps the floor of that average. The truncation is a deliberate,
    documented rule: the thresholds are compared against integer loads, and a
    half-unit shift is immaterial next to the 3x / 1/3x ratios. The rule is
    stable for a given population: the same set of loads always yields the
    same median, whatever the parity of the set.
    """
    ordered = sorted(values)
    middle = len(ordered) // 2
    if len(ordered) % 2:
        return float(ordered[middle])
    return (ordered[middle - 1] + ordered[middle]) / 2


def classify(row: dict[str, Any], median: int, p95: int, giant_ratio: float,
             giant_cells: int, large_cells: int, small_ratio: float,
             small_cells: int) -> dict[str, bool]:
    """Return each independently met class criterion; classes can overlap."""
    small_by_load = is_small_by_load(row, median, small_ratio)
    small_by_cells = is_small_by_cells(row, small_cells)
    return {
        "behemoth": is_behemoth(row, median, giant_ratio, giant_cells),
        "large": is_large(row, p95, large_cells),
        "small": is_small(row, median, small_ratio, small_cells),
        "small_by_load": small_by_load,
        "small_by_cells": small_by_cells,
    }


def ref_has_path(ref: str, path: str, repository: str = ".") -> bool:
    """Return True when `path` is present in the tree of `ref`.

    The probe reads the tree instead of git's error wording: a missing path
    yields an empty listing whatever the wording of the git version in use.
    """
    listing = git_bytes(["ls-tree", "-r", ref, "--", path], cwd=repository)
    return bool(listing.strip())


def load_verdicts(ref: str, path: str | None, repository: str = ".") -> dict[str, str]:
    if not path:
        return {}
    if not ref_has_path(ref, path, repository):
        return {}
    raw = git_bytes(["show", f"{ref}:{path}"], cwd=repository).decode("utf-8")
    try:
        import yaml
    except ImportError as exc:
        raise RuntimeError("PyYAML is required to read notebook_size_verdicts.yaml") from exc
    data = yaml.safe_load(raw) or {}
    entries = data.get("verdicts", data) if isinstance(data, dict) else {}
    result: dict[str, str] = {}
    for notebook_path, value in entries.items():
        if not isinstance(value, dict):
            continue
        accepted = [f"{key}: {value[key]}" for key in ("garde", "decoupe", "fusion", "etoffe") if value.get(key)]
        if accepted:
            result[str(notebook_path)] = "; ".join(accepted)
    return result


def dashboard_line(report: dict[str, Any]) -> str:
    classes = report["classes_primary"]
    return (
        f"taille : béhémoths {classes['behemoth']['count']} "
        f"(sans verdict {classes['behemoth']['without_verdict']}) · "
        f"gros {classes['large']['count']} "
        f"(sans verdict {classes['large']['without_verdict']}) · "
        f"trop petits {classes['small']['count']} "
        f"(sans verdict {classes['small']['without_verdict']}) · "
        f"médiane {report['median_source_load']} · "
        f"p95 {report['p95_source_load']} · "
        f"carnets {report['notebook_count']}"
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", default="origin/main")
    parser.add_argument("--root", default=DEFAULT_ROOT)
    parser.add_argument("--repository", default=".", help="Git repository containing the ref")
    parser.add_argument("--include-path", action="append", default=None,
                        help="Extra repository-relative path (directory prefix or exact file), repeatable")
    parser.add_argument("--json", action="store_true", help="Print the full JSON report")
    parser.add_argument("--dashboard-line", action="store_true")
    parser.add_argument("--verdicts", default="scripts/notebook_tools/notebook_size_verdicts.yaml")
    parser.add_argument("--behemoth-ratio", type=float, default=3.0)
    parser.add_argument("--behemoth-cells", type=int, default=100)
    parser.add_argument("--large-percentile", type=float, default=0.95)
    parser.add_argument("--large-cells", type=int, default=75)
    parser.add_argument("--small-ratio", type=float, default=3.0)
    parser.add_argument("--small-cells", type=int, default=12)
    args = parser.parse_args(argv)
    if not 0 < args.large_percentile <= 1 or args.behemoth_ratio <= 0 or args.small_ratio <= 0:
        parser.error("ratio parameters and percentile must be positive; percentile must be <= 1")
    extra_paths = tuple(args.include_path) if args.include_path is not None else DEFAULT_EXTRA_PATHS
    try:
        report = census(args.ref, args.root, args.verdicts, args.behemoth_ratio,
                        args.behemoth_cells, args.large_percentile, args.large_cells,
                        args.small_ratio, args.small_cells, args.repository, extra_paths)
    except (RuntimeError, OSError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1
    if args.dashboard_line:
        print(dashboard_line(report))
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    if not args.dashboard_line and not args.json:
        print(dashboard_line(report))
        print(f"Carnets dans le périmètre : {report['notebook_count']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
