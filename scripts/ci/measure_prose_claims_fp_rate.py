#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Mesure reproductible du taux de faux positifs des detecteurs prose/sortie (#24289).

L'organe rejoue la mesure brute des deux detecteurs sur un echantillon stratifie
de carnets a sorties committes :

- ``scripts/check_markdown_claims_output.py --json`` pour les affirmations
  quantitatives de la prose markdown (findings et derived_claims) ;
- ``scripts/check_stale_claims.py --json`` pour les affirmations obsoletes des
  cellules d'interpretation.

La classification humaine (FP1, FP2, FP3, FP-autre, VP, indetermine) vit dans
l'artefact de resultat ; cet organe ne rejoue que la mesure brute et compare
celle-ci a l'artefact avec ``--compare``. Un crash de detecteur est consigne
dans ``detector_errors`` et ne compte jamais comme finding.

Exemples :
    python scripts/ci/measure_prose_claims_fp_rate.py --help
    python scripts/ci/measure_prose_claims_fp_rate.py --out resultat_mesure.json
    python scripts/ci/measure_prose_claims_fp_rate.py \\
        --compare scripts/results/prose_claims_fp_rate_2026-12-22.json
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Any

DEFAULT_SAMPLE = "scripts/results/prose_claims_fp_rate_sample_2026-12-22.json"
MARKDOWN_SCRIPT = "scripts/check_markdown_claims_output.py"
STALE_SCRIPT = "scripts/check_stale_claims.py"
SCHEMA = 1
KIND = "prose_claims_fp_rate_measurement"


def _repo_root_default() -> Path:
    """Racine du depot : parents[2] depuis scripts/ci/<script>.py."""
    return Path(__file__).resolve().parents[2]


def _load_json(path: Path) -> Any:
    with path.open("r", encoding="utf-8") as handle:
        return json.load(handle)


def _write_json(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(data, ensure_ascii=False, indent=1) + "\n"
    path.write_text(text, encoding="utf-8")


def _load_sample(sample_path: Path, repo_root: Path) -> dict[str, Any]:
    """Charge et valide la liste d'echantillon (chemins relatifs, series)."""
    sample = _load_json(sample_path)
    notebooks = sample.get("notebooks")
    if not isinstance(notebooks, list) or not notebooks:
        raise ValueError(f"echantillon invalide (notebooks absents ou vides) : {sample_path}")
    paths: list[str] = []
    families: dict[str, int] = {}
    seen: set[str] = set()
    for entry in notebooks:
        if not isinstance(entry, dict):
            raise ValueError("entree d'echantillon non objet")
        rel = entry.get("path")
        series = entry.get("series")
        if not isinstance(rel, str) or not rel or not isinstance(series, str) or not series:
            raise ValueError(f"entree d'echantillon incomplete : {entry!r}")
        rel_posix = rel.replace("\\", "/")
        if rel_posix.startswith("/") or ":" in rel_posix or ".." in rel_posix.split("/"):
            raise ValueError(f"chemin d'echantillon non relatif : {rel!r}")
        if rel_posix in seen:
            raise ValueError(f"chemin duplicate dans l'echantillon : {rel_posix}")
        if not (repo_root / rel_posix).is_file():
            raise FileNotFoundError(f"carnet introuvable : {rel_posix}")
        seen.add(rel_posix)
        paths.append(rel_posix)
        families[series] = families.get(series, 0) + 1
    return {
        "date": sample.get("date"),
        "base_commit": sample.get("base_commit"),
        "paths": paths,
        "families": families,
        "notebooks": notebooks,
    }


def _detector_env() -> dict[str, str]:
    env = dict(os.environ)
    env.setdefault("PYTHONIOENCODING", "utf-8")
    env.setdefault("PYTHONUTF8", "1")
    return env


def _run_detector(script: str, paths: list[str], repo_root: Path, timeout: int) -> tuple[int | None, str, str, str | None]:
    """Execute un detecteur en lot et rend (code, stdout, stderr, erreur)."""
    cmd = [sys.executable, str(repo_root / script), "--json", *paths]
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
            env=_detector_env(),
        )
        return proc.returncode, proc.stdout, proc.stderr, None
    except subprocess.TimeoutExpired:
        return None, "", "", f"timeout apres {timeout}s"
    except OSError as exc:
        return None, "", "", f"erreur d'execution : {exc}"


def _parse_json_output(stdout: str) -> Any:
    text = stdout.strip()
    if not text:
        raise ValueError("sortie vide")
    return json.loads(text)


def _parse_markdown_output(data: Any) -> list[dict[str, Any]]:
    """Normalise la sortie JSON du detecteur markdown en liste de resultats."""
    if isinstance(data, list):
        return [item for item in data if isinstance(item, dict)]
    # Certaines versions peuvent envelopper sous une cle "results".
    if isinstance(data, dict) and isinstance(data.get("results"), list):
        return [item for item in data["results"] if isinstance(item, dict)]
    raise ValueError("format JSON markdown inattendu")


def _parse_stale_output(data: Any) -> dict[str, Any]:
    if not isinstance(data, dict) or not isinstance(data.get("findings"), list):
        raise ValueError("format JSON stale inattendu")
    return data


def _run_markdown(paths: list[str], repo_root: Path, timeout: int) -> dict[str, Any]:
    """Execute le detecteur markdown ; isole les carnets en cas d'echec global."""
    rc, out, err, run_error = _run_detector(MARKDOWN_SCRIPT, paths, repo_root, timeout)
    results: list[dict[str, Any]] = []
    failures: list[dict[str, str]] = []
    if run_error is None:
        try:
            results = _parse_markdown_output(_parse_json_output(out))
        except (ValueError, json.JSONDecodeError) as exc:
            failures.append({"path": "*", "error": f"sortie non parsable : {exc}"})
    else:
        failures.append({"path": "*", "error": run_error})
    if not results and failures:
        # Repli par carnet pour isoler un crash sur un seul fichier.
        for rel in paths:
            rc2, out2, err2, err2msg = _run_detector(MARKDOWN_SCRIPT, [rel], repo_root, timeout)
            if err2msg is not None:
                failures.append({"path": rel, "error": err2msg})
                continue
            try:
                parsed = _parse_markdown_output(_parse_json_output(out2))
                results.extend(parsed)
            except (ValueError, json.JSONDecodeError) as exc:
                failures.append({"path": rel, "error": f"sortie non parsable : {exc} (rc={rc2})"})
    errors = sum(1 for item in results if item.get("verdict") == "ERROR")
    findings_count = sum(len(item.get("findings", []) or []) for item in results)
    derived_count = sum(len(item.get("derived_claims", []) or []) for item in results)
    relational_count = sum(len(item.get("relational_claims", []) or []) for item in results)
    return {
        "script": MARKDOWN_SCRIPT,
        "returncode": rc,
        "results": results,
        "failures": failures,
        "errors_count": errors + len(failures),
        "findings_count": findings_count,
        "derived_claims_count": derived_count,
        "relational_claims_count": relational_count,
        "stderr_tail": err[-500:] if err else "",
    }


def _run_stale(paths: list[str], repo_root: Path, timeout: int) -> dict[str, Any]:
    """Execute le detecteur stale ; isole les carnets en cas d'echec global."""
    rc, out, err, run_error = _run_detector(STALE_SCRIPT, paths, repo_root, timeout)
    result: dict[str, Any] = {"anomaly_count": 0, "findings": []}
    failures: list[dict[str, str]] = []
    format_error: str | None = None
    if run_error is None:
        try:
            result = _parse_stale_output(_parse_json_output(out))
        except (ValueError, json.JSONDecodeError) as exc:
            format_error = f"sortie non parsable : {exc}"
    else:
        format_error = run_error
    if format_error is not None:
        failures.append({"path": "*", "error": format_error})
        # Repli par carnet : agrege les findings des carnets valides.
        merged: list[dict[str, Any]] = []
        for rel in paths:
            rc2, out2, err2, err2msg = _run_detector(STALE_SCRIPT, [rel], repo_root, timeout)
            if err2msg is not None:
                failures.append({"path": rel, "error": err2msg})
                continue
            try:
                parsed = _parse_stale_output(_parse_json_output(out2))
                merged.extend(parsed.get("findings", []))
            except (ValueError, json.JSONDecodeError) as exc:
                failures.append({"path": rel, "error": f"sortie non parsable : {exc} (rc={rc2})"})
        result = {"anomaly_count": len(merged), "findings": merged}
    error_entries = sum(1 for item in result.get("findings", []) if isinstance(item, dict) and "error" in item)
    findings = [item for item in result.get("findings", []) if isinstance(item, dict) and "error" not in item]
    return {
        "script": STALE_SCRIPT,
        "returncode": rc,
        "result": {"anomaly_count": result.get("anomaly_count", len(findings)), "findings": result.get("findings", [])},
        "failures": failures,
        "errors_count": error_entries + len(failures),
        "findings_count": len(findings),
        "stderr_tail": err[-500:] if err else "",
    }


def measure(sample: dict[str, Any], repo_root: Path, timeout: int) -> dict[str, Any]:
    """Construit le bloc ``measurement`` deterministe rejouable."""
    paths = sample["paths"]
    markdown = _run_markdown(paths, repo_root, timeout)
    stale = _run_stale(paths, repo_root, timeout)
    canonical_sample = json.dumps(sample["notebooks"], ensure_ascii=False, sort_keys=True)
    sample_digest = hashlib.sha256(canonical_sample.encode("utf-8")).hexdigest()
    totals = {
        "findings": markdown["findings_count"] + stale["findings_count"],
        "markdown_findings": markdown["findings_count"],
        "stale_findings": stale["findings_count"],
        "derived_claims": markdown["derived_claims_count"],
        "relational_claims": markdown["relational_claims_count"],
        "detector_errors": markdown["errors_count"] + stale["errors_count"],
    }
    return {
        "schema": SCHEMA,
        "kind": KIND,
        "date": sample.get("date"),
        "base_commit": sample.get("base_commit"),
        "sample_digest": sample_digest,
        "sample_size": len(paths),
        "families": sample["families"],
        "markdown": markdown,
        "stale": stale,
        "totals": totals,
    }


def _extract_measurement(reference: Any) -> Any:
    if isinstance(reference, dict) and "measurement" in reference:
        return reference["measurement"]
    return reference


def compare_measurements(fresh: Any, reference: Any) -> tuple[bool, str]:
    """Compare deux mesures brutes ; rend (identique, message court)."""
    ref = _extract_measurement(reference)
    if fresh == ref:
        totals = fresh.get("totals", {}) if isinstance(fresh, dict) else {}
        return True, (
            "MATCH : mesure brute identique "
            f"({totals.get('findings')} findings, "
            f"{totals.get('markdown_findings')} markdown, "
            f"{totals.get('stale_findings')} stale, "
            f"{totals.get('detector_errors')} erreur(s) detecteur)"
        )
    if isinstance(fresh, dict) and isinstance(ref, dict):
        diffs = []
        keys = ("sample_size", "families", "totals")
        for key in keys:
            if fresh.get(key) != ref.get(key):
                diffs.append(f"{key}: frais={fresh.get(key)!r} vs reference={ref.get(key)!r}")
        for det in ("markdown", "stale"):
            f_det = fresh.get(det, {}) if isinstance(fresh.get(det), dict) else {}
            r_det = ref.get(det, {}) if isinstance(ref.get(det), dict) else {}
            for key in ("findings_count", "derived_claims_count", "errors_count", "returncode"):
                if f_det.get(key) != r_det.get(key):
                    diffs.append(f"{det}.{key}: {f_det.get(key)!r} != {r_det.get(key)!r}")
        if not diffs:
            diffs.append("detail des sorties (results/result) different")
        return False, "DIFF : " + " ; ".join(diffs)
    return False, "DIFF : structure de mesure differente"


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="measure_prose_claims_fp_rate.py",
        description=(
            "Rejoue la mesure brute des deux detecteurs prose/sortie sur l'echantillon "
            "strate de #24289 et rend un JSON deterministe (bloc measurement)."
        ),
    )
    parser.add_argument(
        "--sample",
        default=DEFAULT_SAMPLE,
        help=f"liste d'echantillon JSON (defaut : {DEFAULT_SAMPLE}, relatif a --repo-root)",
    )
    parser.add_argument("--out", default=None, help="fichier JSON de sortie (defaut : stdout)")
    parser.add_argument(
        "--compare",
        default=None,
        metavar="ARTEFACT",
        help="compare la mesure rejouee au bloc measurement d'un artefact JSON ; exit 0 si identique, 1 sinon",
    )
    parser.add_argument(
        "--repo-root",
        default=None,
        help="racine du depot (defaut : deduite de l'emplacement du script)",
    )
    parser.add_argument("--timeout", type=int, default=1800, help="timeout par invocation de detecteur en secondes (defaut : 1800)")
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)
    repo_root = Path(args.repo_root).resolve() if args.repo_root else _repo_root_default()
    sample_path = Path(args.sample)
    if not sample_path.is_absolute():
        sample_path = (repo_root / sample_path).resolve()
    try:
        sample = _load_sample(sample_path, repo_root)
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        print(f"ERREUR echantillon : {exc}", file=sys.stderr)
        return 2
    if args.timeout <= 0:
        print("ERREUR : --timeout doit etre positif", file=sys.stderr)
        return 2
    measurement = measure(sample, repo_root, args.timeout)
    if args.out:
        _write_json(Path(args.out), measurement)
    if args.compare:
        try:
            reference = _load_json(Path(args.compare))
        except (OSError, json.JSONDecodeError) as exc:
            print(f"ERREUR lecture reference : {exc}", file=sys.stderr)
            return 2
        identical, message = compare_measurements(measurement, reference)
        print(message)
        if not identical:
            return 1
        return 0
    if not args.out:
        print(json.dumps(measurement, ensure_ascii=False, indent=1))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
