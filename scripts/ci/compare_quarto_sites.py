#!/usr/bin/env python3
"""Compare rendered Quarto sites by relative path and SHA-256."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path


def file_hashes(site: Path) -> dict[str, str]:
    """Return SHA-256 hashes for every regular file under a site directory."""
    if not site.is_dir():
        raise FileNotFoundError(f"site directory does not exist: {site}")
    result: dict[str, str] = {}
    for path in sorted(site.rglob("*")):
        if path.is_file():
            relative = path.relative_to(site).as_posix()
            result[relative] = hashlib.sha256(path.read_bytes()).hexdigest()
    return result


def compare_sites(full: Path, incremental: Path) -> dict[str, object]:
    """Describe path and content differences between two rendered sites."""
    expected = file_hashes(full)
    actual = file_hashes(incremental)
    missing = sorted(expected.keys() - actual.keys())
    extra = sorted(actual.keys() - expected.keys())
    different = sorted(
        path for path in expected.keys() & actual.keys()
        if expected[path] != actual[path]
    )
    return {
        "full_files": len(expected),
        "incremental_files": len(actual),
        "full_pages": sum(path.endswith(".html") for path in expected),
        "incremental_pages": sum(path.endswith(".html") for path in actual),
        "missing_files": missing,
        "extra_files": extra,
        "different_files": different,
        "matches": not (missing or extra or different),
        "full_sha256": expected,
        "incremental_sha256": actual,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("full_site", type=Path)
    parser.add_argument("incremental_site", type=Path)
    parser.add_argument("--json", action="store_true", help="emit complete JSON hashes")
    parser.add_argument(
        "--json-output", type=Path,
        help="write the complete file list and hashes to this path",
    )
    args = parser.parse_args()

    report = compare_sites(args.full_site, args.incremental_site)
    encoded_report = json.dumps(report, indent=2, sort_keys=True)
    if args.json_output:
        args.json_output.parent.mkdir(parents=True, exist_ok=True)
        args.json_output.write_text(encoded_report + "\n", encoding="utf-8")
    if args.json:
        print(encoded_report)
    else:
        print(
            f"[quarto-site-compare] full={report['full_files']} files "
            f"({report['full_pages']} pages); "
            f"incremental={report['incremental_files']} files "
            f"({report['incremental_pages']} pages)"
        )
        print(
            f"[quarto-site-compare] missing={len(report['missing_files'])} "
            f"extra={len(report['extra_files'])} "
            f"hash-mismatched={len(report['different_files'])}"
        )
        for category in ("missing_files", "extra_files", "different_files"):
            for path in report[category][:20]:
                print(f"[quarto-site-compare] {category}: {path}")
        if report["matches"]:
            print("[quarto-site-compare] PASS: file paths and SHA-256 hashes match")
        else:
            print("[quarto-site-compare] FAIL: rendered site files differ")
    return 0 if report["matches"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
