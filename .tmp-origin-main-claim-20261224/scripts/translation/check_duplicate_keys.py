#!/usr/bin/env python3
"""Signale les cles (notebook, cell_id) dupliquees dans les CSV translations.

Contexte (#21489) : 237 cles dupliquees mesurees sur 2 CSV (ml-datascience
168, planners 69, dont 53 a occurrences divergentes). La resync T1
(`extract_cells_to_csv.py --update`) indexe par (notebook, cell_id) et ne
rafraichit que la PREMIERE occurrence : les suivantes conservent un pivot et
une traduction d'une autre version de la cellule. Le doublon est invisible
pour check_translation_sync.py -- chaque ligne prise isolement est valide ;
il ne se revele que par la divergence interne du CSV. Cet organe le rend
visible : exit 1, fichier + cle + nombre d'occurrences.

Cable dans la garde existante des traductions :
- verdict DUPLICATE_KEY emis par check_translation_sync.py (scan principal) ;
- entree fast_lane_registry.py (bloquante sur les PR touchant translations/).

Usage :
    python scripts/translation/check_duplicate_keys.py            # tout le corpus
    python scripts/translation/check_duplicate_keys.py a.csv b.csv
    python scripts/translation/check_duplicate_keys.py --self-test
"""

from __future__ import annotations

import argparse
import csv
from contextlib import redirect_stderr, redirect_stdout
import io
import json
import sys
import tempfile
from collections import Counter
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_GLOB = "translations/**/*.csv"


def _scan(paths: list[Path]) -> tuple[list[dict], list[dict], list[dict]]:
    """Compte les doublons et signale les fichiers/lignes invérifiables."""
    findings: list[dict] = []
    errors: list[dict] = []
    files: list[dict] = []
    for path in paths:
        start_errors = len(errors)
        start_findings = len(findings)
        counts: Counter = Counter()
        try:
            # utf-8-sig accepte un éventuel BOM sans l'ajouter au premier nom.
            with io.open(path, encoding="utf-8-sig", newline="") as handle:
                reader = csv.DictReader(handle, strict=True)
                fields = reader.fieldnames or []
                invalid = False
                for key in ("notebook", "cell_id"):
                    count = fields.count(key)
                    if count != 1:
                        errors.append({"csv": str(path), "line": 1, "field": key,
                                       "error": "colonne absente" if count == 0
                                       else "colonne ambigue (en-tete duplique)"})
                        invalid = True
                if not invalid:
                    for row in reader:
                        if None in row:
                            errors.append({"csv": str(path), "line": reader.line_num,
                                           "field": None, "error": "champs surnumeraires"})
                            continue
                        missing = [key for key in ("notebook", "cell_id")
                                   if not (row.get(key) or "").strip()]
                        for key in missing:
                            errors.append({"csv": str(path), "line": reader.line_num,
                                           "field": key, "error": "cle vide"})
                        if not missing:
                            counts[(row["notebook"], row["cell_id"])] += 1
        except (OSError, UnicodeError, csv.Error) as exc:
            errors.append({"csv": str(path), "line": None, "field": None,
                           "error": f"lecture CSV impossible : {exc}"})
        for (nb, cid), n in sorted(counts.items()):
            if n > 1:
                findings.append({"csv": str(path), "notebook": nb,
                                 "cell_id": cid, "occurrences": n})
        files.append({"csv": str(path),
                      "status": "invalid" if len(errors) > start_errors else "checked",
                      "duplicate_keys": len(findings) - start_findings})
    return findings, errors, files


def scan_csv(paths: list[Path]) -> list[dict]:
    """Retourne les doublons ; refuse explicitement les CSV invérifiables."""
    findings, errors, _ = _scan(paths)
    if errors:
        raise ValueError(f"CSV invalide : {errors}")
    return findings


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "paths",
        nargs="*",
        type=Path,
        help=f"CSV a scanner (defaut : {DEFAULT_GLOB} depuis la racine du depot)",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="sortie JSON machine-lisible (verdict identique)",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="controle positif sur CSV synthetiques (aucune ecriture hors tmp)",
    )
    args = parser.parse_args(argv)

    if args.self_test:
        return _self_test()

    if args.paths:
        paths = args.paths
    else:
        paths = sorted(REPO_ROOT.glob(DEFAULT_GLOB))
    if not paths:
        print(f"INFO : aucun CSV sous {DEFAULT_GLOB}", file=sys.stderr)
        return 0

    findings, errors, files = _scan(paths)
    if args.json:
        print(json.dumps({"csvs": len(paths), "duplicate_keys": len(findings),
                          "findings": findings, "errors": errors, "files": files},
                         ensure_ascii=False))
    else:
        for f in findings:
            print(f"{f['csv']}: {f['notebook']} cell_id={f['cell_id']} -- {f['occurrences']} occurrences")
        for error in errors:
            location = f":{error['line']}" if error["line"] is not None else ""
            field = f" [{error['field']}]" if error["field"] else ""
            print(f"{error['csv']}{location}{field}: {error['error']}", file=sys.stderr)
        for f in files:
            print(f"{f['csv']}: {f['status']}")
        summary = (f"DOUBLONS: {len(findings)} cles dupliquees ; "
                   f"{len(errors)} erreur(s) sur {len(paths)} CSV" if findings or errors
                   else f"OK: 0 cle dupliquee sur {len(paths)} CSV")
        print(summary, file=sys.stderr if findings or errors else sys.stdout)
    return 1 if findings or errors else 0


def _self_test() -> int:
    """Controle positif : un CSV avec doublon doit etre detecte, un propre doit passer."""
    with tempfile.TemporaryDirectory() as tmp:
        dirty = Path(tmp) / "dirty.csv"
        clean = Path(tmp) / "clean.csv"
        header = "notebook,cell_id,src_hash,text_fr\n"
        dirty.write_text(
            header
            + "nb.ipynb,c1,aaa,un\n"
            + "nb.ipynb,c1,bbb,deux\n"
            + "nb.ipynb,c2,ccc,trois\n",
            encoding="utf-8",
        )
        clean.write_text(header + "nb.ipynb,c1,aaa,un\nnb.ipynb,c2,ccc,trois\n", encoding="utf-8")

        findings = scan_csv([dirty, clean])
        assert len(findings) == 1, f"attendu 1 finding, eu {findings}"
        assert findings[0]["cell_id"] == "c1" and findings[0]["occurrences"] == 2, findings
        assert scan_csv([clean]) == [], "le CSV propre ne doit rien signaler"

        missing = Path(tmp) / "missing.csv"
        missing.write_text("notebook,cellid\nA.ipynb,a\nA.ipynb,a\n", encoding="utf-8")
        ambiguous = Path(tmp) / "ambiguous.csv"
        ambiguous.write_text("notebook,cell_id,cell_id\nA.ipynb,a,b\n", encoding="utf-8")
        incomplete = Path(tmp) / "incomplete.csv"
        incomplete.write_text("notebook,cell_id\nA.ipynb,  \n,b\nB.ipynb\n", encoding="utf-8")
        malformed = Path(tmp) / "malformed.csv"
        malformed.write_text('"notebook,cell_id\n', encoding="utf-8")
        bom = Path(tmp) / "bom.csv"
        bom.write_text("notebook,cell_id\nA.ipynb,a\nA.ipynb,a\n", encoding="utf-8-sig")
        bom_clean = Path(tmp) / "bom-clean.csv"
        bom_clean.write_text("notebook,cell_id\nA.ipynb,a\n", encoding="utf-8-sig")
        assert scan_csv([bom_clean]) == []
        extra = Path(tmp) / "extra.csv"
        extra.write_text("notebook,cell_id\na,1,surplus\n", encoding="utf-8")
        short_non_key = Path(tmp) / "short-non-key.csv"
        short_non_key.write_text("notebook,cell_id,text\na,1\n", encoding="utf-8")
        csvs = [clean, dirty, missing, ambiguous, incomplete, malformed, bom, bom_clean,
                extra, short_non_key]
        for json_mode in (False, True):
            stdout, stderr = io.StringIO(), io.StringIO()
            with redirect_stdout(stdout), redirect_stderr(stderr):
                rc = main((["--json"] if json_mode else []) + [str(p) for p in csvs])
            assert rc == 1
            if json_mode:
                report = json.loads(stdout.getvalue())
                assert report["csvs"] == 10 and report["duplicate_keys"] == 2
                assert {e["field"] for e in report["errors"]} >= {"notebook", "cell_id"}
                statuses = {f["csv"]: f["status"] for f in report["files"]}
                assert all(statuses[str(p)] == "invalid" for p in
                           (missing, ambiguous, incomplete, malformed, extra))
                assert all(statuses[str(p)] == "checked" for p in
                           (clean, dirty, bom, bom_clean, short_non_key))
                assert any(f["csv"] == str(bom) and f["notebook"] == "A.ipynb"
                           and f["cell_id"] == "a" and f["occurrences"] == 2
                           for f in report["findings"])
            else:
                assert "2 occurrences" in stdout.getvalue()
                assert all(str(p) in stderr.getvalue() for p in
                           (missing, ambiguous, incomplete, malformed, extra))
                assert str(clean) in stdout.getvalue() and "checked" in stdout.getvalue()
        for json_mode in (False, True):
            with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                assert main((["--json"] if json_mode else []) + [str(clean), str(bom_clean), str(short_non_key)]) == 0

    print("OK: self-test check_duplicate_keys (controle positif + negatif)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
