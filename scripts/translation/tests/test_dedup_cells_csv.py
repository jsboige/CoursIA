#!/usr/bin/env python3
"""Tests pour scripts/translation/dedup_cells_csv.py — outil de déduplication
des lignes du CSV de cellules (#19023, chantier 1). L'invariant central : la
dédup ne réordonne RIEN (ni carnets ni lignes conservées) et refuse tout
fichier qu'elle ne peut pas relire byte-identique — la regen intégrale (T1
--full) reste réservée au resync, pas au nettoyage.

Couvre : dédup d'occurrences byte-identiques, refus sur divergence (arbitrage
manuel), mode --check sans écriture, garde round-trip (fichier CRLF refusé),
ordre des carnets inchangé. stdlib-only, hermétique (tmp_path).
"""

import csv
import io
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
TRANSLATION_DIR = HERE.parent
sys.path.insert(0, str(TRANSLATION_DIR))

import dedup_cells_csv  # noqa: E402

HEADER = ["notebook", "cell_id", "cell_type", "src_lang", "src_hash"]


def _row(nb: str, cid: str, extra: str = "x") -> list[str]:
    return [nb, cid, "markdown", "fr", extra]


def _write_csv(path: Path, rows: list[list[str]], lineterminator: str = "\n") -> None:
    buffer = io.StringIO(newline="")
    csv.writer(buffer, lineterminator=lineterminator).writerows(rows)
    with io.open(path, "w", encoding="utf-8", newline="") as handle:
        handle.write(buffer.getvalue())


# --- dédup pure : occurrences identiques

def test_dedup_identical_duplicates_keeps_first_and_order():
    rows = [
        HEADER,
        _row("nb-a", "c1", "h1"),
        _row("nb-a", "c2", "h2"),
        _row("nb-a", "c1", "h1"),  # doublon exact, plus tard dans le fichier
        _row("nb-b", "c1", "h3"),
    ]
    deduped, removed, errors = dedup_cells_csv.dedup(rows)
    assert removed == 1
    assert errors == []
    assert [r[4] for r in deduped[1:]] == ["h1", "h2", "h3"]
    assert dedup_cells_csv.notebook_order(rows) == dedup_cells_csv.notebook_order(deduped)


def test_dedup_no_duplicates_is_noop():
    rows = [HEADER, _row("nb-a", "c1"), _row("nb-a", "c2")]
    deduped, removed, errors = dedup_cells_csv.dedup(rows)
    assert removed == 0
    assert errors == []
    assert deduped == rows


# --- dédup pure : divergence = refus nommé

def test_dedup_divergent_duplicates_refuses():
    rows = [
        HEADER,
        _row("nb-a", "c1", "ancien-hash"),
        _row("nb-a", "c1", "nouveau-hash"),  # divergence : arbitrage manuel
    ]
    deduped, removed, errors = dedup_cells_csv.dedup(rows)
    assert removed == 1
    assert len(errors) == 1
    assert "nb-a" in errors[0] and "arbitrage" in errors[0]
    # la divergence ne tranche pas : première occurrence conservée dans la
    # sortie, MAIS main() refusera l'écriture (voir test dédié)


# --- notebook_order

def test_notebook_order_first_occurrences_only():
    rows = [HEADER, _row("nb-b", "c1"), _row("nb-a", "c1"), _row("nb-b", "c2")]
    assert dedup_cells_csv.notebook_order(rows) == ["nb-b", "nb-a"]


# --- main() : écriture réelle, --check, gardes

def test_main_dedups_real_file(tmp_path):
    path = tmp_path / "cells.csv"
    _write_csv(path, [HEADER, _row("nb-a", "c1"), _row("nb-a", "c1"), _row("nb-b", "c1")])
    rc = dedup_cells_csv.main([str(path)])
    assert rc == 0
    with io.open(path, encoding="utf-8", newline="") as handle:
        rows = list(csv.reader(handle))
    assert len(rows) == 3  # header + 2 lignes uniques
    assert [r[0] for r in rows[1:]] == ["nb-a", "nb-b"]


def test_main_check_mode_writes_nothing(tmp_path):
    path = tmp_path / "cells.csv"
    _write_csv(path, [HEADER, _row("nb-a", "c1"), _row("nb-a", "c1")])
    before = path.read_bytes()
    rc = dedup_cells_csv.main(["--check", str(path)])
    assert rc == 0
    assert path.read_bytes() == before


def test_main_refuses_non_roundtrippable_file(tmp_path):
    # fichier sérialisé en CRLF : le writer (LF) ne le reproduirait pas
    # byte-identique → refus, fichier inchangé
    path = tmp_path / "cells.csv"
    _write_csv(path, [HEADER, _row("nb-a", "c1"), _row("nb-a", "c1")], lineterminator="\r\n")
    before = path.read_bytes()
    rc = dedup_cells_csv.main([str(path)])
    assert rc == 1
    assert path.read_bytes() == before


def test_main_refuses_divergent_duplicates_without_write(tmp_path):
    path = tmp_path / "cells.csv"
    _write_csv(
        path,
        [HEADER, _row("nb-a", "c1", "ancien"), _row("nb-a", "c1", "nouveau")],
    )
    before = path.read_bytes()
    rc = dedup_cells_csv.main([str(path)])
    assert rc == 1
    assert path.read_bytes() == before

# #30246 : les trois champs d'une cible ont la meme provenance.
def _resolve_fixture(tmp_path, *, legacy=False, split=False):
    import json
    import extract_cells_to_csv as ex
    columns = [c for c in ex.COLUMNS if not legacy or (not c.startswith("src_hash_") and c != "translate_policy")]
    def notebook(path, text):
        path.write_text(json.dumps({"nbformat": 4, "nbformat_minor": 5, "metadata": {},
            "cells": [{"cell_type": "markdown", "id": "c1", "metadata": {}, "source": [text]}]}),
            encoding="utf-8")
    notebook(tmp_path / "n.ipynb", "Nouveau texte")
    notebook(tmp_path / "n_en.ipynb", "Fresh English" if split else "Old English")
    old = {c: "" for c in columns}
    old.update(notebook="n.ipynb", cell_id="c1", cell_type="markdown", src_lang="fr",
               src_hash=ex.cell_hash("Ancien texte"), text_fr="Ancien texte",
               hash_fr=ex.cell_hash("Ancien texte"), text_en="Old English",
               hash_en=ex.cell_hash("Old English"))
    if not legacy:
        old["src_hash_en"] = ex.cell_hash("Ancien texte")
    current = {c: "" for c in columns}
    current.update(notebook="n.ipynb", cell_id="c1", cell_type="markdown", src_lang="fr",
                   src_hash=ex.cell_hash("Nouveau texte"), text_fr="Nouveau texte",
                   hash_fr=ex.cell_hash("Nouveau texte"))
    if split:
        current["hash_en"] = ex.cell_hash("Fresh English")
        if not legacy:
            current["src_hash_en"] = ex.cell_hash("Nouveau texte")
    path = tmp_path / "data.csv"
    with path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, columns, lineterminator="\n")
        writer.writeheader()
        writer.writerows([old, current])
    return path


def _run_resolve(path, root, *extra):
    import subprocess
    return subprocess.run([sys.executable, str(TRANSLATION_DIR / "dedup_cells_csv.py"),
                           "--resolve", str(path), "--repo-root", str(root), *extra],
                          capture_output=True, text=True)


def test_resolve_cli_conserve_provenance_et_signale_stale(tmp_path):
    import extract_cells_to_csv as ex
    import check_translation_sync as sync
    path = _resolve_fixture(tmp_path)
    result = _run_resolve(path, tmp_path)
    assert result.returncode == 0, result.stderr
    with path.open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 1
    row = rows[0]
    assert row["text_en"] == "Old English"
    assert row["hash_en"] == ex.cell_hash("Old English")
    assert row["src_hash_en"] == ex.cell_hash("Ancien texte")
    assert any(x["verdict"] == "STALE_TRAD" and x["lang"] == "en"
               for x in sync.check_csv(path, tmp_path))
    first = path.read_bytes()
    assert _run_resolve(path, tmp_path).returncode == 0
    assert path.read_bytes() == first


def test_resolve_cli_refuse_hash_et_texte_provenant_de_lignes_incompatibles(tmp_path):
    path = _resolve_fixture(tmp_path, split=True)
    before = path.read_bytes()
    result = _run_resolve(path, tmp_path)
    assert result.returncode == 1
    assert "ambigue" in result.stderr and "lang=en" in result.stderr
    assert path.read_bytes() == before
    result = _run_resolve(path, tmp_path, "--check")
    assert result.returncode == 1 and path.read_bytes() == before


def test_resolve_cli_ancien_schema_sans_provenance(tmp_path):
    import extract_cells_to_csv as ex
    path = _resolve_fixture(tmp_path, legacy=True)
    assert _run_resolve(path, tmp_path).returncode == 0
    with path.open(encoding="utf-8", newline="") as f:
        row = next(csv.DictReader(f))
    assert "src_hash_en" not in row
    assert row["text_en"] == "Old English"
    assert row["hash_en"] == ex.cell_hash("Old English")


def test_resolve_cli_refuse_provenance_contradictoire_sans_perte(tmp_path):
    import extract_cells_to_csv as ex
    path = _resolve_fixture(tmp_path)
    with path.open(encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        fields, rows = reader.fieldnames, list(reader)
    rows[1]["src_hash_en"] = ex.cell_hash("Nouveau texte")
    with path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    before = path.read_bytes()
    result = _run_resolve(path, tmp_path)
    assert result.returncode == 1 and "lang=en" in result.stderr
    assert path.read_bytes() == before


def test_resolve_refuse_atomiquement_apres_groupe_valide(tmp_path):
    path = _resolve_fixture(tmp_path, split=True)
    with path.open(encoding="utf-8", newline="") as f:
        rows = list(csv.reader(f))
    # Un groupe byte-identique, trie avant n.ipynb, serait supprime en premier.
    first = rows[1].copy()
    first[0] = "a.ipynb"
    combined = [rows[0], first, first.copy(), *rows[1:]]
    _write_csv(path, combined)
    before = path.read_bytes()
    snapshot = [row.copy() for row in combined]
    with pytest.raises(dedup_cells_csv.AmbiguousTargetError, match="lang=en"):
        dedup_cells_csv.resolve(combined, tmp_path)
    assert combined == snapshot
    result = _run_resolve(path, tmp_path)
    assert result.returncode == 1 and "ambigue" in result.stderr
    assert path.read_bytes() == before
