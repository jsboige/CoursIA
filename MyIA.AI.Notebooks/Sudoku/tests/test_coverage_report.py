"""Tests de `scripts/coverage_report.py` (couverture sans recherche, #27214).

Deux niveaux : les helpers purs et les petites mesures bornées par
`--limit` restent rapides ; un seul test joue le corpus complet pour
sceller la page commitee (`--check` en CI), comme `test_ecarts_27533.py`
le fait pour `FRONTIERE-INFERENCE.md`. La mesure complete (186 grilles)
prend de l'ordre de 45 s localement.
"""
from __future__ import annotations

import csv
import hashlib
import sys
from pathlib import Path

import pytest

_SUDOKU = Path(__file__).resolve().parents[1]
_SCRIPTS = _SUDOKU / "scripts"
for _p in (str(_SUDOKU), str(_SCRIPTS)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import coverage_report as cov  # noqa: E402
from inference_trace import InferenceSolver  # noqa: E402
from trace_document import coverage_entry  # noqa: E402


def test_strate_boundaries() -> None:
    assert cov.strate(-1) == "hors_echelle"
    assert cov.strate(0) == "bas"
    assert cov.strate(5) == "bas"
    assert cov.strate(6) == "milieu"
    assert cov.strate(12) == "milieu"
    assert cov.strate(13) == "haut"
    assert cov.strate(100) == "haut"


def test_manifest_parses_and_strates_match_definition() -> None:
    manifeste = cov.load_manifest()
    assert len(manifeste) == 186
    assert set(manifeste) == {
        hashlib.sha256(grille.encode("utf-8")).hexdigest()
        for _sha, _nom, grille in cov.distinct_puzzles()
    }
    for etiquette in manifeste.values():
        assert etiquette["strate"] == cov.strate(int(etiquette["effort"]))
        assert etiquette["strate"] in {"bas", "milieu", "haut"}


def test_manifest_rejects_inconsistent_stratum(tmp_path: Path) -> None:
    cible = tmp_path / "effort_labels.csv"
    rows = list(csv.DictReader(
        cov.MANIFESTE.open(encoding="utf-8", newline="")))
    rows[0]["strate"] = "haut" if rows[0]["strate"] != "haut" else "bas"
    with cible.open("w", encoding="utf-8", newline="") as flux:
        redacteur = csv.DictWriter(flux, fieldnames=cov.MANIFESTE_CHAMPS)
        redacteur.writeheader()
        redacteur.writerows(rows)
    with pytest.raises(ValueError, match="strate.*incoherente"):
        cov.load_manifest(cible)


def test_manifest_missing_is_named() -> None:
    with pytest.raises(FileNotFoundError, match="manifeste absent"):
        cov.load_manifest(Path("definitivement-absent.csv"))


def test_distinct_puzzles_dedups_across_corpora() -> None:
    grilles = cov.distinct_puzzles()
    assert len(grilles) == 186
    assert len({sha for sha, _nom, _grille in grilles}) == 186
    assert {nom for _sha, nom, _grille in grilles} == set(cov.CORPUS)


def test_generate_small_limit_all_accepted() -> None:
    entries = cov.generate(limit=6)
    assert len(entries) == 6
    assert all(entry.accepted for entry in entries)
    assert all(entry.rules_used for entry in entries)
    assert {entry.stratum for entry in entries} <= {"bas", "milieu", "haut"}


def test_build_report_small_limit_is_internally_consistent() -> None:
    rapport = cov.build_report(limit=6)
    assert rapport["grilles_distinctes"] == 6
    assert rapport["rule_order"] == list(InferenceSolver.RULE_ORDER)
    assert rapport["totals"]["accepted"] == 6
    assert rapport["totals"]["refused"] == 0
    total_pas = sum(sum(cell.values()) for cell in rapport["by_rule"].values())
    assert total_pas == rapport["totals"]["steps"]
    assert rapport["source_sha256"] == hashlib.sha256(
        cov.MANIFESTE.read_bytes()).hexdigest()


def test_refused_document_is_not_counted() -> None:
    entries = cov.generate(limit=1)
    document = dict(entries[0].document)
    document["status"] = "inconnu"  # schema refuse : aucun pas ne doit etre compte
    entry = coverage_entry("bas", document)
    assert not entry.accepted
    assert entry.rules_used == {}


def test_render_page_is_deterministic_and_complete() -> None:
    rapport = cov.build_report(limit=3)
    page1 = cov.render_page(rapport)
    page2 = cov.render_page(rapport)
    assert page1 == page2
    assert page1.startswith("# Couverture des règles")
    assert "`naked_single`" in page1
    assert "## Par strate" in page1
    assert "## Par règle et par strate" in page1


def test_write_then_check_round_trip(tmp_path: Path) -> None:
    page = tmp_path / "COUVERTURE.md"
    assert cov.main(["--limit", "2", "--page", str(page), "--write"]) == 0
    assert cov.main(["--limit", "2", "--page", str(page), "--check"]) == 0
    page.write_text(page.read_text(encoding="utf-8") + "\n", encoding="utf-8")
    assert cov.main(["--limit", "2", "--page", str(page), "--check"]) != 0


def test_committed_page_is_current() -> None:
    """Fraicheur de la page commitee : generation complete contre le fichier.

    C'est le controle `--check` de la CI, joue ici sur la tete de la
    branche : un corpus, un manifeste ou une regle change sans
    regeneration fait rougir ce test, comme pour FRONTIERE-INFERENCE.md.
    """
    rapport = cov.build_report()
    assert cov.PAGE.is_file()
    assert cov.PAGE.read_text(encoding="utf-8") == cov.render_page(rapport)
