#!/usr/bin/env python3
"""Tests for ``scripts/translation/check_translation_parity.py`` — the parity
gate of the i18n translation pipeline (Epic #10038 grain B).

Covers the 4 invariants from issue #10041 §2 + the falsifications demanded
by the grain B acceptance + 1 legitimate-case test (FR in code cell =
PASS, per corollaire D2).

stdlib-only (json/pathlib/re/argparse/pytest). Hermetic — no network,
no filesystem side effects beyond tmp_path fixtures.

Mirror of the test pattern established by ``test_check_perimeter.py``
(grain E) and ``test_check_translation_sync.py`` (T2 drift).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
TRANSLATION_DIR = HERE.parent
sys.path.insert(0, str(TRANSLATION_DIR))

import check_translation_parity as p  # noqa: E402


# ---------------------------------------------------------------------------
# Helpers — notebook builders (return path to .ipynb)
# ---------------------------------------------------------------------------


def _write_nb(path: Path, cells: list[dict]) -> None:
    """Write a minimal valid nbformat 4.5 notebook to ``path``."""
    path.parent.mkdir(parents=True, exist_ok=True)
    nb = {
        "cells": cells,
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    path.write_text(json.dumps(nb, ensure_ascii=False), encoding="utf-8")


def _code_cell(cid: str, source: str, outputs: list | None = None,
               execution_count: int | None = 1) -> dict:
    return {
        "cell_type": "code",
        "id": cid,
        "metadata": {},
        "execution_count": execution_count,
        "outputs": outputs if outputs is not None else [],
        "source": [line + "\n" for line in source.split("\n") if line is not None]
        if source
        else [],
    }


def _md_cell(cid: str, source: str) -> dict:
    return {
        "cell_type": "markdown",
        "id": cid,
        "metadata": {},
        "source": [line + "\n" for line in source.split("\n") if line is not None]
        if source
        else [],
    }


def _write_pair(
    root: Path,
    stem: str,
    src_cells: list[dict],
    trd_cells: list[dict],
    lang: str = "en",
) -> tuple[Path, Path]:
    """Write ``{stem}.ipynb`` and ``{stem}_{lang}.ipynb`` under root."""
    src_path = root / f"{stem}.ipynb"
    trd_path = root / f"{stem}_{lang}.ipynb"
    _write_nb(src_path, src_cells)
    _write_nb(trd_path, trd_cells)
    return src_path, trd_path


# ---------------------------------------------------------------------------
# Nominal — well-formed pair satisfies all 4 invariants
# ---------------------------------------------------------------------------


def test_nominal_pair_passes_all_invariants(tmp_path):
    """A T4-style rendered notebook (code byte-identical, md all translated)
    must produce 0 violations and verdict OK."""
    src_cells = [
        _md_cell("c1", "# Titre\n\nUn paragraphe d'introduction."),
        _code_cell("c2", "x = 1\nprint(x)", outputs=[], execution_count=1),
        _md_cell("c3", "## Section\n\nExplication detaillee."),
    ]
    trd_cells = [
        _md_cell("c1", "# Title\n\nAn intro paragraph."),
        _code_cell("c2", "x = 1\nprint(x)", outputs=[], execution_count=1),
        _md_cell("c3", "## Section\n\nDetailed explanation."),
    ]
    src, trd = _write_pair(tmp_path, "Demo-01", src_cells, trd_cells)
    src_records, src_err = p.load_cells(src)
    trd_records, trd_err = p.load_cells(trd)
    assert src_err is None
    assert trd_err is None
    anomalies = p.check_invariants(src_records, trd_records)
    blocking = [a for a in anomalies if a.verdict != "FR_CONTAM"]
    assert blocking == []


# ---------------------------------------------------------------------------
# Falsification 1 — modify one byte in code cell -> CODE_DRIFT
# ---------------------------------------------------------------------------


def test_falsif_1_code_byte_modification_yields_code_drift(tmp_path):
    """Modifying a single byte in a code cell must trigger CODE_DRIFT on the
    ``source`` field of that cell."""
    src_cells = [
        _code_cell("c1", "x = 1", outputs=[], execution_count=1),
    ]
    trd_cells = [
        # T4 invariant violated : code byte-drift.
        _code_cell("c1", "x = 2", outputs=[], execution_count=1),
    ]
    src, trd = _write_pair(tmp_path, "Drift-01", src_cells, trd_cells)
    src_records, _ = p.load_cells(src)
    trd_records, _ = p.load_cells(trd)
    anomalies = p.check_invariants(src_records, trd_records)
    code_drifts = [a for a in anomalies if a.verdict == "CODE_DRIFT"]
    assert len(code_drifts) >= 1
    fields = {a.detail.get("field") for a in code_drifts}
    assert "source" in fields


def test_falsif_1b_execution_count_drift_yields_code_drift(tmp_path):
    """Code byte-identical but execution_count differs -> CODE_DRIFT on EC field."""
    src_cells = [_code_cell("c1", "x = 1", outputs=[], execution_count=1)]
    trd_cells = [_code_cell("c1", "x = 1", outputs=[], execution_count=2)]
    src, trd = _write_pair(tmp_path, "Drift-01b", src_cells, trd_cells)
    src_records, _ = p.load_cells(src)
    trd_records, _ = p.load_cells(trd)
    anomalies = p.check_invariants(src_records, trd_records)
    code_drifts = [a for a in anomalies if a.verdict == "CODE_DRIFT"]
    fields = {a.detail.get("field") for a in code_drifts}
    assert "execution_count" in fields


# ---------------------------------------------------------------------------
# Falsification 2 — add output absent from source -> OUTPUT_FABRICATED
# ---------------------------------------------------------------------------


def test_falsif_2_added_output_yields_output_fabricated(tmp_path):
    """A translation cell whose ``outputs`` array is non-empty while the source
    cell has ``outputs == []`` must trigger OUTPUT_FABRICATED."""
    src_cells = [
        _code_cell("c1", "x = 1", outputs=[], execution_count=None),
    ]
    trd_cells = [
        _code_cell(
            "c1", "x = 1",
            outputs=[
                {
                    "output_type": "stream",
                    "name": "stdout",
                    "text": ["fake\n"],
                }
            ],
            execution_count=1,
        ),
    ]
    src, trd = _write_pair(tmp_path, "Fab-01", src_cells, trd_cells)
    src_records, _ = p.load_cells(src)
    trd_records, _ = p.load_cells(trd)
    anomalies = p.check_invariants(src_records, trd_records)
    fabricated = [a for a in anomalies if a.verdict == "OUTPUT_FABRICATED"]
    assert len(fabricated) == 1
    assert fabricated[0].cell_id == "c1"


# ---------------------------------------------------------------------------
# Falsification 3 — delete a cell -> STRUCTURE_DRIFT
# ---------------------------------------------------------------------------


def test_falsif_3_cell_deletion_yields_structure_drift(tmp_path):
    """Translation missing a cell that the source has -> STRUCTURE_DRIFT."""
    src_cells = [
        _md_cell("c1", "# Title"),
        _md_cell("c2", "Body"),
        _md_cell("c3", "Conclusion"),
    ]
    trd_cells = [
        _md_cell("c1", "# Title"),
        _md_cell("c3", "Conclusion"),  # c2 deleted
    ]
    src, trd = _write_pair(tmp_path, "Struct-01", src_cells, trd_cells)
    src_records, _ = p.load_cells(src)
    trd_records, _ = p.load_cells(trd)
    anomalies = p.check_invariants(src_records, trd_records)
    drifts = [a for a in anomalies if a.verdict == "STRUCTURE_DRIFT"]
    assert len(drifts) == 1
    assert "c2" in drifts[0].detail.get("deleted_cells", [])


def test_falsif_3b_cell_reorder_yields_structure_drift(tmp_path):
    """Same cell set, different order -> STRUCTURE_DRIFT with reorder flag."""
    src_cells = [
        _md_cell("c1", "A"),
        _md_cell("c2", "B"),
    ]
    trd_cells = [
        _md_cell("c2", "B"),
        _md_cell("c1", "A"),
    ]
    src, trd = _write_pair(tmp_path, "Struct-01b", src_cells, trd_cells)
    src_records, _ = p.load_cells(src)
    trd_records, _ = p.load_cells(trd)
    anomalies = p.check_invariants(src_records, trd_records)
    drifts = [a for a in anomalies if a.verdict == "STRUCTURE_DRIFT"]
    assert len(drifts) == 1
    assert drifts[0].detail.get("reorder_detected") is True


# ---------------------------------------------------------------------------
# FR_CONTAM — markdown identical to FR
# ---------------------------------------------------------------------------


def test_fr_contam_advisory_default_does_not_block(tmp_path):
    """A markdown cell with text identical to the FR source must emit FR_CONTAM
    but in advisory mode (detail.advisory=True), exit 0 under default policy."""
    src_cells = [_md_cell("c1", "# Titre\n\nUn paragraphe detaille.")]
    trd_cells = [_md_cell("c1", "# Titre\n\nUn paragraphe detaille.")]
    src, trd = _write_pair(tmp_path, "Contam-01", src_cells, trd_cells)
    src_records, _ = p.load_cells(src)
    trd_records, _ = p.load_cells(trd)
    anomalies = p.check_invariants(src_records, trd_records)  # default strict_fr=False
    fr_contam = [a for a in anomalies if a.verdict == "FR_CONTAM"]
    assert len(fr_contam) == 1
    assert fr_contam[0].detail.get("advisory") is True


def test_fr_contam_strict_blocks(tmp_path):
    """Under ``strict_fr=True``, FR_CONTAM must be added to the blocking list.
    The CLI gate promotes advisory -> blocking via the strict_fr flag (tested
    end-to-end below)."""
    src_cells = [_md_cell("c1", "# Titre\n\nUn paragraphe detaille.")]
    trd_cells = [_md_cell("c1", "# Titre\n\nUn paragraphe detaille.")]
    src, trd = _write_pair(tmp_path, "Contam-01b", src_cells, trd_cells)
    src_records, _ = p.load_cells(src)
    trd_records, _ = p.load_cells(trd)
    anomalies = p.check_invariants(src_records, trd_records, strict_fr=True)
    fr_contam = [a for a in anomalies if a.verdict == "FR_CONTAM"]
    assert len(fr_contam) == 1
    # Under strict_fr, the advisory marker is NOT set (the anomaly becomes blocking).
    assert "advisory" not in fr_contam[0].detail


# ---------------------------------------------------------------------------
# FR_CONTAM native-English exception (#10298 Option A)
# ---------------------------------------------------------------------------
# A markdown cell whose SOURCE (FR) is itself English, and whose rendered text
# equals the source, is NOT contamination -- it is a legitimate same-language
# pass-through (the cell needed no translation). This catches deep_research
# notebooks whose FR source was copy-pasted from an English research paper.

_NATIVE_EN_PROSE = (
    "## Research Findings\n\n"
    "Based on the grid search, the optimal lookback window for the momentum "
    "strategy balances signal stability against responsiveness. The VIX "
    "threshold reduces drawdown at the cost of forgone upside."
)


def test_is_native_english_detects_english_prose():
    """Long English prose with no French diacritics is native English."""
    assert p._is_native_english(_NATIVE_EN_PROSE) is True


def test_is_native_english_rejects_french_prose():
    """Genuine French prose (with diacritics) is not native English."""
    french = (
        "## Résultats de recherche\n\n"
        "D'après la recherche par grille, la fenêtre optimale pour la stratégie "
        "équilibrre la stabilité du signal et la réactivité. Le seuil VIX réduit "
        "le drawdown au coût d'un rendement sacrifié."
    )
    assert p._is_native_english(french) is False


def test_is_native_english_rejects_short_ambiguous_cell():
    """A short header like '## Introduction' is too ambiguous to whitelist
    silently -- it stays in the normal FR_CONTAM path (could be French)."""
    assert p._is_native_english("## Introduction") is False


def test_is_native_english_rejects_french_noaccent_tech():
    """French prose written without diacritics (technical sample from #10310).
    Without the lexical signal (#10310), the diacritics-only heuristic
    whitelist this cell as native English, hiding a real FR_CONTAM violation.
    With the new lexical signal, the function-word density (~7.26 per 100
    alpha chars) is above the threshold and the cell is rejected."""
    sample = (
        "Le pipeline prend en entree la specification du modele sous forme de "
        "parametres de generation, incluant la temperature, le nombre de tokens "
        "maximum, et la cle d'API fournie par l'utilisateur. La sortie est ensuite "
        "formatee selon le schema JSON defini dans la documentation du service, "
        "avec une verification automatique des champs obligatoires avant insertion "
        "dans la base de donnees."
    )
    assert len(sample) >= p._NATIVE_EN_MIN_LEN
    assert p._is_native_english(sample) is False


def test_is_native_english_rejects_french_noaccent_admin():
    """French admin prose written without diacritics (administrative sample
    from #10310). Same defect as the technical sample : the diacritics-only
    heuristic whitelist it, the new lexical signal rejects it."""
    sample = (
        "Le tableau ci-dessous resume les principaux parametres du projet. "
        "Pour chaque ligne, la premiere colonne indique le nom du composant, "
        "la deuxieme colonne la date de la derniere mise a jour, et la troisieme "
        "colonne la personne responsable du suivi. Les changements effectues "
        "au cours du trimestre sont signales par un asterisque dans la marge droite."
    )
    assert len(sample) >= p._NATIVE_EN_MIN_LEN
    assert p._is_native_english(sample) is False


# Non-regression fixtures — long authentic EN prose (research notebook style)
# used in #10298. Density is non-zero (occasional FR-function-words in EN
# academic prose, e.g. "des", "le" in citations) but well below the threshold.
# These guard against threshold drift: if a future edit raises the lexical
# threshold past ~2.0, these will fail and force a re-calibration.
_TRANSFORMER_PROSE_NONREGR = (
    "## Research Findings\n\n"
    "Based on the grid search, the optimal lookback window for the momentum "
    "strategy balances signal stability against responsiveness. The VIX "
    "threshold reduces drawdown at the cost of forgone upside. "
    "The attention mechanism computes a weighted sum of value vectors, where "
    "the weights are derived from query-key compatibility scores via a softmax "
    "normalization. Multi-head attention allows the model to attend to different "
    "subspaces simultaneously. The transformer architecture stacks these attention "
    "layers with position-wise feedforward networks, residual connections, and "
    "layer normalization to enable stable training of deep networks."
)

_MODEL_SCALING_PROSE_NONREGR = (
    "## Model Scaling\n\n"
    "Scaling laws describe how model performance improves predictably as we "
    "increase the number of parameters, the size of the training dataset, and "
    "the amount of compute. The relationship follows a power law in compute "
    "with diminishing returns at larger scales. Optimal allocation strategies "
    "depend on the relative cost of compute versus data, with larger models "
    "favored when compute is the binding constraint."
)


def test_is_native_english_keeps_transformer_prose_nonregr():
    """Non-regression : long authentic EN prose (Transformer/attention,
    research-notebook style) must still be whitelisted as native English.

    Density ~0.54 (occasional FR-function-words in EN academic prose, e.g.
    "le", "des" in citations). Safety gap to threshold 3.0 is 2.46.
    """
    density = p._french_function_word_density(_TRANSFORMER_PROSE_NONREGR)
    assert density < p._FR_FW_DENSITY_THRESHOLD, (
        f"Transformer prose density {density:.3f} unexpectedly close to or "
        f"above threshold {p._FR_FW_DENSITY_THRESHOLD} -- fixture stale?"
    )
    assert p._is_native_english(_TRANSFORMER_PROSE_NONREGR) is True


def test_is_native_english_keeps_model_scaling_prose_nonregr():
    """Non-regression : long authentic EN prose (model scaling laws,
    research-notebook style) must still be whitelisted as native English.

    Density ~0.85 (similar marginal FR-function-words as Transformer prose).
    Safety gap to threshold 3.0 is 2.15.
    """
    density = p._french_function_word_density(_MODEL_SCALING_PROSE_NONREGR)
    assert density < p._FR_FW_DENSITY_THRESHOLD, (
        f"Model scaling prose density {density:.3f} unexpectedly close to or "
        f"above threshold {p._FR_FW_DENSITY_THRESHOLD} -- fixture stale?"
    )
    assert p._is_native_english(_MODEL_SCALING_PROSE_NONREGR) is True


def test_french_function_word_density_helper_exposed():
    """Helper is module-public and returns a finite float on non-empty input."""
    text = "Le pipeline prend en entree les parametres de generation."
    density = p._french_function_word_density(text)
    assert isinstance(density, float)
    assert density > 0.0  # at least 1 FW (le, les, de)
    # Empty / no-alpha input returns 0.0
    assert p._french_function_word_density("") == 0.0
    assert p._french_function_word_density("---") == 0.0


def test_fr_contam_native_english_not_flagged_strict(tmp_path):
    """Under strict_fr, a markdown cell identical to its source where the
    source is native English must NOT be flagged FR_CONTAM (#10298)."""
    src_cells = [_md_cell("c1", _NATIVE_EN_PROSE)]
    trd_cells = [_md_cell("c1", _NATIVE_EN_PROSE)]  # trd == src (same-language pass-through)
    src, trd = _write_pair(tmp_path, "NativeEn-01", src_cells, trd_cells)
    src_records, _ = p.load_cells(src)
    trd_records, _ = p.load_cells(trd)
    anomalies = p.check_invariants(src_records, trd_records, strict_fr=True)
    fr_contam = [a for a in anomalies if a.verdict == "FR_CONTAM"]
    assert fr_contam == [], (
        f"native-English same-language cell must not be FR_CONTAM : {fr_contam}"
    )


def test_fr_contam_native_english_not_flagged_advisory(tmp_path):
    """Same exception holds in advisory (default) mode."""
    src_cells = [_md_cell("c1", _NATIVE_EN_PROSE)]
    trd_cells = [_md_cell("c1", _NATIVE_EN_PROSE)]
    src, trd = _write_pair(tmp_path, "NativeEn-01b", src_cells, trd_cells)
    src_records, _ = p.load_cells(src)
    trd_records, _ = p.load_cells(trd)
    anomalies = p.check_invariants(src_records, trd_records)  # default strict_fr=False
    fr_contam = [a for a in anomalies if a.verdict == "FR_CONTAM"]
    assert fr_contam == []


# ---------------------------------------------------------------------------
# Legitimate case (corollaire D2) — FR text inside a CODE cell is OK
# ---------------------------------------------------------------------------


def test_fr_in_code_cell_is_legitimate(tmp_path):
    """Per corollaire D2 of issue #10041 : FR string literals inside code cells
    (e.g. ``print("Bonjour")``) are legitimate and MUST NOT trigger any verdict.
    Only code bytes + outputs + execution_count are checked; the code itself can
    legitimately contain FR text."""
    src_cells = [
        _code_cell(
            "c1",
            'msg = "Bonjour le monde"\nprint(msg)',
            outputs=[
                {
                    "output_type": "stream",
                    "name": "stdout",
                    "text": ["Bonjour le monde\n"],
                }
            ],
            execution_count=1,
        ),
    ]
    trd_cells = [
        _code_cell(
            "c1",
            'msg = "Bonjour le monde"\nprint(msg)',
            outputs=[
                {
                    "output_type": "stream",
                    "name": "stdout",
                    "text": ["Bonjour le monde\n"],
                }
            ],
            execution_count=1,
        ),
    ]
    src, trd = _write_pair(tmp_path, "FrCode-01", src_cells, trd_cells)
    src_records, _ = p.load_cells(src)
    trd_records, _ = p.load_cells(trd)
    anomalies = p.check_invariants(src_records, trd_records, strict_fr=True)
    assert anomalies == []


# ---------------------------------------------------------------------------
# load_cells — error paths
# ---------------------------------------------------------------------------


def test_load_cells_missing_file_returns_error(tmp_path):
    records, err = p.load_cells(tmp_path / "no_such_nb.ipynb")
    assert records == []
    assert err is not None
    assert "absent" in err


def test_load_cells_malformed_json_returns_error(tmp_path):
    nb_path = tmp_path / "broken.ipynb"
    nb_path.write_text("{ this is not json", encoding="utf-8")
    records, err = p.load_cells(nb_path)
    assert records == []
    assert err is not None
    assert "illisible" in err


def test_load_cells_missing_id_returns_error(tmp_path):
    """nbformat < 4.5 (no ``id`` on cells) is a hard error — without ids, the
    gate cannot establish correspondence."""
    nb = {
        "cells": [{"cell_type": "code", "source": ["x = 1\n"], "metadata": {}}],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 4,
    }
    nb_path = tmp_path / "no_ids.ipynb"
    nb_path.write_text(json.dumps(nb), encoding="utf-8")
    records, err = p.load_cells(nb_path)
    assert "id" in err


# ---------------------------------------------------------------------------
# discover_pairs — pure-pair enumeration
# ---------------------------------------------------------------------------


def test_discover_pairs_finds_both_directions(tmp_path):
    """A pair (src + _en) must be discovered once, regardless of walk order."""
    src_cells = [_md_cell("c1", "A")]
    trd_cells = [_md_cell("c1", "A-en")]
    _write_pair(tmp_path, "X-01", src_cells, trd_cells, lang="en")
    pairs = p.discover_pairs(tmp_path, ["en"])
    assert len(pairs) == 1
    src_path, trd_path, stem, lang = pairs[0]
    assert stem == "X-01"
    assert lang == "en"
    assert src_path.name == "X-01.ipynb"
    assert trd_path.name == "X-01_en.ipynb"


def test_discover_pairs_handles_orphan_translation(tmp_path):
    """A translation file with no source sibling must be picked up as orphan
    (STRUCTURE_DRIFT downstream)."""
    nb_path = tmp_path / "Orphan-01_en.ipynb"
    nb = {
        "cells": [_md_cell("c1", "A")],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    nb_path.write_text(json.dumps(nb), encoding="utf-8")
    pairs = p.discover_pairs(tmp_path, ["en"])
    # The orphan is found (its source path is missing, but the iteration sees it).
    found = any(p[1].name == "Orphan-01_en.ipynb" for p in pairs)
    assert found


def test_discover_pairs_lang_filter_excludes_other_langs(tmp_path):
    """A ``_ru`` translation must not appear in a scan restricted to ``en``."""
    _write_pair(
        tmp_path, "Multi-01",
        [_md_cell("c1", "FR")],
        [_md_cell("c1", "EN")],
        lang="en",
    )
    _write_pair(
        tmp_path, "Multi-01",
        [_md_cell("c1", "FR")],
        [_md_cell("c1", "RU")],
        lang="ru",
    )
    pairs_en = p.discover_pairs(tmp_path, ["en"])
    assert all(lang == "en" for _, _, _, lang in pairs_en)
    assert len(pairs_en) == 1


# ---------------------------------------------------------------------------
# End-to-end — CLI exit codes
# ---------------------------------------------------------------------------


def test_cli_nominal_returns_zero(tmp_path, capsys, monkeypatch):
    """A clean pair under the gate must produce exit 0 + verdict OK."""
    src_cells = [_md_cell("c1", "FR body"), _code_cell("c2", "x = 1",
                  outputs=[], execution_count=1)]
    trd_cells = [_md_cell("c1", "EN body"), _code_cell("c2", "x = 1",
                  outputs=[], execution_count=1)]
    _write_pair(tmp_path, "Clean-01", src_cells, trd_cells)
    monkeypatch.setattr(sys, "argv", [
        "check_translation_parity.py",
        "--repo-root", str(tmp_path),
        "--langs", "en",
        "--json-only",
    ])
    rc = p.main()
    out = capsys.readouterr().out
    report = json.loads(out)
    assert rc == 0
    assert report["verdict"] in ("OK", "OK_WITH_ADVISORIES")
    assert report["pair_count"] == 1


def test_cli_blocks_on_code_drift(tmp_path, capsys, monkeypatch):
    """A pair with CODE_DRIFT must exit 1 with verdict PARITY_VIOLATION."""
    src_cells = [_code_cell("c1", "x = 1", outputs=[], execution_count=1)]
    trd_cells = [_code_cell("c1", "x = 99", outputs=[], execution_count=1)]
    _write_pair(tmp_path, "Bad-01", src_cells, trd_cells)
    monkeypatch.setattr(sys, "argv", [
        "check_translation_parity.py",
        "--repo-root", str(tmp_path),
        "--langs", "en",
        "--json-only",
    ])
    rc = p.main()
    out = capsys.readouterr().out
    report = json.loads(out)
    assert rc == 1
    assert report["verdict"] == "PARITY_VIOLATION"
    assert report["blocking_count"] == 1


def test_cli_strict_fr_blocks_on_fr_contam(tmp_path, capsys, monkeypatch):
    """Under ``--strict-fr``, an FR_CONTAM cell must produce exit 1."""
    src_cells = [_md_cell("c1", "# Un titre detaille\n\nLong body.")]
    trd_cells = [_md_cell("c1", "# Un titre detaille\n\nLong body.")]
    _write_pair(tmp_path, "Contam-strict", src_cells, trd_cells)
    monkeypatch.setattr(sys, "argv", [
        "check_translation_parity.py",
        "--repo-root", str(tmp_path),
        "--langs", "en",
        "--strict-fr",
        "--json-only",
    ])
    rc = p.main()
    out = capsys.readouterr().out
    report = json.loads(out)
    assert rc == 1


def test_cli_repo_root_missing_returns_two(tmp_path, capsys, monkeypatch):
    """--repo-root pointing at a non-existent dir must exit 2 (filesystem error)."""
    monkeypatch.setattr(sys, "argv", [
        "check_translation_parity.py",
        "--repo-root", str(tmp_path / "nope"),
        "--langs", "en",
        "--json-only",
    ])
    rc = p.main()
    assert rc == 2


def test_discover_pairs_skips_repo_copies_and_vendored_trees(tmp_path):
    """Une paire dans `.worktrees/` (copie du depot) ne doit PAS etre comptee.

    Controle POSITIF d abord : la meme paire, placee dans l arbre source, EST
    vue. Sans cette moitie, le test passerait aussi avec un walk qui ne trouve
    jamais rien — c est la seule facon de distinguer « exclu » de « aveugle ».
    """
    src = tmp_path / "serie" / "N-1.ipynb"
    src.parent.mkdir(parents=True)
    src.write_text("{}", encoding="utf-8")
    src.with_name("N-1_en.ipynb").write_text("{}", encoding="utf-8")

    visible = p.discover_pairs(tmp_path, ["en"])
    assert len(visible) == 1, "controle positif : une paire de l arbre source doit etre vue"

    for skipped in (".worktrees", ".venv", "node_modules", ".lake"):
        copy = tmp_path / skipped / "clone" / "serie" / "N-2.ipynb"
        copy.parent.mkdir(parents=True)
        copy.write_text("{}", encoding="utf-8")
        copy.with_name("N-2_en.ipynb").write_text("{}", encoding="utf-8")

    after = p.discover_pairs(tmp_path, ["en"])
    assert len(after) == 1, (
        f"4 paires ajoutees dans des repertoires exclus ne doivent rien changer, "
        f"vu {len(after)}"
    )


def test_is_scannable_matches_on_relative_parts_only(tmp_path):
    """Un depot dont le CHEMIN PARENT porte un nom exclu reste scannable.

    Regression : un test sur le chemin absolu rendrait invisible tout depot
    situe sous, par ex., `/home/x/venv/CoursIA`.
    """
    root = tmp_path / "venv" / "CoursIA"
    (root / "serie").mkdir(parents=True)
    inside = root / "serie" / "N.ipynb"
    inside.write_text("{}", encoding="utf-8")
    assert p._is_scannable(inside, root) is True
    assert p._is_scannable(root / ".venv" / "x" / "N.ipynb", root) is False


# ---------------------------------------------------------------------------
# Reference — live state (manual)
# ---------------------------------------------------------------------------

# Declared translation-pair count on main. EQ, not a threshold: the test
# reddens in BOTH directions — a count below the declaration means pairs were
# lost, a count above means the perimeter moved without updating this
# declaration. Hold i18n #10038 (decision user 2026-08-12, rollback 2e79bcb77)
# lifted knowingly for the first 2 T4-rendered pairs of #12850 (42e8b2d7c,
# 2026-08-29): GenAI/CaseStudies/Medical-Chatbot/medical_chatbot + GenAI/
# FineTuning/FT-05-ModelMerging-Routing. Each reintroduced pair makes this
# test red until the declaration is updated knowingly — a skipif would
# re-arm silently and a >= 0 threshold would stay green forever.
# 2026-10-03 (#1650 tranche Sector-Momentum, PR #18966, desormais sur main):
# +2 paires T4 — deep_research_optimization + research_robustness
# (examples/Sector-Momentum). Total main : 4.
# 2026-12-21 (#31814 canon QCPartner/QCProjet, serie 4/4) : les deux carnets
# Sector-Momentum portent desormais les noms canon
# QCPartner-01-Deep-Research-Optimization-Python et
# QCPartner-02-Research-Robustness-Python (renommage pur, contenu inchange) --
# le nombre de paires T4 reste 4.
# 2026-10-03 (#1650 tranche XGBoost, PR #18972, desormais sur main): +1 paire T4 --
# kit-transitoire/02-ML-XGBoost/research_en (total main : 5 = 2 base + 2 Sector-Momentum
# #18966 + 1 XGBoost).
# 2026-10-03 (#1650 tranche FT, PR #18968): +2 paires T4 -- FineTuning/
# FT-01-Introduction-FineTuning + FT-03-Supervised-FineTuning. Total apres fusion : 7.
# 2026-10-05 (#1650 tranche FT-02, QLoRA-Quantization): +1 paire T4 --
# FineTuning/FT-02-QLoRA-Quantization. Total apres fusion : 8.
# 2026-10-09 (PR #19996, pli 5 Origami famille 155, #19993): +1 paire --
# jumeau _en d'un carnet Lean : SymbolicAI/Lean/Analyse/ANALYSE-09-Tuilage-Aperiodique-Python_en.
# Ce n'est PAS une paire rendue par T4 : la declaration compte le perimetre
# decouvert par discover_pairs(), pas une famille de rendu. La paire est arrivee
# sur main avec son carnet et sans mettre a jour cette ligne, ce qui a rougi
# `test_full_repo_state_passes_parity` (found 9, declared 8) sur toute PR
# path-filtree scripts/**. Total apres fusion : 9.
# 2026-10-12 (PR #20392, #20184 pli ANALYSE-06 Sensibilite): +1 paire --
# jumeau _en d'un carnet Lean : SymbolicAI/Lean/Analyse/ANALYSE-06-Sensibilite-2026-Lean-Python_en.
# Meme classe que l'entree #19996 ci-dessus : la paire arrive avec son carnet,
# la declaration l'enregistre dans la meme PR (rouge mesure a tete constante,
# 1 failed / 34 passed, avant cet enregistrement). Total apres fusion : 10.
# 2026-10-12 (#1650 tranche Image 01-Foundation PR1, serie Image axe E) : +2
# paires T4 -- Image/01-Foundation/Image-01-1-Generation-Image-Texte-API-Python_en + 01-2-GPT-5-
# Image-Generation_en (37 cellules md traduites, rendu --require-translated
# 0 fallback). Total apres resolution du merge origin/main : 10 + 2 = 12.
# 2026-10-12 (PR #20453, #1650 tranche Fort-Boyard, T4): +1 paire T4 --
# CaseStudies/Fort-Boyard/fort-boyard-python_en (20 cellules md EN rendues
# depuis le CSV, 11 cellules code copiees verbatim, 0 orphelin). Rouge mesure
# a tete constante avant cet enregistrement (1 failed / 34 passed, found 12
# declared 11), meme classe que #19996/#20392. Total apres fusion : 12 + 1 = 13.
# 2026-10-14 (#1650 tranche FT-04, T4): +1 paire T4 -- FineTuning/
# FT-04-RLHF-DPO-Python_en (20 cellules md EN rendues depuis le CSV,
# 12 cellules code copiees verbatim, 0 orphelin). Total apres fusion : 14.
# 2026-10-18 (#1650 tranche research_archive EN, T4): +1 paire T4 --
# QuantConnect/partner-course/examples/Crypto-MultiCanal/research_archive_en
# (35 cellules md EN rendues depuis le CSV, 33 cellules code copiees verbatim,
# 0 orphelin, 0 fallback ; serie non jugee par le nav-chain, aucune entree
# baseline requise -- sortie guard byte-identique a main). Total : 13 + 1 = 14.
# 2026-10-19 (PR #19943, #19898 pli 3 Origami tranches A+B): +1 paire --
# jumeau _en d'un carnet Lean : SymbolicAI/Lean/Analyse/ANALYSE-07-Percolation-Critique-Lean_en.
# Meme classe que #19996/#20392 : la paire est arrivee sur main avec son carnet
# sans mettre a jour cette ligne, ce qui a rougi test_full_repo_state_passes_parity
# (found 14, declared 13) sur main pur et sur toute PR path-filtree scripts/**
# (diagnostic po-2027, dashboard 2026-10-19T06:10Z). Total apres fusion : 13 + 1 = 14.
# 2026-10-20 (#1650 tranche Complexity-03 TimeHierarchy, serie Complexity axe E,
# T3+T4) : +1 paire T4 -- Complexity/Complexity-03-HierarchieTemporelle-Python_en (9 cellules
# md EN remplies dans le CSV puis rendues --require-translated, 6 cellules code
# copiees verbatim, 0 orphelin). Premiere paire de la serie Complexity.
# 2026-10-20 (fusion de origin/main dans feature/1650-ft04-en, PR #20711) : les
# deux entrees ci-dessus sont INDEPENDANTES et s'additionnent -- elles partaient
# toutes deux de 13, chacune ignorant la paire de l'autre : 13 + 1 (FT-04) +
# 1 (ANALYSE-07) = 15. Une fusion qui n'aurait garde qu'un cote aurait rendu 14.
# 2026-10-24 (resolution du conflit sur ce fichier, PR #21509, merge main post-#20711) :
# les deux recits ci-dessus declaraient chacun 17 mais ne comptaient pas le meme
# arbre -- main 17 SANS Complexity-03-HierarchieTemporelle-Python_en, la branche 17 AVEC. La
# paire Complexity/Complexity-03-HierarchieTemporelle-Python_en (#21509) n'est pas sur main :
# l'arbre fusionne porte 17 + 1 = 18. Compte MESURE par
# discover_pairs(repo_root, ["en","ru"]) sur l'arbre fusionne, la constante suit.
# 2026-10-20 (PR #19916, #19908 tranche B pli 2): +1 paire -- jumeau _en du
# carnet Lean natif : SymbolicAI/Lean/Analyse/ANALYSE-06-Sensibilite-2026-Lean_en.
# Meme classe que #19996/#20392/#19943 : la PR ne touchait pas scripts/**, le
# Scripts Tests path-filtre n'a pas tourne, et la garde PR-time #21397
# (check_pair_count_declared.py) n'est cablee dans aucun workflow. Rouge sur main
# pur a 955360bcf0 (found 15, declared 14).
# Fusion des deux : chacun annoncait "14 + 1 = 15" depuis sa propre base ; les
# deux paires coexistent dans l'arbre fusionne, donc 14 + 2 = 16. Compte mesure
# par discover_pairs(repo_root, ["en","ru"]) sur l'arbre fusionne, pas deduit.
# Perimetre declare apres fusion des deux lignees (merge origin/main du 2026-10-22,
# PR #21509). Les deux comptes differaient d'une unite parce qu'ils ne parlaient
# pas du meme arbre : origin/main declare 16 paires -- les 15 de #21296 plus
# research_archive_en (QuantConnect, Crypto-MultiCanal), arrive sur main
# entre-temps -- et cette branche en apporte une de plus,
# Complexity/Complexity-03-HierarchieTemporelle-Python_en. Compte MESURE par
# discover_pairs(repo_root, ["en","ru"]) sur l'arbre fusionne : 17 (rouge
# constate a tete constante : found 17, declared 16, avant cet enregistrement).
# Le jumeau Lean natif ANALYSE-06-Sensibilite-2026-Lean_en ajoute par #19916
# (bump 14->15 par #21535) est deja compris dans les 16 de main, il n'est pas
# recompte ici.
# pur a 955360bcf0 (found 15, declared 14). Total apres fusion : 14 + 1 = 15.
# 2026-10-21 (re-fusion de origin/main dans feature/1650-ft04-en, PR #20711) :
# l'entree ANALYSE-06 (main, #19916) est INDEPENDANTE des deux autres -- les
# trois paires sont distinctes : 13 + 1 (FT-04) + 1 (ANALYSE-07, #19943) +
# 1 (ANALYSE-06, #19916) = 16. Une resolution qui n'aurait garde qu'un cote
# (15) aurait rougi test_full_repo_state_passes_parity (found 16, declared 15),
# classe de rouge deja enregistree trois fois sur main (#19996/#20392/#19943).
# Perimetre declare apres fusion des deux lignees (merge origin/main du 2026-10-20,
# PR #21296) : main declare 15 paires (dont le jumeau Lean natif
# ANALYSE-06-Sensibilite-2026-Lean_en ajoute par #19916, bump 14->15 par #21535),
# et cette branche ajoute une paire de plus -- research_archive_en (QuantConnect,
# Crypto-MultiCanal). Le compte mesure sur l'arbre fusionne est donc 16.
# 2026-10-22 (resolution de conflit sur ce fichier, PR #20711) : les deux
# recits ci-dessus se lisaient tous deux << 16 >> alors que leurs arithmetiques
# ne comptaient pas les memes paires -- chacun ignorait une paire de l'autre
# lignee. Le compte MESURE sur l'arbre fusionne est 17 (test_full_repo_state
# _passes_parity le rend : 'found 17, declared 16'). La constante suit la
# mesure, pas le recit : aucune paire n'est ajoutee par cette fusion.
# 2026-10-24 (PR #22383) : la paire ANALYSE-12 FR/_en est ajoutee par cette PR.
# La constante suit la mesure -- l'arbre au head porte 18 paires `_en` ;
# le bump est conscient (#21391), il accompagne l'ajout, il ne le suit pas.
# 2026-10-26 (PR #21509, resolution du merge) : la paire Complexity-03
# FR/_en est ajoutee par cette branche ; l'arbre fusionne porte 19 paires
# (mesure discover_pairs post-merge), les deux bumps sont conscients.
# 2026-10-29 (rebase de #23156 sur main post-#21509) : +1 paire de plus --
#   ANALYSE-13-Smoothing-Local-Kakeya-Lean-Python_en (#23142). La base ayant pris le
#   bump Complexity-03 (19), l'arbre fusionne porte 19 + 1 = 20. Meme
#   classe que #19996/#20392 : la paire arrivee avec son carnet sans
#   mettre a jour cette ligne a la livraison rougit pair_count_declared
#   (#21391) sur la PR.
# 2026-11-04 : DEUX paires arrivent le meme jour, par deux tranches
#   distinctes, et la fusion les porte toutes les deux -- 21 + 1 + 1 = 23,
#   pas 22. Les deux increments avaient chacun ete ecrits contre un arbre a
#   21 paires, donc chacun concluait 22 : c'est le seul cas ou deux
#   resolutions « justes » separement donnent un compte faux ensemble.
#   Mesure de la fusion (discover_pairs sur l'arbre fusionne) : 23 paires.
#   - tranche axe E de #1650 : Crypto-MultiCanal/research FR/_en (cette
#     branche) ;
#   - tranche T4 FT-06, axe E de #4208 : FT-06-Vision-Language-LoRA-Python_en,
#     dernier carnet de la serie FineTuning sans jumeau EN (les six autres
#     paires de la serie, FT-00c et FT-01 a FT-05, etaient dans les 21).
# 2026-11-09 : +1 paire -- tranche FT-00a de l'axe E de #1650 :
#   FT-00a-LoRA-from-scratch-Python_en (premier des trois carnets de la serie
#   encore sans jumeau : FT-00a, FT-00b, FT-00d ; FT-07 est hors CSV).
#   23 + 1 = 24.
# 2026-11-09 : +1 paire -- tranche FT-00b de l'axe E de #1650 :
#   FT-00b-LoRA-Hyperparams-from-scratch-Python_en (deuxieme des trois carnets
#   encore sans jumeau ; reste FT-00d). 24 + 1 = 25.
# 2026-11-15 : +2 paires -- tranches CaseStudies de l'axe E de #1650 :
#   barbie-schreck_en et receipe_maker_en (les deux seuls carnets CaseStudies
#   encore sans jumeau ; fort-boyard-python et medical_chatbot l'avaient deja).
#   25 + 2 = 27.
# 2026-11-20 (PR #27587, #27477 jalon 2) : +1 paire -- le carnet BusyBeaver de
#   la Greffe A arrive avec son jumeau : Complexity-08f-Independance-Arithmetique
#   -BusyBeaver-Lean-Python_en (deplace en Complexity/ 08f le 2026-11-26, #28790).
#   25 + 1 = 26.
# 2026-11-23 (PR #26765, resolution du merge) : les deux increments avaient
#   ete ecrits contre un arbre a 25 paires ; l'arbre fusionne porte
#   25 + 2 + 1 = 28 (mesure discover_pairs post-merge), comme le 2026-11-04.
# 2026-11-26 (PR #27477 jalon 3) : +1 paire -- le carnet Lean-43 de la Greffe B
#   arrive avec son jumeau : Lean-43-Borne-Couverture-C24-14-4-Lean-Python_en.
#   28 + 1 = 29.
EXPECTED_PAIR_COUNT = 29


def _collect_parity_failures(repo_root: Path,
                             expected_pair_count: int) -> list[str]:
    """#13553 — accumuler compte ET invariants, au lieu de court-circuiter.

    L'ancienne forme (``assert len(pairs) == EXPECTED_PAIR_COUNT`` PUIS la
    boucle d'invariants) rendait un échec unique et rassurant dès que le
    compte dérivait : pytest s'arrête à la première assertion, donc AUCUN
    invariant de contenu n'était évalué. La docstring promettait pourtant
    « Any existing pair ... is still checked against all invariants » —
    faux précisément dans le seul scénario qu'elle anticipe (reprise du
    hold, dérive par construction). Accumulation sans dépendance : chaque
    défaut devient une ligne, l'assert finale les porte toutes.
    """
    pairs = p.discover_pairs(repo_root, ["en", "ru"])
    failures: list[str] = []
    if len(pairs) != expected_pair_count:
        failures.append(
            f"translation pair count drifted from the declared perimeter: "
            f"found {len(pairs)}, declared {expected_pair_count} "
            f"(update EXPECTED_PAIR_COUNT knowingly — hold i18n #10038)"
        )
    for src_path, trd_path, stem, lang in pairs:
        src_cells, src_err = p.load_cells(src_path)
        trd_cells, trd_err = p.load_cells(trd_path)
        if src_err is not None:
            failures.append(f"source unreadable : {src_path} ({src_err})")
            continue
        if trd_err is not None:
            failures.append(f"translation unreadable : {trd_path} ({trd_err})")
            continue
        anomalies = p.check_invariants(src_cells, trd_cells, strict_fr=True)
        blocking = [
            a
            for a in anomalies
            if a.verdict in ("CODE_DRIFT", "STRUCTURE_DRIFT", "OUTPUT_FABRICATED")
        ]
        fr_contam_strict = [a for a in anomalies if a.verdict == "FR_CONTAM"]
        if blocking:
            failures.append(
                f"pair {stem}_{lang} has blocking anomalies : {blocking}"
            )
        if fr_contam_strict:
            failures.append(
                f"pair {stem}_{lang} has FR_CONTAM under strict_fr : {fr_contam_strict}"
            )
    return failures


def test_full_repo_state_passes_parity():
    """Reference test against the live ``xxx_<lang>.ipynb`` artifacts on main.

    This is NOT a hermetic test — it asserts the actual state of the repo
    passes its own parity gate. If this fails, either (a) a translation was
    hand-edited (must re-render via T4), or (b) the parity invariants need
    extending to cover a regression introduced by T4 itself.

    Expected pair count is declared in ``EXPECTED_PAIR_COUNT`` above (hold
    i18n #10038). Any existing pair — including every pair reintroduced after
    the hold lifts — is still checked against all invariants including
    strict-fr (#13553 : l'échec de compte n'éclipse plus les invariants —
    tous les défauts sont rapportés dans le même run).
    """
    repo_root = HERE.parent.parent.parent  # scripts/translation/tests/ → repo root
    failures = _collect_parity_failures(repo_root, EXPECTED_PAIR_COUNT)
    assert failures == [], "\n".join(failures)


# ---------------------------------------------------------------------------
# #13553 — le cliquet de compte ne masque pas les invariants (acceptance)
# ---------------------------------------------------------------------------


def test_13553_count_drift_and_fr_contam_surface_together(tmp_path):
    """Acceptance : compte faux ET FR_CONTAM => LES DEUX dans un seul run.

    Contrôle négatif structurel : sous l'ancienne forme (assert de compte en
    tête), ce test échoue — la ligne FR_CONTAM n'existerait pas dans la
    sortie. C'est la seule façon de distinguer « accumule » de « masque ».
    """
    src = [_md_cell("c1", "# Un titre détaillé\n\nCorps long et riche.")]
    trd = [_md_cell("c1", "# Un titre détaillé\n\nCorps long et riche.")]
    _write_pair(tmp_path, "Drift-Contam", src, trd)
    failures = _collect_parity_failures(tmp_path, expected_pair_count=7)
    assert len(failures) == 2, failures
    assert "declared perimeter" in failures[0]
    assert "FR_CONTAM" in failures[1]


def test_13553_count_drift_alone_still_reddens(tmp_path):
    """Contrôle négatif : une dérive de compte SEULE reste rouge — on
    n'affaiblit pas le cliquet, on l'empêche seulement de masquer."""
    src = [_md_cell("c1", "# Un titre détaillé\n\nCorps long et riche.")]
    trd = [_md_cell("c1", "# A detailed title\n\nLong rich body.")]
    _write_pair(tmp_path, "Clean-Drift", src, trd)
    failures = _collect_parity_failures(tmp_path, expected_pair_count=3)
    assert len(failures) == 1, failures
    assert "declared perimeter" in failures[0]


def test_13553_clean_state_collects_nothing(tmp_path):
    """Compte juste + paire propre => aucune ligne de défaut (comportement
    du test de référence inchangé sur un état sain)."""
    src = [_md_cell("c1", "# Un titre détaillé\n\nCorps long et riche.")]
    trd = [_md_cell("c1", "# A detailed title\n\nLong rich body.")]
    _write_pair(tmp_path, "Clean-01", src, trd)
    failures = _collect_parity_failures(tmp_path, expected_pair_count=1)
    assert failures == []
