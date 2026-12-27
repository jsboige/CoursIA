"""Tests for scripts/notebook_tools/scan_cell_ordering.py.

Lock in the FP-hardening of the cell-ordering / enchainement scanner (#3240):
legitimate numbering (increment, sub-section open/close, reset-to-1, level-mixed
titles, fenced-code comments, TOC cells) must stay SILENT, while genuine
backwards jumps must be flagged HIGH.
"""

import json
import sys
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from scan_cell_ordering import (  # noqa: E402
    head_tail,
    _lines,
    scan_section_order,
    scan_exercise_order,
    scan_partie_order,
    scan_enchainement,
    scan_consecutive_code,
    scan_interp_output_anchor,
    scan_interp_semantic_orphan,
    scan_notebook,
    find_notebooks,
    main,
)
from scan_class_distance import scan_class_description_distance  # noqa: E402


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _code(source: str) -> dict:
    return {"cell_type": "code", "source": [source], "execution_count": 1, "outputs": []}


def _md(source: str) -> dict:
    return {"cell_type": "markdown", "source": [source]}


def _cats(findings: list[dict]) -> set[str]:
    return {f["category"] for f in findings}


# ---------------------------------------------------------------------------
# _lines / head_tail
# ---------------------------------------------------------------------------

class TestLines:
    def test_drops_fenced_code_block(self):
        src = "## 2. Titre\n```bash\n# 1. step\n# 2. step\n```\nprose"
        lines = _lines(src)
        assert "## 2. Titre" in lines
        assert "# 1. step" not in lines  # inside fence -> dropped
        assert "prose" in lines

    def test_tilde_fence_also_dropped(self):
        src = "intro\n~~~\n# 1. not a header\n~~~\nafter"
        assert "# 1. not a header" not in _lines(src)


class TestHeadTail:
    def test_head_tail_basic(self):
        head, tail = head_tail("line1\nline2\nline3\nline4", n=2)
        assert head == ["line1", "line2"]
        assert tail == ["line3", "line4"]

    def test_skips_blank_lines(self):
        head, tail = head_tail("\n\nfirst\n\nlast\n\n", n=1)
        assert head == ["first"]
        assert tail == ["last"]

    def test_empty_cell_returns_empty(self):
        head, tail = head_tail("   \n\n  ", n=2)
        assert head == []
        assert tail == []


# ---------------------------------------------------------------------------
# scan_section_order
# ---------------------------------------------------------------------------

class TestSectionOrder:
    def test_clean_ascending(self):
        cells = [_md("## 1. A"), _md("## 2. B"), _md("## 3. C")]
        assert scan_section_order(cells) == []

    def test_backwards_jump_flagged_high(self):
        cells = [_md("## 2. B"), _md("## 3. C"), _md("## 2. oops")]
        findings = scan_section_order(cells)
        assert len(findings) == 1
        assert findings[0]["category"] == "SECTION_ORDER"
        assert findings[0]["severity"] == "HIGH"

    def test_subsection_open_and_close_silent(self):
        cells = [_md("## 3. A"), _md("### 3.1 a"), _md("### 3.2 b"), _md("## 4. B")]
        assert scan_section_order(cells) == []

    def test_reset_to_one_is_new_group(self):
        cells = [_md("## 1. A"), _md("## 2. B"), _md("## 1. new part"), _md("## 2. more")]
        assert scan_section_order(cells) == []

    def test_gap_is_low_not_high(self):
        cells = [_md("## 1. A"), _md("## 3. C")]
        findings = scan_section_order(cells)
        assert len(findings) == 1
        assert findings[0]["category"] == "SECTION_GAP"
        assert findings[0]["severity"] == "LOW"

    def test_level_mixed_title_not_a_regression(self):
        # "# 13." is the notebook H1 series title; "## 0.", "## 1." are H2 sections.
        cells = [_md("# 13. Series Title"), _md("## 0. Setup"), _md("## 1. First")]
        assert scan_section_order(cells) == []

    def test_fenced_bash_comments_not_headers(self):
        cells = [
            _md("## 2. Install\n```bash\n# 1. apt update\n# 4. done\n```"),
            _md("## 3. Next"),
        ]
        assert scan_section_order(cells) == []


# ---------------------------------------------------------------------------
# scan_exercise_order
# ---------------------------------------------------------------------------

class TestExerciseOrder:
    def test_clean_ascending(self):
        cells = [_md("### Exercice 1 : a"), _md("### Exercice 2 : b"), _md("### Exercice 3 : c")]
        assert scan_exercise_order(cells) == []

    def test_backwards_flagged_high(self):
        cells = [_md("### Exercice 1 : a"), _md("### Exercice 3 : c"), _md("### Exercice 2 : b")]
        findings = scan_exercise_order(cells)
        assert len(findings) == 1
        assert findings[0]["category"] == "EXERCISE_ORDER"
        assert findings[0]["severity"] == "HIGH"

    def test_toc_cell_skipped(self):
        # A single cell listing >=2 labels = overview/TOC -> not a sequence point.
        cells = [
            _md("## Sommaire\n- Exercice 2 : a\n- Exercice 3 : b\n- Exercice 4 : c"),
            _md("### Exercice 2 : a"),
            _md("### Exercice 3 : b"),
            _md("### Exercice 4 : c"),
        ]
        assert scan_exercise_order(cells) == []

    def test_prose_mention_not_counted(self):
        # "exercice 3" buried in an Indice line must NOT be taken for a label.
        cells = [
            _md("### Exercice 1 : a"),
            _md("### Exercice 2 : b\n**Indice** : revoyez l'exercice 3 plus loin."),
            _md("### Exercice 3 : c"),
        ]
        assert scan_exercise_order(cells) == []

    def test_exercices_and_exemples_separate_sequences(self):
        cells = [
            _md("### Exemple 1 : guided"),
            _md("### Exercice 1 : todo"),
            _md("### Exemple 2 : guided"),
            _md("### Exercice 2 : todo"),
        ]
        assert scan_exercise_order(cells) == []


# ---------------------------------------------------------------------------
# scan_partie_order
# ---------------------------------------------------------------------------

class TestPartieOrder:
    def test_clean_ascending(self):
        cells = [_md("## Partie 1 : A"), _md("## Partie 2 : B"), _md("## Partie 3 : C")]
        assert scan_partie_order(cells) == []

    def test_backwards_flagged_high(self):
        # QC-Py-28 pattern: Partie 7 -> 6 -> 5 (global reversal).
        cells = [_md("## Partie 7 : A"), _md("## Partie 6 : B"), _md("## Partie 5 : C")]
        findings = scan_partie_order(cells)
        assert len(findings) == 2
        assert all(f["category"] == "PARTIE_ORDER" for f in findings)
        assert all(f["severity"] == "HIGH" for f in findings)

    def test_first_backwards_finding_message(self):
        cells = [_md("## Partie 3 : A"), _md("## Partie 2 : B")]
        findings = scan_partie_order(cells)
        assert len(findings) == 1
        assert findings[0]["cell_index"] == 1
        assert "Partie 2 appears after Partie 3" in findings[0]["message"]

    def test_reset_to_one_is_new_group(self):
        # A second numbering block restarting at 1 is legitimate, not a regression.
        cells = [
            _md("## Partie 1 : A"),
            _md("## Partie 2 : B"),
            _md("## Partie 1 : C"),
            _md("## Partie 2 : D"),
        ]
        assert scan_partie_order(cells) == []

    def test_prose_mention_not_counted(self):
        # A "Partie 3" in prose (not a header) must NOT set the running max,
        # or a later legitimate "Partie 2" would be falsely flagged.
        cells = [
            _md("## Partie 1 : A"),
            _md("Comme vu precedemment, la Partie 3 fait reference a ceci."),
            _md("## Partie 2 : B"),
        ]
        assert scan_partie_order(cells) == []

    def test_star_rule_prefix_header_matched(self):
        # QC-Py-28 pattern: "***\n\n## Partie N" -- header on the 3rd line.
        cells = [_md("***\n\n## Partie 7 : A"), _md("***\n\n## Partie 6 : B")]
        findings = scan_partie_order(cells)
        assert len(findings) == 1
        assert findings[0]["cell_index"] == 1

    def test_fenced_code_not_a_header(self):
        cells = [
            _md("## Partie 1 : A\n```python\n# Partie 5 : fake\n```"),
            _md("## Partie 2 : B"),
        ]
        assert scan_partie_order(cells) == []


# ---------------------------------------------------------------------------
# scan_enchainement
# ---------------------------------------------------------------------------

class TestEnchainement:
    def test_dangling_intro_flagged(self):
        cells = [_md("Voici le code ci-dessous :"), _md("not code")]
        findings = scan_enchainement(cells)
        assert "DANGLING_INTRO" in _cats(findings)

    def test_announce_then_code_is_fine(self):
        cells = [_md("Voici le code ci-dessous :"), _code("x = 1")]
        assert "DANGLING_INTRO" not in _cats(scan_enchainement(cells))

    def test_imperative_without_colon_no_codenoun_silent(self):
        # General prose with an imperative verb but no colon and no code-noun.
        cells = [_md("Nous implementons les concepts a la main."), _md("more prose")]
        assert "DANGLING_INTRO" not in _cats(scan_enchainement(cells))

    def test_interp_before_code_flagged(self):
        cells = [_md("On observe que la perte diminue."), _code("plot(loss)")]
        findings = scan_enchainement(cells)
        assert "INTERP_BEFORE_CODE" in _cats(findings)

    def test_interp_after_code_is_fine(self):
        cells = [_code("plot(loss)"), _md("On observe que la perte diminue.")]
        assert "INTERP_BEFORE_CODE" not in _cats(scan_enchainement(cells))


# ---------------------------------------------------------------------------
# scan_consecutive_code
# ---------------------------------------------------------------------------

class TestConsecutiveCode:
    def test_three_or_fewer_ok(self):
        cells = [_code("a"), _code("b"), _code("c")]
        assert scan_consecutive_code(cells) == []

    def test_more_than_threshold_flagged_low(self):
        cells = [_code("a"), _code("b"), _code("c"), _code("d")]
        findings = scan_consecutive_code(cells)
        assert len(findings) == 1
        assert findings[0]["category"] == "CONSECUTIVE_CODE"
        assert findings[0]["severity"] == "LOW"

    def test_markdown_resets_streak(self):
        cells = [_code("a"), _code("b"), _md("break"), _code("c"), _code("d")]
        assert scan_consecutive_code(cells) == []


# ---------------------------------------------------------------------------
# scan_notebook (file level)
# ---------------------------------------------------------------------------

class TestScanNotebook:
    def test_clean_notebook(self, tmp_path):
        p = tmp_path / "clean.ipynb"
        nb = {"cells": [_md("## 1. A"), _code("x = 1"), _md("## 2. B")],
              "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
        p.write_text(json.dumps(nb), encoding="utf-8")
        assert scan_notebook(p)["findings"] == []

    def test_backwards_notebook_flagged(self, tmp_path):
        p = tmp_path / "bad.ipynb"
        nb = {"cells": [_md("## 2. A"), _md("## 3. B"), _md("## 2. oops")],
              "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
        p.write_text(json.dumps(nb), encoding="utf-8")
        findings = scan_notebook(p)["findings"]
        assert any(f["category"] == "SECTION_ORDER" for f in findings)

    def test_invalid_json_returns_error(self, tmp_path):
        p = tmp_path / "broken.ipynb"
        p.write_text("{not valid json", encoding="utf-8")
        result = scan_notebook(p)
        assert "error" in result
        assert result["findings"] == []


# ---------------------------------------------------------------------------
# find_notebooks SKIP_DIRS guard (#8858-class)
# ---------------------------------------------------------------------------

class TestFindNotebooksSkipdirParent:
    """``find_notebooks`` must NOT be silenced when the repo is cloned under
    a parent whose name is in ``EXCLUDE_DIRS``.

    ``NOTEBOOKS_DIR`` is absolute and ``find_notebooks`` walks it with
    ``root.rglob`` (absolute paths), then filters ``EXCLUDE_DIRS`` on
    ``p.parts`` (absolute components). A checkout cloned under e.g.
    ``archive/`` would match every path and silence the whole scan — worse
    than a false positive for a cell-ordering CI guard.
    """

    def test_find_notebooks_under_archive_parent_not_silenced(self, tmp_path):
        import scan_cell_ordering as sco
        nb_root = tmp_path / "archive" / "repo" / "MyIA.AI.Notebooks"
        nb_root.mkdir(parents=True)
        (nb_root / "nb.ipynb").write_text("{}", encoding="utf-8")
        with patch.object(sco, "NOTEBOOKS_DIR", nb_root):
            found = sco.find_notebooks()
        assert [p.name for p in found] == ["nb.ipynb"]


# ---------------------------------------------------------------------------
# INTERP_BEFORE_CODE recognition of #10488 canonical headers (#10678)
# ---------------------------------------------------------------------------

class TestInterpHeaderRecognition:
    """The density-enrichment Epic #10488 introduced canonical interpretation
    headers ('### Lecture du résultat : …', '### Interprétation : …'). These
    must be recognised by the structural INTERP_BEFORE_CODE check (a header
    interp that precedes its code is misplaced), with ZERO false positives on
    a correctly-placed header (it follows the code). The semantic
    'wrong-code-anchor' case is deliberately NOT auto-detected (see
    scan_interp_output_anchor, a triage tool with ~99% FP)."""

    def test_lecture_header_before_code_flagged(self):
        cells = [
            _md("### Lecture du résultat : données\nL'output montre 8 obs."),
            _code("n_users = 4"),
        ]
        cats = _cats(scan_enchainement(cells))
        assert "INTERP_BEFORE_CODE" in cats

    def test_interpretation_header_before_code_flagged(self):
        cells = [
            _md("### Interprétation : le diagnostic\nLe score 0.89."),
            _code("compute()"),
        ]
        cats = _cats(scan_enchainement(cells))
        assert "INTERP_BEFORE_CODE" in cats

    def test_header_after_code_not_flagged(self):
        # Correctly placed: header follows the code output -> zero FP.
        cells = [
            _code("n_users = 4"),
            _md("### Lecture du résultat : données\nL'output montre 8 obs."),
        ]
        cats = _cats(scan_enchainement(cells))
        assert "INTERP_BEFORE_CODE" not in cats


class TestInterpOutputAnchorTriage:
    """scan_interp_output_anchor is an opt-in TRIAGE helper (NOT a CI gate).
    It flags a canonical interp header whose cited decimal score is absent from
    the adjacent code output. Measured ~99% FP on real notebooks (cited
    decimals live in plots/DataFrames/neighbours), so it is never wired into
    scan_notebook by default -- these tests lock the mechanics only."""

    def _nb_with_exec(self, cells):
        # ensure code cells carry non-trivial output (> _MIN_OUTPUT_LEN) so the
        # anchor check does not skip on "too-small output". _code() defaults
        # outputs to [], so override with a substantial filler when absent/empty.
        out = [{"text": "x " * 80}]
        return [{"cell_type": c["cell_type"],
                 "source": c.get("source", []),
                 "execution_count": c.get("execution_count", 1),
                 "outputs": c.get("outputs") or out}
                if c["cell_type"] == "code" else
                {"cell_type": "markdown", "source": c.get("source", [])}
                for c in cells]

    def test_mismatched_anchor_flagged(self):
        # Interp cites 3.192 but the adjacent (wrong) code output has no such decimal.
        # Realistic order: [code, interp] -- the interp follows (the wrong) code.
        cells = self._nb_with_exec([
            _code("define_model()"),  # output default filler, no 3.192
            _md("### Lecture du résultat : score\nLe score est 3.192."),
        ])
        cats = _cats(scan_interp_output_anchor(cells))
        assert "INTERP_OUTPUT_MISMATCH" in cats

    def test_anchored_score_not_flagged(self):
        # Interp cites 3.192 AND the adjacent code output contains 3.192 -> OK.
        cells = [
            {"cell_type": "code", "source": ["score = predict()"],
             "execution_count": 1, "outputs": [{"text": "score = 3.192 " + "x " * 70}]},
            {"cell_type": "markdown", "source": ["### Lecture du résultat : score\nLe score est 3.192."]},
        ]
        cats = _cats(scan_interp_output_anchor(cells))
        assert "INTERP_OUTPUT_MISMATCH" not in cats

    def test_conceptual_interp_not_flagged(self):
        # No decimal cited -> cannot anchor -> skipped (precision-first).
        cells = self._nb_with_exec([
            _code("compute()"),
            _md("### Lecture du résultat : diagnostic\nLa leçon est conceptuelle."),
        ])
        cats = _cats(scan_interp_output_anchor(cells))
        assert "INTERP_OUTPUT_MISMATCH" not in cats

    def test_version_triple_not_treated_as_score(self):
        # "0.8.28" must not yield "8.28" as a measured-score candidate.
        cells = self._nb_with_exec([
            _code("compile()"),
            _md("### Lecture du résultat : pragma\nSolidity ^0.8.28."),
        ])
        cats = _cats(scan_interp_output_anchor(cells))
        assert "INTERP_OUTPUT_MISMATCH" not in cats


# ---------------------------------------------------------------------------
# INTERP_SEMANTIC_ORPHAN triage (#10678, port of _scan_interp_orphans.py c.240)
# ---------------------------------------------------------------------------

class TestInterpSemanticOrphan:
    """scan_interp_semantic_orphan is an opt-in TRIAGE helper (NOT a CI gate),
    same contract as scan_interp_output_anchor. It flags an interp cell whose
    significant tokens (<2 shared) do not overlap the code cell immediately
    above -- i.e. it likely comments an EARLIER code cell (the c.237 blind
    spot). Measured 100% FP on origin/main (2026-08-15, 0/25 on a 25-sample of
    117 candidates): a legitimately-placed interp almost always shares <2
    tokens with the code above it. These tests lock the mechanics only."""

    def test_shared_tokens_not_flagged(self):
        # Interp reuses two identifiers from the code above -> LEGIT, silent.
        cells = [
            _code("weights = fit_model(X)\nprint(metrics_report)"),
            _md("### Interprétation : les weights du metrics_report confirment la convergence."),
        ]
        assert _cats(scan_interp_semantic_orphan(cells)) == set()

    def test_no_overlap_flagged(self):
        # Interp talks about trading, code builds a DataFrame -> candidate orphan.
        cells = [
            _code("df = load_data()\ndf.head()"),
            _md("### Interprétation : la stratégie de trading surpasse la baseline."),
        ]
        cats = _cats(scan_interp_semantic_orphan(cells))
        assert "INTERP_SEMANTIC_ORPHAN" in cats

    def test_vacuous_interp_accepted(self):
        # Stopwords only (after accent folding) -> no signal -> accepted.
        cells = [
            _code("compute()"),
            _md("### Interprétation : la figure montre les données."),
        ]
        assert _cats(scan_interp_semantic_orphan(cells)) == set()

    def test_no_code_above_skipped(self):
        # Interp sits before any code cell -> out of scope, silent.
        cells = [
            _md("## 1. Introduction"),
            _md("### Interprétation : trading strategie."),
        ]
        assert _cats(scan_interp_semantic_orphan(cells)) == set()

    def test_non_interp_markdown_ignored(self):
        # Plain prose with no interp header/opener is not a candidate at all.
        cells = [
            _code("x = 1"),
            _md("Ce paragraphe introduit la suite."),
        ]
        assert _cats(scan_interp_semantic_orphan(cells)) == set()




class TestClassDescriptionDistance:
    """scan_class_description_distance is an opt-in TRIAGE helper (#29923),
    never part of scan_notebook's default pipeline nor of the exit code."""

    def test_qcpy10_pattern_flagged(self):
        # Mirrors QC-Py-10 at aed1600cf83: two descriptions stacked before a
        # code cell that defines another class, their own classes far below.
        cells = [
            _code("import numpy as np"),
            _md("La classe `FixedFractional` dimensionne la position."),
            _code("class FixedFractional(QCAlgorithm):\n    pass"),
            _md("### Kelly\n\nL'algorithme `KellySizing` ajuste la fraction."),
            _md("### Stops\n\nLa classe `StopLossTypes` compare trois stops."),
            _code("class Unrelated:\n    pass"),
            _md("Transition."),
            _code("class KellySizing(QCAlgorithm):\n    pass"),
            _code("x = 1"),
            _code("class StopLossTypes(QCAlgorithm):\n    pass"),
        ]
        found = scan_class_description_distance(cells)
        assert [f["cell_index"] for f in found] == [3, 4]
        assert {f["category"] for f in found} == {"CLASS_DESC_DISTANT"}
        assert "`KellySizing`" in found[0]["message"]
        assert "cell #7" in found[0]["message"]

    def test_description_next_to_its_class_is_clean(self):
        # Negative control: each description sits right before (or right
        # after) the code cell that defines its class.
        cells = [
            _code("import numpy as np"),
            _md("La classe `Alpha` calcule le signal."),
            _code("class Alpha:\n    pass"),
            _md("Lecture : `Alpha` rend un score par actif."),
            _md("La classe `Beta` dimensionne."),
            _code("class Beta(Alpha):\n    pass"),
        ]
        assert scan_class_description_distance(cells) == []

    def test_backward_recall_is_clean(self):
        # A later cell recalling a class already defined is legitimate.
        cells = [
            _code("class Gamma:\n    pass"),
            _code("y = 2"),
            _code("z = 3"),
            _md("Comme `Gamma` plus haut, la suite reprend le meme schema."),
            _code("w = 4"),
        ]
        assert scan_class_description_distance(cells) == []

    def test_mixed_recall_and_forward_is_clean(self):
        # Naming both a class already seen and one to come reads as a bridge.
        cells = [
            _code("class Old:\n    pass"),
            _code("a = 1"),
            _md("Apres `Old`, la classe `New` generalise."),
            _code("b = 2"),
            _code("class New(Old):\n    pass"),
        ]
        assert scan_class_description_distance(cells) == []

    def test_introduction_before_any_code_is_clean(self):
        cells = [
            _md("# Carnet\n\nOn construit `Engine`, puis on le teste."),
            _code("import os"),
            _code("v = 1"),
            _code("class Engine:\n    pass"),
        ]
        assert scan_class_description_distance(cells) == []

    def test_severity_grows_with_distance(self):
        near = [_code("p = 0"), _md("La classe `Near` arrive."), _code("q = 1"),
                _code("class Near:\n    pass")]
        far = [_code("p = 0"), _md("La classe `Far` arrive."), _code("q = 1")]
        far += [_code(f"r{k} = {k}") for k in range(10)]
        far += [_code("class Far:\n    pass")]
        assert scan_class_description_distance(near)[0]["severity"] == "LOW"
        assert scan_class_description_distance(far)[0]["severity"] == "MED"

    def test_fenced_mentions_and_non_classes_ignored(self):
        cells = [
            _code("def helper():\n    return 1"),
            _md("```python\nobj = `Hidden`\n```\n\nUne fonction `helper`."),
            _code("s = 1"),
            _code("class Hidden:\n    pass"),
        ]
        assert scan_class_description_distance(cells) == []

    def test_not_in_default_pipeline(self, tmp_path):
        nb = {"cells": [
            _code("p = 0"), _md("La classe `Late` arrive."), _code("q = 1"),
            _code("class Late:\n    pass"),
        ], "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
        path = tmp_path / "nb.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        assert "CLASS_DESC_DISTANT" not in _cats(scan_notebook(path)["findings"])

    def test_cli_flag_never_changes_exit_code(self, tmp_path, capsys):
        nb = {"cells": [
            _code("p = 0"), _md("La classe `Late` arrive."), _code("q = 1"),
            _code("class Late:\n    pass"),
        ], "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
        path = tmp_path / "nb.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        rc = main([str(path), "--check-class-distance", "--fail-on", "LOW"])
        assert rc == 0
        assert "CLASS_DESC_DISTANT: 1 candidate(s)" in capsys.readouterr().out
