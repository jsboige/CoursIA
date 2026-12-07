"""Tests de `coordination/defect_stages.py`, les etages de defaut (#30907).

Le test vit dans `scripts/tests/` -- le dossier joue par la CI
(`scripts-tests.yml`) -- et non dans `scripts/coordination/tests/` : un
dossier de tests que la CI ne collecte pas est un test mort, et la garde
`testpaths vs CI coverage` le refuse (dossier non trie, fichier non
collecte, absents de la baseline d'inventaire).
"""
from __future__ import annotations

import importlib.util
from pathlib import Path

MODULE = Path(__file__).resolve().parents[1] / "coordination" / "defect_stages.py"
SPEC = importlib.util.spec_from_file_location("defect_stages", MODULE)
assert SPEC and SPEC.loader
subject = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(subject)


def test_reserve_signal_is_counted_at_each_named_review_stage():
    pr = {
        "number": 1,
        "title": "sample",
        "mergedAt": "2026-12-01T10:00:00Z",
        "reviews": {"nodes": [
            {"author": {"login": "copilot-pull-request-reviewer"}, "state": "COMMENTED",
             "body": "VERDICT: CONCERNS", "submittedAt": "2026-11-30T10:00:00Z"},
            {"author": {"login": "myia-ai-01"}, "state": "CHANGES_REQUESTED",
             "body": "R1", "submittedAt": "2026-11-30T11:00:00Z"},
            {"author": {"login": "human-reviewer"}, "state": "CHANGES_REQUESTED",
             "body": "Change this", "submittedAt": "2026-11-30T12:00:00Z"},
        ]},
        "comments": {"nodes": []},
    }
    result = subject.classify_pr(pr)
    assert result["defect_signals_by_stage"] == {"bot": 1, "coordinateur": 1}
    assert result["post_merge_rework_signal"] is False


def test_post_merge_reserve_is_counted_as_rework_signal():
    pr = {
        "number": 2,
        "mergedAt": "2026-12-01T10:00:00Z",
        "reviews": {"nodes": []},
        "comments": {"nodes": [
            {"author": {"login": "myia-ai-01"}, "body": "[ACTION] Réserve découverte après merge",
             "createdAt": "2026-12-01T11:00:00Z"},
        ]},
    }
    result = subject.classify_pr(pr)
    assert result["post_merge_rework_signal"] is True


def test_post_merge_noise_and_infrastructure_red_are_not_defect_signals():
    pr = {
        "number": 3,
        "mergedAt": "2026-12-01T10:00:00Z",
        "reviews": {"nodes": [
            {"author": {"login": "myia-ai-01"}, "state": "COMMENTED",
             "body": "[DIAG] Runner timeout; réseau indisponible", "submittedAt": "2026-11-30T09:00:00Z"},
        ]},
        "comments": {"nodes": [
            {"author": {"login": "github-actions[bot]"}, "body": "CI failed: timeout", "createdAt": "2026-12-01T10:30:00Z"},
            {"author": {"login": "myia-ai-01"}, "body": "[ACTION] Runner network timeout rerun", "createdAt": "2026-12-01T10:45:00Z"},
        ]},
    }
    result = subject.classify_pr(pr)
    assert result["defect_signals_by_stage"] == {}
    assert result["post_merge_rework_signal"] is False


def test_measure_refuses_invalid_window_before_network_access(tmp_path: Path):
    try:
        subject.measure(0, tmp_path / "missing.jsonl")
    except ValueError as exc:
        assert "entre 1 et 90" in str(exc)
    else:
        raise AssertionError("zero-day measurement must be rejected")


def test_une_reserve_levee_ne_reste_pas_vivante():
    """Une reserve de bot signalee puis levee : signalee, mais plus vivante."""
    pr = {
        "number": 4,
        "title": "sample",
        "mergedAt": "2026-12-01T10:00:00Z",
        "reviews": {"nodes": [
            {"author": {"login": "clustermanager-myia"}, "state": "COMMENTED",
             "body": "VERDICT: CONCERNS -- R1 non traitee", "submittedAt": "2026-11-30T10:00:00Z"},
        ]},
        "comments": {"nodes": [
            {"author": {"login": "myia-ai-01"}, "body": "[OVERRIDE] lane myia-ai-01:CoursIA -- je leve la reserve R1.",
             "createdAt": "2026-11-30T12:00:00Z"},
        ]},
    }
    result = subject.classify_pr(pr)
    assert result["defect_signals_by_stage"] == {"bot": 1}, "la reserve a bien ete signalee"
    assert result["live_defects_by_stage"] == {}, "la levee annule le signal"


def test_une_reserve_re_apres_une_levee_redevient_vivante():
    pr = {
        "number": 5,
        "title": "sample",
        "mergedAt": "2026-12-01T10:00:00Z",
        "reviews": {"nodes": [
            {"author": {"login": "clustermanager-myia"}, "state": "COMMENTED",
             "body": "VERDICT: CONCERNS -- R1", "submittedAt": "2026-11-30T10:00:00Z"},
        ]},
        "comments": {"nodes": [
            {"author": {"login": "myia-ai-01"}, "body": "[OVERRIDE] lane myia-ai-01:CoursIA -- je leve la reserve R1.",
             "createdAt": "2026-11-30T12:00:00Z"},
            {"author": {"login": "clustermanager-myia"}, "body": "VERDICT: CONCERNS -- R1 reapparait",
             "createdAt": "2026-11-30T13:00:00Z"},
        ]},
    }
    result = subject.classify_pr(pr)
    assert result["live_defects_by_stage"] == {"bot": 1}


def test_la_reserve_de_l_adjoint_est_lue_sur_son_marqueur():
    """Le login est partage : l'etage se lit sur le marqueur du commentaire."""
    pr = {
        "number": 6,
        "title": "sample",
        "mergedAt": "2026-12-01T10:00:00Z",
        "reviews": {"nodes": []},
        "comments": {"nodes": [
            {"author": {"login": "jsboige"},
             "body": "[ADJOINT][ACTION] c0278 -- #30732 R1 : la reserve de bot reste vivante a la tete.",
             "createdAt": "2026-11-30T10:00:00Z"},
        ]},
    }
    result = subject.classify_pr(pr)
    assert result["defect_signals_by_stage"] == {"adjoint": 1}


def test_un_dossier_refuse_par_l_adjoint_est_une_reserve():
    pr = {
        "number": 7,
        "title": "sample",
        "mergedAt": "2026-12-01T10:00:00Z",
        "reviews": {"nodes": []},
        "comments": {"nodes": [
            {"author": {"login": "jsboige"},
             "body": "[CLOSURE PREFLIGHT]\nschema: 1\nverdict: KEEP\nresidue: R1 non traite\n[/CLOSURE PREFLIGHT]",
             "createdAt": "2026-11-30T10:00:00Z"},
        ]},
    }
    result = subject.classify_pr(pr)
    assert result["defect_signals_by_stage"] == {"adjoint": 1}


def test_le_rouge_de_contenu_compte_a_l_etage_organes():
    organ, inherited, infra = subject.classify_journal({
        10: ["combined-tree-red:scripts/tests/test_x.py::test_y"],
    })
    assert list(organ) == [10]
    assert inherited == set()
    assert infra == 0


def test_le_rouge_d_infra_est_exclu_de_l_etage_organes():
    organ, inherited, infra = subject.classify_journal({
        11: ["combined-tree-red:scripts/tests/test_x.py::runner-timeout"],
        12: ["hold:main-red-sentinel sha=abc check=Scripts"],
    })
    assert list(organ) == [], "un rouge d'infra n'est pas un defaut de contenu"
    assert inherited == {12}, "le hold herite de main se compte a part"
    assert infra == 1
