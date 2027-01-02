"""Tests de `coordination/defect_stages.py`, les etages de defaut (#30907).

Le test vit dans `scripts/tests/` -- le dossier joue par la CI
(`scripts-tests.yml`) -- et non dans `scripts/coordination/tests/` : un
dossier de tests que la CI ne collecte pas est un test mort, et la garde
`testpaths vs CI coverage` le refuse (dossier non trie, fichier non
collecte, absents de la baseline d'inventaire).
"""
from __future__ import annotations

import importlib.util
import json
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

MODULE = Path(__file__).resolve().parents[1] / "coordination" / "defect_stages.py"
SPEC = importlib.util.spec_from_file_location("defect_stages", MODULE)
assert SPEC and SPEC.loader
subject = importlib.util.module_from_spec(SPEC)
# Enregistre le module avant execution : le gel d'horloge (freezeclock)
# recalibre les liaisons `datetime` des modules de sys.modules a la
# fin de la collecte ; sans enregistrement, `subject` lit l'horloge
# reelle pendant que le test lit l'horloge gelee (#36374).
sys.modules["defect_stages"] = subject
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


# ---------------------------------------------------------------------------
# La reprise par une PR CORRECTIVE (#30907) -- correlation par fichier
# ---------------------------------------------------------------------------

#: Reference de la fenetre : une PR fusionnee le 1er decembre 2026.
_REF = datetime(2026, 12, 1, tzinfo=timezone.utc)


def _record(number, when, files, is_correction=False, truncated=False):
    """Un enregistrement de PR fusionnee, comme l'organe les construit."""
    return {"number": number, "merged_at": when, "files": files,
            "files_truncated": truncated, "is_correction": is_correction}


def test_une_corrective_touchant_un_fichier_dans_la_fenetre_est_une_reprise():
    origine = _record(10, _REF, ("scripts/ci/a.py",))
    corrective = _record(11, _REF + timedelta(days=2), ("scripts/ci/a.py",), is_correction=True)
    resultat = subject.correlate_corrections([origine, corrective], _REF + timedelta(days=30))
    assert resultat["originals_observed"] == 1
    assert resultat["originals_reworked"] == 1
    assert len(resultat["relations"]) == 1
    assert resultat["relations"][0]["files"] == ["scripts/ci/a.py"]


def test_une_corrective_au_dela_de_la_fenetre_nest_pas_une_reprise():
    origine = _record(10, _REF, ("scripts/ci/a.py",))
    corrective = _record(11, _REF + timedelta(days=8), ("scripts/ci/a.py",), is_correction=True)
    resultat = subject.correlate_corrections([origine, corrective], _REF + timedelta(days=30))
    assert resultat["relations"] == []
    assert resultat["originals_reworked"] == 0
    assert resultat["originals_observed"] == 1, "l'origine reste observable"


def test_une_corrective_touchant_un_autre_fichier_nest_pas_une_reprise():
    origine = _record(10, _REF, ("scripts/ci/a.py",))
    corrective = _record(11, _REF + timedelta(days=1), ("scripts/ci/b.py",), is_correction=True)
    resultat = subject.correlate_corrections([origine, corrective], _REF + timedelta(days=30))
    assert resultat["relations"] == []


def test_une_pr_non_corrective_touchant_le_meme_fichier_nest_pas_une_reprise():
    """Seule une PR CORRECTIVE reprend une autre PR : le type se lit sur le titre."""
    origine = _record(10, _REF, ("scripts/ci/a.py",))
    neutre = _record(11, _REF + timedelta(days=1), ("scripts/ci/a.py",))
    resultat = subject.correlate_corrections([origine, neutre], _REF + timedelta(days=30))
    assert resultat["relations"] == [], "une PR de feature n'est pas une reprise"


def test_une_corrective_touchant_plusieurs_fichiers_compte_une_fois():
    origine = _record(10, _REF, ("scripts/ci/a.py", "scripts/ci/b.py"))
    corrective = _record(11, _REF + timedelta(days=1),
                         ("scripts/ci/a.py", "scripts/ci/b.py"), is_correction=True)
    resultat = subject.correlate_corrections([origine, corrective], _REF + timedelta(days=30))
    assert len(resultat["relations"]) == 1, "une relation par couple origine/corrective"
    assert resultat["relations"][0]["files"] == ["scripts/ci/a.py", "scripts/ci/b.py"]
    assert resultat["originals_reworked"] == 1


def test_une_origine_reprise_par_deux_correctives_compte_une_fois():
    origine = _record(10, _REF, ("scripts/ci/a.py",))
    premiere = _record(11, _REF + timedelta(days=1), ("scripts/ci/a.py",), is_correction=True)
    seconde = _record(12, _REF + timedelta(days=2), ("scripts/ci/a.py",), is_correction=True)
    resultat = subject.correlate_corrections([origine, premiere, seconde],
                                             _REF + timedelta(days=30))
    assert len(resultat["relations"]) == 2, "deux relations, mais une seule origine reprise"
    assert resultat["originals_reworked"] == 1


def test_une_fenetre_censuree_sort_du_denominateur():
    """Une origine fusionnee trop recemment : sa fenetre n'est pas complete."""
    recente = _record(20, _REF, ("scripts/ci/a.py",))
    corrective = _record(21, _REF + timedelta(days=1), ("scripts/ci/a.py",), is_correction=True)
    resultat = subject.correlate_corrections([recente, corrective], _REF + timedelta(days=3))
    assert resultat["censored_windows"] == [20]
    assert resultat["originals_observed"] == 0, "une fenetre censuree n'est pas un zero"
    assert resultat["fraction"] is None


def test_un_jeu_de_fichiers_inconnu_sort_du_denominateur():
    origine = _record(30, _REF, None)
    corrective = _record(31, _REF + timedelta(days=1), ("scripts/ci/a.py",), is_correction=True)
    resultat = subject.correlate_corrections([origine, corrective], _REF + timedelta(days=30))
    assert resultat["unknown_file_sets"] == [30]
    assert resultat["originals_observed"] == 0


def test_un_jeu_de_fichiers_tronque_sort_du_denominateur():
    origine = _record(32, _REF, ("scripts/ci/a.py",), truncated=True)
    corrective = _record(33, _REF + timedelta(days=1), ("scripts/ci/a.py",), is_correction=True)
    resultat = subject.correlate_corrections([origine, corrective], _REF + timedelta(days=30))
    assert resultat["unknown_file_sets"] == [32]
    assert resultat["originals_observed"] == 0


def test_une_corrective_a_jeu_de_fichiers_inconnu_ne_produit_pas_de_relation():
    origine = _record(40, _REF, ("scripts/ci/a.py",))
    corrective = _record(41, _REF + timedelta(days=1), None, is_correction=True)
    resultat = subject.correlate_corrections([origine, corrective], _REF + timedelta(days=30))
    assert resultat["relations"] == [], "un chevauchement non demontrable n'est pas une relation"
    assert 41 in resultat["unknown_file_sets"]


def test_le_format_de_ligne_nome_les_fichiers_et_le_delai():
    origine = _record(50, _REF, ("scripts/ci/a.py",))
    corrective = _record(51, _REF + timedelta(days=2), ("scripts/ci/a.py",), is_correction=True)
    resultat = subject.correlate_corrections([origine, corrective], _REF + timedelta(days=30))
    assert resultat["lines"] == ["#50 <- #51 (1 fichier : scripts/ci/a.py) ; +2 j"]


def test_le_type_correctif_se_lit_sur_le_titre():
    assert subject.is_correction_pr("fix(ci,#123): un correctif") is True
    assert subject.is_correction_pr("Revert \"fix(ci,#123)\"") is True
    assert subject.is_correction_pr("Refactor(scripts): une reprise de forme") is False
    assert subject.is_correction_pr("Add(docs,#1): du neuf") is False


def test_le_body_du_revert_est_reconnu():
    assert subject.is_correction_pr("docs: retour arriere", "This reverts commit abc123.") is True


def test_le_champ_post_merge_followup_prs_est_renseigne():
    origine = _record(60, _REF, ("scripts/ci/a.py",))
    corrective = _record(61, _REF + timedelta(days=1), ("scripts/ci/a.py",), is_correction=True)
    correlation = subject.correlate_corrections([origine, corrective], _REF + timedelta(days=30))
    rows = [{"number": 60}, {"number": 61}]
    subject.attach_followups(rows, correlation)
    assert rows[0]["post_merge_followup_prs"] == [61]
    assert rows[1]["post_merge_followup_prs"] == []


def test_un_incident_de_passerelle_est_rejoue(monkeypatch):
    """Un 502 est TRANSITIF : l'appel est rejoue, la mesure n'est pas perdue."""
    appels = []

    def _faux_run(args, env=None):
        appels.append(args)
        if len(appels) == 1:
            raise RuntimeError("gh: HTTP 502")
        return "{\"data\": {}}"

    monkeypatch.setattr(subject, "_run", _faux_run)
    monkeypatch.setattr(subject, "SEARCH_RETRY_PAUSE_SECONDS", 0.0)
    monkeypatch.setattr(subject, "SEARCH_MIN_INTERVAL_SECONDS", 0.0)
    sortie = subject._run_search(["gh", "api"], {})
    assert sortie == "{\"data\": {}}"
    assert len(appels) == 2


def test_une_reponse_tronquee_est_rejouee(monkeypatch):
    """Un corps HTTP coupe est TRANSITIF : la mesure se rejoue.

    La signature vient de Go : `gh` est ecrit en Go et son decodeur dit
    "unexpected end of JSON input" quand le corps recu s'arrete au milieu.
    Le module `json` de Python n'ecrit jamais cette phrase -- la chaine est
    dans le binaire `gh`, absente de `json/*.py`. Sans elle dans les
    marqueurs transitoires, une reponse tronquee tuait la mesure entiere
    (sortie 2, defauts non mesures) au lieu de rejouer l'appel.
    """
    appels = []

    def _faux_run(args, env=None):
        appels.append(args)
        if len(appels) == 1:
            raise RuntimeError("gh: unexpected end of JSON input")
        return "{\"data\": {}}"

    monkeypatch.setattr(subject, "_run", _faux_run)
    monkeypatch.setattr(subject, "SEARCH_RETRY_PAUSE_SECONDS", 0.0)
    monkeypatch.setattr(subject, "SEARCH_MIN_INTERVAL_SECONDS", 0.0)
    sortie = subject._run_search(["gh", "api"], {})
    assert sortie == "{\"data\": {}}"
    assert len(appels) == 2


def test_une_erreur_de_lecture_du_pool_est_consignee(monkeypatch):
    """Le lecteur SECONDAIRE ne fait pas perdre la mesure principale."""
    def _faux_fetch(*args, **kwargs):
        raise RuntimeError("gh: HTTP 502")

    monkeypatch.setattr(subject.pool_review_verdicts, "fetch_pool", _faux_fetch)
    monkeypatch.setattr(subject, "SEARCH_RETRY_PAUSE_SECONDS", 0.0)
    resultat = subject._read_pool_verdicts()
    assert resultat["complete"] is False
    assert "502" in resultat["error"]


def test_relations_censurees_distinctes_et_jeux_inconnus_independants():
    now = _REF + timedelta(days=10)
    records = [
        _record(1, _REF, ("a",)),
        _record(2, _REF + timedelta(days=5), ("b",)),
        _record(3, _REF + timedelta(days=6), None),
        _record(4, _REF + timedelta(days=1), ("a",), True),
        _record(5, _REF + timedelta(days=6), ("b",), True),
        _record(6, _REF + timedelta(days=7), ("b",), True),
        _record(7, _REF + timedelta(days=11), ("b",), True),
    ]
    result = subject.correlate_corrections(records, now)
    assert result["originals_observed"] == result["originals_reworked"] == 1
    assert result["fraction"] == 1
    assert result["censored_windows"] == [2, 3]
    assert result["unknown_file_sets"] == [3]
    assert [(r["origin"], r["correction"]) for r in result["censored_relations"]] == [(2, 5), (2, 6)]
    assert len(result["censored_lines"]) == 2
    rows = [{"number": 1}, {"number": 2}]
    subject.attach_followups(rows, result)
    assert rows[0]["post_merge_followup_prs"] == [4]
    assert rows[1]["post_merge_followup_prs"] == []


def test_cli_7_et_14_jours_sur_donnees_github_simulees(monkeypatch, tmp_path, capsys):
    now = datetime.now(timezone.utc)
    # measure transmet son identité aux lecteurs. Rétablir celle du processus après le test.
    monkeypatch.setenv("GH_TOKEN", "simule")
    monkeypatch.setattr(subject, "_CURRENT_ENV", {})

    def pr(number, days, title, files):
        return {"number": number, "title": title, "mergedAt": (now - timedelta(days=days)).isoformat(),
                "_files": files, "reviews": {"nodes": []}, "comments": {"nodes": []}}

    all_prs = [
        pr(1, 10, "Add: ancien", ["a"]), pr(2, 5, "Add: recent", ["b"]),
        pr(3, 4, "fix: recent", ["b"]), pr(4, 9, "fix: ancien", ["a"]),
        pr(5, 2, "revert: autre reprise", ["b"]),
    ]
    monkeypatch.setattr(subject, "_gh_env", lambda: {"GH_TOKEN": "simule"})
    monkeypatch.setattr(subject, "_read_seat_production", lambda *args: {})
    monkeypatch.setattr(subject, "_read_pool_verdicts", lambda: {})
    monkeypatch.setattr(subject, "fetch_closed_prs", lambda since, until, env: [
        p for p in all_prs if subject._utc(p["mergedAt"]) >= subject._utc(since)])
    journal = str(tmp_path / "absent")
    assert subject.main(["--json", "--journal", journal]) == 0
    seven = json.loads(capsys.readouterr().out)
    assert seven["window_utc"]["days"] == 7
    assert seven["post_merge_correction"]["fraction"] is None
    assert "PR reprises après fusion 1 dont 1 à suivi incomplet" in seven["summary_line"]
    assert "taux à 7 j indisponible" in seven["summary_line"]
    assert "journal absent" in seven["summary_line"]
    assert len(seven["post_merge_correction"]["censored_relations"]) == 2
    Path(journal).write_text(json.dumps({
        "ts": (now - timedelta(days=1)).isoformat(), "pr": 2,
        "reason": "combined-tree-red", "verdict": "blocked",
    }), encoding="utf-8")
    assert subject.main(["--days", "14", "--json", "--journal", journal]) == 0
    fourteen = json.loads(capsys.readouterr().out)
    assert fourteen["post_merge_correction"]["fraction"] == 1
    assert "14 j UTC" in fourteen["summary_line"]
    assert "organes 1" in fourteen["summary_line"]
    assert "taux à 7 j 1/1" in fourteen["summary_line"]
    assert "PR reprises après fusion 2 dont 1 à suivi incomplet" in fourteen["summary_line"]
    assert subject.main(["--journal", journal]) == 0
    text = capsys.readouterr().out
    assert "taux à 7 j indisponible" in text and "#2 <- #3" in text


def test_aide_cli_indique_la_valeur_par_defaut(capsys):
    with pytest.raises(SystemExit):
        subject._args(["--help"])
    assert "par défaut 7" in " ".join(capsys.readouterr().out.split())
