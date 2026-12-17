"""Tests de la garde d'identite d'ouverture des PR (#31403).

Le produit n'est pas son verificateur : ces tests portent sur la **fonction
pure** `classify()` (aucun reseau), et le temoin « echoue avant / passe apres »
vient de l'absence de la fonction sur `origin/main` (l'organe n'existait pas).
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

MODULE_PATH = (
    Path(__file__).resolve().parents[1] / "ci" / "check_lane_pr_identity.py"
)


def _load_module():
    spec = importlib.util.spec_from_file_location("check_lane_pr_identity", MODULE_PATH)
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module


organ = _load_module()


def _body(lane: str) -> str:
    return (
        f"Grain: MED/guard — lane {lane} — prev: MED/guard #31890\n\n"
        "Une PR de garde.\n"
    )


def test_sans_tag_de_lane_hors_perimetre():
    verdict, lines = organ.classify("jsboige", "Une PR sans tag de lane.\n")
    assert verdict == "SANS-TAG"
    assert lines


def test_compte_de_siege_identite_lane():
    verdict, _ = organ.classify("myia-po-2025", _body("myia-po-2025:CoursIA-2"))
    assert verdict == "IDENTITE-LANE"


def test_app_de_lane_identite_lane():
    verdict, _ = organ.classify(
        "coursia-lane-po-2025[bot]", _body("myia-po-2025:CoursIA-2")
    )
    assert verdict == "IDENTITE-LANE"


def test_app_de_lane_rendue_par_le_client_est_une_identite_de_lane():
    """Le client `gh` rend une App de siege sous la forme `app/<slug>`.

    Mesure du 16/12 (#32416) : `gh pr view 32415 --json author` rend
    `{"is_bot": true, "login": "app/coursia-lane-po-2027"}`, la forme
    REST du meme auteur etant `coursia-lane-po-2027[bot]`. Sans
    normalisation, la PR conforme de la lane est classee
    IDENTITE-INCONNUE : un faux ecart sur chaque PR qui applique la
    regle 10 de `docs/reference/git-workflow-detail.md` (#31403).
    """
    verdict, _ = organ.classify(
        "app/coursia-lane-po-2026", _body("myia-po-2026:CoursIA")
    )
    assert verdict == "IDENTITE-LANE"


def test_app_dune_autre_lane_rendue_par_le_client_est_un_constat():
    """La meme normalisation doit rendre AUTRE-LANE, pas un faux vert."""
    verdict, _ = organ.classify(
        "app/coursia-lane-po-2028", _body("myia-po-2026:CoursIA")
    )
    assert verdict == "AUTRE-LANE"


def test_login_partage_avec_tag_de_lane_est_un_constat():
    verdict, lines = organ.classify("jsboige", _body("myia-po-2025:CoursIA-2"))
    assert verdict == "SHARED-LOGIN"
    assert any("jsboige" in line for line in lines)


def test_lane_exemptee_n_est_pas_un_constat():
    verdict, lines = organ.classify(
        "jsboige", _body("myia-ai-01:CoursIA-2")
    )
    assert verdict == "EXEMPTE"
    assert any("19308" in line for line in lines)


def test_app_dune_autre_lane_est_un_constat():
    verdict, lines = organ.classify(
        "coursia-lane-po-2028[bot]", _body("myia-po-2025:CoursIA-2")
    )
    assert verdict == "AUTRE-LANE"
    assert any("po-2028" in line for line in lines)


def test_auteur_inconnu_est_un_constat():
    verdict, _ = organ.classify("contributeur-externe", _body("myia-po-2025:CoursIA-2"))
    assert verdict == "IDENTITE-INCONNUE"


def test_le_tag_est_lu_sur_la_premiere_ligne_grain():
    body = "Grain: LIGHT/docs — lane myia-po-2023:CoursIA-3 — prev: LIGHT/docs #1\n"
    assert organ.extract_lane(body) == "myia-po-2023:CoursIA-3"


def test_un_body_sans_grain_ne_donne_pas_de_lane():
    assert organ.extract_lane("## Titre\n\nlane myia-po-2025:CoursIA-2\n") is None


def test_body_vide():
    assert organ.extract_lane(None) is None
    assert organ.extract_lane("") is None


def test_les_identites_attendues_sont_le_siege_et_son_app():
    assert organ.expected_logins("myia-po-2025:CoursIA-2") == {
        "myia-po-2025",
        "coursia-lane-po-2025[bot]",
    }


@pytest.mark.parametrize("verdict", ["SANS-TAG", "IDENTITE-LANE", "EXEMPTE"])
def test_les_verdicts_non_constat_ne_sont_pas_des_constats(verdict):
    assert verdict not in organ.FINDING_VERDICTS


def test_le_cli_sort_2_quand_la_mesure_est_impossible(monkeypatch):
    monkeypatch.setattr(
        organ, "fetch_pr",
        lambda pr, repo: (_ for _ in ()).throw(RuntimeError("gh api : rc=1")),
    )
    monkeypatch.setattr(sys, "argv", ["check_lane_pr_identity.py", "--pr", "1"])
    assert organ.main() == 2


def test_le_cli_reste_advisory_sans_strict(monkeypatch):
    monkeypatch.setattr(
        organ, "fetch_pr",
        lambda pr, repo: {"author": "jsboige",
                          "body": _body("myia-po-2025:CoursIA-2")},
    )
    monkeypatch.setattr(sys, "argv", ["check_lane_pr_identity.py", "--pr", "1"])
    assert organ.main() == 0


def test_le_cli_strict_rend_1_sur_un_constat(monkeypatch):
    monkeypatch.setattr(
        organ, "fetch_pr",
        lambda pr, repo: {"author": "jsboige",
                          "body": _body("myia-po-2025:CoursIA-2")},
    )
    monkeypatch.setattr(
        sys, "argv", ["check_lane_pr_identity.py", "--pr", "1", "--strict"]
    )
    assert organ.main() == 1


def test_le_cli_json_rend_le_verdict(monkeypatch, capsys):
    monkeypatch.setattr(
        organ, "fetch_pr",
        lambda pr, repo: {"author": "myia-po-2025",
                          "body": _body("myia-po-2025:CoursIA-2")},
    )
    monkeypatch.setattr(sys, "argv", ["check_lane_pr_identity.py", "--pr", "1", "--json"])
    assert organ.main() == 0
    payload = capsys.readouterr().out
    assert '"verdict": "IDENTITE-LANE"' in payload
