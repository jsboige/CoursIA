"""Tests de l'organe de mesure des appels `gh` du tapis (#24823).

L'organe doit repondre a trois questions, chacune verifiee ici SANS
reseau :

1. quels appels sont des appels `gh` (et seuls eux) ;
2. comment un appel est classe dans une phase, a partir de sa PILE
   d'appels -- la boucle de tirage etant deduite du cadre qui y figure,
   pas d'une etiquette posee a la main ;
3. que le compteur n'ecrase pas le comportement du `subprocess.run` qu'il
   enveloppe (la valeur de retour passe inchangee).
"""

from __future__ import annotations

import importlib.util
import json
import pathlib
import subprocess
import sys

import pytest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
MODULE_PATH = REPO_ROOT / "scripts" / "ci" / "measure_picker_gh_calls.py"


def _load_module():
    spec = importlib.util.spec_from_file_location(
        "measure_picker_gh_calls", MODULE_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["measure_picker_gh_calls"] = module
    spec.loader.exec_module(module)
    return module


organ = _load_module()


def test_is_gh_call_reconnait_le_demarrage():
    assert organ._is_gh_call(["gh", "pr", "list"])
    assert organ._is_gh_call(["gh.exe", "api"])
    assert organ._is_gh_call("gh pr list --state open")
    assert not organ._is_gh_call(["git", "status"])
    assert not organ._is_gh_call(["python", "-c", "gh"])
    assert not organ._is_gh_call([])
    assert not organ._is_gh_call(None)


def test_classify_place_la_boucle_avant_tout():
    pile_boucle = [
        "merged_pr_signal",
        "counted_merged_pr_probe",
        "delivered_signal_reason",
        "belt_pick_with_replacements",
        "main",
    ]
    assert organ.classify(pile_boucle) == "boucle_tirage"


def test_classify_place_l_amont_hors_boucle():
    assert organ.classify(["fetch_pool", "main"]) == "amont"
    assert organ.classify(["_gh_api", "latest_claim_stamp", "main"]) == "amont"


def test_subphase_nomme_la_phase_amont():
    assert organ.subphase(["latest_claim_stamp", "main"]) == "lecture_claims"
    assert organ.subphase(["fetch_pool", "main"]) == "chargement_pool"
    assert organ.subphase(
        ["_precharge_reopen_events", "main"]) == "reseau_reouverture"
    assert organ.subphase(["inconnu", "main"]) == "autre_amont"


def test_issue_number_extrait_le_numero():
    assert organ._issue_number(
        ["gh", "api", "repos/jsboige/CoursIA/issues/14623/comments"]) == 14623
    assert organ._issue_number(
        ["gh", "api", "repos/jsboige/CoursIA/issues/31416/timeline"]) == 31416
    assert organ._issue_number(["gh", "pr", "list"]) is None


def test_compteur_ne_compte_que_les_appels_gh(monkeypatch):
    appels = []

    def faux_run(cmd, *args, **kwargs):
        appels.append(cmd)
        return "RETOUR-FAUX"

    monkeypatch.setattr(subprocess, "run", faux_run)
    enregistrements: list[dict] = []
    organ.install_counter(enregistrements)

    assert subprocess.run(["git", "status"]) == "RETOUR-FAUX"
    assert subprocess.run(["gh", "pr", "list"]) == "RETOUR-FAUX"
    assert subprocess.run(["gh", "api", "repos/jsboige/CoursIA/issues/7/comments"]) \
        == "RETOUR-FAUX"

    assert len(appels) == 3
    assert len(enregistrements) == 2
    assert enregistrements[0]["shape"] == "gh pr list"
    assert enregistrements[1]["issue"] == 7


def test_le_compteur_restaure_le_comportement_de_subprocess_run(monkeypatch):
    """L'enveloppe ne doit rien changer au retour de l'appel enveloppe."""
    def faux_run(cmd, *args, **kwargs):
        return {"stdout": "", "stderr": "", "returncode": 0}

    monkeypatch.setattr(subprocess, "run", faux_run)
    organ.install_counter([])
    resultat = subprocess.run(["gh", "pr", "list"])
    assert resultat == {"stdout": "", "stderr": "", "returncode": 0}


def test_synthese_compte_les_phases():
    enregistrements = [
        {"phase": "amont", "subphase": "lecture_claims", "probe": None,
         "issue": 7, "shape": "gh api", "stack": ["latest_claim_stamp"]},
        {"phase": "boucle_tirage", "subphase": "autre_amont",
         "probe": "merged_pr_signal", "issue": 9, "shape": "gh pr list",
         "stack": ["merged_pr_signal", "belt_pick_with_replacements"]},
    ]
    resume = organ.summarise(enregistrements)
    assert resume["total_gh_calls"] == 2
    assert resume["by_phase"] == {"amont": 1, "boucle_tirage": 1}
    assert resume["by_probe"] == {"-": 1, "merged_pr_signal": 1}
    assert resume["by_issue"] == {"7": 1, "9": 1}
    assert len(resume["loop_calls"]) == 1


def test_voie_legacy_neutralise_les_trois_precharges():
    picker = organ.load_picker()
    neutralisees = organ.apply_legacy(picker)
    assert sorted(neutralisees) == [
        "_complete_open_prs",
        "_precharge_reopen_events",
        "merged_prs_index",
    ]
    assert picker.merged_prs_index() is None
    assert picker._precharge_reopen_events([1, 2]) == []
    with pytest.raises(RuntimeError):
        picker._complete_open_prs()


def test_index_file_injecte_le_corpus_tel_quel(tmp_path):
    corpus = [{"number": 1, "title": "t", "body": "cite #1",
               "mergedAt": "2026-12-01T00:00:00Z", "state": "MERGED"}]
    fichier = tmp_path / "corpus.json"
    fichier.write_text(json.dumps(corpus), encoding="utf-8")
    picker = organ.load_picker()
    rapport = organ.apply_index_file(picker, str(fichier))
    assert rapport["corpus_size"] == 1
    assert picker.merged_prs_index() == corpus
    # La sonde lit l'index injecte : reponse locale, sans appel reseau.
    assert picker.merged_pr_signal(
        1, index=picker.merged_prs_index()) == "2026-12-01T00:00:00Z"
