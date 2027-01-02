"""Les EVENEMENTS de la sentinelle `main-red` : la retenue posee et levee,
en lignes destinees au tableau `workspace`.

Ce que ces tests prouvent :

- la **transition** est reconnue sur la seule ligne de la sentinelle : une
  retenue qui apparait est une POSE, une retenue qui disparait est une
  LEVEE, et une retenue qui ne bouge pas n'est pas un evenement ;
- la **ligne de tableau** nomme ce qui s'est passe (le commit, le check, le
  test, l'issue de reparation) et ce que ca change (les fusions sont
  retenues / elles reprennent) ;
- l'**acquittement** ferme la boucle : un evenement poste ne revient pas au
  cycle suivant ;
- l'integration est **reelle** : la levee manuelle de la retenue par
  `merge_ready` ecrit un evenement, et le chemin par defaut des evenements
  est celui du journal de `merge_ready` (une derive serait silencieuse).

Aucun test ne touche le reseau : l'etat est ecrit dans un repertoire
temporaire, et le journal des evenements se relit comme le journal de
`merge_ready`.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import merge_ready  # noqa: E402

try:  # le module n'existe pas sur `main` : le temoin doit ECHOUER la, par
    # une affirmation, pas par une erreur d'import (la lecon des dates de
    # fusion : un temoin qui echoue pour une raison hors sujet ne prouve
    # rien).
    import sentinelle_evenements as se  # noqa: E402
except ImportError:  # pragma: no cover -- sur `main`
    se = None

pytestmark = pytest.mark.usefixtures("forbid_shell_escape")


def test_le_module_des_evenements_existe():
    """Le livrable existe : sur `main`, ce test echoue."""
    assert se is not None, ("le module sentinelle_evenements doit exister : "
                            "c'est lui qui rend la pose et la levee de la "
                            "retenue postables")

LIGNE_SENTINELLE = (
    "0 main-red-sentinel sha=abc123456789 sha-check conclusion=failure "
    "test=tests/test_x.py::test_y issue=26706"
)
LIGNE_AUTRICE = "12345 [motif du coordinateur]"


def _est_posee(ligne: str) -> bool:
    return ligne.strip().startswith("0 main-red-sentinel ")


def test_la_transition_reconnait_la_pose_et_la_levee():
    assert se.transition([], [LIGNE_SENTINELLE], _est_posee) == se.POSE
    assert se.transition([LIGNE_SENTINELLE], [], _est_posee) == se.LEVEE
    assert se.transition([LIGNE_SENTINELLE],
                         [LIGNE_SENTINELLE], _est_posee) is None
    assert se.transition([], [], _est_posee) is None


def test_une_retenue_d_autre_lane_n_est_pas_un_evenement():
    """La retenue du coordinateur n'est pas celle de la sentinelle."""
    assert se.transition([], [LIGNE_AUTRICE], _est_posee) is None
    assert se.transition([LIGNE_AUTRICE], [], _est_posee) is None


def test_la_ligne_de_dashboard_nome_le_cequi_sest_passe():
    evenement = {"kind": se.POSE, "sha": "abc123456789", "check": "Scripts Tests (CPU)",
                 "conclusion": "failure", "test": "tests/test_x.py::test_y",
                 "issue": 26706}
    ligne = se.ligne_de_dashboard(evenement)
    assert "POSEE" in ligne
    assert "abc1234" in ligne
    assert "tests/test_x.py::test_y" in ligne
    assert "#26706" in ligne
    assert "retenues" in ligne


def test_la_ligne_de_levee_dit_que_les_fusions_reprennent():
    evenement = {"kind": se.LEVEE, "sha": "abc123456789",
                 "check": "Scripts Tests (CPU)"}
    ligne = se.ligne_de_dashboard(evenement)
    assert "LEVEE" in ligne
    assert "reprennent" in ligne


def test_un_evenement_acquitte_ne_revient_plus(tmp_path, capsys):
    hold = tmp_path / "hold.txt"
    se.enregistrer(hold, se.POSE, sha="abc123456789", check="Scripts Tests (CPU)",
                   conclusion="failure", test="tests/test_x.py::test_y", issue=26706)
    assert se.main(["--hold", str(hold)]) == 0
    premier = capsys.readouterr().out
    assert "POSEE" in premier
    assert se.main(["--hold", str(hold), "--acq"]) == 0
    capsys.readouterr()
    assert se.main(["--hold", str(hold)]) == 0
    assert capsys.readouterr().out == ""


def test_une_ligne_illisible_du_journal_est_ignoree(tmp_path):
    hold = tmp_path / "hold.txt"
    se.enregistrer(hold, se.POSE, sha="abc123456789", check="c")
    with se.chemin_evenements(hold).open("a", encoding="utf-8") as flux:
        flux.write("{pas du json\n")
    evenements = se.lire_evenements(hold)
    assert len(evenements) == 1
    assert evenements[0]["kind"] == se.POSE


def test_la_levee_manuelle_de_la_retenue_ecrit_un_evenement(tmp_path):
    """L'integration : `merge_ready` leve la retenue -> un evenement."""
    hold = tmp_path / "hold.txt"
    hold.write_text(LIGNE_SENTINELLE + "\n" + LIGNE_AUTRICE + "\n",
                    encoding="utf-8")
    assert merge_ready.clear_main_red_hold(hold) is True
    evenements = se.lire_evenements(hold)
    assert len(evenements) == 1
    assert evenements[0]["kind"] == se.LEVEE
    assert evenements[0]["sha"].startswith("abc1234")
    assert evenements[0]["issue"] == 26706
    # La retenue du coordinateur n'est pas touchee.
    assert LIGNE_AUTRICE in hold.read_text(encoding="utf-8")


def test_une_retenue_non_levee_n_ecrit_aucun_evenement(tmp_path):
    hold = tmp_path / "hold.txt"
    hold.write_text(LIGNE_AUTRICE + "\n", encoding="utf-8")
    assert merge_ready.clear_main_red_hold(hold) is False
    assert se.lire_evenements(hold) == []


def test_le_chemin_par_defaut_est_celui_du_journal_de_merge_ready():
    """Une derive des chemins serait silencieuse : elle est comparee."""
    attendu = merge_ready.default_hold_path(merge_ready.default_journal_path())
    assert se.hold_par_defaut() == attendu


def test_le_journal_des_evenements_est_a_cote_de_la_retenue(tmp_path):
    hold = tmp_path / "hold.txt"
    se.enregistrer(hold, se.POSE, sha="abc123456789")
    assert se.chemin_evenements(hold).parent == hold.parent
    charge = json.loads(se.chemin_evenements(hold).read_text(encoding="utf-8")
                        .splitlines()[0])
    assert charge["kind"] == se.POSE
    assert charge["sha"] == "abc123456789"
