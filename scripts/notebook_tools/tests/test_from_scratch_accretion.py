"""L'accretion C# « from scratch » partage la position de son parent (#34786).

`docs/reference/dotnet-ecosystem-map.md` prescrit la forme
`<nom du carnet parent>-From-Scratch-CSharp.ipynb`. Les deux gardes de position
(`check_slot_reservation.py` et `check_duplicate_notebook_index.py`) lisaient ce nom
comme un carnet concurrent de son parent, et tenaient quatre PRs conformes le
2026-12-26. Chaque exemption a ici son controle negatif : un autre sujet, la forme
sans `-CSharp` (l'incident fondateur #12753) et le suffixe non terminal restent des
collisions.
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_duplicate_notebook_index as doublons  # noqa: E402
import slot_reservation_verdict as verdict  # noqa: E402
from nommage.naming_canon import is_from_scratch_accretion  # noqa: E402

D = "MyIA.AI.Notebooks/X/"
PARENT = "PyDS-03-Donnees-Python.ipynb"
JUMEAU = "PyDS-03-Donnees-CSharp.ipynb"
ACCRETION = "PyDS-03-Donnees-From-Scratch-CSharp.ipynb"
VOISINS = (
    "PyDS-03-Autre-From-Scratch-CSharp.ipynb",
    "PyDS-03-Donnees-From-Scratch-Python.ipynb",
    "PyDS-03-Donnees-From-Scratch.ipynb",
    "PyDS-03-Donnees-From-Scratch-Suite-CSharp.ipynb",
)
SLOT = verdict._scan_slot(D + PARENT)


def _occ(nom, source):
    return verdict.Occupant(D + nom, source, "")


@pytest.mark.parametrize("a, b", [
    (PARENT, ACCRETION),
    (ACCRETION, PARENT),
    (JUMEAU, ACCRETION),
    ("KNOTS-01-Conway-Lean-Python.ipynb",
     "KNOTS-01-Conway-Lean-From-Scratch-CSharp.ipynb"),
])
def test_la_forme_prescrite_est_reconnue(a, b):
    assert is_from_scratch_accretion(a, b)
    assert doublons._same_item(a, b)
    assert verdict._same_item_scan(D + a, D + b)


@pytest.mark.parametrize("voisin", VOISINS)
def test_les_formes_voisines_restent_des_collisions(voisin):
    assert not is_from_scratch_accretion(PARENT, voisin)
    assert not doublons._same_item(PARENT, voisin)
    assert not verdict._same_item_scan(D + PARENT, D + voisin)


def test_deux_accretions_de_sujets_differents_se_disputent_la_position():
    assert not is_from_scratch_accretion("A-01-X-From-Scratch-CSharp.ipynb",
                                         "A-01-Y-From-Scratch-CSharp.ipynb")


def test_deux_repertoires_ne_partagent_rien():
    assert not verdict._same_item_scan("a/" + PARENT, "b/" + ACCRETION)


def test_verdict_du_jumeau_et_de_l_accretion_d_une_meme_revision():
    """La forme de #34779 : les deux carnets C# arrivent ensemble."""
    occupants = {SLOT: [_occ(PARENT, verdict.SOURCE_BASE),
                        _occ(JUMEAU, verdict.SOURCE_REVISION),
                        _occ(ACCRETION, verdict.SOURCE_REVISION)]}
    for cible in (JUMEAU, ACCRETION):
        assert verdict.verdict_for(D + cible, occupants, set())["verdict"] == "ok"


def test_verdict_d_une_accretion_d_un_autre_sujet():
    occupants = {SLOT: [_occ(PARENT, verdict.SOURCE_BASE)]}
    assert verdict.verdict_for(D + VOISINS[0], occupants, set())["state"] == "taken_on_base"


def test_aucun_constat_de_lettre_pour_l_accretion_d_un_parent_deja_assis():
    """`02c` est deja portee par le parent : rien n'est introduit."""
    base = ["g/GT-02c-Twins-Python.ipynb"]
    assert verdict.accretion_findings(
        ["g/GT-02c-Twins-From-Scratch-CSharp.ipynb"], base, [], None) == []
    autre = verdict.accretion_findings(
        ["g/GT-02c-Autre-From-Scratch-CSharp.ipynb"], base, [], None)
    assert [f["kind"] for f in autre] == [verdict.ACCRETION_NO_BASE]


def test_balayage_de_main():
    assert verdict.scan_main_collisions_in([D + PARENT, D + JUMEAU, D + ACCRETION]) == []
    assert len(verdict.scan_main_collisions_in([D + PARENT, D + VOISINS[0]])) == 1
