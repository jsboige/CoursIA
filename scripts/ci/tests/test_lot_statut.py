"""Ce que prouve le statut `Lot (tests mutualises)` (#33864, point 1).

Le statut vert nomme le lot qui l'a pose : sa base et l'empreinte de ses tetes.
L'organe refuse une tete hors du lot qu'il a joue, ou une empreinte qu'il ne
reconnait pas ; un statut pose avant la composition reste accepte (choix transitoire).
"""

from __future__ import annotations

import re
import sys
import time
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import lot_reel  # noqa: E402
import lot_statut  # noqa: E402
from test_lot_reel import (  # noqa: E402,F401  -- fixtures et aides du voisin
    SAUTEE, Forge, _etat, _lecteur, _lot, _run, _statut, depart, poste,
)

EMPREINTE = "0123456789"
JUGES = {EMPREINTE: {"tetes": ["t1", "t2"], "fin": time.time()}}


def _desc(base: str = "a" * 10, empreinte: str = EMPREINTE, taille: int = 2) -> str:
    return f"verte dans un lot de {taille} PRs, base {base}, empreinte {empreinte}"


# --- ce que prouve le statut --------------------------------------------------------


def test_le_statut_vert_nomme_sa_base_et_sa_composition(poste, depart) -> None:
    forge = Forge(run=_run("success"))
    lot = {**_lot(1, 2), "base": "b" * 40}
    poste(forge, _etat(en_cours=lot, dernier_depart=time.time()))
    lot_reel.tour()
    description = forge.descriptions["t1"]
    assert description == forge.descriptions["t2"]
    assert description == lot_statut.description_verte(2, None, "b" * 40, lot["prs"])
    assert re.fullmatch(r"verte dans un lot de 2 PRs, base b{10}, empreinte [0-9a-f]{10}",
                        description)
    assert len(description) <= lot_statut.LONGUEUR == 140
    # L'organe se souvient du lot : son propre statut vaut pour ses tetes, pas pour une autre.
    assert lot_reel.statut_valable(description, "t1")
    assert not lot_reel.statut_valable(description, "t9")


@pytest.mark.parametrize("tete, description, attendu", [
    # Tete hors du lot que le statut nomme : l'organe sait ce lot, elle n'en est pas.
    ("t9", _desc(), "lot:composition-refusee"),
    # Empreinte inconnue pour une tete que l'organe sait d'un autre lot.
    ("t1", _desc(empreinte="fedcba9876"), "lot:composition-refusee"),
    # Le lot nomme contient la tete : vert accepte.
    ("t1", _desc(), None),
    # Statut pose avant le 24/12 : sans composition, il reste accepte (transitoire).
    ("t9", "verte dans un lot de 2 PRs", None),
    ("t9", "", None),
], ids=["hors-liste", "empreinte-inconnue", "composante-honnete", "ancienne-description",
        "sans-description"])
def test_un_statut_vert_que_l_organe_contredit_est_refuse(poste, tete, description, attendu) -> None:
    poste(Forge(), _etat(juges=JUGES))
    lire, _ = _lecteur(SAUTEE, _statut("success", description=description))
    assert lot_reel.porte_de_merge(lire, tete) == attendu


def test_un_statut_inconnu_d_un_organe_sans_memoire_est_accepte(poste) -> None:
    poste(Forge(), _etat())
    lire, _ = _lecteur(SAUTEE, _statut("success", description=_desc()))
    assert lot_reel.porte_de_merge(lire, "t9") is None


# --- les fonctions pures ------------------------------------------------------------


def test_l_empreinte_ne_depend_pas_de_l_ordre_du_lot() -> None:
    prs = [{"pr": 1, "tete": "a" * 40}, {"pr": 2, "tete": "b" * 40}]
    assert re.fullmatch(r"[0-9a-f]{10}", lot_statut.empreinte(prs))
    assert lot_statut.empreinte(prs) == lot_statut.empreinte(prs[::-1])
    assert lot_statut.empreinte(prs) != lot_statut.empreinte(prs[:1])


def test_la_description_tient_en_140_caracteres_avec_sa_reserve() -> None:
    prs = [{"pr": 99999, "tete": "a" * 40}, {"pr": 88888, "tete": "b" * 40}]
    description = lot_statut.description_verte(25, {"rouges_sur_main": ["t"] * 123},
                                               "c" * 40, prs)
    assert len(description) <= lot_statut.LONGUEUR
    assert lot_statut.composition_du_statut(description) == {
        "taille": "25", "base": "c" * 10, "empreinte": lot_statut.empreinte(prs)}


@pytest.mark.parametrize("description", [
    "", None, "verte", "verte dans un lot de 2 PRs", "verte dans un lot de 2 PRs, base abc",
])
def test_une_description_sans_composition_ne_se_lit_pas_comme_telle(description) -> None:
    assert lot_statut.composition_du_statut(description) is None


@pytest.mark.parametrize("tete, empreinte, valide", [
    ("t1", EMPREINTE, True),     # la tete est dans le lot nomme
    ("t9", EMPREINTE, False),    # hors de la liste du lot nomme
    ("t1", "fedcba9876", False),  # empreinte inconnue, tete connue d'un autre lot
    ("t9", "fedcba9876", True),  # lot inconnu, tete inconnue : rien a contredire
])
def test_la_composition_n_est_refusee_que_si_l_organe_peut_la_contredire(tete, empreinte, valide) -> None:
    composition = {"taille": "2", "base": "a" * 10, "empreinte": empreinte}
    assert lot_statut.composition_valide(composition, tete, {EMPREINTE: ["t1", "t2"]}) is valide
