"""Le fichier d'etat du lot (#33864, point 5) et la retenue de `main` (revue de #34159).

- ecrit d'un bloc (temporaire + `os.replace`), relu par defaut s'il est tronque ;
- `main` retient un depart ou une relance, mais pas plus de `TOURS_RETENUS_MAX` tours ;
- un lot fini se conclut AVANT toute lecture de `main`.
"""

from __future__ import annotations

import sys
import time
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import lot_reel  # noqa: E402
from test_lot_reel import (  # noqa: E402,F401  -- fixtures et aides du voisin
    Forge, _etat, _lot, _pr, _run, boucle, depart, poste,
)

CLE = "tours_retenu_par_main"


# --- le fichier d'etat -----------------------------------------------------------


def test_un_etat_tronque_est_dit_et_ne_bloque_plus_les_lots(poste, depart, capsys) -> None:
    forge = Forge([_pr(1)])
    poste(forge, _etat(a_scinder=[[1]]))
    tronque = '{"en_cours": null, "a_scinder": [[1'
    lot_reel.ETAT.write_text(tronque, encoding="utf-8")
    assert lot_reel.lire_etat() == _etat()
    assert "etat.json illisible" in capsys.readouterr().err
    # L'illisible reste a cote, tel quel ; l'organe repart de l'etat par defaut.
    copie = lot_reel.ETAT.with_name("etat.illisible.json")
    assert copie.read_text(encoding="utf-8") == tronque
    assert "parti avec 1 PR(s) [1]" in lot_reel.tour() and len(depart) == 1


def test_l_etat_s_ecrit_d_un_bloc_sans_remplacement_partiel(poste, monkeypatch) -> None:
    poste(Forge(), _etat(a_scinder=[[2, 3]]))
    avant = lot_reel.ETAT.read_text(encoding="utf-8")

    def refuse(source, cible):
        raise OSError("disque plein")
    monkeypatch.setattr(lot_reel.os, "replace", refuse)
    with pytest.raises(OSError):
        lot_reel.ecrire_etat(_etat(a_scinder=[[9]]))
    assert lot_reel.ETAT.read_text(encoding="utf-8") == avant
    assert sorted(p.name for p in lot_reel.ETAT.parent.iterdir()) == ["etat.json"]


def test_l_etat_s_ecrit_sans_laisser_de_temporaire(poste) -> None:
    lot_reel.ecrire_etat(_etat(a_scinder=[[2]]))
    assert lot_reel.lire_etat() == _etat(a_scinder=[[2]])
    assert sorted(p.name for p in lot_reel.ETAT.parent.iterdir()) == ["etat.json"]


# --- `main` retient, mais pas sans fin (revue de #34159) --------------------------


def test_la_retenue_de_main_se_compte_dans_l_etat_et_se_dit(poste, depart, boucle) -> None:
    forge = Forge([_pr(1)])
    forge.main_en_file = True
    poste(forge, _etat())
    assert "`main` attend son verdict, il passe avant (1/6)" in boucle() and depart == []
    assert lot_reel.lire_etat()[CLE] == 1
    assert "`main` attend son verdict, il passe avant (2/6)" in boucle()
    assert lot_reel.lire_etat()[CLE] == 2


def test_la_borne_de_la_retenue_est_une_constante_nommee() -> None:
    assert lot_reel.TOURS_RETENUS_MAX == 6


@pytest.mark.parametrize("deja, part", [
    (5, False),  # 6e tour retenu de suite : main retient encore
    (6, True),   # 6 tours retenus : le tour suivant part, et le dit
], ids=["sixieme-tour-retenu", "au-dela-de-la-borne"])
def test_la_retenue_de_main_a_une_borne(poste, depart, boucle, deja, part) -> None:
    forge = Forge([_pr(1)])
    forge.main_en_file = True
    poste(forge, _etat(tours_retenu_par_main=deja))
    dit = boucle()
    assert ("parti avec 1 PR(s) [1]" in dit) is part and len(depart) == int(part)
    assert ("le lot part quand meme" in dit) is part
    assert (CLE in lot_reel.lire_etat()) is not part


def test_le_compte_de_retenue_repart_a_zero_des_que_main_ne_retient_plus(poste, depart, boucle) -> None:
    forge = Forge([_pr(1)])
    poste(forge, _etat(tours_retenu_par_main=3, dernier_depart=time.time()))
    assert "prochain lot dans" in boucle() and CLE not in lot_reel.lire_etat()
    # Un lot parti efface aussi le compte, meme lance a la main.
    poste(forge, _etat(tours_retenu_par_main=3))
    assert "parti avec 1 PR(s) [1]" in lot_reel.tour() and CLE not in lot_reel.lire_etat()


def test_une_relance_retient_par_main_puis_passe_la_borne(poste, boucle) -> None:
    forge = Forge(run=_run("failure"), rapport={"verdict": "non-attribue", "coupables": {}})
    forge.main_en_file = True
    poste(forge, _etat(en_cours=_lot(1, 2), tours_retenu_par_main=5))
    assert "(6/6)" in boucle() and forge.gestes == []
    etat = lot_reel.lire_etat()
    assert etat[CLE] == 6 and etat["en_cours"]["branche"] == "lot/x"
    assert "relance" in boucle() and forge.gestes == ["run rerun"]


# --- conclure d'abord, lire `main` ensuite (revue de #34159, P2-2) ----------------


def test_une_panne_de_main_ne_perd_pas_les_verdicts_d_un_lot_fini(poste, boucle) -> None:
    forge = Forge(run=_run("success"))
    forge.panne_de_main = "HTTP 502"
    branches = poste(forge, _etat(en_cours=_lot(1, 2)))
    assert "ERREUR : HTTP 502" in boucle()
    assert forge.statuts == {"t1": True, "t2": True} and branches == ["lot/x"]
    etat = lot_reel.lire_etat()
    assert etat["en_cours"] is None and etat["juges"]


def test_main_ne_se_lit_pas_pour_un_lot_encore_en_cours(poste) -> None:
    forge = Forge(run={**_run(""), "status": "in_progress"})
    forge.panne_de_main = "HTTP 502"
    poste(forge, _etat(en_cours=_lot(1, 2)))
    assert lot_reel.tour(auto=True).endswith("lot lot/x en cours")
