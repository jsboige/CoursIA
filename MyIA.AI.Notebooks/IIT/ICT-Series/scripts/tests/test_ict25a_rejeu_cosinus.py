"""Test du compteur de cosinus rejeu / campagne (ICT-25a, couche 18).

Ce que ce test prouve
---------------------
  1. Une paire identique donne un cosinus de 1, un angle de 0 et un ratio
     de norme de 1 ; un vecteur tourne d'un angle connu rend cet angle.
  2. Une population incomplete est **nommee** (`absents`, `complete` faux)
     et la mesure se fait sur ce qui reste.
  3. Un `.npz` d'une autre couche est refuse.
  4. Une attribution : quatre graines dont une seule est alignee sur la
     reference -- seuls ses prompts sont credites, les autres non.
  5. L'artefact publie se **recalcule a l'identique** depuis les `.npz` du
     depot (s'ils sont presents) : aucune valeur n'est lue d'un texte.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import sys

import numpy as np
import pytest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))

import ict25a_rejeu_cosinus as m  # noqa: E402

BATTERIE = "b" * 64


def ecrire_npz(chemin: Path, graine: int, vecteurs: dict, couche: str = "18") -> None:
    chemin.parent.mkdir(parents=True, exist_ok=True)
    np.savez(
        chemin,
        **vecteurs,
        __couche__=couche,
        __position__="last",
        __graine_generation__=graine,
        __batterie__=BATTERIE,
    )


def base(runs: Path) -> None:
    """Reference : un vecteur par graine, orthogonal aux autres ; rejeu identique."""
    for i, graine in enumerate(m.GRAINES):
        ref = {p: np.eye(20)[i].astype(np.float64) for p in m.PROMPTS}
        ecrire_npz(m.chemin_npz(runs, "reference", graine), graine, ref)
        ecrire_npz(m.chemin_npz(runs, "rejeu", graine), graine, ref)


def test_paires_identiques(tmp_path: Path) -> None:
    base(tmp_path)
    r = m.mesurer(tmp_path)
    assert r["population"]["complete"] and r["population"]["paires_mesurees"] == 20
    s = r["synthese_meme_graine"]
    assert s["cosinus"] == {"n": 20, "min": 1.0, "mediane": 1.0, "max": 1.0}
    assert s["angle_degres"]["max"] == 0.0
    assert s["ratio_norme"]["min"] == s["ratio_norme"]["max"] == 1.0
    assert r["attribution_de_graine"]["bonne_graine_la_plus_proche"] == 20


def test_angle_et_ratio_connus(tmp_path: Path) -> None:
    base(tmp_path)
    ref = np.eye(20)[0]
    tourne = math.cos(math.radians(30.0)) * ref + math.sin(math.radians(30.0)) * np.eye(20)[9]
    ecrire_npz(m.chemin_npz(tmp_path, "rejeu", 0), 0, {p: 2.0 * tourne for p in m.PROMPTS})
    r = m.mesurer(tmp_path)
    paire = next(p for p in r["paires_meme_graine_meme_prompt"] if p["graine"] == 0)
    assert paire["angle_degres"] == pytest.approx(30.0)
    assert paire["ratio_norme"] == pytest.approx(2.0)
    assert paire["projection_sur_ref"] == pytest.approx(2.0 * math.cos(math.radians(30.0)))


def test_population_incomplete_est_nommee(tmp_path: Path) -> None:
    base(tmp_path)
    m.chemin_npz(tmp_path, "rejeu", 7).unlink()
    r = m.mesurer(tmp_path)
    assert r["population"]["complete"] is False
    assert "rejeu s7 (fichier absent)" in r["population"]["absents"]
    assert r["population"]["paires_mesurees"] == 15
    assert r["synthese_meme_graine"]["cosinus"]["n"] == 15
    assert "s7" not in r["synthese_meme_graine"]["par_graine"]


def test_couche_differente_refusee(tmp_path: Path) -> None:
    base(tmp_path)
    ecrire_npz(m.chemin_npz(tmp_path, "rejeu", 1), 1, {p: np.ones(20) for p in m.PROMPTS}, couche="17")
    with pytest.raises(ValueError, match="couche 17"):
        m.mesurer(tmp_path)


def test_batterie_differente_refusee(tmp_path: Path) -> None:
    base(tmp_path)
    chemin = m.chemin_npz(tmp_path, "rejeu", 1)
    np.savez(chemin, **{p: np.eye(20)[1] for p in m.PROMPTS}, __couche__="18", __position__="last", __graine_generation__=1, __batterie__="c" * 64)
    with pytest.raises(ValueError, match="empreintes"):
        m.mesurer(tmp_path)


def test_attribution_ne_credite_que_les_alignes(tmp_path: Path) -> None:
    base(tmp_path)
    # rejeu s0 aligne sur ref s0 ; les trois autres tournees vers s0
    ecrire_npz(m.chemin_npz(tmp_path, "rejeu", 0), 0, {p: np.eye(20)[0] for p in m.PROMPTS})
    for graine in (1, 7, 42):
        ecrire_npz(m.chemin_npz(tmp_path, "rejeu", graine), graine, {p: np.eye(20)[0] for p in m.PROMPTS})
    r = m.mesurer(tmp_path)
    a = r["attribution_de_graine"]
    # seuls les 5 prompts de s0 retrouvent leur graine
    assert a["bonne_graine_la_plus_proche"] == 5
    assert a["sur"] == 20
    # les mauvaises graines sont a 90 degres de leur reference
    tournees = [p for p in r["paires_meme_graine_meme_prompt"] if p["graine"] != 0]
    assert {round(p["angle_degres"], 6) for p in tournees} == {90.0}


def test_artefact_publie_se_recalcule() -> None:
    series = SCRIPTS.parent
    runs, artefact = series / "runs", series / "runs" / "ict25a_N_2B_rejeu_cosinus.json"
    if not all(m.chemin_npz(runs, c, g).exists() for c in ("reference", "rejeu") for g in m.GRAINES) or not artefact.exists():
        pytest.skip("npz ou artefact absents de ce checkout")
    recalcule = m.mesurer(runs)
    publie = json.loads(artefact.read_text(encoding="utf-8"))
    assert recalcule == publie
