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
  5. L'artefact publie se **recalcule depuis** les `.npz` du depot (s'ils
     sont presents), flottants a 1e-12 pres : aucune valeur n'est lue d'un
     texte. Un temoin negatif prouve que cette tolerance refuse encore un
     ecart reel.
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


@pytest.fixture
def donnees_variees(tmp_path: Path):
    """Base partagee, directions de graine et de prompt, et bruit centre par paire."""
    axes = np.eye(30)
    commune = 0.3 * axes[0]
    # Une direction distincte par paire, moins leur moyenne : bruit centre.
    directions_bruit = axes[10:]
    bruit_moyen = directions_bruit.mean(axis=0)
    references, rejeux = {}, {}
    for i, graine in enumerate(m.GRAINES):
        ref, rej = {}, {}
        for j, prompt in enumerate(m.PROMPTS):
            ref[prompt] = axes[0] + axes[1 + i] + 0.2 * (j + 1) * axes[5 + j]
            bruit = 0.1 * (directions_bruit[5 * i + j] - bruit_moyen)
            rej[prompt] = ref[prompt] + commune + bruit
            references[graine, prompt] = ref[prompt]
            rejeux[graine, prompt] = rej[prompt]
        ecrire_npz(m.chemin_npz(tmp_path, "reference", graine), graine, ref)
        ecrire_npz(m.chemin_npz(tmp_path, "rejeu", graine), graine, rej)
    return tmp_path, references, rejeux


def test_difference_commune_et_residu(donnees_variees) -> None:
    runs, _, _ = donnees_variees
    c = m.mesurer(runs)["composante_commune_de_la_difference"]
    # Le bruit centre a une norme constante : 0,1 sqrt(19/20).
    residu = 0.1 * math.sqrt(19 / 20)
    assert c["norme_difference_commune"] == pytest.approx(0.3)
    assert c["norme_residu_moyenne_par_paire"] == pytest.approx(residu)
    assert c["norme_difference_moyenne_par_paire"] == pytest.approx(math.hypot(0.3, residu))
    assert 0 < c["norme_residu_moyenne_par_paire"] < c["norme_difference_moyenne_par_paire"]


def cosinus_attendu(a: np.ndarray, b: np.ndarray) -> float:
    """Oracle : produit scalaire des vecteurs normalises."""
    return float((a / np.linalg.norm(a)) @ (b / np.linalg.norm(b)))


def test_croises_rejeu_contre_reference(donnees_variees) -> None:
    runs, ref, rej = donnees_variees
    resultat = m.mesurer(runs)["rejeu_contre_graine_differente"]
    # Les 4 x 4 comparaisons par prompt comprennent aussi les diagonales.
    valeurs = [cosinus_attendu(rej[g, p], ref[h, p])
               for p in m.PROMPTS for g in m.GRAINES for h in m.GRAINES]
    rejeu_rejeu = [cosinus_attendu(rej[g, p], rej[h, p])
                   for p in m.PROMPTS for g in m.GRAINES for h in m.GRAINES]
    assert resultat["n"] == 80
    assert resultat["min"] == pytest.approx(min(valeurs))
    assert resultat["mediane"] == pytest.approx(np.median(valeurs))
    assert resultat["max"] == pytest.approx(max(valeurs))
    assert resultat["mediane"] != pytest.approx(np.median(rejeu_rejeu))


def test_dispersion_et_attribution_non_orthogonales(donnees_variees) -> None:
    runs, ref, rej = donnees_variees
    r = m.mesurer(runs)
    dispersion = r["dispersion_inter_graines_meme_prompt"]
    for campagne, vecteurs in (("reference", ref), ("rejeu", rej)):
        lignes = [ligne for ligne in dispersion["paires"] if ligne["campagne"] == campagne]
        assert len(lignes) == 30
        attendus = []
        for ligne in lignes:
            a = vecteurs[int(ligne["a"][1:]), ligne["prompt"]]
            b = vecteurs[int(ligne["b"][1:]), ligne["prompt"]]
            attendu = cosinus_attendu(a, b)
            assert 0 < attendu < 1
            assert ligne["cosinus"] == pytest.approx(attendu)
            attendus.append(attendu)
        assert dispersion[campagne]["n"] == 30
        assert dispersion[campagne]["mediane"] == pytest.approx(np.median(attendus))
    attribution = r["attribution_de_graine"]
    assert attribution["sur"] == attribution["bonne_graine_la_plus_proche"] == 20
    for ligne in attribution["detail"]:
        g, p = ligne["graine_rejeu"], ligne["prompt"]
        assert ligne["bonne_graine"] and ligne["graine_reference_la_plus_proche"] == g
        for h in m.GRAINES:
            attendu = cosinus_attendu(rej[g, p], ref[h, p])
            assert ligne["cosinus"][f"s{h}"] == pytest.approx(attendu)


TOLERANCE_RELATIVE = 1e-12
TOLERANCE_ABSOLUE = 1e-15


def _affirmer_recalcul_egal(calcule: object, publie: object, chemin: str = "artefact") -> None:
    """Compare le recalcul a l'artefact publie et nomme la premiere feuille qui differe.

    L'egalite exacte des flottants n'est pas reproductible d'une machine a l'autre :
    `cosinus`, `np.dot` et `np.linalg.norm` sont des reductions BLAS dont l'ordre de
    sommation suit le processeur du runner. Mesure du 2026-12-04 (run 47377487604) :
    le recalcul reproduit a l'identique 10 des 13 items, dont les 80 cosinus de
    l'attribution, et differe d'un ulp sur quelques feuilles de normes, ratios et
    projections. La tolerance laisse quatre ordres de grandeur au bruit d'arrondi et
    reste huit ordres sous les ecarts que l'attribution interprete (de -4,2e-4 a
    +2,7e-4 entre la meme graine et la meilleure autre). Les cles, longueurs, entiers,
    booleens et textes restent compares exactement.
    """
    if isinstance(publie, dict):
        assert isinstance(calcule, dict), chemin
        assert set(calcule) == set(publie), chemin
        for cle, valeur in publie.items():
            _affirmer_recalcul_egal(calcule[cle], valeur, f"{chemin}.{cle}")
    elif isinstance(publie, list):
        assert isinstance(calcule, list), chemin
        assert len(calcule) == len(publie), chemin
        for index, valeur in enumerate(publie):
            _affirmer_recalcul_egal(calcule[index], valeur, f"{chemin}[{index}]")
    elif isinstance(publie, bool):
        assert calcule is publie, chemin
    elif isinstance(publie, int):
        assert calcule == publie and isinstance(calcule, int), chemin
    elif isinstance(publie, float):
        assert calcule == pytest.approx(publie, rel=TOLERANCE_RELATIVE, abs=TOLERANCE_ABSOLUE), chemin
    else:
        assert calcule == publie, chemin


def test_artefact_publie_se_recalcule() -> None:
    series = SCRIPTS.parent
    runs, artefact = series / "runs", series / "runs" / "ict25a_N_2B_rejeu_cosinus.json"
    if not all(m.chemin_npz(runs, c, g).exists() for c in ("reference", "rejeu") for g in m.GRAINES) or not artefact.exists():
        pytest.skip("npz ou artefact absents de ce checkout")
    recalcule = m.mesurer(runs)
    publie = json.loads(artefact.read_text(encoding="utf-8"))
    _affirmer_recalcul_egal(recalcule, publie)


def test_oracle_du_recalcul_refuse_un_ecart_reel() -> None:
    """La tolerance absorbe l'arrondi BLAS, jamais un changement de mesure ni de forme."""
    publie = {"cosinus": 0.9821481015335402, "graine": 0, "bonne": True, "prompt": "p01", "paires": [1.0, 2.0]}
    _affirmer_recalcul_egal(publie, publie)
    _affirmer_recalcul_egal({**publie, "cosinus": publie["cosinus"] * (1 + 1e-14)}, publie)
    with pytest.raises(AssertionError):
        _affirmer_recalcul_egal({**publie, "cosinus": publie["cosinus"] * (1 - 1e-9)}, publie)
    with pytest.raises(AssertionError):
        _affirmer_recalcul_egal({**publie, "cosinus": 1}, publie)  # un flottant devenu entier
    with pytest.raises(AssertionError):
        _affirmer_recalcul_egal({**publie, "bonne": 1}, publie)  # un booleen devenu entier
    with pytest.raises(AssertionError):
        _affirmer_recalcul_egal({k: v for k, v in publie.items() if k != "prompt"}, publie)  # cle absente
    with pytest.raises(AssertionError):
        _affirmer_recalcul_egal({**publie, "paires": [1.0]}, publie)  # liste raccourcie
    with pytest.raises(AssertionError):
        _affirmer_recalcul_egal({**publie, "prompt": "p02"}, publie)  # texte change
