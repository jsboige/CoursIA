"""Le flux declare (#29540, T3-c) -- D.4 point 3 : grammaire du marqueur,
validation, dernier marqueur gagnant, et mesure de la part sur les fusions."""
from __future__ import annotations

import sys
from datetime import UTC, datetime
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import tapis_flux as tf
import tapis_tampon as tt

MAINTENANT = datetime(2026, 12, 22, 8, 0, tzinfo=UTC)
FUSION = "2026-12-22T01:00:00Z"    # dans la fenetre 24 h de MAINTENANT
AVANT = "2026-12-20T01:00:00Z"     # hors fenetre
SEIGE = "myia-ai-01:CoursIA"


def commentaire(corps: str, quand: str = "2026-12-21T10:00:00Z") -> dict:
    return {"body": corps, "created_at": quand}


def flux(part: int = 15, motif: str = "densite du pool", echeance: str = "2027-01-31",
         lane: str = SEIGE) -> str:
    return (f"[TAMPON] lane {lane} -- flux: {part} % ; motif: {motif} ; "
            f"echeance: {echeance}")


def cache(*entrees: list) -> dict:
    """Un cache ``recentes`` : entrees ``[quand, cibles]`` ou ``[quand, cibles, siege]``."""
    return {i: e for i, e in enumerate(entrees)}


# --- la grammaire ---------------------------------------------------------------

def test_un_marqueur_de_flux_est_lu():
    d, journal = tf.decision(tf.evenements(29540, [commentaire(flux())]), MAINTENANT)
    assert d is not None
    assert d["source"] == "flux" and d["part"] == 15 and d["part_pct"] == 0.15
    assert d["motif"] == "densite du pool" and d["echeance"] == "2027-01-31"
    assert d["lane"] == SEIGE and d["expire"] is False
    assert journal and journal[0]["verdict"] == "lu"


def test_un_tampon_sans_champ_flux_n_est_pas_un_flux():
    # Un tampon de retenue ordinaire n'est pas un flux : il n'est meme pas lu.
    corps = "[TAMPON] lane myia-ai-01:CoursIA -- prochain: 2027-01-01 ; cadence: 7"
    assert tf.evenements(29540, [commentaire(corps)]) == []
    assert tf.decision([], MAINTENANT) == (None, [])


def test_le_tampon_ignore_un_marqueur_de_flux():
    # Le flux n'est PAS une retenue : le tampon le laisse passer.
    d, journal = tt.decision(tt.evenements(29540, [commentaire(flux())]), ouverts={})
    assert d is None
    assert journal[0]["verdict"] == "ignore"


def test_le_dernier_marqueur_gagne():
    fil = [commentaire(flux(15), "2026-12-21T10:00:00Z"),
           commentaire(flux(20, "marathon"), "2026-12-21T18:00:00Z")]
    d, _ = tf.decision(tf.evenements(29540, fil), MAINTENANT)
    assert d is not None and d["part"] == 20 and d["motif"] == "marathon"


def test_lane_non_autorisee_ignoree():
    d, journal = tf.decision(tf.evenements(29540, [commentaire(flux(lane="myia-po-2026:CoursIA-2"))]),
                              MAINTENANT)
    assert d is None and journal[0]["verdict"] == "ignore"
    assert "non autorisee" in journal[0]["motif"]


def test_lane_illisible_ignoree():
    d, journal = tf.decision(tf.evenements(29540, [commentaire("[TAMPON] -- flux: 15 % ; "
                                                      "motif: densite ; echeance: 2027-01-01")]),
                              MAINTENANT)
    assert d is None and "lane illisible" in journal[0]["motif"]


def test_part_hors_bornes_ignoree():
    d, journal = tf.decision(tf.evenements(29540, [commentaire(flux(150))]), MAINTENANT)
    assert d is None and "hors bornes" in journal[0]["motif"]


def test_motif_absent_ignoree():
    corps = "[TAMPON] lane myia-ai-01:CoursIA -- flux: 15 % ; echeance: 2027-01-31"
    d, journal = tf.decision(tf.evenements(29540, [commentaire(corps)]), MAINTENANT)
    assert d is None and "motif absent" in journal[0]["motif"]


def test_echeance_absente_ignoree():
    corps = "[TAMPON] lane myia-ai-01:CoursIA -- flux: 15 % ; motif: densite"
    d, journal = tf.decision(tf.evenements(29540, [commentaire(corps)]), MAINTENANT)
    assert d is None and "echeance absente" in journal[0]["motif"]


def test_echeance_illisible_ignoree():
    corps = "[TAMPON] lane myia-ai-01:CoursIA -- flux: 15 % ; motif: densite ; echeance: 2027-02-31"
    d, journal = tf.decision(tf.evenements(29540, [commentaire(corps)]), MAINTENANT)
    assert d is None and "illisible" in journal[0]["motif"]


def test_part_zero_retire_le_flux():
    d, journal = tf.decision(tf.evenements(29540, [commentaire(flux(0))]), MAINTENANT)
    assert d is None and journal[0]["verdict"] == "retire"


def test_echeance_passee_expire():
    d, _ = tf.decision(tf.evenements(29540, [commentaire(flux(echeance="2026-12-01"))]),
                        MAINTENANT)
    assert d is not None and d["expire"] is True


def test_le_code_ne_pose_pas_le_marqueur():
    # Un marqueur cite dans un bloc de code n'est pas pose : il n'est pas lu.
    corps = "```\n[TAMPON] lane myia-ai-01:CoursIA -- flux: 15 % ; motif: x ; echeance: 2027-01-01\n```"
    assert tf.evenements(29540, [commentaire(corps)]) == []


# --- la mesure de la part --------------------------------------------------------

def test_part_mesuree_sur_la_fenetre():
    entrees = [[FUSION, [100], "myia-po-2023:CoursIA-2"] for _ in range(4)]
    entrees += [[FUSION, [200], "myia-po-2023:CoursIA-2"] for _ in range(6)]
    m = tf.mesurer_part(cache(*entrees), MAINTENANT, 24, {100})
    assert m["fusions"] == 10 and m["hors_bonus"] == 10
    assert m["fusions_du_flux"] == 4 and m["part"] == 0.4


def test_producteurs_bonus_hors_denominateur():
    entrees = [[FUSION, [100], "myia-ai-01:vllm"] for _ in range(5)]
    entrees += [[FUSION, [200], "myia-po-2023:CoursIA-2"] for _ in range(5)]
    m = tf.mesurer_part(cache(*entrees), MAINTENANT, 24, {100})
    assert m["hors_bonus"] == 5 and m["bonus_ecartes"] == 5
    # Les fusions bonus ne comptent pas comme fusions du flux.
    assert m["fusions_du_flux"] == 0 and m["part"] == 0.0


def test_une_fusion_hors_fenetre_ne_compte_pas():
    entrees = [[AVANT, [100], "myia-po-2023:CoursIA-2"], [FUSION, [200], "myia-po-2023:CoursIA-2"]]
    m = tf.mesurer_part(cache(*entrees), MAINTENANT, 24, {100})
    assert m["fusions"] == 1 and m["fusions_du_flux"] == 0


def test_famille_couvre_l_issue_et_ses_filles():
    parents = {10: None, 11: 10, 12: 10, 13: 11}
    assert tf.famille(parents, 10) == {10, 11, 12}
    assert tf.famille(parents, 11) == {11, 13}
    assert tf.famille({}, 10) == {10}


def test_verdict_au_dessus_de_la_part_declaree():
    declaration = {"part_pct": 0.15, "expire": False}
    assert tf.verdict(declaration, {"part": 0.18, "fusions_du_flux": 9,
                                    "hors_bonus": 50})["etat"] == "au_dessus"
    assert tf.verdict(declaration, {"part": 0.10, "fusions_du_flux": 5,
                                    "hors_bonus": 50})["etat"] == "dans_la_part"
    assert tf.verdict({"part_pct": 0.15, "expire": True}, {"part": 0.02})["etat"] == "expire"


def test_decisions_par_issue():
    par_issue = {29540: [commentaire(flux())], 31742: [commentaire("rien ici")]}
    d, journal = tf.decisions(par_issue, MAINTENANT)
    assert set(d) == {29540} and d[29540]["part"] == 15
    assert len(journal) == 1 and journal[0]["verdict"] == "lu"
