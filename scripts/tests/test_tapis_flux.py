"""Le flux declare (#29540, T3-c) -- D.4 point 3 : grammaire du marqueur,
validation, dernier marqueur gagnant, et mesure de la part sur les fusions."""
from __future__ import annotations

import json
import sys
from datetime import UTC, datetime, timedelta
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import tapis_flux as tf
import tapis_simple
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


def retenue(quand: str = "2026-12-21T18:00:00Z") -> str:
    return "[TAMPON] lane myia-ai-01:CoursIA -- prochain: 2027-01-01 ; motif: densite du pool"


def test_un_flux_pose_apres_une_retenue_ne_l_annule_pas():
    # Un flux ne retient pas, et n'annule pas non plus : la retenue ecrite
    # avant lui reste la decision du tampon.
    fil = [commentaire(retenue(), "2026-12-21T10:00:00Z"),
           commentaire(flux(), "2026-12-21T18:00:00Z")]
    d, journal = tt.decision(tt.evenements(29540, fil), ouverts={})
    assert d is not None and d["prochain"] == "2027-01-01"
    assert [j["verdict"] for j in journal] == ["ignore", "lu"]


def test_un_flux_pose_avant_une_retenue_ne_la_censure_pas():
    fil = [commentaire(flux(), "2026-12-21T10:00:00Z"),
           commentaire(retenue(), "2026-12-21T18:00:00Z")]
    d, journal = tt.decision(tt.evenements(29540, fil), ouverts={})
    assert d is not None and d["prochain"] == "2027-01-01"
    assert [j["verdict"] for j in journal] == ["ignore", "lu"]


def test_un_flux_qui_porte_un_champ_de_tampon_reste_un_tampon():
    # Le flux n'ecarte que les marqueurs qui ne portent QUE un flux.
    corps = "[TAMPON] lane myia-ai-01:CoursIA -- flux: 15 % ; motif: x ; prochain: 2027-01-01"
    d, journal = tt.decision(tt.evenements(29540, [commentaire(corps)]), ouverts={})
    assert d is not None and d["prochain"] == "2027-01-01"
    assert [j["verdict"] for j in journal] == ["lu"]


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


def test_une_echeance_accentuee_est_lue():
    # Le marqueur est ecrit a la main : l'orthographe accentuee se lit aussi.
    corps = ("[TAMPON] lane myia-ai-01:CoursIA -- flux: 15 % ; motif: densite ; "
             "échéance: 2027-01-31")
    d, _ = tf.decision(tf.evenements(29540, [commentaire(corps)]), MAINTENANT)
    assert d is not None and d["echeance"] == "2027-01-31"


def test_le_flux_expire_a_la_fin_de_son_dernier_jour():
    d, _ = tf.decision(tf.evenements(29540, [commentaire(flux(echeance="2027-01-31"))]),
                        datetime(2027, 1, 31, 23, 59, tzinfo=UTC))
    assert d is not None and d["expire"] is False
    d2, _ = tf.decision(tf.evenements(29540, [commentaire(flux(echeance="2027-01-31"))]),
                         datetime(2027, 2, 1, 0, 0, tzinfo=UTC))
    assert d2 is not None and d2["expire"] is True


def test_une_mesure_sans_denominateur_est_impossible():
    # 0 fusion sur 0 : la part n'est pas definie. Ce n'est pas « dans la part ».
    declaration = {"part_pct": 0.15, "expire": False}
    v = tf.verdict(declaration, {"part": 0.0, "fusions_du_flux": 0, "hors_bonus": 0})
    assert v["etat"] == "impossible"


def test_une_famille_inconnue_ne_conclut_pas():
    declaration = {"part_pct": 0.15, "expire": False}
    v = tf.verdict(declaration, {"part": 0.0, "fusions_du_flux": 0, "hors_bonus": 3},
                   famille_complete=False)
    assert v["etat"] == "famille_inconnue"


# --- la mesure par la ligne de commande -------------------------------------------

def _historique(monkeypatch, entrees: list[list], parents: dict | None) -> None:
    """Branche l'historique et la table des parents (la table est None = illisible)."""
    monkeypatch.setattr(tapis_simple, "store_dir", lambda: Path("."))
    monkeypatch.setattr(tapis_simple, "lire_historique",
                        lambda dossier: {"recentes": {i: e for i, e in enumerate(entrees)}})
    monkeypatch.setattr(tapis_simple, "lister_parents", lambda *a, **k: parents)
    # Echeance relative a l'horloge du processus : la date absolue
    # 2027-01-31 est passee sous freezeclock (horloge +366 jours) et
    # `expire` court-circuite le verdict attendu (#36374).
    echeance = (datetime.now(UTC) + timedelta(days=30)).strftime("%Y-%m-%d")
    monkeypatch.setattr(
        tf, "commentaires_gh", lambda n: [commentaire(flux(echeance=echeance))])


def test_main_mesure_avec_la_famille_du_parent(monkeypatch, capsys):
    # La famille vient de la table fille -> parent : sans elle, la mesure ne
    # voit que l'issue declaree et conclut a tort « dans la part ».
    maintenant = datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
    _historique(monkeypatch, [[maintenant, [11], "myia-po-2023:CoursIA-2"]], {11: 10})
    rc = tf.main(["--issue", "10", "--json"])
    sortie = json.loads(capsys.readouterr().out)
    assert rc == 0
    f = sortie["flux"][0]
    assert f["cibles"] == [10, 11]
    assert f["mesure"]["fusions_du_flux"] == 1
    assert f["verdict"]["etat"] == "au_dessus"


def test_main_dit_que_la_table_des_parents_est_illisible(monkeypatch, capsys):
    maintenant = datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
    _historique(monkeypatch, [[maintenant, [11], "myia-po-2023:CoursIA-2"]], None)
    rc = tf.main(["--issue", "10", "--json"])
    sortie = json.loads(capsys.readouterr().out)
    assert rc == 2
    assert sortie["famille_complete"] is False
    assert sortie["flux"][0]["verdict"]["etat"] == "famille_inconnue"


def test_main_signale_un_fil_illisible(monkeypatch, capsys):
    _historique(monkeypatch, [], {11: 10})

    def _panne(numero: int) -> list[dict]:
        raise RuntimeError("reseau indisponible")

    monkeypatch.setattr(tf, "commentaires_gh", _panne)
    rc = tf.main(["--issue", "10"])
    sortie = capsys.readouterr().out
    assert rc == 2
    assert "fil illisible : #10" in sortie
    assert "aucun flux declare" not in sortie
