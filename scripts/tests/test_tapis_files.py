"""Files d'actions par role (#29540, T4-a) : D.5 -- chaque tete bloquee recoit
une action, jamais un saut. Le classement est pur : il compose la sortie de
``tapis_simple.py tirer --json`` et celle de ``claims_sans_avancee.py claims``."""
from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import tapis_files as tf

MAINTENANT = "2026-12-18T08:00:00Z"


def grain(n: int, prs=(), titre: str = "") -> dict:
    return {"numero": n, "titre": titre or f"grain {n}", "prs_ouvertes": list(prs)}


def tirage(grains=(), conteneurs=(), urne=()) -> dict:
    return {"maintenant": MAINTENANT, "grains": list(grains),
            "conteneurs": list(conteneurs), "urne_plus_vieilles": list(urne)}


def claim(issue: int, lane: str, age: float, avancee: bool = False) -> dict:
    entree = {"issue": issue, "lane": lane, "age_heures": age,
              "chaine_depuis": "2026-12-16T00:00:00Z"}
    if avancee:
        entree["derniere_avancee"] = {"type": "pr", "pr": 900, "quand": "2026-12-17T00:00:00Z"}
    return entree


def claims(*sans, avec=()) -> dict:
    return {"mode": "claims", "seuil_heures": 0.0,
            "claims": list(sans), "claims_avec_avancee": list(avec)}


# --- D.5, ligne par ligne ---------------------------------------------------

def test_grain_avec_pr_ouverte_part_en_revue():
    r = tf.classer(tirage([grain(10, prs=[555])]), claims())
    items = r["roles"]["revue"]
    assert len(items) == 1 and items[0]["numero"] == 10
    assert items[0]["action"] == "finir, rebaser, fusionner la PR #555"
    assert "ai-01" in items[0]["pour"]
    assert r["compte"]["worker"] == 0


def test_pr_ouverte_prime_sur_un_claim_perime():
    # Un claim sans PR creee depuis peut coexister avec une PR ouverte
    # anterieure au claim : la regle D.5 de la PR ouverte passe devant.
    r = tf.classer(tirage([grain(10, prs=[555])]),
                   claims(claim(10, "myia-po-2023:CoursIA", 50.0)))
    assert [it["numero"] for it in r["roles"]["revue"]] == [10]
    assert r["roles"]["relance"] == []


def test_claim_de_plus_de_deux_cycles_sans_pr_part_en_relance():
    r = tf.classer(tirage([grain(11)]), claims(claim(11, "myia-po-2024:CoursIA", 30.0)))
    items = r["roles"]["relance"]
    assert len(items) == 1
    assert items[0]["pour"] == "secretaire"
    assert "myia-po-2024:CoursIA" in items[0]["action"]
    assert "[RELEASED]" in items[0]["action"]
    assert items[0]["age_heures"] == 30.0


def test_claim_recent_reste_en_service():
    r = tf.classer(tirage([grain(12)]), claims(claim(12, "myia-po-2025:CoursIA", 3.0)))
    items = r["roles"]["en_service"]
    assert len(items) == 1 and items[0]["pour"].startswith("aucun")
    assert r["roles"]["relance"] == [] and r["roles"]["worker"] == []


def test_claim_avec_avancee_reste_en_service_meme_perime():
    r = tf.classer(tirage([grain(13)]),
                   claims(avec=[claim(13, "myia-po-2023:CoursIA", 40.0, avancee=True)]))
    assert [it["numero"] for it in r["roles"]["en_service"]] == [13]
    assert r["roles"]["relance"] == []


def test_le_seuil_est_strictement_depasse():
    # 2 cycles x 4 h = 8 h : a 8.0 h pile le claim est encore en service.
    r = tf.classer(tirage([grain(14), grain(15)]),
                   claims(claim(14, "l", 8.0), claim(15, "l", 8.1)))
    assert r["seuil_heures"] == 8.0
    assert [it["numero"] for it in r["roles"]["en_service"]] == [14]
    assert [it["numero"] for it in r["roles"]["relance"]] == [15]


def test_grain_libre_part_en_worker():
    r = tf.classer(tirage([grain(16)]), claims())
    items = r["roles"]["worker"]
    assert len(items) == 1 and items[0]["pour"] == "tirage"


# --- conteneurs et urne : l'adjoint ------------------------------------------

def test_conteneur_part_a_l_adjoint_pour_decouper_une_fille():
    r = tf.classer(tirage(conteneurs=[{"numero": 77, "titre": "EPIC"}]), claims())
    items = r["roles"]["adjoint"]
    assert len(items) == 1
    assert items[0]["objet"] == "conteneur" and items[0]["pour"] == "adjoint"
    assert "fille mesuree" in items[0]["action"]


def test_issue_de_l_urne_part_a_l_adjoint_pour_statuer():
    r = tf.classer(tirage(urne=[{"numero": 88, "titre": "livree"}]), claims())
    items = r["roles"]["adjoint"]
    assert len(items) == 1 and items[0]["objet"] == "urne"
    assert "statuer" in items[0]["action"]


# --- partition et angle mort -------------------------------------------------

def test_chaque_grain_apparait_une_fois_et_une_seule():
    t = tirage([grain(1, prs=[9]), grain(2), grain(3), grain(4)],
               conteneurs=[{"numero": 5}], urne=[{"numero": 6}])
    c = claims(claim(2, "l", 30.0), claim(3, "l", 1.0))
    r = tf.classer(t, c)
    vus = [it["numero"] for role in ("revue", "relance", "en_service", "worker")
           for it in r["roles"][role]]
    assert sorted(vus) == [1, 2, 3, 4]
    assert r["total_grains"] == 4
    assert r["total_conteneurs_urne"] == 2
    assert sum(r["compte"].values()) == 6


def test_sans_claims_l_angle_mort_est_dit():
    r = tf.classer(tirage([grain(20), grain(21)]), None)
    assert r["claims_lus"] is False
    assert r["sans_claims"] == 2
    assert r["roles"]["relance"] == [] and r["roles"]["en_service"] == []


def test_deux_claims_sur_la_meme_issue_le_plus_ancien_parle():
    r = tf.classer(tirage([grain(22)]),
                   claims(claim(22, "lane-recente", 2.0),
                          claim(22, "lane-ancienne", 20.0)))
    assert [it["lane"] for it in r["roles"]["relance"]] == ["lane-ancienne"]


def test_le_texte_dit_l_origine_des_claims_manquants():
    # Sans l'origine posee par l'organe (T4-b), l'angle mort reste « claims NON
    # fournis » ; avec elle, une lecture echouee se dit ILLISIBLE -- jamais
    # « sans claim ».
    r = tf.classer(tirage([grain(23)]), None)
    assert "claims NON fournis" in tf.texte(r)
    r["claims_lecture"] = "ILLISIBLE -- files rendues sans relance ni en_service"
    rendu = tf.texte(r)
    assert "ILLISIBLE" in rendu and "claims NON fournis" not in rendu


# --- CLI et rendu texte -------------------------------------------------------

def test_cli_json_et_texte(tmp_path: Path, capsys):
    t = tmp_path / "tirage.json"
    c = tmp_path / "claims.json"
    t.write_text(json.dumps(tirage([grain(1, prs=[9]), grain(2)])), encoding="utf-8")
    c.write_text(json.dumps(claims(claim(2, "l", 30.0))), encoding="utf-8")
    assert tf.main(["--tirage", str(t), "--claims", str(c), "--json"]) == 0
    sortie = json.loads(capsys.readouterr().out)
    assert sortie["compte"]["revue"] == 1 and sortie["compte"]["relance"] == 1
    assert tf.main(["--tirage", str(t), "--claims", str(c)]) == 0
    texte = capsys.readouterr().out
    assert "revue (1) : #1" in texte and "relance (1) : #2" in texte


def test_cli_tirage_illisible_exit_2(tmp_path: Path):
    assert tf.main(["--tirage", str(tmp_path / "absent.json")]) == 2
