#!/usr/bin/env python3
"""La COUCHE DE DECISION du batch d'issues (#26364, tranche T7).

`scripts/coordination/lane_claim_batch.py` porte la decision du mode batch
de `scripts/check_lane_claim.py` : remappage des codes, lecture du resume
JSON, payload de verdict d'une issue et forme du JSON rendu. Ce module est
PUR : ni reseau, ni disque, ni horloge, ni journal ; il n'importe jamais
l'organe.

Ce fichier verifie trois choses :

- le CONTRAT DE PURETE, sur l'ARBRE SYNTAXTIQUE du module (pas sur son
  texte, et pas sur son comportement observe) ;
- la DECISION elle-meme, cas par cas (les quatre codes, la nomenclature
  humaine, l'abaissement ERROR -> BLOCKED, l'ordre des cles) ;
- le RACCORDEMENT : l'organe appelle bien le module, et rend le verdict
  que le module decrit.

Run: python -m pytest scripts/tests/test_lane_claim_batch.py -q
"""
from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent
REPO_ROOT = SCRIPTS.parent
MODULE_PATH = SCRIPTS / "coordination" / "lane_claim_batch.py"

for _dossier in (SCRIPTS, SCRIPTS / "coordination"):
    if str(_dossier) not in sys.path:
        sys.path.insert(0, str(_dossier))

import lane_claim_batch  # noqa: E402
import check_lane_claim as clc  # noqa: E402


# --- La purete du module, sur son ARBRE SYNTAXTIQUE ------------------------

#: Modules dont la presence prouverait un effet (reseau, disque, horloge,
#: journal, memoire de processus).
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "socket", "urllib", "requests", "http",
    "logging", "io", "tempfile", "shutil", "pathlib", "time", "ftplib",
    "smtplib", "sqlite3", "pickle", "asyncio", "signal", "threading",
}

#: Appels dont la presence prouverait un effet.
APPELS_INTERDITS = {
    "open", "print", "exec", "eval", "compile", "input", "sleep", "system",
    "run", "Popen", "urlopen", "urlretrieve", "getLogger", "read_text",
    "write_text", "read_bytes", "write_bytes", "mkdir", "unlink", "rmtree",
    "remove", "rename", "now", "utcnow", "today", "time", "monotonic",
}


def _arbre_du_module() -> ast.Module:
    """L'arbre syntaxique du module de decision."""
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


def test_le_module_ne_fait_aucun_effet_sur_son_arbre_syntaxique():
    """Ni reseau, ni disque, ni horloge, ni journal -- sur l'ARBRE.

    Le contrat est verifie sur l'arbre, pas sur le texte : un alias
    d'import (`import time as t`) n'echappe pas au test.
    """
    arbre = _arbre_du_module()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                assert racine not in MODULES_INTERDITS, (
                    f"le module de decision n'importe pas {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in MODULES_INTERDITS, (
                f"le module de decision n'importe pas {noeud.module}")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            base = nom.rsplit(".", 1)[-1]
            assert nom not in APPELS_INTERDITS and base not in APPELS_INTERDITS, (
                f"le module de decision n'appelle pas {nom}()")


def test_le_module_ne_depend_pas_de_l_organe():
    """La fleche est a sens unique : le module ne relit pas l'organe."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_lane_claim" not in alias.name
        elif isinstance(noeud, ast.ImportFrom):
            assert "check_lane_claim" not in (noeud.module or "")


def test_le_module_ne_tient_aucun_etat_global():
    """Un module de decision ne se memorise pas.

    Pas de variable globale mutable au niveau module (une cache de verdict,
    un compteur) : une telle variable rendrait le verdict dependant de
    l'ordre des appels. Seuls des noms de CONSTANTES (majuscules) sont
    admis.
    """
    for noeud in _arbre_du_module().body:
        if isinstance(noeud, ast.Assign):
            for cible in noeud.targets:
                assert not isinstance(cible, ast.Name) or cible.id.isupper(), (
                    f"le module de decision tient un etat global : {cible.id}")


# --- La decision : remappage des codes ------------------------------------


def test_le_code_de_verdict_suit_le_code_de_sortie():
    """Les quatre codes de sortie de `_run_check` ont leur nom."""
    assert lane_claim_batch.summarize_run_check_output("", 0) == "FREE"
    assert lane_claim_batch.summarize_run_check_output("", 1) == "BLOCKED"
    assert lane_claim_batch.summarize_run_check_output("", 3) == "IMPLICIT"
    assert lane_claim_batch.summarize_run_check_output("", 2) == "ERROR"


def test_un_exit_2_qui_nomme_son_bloquant_reste_blocked():
    """#22916 -- `NOT_SCOPED` (stderr) et les PRs ouvertes nomment un bloquant."""
    assert (lane_claim_batch.summarize_run_check_output(
        "NOT_SCOPED: this call's declared scope is entirely dead", 2)
        == "BLOCKED")
    assert (lane_claim_batch.summarize_run_check_output(
        "OPEN PR(s) of other lanes touch #42", 2) == "BLOCKED")


def test_un_exit_2_sans_phrase_reste_error():
    """Controle negatif : tout `exit 2` ne devient pas BLOCKED."""
    assert lane_claim_batch.summarize_run_check_output("", 2) == "ERROR"
    assert (lane_claim_batch.summarize_run_check_output(
        "une sortie quelconque, sans ligne-verdict", 2) == "ERROR")


def test_un_code_de_sortie_inconnu_reste_nomme():
    """Un code hors nomenclature est rendu tel quel, jamais masque."""
    assert lane_claim_batch.summarize_run_check_output("", 7) == "EXIT_7"


# --- La decision : le resume JSON -----------------------------------------


_RESUME_BLOQUANT = json.dumps({
    "blocked": True,
    "blocking_lanes": ["myia-po-2099:CoursIA"],
    "active_claims": [{"lane": "myia-po-2099:CoursIA"}],
})

_RESUME_OCCUPIE = json.dumps({
    "occupied_paths": {"palier": ["scripts/x.py"], "vide": []},
})


def test_le_resume_json_se_lit_malgre_la_phrase_humaine():
    """`raw_decode` : le stdout porte une phrase APRES l'objet JSON."""
    stdout = _RESUME_BLOQUANT + "\nCLEAR: no other lane claims #42\n"
    assert lane_claim_batch.blocking_lanes_from_summary(stdout) == [
        "myia-po-2099:CoursIA"]


def test_un_resume_absent_ou_invalide_ne_renvoie_rien():
    """Pas de JSON, JSON invalide, JSON qui n'est pas un objet : rien."""
    assert lane_claim_batch.blocking_lanes_from_summary("") == []
    assert lane_claim_batch.blocking_lanes_from_summary("pas de json") == []
    assert lane_claim_batch.blocking_lanes_from_summary("{pas du json") == []
    assert lane_claim_batch.blocking_lanes_from_summary("[1, 2]") == []
    assert lane_claim_batch.occupied_paths_from_summary("{pas du json") == {}
    assert lane_claim_batch.occupied_paths_from_summary("[1, 2]") == {}


def test_les_chemins_occupes_vides_ne_sont_pas_annonces():
    """#25873 -- une liste vide ne rend aucun chemin a la lane."""
    assert lane_claim_batch.occupied_paths_from_summary(_RESUME_OCCUPIE) == {
        "palier": ["scripts/x.py"]}


def test_un_bloquant_nomme_est_reconnu():
    """#23098 -- le predicat separe le verdict muet du verdict nomme."""
    assert lane_claim_batch.names_a_blocker("") is False
    assert lane_claim_batch.names_a_blocker("gh: rate limit exceeded") is False
    assert lane_claim_batch.names_a_blocker(
        "", stdout_json=_RESUME_BLOQUANT) is True
    assert lane_claim_batch.names_a_blocker(
        "Blocked-by (legacy `blocking_lanes` field") is True
    assert lane_claim_batch.names_a_blocker(
        "BLOCKED: another lane holds an active claim") is True
    assert lane_claim_batch.names_a_blocker(
        "OPEN PR(s) of other lanes touch #42") is True


# --- La decision : la ligne-verdict ---------------------------------------


def test_la_derniere_ligne_verdict_gagne():
    """Le JSON de synthese precede le verdict : c'est le DERNIER qui parle."""
    texte = "CLEAR: ancien\n{\"ok\": true}\nBLOCKED: nouveau\n"
    assert lane_claim_batch.find_verdict_line(texte) == "BLOCKED: nouveau"


def test_la_ligne_verdict_ne_melange_pas_les_flux():
    """Un flux a la fois : stdout d'abord, stderr en repli."""
    assert lane_claim_batch.find_verdict_line("") == ""
    assert lane_claim_batch.find_verdict_line("rien ici") == ""


# --- La decision : le payload de verdict -----------------------------------

#: L'ORDRE des cles est le CONTRAT du JSON rendu : le tapis et la CLI le
#: lisent tel quel.
ORDRE_ATTENDU = ("issue", "exit", "code", "human", "duration", "stderr_tail",
                 "blocker_named", "occupied_paths")


def _verdict(issue, rc, stdout_text, stderr_text="", duration=0.2):
    """Le verdict COMPLET d'une issue, comme l'organe l'assemble : le verdict
    neuf, les decisions du check, puis la cloture (duree, queue de stderr)."""
    verdict = lane_claim_batch.new_issue_verdict(issue)
    lane_claim_batch.decide_issue_verdict(verdict, rc, stdout_text, stderr_text)
    lane_claim_batch.close_issue_verdict(verdict, duration, stderr_text)
    return verdict


def _echec(issue, kind, detail, duration=0.1, stderr_text=""):
    """Le verdict d'un echec, comme l'organe l'assemble quand le check leve."""
    verdict = lane_claim_batch.new_issue_verdict(issue)
    lane_claim_batch.fail_issue_verdict(verdict, kind, detail)
    lane_claim_batch.close_issue_verdict(verdict, duration, stderr_text)
    return verdict


def test_le_payload_a_l_ordre_des_cles_attendu():
    """L'ordre des cles du payload est fixe (contrat du JSON rendu)."""
    verdict = _verdict("42", 0, "CLEAR: x\n", "", 1.5)
    assert tuple(verdict) == ORDRE_ATTENDU


def test_un_verdict_libre_nomme_le_verdict():
    """Le champ `human` porte la phrase du verdict, pas un code nu."""
    verdict = _verdict(
        "42", 0, "CLEAR: no other lane claims #42\n", "")
    assert verdict["code"] == "FREE"
    assert verdict["exit"] == 0
    assert verdict["human"] == "CLEAR: no other lane claims #42"
    assert verdict["blocker_named"] is False
    assert verdict["occupied_paths"] == {}


def test_un_verdict_sans_phrase_rend_le_code_entre_parentheses():
    """Pas de ligne-verdict : le code entre parentheses."""
    verdict = _verdict("42", 2, "", "", 0.1)
    assert verdict["code"] == "ERROR"
    assert verdict["human"] == "(ERROR)"


def test_les_lanes_bloquantes_dominent_le_libelle_humain():
    """#22983 -- meme libelle que le reducteur historique du picker."""
    stdout = _RESUME_BLOQUANT + "\nCLEAR: no other lane claims #42\n"
    verdict = _verdict("42", 2, stdout, "", 0.2)
    assert verdict["code"] == "BLOCKED"
    assert verdict["human"] == "BLOQUE par myia-po-2099:CoursIA"
    assert verdict["blocker_named"] is True


def test_error_ne_descend_jamais_vers_free():
    """La clause n'ABAISSE que ERROR vers BLOCKED, jamais l'inverse."""
    stdout = _RESUME_BLOQUANT + "\n"
    verdict = _verdict("42", 0, stdout, "", 0.2)
    assert verdict["code"] == "FREE"


def test_les_lanes_bloquantes_ne_abaissent_qu_un_exit_2():
    """Un resume qui nomme des lanes ne change que le verdict d'un `exit 2`."""
    stdout = _RESUME_BLOQUANT + "\nCLEAR: no other lane claims #42\n"
    # exit 1 : le code de sortie tranche deja (BLOCKED), le libelle humain
    # reste celui de la ligne-verdict -- le resume n'a rien a ajouter.
    verdict = _verdict("42", 1, stdout, "", 0.2)
    assert verdict["code"] == "BLOCKED"
    assert verdict["human"] == "CLEAR: no other lane claims #42"
    # exit 2 : c'est le resume qui nomme le bloquant, et le libelle change.
    abaisse = _verdict("42", 2, stdout, "", 0.2)
    assert abaisse["code"] == "BLOCKED"
    assert abaisse["human"] == "BLOQUE par myia-po-2099:CoursIA"


def test_le_resume_est_lu_sur_les_deux_flux():
    """#22916 -- le verdict `NOT_SCOPED` part sur stderr."""
    verdict = _verdict("42", 2, "", "NOT_SCOPED: scope mort\n")
    assert verdict["code"] == "BLOCKED"
    assert verdict["human"] == "NOT_SCOPED: scope mort"


def test_le_stderr_tail_est_borne_a_200_caracteres():
    """Les WARN longs sont diagnostiques sans inonder."""
    stderr = "x" * 500
    verdict = _verdict("42", 0, "", stderr, 0.2)
    assert len(verdict["stderr_tail"]) == 200


def test_le_humain_est_borne_a_200_caracteres():
    """Une ligne-verdict longue est tronquee."""
    stdout = "CLEAR: " + "y" * 400 + "\n"
    verdict = _verdict("42", 0, stdout, "", 0.2)
    assert len(verdict["human"]) == 200


# --- La decision : les echecs de lecture -----------------------------------


def test_un_echec_de_lecture_a_six_cles():
    """Pas de verdict rendu : ni `blocker_named` ni `occupied_paths`."""
    verdict = _echec("42", lane_claim_batch.FAILURE_FROM_JSON, "boom")
    assert tuple(verdict) == ("issue", "exit", "code", "human", "duration",
                             "stderr_tail")
    assert verdict["code"] == "ERROR"
    assert verdict["exit"] is None
    assert verdict["human"] == "from-json: boom"


def test_les_trois_origines_d_echec_sont_nommees():
    """Trois libelles, trois origines : jamais un message melange."""
    assert (_echec("42", lane_claim_batch.FAILURE_GH, "rate limit")["human"]
            == "gh: rate limit")
    assert (_echec("42", lane_claim_batch.FAILURE_EXCEPTION, "RuntimeError")["human"]
            == "(batch indisponible: RuntimeError)")


def test_une_origine_d_echec_inconnue_est_refusee():
    """Une origine non declaree ne rend pas un verdict silencieux."""
    try:
        _echec("42", "inconnu", "x")
    except ValueError:
        return
    raise AssertionError("une origine d'echec inconnue doit lever")


# --- La decision : la forme du JSON rendu -----------------------------------


def test_la_forme_du_json_rendu_est_fixe():
    """Mode, lane, n_issues, results, phases, total_wall : dans cet ordre."""
    sortie = lane_claim_batch.build_batch_output(
        "ma:lane", ["1", "2"], {"1": {}}, [], 0.5)
    assert tuple(sortie) == ("mode", "lane", "n_issues", "results", "phases",
                            "total_wall")
    assert sortie["mode"] == "batch"
    assert sortie["n_issues"] == 2


def test_le_compte_des_issues_demandees_n_est_pas_le_compte_des_resultats():
    """La meme issue demandee deux fois : deux demandes, un resultat."""
    sortie = lane_claim_batch.build_batch_output(
        "ma:lane", ["1", "1"], {"1": {}}, [], 0.5)
    assert sortie["n_issues"] == 2
    assert len(sortie["results"]) == 1


# --- Le raccordement avec l'organe ----------------------------------------


def test_les_coquilles_de_l_organe_deleguent_au_module():
    """Les trois predicats epingles sur l'organe sont ceux du module."""
    assert (clc._summarize_run_check_output("NOT_SCOPED", 2)
            == lane_claim_batch.summarize_run_check_output("NOT_SCOPED", 2))
    assert (clc._find_verdict_line("CLEAR: x")
            == lane_claim_batch.find_verdict_line("CLEAR: x"))
    assert (clc._names_a_blocker("", stdout_json=_RESUME_BLOQUANT)
            == lane_claim_batch.names_a_blocker("", stdout_json=_RESUME_BLOQUANT))


def test_le_batch_de_l_organe_rend_le_verdict_du_module(monkeypatch):
    """Raccordement de bout en bout, sans reseau.

    Le verdict du batch est celui que le module decrit, et les cles sont
    dans l'ordre du contrat.
    """

    def faux_run_check(payload, lane, **kwargs):
        print("BLOCKED: another lane holds an active claim on #42")
        print("NOT_SCOPED: scope mort", file=sys.stderr)
        return 1

    monkeypatch.setattr(clc, "_run_check", faux_run_check)
    monkeypatch.setattr(clc, "_snapshot_issue_payload",
                        lambda issue: {"number": int(issue)})
    sortie = clc.check_issues_batch(["42"], "ma:lane")
    verdict = sortie["results"]["42"]
    assert verdict["code"] == "BLOCKED"
    assert verdict["exit"] == 1
    assert verdict["human"] == "BLOCKED: another lane holds an active claim on #42"
    assert tuple(verdict) == ORDRE_ATTENDU
    assert sortie["n_issues"] == 1
    assert sortie["mode"] == "batch"


def test_le_batch_de_l_organe_annonce_un_echec_de_lecture(tmp_path):
    """Un `--from-json` illisible rend un verdict ERROR, pas une exception."""
    fichier = tmp_path / "payload.json"
    fichier.write_text("{pas du json", encoding="utf-8")
    sortie = clc.check_issues_batch(["42"], "ma:lane", from_json=str(fichier))
    verdict = sortie["results"]["42"]
    assert verdict["code"] == "ERROR"
    assert verdict["human"].startswith("from-json: ")
    assert verdict["exit"] is None
    assert tuple(verdict) == ("issue", "exit", "code", "human", "duration",
                             "stderr_tail")


def _batch_sans_reseau(monkeypatch, run_check) -> dict:
    """Le verdict d'une issue, sans reseau : le payload et le check sont faux."""
    monkeypatch.setattr(clc, "_run_check", run_check)
    monkeypatch.setattr(clc, "_snapshot_issue_payload",
                        lambda issue: {"number": int(issue)})
    return clc.check_issues_batch(["42"], "ma:lane")["results"]["42"]


def _run_check_libre(payload, lane, **kwargs):
    print("CLEAR: no other lane claims #42")
    return 0


def _decision_qui_leve(*args, **kwargs):
    raise RuntimeError("resume casse")


# --- Le verdict d'une issue SURVIT a une decision qui leve -------------------
# Comportement de l'organe d'avant l'extraction (#26364, tranche T7) : le
# verdict nait AVANT le check et se remplit decision par decision. Ce qui a
# deja ete decide -- le code de sortie en tete -- ne disparait pas parce
# qu'une decision ulterieuse leve.


def test_une_decision_qui_leve_garde_le_code_de_sortie_du_check(monkeypatch):
    """Le code de sortie est une MESURE : la decision qui leve ne l'efface pas."""
    monkeypatch.setattr(lane_claim_batch, "summarize_run_check_output",
                        _decision_qui_leve)
    verdict = _batch_sans_reseau(monkeypatch, _run_check_libre)
    assert verdict["exit"] == 0
    assert verdict["code"] == "ERROR"
    assert verdict["human"] == "(batch indisponible: RuntimeError)"


def test_une_decision_qui_leve_garde_ce_qui_a_deja_ete_decide(monkeypatch):
    """Les decisions deja posees restent, dans leur ordre ; celle qui a leve
    n'est pas inventee."""
    monkeypatch.setattr(lane_claim_batch, "occupied_paths_from_summary",
                        _decision_qui_leve)
    verdict = _batch_sans_reseau(monkeypatch, _run_check_libre)
    assert verdict["exit"] == 0
    assert verdict["code"] == "ERROR"
    assert verdict["blocker_named"] is False
    assert tuple(verdict) == ("issue", "exit", "code", "human", "duration",
                             "stderr_tail", "blocker_named")


def test_un_check_qui_leve_ne_porte_aucun_code_de_sortie(monkeypatch):
    """Temoin : le check lui-meme a leve, aucun code de sortie n'a ete
    mesure -- `exit` reste inconnu et le verdict garde ses six cles."""

    def check_qui_leve(payload, lane, **kwargs):
        raise KeyError("check casse")

    verdict = _batch_sans_reseau(monkeypatch, check_qui_leve)
    assert verdict["exit"] is None
    assert verdict["code"] == "ERROR"
    assert verdict["human"] == "(batch indisponible: KeyError)"
    assert tuple(verdict) == ("issue", "exit", "code", "human", "duration",
                             "stderr_tail")


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
