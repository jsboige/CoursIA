#!/usr/bin/env python3
"""Tests du module pur de decision de la garde de variance (#31033).

Le module porte la DECISION : fusion du log glissant, calcul du seuil,
forme du signal. Il ne parle a personne -- ni reseau, ni disque, ni
horloge -- et son API rend une decision que le workflow applique.

Les scenarios demandes sont ici : log vide, un seul passage, seuil franchi,
seuil non franchi, entree perimee de plus de 24 h, log corrompu -- et le
chemin « pas de signal, rien a creer ».
"""

from __future__ import annotations

import ast
import json
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]

# Le module vit dans scripts/ci (convention scripts/tests : cf
# test_check_absorbed_check_run_identity.py ; scripts-tests.yml collecte
# scripts/tests, pas scripts/ci).
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

from runner_variance_decision import (  # noqa: E402
    DATA_BRANCH,
    LOG_FILE_NAME,
    decide,
    evaluate_signals,
    find_slow_instances,
    merge_log,
    parse_log_document,
    render_log_document,
)

NOW = datetime(2026, 12, 7, 18, 0, 0, tzinfo=timezone.utc)
BASE = datetime(2026, 12, 7, 17, 0, 0, tzinfo=timezone.utc)


def _host_of(runner_name: object) -> str | None:
    """Derivation d'hote de test : meme convention que l'organe de mesure."""
    if not isinstance(runner_name, str) or not runner_name:
        return None
    head, sep, tail = runner_name.rpartition("-")
    if sep and head and tail.isdigit():
        return head
    return None


def _job(name: str, runner: str | None, minutes: float,
         conclusion: str = "success") -> dict:
    started = BASE
    return {
        "name": name,
        "status": "completed",
        "conclusion": conclusion,
        "started_at": started.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "completed_at": (started + timedelta(minutes=minutes)).strftime(
            "%Y-%m-%dT%H:%M:%SZ"),
        "runner_name": runner,
    }


def _run(jobs: list[dict]) -> dict:
    return {"name": "CI", "jobs": jobs}


def _fenetre(lent: str | None = None, minutes_lent: float = 7.0,
             minutes_rapide: float = 2.0, taille: int = 4) -> dict:
    """Une fenetre de 4 jobs : un runner lent (au-dela de 3x la mediane)."""
    jobs = []
    for index in range(taille):
        runner = lent if (lent and index == 1) else f"pool-{index}"
        minutes = minutes_lent if (lent and index == 1) else minutes_rapide
        jobs.append(_job("tests", runner, minutes))
    return _run(jobs)


def _document(entries: list[dict], signaled: dict[str, int]) -> str:
    """Le log glissant tel qu'il est ecrit sur la branche de donnees."""
    return render_log_document(entries, signaled)


# --- Le log, ses formes et ses bords ---------------------------------------


def test_le_log_vide_donne_un_log_vide():
    """Un document vide rend un log vide, pas une erreur."""
    assert parse_log_document("") == ([], {})
    assert parse_log_document("   ") == ([], {})


def test_un_document_corrompu_repart_a_zero():
    """Un log corrompu ne fait pas planter la garde : il repart de zero.

    Le support est un fichier de la branche de donnees : une ecriture
    tronquee doit laisser la garde mesurer, pas la faire echouer.
    """
    assert parse_log_document('{"entries": [{"ts": ') == ([], {})
    assert parse_log_document("pas du json") == ([], {})
    assert parse_log_document("[1, 2, 3]") == ([], {})
    assert parse_log_document('{"entries": "pas une liste"}') == ([], {})


def test_le_document_se_relit_identique():
    """Le document ecrit se relit : les entrees et l'etat de signalement."""
    log = merge_log([], find_slow_instances([_fenetre("pool-1")]), NOW,
                    _host_of)
    document = _document(log, {"pool-1": 1})
    entries, signaled = parse_log_document(document)
    assert entries == log
    assert signaled == {"pool-1": 1}


def test_une_entree_perimee_de_plus_de_24h_ne_compte_plus():
    """Une entree de plus de 24 h sort du log : son hit ne compte plus."""
    lent = _fenetre("pool-1")
    log = merge_log([], find_slow_instances([lent]), NOW - timedelta(hours=25),
                    _host_of)
    log = merge_log(log, {}, NOW, _host_of)
    assert evaluate_signals(log) == []


# --- Le seuil, qui est un contrat ------------------------------------------


def test_un_seul_passage_ne_signale_pas():
    """Une instance lente ne suffit pas : il en faut deux sur 24 h."""
    verdict = decide([_fenetre("pool-1")], "", NOW, _host_of)
    assert verdict["all_signals"] == []
    assert verdict["signals"] == []
    assert verdict["issues"] == []


def test_le_seuil_franchi_signale_le_runner_et_son_hote():
    """Deux instances lentes du meme runner : le signal porte runner et hote.

    Le log precedent porte le passage d'il y a deux heures, la mesure
    courante apporte le second passage : deux hits, le seuil est franchi.
    """
    lent = _fenetre("pool-1")
    log = merge_log([], find_slow_instances([lent]), NOW - timedelta(hours=2),
                    _host_of)
    verdict = decide([lent], _document(log, {}), NOW, _host_of)
    assert len(verdict["signals"]) == 1
    signal = verdict["signals"][0]
    assert signal["runner"] == "pool-1"
    assert signal["host"] == "pool"
    assert signal["hit_count"] == 2


def test_le_seuil_non_franchi_ne_signale_pas():
    """2x la mediane du pool n'est pas un signal : le seuil est 3x."""
    fenetre = _run([
        _job("tests", "pool-1", 4.0),
        _job("tests", "pool-0", 2.0),
        _job("tests", "pool-2", 2.0),
        _job("tests", "pool-3", 2.0),
    ])
    verdict = decide([fenetre], "", NOW, _host_of)
    assert verdict["window_slow_runners"] == []
    assert verdict["issues"] == []


def test_le_job_tue_par_timeout_compte_comme_instance_lente():
    """Le job tue par timeout-minutes est l'instance lente canonique."""
    fenetre = _run([
        _job("tests", "pool-1", 15.0, conclusion="failure"),
        _job("tests", "pool-0", 3.0),
        _job("tests", "pool-2", 3.0),
        _job("tests", "pool-3", 3.0),
    ])
    lent = find_slow_instances([fenetre])
    assert "pool-1" in lent
    assert lent["pool-1"][0]["conclusion"] == "failure"


def test_deux_runners_distincts_deux_hotes():
    """Le signalement nomme le runner ET son hote (prefixe avant le slot)."""
    jobs = [_job("tests", f"hostX-docker-{index}",
                 7.0 if index == 9 else 2.0) for index in range(10)]
    log = merge_log([], find_slow_instances([_run(jobs)]), NOW, _host_of)
    log = merge_log(log, find_slow_instances([_run(jobs)]),
                    NOW + timedelta(minutes=5), _host_of)
    signals = evaluate_signals(log)
    assert len(signals) == 1
    assert signals[0]["runner"] == "hostX-docker-9"
    assert signals[0]["host"] == "hostX-docker"


def test_le_pool_trop_petit_ne_signale_pas():
    """Trois instances : sous le pool de quatre, il n'y a pas de mediane."""
    fenetre = _run([
        _job("tests", "pool-1", 30.0),
        _job("tests", "pool-0", 2.0),
        _job("tests", "pool-2", 2.0),
    ])
    assert find_slow_instances([fenetre]) == {}


def test_la_mediane_trop_basse_ne_signale_pas():
    """Tripler huit secondes de bruit n'est pas un signal."""
    fenetre = _run([
        _job("lint", "pool-1", 0.4),
        _job("lint", "pool-0", 0.1),
        _job("lint", "pool-2", 0.1),
        _job("lint", "pool-3", 0.1),
    ])
    assert find_slow_instances([fenetre]) == {}


def test_le_compte_croit_resignale_le_runner():
    """Un runner deja signale n'est re-signale que si son compte AUGMENTE."""
    lent = _fenetre("pool-1")
    log = merge_log([], find_slow_instances([lent]), NOW - timedelta(hours=2),
                    _host_of)
    verdict = decide([lent], _document(log, {}), NOW, _host_of)
    assert len(verdict["signals"]) == 1
    assert verdict["signals"][0]["hit_count"] == 2

    # Un passage sans instance lente : le compte ne bouge pas, le signal
    # n'est pas rejoue.
    entries, signaled = parse_log_document(verdict["log_document"])
    log_constant = merge_log(entries, {}, NOW + timedelta(minutes=30), _host_of)
    verdict_constant = decide([], _document(log_constant, signaled),
                              NOW + timedelta(minutes=30), _host_of)
    assert verdict_constant["signals"] == []
    assert verdict_constant["issues"] == []

    # Une instance lente de plus : le compte croit, le runner est re-signale.
    verdict_croissant = decide([lent], _document(log_constant, signaled),
                               NOW + timedelta(minutes=60), _host_of)
    assert len(verdict_croissant["signals"]) == 1
    assert verdict_croissant["signals"][0]["hit_count"] == 3


def test_le_runner_qui_retombe_pperd_son_etat():
    """Sous le seuil, le runner perd son etat : il sera re-signale."""
    lent = _fenetre("pool-1")
    log = merge_log([], find_slow_instances([lent]), NOW - timedelta(hours=2),
                    _host_of)
    log = merge_log(log, find_slow_instances([lent]), NOW, _host_of)
    log = merge_log(log, {}, NOW + timedelta(hours=25, minutes=1), _host_of)
    verdict = decide([lent], _document(log, {"pool-1": 2}), NOW, _host_of)
    assert verdict["signals"] == []
    assert verdict["log_document"]  # le log vieilli reste ecrit


def test_le_runner_qui_re_accumule_est_resignale():
    """Signal -> silence de plus de 24 h -> re-accumulation : il est re-signale.

    La docstring de `select_new_signals` promet qu'un runner qui retombe sous
    le seuil perd son etat, donc qu'une re-accumulation le re-signale. Seule la
    premiere moitie etait eprouvee : le mutant qui conserve l'ancien etat
    pour les runners absents (`{**signaled, **next_signaled(...)}`) SURVIVAIT a
    la suite. C'est ce test qui le tue -- la couverture manquait, pas le code.
    """
    lent = _fenetre("pool-1")
    # Deux passages a 2 h d'ecart : le compte atteint 2 -> une OUVERTURE.
    v1 = decide([lent], _document([], {}), NOW - timedelta(hours=2), _host_of)
    assert v1["issues"] == []
    v2 = decide([lent], v1["log_document"], NOW, _host_of)
    assert len(v2["issues"]) == 1
    assert v2["issues"][0]["hit_count"] == 2

    # Silence de plus de 24 h : les instances sortent de la fenetre, le runner
    # retombe sous le seuil et son etat disparait de l'etat ecrit.
    t_silence = NOW + timedelta(hours=25, minutes=1)
    v3 = decide([], v2["log_document"], t_silence, _host_of)
    assert v3["signals"] == []
    assert v3["issues"] == []
    assert v3["comments"] == []
    entrees, signaled = parse_log_document(v3["log_document"])
    assert signaled == {}, signaled

    # Re-accumulation : une instance lente ne suffit pas (le seuil est a 2),
    # la seconde fait passer le compte -> le runner est re-signale. Son etat
    # ayant disparu, c'est une OUVERTURE (une issue neuve), pas une croissance.
    t_reprise = NOW + timedelta(hours=26)
    v4 = decide([lent], v3["log_document"], t_reprise, _host_of)
    assert v4["issues"] == []
    v5 = decide([lent], v4["log_document"], t_reprise + timedelta(minutes=1),
                _host_of)
    assert len(v5["signals"]) == 1
    assert v5["signals"][0]["hit_count"] == 2
    assert len(v5["issues"]) == 1, "le runner re-accumule doit etre re-signale"
    assert v5["comments"] == []


def test_la_croissance_du_compte_commente_sans_ouvrir_d_issue():
    """2 -> 3 -> 4 : UNE ouverture, puis DEUX commentaires.

    Le contrat de #31033 : une issue NEUVE a chaque croissance du compte
    remplissait l'urne (un runner lent qui passe de 2 a 3 puis a 4 instances
    ouvrait trois issues). L'issue s'ouvre a la PREMIERE traversee du seuil
    pour ce runner ; ensuite, la croissance se dit en COMMENTAIRE sur l'issue
    ouverte de meme titre -- dont le titre est stable (le runner et son
    hote).
    """
    lent = _fenetre("pool-1")
    # Passage 1 : une entree ancienne + la fenetre courante -> 2 hits.
    log1 = merge_log([], find_slow_instances([lent]), NOW - timedelta(hours=2),
                     _host_of)
    v1 = decide([lent], _document(log1, {}), NOW, _host_of)
    assert len(v1["issues"]) == 1
    assert v1["comments"] == []
    assert v1["issues"][0]["hit_count"] == 2

    # Passage 2 : le compte croit (2 -> 3) -> un commentaire, PAS d'issue.
    v2 = decide([lent], v1["log_document"], NOW + timedelta(hours=1), _host_of)
    assert v2["issues"] == []
    assert len(v2["comments"]) == 1
    assert v2["comments"][0]["hit_count"] == 3
    assert v2["comments"][0]["previous_count"] == 2
    # Le commentaire porte le MEME titre que l'issue : c'est lui qui permet
    # de retrouver l'issue ouverte a commenter.
    assert v2["comments"][0]["title"] == v1["issues"][0]["title"]
    assert "CROISSANCE pool-1" in v2["comments"][0]["body"]

    # Passage 3 : 3 -> 4 -> un commentaire de plus, toujours pas d'issue.
    v3 = decide([lent], v2["log_document"], NOW + timedelta(hours=2), _host_of)
    assert v3["issues"] == []
    assert len(v3["comments"]) == 1
    assert v3["comments"][0]["hit_count"] == 4
    assert v3["comments"][0]["previous_count"] == 3


def test_le_compte_inchange_ne_commente_pas():
    """Le filtre par COMPTE tient : un compte stable ne dit rien de neuf.

    Ni issue, ni commentaire -- le journal de l'issue de signal ne recoit
    pas un message identique a chaque passage.
    """
    lent = _fenetre("pool-1")
    log = merge_log([], find_slow_instances([lent]), NOW - timedelta(hours=2),
                    _host_of)
    v1 = decide([lent], _document(log, {}), NOW, _host_of)
    # Un passage sans instance lente : le compte ne bouge pas.
    entries, signaled = parse_log_document(v1["log_document"])
    log_constant = merge_log(entries, {}, NOW + timedelta(minutes=30), _host_of)
    v2 = decide([], _document(log_constant, signaled),
                NOW + timedelta(minutes=30), _host_of)
    assert v2["issues"] == []
    assert v2["comments"] == []


# --- Le chemin « pas de signal, rien a creer » ------------------------------


def test_pas_de_signal_ne_cree_rien():
    """Pas de signal, pas d'issue : la decision ne porte aucune issue.

    C'est le chemin le plus courant (une fenetre sur deux sans double
    instance lente) : il ne doit RIEN creer -- ni issue, ni signalement.
    """
    verdict = decide([_fenetre("pool-1")], "", NOW, _host_of)
    assert verdict["signals"] == []
    assert verdict["issues"] == []
    assert verdict["advisory"] is True
    # Le log, lui, est vieilli : sans cette ecriture, l'instance lente du
    # passage ne s'accumulerait pas et le seuil de 2 hits sur 24 h ne
    # pourrait jamais s'atteindre.
    assert json.loads(verdict["log_document"])["entries"]


def test_le_signal_nomme_le_runner_l_hote_et_l_extrait_du_log():
    """L'issue de signal porte le runner, l'hote et l'extrait du log."""
    lent = _fenetre("pool-1")
    log = merge_log([], find_slow_instances([lent]), NOW - timedelta(hours=2),
                    _host_of)
    verdict = decide([lent], _document(log, {}), NOW, _host_of)
    assert len(verdict["issues"]) == 1
    issue = verdict["issues"][0]
    assert issue["runner"] == "pool-1"
    assert issue["host"] == "pool"
    assert "pool-1" in issue["title"] and "pool" in issue["title"]
    assert "## SIGNAL pool-1 (hote pool)" in issue["body"]
    # L'extrait du log : chaque instance lente qui a franchi le seuil.
    for hit in verdict["signals"][0]["hits"]:
        assert hit["ts"] in issue["body"]
        assert hit["job"] in issue["body"]
    assert DATA_BRANCH in issue["body"]
    assert LOG_FILE_NAME in issue["body"]


# --- La purete du module ----------------------------------------------------


def _arbre_du_module() -> ast.Module:
    source = (REPO_ROOT / "scripts" / "ci" / "runner_variance_decision.py").read_text(
        encoding="utf-8"
    )
    return ast.parse(source)


def test_le_module_ne_fait_aucune_e_s():
    """Ni reseau, ni disque, ni horloge, ni journal -- sur l'ARBRE SYNTAXTIQUE."""
    arbre = _arbre_du_module()
    modules_interdits = {
        "os", "sys", "subprocess", "socket", "urllib", "requests", "http",
        "logging", "io", "tempfile", "shutil", "pathlib", "time", "ftplib",
        "smtplib", "sqlite3", "pickle",
    }
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module de decision n'importe pas {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                f"le module de decision n'importe pas {noeud.module}")
    appels_interdits = {
        "open", "print", "exec", "eval", "input", "sleep", "system", "run",
        "Popen", "urlopen", "urlretrieve", "getLogger", "read_text",
        "write_text", "read_bytes", "write_bytes", "mkdir", "unlink",
        "rmtree", "remove", "rename", "now", "utcnow", "today", "time",
    }
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            base = nom.rsplit(".", 1)[-1]
            assert nom not in appels_interdits and base not in appels_interdits, (
                f"le module de decision n'appelle pas {nom}()")


def test_le_module_ne_depend_pas_de_l_organe():
    """La fleche est a sens unique : le module ne relit pas l'organe."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_runner_variance" not in alias.name
                assert "measure_runner_demand" not in alias.name
        elif isinstance(noeud, ast.ImportFrom):
            assert "check_runner_variance" not in (noeud.module or "")
            assert "measure_runner_demand" not in (noeud.module or "")


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
