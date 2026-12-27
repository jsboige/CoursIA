#!/usr/bin/env python3
"""La couche de DECISION du verdict, testee sur des fixtures enregistrees.

#26364 (T7) : le CLASSEMENT des checks (regle 6, #10435, #14976) et le
VERDICT final (#13510, #11751, #14976, #15693, #15905) sont sortis de
scripts/pr_gate.py dans scripts/ci/pr_gate_verdict.py -- un module PUR, ni
reseau, ni horloge, ni disque, ni journal.

Ce que ces tests prouvent :
  * les MESSAGES rendus sont les MEMES octets qu'avant l'extraction -- le
    selecteur de titre du balayage
    (scripts/tests/test_stale_sweep_verdict_title.py) et le lecteur
    d'INCONCLUSIVE relisent ces formes ;
  * le CLASSEMENT garde ses quatre seaux et ses annotations : la conclusion
    d'un rouge (#15693), la duree OBSERVEE d'un check qui n'a jamais conclu
    (#15905), le couple status/conclusion d'un check en vol (#14976) ;
  * le module ne parle a PERSONNE (verifie sur son ARBRE SYNTAXTIQUE) et ne
    depend pas de l'organe ;
  * le VOCABULAIRE des formes de verdict ET celui des conclusions restent
    dans l'organe : une seule definition, jamais deux ;
  * la surface de l'organe ne retrecit pas : classify, verdict,
    is_advisory et dedupe_latest restent appeles sous leur nom historique.

Run: python -m pytest scripts/tests/test_pr_gate_verdict.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import pr_gate  # noqa: E402
import pr_gate_verdict  # noqa: E402

MODULE_PATH = REPO_ROOT / "scripts" / "ci" / "pr_gate_verdict.py"
ORGANE_PATH = REPO_ROOT / "scripts" / "pr_gate.py"

# --- fixtures ENREGISTREES ----------------------------------------------------
#
# Formes de check-run reelles : nom, status, conclusion, horodatages, id.
# Les messages attendus sont ceux que la porte rendait AVANT l'extraction,
# octet pour octet.


def check(
    nom,
    conclusion=None,
    status="completed",
    debut=None,
    fin=None,
    rid=1,
):
    """Un check-run, sous la forme que rend l'API."""
    return {
        "name": nom,
        "status": status,
        "conclusion": conclusion,
        "started_at": debut,
        "completed_at": fin,
        "id": rid,
    }


VERDICT_PASS = "PASS -- no failing checks"

VERDICT_ROUGE = "FAIL -- failing checks: Lean CI (failure)"

VERDICT_ROUGE_ET_JAMAIS = (
    "FAIL -- failing checks: Lean CI (failure); checks that never concluded "
    "(rerun the CHILD run -- the cause is not established from the "
    "check-run alone): Stale Guard (stale)"
)

VERDICT_STARVED = (
    "STARVED -- timed out waiting for: Slow CI [in_progress/none] -- a "
    "constituent showing a terminal conclusion above is wedged, not slow: "
    "rerun its CHILD run (gh run rerun <id>), never the gate (#14976)"
)

VERDICT_MUR = (
    "FAIL -- checks that hit their declared timeout-minutes: Scripts Tests "
    "(CPU) (cancelled, 20m21s, declared timeout-minutes: 20) -- rerunning "
    "the gate re-reads the same frozen check-run: rerun the CHILD run that "
    "owns the job (gh run rerun <id>), never the gate (#15905)"
)

VERDICT_MUR_MATRICE = (
    "FAIL -- checks that hit their declared timeout-minutes: Scripts Tests "
    "(CPU) (1) (cancelled, 20m25s, declared timeout-minutes: 20) -- "
    "rerunning the gate re-reads the same frozen check-run: rerun the CHILD "
    "run that owns the job (gh run rerun <id>), never the gate (#15905)"
)

VERDICT_FILET = (
    "FAIL -- timed out with empty wait set (gate bug, see #11751)"
)

VERDICT_EN_ATTENTE = (
    "FAIL -- still pending at settle time: Slow CI [in_progress/none]"
)


def classer(checks, self_name="PR gate", advisory_jobs=frozenset()):
    """Le classement, par l'organe (la surface publique historique)."""
    return pr_gate.classify(checks, self_name, advisory_jobs)


# --- 1. le classement ---------------------------------------------------------


def test_le_classement_donne_quatre_seaux():
    """Quatre seaux, jamais moins : le contrat de la boucle d'attente."""
    checks = [
        check("Lean CI", "failure", rid=1),
        check("Green CI", "success", rid=2),
        check("Slow CI", None, "in_progress", rid=3),
        check("CJK residue advisory (label, non-blocking)", "failure", rid=4),
    ]
    pending, bad, ok, advisory = classer(checks)
    assert pending == ["Slow CI [in_progress/none]"]
    assert bad == ["Lean CI (failure)"]
    assert ok == ["Green CI"]
    assert advisory == ["CJK residue advisory (label, non-blocking) (failure)"]


def test_un_advisory_vert_ne_jamais_bloquer():
    """Regle 6 : un advisory qui passe ne devient pas un bloquant."""
    checks = [check("machine-dep-timing-advisory", "success", rid=1)]
    pending, bad, ok, advisory = classer(checks)
    assert bad == []
    assert pending == []
    assert ok == ["machine-dep-timing-advisory"]
    assert advisory == []


def test_un_advisory_par_le_nom_du_workflow_est_diverte():
    """Le roster des jobs d'un workflow consultatif rattrape le job muet."""
    checks = [check("machine-dep-timing", "failure", rid=1)]
    _pending, bad, _ok, advisory = classer(
        checks, advisory_jobs=frozenset({"machine-dep-timing"})
    )
    assert bad == []
    assert advisory == ["machine-dep-timing (failure)"]


def test_la_conclusion_prime_sur_le_status_en_vol():
    """#14976 : un check fige a in_progress/success est SETTLE."""
    checks = [check("Detect notebook changes", "success", "in_progress", rid=1)]
    pending, bad, ok, _advisory = classer(checks)
    assert pending == []
    assert bad == []
    assert ok == ["Detect notebook changes"]


def test_un_check_en_vol_nest_jamais_un_verdict():
    """#10435 : un check en vol est en attente, jamais un rouge."""
    checks = [check("Lean CI", None, "in_progress", rid=1)]
    pending, bad, ok, _advisory = classer(checks)
    assert pending == ["Lean CI [in_progress/none]"]
    assert bad == []
    assert ok == []


def test_un_skipped_n_ecrase_pas_un_rouge():
    """#25510 : un job saute ne mesure rien, il ne blanchit pas un rouge."""
    checks = [
        check("Lean CI", "failure", "completed", rid=1),
        check("Lean CI", "skipped", "completed", "2026-08-08T00:00:00Z", rid=2),
    ]
    _pending, bad, _ok, _advisory = classer(checks)
    assert bad == ["Lean CI (failure)"]


def test_le_pli_garde_la_tentative_la_plus_recente():
    """Une relance du meme job remplace l'ancienne tentative."""
    checks = [
        check("Lean CI", "failure", "completed", "2026-08-07T00:00:00Z", rid=1),
        check("Lean CI", "success", "completed", "2026-08-07T01:00:00Z", rid=2),
    ]
    _pending, bad, ok, _advisory = classer(checks)
    assert bad == []
    assert ok == ["Lean CI"]


def test_la_porte_ne_s_attends_pas_elle_meme():
    """L'auto-exclusion : la porte ne se bloque pas sur sa propre jambe."""
    checks = [
        check("PR gate", "success", rid=1),
        check("PR gate / aggregate", "success", rid=2),
        check("Lean CI", "success", rid=3),
    ]
    _pending, bad, ok, _advisory = classer(checks)
    assert bad == []
    assert ok == ["Lean CI"]


def test_une_conclusion_inconnue_est_un_rouge():
    """Regle 1 : une conclusion que GitHub ajoutera plus tard ne passe pas."""
    checks = [check("Future CI", "quantum_superposition", rid=1)]
    _pending, bad, _ok, _advisory = classer(checks)
    assert bad == ["Future CI (unknown conclusion 'quantum_superposition')"]


# --- 2. le verdict : les memes octets qu'avant --------------------------------


def test_le_verdict_vert_est_le_meme_octet():
    assert pr_gate.verdict([], [], settled=True) == (0, VERDICT_PASS)


def test_le_verdict_rouge_nomme_le_check_et_sa_conclusion():
    """#15693 : le rouge porte sa conclusion, pas seulement son nom."""
    pending, bad, _ok, _advisory = classer([check("Lean CI", "failure")])
    code, message = pr_gate.verdict(pending, bad, settled=True)
    assert code == 1
    assert message == VERDICT_ROUGE


def test_le_verdict_separe_le_rouge_du_jamais_conclu():
    """#15693 : deux clauses, deux gestes de reparation opposes."""
    checks = [check("Lean CI", "failure"), check("Stale Guard", "stale")]
    pending, bad, _ok, _advisory = classer(checks)
    code, message = pr_gate.verdict(pending, bad, settled=True)
    assert code == 1
    assert message == VERDICT_ROUGE_ET_JAMAIS


def test_le_verdict_signale_le_mur_declare():
    """#15905 : un job qui a atteint son mur n'est pas un jamais-conclu."""
    checks = [
        check(
            "Scripts Tests (CPU)",
            "cancelled",
            "completed",
            "2026-11-20T10:00:00Z",
            "2026-11-20T10:20:21Z",
        )
    ]
    pending, bad, _ok, _advisory = classer(checks)
    code, message = pr_gate.verdict(
        pending, bad, settled=True, declared_timeouts={"Scripts Tests (CPU)": 20}
    )
    assert code == 1
    assert message == VERDICT_MUR


def test_le_mur_declare_suit_la_jambe_de_matrice():
    """#29389 : le mur declare est celui du job DECLARE, pas de la jambe."""
    checks = [
        check(
            "Scripts Tests (CPU) (1)",
            "cancelled",
            "completed",
            "2026-11-20T10:00:00Z",
            "2026-11-20T10:20:25Z",
        )
    ]
    pending, bad, _ok, _advisory = classer(checks)
    code, message = pr_gate.verdict(
        pending, bad, settled=True, declared_timeouts={"Scripts Tests (CPU)": 20}
    )
    assert code == 1
    assert message == VERDICT_MUR_MATRICE


def test_la_starvation_ne_passe_jamais():
    """#13510 : STARVED sort en 1, et le message nomme le constituant."""
    pending, bad, _ok, _advisory = classer(
        [check("Slow CI", None, "in_progress")]
    )
    code, message = pr_gate.verdict(pending, bad, settled=False)
    assert code == 1
    assert message == VERDICT_STARVED


def test_un_filet_vide_est_un_rouge_bavard():
    """#11751 : la branche inatteignable se dit telle qu'elle est."""
    code, message = pr_gate.verdict([], [], settled=False)
    assert code == 1
    assert message == VERDICT_FILET


def test_un_constituant_encore_en_vol_est_un_rouge():
    """Un set regle mais non vide reste un echec (regle 1)."""
    pending, bad, _ok, _advisory = classer(
        [check("Slow CI", None, "in_progress")]
    )
    code, message = pr_gate.verdict(pending, bad, settled=True)
    assert code == 1
    assert message == VERDICT_EN_ATTENTE


def test_le_verdict_rend_le_code_et_le_detail():
    """Le module rend une decision : l'organe y pose la FORME du verdict."""
    outcome = pr_gate_verdict.verdict([], [], True)
    assert outcome.code == 0
    assert outcome.kind == "pass"
    assert outcome.detail == "no failing checks"


def test_le_verdict_du_module_ne_connait_pas_les_formes():
    """La FORME reste a l'organe : le module ne rend qu'un DETAIL."""
    source = MODULE_PATH.read_text(encoding="utf-8")
    assert "VERDICT_FORMS" not in source


# --- 3. la surface publique ---------------------------------------------------


def test_l_organe_re_expose_la_decision():
    """La surface de l'organe ne retrecit pas sans etre declaree."""
    assert pr_gate.classify is not None
    assert pr_gate.verdict is not None
    assert pr_gate.is_advisory("CJK residue advisory") is True
    assert pr_gate.is_advisory("Lean CI") is False
    assert pr_gate.dedupe_latest([]) == []
    assert pr_gate.ADVISORY_MARKER == "advisory"


def test_le_vocabulaire_des_formes_est_dans_l_organe():
    """Les formes que la porte emet sont declarees dans l'organe."""
    for forme in ("PASS -- ", "FAIL -- ", "STARVED -- ", "INCONCLUSIVE -- ",
                  "DWELL -- "):
        assert forme in pr_gate.VERDICT_FORMS.values()


def test_le_vocabulaire_des_conclusions_est_dans_l_organe():
    """Une seule definition : l'organe POSE le vocabulaire, le module
    l'APPLIQUE."""
    source_module = MODULE_PATH.read_text(encoding="utf-8")
    assert "CONCLUSION_OK = frozenset(" not in source_module
    assert "CONCLUSION_BAD = frozenset(" not in source_module
    assert "CONCLUSION_UNCONCLUDED = frozenset(" not in source_module
    assert pr_gate.CONCLUSION_OK == frozenset({"success", "neutral", "skipped"})


# --- 4. la purete du module ---------------------------------------------------


def _arbre_du_module():
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni horloge, ni disque, ni journal -- sur l'ARBRE.

    La lecture se fait sur l'arbre et non sur le texte : la docstring du
    module parle de time.sleep pour dire ce que le module ne fait PAS, et
    un tri par motif la confondrait avec un appel reel.
    """
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "os", "sys",
        "shutil", "pathlib", "logging", "io", "tempfile", "threading",
        "concurrent", "argparse",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module de decision n'importe pas {alias.name}"
                )
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                f"le module de decision n'importe pas {noeud.module}"
            )


def test_le_module_n_appelle_ni_le_journal_ni_le_disque():
    """Aucun print, aucune open, aucun sleep, aucun subprocess."""
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "system", "run", "Popen", "getLogger",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"le module de decision n'appelle pas {nom}()"
            )


def test_le_module_ne_lit_pas_d_horloge():
    """Le module ne LIT pas l'heure : il decide sur des donnees recues."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in {
                "now", "today", "utcnow", "monotonic", "perf_counter", "time",
            }, f"le module de decision ne lit pas l'horloge ({nom}())"


def test_le_module_ne_depend_pas_de_l_organe():
    """La fleche est a sens unique : le module ne se relit pas lui-meme."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            noms = [alias.name for alias in noeud.names]
        elif isinstance(noeud, ast.ImportFrom):
            noms = [noeud.module or ""]
        else:
            continue
        for nom in noms:
            assert nom not in ("pr_gate", "pr_gate_wait", "pr_gate_main"), (
                f"le module de decision ne doit pas importer l'organe ({nom})"
            )


def test_le_module_ne_decide_pas_de_verdict_tout_seul():
    """Un module de decision rend une DECISION, pas une sortie de commande."""
    source = MODULE_PATH.read_text(encoding="utf-8")
    assert "def main(" not in source
    assert "sys.exit" not in source


def test_le_module_est_pur_a_l_import():
    """Le module s'importe seul, sans l'organe et sans ses effets."""
    assert callable(pr_gate_verdict.classify)
    assert callable(pr_gate_verdict.verdict)


def test_la_regle_consultative_reste_dans_l_organe():
    """#15976 : la regle 6 est POSEE par l'organe, le module l'APPLIQUE.

    Le selecteur du balayage (.github/workflows/pr-gate-stale-sweep.yml)
    porte une COPIE INLINE du predicat, et un test epingle les DEUX
    definitions l'une a l'autre (AST identique, marqueur identique). La
    definition canonique est donc celle de l'organe : une seconde copie
    dans le module serait un second predicat a maintenir en parallele --
    exactement ce que #15976 refuse.
    """
    source_module = MODULE_PATH.read_text(encoding="utf-8")
    assert "def is_advisory" not in source_module
    assert "def is_advisory_name" not in source_module
    assert "ADVISORY_MARKER =" not in source_module
    # L'organe, lui, porte la definition ET le marqueur litteral.
    assert pr_gate.ADVISORY_MARKER == "advisory"
    assert pr_gate.is_advisory("CJK residue advisory") is True
    assert pr_gate.is_advisory("Lean CI") is False


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
