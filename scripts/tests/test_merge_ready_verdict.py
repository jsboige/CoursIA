#!/usr/bin/env python3
"""La COUCHE DE VERDICT de disponibilite a la fusion (#26364, tranche T7).

scripts/coordination/merge_ready_verdict.py porte la part qui DECIDE de
l'organe scripts/coordination/merge_ready.py : perimetre et tag Grain,
disposition de review, rechauffage, predicats de disponibilite, priorite de
service, ordre de la file, issue du rouge de main et etapes du job, parents
empiles. Le module est PUR : ni disque, ni reseau, ni horloge, ni journal ;
il n'importe jamais l'organe.

Ce fichier verifie quatre choses :

- le CONTRAT DE PURETE, sur l'ARBRE SYNTAXTIQUE du module ;
- le COMPORTEMENT du module, cas par cas ;
- le RACCORDEMENT : l'organe importe les fonctions deplacees et n'en
  redefinit aucune (un test echoue si l'organe redefinit une fonction
  deplacee) ;
- la SORTIE du module hors de l'organe : une fonction restee dans l'organe
  (advisory_jobs, impure) n'est pas dans le module.

Run: python -m pytest scripts/tests/test_merge_ready_verdict.py -q
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent
MODULE_PATH = SCRIPTS / "coordination" / "merge_ready_verdict.py"
ORGANE_PATH = SCRIPTS / "coordination" / "merge_ready.py"

for _dossier in (SCRIPTS, SCRIPTS / "ci", SCRIPTS / "coordination"):
    if str(_dossier) not in sys.path:
        sys.path.insert(0, str(_dossier))

import merge_ready_verdict as verdict  # noqa: E402

HEAD = "0123456789abcdef0123456789abcdef01234567"
AUTRE = "fedcba9876543210fedcba9876543210fedcba98"
COORD = "myia-ai-01"
APP = "coursia-coord-ai01[bot]"

FONCTIONS_DEPLACEES = (
    "scope_exclusion", "grain_exclusion", "review_disposition",
    "_review_voice_state", "_is_non_blocking", "mergeable_pending",
    "_lean_attestation_reason", "is_pass_wide", "is_base_modified_race",
    "main_red_issue_body", "main_red_issue_title", "_parse_job_steps",
    "_job_id_of_check", "_first_failing_step", "_step_order", "_runner_lost",
    "_is_infra_step", "_priorite_page", "_priorite_query", "_priorite_motif",
    "_priorite_aliases", "_priorite_resume", "_ordonner_par_priorite",
    "_ordonner_avec_differees", "_ordonner_apres_curseur", "_est_un_timeout",
    "_est_un_timeout_d_etape", "find_stacked_parents", "warm_up_candidates",
    "_warmup_state",
)

# --- La purete du module, sur son ARBRE SYNTAXTIQUE ------------------------

MODULES_INTERDITS = {
    "os", "sys", "subprocess", "socket", "urllib", "requests", "http",
    "logging", "io", "tempfile", "shutil", "pathlib", "time", "datetime",
    "ftplib", "smtplib", "sqlite3", "pickle", "asyncio", "signal",
    "threading", "uuid", "secrets", "random",
}

APPELS_INTERDITS = {
    "open", "print", "exec", "eval", "compile", "input", "sleep", "system",
    "run", "Popen", "urlopen", "urlretrieve", "getLogger", "read_text",
    "write_text", "read_bytes", "write_bytes", "mkdir", "unlink", "rmtree",
    "remove", "rename", "now", "utcnow", "today", "time", "monotonic",
}


def _arbre_du_module() -> ast.Module:
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


def test_le_module_ne_fait_aucun_effet_sur_son_arbre_syntaxique():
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
            if nom == "re.compile":
                continue
            assert nom not in APPELS_INTERDITS and base not in APPELS_INTERDITS, (
                f"le module de decision n'appelle pas {nom}()")


def test_le_module_ne_depend_pas_de_l_organe():
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] != "merge_ready"
        elif isinstance(noeud, ast.ImportFrom):
            assert (noeud.module or "").split(".")[0] != "merge_ready"


def test_le_module_ne_tient_aucun_etat_global():
    for noeud in _arbre_du_module().body:
        if isinstance(noeud, ast.Assign):
            for cible in noeud.targets:
                assert not isinstance(cible, ast.Name) or cible.id.isupper(), (
                    f"le module de decision tient un etat global : {cible.id}")
        elif isinstance(noeud, ast.AnnAssign):
            cible = noeud.target
            assert not isinstance(cible, ast.Name) or cible.id.isupper(), (
                f"le module de decision tient un etat global : {cible.id}")


def test_le_module_ne_porte_que_des_definitions_et_des_constantes():
    """Aucun signal d'execution au niveau module (hors docstring, imports)."""
    for noeud in _arbre_du_module().body:
        assert isinstance(noeud, (
            ast.Module, ast.Expr, ast.Import, ast.ImportFrom, ast.Assign,
            ast.AnnAssign, ast.FunctionDef, ast.ClassDef,
        )), f"noeud inattendu au niveau module : {type(noeud).__name__}"
        if isinstance(noeud, ast.Expr):
            assert isinstance(noeud.value, ast.Constant), (
                "une expression executee au niveau module")


# --- Le raccordement organe <-> module --------------------------------------


def _arbre_organe() -> ast.Module:
    return ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    """Echec si l'organe redefinit une fonction deplacee.

    Une redefinition dans l'organe masquerait le module en silence : le nom
    garderait une seconde implementation, et la preuve d'equivalence ne
    porterait plus sur le code reellement execute.
    """
    redefinies = {
        noeud.name
        for noeud in _arbre_organe().body
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
        and noeud.name in FONCTIONS_DEPLACEES
    }
    assert redefinies == set(), (
        "l'organe redefinit des fonctions deplacees : " + ", ".join(sorted(redefinies)))


def test_l_organe_importe_toutes_les_fonctions_deplacees():
    importees: set[str] = set()
    for noeud in _arbre_organe().body:
        if isinstance(noeud, ast.ImportFrom) and noeud.module == "merge_ready_verdict":
            importees.update(alias.name for alias in noeud.names)
    manquantes = set(FONCTIONS_DEPLACEES) - importees
    assert manquantes == set(), (
        "l'organe n'importe pas du module : " + ", ".join(sorted(manquantes)))


def test_advisory_jobs_reste_dans_l_organe_et_pas_dans_le_module():
    """La fonction impure (lecture des YAML + cache) n'est pas deplacee."""
    assert not hasattr(verdict, "advisory_jobs")
    noms_organe = {
        noeud.name for noeud in _arbre_organe().body
        if isinstance(noeud, ast.FunctionDef)
    }
    assert "advisory_jobs" in noms_organe


# --- Le perimetre et le tag Grain -------------------------------------------


def test_scope_exclusion_nomme_les_chemins_exclus():
    assert verdict.scope_exclusion(".github/workflows/x.yml") == (
        "scope:.github:.github/workflows/x.yml")
    assert verdict.scope_exclusion(".github\\workflows\\x.yml") == (
        "scope:.github:.github\\workflows\\x.yml")
    assert verdict.scope_exclusion(".claude/agents/a.md") == (
        "scope:.claude:.claude/agents/a.md")
    assert verdict.scope_exclusion("CLAUDE.md") == "scope:CLAUDE.md:CLAUDE.md"
    assert verdict.scope_exclusion("docs/sous/CLAUDE.md") == (
        "scope:CLAUDE.md:docs/sous/CLAUDE.md")
    assert verdict.scope_exclusion("scripts/foo.py") is None
    assert verdict.scope_exclusion("") is None


def test_grain_exclusion_lit_le_parseur_partage():
    assert verdict.grain_exclusion("Grain: MED/guard -- lane x", "feat/x") is None
    assert verdict.grain_exclusion("Grain: DEEP/lean -- lane x", "feat/x") is None
    assert verdict.grain_exclusion("Grain: LIGHT/docs -- lane x", "feat/x") is None
    assert verdict.grain_exclusion("Grain: XL/x -- lane x", "feat/x") == (
        "grain-tier-unknown:XL")
    assert verdict.grain_exclusion("pas de tag", "feat/x") == "grain-tier-unparsable"
    assert verdict.grain_exclusion("pas de tag", "claude/x") is None
    assert verdict.grain_exclusion("pas de tag", "feature/claude/x") == (
        "grain-tier-unparsable")
    assert verdict.grain_exclusion(None, None) == "grain-tier-unparsable"


# --- La disposition de review et le rechauffage -----------------------------


def _revue(etat="APPROVED", oid=HEAD, date="2026-12-10T10:00:00Z", corps=""):
    return {
        "state": etat, "body": corps, "submittedAt": date,
        "author": {"login": COORD},
        "commit": {"oid": oid},
    }


def test_review_voice_state_lit_etat_reel_puis_verdict_de_corps():
    assert verdict._review_voice_state(_revue()) == "APPROVED"
    assert verdict._review_voice_state(
        _revue(etat="COMMENTED", corps="VERDICT: LGTM")) == "LGTM"
    assert verdict._review_voice_state(
        _revue(etat="COMMENTED", corps="phrase de levee")) is None
    assert verdict._review_voice_state(
        _revue(etat="DISMISSED", corps="VERDICT: LGTM")) is None
    assert verdict._review_voice_state({}) is None


def test_review_disposition_classe_a_la_tete_avec_latest_wins():
    vue = {"reviews": [_revue()]}
    assert verdict.review_disposition(vue, HEAD) == verdict.APPROVED_EXACT_HEAD
    assert verdict.review_disposition(
        {"reviews": [_revue(oid=AUTRE)]}, HEAD) == verdict.APPROVAL_NOT_ON_HEAD
    assert verdict.review_disposition({"reviews": []}, HEAD) == verdict.NO_APPROVAL
    # latest-wins : une voix posterieure qui n'approuve pas retire l'approbation
    vue = {"reviews": [
        _revue(date="2026-12-10T09:00:00Z"),
        _revue(etat="COMMENTED", corps="VERDICT: CONCERNS",
               date="2026-12-10T11:00:00Z"),
    ]}
    assert verdict.review_disposition(vue, HEAD) == verdict.APPROVAL_NOT_ON_HEAD
    # une ligne qui n'est pas une voix ne detrone pas
    vue = {"reviews": [
        _revue(date="2026-12-10T09:00:00Z"),
        _revue(etat="COMMENTED", corps="bonjour", date="2026-12-10T11:00:00Z"),
    ]}
    assert verdict.review_disposition(vue, HEAD) == verdict.APPROVED_EXACT_HEAD


def test_warmup_state_et_candidats():
    assert verdict._warmup_state(_revue()) == "APPROVED"
    assert verdict._warmup_state(
        _revue(etat="COMMENTED", corps="VERDICT: LGTM")) == "LGTM"
    assert verdict._warmup_state(
        _revue(etat="CHANGES_REQUESTED")) == "CHANGES_REQUESTED"
    rows = [
        {"number": 2, "latestReviews": [
            {"state": "COMMENTED", "body": "VERDICT: LGTM",
             "author": {"login": APP}}]},
        {"number": 1, "latestReviews": [
            {"state": "APPROVED", "body": "", "author": {"login": COORD}}]},
        {"number": 3, "latestReviews": [
            {"state": "APPROVED", "body": "",
             "author": {"login": "coursia-lane-ai-01[bot]"}}]},
        {"number": 4, "latestReviews": [
            {"state": "CHANGES_REQUESTED", "author": {"login": COORD}}]},
    ]
    assert verdict.warm_up_candidates(rows) == [1, 2]
    assert verdict.warm_up_candidates([]) == []


# --- Les predicats de disponibilite ------------------------------------------


def test_predicats_de_course_de_base_et_de_portee_generale():
    assert verdict.is_base_modified_race(
        "Base branch was modified. Review and try the merge again.")
    assert verdict.is_base_modified_race("BASE BRANCH WAS MODIFIED")
    assert not verdict.is_base_modified_race("merge refused")
    assert verdict.is_pass_wide(RuntimeError("API rate limit exceeded"))
    assert verdict.is_pass_wide(RuntimeError("HTTP 401: bad credentials"))
    assert not verdict.is_pass_wide(RuntimeError("pulls/9 : reponse illisible"))


def test_attestation_lean_et_mergeabilite_en_cours():
    assert verdict._lean_attestation_reason(["Mathlib/Foo.lean"]) == (
        "lean:lake-not-declared:Mathlib/Foo.lean")
    assert verdict._lean_attestation_reason([]) == (
        "lean:no-local-build-attestation")
    assert verdict.mergeable_pending("unknown")
    assert verdict.mergeable_pending("")
    assert not verdict.mergeable_pending("clean")
    assert not verdict.mergeable_pending("blocked")


def test_checks_non_bloquants():
    assert verdict._is_non_blocking(
        "CJK residue advisory (label, non-blocking)", frozenset())
    assert verdict._is_non_blocking("check non-blocking", frozenset())
    assert verdict._is_non_blocking(
        "copilot-pull-request-reviewer", frozenset())
    assert verdict._is_non_blocking(
        "machine-dep-timing", frozenset({"machine-dep-timing"}))
    assert not verdict._is_non_blocking("Scripts Tests (CPU)", frozenset())


def test_timeouts_de_verdict_et_d_etape():
    assert verdict._est_un_timeout("combined-tree-timeout")
    assert not verdict._est_un_timeout(None)
    assert not verdict._est_un_timeout("mergeable-state:blocked")
    assert verdict._est_un_timeout_d_etape("combined-tree-timeout")
    assert verdict._est_un_timeout_d_etape("twin-collision-timeout:open-claims")
    assert not verdict._est_un_timeout_d_etape("twin-attestation-timeout")
    assert not verdict._est_un_timeout_d_etape("timeout:300.0")
    assert not verdict._est_un_timeout_d_etape(None)


# --- La priorite de service --------------------------------------------------


def test_priorite_alias_et_requete():
    alias = verdict._priorite_aliases()
    assert {login: nom for nom, login in alias.items()} == {
        APP: "voix0", COORD: "voix1"}
    requete = verdict._priorite_query()
    assert "states: OPEN" in requete
    assert "reviews(last: 10" in requete
    assert "%" not in requete
    assert verdict._priorite_query(frozenset({"autre-voix"})).count("voix0") >= 1


def test_priorite_requete_refuse_un_login_hors_grammaire():
    import pytest
    with pytest.raises(ValueError, match="login hors grammaire"):
        verdict._priorite_query(frozenset({COORD, 'x" OR 1'}))


def test_priorite_motif_premiere_ligne_bornee():
    assert verdict._priorite_motif("") == ""
    assert verdict._priorite_motif("\n  \n") == ""
    assert verdict._priorite_motif("premiere\nseconde") == "premiere"
    assert verdict._priorite_motif("  espaces   multiples  ") == "espaces multiples"
    assert len(verdict._priorite_motif("x" * 400)) == 160


def test_priorite_page_range_les_noeuds_et_rend_le_curseur():
    noeuds: list[dict] = []
    brut = '{"data": {"repository": {"pullRequests": {"pageInfo": '
    brut += '{"hasNextPage": true, "endCursor": "c1"}, '
    brut += '"nodes": [{"number": 1}, "x", null]}}}}'
    assert verdict._priorite_page(brut, noeuds) == (True, "c1")
    assert noeuds == [{"number": 1}]
    noeuds = []
    brut = '{"data": {"repository": {"pullRequests": {"pageInfo": '
    brut += '{"hasNextPage": false}, "nodes": []}}}}'
    assert verdict._priorite_page(brut, noeuds) == (False, None)


def test_priorite_page_refuse_une_page_illisible():
    import pytest
    with pytest.raises(verdict.UnexpectedError, match="stdout illisible"):
        verdict._priorite_page("{pas du json", [])
    with pytest.raises(verdict.UnexpectedError, match="erreur GraphQL : rate limit"):
        verdict._priorite_page(
            '{"errors": [{"message": "rate limit"}]}', [])
    with pytest.raises(verdict.UnexpectedError, match="pullRequests absent"):
        verdict._priorite_page('{"data": {"repository": {}}}', [])
    with pytest.raises(verdict.UnexpectedError, match="reponse illisible"):
        verdict._priorite_page("[]", [])


def test_priorite_resume_mesuree_ou_non():
    assert verdict._priorite_resume({
        "lecture": "mesuree", "approuvees": {3, 1}, "tronquees": [5],
        "pages": 2, "lues": 10,
    }) == {
        "read": "measured", "approved": [1, 3], "truncated": [5],
        "pages": 2, "read_prs": 10,
    }
    assert verdict._priorite_resume({
        "lecture": "non-mesuree", "motif": "login hors grammaire"}) == {
        "read": "unreadable", "reason": "login hors grammaire"}


# --- L'ordre de la file ------------------------------------------------------


def test_ordre_de_la_file():
    assert verdict._ordonner_par_priorite([104, 101, 103, 102], {102}) == [
        102, 104, 101, 103]
    assert verdict._ordonner_par_priorite([1, 2, 3], set()) == [1, 2, 3]
    assert verdict._ordonner_avec_differees([101, 102, 103, 104], {102, 104}) == [
        101, 103, 102, 104]
    assert verdict._ordonner_avec_differees([101, 102], set()) == [101, 102]
    assert verdict._ordonner_apres_curseur([101, 102, 103, 104], 102) == [
        103, 104, 101, 102]
    assert verdict._ordonner_apres_curseur([103, 101, 102], None) == [
        103, 101, 102]


# --- L'issue du rouge de main et les etapes du job --------------------------


def test_issue_du_rouge_de_main():
    assert verdict.main_red_issue_title(
        "Scripts Tests (CPU)", "tests/t.py::test_x") == (
        "[main-red] Scripts Tests (CPU) \u2014 tests/t.py::test_x")
    assert verdict.main_red_issue_title("Scripts Tests (CPU)", "").endswith(
        "test-non-identifie")
    corps = verdict.main_red_issue_body(HEAD, "Scripts Tests (CPU)", "")
    assert corps.startswith(verdict.MAIN_RED_ISSUE_MARKER)
    assert HEAD in corps and "test-non-identifie" in corps


def test_etapes_du_job():
    assert verdict._job_id_of_check({
        "details_url": "https://github.com/jsboige/CoursIA/actions/runs/"
                       "43316243195/job/131524893709"}) == "131524893709"
    assert verdict._job_id_of_check({"id": "42"}) == "42"
    assert verdict._job_id_of_check({"id": "abc"}) == ""
    assert verdict._job_id_of_check({}) == ""
    etapes = [
        {"n": "Set up job", "o": 1, "s": "completed", "c": "success"},
        {"n": "Run tests", "o": 5, "s": "completed", "c": "failure"},
        {"n": "Bis", "o": 3, "s": "completed", "c": "failure"},
    ]
    import json
    assert verdict._parse_job_steps(json.dumps(etapes)) == etapes
    assert verdict._parse_job_steps(json.dumps(etapes[0])) == [etapes[0]]
    assert verdict._parse_job_steps(
        "\n".join(json.dumps(e) for e in etapes)) == etapes
    assert verdict._parse_job_steps("") == []
    assert verdict._parse_job_steps("{pas du json") is None
    assert verdict._parse_job_steps("[1, 2]") == []
    assert verdict._step_order({"o": "5"}) == 5
    assert verdict._step_order({}) == 0
    assert verdict._step_order({"o": "x"}) == 0
    assert verdict._first_failing_step(etapes) == "Bis"
    assert verdict._first_failing_step([]) == ""
    assert verdict._runner_lost([
        {"n": "Run tests", "o": 5, "s": "in_progress", "c": None}])
    assert not verdict._runner_lost(etapes)
    assert not verdict._runner_lost([])
    assert verdict._is_infra_step("Run actions/checkout@v4")
    assert verdict._is_infra_step("T-K : ascendance de la tete")
    assert not verdict._is_infra_step("Run tests")


# --- Les parents empiles -----------------------------------------------------


def test_find_stacked_parents_deduplique_dans_l_ordre():
    assert verdict.find_stacked_parents(
        "Depends on #19793\nBlocked by #19815\nStacked on #19819") == [
        19793, 19815, 19819]
    assert verdict.find_stacked_parents(
        "Depends on #12\nBlocked by #12\nStacked on #12") == [12]
    assert verdict.find_stacked_parents(
        "Grain: MED/guard -- lane myia-po-2026:CoursIA") == []
    assert verdict.find_stacked_parents("") == []
    assert verdict.find_stacked_parents(None) == []
