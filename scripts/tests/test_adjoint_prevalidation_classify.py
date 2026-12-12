"""Tests de la couche de DECISION de la CLASSIFICATION d'un instantane.

Le module sous test est ``scripts/ci/adjoint_prevalidation_classify.py`` : la
PARTIE PURE de ``classify_snapshot``, extraite de l'organe
``scripts/check_adjoint_prevalidation.py``. La decision est ce qui decide
DU VERDICT d'une PR pour la file : READY, BLOCKED, STALE, DWELL_PENDING,
REVIEW_READY, la cause de chaque refus et la forme de l'entree publiee. La
lecture (reseau, fils) et l'horloge restent dans l'organe.

Trois familles de tests vivent ici :

- les tests ISOLES pinnent la decision sur des collaborateurs MAQUETTES :
  chaque branche (dossier absent, tete perimee, fil mute, plancher DWELL,
  gel de campagne, review manquante, reserve posee) est exercee seule, sans
  organe ni reseau ;
- les tests de LECTURE pinnent les deux lectures que la classification
  ferait elle-meme : les jambes en vol et la voix de review ;
- les tests INTEGRES pinnent la couture : l'organe rend exactement ce que le
  module rend, les collaborateurs sont resolus au moment de l'appel, et le
  module ne parle a PERSONNE (verifie sur son ARBRE SYNTAXTIQUE).

Run: python -m pytest scripts/tests/test_adjoint_prevalidation_classify.py
"""
from __future__ import annotations

import ast
import dataclasses
import importlib.util
import sys
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPTS_DIR = HERE.parent
ORGAN_PATH = SCRIPTS_DIR / "check_adjoint_prevalidation.py"
MODULE_PATH = SCRIPTS_DIR / "ci" / "adjoint_prevalidation_classify.py"

# Le module pur est charge comme l'organe le charge : une seule instance, un
# seul espace de branchement.
if str(SCRIPTS_DIR / "ci") not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR / "ci"))

import adjoint_prevalidation_classify as apc  # noqa: E402
import adjoint_prevalidation_queue as apq  # noqa: E402

_spec = importlib.util.spec_from_file_location(
    "check_adjoint_prevalidation_classify_organ", ORGAN_PATH
)
mod = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = mod
_spec.loader.exec_module(mod)

NOW = datetime(2026, 10, 8, 20, 0, tzinfo=timezone.utc)
HEAD = "0123456789abcdef0123456789abcdef01234567"
CARRIER = "myia-po-2026:CoursIA"
QUALIFYING = "coordinator"


class _Dossier:
    """Un dossier maquette : seules les trois lectures du module comptent."""

    def __init__(self, index: int, created_at: str = "", **fields: str) -> None:
        self.comment_index = index
        self.created_at = created_at
        self.fields = dict(fields)


def _comment(body: str, login: str = "jsboige") -> dict:
    return {"author": {"login": login}, "body": body}


def _snapshot(**champs) -> dict:
    """Un instantane minimal : la decision ne lit que ces champs."""
    base = {
        "number": 123,
        "body": "Grain: MED/harnais -- lane %s -- prev: MED" % CARRIER,
        "headRefOid": HEAD,
        "state": "OPEN",
        "title": "PR title",
        "isDraft": False,
        "baseRefName": "main",
        "createdAt": "2026-10-01T08:00:00Z",
        "comments": [],
        "reviews": [],
        "threads": [],
        "checkRuns": [],
    }
    base.update(champs)
    return base


def _collaborateurs(**overrides) -> apc.Collaborators:
    """Des collaborateurs MAQUETTES : la decision est exercee seule."""

    defauts = dict(
        evaluate_with_dossier=lambda snapshot: ("", [], None),
        derive_verdict=lambda snapshot, probe: (apc.VERDICT_READY, []),
        recheck_blocked_b0=lambda pr, verdict, dossier, probe: (
            verdict, [], dossier),
        frozen_umbrella_exclusion=lambda title, body, head: "",
        normalize_author_login=lambda author: (author or {}).get("login") or "",
        coordinator_review_logins=frozenset({QUALIFYING}),
        latest_wins_check_runs=lambda runs: {},
        check_claim_contradictions=lambda claim, runs: [],
        dwell_pending_message=lambda run: None,
        last_dossier_candidate=lambda snapshot: None,
        foreign_tail_rows=lambda comments, dossier: [],
        blocking_fields=lambda dossier: [],
        parse_grain_tag=lambda body: None,
        parse_ts=apq.parse_ts,
    )
    defauts.update(overrides)
    return apc.Collaborators(**defauts)


def _classer(snapshot=None, *, now=NOW, stale_after_minutes=1440, probe=None,
             **collaborateurs) -> dict:
    """La decision de la classification, seule, sans l'organe."""
    return apc.classify_snapshot(
        _snapshot() if snapshot is None else snapshot,
        now=now,
        stale_after_minutes=stale_after_minutes,
        probe=probe,
        collaborators=_collaborateurs(**collaborateurs),
    )


def _review(etat: str, login: str = QUALIFYING, oid: str = HEAD) -> dict:
    """Une review d'une seule voix : latest voice wins, elle decide."""
    return {
        "state": etat,
        "submittedAt": "2026-10-08T09:00:00Z",
        "commit": {"oid": oid},
        "author": {"login": login},
    }


# ---------------------------------------------------------------------------
# La purete du module.
# ---------------------------------------------------------------------------


def _arbre_du_module():
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni disque, ni journal, ni pool de fils -- sur l'ARBRE
    SYNTAXTIQUE."""
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "os", "sys",
        "shutil", "pathlib", "logging", "io", "tempfile", "threading",
        "concurrent", "asyncio", "http",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    "le module de decision n'importe pas %s" % alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                "le module de decision n'importe pas %s" % noeud.module)


def test_le_module_ne_lit_pas_d_horloge():
    """Le module ne LIT pas l'heure : il ne fait que trier des
    horodatages donnes."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in {
                "now", "today", "utcnow", "monotonic", "perf_counter", "time",
            }, "le module de decision ne lit pas l'horloge (%s())" % nom


def test_le_module_ne_lit_pas_le_disque_n_ecrit_pas_de_sortie():
    """Ni fichier ouvert, ni sortie ecrite : le module ne parle a PERSONNE."""
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "system", "run", "Popen", "getLogger",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                "le module de decision n'appelle pas %s()" % nom)


def test_le_module_ne_depend_pas_de_l_organe():
    """Le module ne se relit pas lui-meme : la fleche est a sens unique."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_adjoint_prevalidation" not in alias.name, (
                    "le module de decision ne doit pas importer l'organe")
        elif isinstance(noeud, ast.ImportFrom):
            assert "check_adjoint_prevalidation" not in (noeud.module or ""), (
                "le module de decision ne doit pas importer l'organe")


def test_le_module_n_importe_que_la_bibliotheque_standard():
    """Le module n'a aucun lien vers un autre module du depot : ses
    collaborateurs lui sont INJECTES, il ne les cherche pas lui-meme."""
    racines = set()
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            racines.update(a.name.split(".")[0] for a in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            if noeud.level == 0 and noeud.module:
                racines.add(noeud.module.split(".")[0])
    assert racines <= {"__future__", "dataclasses", "datetime", "typing"}, racines


# ---------------------------------------------------------------------------
# Les lectures de la classification.
# ---------------------------------------------------------------------------


def test_les_jambes_en_vol_sont_nommees_et_triees():
    """Une jambe sans conclusion reste une jambe : elle porte un nom."""
    runs = [
        {"name": "Zeta", "status": "in_progress"},
        {"name": "Alpha", "status": "queued"},
        {"name": "Termine", "status": "completed"},
    ]
    assert apc.in_flight_names(runs) == ["Alpha", "Zeta"]


def test_une_jambe_sans_nom_reste_nommee():
    """Une jambe sans nom vaut '?' : l'entree publiee la nomme."""
    assert apc.in_flight_names([{"status": "in_progress"}]) == ["?"]


def test_aucune_jambe_en_vol_sans_check_runs():
    """Pas de check-runs, pas de jambe en vol."""
    assert apc.in_flight_names(None) == []
    assert apc.in_flight_names([]) == []


def _disposition(snapshot) -> tuple[str, bool]:
    return apc.review_disposition(
        snapshot,
        normalize_author_login=lambda author: author["login"],
        coordinator_review_logins=frozenset({QUALIFYING}),
    )


def test_une_review_inexistante_laisse_la_porte_fermee():
    """Pas de review, pas de porte : la file rend REVIEW_READY."""
    assert _disposition(_snapshot()) == ("unreviewed", False)


def test_un_changes_requested_recent_ferme_la_porte():
    """Une reserve posee est une reserve a lever, pas une review manquante."""
    snapshot = _snapshot(reviews=[_review("CHANGES_REQUESTED")])
    assert _disposition(snapshot) == ("changes-requested", False)


def test_une_approbation_hors_tete_ne_dit_rien_de_la_tete_courante():
    """Une approbation posee sur une autre tete n'ouvre pas la porte."""
    snapshot = _snapshot(reviews=[_review("APPROVED", oid="e" * 40)])
    assert _disposition(snapshot) == ("approval-not-on-head", False)


def test_une_approbation_dune_voix_non_qualifiante_n_ouvre_pas_la_porte():
    """L'APPROVED ouvre la porte par une voix QUALIFIANTE, pas par elle-même."""
    snapshot = _snapshot(reviews=[_review("APPROVED", login="worker-bot")])
    assert _disposition(snapshot) == ("approved-exact-head", False)


def test_une_approbation_qualifiante_sur_la_tete_exacte_ouvre_la_porte():
    """La porte s'ouvre : meme tete, voix qualifiante."""
    snapshot = _snapshot(reviews=[_review("APPROVED")])
    assert _disposition(snapshot) == ("approved-exact-head", True)


def test_la_derniere_voix_ecrase_les_anciennes():
    """Latest voice wins : une review plus recente decide, pas la premiere."""
    snapshot = _snapshot(reviews=[
        {"state": "APPROVED"},
        _review("COMMENTED"),
    ])
    assert _disposition(snapshot) == ("reviewed-without-disposition", False)


# ---------------------------------------------------------------------------
# Le verdict, branche par branche.
# ---------------------------------------------------------------------------


def test_un_snapshot_vide_donne_un_blocked_sans_dossier():
    """Aucun dossier, aucune erreur : le refus nomme son absence."""
    entree = _classer()
    assert entree["verdict"] == apc.VERDICT_BLOCKED
    assert entree["reject_cause"] == "no dossier on this pull request"


def test_un_dossier_absent_avec_une_erreur_nomme_l_erreur():
    """Le refus d'un dossier se lit tel quel : la cause est reprise."""
    entree = _classer(evaluate_with_dossier=lambda snapshot: (
        "", ["lane must be qualifying"], None))
    assert entree["verdict"] == apc.VERDICT_BLOCKED
    assert "lane must be qualifying" in entree["reject_cause"]


def test_une_tete_perimee_donne_stale():
    """Une tete perimee ne se revalide pas : la file la met de cote."""
    entree = _classer(evaluate_with_dossier=lambda snapshot: (
        "", ["head is stale"], None))
    assert entree["verdict"] == apc.QUEUE_VERDICT_STALE
    assert entree["reject_cause"] == "head is stale"


def test_une_conversation_muee_donne_stale():
    """Un fil mute apres le dossier perime le dossier : STALE."""
    entree = _classer(evaluate_with_dossier=lambda snapshot: (
        "", ["discussion changed after dossier"], None))
    assert entree["verdict"] == apc.QUEUE_VERDICT_STALE
    assert "discussion changed after dossier" in entree["reject_cause"]


def _dwell(lift_at: str, **champs):
    """Le collaborateur DWELL : un plancher lu sur la jambe PR gate."""
    champs.setdefault("evaluate_with_dossier", lambda snapshot: (
        "", [apc.PR_GATE_CONTRADICTION_PREFIX + " (red)"], None))
    champs.setdefault("dwell_pending_message", lambda run: {"lift_at": lift_at})
    champs.setdefault("last_dossier_candidate", lambda snapshot: _Dossier(0))
    return champs


def test_un_plancher_dwell_non_ecoule_donne_dwell_pending():
    """Un plancher non ecoule est un minuteur, pas un defaut de dossier."""
    entree = _classer(**_dwell("2026-10-08T21:00:00Z"))
    assert entree["verdict"] == apc.QUEUE_VERDICT_DWELL_PENDING
    assert "DWELL floor not elapsed until 2026-10-08T21:00:00Z" in (
        entree["reject_cause"])
    assert entree["dwell_until"] == "2026-10-08T21:00:00Z"


def test_un_plancher_dwell_ecoule_donne_blocked():
    """Le plancher ecoule ne rend pas la main seul : le dossier est a
    refaire."""
    entree = _classer(**_dwell("2026-10-08T19:00:00Z"))
    assert entree["verdict"] == apc.VERDICT_BLOCKED
    assert "DWELL floor elapsed at 2026-10-08T19:00:00Z" in (
        entree["reject_cause"])


def test_un_dwell_avec_une_autre_erreur_garde_le_refus_integral():
    """Le DWELL ne s'intercepte que seul : une autre erreur garde le refus
    fail-closed."""
    entree = _classer(**_dwell(
        "2026-10-08T21:00:00Z",
        evaluate_with_dossier=lambda snapshot: (
            "", [apc.PR_GATE_CONTRADICTION_PREFIX + " (red)", "lane refusee"],
            None),
    ))
    assert entree["verdict"] == apc.VERDICT_BLOCKED
    assert "DWELL floor" not in entree["reject_cause"]
    assert "lane refusee" in entree["reject_cause"]


def test_un_dwell_avec_une_jambe_en_vol_donne_blocked():
    """Une jambe en vol l'emporte sur le plancher : rien ne se consomme."""
    snapshot = _snapshot(checkRuns=[{"name": "PR gate", "status": "queued"}])
    entree = _classer(snapshot, **_dwell("2026-10-08T21:00:00Z"))
    assert entree["verdict"] == apc.VERDICT_BLOCKED
    assert "checks in-flight on the head: PR gate" in entree["reject_cause"]


def test_un_verdict_ready_non_rederive_donne_blocked():
    """Un dossier READY que l'organe ne derive plus est une demotion nommee."""
    entree = _classer(
        evaluate_with_dossier=lambda snapshot: (
            apc.VERDICT_READY, [], _Dossier(0)),
        derive_verdict=lambda snapshot, probe: (
            apc.VERDICT_BLOCKED, ["1 unresolved review thread(s)"]),
    )
    assert entree["verdict"] == apc.VERDICT_BLOCKED
    assert "verdict READY no longer derived at the head" in (
        entree["reject_cause"])
    assert "unresolved review thread" in entree["reject_cause"]


def test_une_jambe_en_vol_bloque_un_dossier_ready():
    """Une jambe sans conclusion sur la tete : le dossier ne vaut plus."""
    snapshot = _snapshot(checkRuns=[{"name": "PR gate", "status": "queued"}])
    entree = _classer(snapshot, evaluate_with_dossier=lambda snap: (
        apc.VERDICT_READY, [], _Dossier(0)))
    assert entree["verdict"] == apc.VERDICT_BLOCKED
    assert "checks in-flight on the head: PR gate" in entree["reject_cause"]


def test_un_changes_requested_bloque_un_dossier_ready():
    """Une reserve posee se leve avant de consommer."""
    snapshot = _snapshot(reviews=[_review("CHANGES_REQUESTED")])
    entree = _classer(snapshot, evaluate_with_dossier=lambda snap: (
        apc.VERDICT_READY, [], _Dossier(0)))
    assert entree["verdict"] == apc.VERDICT_BLOCKED
    assert "CHANGES_REQUESTED" in entree["reject_cause"]


def test_sans_review_qualifiante_la_file_donne_review_ready():
    """Le dossier est intact, seule la porte de review manque : la file
    attend la relecture, elle ne refuse pas."""
    snapshot = _snapshot(reviews=[_review("APPROVED", login="worker-bot")])
    entree = _classer(snapshot, evaluate_with_dossier=lambda snap: (
        apc.VERDICT_READY, [], _Dossier(0)))
    assert entree["verdict"] == apc.QUEUE_VERDICT_REVIEW_READY
    assert "only the qualifying review door is missing" in (
        entree["reject_cause"])
    assert entree["review_qualifying"] is False
    assert entree["review_disposition"] == "approved-exact-head"


def test_une_review_qualifiante_sur_la_tete_exacte_donne_ready():
    """Le cas nominal : dossier intact, porte de review ouverte."""
    snapshot = _snapshot(reviews=[_review("APPROVED")])
    entree = _classer(snapshot, evaluate_with_dossier=lambda snap: (
        apc.VERDICT_READY, [], _Dossier(0)))
    assert entree["verdict"] == apc.VERDICT_READY
    assert entree["reject_cause"] == ""
    assert entree["review_qualifying"] is True


def test_une_campagne_gelee_bloque_avant_le_verdict():
    """Le gel passe avant le verdict : une PR gelee ne se consomme pas."""
    entree = _classer(
        evaluate_with_dossier=lambda snapshot: (
            apc.VERDICT_READY, [], _Dossier(0)),
        frozen_umbrella_exclusion=lambda title, body, head: "veto user #17040",
    )
    assert entree["verdict"] == apc.VERDICT_BLOCKED
    assert entree["reject_cause"] == "frozen campaign: veto user #17040"


def test_un_dossier_bloque_atteste_donne_blocked():
    """Un dossier BLOCKED atteste tient : la file nomme les champs
    bloquants."""
    entree = _classer(
        evaluate_with_dossier=lambda snapshot: (
            apc.VERDICT_BLOCKED, [], _Dossier(0, b0="blocked")),
        blocking_fields=lambda dossier: ["b0"],
    )
    assert entree["verdict"] == apc.VERDICT_BLOCKED
    assert "dossier attests BLOCKED" in entree["reject_cause"]
    assert "b0" in entree["reject_cause"]


def test_un_dossier_bloque_b0_seul_reexpire_donne_un_re_stamp():
    """Le dossier BLOCKED pour le B.0 seul expire quand le B.0 ne bloque
    plus : il faut un dossier neuf, pas un merge."""
    entree = _classer(
        evaluate_with_dossier=lambda snapshot: (
            apc.VERDICT_BLOCKED, [], _Dossier(0, b0="blocked")),
        recheck_blocked_b0=lambda pr, verdict, dossier, probe: (
            "", ["the dossier's stated reason is extinguished"], None),
        blocking_fields=lambda dossier: ["b0"],
    )
    assert entree["verdict"] == apc.VERDICT_BLOCKED
    assert "no longer blocks" in entree["reject_cause"]
    assert "a fresh third-party dossier is required" in entree["reject_cause"]


def test_un_dossier_perime_donne_stale():
    """Un dossier de plus de 24 h n'atteste plus une tete exacte."""
    entree = _classer(
        now=datetime(2026, 10, 10, 12, 0, tzinfo=timezone.utc),
        evaluate_with_dossier=lambda snapshot: (
            apc.VERDICT_READY, [], _Dossier(0, "2026-10-08T00:00:00Z")),
    )
    assert entree["verdict"] == apc.QUEUE_VERDICT_STALE
    assert "dossier is" in entree["reject_cause"]
    assert "a fresh adjoint preflight is required" in entree["reject_cause"]


def test_un_commentaire_etranger_apres_le_dossier_donne_stale():
    """Un commentaire etranger pose apres le dossier perime le dossier."""
    entree = _classer(
        evaluate_with_dossier=lambda snapshot: (
            apc.VERDICT_READY, [], _Dossier(0)),
        foreign_tail_rows=lambda comments, dossier: [{"body": "hello"}],
    )
    assert entree["verdict"] == apc.QUEUE_VERDICT_STALE
    assert "1 foreign comment(s) posted after the dossier" in (
        entree["reject_cause"])


# ---------------------------------------------------------------------------
# La forme de l'entree publiee.
# ---------------------------------------------------------------------------


def test_l_entree_expose_les_champs_du_dossier_atteste():
    """L'entree publiee porte les champs du dossier atteste."""
    dossier = _Dossier(
        1, "2026-10-08T18:00:00Z",
        **{"surfaces-sha256": "abc", "b0": "clear", "domain": "pass"})
    snapshot = _snapshot(comments=[
        {"id": 11, "body": "avant"},
        {"id": 22, "body": "dossier"},
    ])
    entree = _classer(snapshot, evaluate_with_dossier=lambda snap: (
        apc.VERDICT_READY, [], dossier))
    assert entree["dossier_comment_id"] == "22"
    assert entree["dossier_created_at"] == "2026-10-08T18:00:00Z"
    assert entree["surfaces_sha256"] == "abc"
    assert entree["b0_rc"] == "clear"
    assert entree["domain"] == "pass"
    assert entree["tail_to_read"] == 0
    assert entree["last_comment_is_dossier"] is True


def test_l_age_du_dossier_est_une_difference_en_minutes():
    """L'age publie est la difference entre l'instant-T et la pose."""
    entree = _classer(evaluate_with_dossier=lambda snap: (
        apc.VERDICT_READY, [], _Dossier(0, "2026-10-08T18:30:00Z")))
    assert entree["dossier_age_minutes"] == 90


def test_un_dossier_sans_horodatage_n_a_pas_d_age():
    """Un dossier sans horodatage n'a pas d'age : on n'invente pas."""
    entree = _classer(evaluate_with_dossier=lambda snap: (
        apc.VERDICT_READY, [], _Dossier(0)))
    assert entree["dossier_age_minutes"] is None
    assert entree["dossier_created_at"] == ""


def test_le_commentaire_apres_le_dossier_compte_dans_la_queue():
    """Le compte brut des commentaires a lire reste publie, a titre
    d'information."""
    snapshot = _snapshot(comments=[
        {"id": 1, "body": "dossier"},
        {"id": 2, "body": "un"},
        {"id": 3, "body": "deux"},
    ])
    entree = _classer(snapshot, evaluate_with_dossier=lambda snap: (
        apc.VERDICT_READY, [], _Dossier(0)))
    assert entree["tail_to_read"] == 2
    assert entree["last_comment_is_dossier"] is False


def test_le_libelle_des_checks_reflete_les_jambes_en_vol():
    """Une jambe en vol se lit dans le libelle publie."""
    snapshot = _snapshot(checkRuns=[{"name": "PR gate", "status": "queued"}])
    entree = _classer(snapshot, evaluate_with_dossier=lambda snap: (
        apc.VERDICT_READY, [], _Dossier(0)))
    assert entree["checks"] == "in-flight"


def test_le_libelle_des_checks_reflete_la_contradiction():
    """Une claim contredite se lit dans le libelle publie."""
    entree = _classer(
        evaluate_with_dossier=lambda snapshot: (
            apc.VERDICT_READY, [], _Dossier(0)),
        check_claim_contradictions=lambda claim, runs: ["PR gate rouge"],
    )
    assert entree["checks"] == "not-green"


def test_le_libelle_des_checks_vert_par_defaut():
    """Sans contradiction, la claim tient : le libelle le dit."""
    entree = _classer(evaluate_with_dossier=lambda snapshot: (
        apc.VERDICT_READY, [], _Dossier(0)))
    assert entree["checks"] == "latest-wins-green"


def test_le_tag_de_grain_est_expose():
    """Le tag de grain du corps de la PR remonte dans l'entree."""
    entree = _classer(
        evaluate_with_dossier=lambda snapshot: (
            apc.VERDICT_READY, [], _Dossier(0)),
        parse_grain_tag=lambda body: {"lane": CARRIER, "grain": "MED/harnais"},
    )
    assert entree["grain_tag"] == {"lane": CARRIER, "grain": "MED/harnais"}


def test_le_dossier_refuse_est_annote_sans_retablir_son_verdict():
    """Un dossier refuse est ANNOTE (domaine, empreinte, age), jamais
    retabli : le refus du gate reste la seule verite."""
    entree = _classer(
        evaluate_with_dossier=lambda snapshot: ("", ["head is stale"], None),
        last_dossier_candidate=lambda snapshot: _Dossier(
            0, "2026-10-08T18:00:00Z",
            **{"surfaces-sha256": "abc", "b0": "clear", "domain": "pass"}),
    )
    assert entree["verdict"] == apc.QUEUE_VERDICT_STALE
    assert entree["surfaces_sha256"] == "abc"
    assert entree["domain"] == "pass"
    assert entree["dossier_age_minutes"] == 120


def test_l_entree_porte_le_pr_et_la_tete():
    """Le numero et la tete de la PR sont repris tels quels."""
    entree = _classer(
        snapshot=_snapshot(number=777, headRefOid="f" * 40),
        evaluate_with_dossier=lambda snapshot: (
            apc.VERDICT_READY, [], _Dossier(0)),
    )
    assert entree["pr"] == 777
    assert entree["head"] == "f" * 40


def test_une_pr_fusionnee_porte_son_horodatage_de_merge():
    """La date de fusion voyage avec l'entree : elle date le merge."""
    entree = _classer(
        snapshot=_snapshot(mergedAt="2026-10-08T19:30:00Z"),
        evaluate_with_dossier=lambda snapshot: (
            apc.VERDICT_READY, [], _Dossier(0)),
    )
    assert entree["merged_at"] == "2026-10-08T19:30:00Z"


# ---------------------------------------------------------------------------
# La couture avec l'organe.
# ---------------------------------------------------------------------------


def _base_snapshot_reelle() -> dict:
    """Un instantane REEL : les memes surfaces que les tests de l'organe."""
    return {
        "number": 123,
        "body": "Grain: MED/harnais -- lane %s -- prev: MED\n\nPR body" % CARRIER,
        "headRefOid": HEAD,
        "state": "OPEN",
        "title": "PR title",
        "isDraft": False,
        "baseRefName": "main",
        "createdAt": "2026-10-08T08:00:00Z",
        "comments": [_comment("ordinary earlier comment")],
        "reviews": [],
        "threads": [{"isResolved": True}],
        "checkRuns": [{
            "id": 1,
            "name": "PR gate",
            "status": "completed",
            "conclusion": "success",
            "started_at": "2026-09-20T10:00:00Z",
            "output": {"title": "PR gate -- all green"},
        }],
        "changedFiles": 3,
        "additions": 42,
        "deletions": 7,
    }


def _corps_dossier(snapshot: dict, **champs: str) -> str:
    """Le corps d'un dossier atteste, avec l'empreinte des surfaces lue."""
    fields = {
        "schema": "1",
        "lane": "myia-po-2025:CoursIA-2",
        "pr": str(snapshot["number"]),
        "head": HEAD,
        "complete": "true",
        "body": "read",
        "comments-reviewed": "1",
        "reviews-reviewed": "0",
        "threads-reviewed": "1",
        "threads-unresolved": "0",
        "surfaces-sha256": mod.surfaces_fingerprint(snapshot),
        "diff-files": "3",
        "diff-additions": "42",
        "diff-deletions": "7",
        "checks": "latest-wins-green",
        "b0": "clear",
        "scope": "pass",
        "domain": "pass",
        "verdict": "READY",
        "organ": "check_adjoint_prevalidation.py",
        "organ-command": (
            "python scripts/check_adjoint_prevalidation.py --derive-verdict "
            "%s" % snapshot["number"]
        ),
        "organ-rc": "0",
    }
    fields.update(champs)
    return "\n".join([mod.START] + [
        "%s: %s" % (cle, valeur) for cle, valeur in fields.items()] + [mod.END])


def _snapshot_avec_dossier(**champs: str) -> dict:
    """Un instantane reel : dossier atteste, porte par une lane tierce."""
    snapshot = _base_snapshot_reelle()
    snapshot["comments"] = [
        *snapshot["comments"], _comment(_corps_dossier(snapshot, **champs))]
    return snapshot


def _sonde(pr) -> dict:
    return {"blocked": False, "blocking": []}


def _collaborateurs_de_l_organe() -> apc.Collaborators:
    """Les collaborateurs de l'organe, lus tels que l'organe les resout."""
    return apc.Collaborators(
        evaluate_with_dossier=mod.evaluate_with_dossier,
        derive_verdict=mod.derive_verdict,
        recheck_blocked_b0=mod.recheck_blocked_b0,
        frozen_umbrella_exclusion=mod.frozen_umbrella_exclusion,
        normalize_author_login=mod.gh_identity.normalize_author_login,
        coordinator_review_logins=mod.COORDINATOR_REVIEW_LOGINS,
        latest_wins_check_runs=mod.latest_wins_check_runs,
        check_claim_contradictions=mod.check_claim_contradictions,
        dwell_pending_message=mod._dwell_pending_message,
        last_dossier_candidate=mod._last_dossier_candidate,
        foreign_tail_rows=mod._foreign_tail_rows,
        blocking_fields=mod.blocking_fields,
        parse_grain_tag=mod.grain_tag.parse_grain_tag,
        parse_ts=mod._parse_ts,
    )


def test_les_champs_du_module_sont_ceux_de_l_entree_de_l_organe():
    """La couture des formes : le module rend EXACTEMENT les champs que
    l'entree publiee porte, ni plus ni moins."""
    champs = set(_classer())
    organe = {champ.name for champ in dataclasses.fields(mod.QueueEntry)}
    assert champs == organe


def test_l_organe_rend_ce_que_le_module_rend(monkeypatch):
    """Sur un instantane REEL, l'organe et le module rendent la meme
    entree, champ par champ."""
    # La porte PILE est une mesure repo-wide : elle n'a rien a faire dans
    # une comparaison de formes, et elle lirait le depot.
    monkeypatch.setattr(mod, "default_stack_index", lambda: None)
    snapshot = _snapshot_avec_dossier()
    entry = mod.classify_snapshot(snapshot, now=NOW, probe=_sonde)
    champs = apc.classify_snapshot(
        snapshot,
        now=NOW,
        stale_after_minutes=mod.STALE_AFTER_MINUTES_DEFAULT,
        probe=_sonde,
        collaborators=_collaborateurs_de_l_organe(),
    )
    assert champs == entry.to_json()


def test_l_organe_resout_les_collaborateurs_au_moment_de_l_appel(monkeypatch):
    """Un collaborateur remplace sur l'organe atteint la decision : la
    resolution se fait AU MOMENT DE L'APPEL, pas a l'import."""
    monkeypatch.setattr(
        mod, "frozen_umbrella_exclusion", lambda *_a: "veto user #17040")
    entry = mod.classify_snapshot(
        _snapshot_avec_dossier(), now=NOW, probe=_sonde)
    assert entry.verdict == mod.VERDICT_BLOCKED
    assert "frozen campaign" in entry.reject_cause


def test_le_vocabulaire_des_verdicts_a_une_seule_source():
    """Le gate et la file nomment la meme chose : une source, pas deux."""
    assert mod.VERDICT_READY == apc.VERDICT_READY
    assert mod.VERDICT_BLOCKED == apc.VERDICT_BLOCKED
    assert mod.QUEUE_VERDICT_STALE == apc.QUEUE_VERDICT_STALE
    assert mod.QUEUE_VERDICT_REVIEW_READY == apc.QUEUE_VERDICT_REVIEW_READY
    assert mod.QUEUE_VERDICT_DWELL_PENDING == apc.QUEUE_VERDICT_DWELL_PENDING


def test_l_ancre_du_rouge_pr_gate_designe_le_message_de_l_organe():
    """L'ancre de partition du rouge PR gate designe EXACTEMENT le message
    que l'organe construit : une copie divergerait en silence."""
    runs = [{
        "name": "PR gate",
        "status": "completed",
        "conclusion": "failure",
    }]
    raisons = mod.check_claim_contradictions("latest-wins-green", runs)
    assert raisons, "le check rouge ne devrait pas passer"
    assert raisons[0].startswith(apc.PR_GATE_CONTRADICTION_PREFIX), raisons


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
