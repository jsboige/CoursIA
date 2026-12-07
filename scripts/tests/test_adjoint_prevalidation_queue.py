"""Tests de la couche de DECISION de la file du gate de prevalidation d'adjoint.

Le module sous test est ``scripts/ci/adjoint_prevalidation_queue.py`` : la
PARTIE PURE de ``build_queue``, extraite de l'organe
``scripts/check_adjoint_prevalidation.py``. La decision est ce qui decide
DE LA FILE : la deduplication des demandes, le tri oldest-first, le nommage
des trous, le compte par verdict, les projections consomme, les
chronometries, la forme du payload publie, la politique de relecture et la
ligne de suivi. La lecture (reseau, fils) et l'horloge restent dans
l'organe.

Deux familles de tests vivent ici :

- les tests ISOLES pinnent la decision sur des entrees REELLES -- des
  entrees reellement classees par l'organe -- et sur les cas limites de la
  file : age illisible, age egal, file vide, PR non tentee par le budget,
  delai de fusion anterieur au dossier ;
- les tests INTEGRES pinnent la couture : l'organe rend exactement ce que le
  module rend, et le module ne parle a PERSONNE (verifie sur son ARBRE
  SYNTAXTIQUE).

Run: python -m pytest scripts/tests/test_adjoint_prevalidation_queue.py
"""
from __future__ import annotations

import ast
import importlib.util
import json
import sys
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPTS_DIR = HERE.parent
ORGAN_PATH = SCRIPTS_DIR / "check_adjoint_prevalidation.py"
MODULE_PATH = SCRIPTS_DIR / "ci" / "adjoint_prevalidation_queue.py"

# Le module pur est charge comme l'organe le charge : une seule instance,
# un seul espace de branchement.
if str(SCRIPTS_DIR / "ci") not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR / "ci"))

import adjoint_prevalidation_queue as apq  # noqa: E402

_spec = importlib.util.spec_from_file_location(
    "check_adjoint_prevalidation_queue_organ", ORGAN_PATH
)
mod = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = mod
_spec.loader.exec_module(mod)

NOW = datetime(2026, 10, 8, 20, 0, tzinfo=timezone.utc)
HEAD = "0123456789abcdef0123456789abcdef01234567"
CARRIER = "myia-po-2026:CoursIA"


def _clear_probe(pr):
    return {"blocked": False, "blocking": []}


def _comment(body: str, login: str = "jsboige") -> dict:
    return {"author": {"login": login}, "body": body}


def _base_snapshot(number: int = 123) -> dict:
    return {
        "number": number,
        "body": f"Grain: MED/harnais -- lane {CARRIER} -- prev: MED\n\nPR body",
        "headRefOid": HEAD,
        "state": "OPEN",
        "title": "PR title",
        "isDraft": False,
        "baseRefName": "main",
        "comments": [_comment("ordinary earlier comment")],
        "reviews": [{"state": "COMMENTED"}, {"state": "APPROVED"}],
        "threads": [{"isResolved": True}],
        "checkRuns": [
            {
                "id": 1,
                "name": "PR gate",
                "status": "completed",
                "conclusion": "success",
                "started_at": "2026-09-20T10:00:00Z",
                "output": {"title": "PR gate -- all green"},
            }
        ],
        "changedFiles": 3,
        "additions": 42,
        "deletions": 7,
    }


def _dossier_body(snapshot: dict, **champs: str) -> str:
    """Le corps d'un dossier atteste, avec l'empreinte des surfaces lue."""
    fields = {
        "schema": "1",
        "lane": "myia-po-2025:CoursIA-2",
        "pr": str(snapshot["number"]),
        "head": HEAD,
        "complete": "true",
        "body": "read",
        "comments-reviewed": "1",
        "reviews-reviewed": "2",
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
            f"{snapshot['number']}"
        ),
        "organ-rc": "0",
    }
    fields.update(champs)
    lines = [mod.START, *(f"{key}: {value}" for key, value in fields.items()), mod.END]
    return "\n".join(lines)


def _snapshot_avec_dossier(number: int = 123, **champs: str) -> dict:
    """Un snapshot reel : dossier atteste, porte par une lane tierce."""
    snapshot = _base_snapshot(number)
    snapshot["comments"] = [
        *snapshot["comments"],
        _comment(_dossier_body(snapshot, **champs)),
    ]
    return snapshot


def _entree_reelle(number: int = 123, **champs: str) -> dict:
    """Une entree REELLEMENT classee par l'organe, sous sa forme publiee."""
    snapshot = _snapshot_avec_dossier(number, **champs)
    entry = mod.classify_snapshot(snapshot, now=NOW, probe=_clear_probe)
    return entry.to_json()


def _entree(pr: int, verdict: str, **champs) -> dict:
    """Une entree de queue sous sa forme publiee, pour les cas limites."""
    base = {
        "pr": pr,
        "verdict": verdict,
        "created_at": "2026-10-08T10:00:00Z",
        "head": HEAD,
        "dossier_comment_id": "",
        "dossier_created_at": "",
        "merged_at": "",
        "surfaces_sha256": "",
        "b0_rc": "",
        "checks": "latest-wins-green",
        "domain": "",
        "review_qualifying": False,
        "review_disposition": "",
        "grain_tag": None,
        "last_comment_is_dossier": False,
        "tail_to_read": 0,
        "dossier_age_minutes": None,
        "dwell_until": "",
        "reject_cause": "",
    }
    base.update(champs)
    return base


def _payload(**champs) -> dict:
    """Un payload publie, avec les valeurs par defaut de la file."""
    defauts = {
        "requested": [123],
        "entries": [],
        "unknown": [],
        "stale_after_minutes": 1440,
        "workers": 4,
        "time_budget_seconds": None,
        "elapsed_seconds": 0.0,
        "api_calls": {"rest": 0, "graphql": 0},
        "ready_verdict": "READY",
    }
    defauts.update(champs)
    return apq.build_queue_payload(**defauts)


# ---------------------------------------------------------------------------
# La lecture d'un horodatage.
# ---------------------------------------------------------------------------


def test_la_lecture_d_un_horodatage_en_z_donne_un_instant_utc():
    """Le suffixe Z est l'ecriture de GitHub : l'instant est en UTC."""
    instant = apq.parse_ts("2026-10-08T19:00:00Z")
    assert instant == datetime(2026, 10, 8, 19, 0, tzinfo=timezone.utc)


def test_la_lecture_d_un_horodatage_avec_un_decalage_conserve_l_instant():
    """Un decalage explicite est conserve tel quel."""
    instant = apq.parse_ts("2026-10-08T21:00:00+02:00")
    assert instant is not None
    assert instant.utcoffset() is not None


def test_un_horodatage_illisible_ne_vaut_pas_d_instant():
    """Une chaine qui n'est pas un horodatage ne vaut rien, sans erreur."""
    assert apq.parse_ts("pas une date") is None


def test_un_horodatage_absent_ne_vaut_pas_d_instant():
    """L'absence est un cas normal, pas une exception."""
    assert apq.parse_ts(None) is None
    assert apq.parse_ts("") is None


# ---------------------------------------------------------------------------
# La deduplication des demandes.
# ---------------------------------------------------------------------------


def test_la_deduplication_retire_les_doublons():
    """La meme PR demandee deux fois n'est lue qu'une fois."""
    assert apq.dedupe_requested([5, 5, 6, 5]) == [5, 6]


def test_la_deduplication_preserve_l_ordre_de_la_demande():
    """L'ordre de la demande est preserve : la lecture suit la demande."""
    assert apq.dedupe_requested([9, 8, 9, 7]) == [9, 8, 7]


def test_une_demande_vide_ne_donne_rien():
    """Une file sans demande est une file vide, pas une erreur."""
    assert apq.dedupe_requested([]) == []


# ---------------------------------------------------------------------------
# Les PRs que le budget a laisse de cote.
# ---------------------------------------------------------------------------


def test_les_prs_non_tentees_sont_nommees_dans_l_ordre_de_la_demande():
    """Ce qui n'a pas ete tente est nomme, dans l'ordre de la demande."""
    manque = apq.missing_after_budget([4, 5, 6], {5})
    assert manque == [4, 6]


def test_une_pr_tentee_n_est_pas_nommee():
    """Une PR lue n'apparait pas parmi les trous."""
    assert apq.missing_after_budget([4, 5], {4, 5}) == []


# ---------------------------------------------------------------------------
# Le tri de la file.
# ---------------------------------------------------------------------------


def test_la_file_est_triee_par_age_croissant():
    """La plus ancienne d'abord : c'est l'ordre de consommation."""
    viejo = _entree(2, "READY", created_at="2026-10-01T00:00:00Z")
    reciente = _entree(1, "READY", created_at="2026-10-02T00:00:00Z")
    assert [e["pr"] for e in apq.order_entries([reciente, viejo])] == [2, 1]


def test_a_age_egal_le_numero_departage():
    """Deux PRs du meme age : le plus petit numero passe devant."""
    premiere = _entree(11, "READY", created_at="2026-10-03T00:00:00Z")
    seconde = _entree(12, "READY", created_at="2026-10-03T00:00:00Z")
    assert [e["pr"] for e in apq.order_entries([seconde, premiere])] == [11, 12]


def test_un_age_illisible_place_l_entree_a_la_fin():
    """Une entree sans age lisible ne passe pas devant les autres."""
    sans_age = _entree(1, "READY", created_at="")
    datee = _entree(2, "READY", created_at="2026-10-03T00:00:00Z")
    assert [e["pr"] for e in apq.order_entries([sans_age, datee])] == [2, 1]


def test_le_tri_est_stable():
    """A age et numero egaux, l'ordre de la demande decide."""
    premiere = _entree(7, "READY", created_at="2026-10-03T00:00:00Z")
    seconde = _entree(7, "REVIEW_READY", created_at="2026-10-03T00:00:00Z")
    triees = apq.order_entries([premiere, seconde])
    assert [e["verdict"] for e in triees] == ["READY", "REVIEW_READY"]


def test_une_file_vide_reste_vide():
    """Le tri d'une file vide ne fait rien."""
    assert apq.order_entries([]) == []


def test_le_tri_porte_sur_des_entrees_reellement_classees():
    """Le tri des entrees REELLES de la queue suit l'age de creation."""
    ancienne = _entree_reelle(8)
    ancienne["created_at"] = "2026-10-01T00:00:00Z"
    nouvelle = _entree_reelle(9)
    nouvelle["created_at"] = "2026-10-02T00:00:00Z"
    assert [e["pr"] for e in apq.order_entries([nouvelle, ancienne])] == [8, 9]


# ---------------------------------------------------------------------------
# Le tri des trous.
# ---------------------------------------------------------------------------


def test_les_trous_sont_nommes_par_numero():
    """La lecture en parallele rend les trous dans l'ordre d'arrivee."""
    trous = [{"pr": 9, "error": "b"}, {"pr": 2, "error": "a"}]
    assert [t["pr"] for t in apq.order_unknown(trous)] == [2, 9]


def test_le_tri_des_trous_est_stable():
    """A numero egal, l'ordre d'arrivee decide."""
    trous = [{"pr": 4, "error": "premier"}, {"pr": 4, "error": "second"}]
    assert [t["error"] for t in apq.order_unknown(trous)] == ["premier", "second"]


def test_un_trou_sans_numero_ne_casse_pas_le_tri():
    """Un trou sans numero passe en queue du classement des trous."""
    trous = [{"pr": 3, "error": "a"}, {"error": "b"}]
    assert [t.get("pr") for t in apq.order_unknown(trous)] == [None, 3]


# ---------------------------------------------------------------------------
# Les statistiques d'un echantillon.
# ---------------------------------------------------------------------------


def test_un_echantillon_vide_donne_un_compte_nul():
    """Vide = compte nul et champs nuls : jamais de cle absente."""
    assert apq.summarize_stats([]) == {
        "count": 0, "min": None, "max": None, "mean": None, "median": None
    }


def test_une_seule_valeur_donne_le_meme_minimum_et_maximum():
    """Un echantillon d'un seul element a un seul extremum."""
    stats = apq.summarize_stats([12.5])
    assert stats["count"] == 1
    assert stats["min"] == stats["max"] == 12.5
    assert stats["mean"] == stats["median"] == 12.5


def test_le_median_d_un_echantillon_pair_est_la_moyenne_des_du_milieu():
    """Un echantillon pair n'a pas de valeur du milieu : sa moyenne."""
    stats = apq.summarize_stats([1.0, 2.0, 3.0, 4.0])
    assert stats["count"] == 4
    assert stats["min"] == 1.0
    assert stats["max"] == 4.0
    assert stats["mean"] == 2.5
    assert stats["median"] == 2.5


def test_le_median_d_un_echantillon_impair_est_la_valeur_du_milieu():
    """Un echantillon impair a une valeur du milieu."""
    stats = apq.summarize_stats([3.0, 1.0, 2.0])
    assert stats["median"] == 2.0
    assert stats["mean"] == 2.0


# ---------------------------------------------------------------------------
# Les metriques de la file.
# ---------------------------------------------------------------------------


def test_le_compte_par_verdict_compte_chaque_entree():
    """Chaque entree compte dans SON verdict."""
    entrees = [
        _entree(1, "READY"),
        _entree(2, "REVIEW_READY"),
        _entree(3, "STALE"),
        _entree(4, "READY"),
    ]
    metrics = apq.queue_metrics(entrees, ready_verdict="READY")
    assert metrics["READY"] == 2
    assert metrics["REVIEW_READY"] == 1
    assert metrics["STALE"] == 1


def test_la_projection_consume_compte_les_succes_et_les_rejets():
    """La projection consume groupe les rejets par verdict."""
    entrees = [
        _entree(1, "READY"),
        _entree(2, "REVIEW_READY"),
        _entree(3, "STALE"),
    ]
    consume = apq.queue_metrics(entrees, ready_verdict="READY")["consume"]
    assert consume["attempts"] == 3
    assert consume["success"] == 1
    assert consume["rejects_by_cause"] == {"REVIEW_READY": 1, "STALE": 1}


def test_un_verdict_vide_compte_comme_inconnu_dans_les_rejets():
    """Une entree sans verdict ne disparait pas du compte des rejets."""
    entrees = [_entree(1, "")]
    consume = apq.queue_metrics(entrees, ready_verdict="READY")["consume"]
    assert consume["rejects_by_cause"] == {"UNKNOWN": 1}


def test_les_chronometries_vides_ont_un_compte_nul():
    """Sans dossier, les chronometries restent vides (jamais une division)."""
    timing = apq.queue_metrics([_entree(1, "READY")], ready_verdict="READY")["timing"]
    assert timing["dossier_age_minutes"]["count"] == 0
    assert timing["merged_after_dossier_minutes"]["count"] == 0


def test_le_delai_dossier_vers_merge_est_expose_en_minutes():
    """Un dossier pose puis une fusion : le delai est un fait, pas une
    hypothese."""
    entrees = [_entree(
        1, "READY",
        dossier_created_at="2026-10-08T19:00:00Z",
        merged_at="2026-10-08T20:30:00Z",
    )]
    stats = apq.queue_metrics(entrees, ready_verdict="READY")["timing"][
        "merged_after_dossier_minutes"
    ]
    assert stats["count"] == 1
    assert stats["min"] == 90
    assert stats["max"] == 90
    assert stats["mean"] == 90
    assert stats["median"] == 90


def test_un_delai_anterieur_au_dossier_est_ignore():
    """Une fusion anterieure a la pose du dossier n'est pas un delai."""
    entrees = [_entree(
        1, "READY",
        dossier_created_at="2026-10-08T20:00:00Z",
        merged_at="2026-10-08T19:00:00Z",
    )]
    stats = apq.queue_metrics(entrees, ready_verdict="READY")["timing"][
        "merged_after_dossier_minutes"
    ]
    assert stats["count"] == 0


def test_l_age_du_dossier_est_expose_en_minutes():
    """L'age du dossier au moment de la queue est une moyenne, pas un
    compteur."""
    entrees = [
        _entree(1, "READY", dossier_age_minutes=60),
        _entree(2, "READY", dossier_age_minutes=120),
    ]
    stats = apq.queue_metrics(entrees, ready_verdict="READY")["timing"][
        "dossier_age_minutes"
    ]
    assert stats["count"] == 2
    assert stats["min"] == 60
    assert stats["max"] == 120
    assert stats["mean"] == 90


def test_les_metriques_portent_le_compte_avant_les_projections():
    """L'ordre des cles est publie : le compte par verdict vient d'abord."""
    metrics = apq.queue_metrics([_entree(1, "READY")], ready_verdict="READY")
    assert list(metrics) == ["READY", "consume", "timing"]


# ---------------------------------------------------------------------------
# Le payload publie.
# ---------------------------------------------------------------------------


def test_le_payload_publie_porte_ses_cles_dans_l_ordre():
    """La forme du payload est un contrat de lecture."""
    payload = _payload()
    assert list(payload) == [
        "schema",
        "stale_after_minutes",
        "requested",
        "queue",
        "unknown",
        "metrics",
        "run",
    ]


def test_le_bloc_run_porte_ses_cles_dans_l_ordre():
    """Le bloc de cout est lu par un lecteur, sa forme est fixee."""
    payload = _payload()
    assert list(payload["run"]) == [
        "workers",
        "elapsed_seconds",
        "time_budget_seconds",
        "budget_exhausted",
        "prs_requested",
        "prs_classified",
        "api_calls",
    ]


def test_le_payload_d_une_file_vide():
    """Une file sans PR : le payload est vide, pas absent."""
    payload = _payload(requested=[], entries=[])
    assert payload["queue"] == []
    assert payload["unknown"] == []
    assert payload["requested"] == []
    assert payload["run"]["prs_requested"] == 0
    assert payload["run"]["prs_classified"] == 0
    assert payload["run"]["budget_exhausted"] is False
    assert payload["metrics"]["consume"]["attempts"] == 0


def test_le_payload_publie_les_prs_demandees_par_numero():
    """La liste publiee des PRs demandees est triee, l'ordre de la demande
    ne l'est pas."""
    payload = _payload(requested=[9, 4, 7])
    assert payload["requested"] == [4, 7, 9]


def test_le_payload_compte_les_prs_classees_et_demandees():
    """Les compteurs du bloc de cout distinguent demande et classe."""
    payload = _payload(requested=[1, 2, 3], entries=[_entree(1, "READY")])
    assert payload["run"]["prs_requested"] == 3
    assert payload["run"]["prs_classified"] == 1


def test_le_budget_epuise_est_signale_dans_le_bloc_run():
    """Le budget epuise se lit dans le bloc de cout."""
    payload = _payload(unknown=[{"pr": 1, "error": apq.BUDGET_EXHAUSTED_MARKER}])
    assert payload["run"]["budget_exhausted"] is True


def test_une_erreur_ordinaire_ne_signale_pas_le_budget_epuise():
    """Une PR illisible n'est pas un budget epuise."""
    payload = _payload(unknown=[{"pr": 1, "error": "gh api exploded"}])
    assert payload["run"]["budget_exhausted"] is False


def test_le_payload_tri_la_file_par_age():
    """Le payload publie une file triee, meme si les entrees ne le sont pas."""
    payload = _payload(entries=[
        _entree(2, "READY", created_at="2026-10-02T00:00:00Z"),
        _entree(1, "READY", created_at="2026-10-01T00:00:00Z"),
    ])
    assert [e["pr"] for e in payload["queue"]] == [1, 2]


def test_le_payload_nomme_les_trous_par_numero():
    """Les trous du payload sont nommes dans un ordre stable."""
    payload = _payload(unknown=[
        {"pr": 9, "error": "b"},
        {"pr": 2, "error": "a"},
    ])
    assert [t["pr"] for t in payload["unknown"]] == [2, 9]


def test_le_payload_ne_tient_pas_le_verdict_du_module():
    """Le module ne decide pas : il rend ce que l'organe a classe."""
    entree = _entree(1, "REVIEW_READY", reject_cause="une raison lisible")
    payload = _payload(entries=[entree])
    assert payload["queue"][0]["verdict"] == "REVIEW_READY"
    assert payload["queue"][0]["reject_cause"] == "une raison lisible"
    assert payload["metrics"]["consume"]["success"] == 0


def test_le_payload_est_publie_au_meme_octet():
    """Deux payloads equivalents donnent le meme texte JSON."""
    entrees = [_entree(1, "READY", created_at="2026-10-01T00:00:00Z")]
    premier = json.dumps(
        _payload(entries=entrees), ensure_ascii=False, indent=2
    )
    second = json.dumps(
        _payload(entries=list(entrees)), ensure_ascii=False, indent=2
    )
    assert premier == second


# ---------------------------------------------------------------------------
# La politique de relecture.
# ---------------------------------------------------------------------------


def test_une_panne_de_reseau_est_transitoire():
    """Ce qui est MOTIF D'ENVIRONNEMENT se relit."""
    assert apq.is_transient_read_error(RuntimeError("could not resolve host"))
    assert apq.is_transient_read_error(RuntimeError("HTTP 503 Server Error"))


def test_une_erreur_de_schema_n_est_pas_transitoire():
    """Une PR introuvable ne se relit pas : elle echoue aussitot."""
    assert not apq.is_transient_read_error(
        RuntimeError("Could not resolve to a PullRequest with the number")
    )


def test_le_recul_ne_croit_pas_au_dela_du_dernier():
    """Le recul est borne : une panne de quota ne se franchit pas en
    quelques secondes."""
    assert apq.read_backoff(0) == apq.TRANSIENT_READ_BACKOFF[0]
    assert apq.read_backoff(1) == apq.TRANSIENT_READ_BACKOFF[1]
    assert apq.read_backoff(9) == apq.TRANSIENT_READ_BACKOFF[-1]


def test_la_ligne_de_suivi_porte_les_trois_champs():
    """La forme de la ligne de suivi est fixee."""
    item = apq.progress_item(12, "READY", 1.25)
    assert item == {"pr": 12, "verdict": "READY", "elapsed_seconds": 1.25}
    assert list(item) == ["pr", "verdict", "elapsed_seconds"]


# ---------------------------------------------------------------------------
# La couture : l'organe rend ce que le module rend.
# ---------------------------------------------------------------------------


def test_l_organe_garde_les_constantes_de_relecture():
    """La politique de relecture a UNE definition : l'organe la relit."""
    assert mod.BUDGET_EXHAUSTED_MARKER == apq.BUDGET_EXHAUSTED_MARKER
    assert mod._TRANSIENT_READ_MARKERS == apq.TRANSIENT_READ_MARKERS
    assert mod._TRANSIENT_READ_ATTEMPTS == apq.TRANSIENT_READ_ATTEMPTS
    assert mod._TRANSIENT_READ_BACKOFF == apq.TRANSIENT_READ_BACKOFF


def test_l_organe_lit_les_horodatages_par_le_module():
    """La lecture d'un horodatage a UNE definition : l'organe la relit."""
    assert mod._parse_ts("2026-10-08T19:00:00Z") == apq.parse_ts(
        "2026-10-08T19:00:00Z"
    )


def test_l_organe_rend_le_payload_du_module(monkeypatch):
    """L'organe rend exactement ce que le module rend, pour les memes
    entrees.

    L'organe lit et classe ; le module trie, compte et publie. La couture
    est verifiee sur une file REELLE : les entrees classees par l'organe
    donnent, dans le module, le meme payload que celui publie par l'organe.
    """
    monkeypatch.setattr(mod, "default_stack_index", lambda: None)
    snapshot = _snapshot_avec_dossier(123)
    entry = mod.classify_snapshot(snapshot, now=NOW, probe=_clear_probe)
    attendu = apq.build_queue_payload(
        requested=[123],
        entries=[entry.to_json()],
        unknown=[],
        stale_after_minutes=1440,
        workers=1,
        time_budget_seconds=None,
        elapsed_seconds=0.0,
        api_calls={"rest": 0, "graphql": 0},
        ready_verdict=mod.VERDICT_READY,
    )
    obtenu = mod.build_queue(
        [123],
        now=NOW,
        probe=_clear_probe,
        loader=lambda pr: snapshot,
        workers=1,
    )
    # Le chrono du passage est une MESURE : elle sort de la comparaison.
    obtenu["run"]["elapsed_seconds"] = 0.0
    assert obtenu == attendu


def test_l_organe_publie_la_file_triee_par_age(monkeypatch):
    """L'organe garde le tri : la plus ancienne d'abord."""
    monkeypatch.setattr(mod, "default_stack_index", lambda: None)
    ancienne = _snapshot_avec_dossier(8)
    ancienne["createdAt"] = "2026-10-01T00:00:00Z"
    recente = _snapshot_avec_dossier(9)
    recente["createdAt"] = "2026-10-02T00:00:00Z"
    resultat = mod.build_queue(
        [9, 8],
        now=NOW,
        probe=_clear_probe,
        loader=lambda pr: ancienne if pr == 9 else recente,
        workers=1,
    )
    assert [e["pr"] for e in resultat["queue"]] == [8, 9]


def test_l_organe_nome_les_trous_par_numero():
    """L'organe garde le nommage des trous, dans un ordre stable."""
    def loader(pr):
        if pr == 3:
            raise RuntimeError("gh api exploded")
        return _snapshot_avec_dossier(pr)

    resultat = mod.build_queue(
        [7, 3, 5],
        now=NOW,
        probe=_clear_probe,
        loader=loader,
        workers=1,
    )
    assert [t["pr"] for t in resultat["unknown"]] == [3]


# ---------------------------------------------------------------------------
# La purete du module.
# ---------------------------------------------------------------------------


def _arbre_du_module():
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni disque, ni journal, ni sortie -- sur l'ARBRE
    SYNTAXTIQUE."""
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "os", "sys",
        "shutil", "pathlib", "logging", "io", "tempfile", "threading",
        "concurrent",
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
    """Le module ne LIT pas l'heure : il ne fait que trier des
    horodatages donnes."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in {
                "now", "today", "utcnow", "monotonic", "perf_counter", "time",
            }, f"le module de decision ne lit pas l'horloge ({nom}())"


def test_le_module_ne_depend_pas_de_l_organe():
    """Le module ne se relit pas lui-meme : la fleche est a sens unique."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_adjoint_prevalidation" not in alias.name, (
                    "le module de decision ne doit pas importer l'organe"
                )
        elif isinstance(noeud, ast.ImportFrom):
            assert "check_adjoint_prevalidation" not in (noeud.module or ""), (
                "le module de decision ne doit pas importer l'organe"
            )


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
