#!/usr/bin/env python3
"""La DÉCISION de la santé de la file GitHub, testée en pur (#26364, T7).

`scripts/ci/gh_queue_health_decision.py` porte la DÉCISION de la santé de
la file GitHub : ce qui se DÉCIDE, et rien de ce qui se MESURE. Ce sont
des fonctions PURES -- ni reseau, ni disque, ni horloge, ni journal --
dont voici les témoins.

Les fixtures sont ENREGISTREES : les runs sont des dicts écrits à la main,
et le jour courant est un paramètre INJECTÉ (le module ne lit pas
l'horloge).

Ce que ces tests prouvent :
  * le CLASSEMENT d'un run en file : chaque classe de fantôme mesurée
    (pre-cutoff, pr-closed, scheduled-orphan, stale-runs-on, no-job,
    phantom-non-annulable), leurs BORDS (le cutoff exact, l'âge exact du
    scheduled-orphan) et leurs PRÉCÉDENCES ;
  * le PLAN de mesure : la borne brute suffit-elle, ou faut-il payer la
    mesure vivante ;
  * la SÉLECTION des candidats `no-job` et le rendu des sondes ;
  * le RAPPORT de profondeur VIVANTE (population MOINS ses fantômes) et la
    DÉCISION de saturation (borne ou mesurée) ;
  * le module ne parle à PERSONNE : ni réseau, ni disque, ni horloge, ni
    journal -- vérifie sur son ARBRE SYNTAXIQUE, avec un TÉMOIN NÉGATIF
    qui prouve que le détecteur mord ;
  * l'organe garde les EFFETS et EXPOSE toujours les quatre noms extraits.

Run: python -m pytest scripts/tests/test_gh_queue_health_decision.py
"""
from __future__ import annotations

import ast
import datetime as dt
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
MODULE_PATH = REPO_ROOT / "scripts" / "ci" / "gh_queue_health_decision.py"
ORGANE_PATH = REPO_ROOT / "scripts" / "ci" / "gh_queue_health.py"
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import gh_queue_health as organe  # noqa: E402
import gh_queue_health_decision as dec  # noqa: E402

# Le jour courant est INJECTE : une date fixe, pour que le verdict ne
# depende pas de l'horloge du poste.
CUTOFF = dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc)
CUTOFF_DATE = "2026-08-20"
NOW = dt.datetime(2026, 11, 15, 12, 0, tzinfo=dt.timezone.utc)
HEURES_7_JOURS = 7 * 24.0


def _run(run_id: int, created: str, event: str = "pull_request",
         branch: str = "feature/x", **extra) -> dict:
    """Un run en file, écrit à la main."""
    out = {"id": run_id, "name": f"run-{run_id}", "created_at": created,
           "html_url": f"https://github.com/jsboige/CoursIA/actions/runs/{run_id}",
           "event": event, "head_branch": branch,
           "path": ".github/workflows/pr-gate.yml"}
    out.update(extra)
    return out


# --- 1. le CLASSEMENT -------------------------------------------------------

def test_le_classement_range_un_run_pre_cutoff_en_fantome() -> None:
    """Un run créé AVANT le cutoff est un fantôme `pre-cutoff`."""
    out = dec.classify_runs([_run(1, "2026-08-19T03:03:00Z")], CUTOFF)
    assert [g["reason"] for g in out["ghosts"]] == ["pre-cutoff"]
    assert out["live"] == []
    assert out["parse_failures"] == []

def test_le_classement_laisse_vivant_un_run_posterieur_au_cutoff() -> None:
    """Un run créé après le cutoff reste vivant -- c'est le fond de file."""
    out = dec.classify_runs([_run(2, "2026-08-25T12:00:00Z")], CUTOFF)
    assert out["ghosts"] == []
    assert [r["id"] for r in out["live"]] == [2]

def test_le_cutoff_exact_est_vivant_pour_le_seau_vivant() -> None:
    """Bord : un run créé EXACTEMENT au cutoff est vivant.

    Le cutoff est exclusif pour le seau des fantômes et inclusif pour le
    seau des vivants : une contamination du plancher par un run d'une
    unité n'est pas un fantôme.
    """
    out = dec.classify_runs([_run(3, "2026-08-20T00:00:00Z")], CUTOFF)
    assert out["ghosts"] == []
    assert len(out["live"]) == 1

def test_un_created_at_absent_est_une_panne_de_parse() -> None:
    """Un run sans `created_at` n'est ni fantôme ni vivant : panne."""
    out = dec.classify_runs([{"id": 4, "name": "sans-date"}], CUTOFF)
    assert out["ghosts"] == [] and out["live"] == []
    assert out["parse_failures"] == [{"id": 4, "reason": "missing created_at"}]

def test_un_created_at_illisible_est_une_panne_de_parse() -> None:
    """Un horodatage illisible est une panne, jamais un fantôme."""
    out = dec.classify_runs([_run(5, "pas-un-horodatage")], CUTOFF)
    assert out["live"] == []
    assert len(out["parse_failures"]) == 1
    assert "bad created_at" in out["parse_failures"][0]["reason"]

def test_une_pr_fermee_range_le_run_en_fantome_pr_closed() -> None:
    """Une PR fermée ne peut jamais être admise : le fantôme est permanent.

    La classe ne dépend pas de l'âge : c'est l'état de la PR qui tranche.
    """
    runs = [_run(6, "2026-11-01T10:00:00Z", branch="feature/closee")]
    out = dec.classify_runs(runs, CUTOFF, {"feature/closee": "closed"})
    assert [g["reason"] for g in out["ghosts"]] == ["pr-closed"]

def test_une_pr_ouverte_laisse_le_run_vivant() -> None:
    """Une PR ouverte n'est pas un fantôme : le run attend un runner."""
    runs = [_run(7, "2026-11-01T10:00:00Z", branch="feature/ouverte")]
    out = dec.classify_runs(runs, CUTOFF, {"feature/ouverte": "open"})
    assert out["ghosts"] == []
    assert len(out["live"]) == 1

def test_un_run_sans_pr_connue_ne_devient_pas_pr_closed() -> None:
    """Une branche inconnue n'est PAS une PR fermée : la classe exige un
    état mesuré, jamais une absence d'état.
    """
    runs = [_run(8, "2026-11-01T10:00:00Z", branch="feature/inconnue")]
    out = dec.classify_runs(runs, CUTOFF, {"feature/autre": "closed"})
    assert out["ghosts"] == []
    assert len(out["live"]) == 1

def test_un_run_schedule_ancien_est_un_scheduled_orphan() -> None:
    """Un événement sans PR, bloqué depuis plus de 7 jours, est expliqué."""
    runs = [_run(9, "2026-11-01T00:00:00Z", event="schedule", branch="")]
    out = dec.classify_runs(runs, CUTOFF, now=NOW)
    assert [g["reason"] for g in out["ghosts"]] == ["scheduled-orphan"]

def test_un_run_schedule_recent_reste_vivant() -> None:
    """Sous le seuil de 7 jours, ce n'est pas un fantôme : c'est du retard."""
    runs = [_run(10, "2026-11-14T00:00:00Z", event="workflow_run", branch="")]
    out = dec.classify_runs(runs, CUTOFF, now=NOW)
    assert out["ghosts"] == []
    assert len(out["live"]) == 1

def test_le_bord_de_l_age_du_scheduled_orphan_est_vivant() -> None:
    """Bord : l'âge EXACT de 7 jours n'est pas encore un fantôme.

    La règle est stricte (plus de 7 jours), comme le cutoff du fantôme.
    """
    cree = NOW - dt.timedelta(hours=HEURES_7_JOURS)
    runs = [_run(11, cree.isoformat().replace("+00:00", "Z"), event="schedule",
                   branch="")]
    out = dec.classify_runs(runs, CUTOFF, now=NOW)
    assert out["ghosts"] == []
    assert len(out["live"]) == 1

def test_sans_now_le_scheduled_orphan_ne_s_attribue_pas() -> None:
    """Sans `now` injecté, la règle de l'âge n'est pas applicable : le run
    reste vivant (un rejeu de forme brute ne décide pas sur l'age).
    """
    runs = [_run(12, "2026-09-01T00:00:00Z", event="schedule", branch="")]
    out = dec.classify_runs(runs, CUTOFF)
    assert out["ghosts"] == []
    assert len(out["live"]) == 1

def test_un_run_stale_runs_on_est_un_fantome() -> None:
    """Un run qui attend un pool de runners disparu est un fantôme."""
    runs = [_run(13, "2026-11-01T00:00:00Z")]
    out = dec.classify_runs(runs, CUTOFF, stale_runs_on={13})
    assert [g["reason"] for g in out["ghosts"]] == ["stale-runs-on"]

def test_un_run_phantom_non_annulable_est_un_fantome_prouve() -> None:
    """La preuve par l'API (409 sur cancel ET force-cancel) prime : le run
    porte le nom exact de la classe.
    """
    runs = [_run(14, "2026-11-01T00:00:00Z")]
    out = dec.classify_runs(runs, CUTOFF, phantom_non_annulable={14})
    assert [g["reason"] for g in out["ghosts"]] == [dec.PHANTOM_REASON]

def test_un_run_no_job_est_un_fantome() -> None:
    """Un run sans job ne porte aucun check-run : il ne gate rien."""
    runs = [_run(15, "2026-11-01T00:00:00Z")]
    out = dec.classify_runs(runs, CUTOFF, no_job={15})
    assert [g["reason"] for g in out["ghosts"]] == ["no-job"]

def test_la_preuve_phantom_prime_sur_la_detection_no_job() -> None:
    """Précédence : la preuve par l'API est plus forte que la structure."""
    runs = [_run(16, "2026-11-01T00:00:00Z")]
    out = dec.classify_runs(runs, CUTOFF, no_job={16}, phantom_non_annulable={16})
    assert [g["reason"] for g in out["ghosts"]] == [dec.PHANTOM_REASON]

def test_le_pre_cutoff_prime_sur_toutes_les_autres_classes() -> None:
    """Précédence : le plancher du 19/08 ne se discussionne pas."""
    runs = [_run(17, "2026-08-19T03:03:00Z", branch="feature/x")]
    out = dec.classify_runs(runs, CUTOFF, {"feature/x": "closed"}, now=NOW,
                             stale_runs_on={17}, no_job={17},
                             phantom_non_annulable={17})
    assert [g["reason"] for g in out["ghosts"]] == ["pre-cutoff"]

def test_le_pr_closed_prime_sur_le_no_job() -> None:
    """Précédence : une PR fermée l'emporte sur la classe structurelle."""
    runs = [_run(18, "2026-11-01T00:00:00Z", branch="feature/x")]
    out = dec.classify_runs(runs, CUTOFF, {"feature/x": "closed"}, no_job={18})
    assert [g["reason"] for g in out["ghosts"]] == ["pr-closed"]

def test_un_raison_rejoue_prime_sur_tout_le_reste() -> None:
    """Un rejeu porte sa classe d'origine sous `_ghost_reason` : elle est
    autoritaire, sinon un fantôme pr-closed replayerait en vivant.
    """
    runs = [_run(19, "2026-11-01T00:00:00Z", _ghost_reason="pr-closed")]
    out = dec.classify_runs(runs, CUTOFF)
    assert [g["reason"] for g in out["ghosts"]] == ["pr-closed"]

def test_le_classement_accepte_des_entrees_vides() -> None:
    """Une population vide donne trois seaux vides : aucune exception."""
    out = dec.classify_runs([], CUTOFF)
    assert out == {"ghosts": [], "live": [], "parse_failures": []}

def test_le_classement_accepte_des_options_a_none() -> None:
    """Toutes les options à None : les ensembles vides, jamais une panne."""
    out = dec.classify_runs([_run(20, "2026-11-01T00:00:00Z")], CUTOFF,
                            pr_states=None, now=None, stale_runs_on=None,
                            no_job=None, phantom_non_annulable=None)
    assert out["ghosts"] == []
    assert len(out["live"]) == 1

def test_l_entree_du_classement_porte_les_champs_attendus() -> None:
    """L'entrée porte de quoi rejouer un verdict : id, nom, date, url,
    événement, branche et chemin.
    """
    out = dec.classify_runs([_run(21, "2026-08-19T03:03:00Z")], CUTOFF)
    entree = out["ghosts"][0]
    assert entree["id"] == 21
    assert entree["created_at"] == "2026-08-19T03:03:00Z"
    assert entree["event"] == "pull_request"
    assert entree["head_branch"] == "feature/x"
    assert entree["path"] == ".github/workflows/pr-gate.yml"
    assert entree["reason"] == "pre-cutoff"


# --- 2. le PLAN de mesure ---------------------------------------------------

def test_un_brut_illisible_ne_prouve_rien_la_mesure_est_payee() -> None:
    """Pas de borne sans nombre : la mesure vivante a lieu."""
    assert dec.depth_measurement_plan(None, 800) == "measure"

def test_un_brut_sous_le_seuil_prouve_la_non_saturation() -> None:
    """Le brut MAJORE la profondeur vivante : sous le seuil, c'est borné."""
    assert dec.depth_measurement_plan(326, 800) == "bound"
    assert dec.depth_measurement_plan(799, 800) == "bound"

def test_un_brut_au_seuil_doit_etre_mesure() -> None:
    """Bord : au seuil exact, la vivante peut encore passer sous."""
    assert dec.depth_measurement_plan(800, 800) == "measure"
    assert dec.depth_measurement_plan(801, 800) == "measure"


# --- 3. les CANDIDATS no-job et le rendu des sondes -------------------------

def test_un_run_comment_eligible_et_age_est_un_candidat() -> None:
    """Événement éligible ET âge supérieur au seuil : le run est sondé."""
    runs = [_run(30, "2026-11-11T10:00:00Z", event="issue_comment", branch="")]
    assert dec.no_job_candidates(runs, events=frozenset({"issue_comment"}),
                                 min_age_hours=24.0, now=NOW) == [30]

def test_un_run_push_n_est_jamais_un_candidat() -> None:
    """Un run `push` porte une tête de SHA : l'admettre créerait un vrai
    check-run, et l'annuler pourrait supprimer une porte attendue.
    """
    runs = [_run(31, "2026-11-11T10:00:00Z", event="push", branch="")]
    assert dec.no_job_candidates(runs, events=frozenset({"issue_comment"}),
                                 min_age_hours=24.0, now=NOW) == []

def test_un_run_frais_n_est_pas_un_candidat() -> None:
    """Sous le seuil d'age, c'est un simple arrière de file."""
    runs = [_run(32, "2026-11-15T06:00:00Z", event="issue_comment", branch="")]
    assert dec.no_job_candidates(runs, events=frozenset({"issue_comment"}),
                                 min_age_hours=24.0, now=NOW) == []

def test_le_bord_de_l_age_d_un_candidat() -> None:
    """Bord : exactement au seuil, le run n'est PAS sondé (inégalité stricte)."""
    cree = NOW - dt.timedelta(hours=24.0)
    runs = [_run(33, cree.isoformat().replace("+00:00", "Z"),
                   event="issue_comment", branch="")]
    assert dec.no_job_candidates(runs, events=frozenset({"issue_comment"}),
                                 min_age_hours=24.0, now=NOW) == []

def test_un_created_at_illisible_n_est_pas_un_candidat() -> None:
    """La classe exige une preuve : un run illisible n'est jamais sondé."""
    runs = [_run(34, "pas-un-horodatage", event="issue_comment", branch="")]
    assert dec.no_job_candidates(runs, events=frozenset({"issue_comment"}),
                                 min_age_hours=24.0, now=NOW) == []

def test_un_id_non_entier_n_est_pas_un_candidat() -> None:
    """Sans identifiant entier, le run ne peut pas être sondé."""
    runs = [{"id": "35", "event": "issue_comment",
             "created_at": "2026-11-11T10:00:00Z"}]
    assert dec.no_job_candidates(runs, events=frozenset({"issue_comment"}),
                                 min_age_hours=24.0, now=NOW) == []

def test_la_liste_des_candidats_est_vide_sans_run() -> None:
    """Pas de run, pas de sonde : le coût de la mesure reste nul."""
    assert dec.no_job_candidates([], events=frozenset({"issue_comment"}),
                                 min_age_hours=24.0, now=NOW) == []

def test_l_ordre_des_candidats_est_preserve() -> None:
    """Les candidats sont sondés dans l'ordre de la population."""
    runs = [_run(40 + i, "2026-11-11T10:00:00Z", event="issue_comment",
                   branch="") for i in range(5)]
    assert dec.no_job_candidates(runs, events=frozenset({"issue_comment"}),
                                 min_age_hours=24.0, now=NOW) == [40, 41, 42, 43, 44]

def test_le_rendu_des_sondes_compte_preuves_et_inconnues() -> None:
    """Les ids prouvent, les sondes inconnues sont comptees a part."""
    rendu = dec.no_job_report({7}, 3, 2)
    assert rendu["ids"] == {7}
    assert rendu["checked"] == 3
    assert rendu["probed"] == 3
    assert rendu["unknown"] == 2

def test_le_rendu_des_sondes_ne_confond_pas_preuve_et_absence() -> None:
    """Zéro preuve : la classe est vide, et `unknown` porte le reste."""
    rendu = dec.no_job_report(set(), 2, 2)
    assert rendu["ids"] == set()
    assert rendu["unknown"] == 2


# --- 4. les branches dont l'état de PR doit être demandé --------------------

def test_une_branche_de_pr_posterieure_au_cutoff_est_demandee() -> None:
    """Un run `pull_request` postérieur au cutoff : sa PR doit être lue."""
    runs = [_run(50, "2026-11-01T00:00:00Z", branch="feature/a")]
    assert dec.pr_lookup_candidates(runs, CUTOFF_DATE) == ["feature/a"]

def test_une_branche_de_pr_anterieure_au_cutoff_n_est_pas_demandee() -> None:
    """Avant le cutoff, c'est un fantôme `pre-cutoff` : lecture inutile."""
    runs = [_run(51, "2026-08-01T00:00:00Z", branch="feature/ancienne")]
    assert dec.pr_lookup_candidates(runs, CUTOFF_DATE) == []

def test_un_run_non_pr_n_est_pas_un_candidat_de_lecture() -> None:
    """Seuls les runs `pull_request` portent une branche de PR à lire."""
    runs = [_run(52, "2026-11-01T00:00:00Z", event="push", branch="main")]
    assert dec.pr_lookup_candidates(runs, CUTOFF_DATE) == []

def test_une_branche_absente_ne_demande_rien() -> None:
    """Un run sans branche ne demande rien : `None` est retiré."""
    runs = [{"id": 53, "event": "pull_request",
             "created_at": "2026-11-01T00:00:00Z"}]
    assert dec.pr_lookup_candidates(runs, CUTOFF_DATE) == []

def test_les_branches_demandees_sont_triees_et_dedupliquees() -> None:
    """Deux runs de la même branche : une seule lecture, dans l'ordre."""
    runs = [_run(54, "2026-11-01T00:00:00Z", branch="feature/b"),
             _run(55, "2026-11-01T00:00:00Z", branch="feature/a"),
             _run(56, "2026-11-01T00:00:00Z", branch="feature/b")]
    assert dec.pr_lookup_candidates(runs, CUTOFF_DATE) == ["feature/a", "feature/b"]


# --- 5. le RAPPORT de profondeur VIVANTE -------------------------------------


def _population(runs: list[dict], total: int | None = None) -> dict:
    """Une population mesurée, telle que l'organe la rend."""
    return {"runs": runs, "total_count": len(runs) if total is None else total,
            "pages": 1, "duplicate_ids": 0}


def _detection(ids: set[int] | None = None, checked: int = 0,
               unknown: int = 0) -> dict:
    """Un résultat de sondes, tel que l'organe le rend."""
    return {"ids": ids or set(), "checked": checked, "probed": checked,
            "unknown": unknown}

def test_le_rapport_de_vivant_compte_la_population_moins_ses_fantomes() -> None:
    """La profondeur VIVANTE est la population MOINS chaque classe mesurée."""
    runs = [_run(60, "2026-11-01T00:00:00Z", event="push", branch=""),
             _run(61, "2026-11-01T00:00:00Z", event="push", branch=""),
             _run(62, "2026-08-01T00:00:00Z", event="push", branch="")]
    rapport = dec.live_depth_payload(
        population=_population(runs), pr_states={},
        detection=_detection(), cutoff=CUTOFF, cutoff_date=CUTOFF_DATE,
        now=NOW)
    assert rapport["live_depth"] == 2
    assert rapport["population"] == 3
    assert rapport["ghosts"] == 1
    assert rapport["ghosts_by_class"] == {"pre-cutoff": 1}
    assert rapport["parse_failures"] == 0

def test_le_rapport_de_vivant_publie_le_brut_a_cote() -> None:
    """La population brute est publiée : l'écart entre les deux EST le
    remplissage, et un lecteur qui veut le brut le trouve.
    """
    runs = [_run(63, "2026-11-01T00:00:00Z", event="push", branch="")]
    rapport = dec.live_depth_payload(
        population=_population(runs, total=326), pr_states={},
        detection=_detection(), cutoff=CUTOFF, cutoff_date=CUTOFF_DATE,
        now=NOW)
    assert rapport["total_count"] == 326
    assert rapport["population"] == 1
    assert rapport["pages"] == 1
    assert rapport["duplicate_ids"] == 0

def test_le_rapport_de_vivant_compte_a_part_les_pannes_de_parse() -> None:
    """Une population incomplète est signalée, jamais publiée comme une
    profondeur : l'appelant refuse alors de publier (code de sortie 2).
    """
    runs = [_run(64, "2026-11-01T00:00:00Z", event="push", branch=""),
             {"id": 65, "event": "push"}]
    rapport = dec.live_depth_payload(
        population=_population(runs), pr_states={},
        detection=_detection(), cutoff=CUTOFF, cutoff_date=CUTOFF_DATE,
        now=NOW)
    assert rapport["parse_failures"] == 1
    assert rapport["live_depth"] == 1

def test_le_rapport_de_vivant_reporte_les_sondes_no_job() -> None:
    """Le rapport porte le COÛT de la détection : sondes et inconnues."""
    runs = [_run(66, "2026-11-01T00:00:00Z", event="issue_comment", branch="")]
    rapport = dec.live_depth_payload(
        population=_population(runs), pr_states={},
        detection=_detection(ids={66}, checked=1, unknown=2),
        cutoff=CUTOFF, cutoff_date=CUTOFF_DATE, now=NOW)
    assert rapport["no_job_checked"] == 1
    assert rapport["no_job_unknown"] == 2
    assert rapport["ghosts_by_class"] == {"no-job": 1}

def test_le_rapport_de_vivant_porte_la_date_de_coupe_et_la_mesure() -> None:
    """Le rapport est datable : la coupe appliquée et l'instant mesuré."""
    rapport = dec.live_depth_payload(
        population=_population([]), pr_states={},
        detection=_detection(), cutoff=CUTOFF, cutoff_date=CUTOFF_DATE,
        now=NOW)
    assert rapport["cutoff"] == CUTOFF_DATE
    assert rapport["measured_at"] == NOW.isoformat()
    assert rapport["live_depth"] == 0

def test_le_decompte_par_classe_nomme_les_fantomes_sans_raison() -> None:
    """Un fantôme sans raison est compte comme `unknown`, jamais perdu."""
    assert dec.ghosts_by_class([{"reason": "pr-closed"}, {"reason": "pr-closed"},
                                 {"reason": ""}]) == {"pr-closed": 2,
                                                        "unknown": 1}


# --- 6. la DÉCISION de saturation -------------------------------------------

def test_le_rapport_de_la_borne_publie_le_brut_comme_majorant() -> None:
    """Le brut est publié comme MAJORANT, jamais comme la profondeur."""
    rapport = dec.bound_report(raw_count=326, saturation_threshold=800,
                               cutoff_date=CUTOFF_DATE,
                               measured_at=NOW.isoformat(), api_calls=1,
                               raw_probe_error=None)
    assert rapport["depth_kind"] == "raw-upper-bound"
    assert rapport["depth"] == 326
    assert rapport["live_depth"] is None
    assert rapport["saturated"] is False
    assert "majoration" in rapport["saturation_excluded_by"]
    assert rapport["api_calls"] == 1

def test_le_rapport_de_la_borne_ne_publie_aucune_classe_de_fantome() -> None:
    """Une borne ne mesure aucune classe : elle ne publie que la borne."""
    rapport = dec.bound_report(raw_count=326, saturation_threshold=800,
                               cutoff_date=CUTOFF_DATE,
                               measured_at=NOW.isoformat(), api_calls=1,
                               raw_probe_error=None)
    assert rapport["ghosts"] is None
    assert rapport["ghosts_by_class"] == {}
    assert rapport["population"] is None
    assert rapport["no_job_checked"] == 0

def test_la_saturation_est_verifiee_sur_la_profondeur_vivante() -> None:
    """La question posée au seuil se répond sur la profondeur VIVANTE."""
    rapport = dec.with_saturation({"live_depth": 42}, saturation_threshold=40,
                                   api_calls=114, raw_probe_error=None)
    assert rapport["saturated"] is True
    assert rapport["depth"] == 42
    assert rapport["depth_kind"] == "live"

def test_sans_seuil_la_saturation_n_est_pas_posee() -> None:
    """Sans seuil demandé, la question n'est pas posée."""
    rapport = dec.with_saturation({"live_depth": 42}, saturation_threshold=None,
                                   api_calls=114, raw_probe_error=None)
    assert rapport["saturated"] is False
    assert rapport["saturation_threshold"] is None
    assert rapport["saturation_excluded_by"] is None

def test_le_rapport_complete_porte_sa_propre_copie() -> None:
    """Le rapport de saturation ne MODIFIE pas le rapport mesuré : il en
    renvoie une copie complétée -- le mesureur garde son rapport intact.
    """
    mesure = {"live_depth": 42, "population": 326, "measured_at": "x"}
    rapport = dec.with_saturation(mesure, saturation_threshold=800,
                                   api_calls=114, raw_probe_error=None)
    assert "depth" not in mesure
    assert rapport["population"] == 326
    assert rapport["api_calls"] == 114


# --- 7. le module ne parle à PERSONNE (pureté, vérifiée sur son ARBRE) -------

MODULES_INTERDITS = {
    # reseau
    "socket", "urllib", "requests", "http", "httpx", "ftplib", "smtplib",
    # disque
    "os", "shutil", "pathlib", "tempfile", "glob", "io",
    # processus
    "subprocess", "multiprocessing",
    # horloge
    "time", "calendar",
    # journal
    "logging", "sys",
}

ATTRIBUTS_HORLOGE = {
    "today", "now", "utcnow", "fromtimestamp", "utcfromtimestamp",
    "time", "monotonic", "perf_counter", "monotonic_ns",
    "perf_counter_ns", "gmtime", "localtime",
}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "quit", "eval", "exec",
    "compile", "breakpoint", "__import__",
}


def _arbre(source: str) -> ast.AST:
    """L'arbre syntaxique d'un source -- la lecture, pas le texte."""
    return ast.parse(source)


def _violations(arbre: ast.AST) -> list[str]:
    """Les impuretés d'un module, lues sur son ARBRE SYNTAXIQUE.

    La lecture se fait sur l'arbre, pas sur le texte : la docstring du
    module parle de `gh api` et de `time.sleep` pour dire ce que le
    module ne fait PAS, et un tri par motif les confondrait avec des
    appels réels.
    """
    out: list[str] = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in MODULES_INTERDITS:
                    out.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine in MODULES_INTERDITS:
                out.append(f"from {noeud.module} import ...")
        elif isinstance(noeud, ast.Attribute):
            if noeud.attr in ATTRIBUTS_HORLOGE:
                out.append(f"lecture d'horloge .{noeud.attr}")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                out.append(f"appel {nom}()")
        elif isinstance(noeud, ast.Name) and noeud.id in ("SystemExit", "exit"):
            out.append(f"code de sortie {noeud.id}")
    return out


def _arbre_du_module() -> ast.AST:
    """L'arbre syntaxique du module de décision."""
    return _arbre(MODULE_PATH.read_text(encoding="utf-8"))

def test_le_module_ne_parle_a_ni_reseau_ni_disque_ni_horloge_ni_journal() -> None:
    """Un module de décision pur n'ouvre aucun fichier, ne lance aucun
    processus et ne consulte aucune horloge : c'est ce qui permet de le
    tester hors ligne, sur des fixtures enregistrees.
    """
    assert _violations(_arbre_du_module()) == []

def test_le_module_ne_depend_pas_de_l_organe() -> None:
    """Le module ne doit JAMAIS importer l'organe : l'organe l'importe,
    jamais l'inverse -- sinon la dépendance serait circulaire.
    """
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert not alias.name.startswith("gh_queue_health"), (
                    f"le module de décision importe {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            assert not (noeud.module or "").startswith("gh_queue_health"), (
                f"le module de décision importe depuis {noeud.module}")

def test_le_module_ne_rend_aucun_code_de_sortie() -> None:
    """Un organe propose, il ne fait pas autorité : le module ne rend AUCUN
    code de sortie -- il rend des reponses, l'organe rend les codes.
    """
    violations = [v for v in _violations(_arbre_du_module())
                  if "SystemExit" in v or "exit" in v]
    assert violations == []


TEMOIN_IMPUR = '''
import subprocess
import time


def lire(path):
    with open(path, encoding="utf-8") as handle:
        return handle.read()


def maintenant():
    return time.time()


def sortir(code):
    print("fini")
    raise SystemExit(code)


def shell(cmd):
    return subprocess.run(cmd, capture_output=True).stdout
'''

def test_le_temoin_negatif_mord_sur_un_module_impur() -> None:
    """TÉMOIN NÉGATIF : le détecteur d'impureté doit MORDRE.

    Sans ce témoin, un détecteur qui ne détecte rien passerait tous les
    tests de pureté : le contrôle ne prouverait rien. Le témoin est
    volontairement IMPUR (disque, horloge, processus, journal, code de
    sortie) et chaque violation doit être vue.
    """
    violations = _violations(_arbre(TEMOIN_IMPUR))
    assert any("subprocess" in v for v in violations), violations
    assert any("time" in v for v in violations), violations
    assert any("open" in v for v in violations), violations
    assert any("print" in v for v in violations), violations
    assert any("SystemExit" in v for v in violations), violations

def test_le_temoin_negatif_ne_mord_pas_sur_un_module_pur() -> None:
    """Le témoin borne l'autre sens aussi : un module pur ne déclenche
    RIEN -- le détecteur ne signale pas des impuretés là où il n'y en a pas.
    """
    violations = _violations(_arbre("def double(x):\n    return x * 2\n"))
    assert violations == []


# --- 8. l'organe garde les EFFETS et EXPOSE les noms extraits ---------------

def test_l_organe_expose_toujours_les_quatre_fonctions_extraites() -> None:
    """Le comportement observable ne change pas : les quatre noms restent
    accessibles depuis l'espace de noms de l'organe.
    """
    for nom in ("classify_runs", "measure_queue_depth", "live_depth_report",
                 "detect_no_job_runs"):
        assert callable(getattr(organe, nom)), nom

def test_l_organe_reexporte_la_regle_de_classement() -> None:
    """Les grandeurs qui suivent la règle de décision restent visibles depuis
    l'organe : son espace de noms ne change pas.
    """
    assert organe.PHANTOM_REASON == dec.PHANTOM_REASON
    assert organe.SCHEDULED_ORPHAN_EVENTS == dec.SCHEDULED_ORPHAN_EVENTS
    assert organe.SCHEDULED_ORPHAN_HOURS == dec.SCHEDULED_ORPHAN_HOURS
    assert organe.depth_measurement_plan is dec.depth_measurement_plan
    assert organe.classify_runs is dec.classify_runs

def test_l_organe_ne_conserve_aucune_copie_en_ligne_des_fonctions_extraites() -> None:
    """L'organe ne garde plus de copie EN LIGNE du classement : une seule
    implementation existe, celle du module -- deux copies divergeraient.
    """
    arbre = _arbre(ORGANE_PATH.read_text(encoding="utf-8"))
    definitions = [noeud.name for noeud in arbre.body
                   if isinstance(noeud, ast.FunctionDef)]
    assert "classify_runs" not in definitions
    assert "depth_measurement_plan" not in definitions
    assert organe.classify_runs is dec.classify_runs
    assert organe.depth_measurement_plan is dec.depth_measurement_plan

def test_l_organe_delegue_la_borne_de_saturation_au_module(monkeypatch) -> None:
    """La borne n'est plus CONSTRUITE par l'organe : elle est demandée au
    module, qui décide.
    """
    appele: dict = {}

    def _faux(*, raw_count, saturation_threshold, cutoff_date, measured_at,
              api_calls, raw_probe_error):
        appele.update({"raw_count": raw_count, "seuil": saturation_threshold})
        return {"depth_kind": "raw-upper-bound", "temoin": True}

    monkeypatch.setattr(dec, "bound_report", _faux)
    monkeypatch.setattr(
        organe, "_gh_api_json",
        lambda endpoint, **kwargs: {"total_count": 326, "workflow_runs": []})
    rapport = organe.measure_queue_depth(
        repo="jsboige/CoursIA", cutoff=CUTOFF, cutoff_date=CUTOFF_DATE,
        now=NOW, no_job_events=frozenset({"issue_comment"}),
        no_job_min_age_hours=24.0, saturation_threshold=800)
    assert rapport == {"depth_kind": "raw-upper-bound", "temoin": True}
    assert appele["raw_count"] == 326
    assert appele["seuil"] == 800

def test_l_organe_delegue_le_rapport_de_profondeur_au_module(monkeypatch) -> None:
    """Le rapport de profondeur vivante est construit par le module :
    l'organe mesure, le module décide.
    """
    appele: dict = {}

    def _faux(*, population, pr_states, detection, cutoff, cutoff_date, now):
        appele["population"] = population
        appele["detection"] = detection
        return {"live_depth": 7, "temoin": True}

    monkeypatch.setattr(dec, "live_depth_payload", _faux)
    monkeypatch.setattr(
        organe, "fetch_queued_population",
        lambda repo: {"runs": [_run(71, "2026-11-01T00:00:00Z")],
                      "total_count": 1, "pages": 1, "duplicate_ids": 0})
    monkeypatch.setattr(organe, "fetch_pr_states", lambda repo, branches: {})
    monkeypatch.setattr(
        organe, "detect_no_job_runs",
        lambda repo, runs, **kw: {"ids": set(), "checked": 0, "probed": 0,
                                  "unknown": 0})
    rapport = organe.live_depth_report(
        repo="jsboige/CoursIA", cutoff=CUTOFF, cutoff_date=CUTOFF_DATE,
        now=NOW, no_job_events=frozenset({"issue_comment"}),
        no_job_min_age_hours=24.0)
    assert rapport == {"live_depth": 7, "temoin": True}
    assert len(appele["population"]["runs"]) == 1

def test_l_organe_delegue_la_selection_des_candidats_au_module(monkeypatch) -> None:
    """Les candidats `no-job` sont choisis par le module ; l'organe ne
    fait que les sonder.
    """
    appele: dict = {}

    def _faux(runs, *, events, min_age_hours, now):
        appele["runs"] = runs
        return [42]

    monkeypatch.setattr(dec, "no_job_candidates", _faux)
    sondes: list[int] = []

    def _jobs(repo, run_id):
        sondes.append(run_id)
        return []

    monkeypatch.setattr(organe, "fetch_run_jobs", _jobs)
    out = organe.detect_no_job_runs(
        "jsboige/CoursIA", [_run(73, "2026-11-01T00:00:00Z")],
        events=frozenset({"issue_comment"}), min_age_hours=24.0, now=NOW)
    assert out["ids"] == {42}
    assert out["checked"] == 1
    assert sondes == [42]
    assert len(appele["runs"]) == 1


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
