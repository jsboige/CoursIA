"""Tests du tapis simple : deux dimensions d'ordre (derniere PR, puis creation)."""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import tapis_simple as ts

MAINTENANT = "2026-11-30T08:00:00Z"


def issue(n: int, cree: str, maj: str | None = None, titre: str = "", labels=()) -> dict:
    return {"number": n, "title": titre or f"issue {n}", "createdAt": cree,
            "updatedAt": maj or cree, "labels_noms": list(labels)}


def sans_pr(numeros):
    return {n: [] for n in numeros}


def prs(table: dict[int, list[str]]):
    def lire(numeros):
        return {n: list(table.get(n, [])) for n in numeros}
    return lire


def ordre(servis):
    return [g["numero"] for g in servis]


def test_sans_pr_la_plus_vieille_d_abord():
    issues = [issue(3, "2026-11-20T00:00:00Z"), issue(1, "2026-08-01T00:00:00Z"),
              issue(2, "2026-10-01T00:00:00Z")]
    servis, _, _, _ = ts.ordonner(issues, {}, sans_pr, n=3, maintenant=MAINTENANT)
    assert ordre(servis) == [1, 2, 3]
    assert {g["bande"] for g in servis} == {"sans-pr"}


def test_une_issue_sans_pr_passe_avant_toute_issue_qui_en_a_recu():
    # la plus vieille (1) a recu une PR il y a longtemps ; la recente (2) n'en a jamais recu
    issues = [issue(1, "2026-07-01T00:00:00Z"), issue(2, "2026-11-29T00:00:00Z")]
    servis, _, _, _ = ts.ordonner(issues, {}, prs({1: ["2026-08-01T00:00:00Z"]}), n=2,
                                  maintenant=MAINTENANT)
    assert ordre(servis) == [2, 1]
    assert [g["bande"] for g in servis] == ["sans-pr", "queue"]
    assert servis[1]["derniere_pr"] == "2026-08-01T00:00:00Z"


def test_la_pr_la_plus_ancienne_d_abord_puis_la_creation():
    issues = [issue(1, "2026-07-01T00:00:00Z"), issue(2, "2026-06-01T00:00:00Z"),
              issue(3, "2026-05-01T00:00:00Z")]
    table = {1: ["2026-09-01T00:00:00Z"], 2: ["2026-11-01T00:00:00Z"],
             3: ["2026-09-01T00:00:00Z"]}
    servis, _, _, _ = ts.ordonner(issues, {}, prs(table), n=3, maintenant=MAINTENANT)
    # 1 et 3 a egalite de derniere PR : la plus vieille creation (3) d'abord
    assert ordre(servis) == [3, 1, 2]


def test_seule_la_derniere_pr_compte():
    issues = [issue(1, "2026-07-01T00:00:00Z"), issue(2, "2026-07-02T00:00:00Z")]
    table = {1: ["2026-08-01T00:00:00Z", "2026-11-28T00:00:00Z"], 2: ["2026-10-01T00:00:00Z"]}
    servis, _, _, _ = ts.ordonner(issues, {}, prs(table), n=2, maintenant=MAINTENANT)
    assert ordre(servis) == [2, 1]


def test_un_claim_sans_pr_ne_fait_pas_reculer_l_issue():
    # l'ancienne regle renvoyait en queue une issue reclamee ; la nouvelle l'ignore :
    # seule une PR fait reculer. Le lecteur ne rend que des dates de PR.
    issues = [issue(1, "2026-08-01T00:00:00Z", maj="2026-11-29T00:00:00Z"),
              issue(2, "2026-09-01T00:00:00Z")]
    servis, _, _, _ = ts.ordonner(issues, {}, sans_pr, n=2, maintenant=MAINTENANT)
    assert ordre(servis) == [1, 2]


def test_le_cache_evite_de_relire_une_issue_qui_n_a_pas_bouge():
    issues = [issue(1, "2026-08-01T00:00:00Z", maj="2026-11-01T00:00:00Z")]
    cache = {1: {"lu_le": "2026-11-01T00:00:00Z", "lu_a": "2026-11-30T07:00:00Z",
                 "derniere_pr": None}}
    appels = []

    def lire(numeros):
        appels.append(list(numeros))
        return sans_pr(numeros)

    servis, _, lectures, _ = ts.ordonner(issues, cache, lire, n=1, maintenant=MAINTENANT)
    assert appels == [] and lectures == 0 and servis[0]["fil_lu"]


def test_une_lecture_de_plus_d_un_jour_se_relit():
    issues = [issue(1, "2026-08-01T00:00:00Z", maj="2026-11-01T00:00:00Z")]
    cache = {1: {"lu_le": "2026-11-01T00:00:00Z", "lu_a": "2026-11-28T07:00:00Z",
                 "derniere_pr": None}}
    servis, _, lectures, _ = ts.ordonner(issues, cache, prs({1: ["2026-11-29T00:00:00Z"]}),
                                         n=1, maintenant=MAINTENANT)
    assert lectures == 1 and servis[0]["derniere_pr"] == "2026-11-29T00:00:00Z"
    assert cache[1]["lu_a"] == MAINTENANT


def test_un_ancien_cache_sans_champ_pr_se_relit():
    issues = [issue(1, "2026-08-01T00:00:00Z")]
    cache = {1: {"lu_le": "2026-08-01T00:00:00Z", "lu_a": MAINTENANT, "dernier_grain": None}}
    _, _, lectures, _ = ts.ordonner(issues, cache, sans_pr, n=1, maintenant=MAINTENANT)
    assert lectures == 1 and cache[1]["derniere_pr"] is None


def test_lecture_en_panne_sert_la_suite_comme_non_lue():
    issues = [issue(1, "2026-08-01T00:00:00Z"), issue(2, "2026-09-01T00:00:00Z")]
    servis, _, _, _ = ts.ordonner(issues, {}, lambda numeros: None, n=2, maintenant=MAINTENANT)
    assert ordre(servis) == [1, 2]
    assert not any(g["fil_lu"] for g in servis)


def test_la_lecture_paresseuse_rend_l_ordre_exact():
    # 60 issues, dont les 50 plus vieilles ont recu une PR recente : la tete exacte
    # est faite des 10 sans PR, meme si elles sont plus recentes.
    issues = [issue(n, f"2026-0{1 + n // 30}-{1 + n % 28:02d}T00:00:00Z") for n in range(60)]
    vieilles = sorted(issues, key=lambda it: it["createdAt"])[:50]
    table = {it["number"]: ["2026-11-29T00:00:00Z"] for it in vieilles}
    servis, _, _, _ = ts.ordonner(issues, {}, prs(table), n=10, maintenant=MAINTENANT)
    assert all(g["bande"] == "sans-pr" for g in servis)
    assert set(ordre(servis)) == {it["number"] for it in issues} - set(table)


def test_dates_pr_ne_garde_que_les_pull_requests():
    noeuds = [{"source": {"__typename": "Issue"}},
              {"source": {"__typename": "PullRequest", "createdAt": "2026-11-01T00:00:00Z"}},
              {"subject": {"__typename": "PullRequest", "createdAt": "2026-11-05T00:00:00Z"}},
              {}]
    assert ts.dates_pr(noeuds) == ["2026-11-01T00:00:00Z", "2026-11-05T00:00:00Z"]


def test_tirer_ecarte_l_urne_et_la_pause_et_garde_les_epics(tmp_path):
    issues = [issue(1, "2026-07-01T00:00:00Z", labels=["candidate-delivered"]),
              issue(2, "2026-07-02T00:00:00Z", labels=["pause"]),
              issue(3, "2026-07-03T00:00:00Z", titre="[EPIC] Consolidation"),
              issue(4, "2026-07-04T00:00:00Z")]
    r = ts.tirer(10, issues, tmp_path / "s", sans_pr, 200, maintenant=MAINTENANT)
    assert ordre(r["grains"]) == [4]
    assert ordre(r["conteneurs"]) == [3]
    assert r["urne"] == 1 and r["pause"] == 1
    assert r["urne_plus_vieilles"][0]["numero"] == 1


def test_le_cache_survit_d_un_tirage_a_l_autre(tmp_path):
    issues = [issue(1, "2026-07-01T00:00:00Z"), issue(2, "2026-07-02T00:00:00Z")]
    ts.tirer(2, issues, tmp_path / "s", prs({1: ["2026-11-01T00:00:00Z"]}), 200,
             maintenant=MAINTENANT)
    r = ts.tirer(2, issues, tmp_path / "s", lambda numeros: None, 200, maintenant=MAINTENANT)
    assert ordre(r["grains"]) == [2, 1] and all(g["fil_lu"] for g in r["grains"])


def test_le_json_se_lit_par_belt_queues(tmp_path):
    import belt_queues as bq
    issues = [issue(5, "2026-07-01T00:00:00Z", titre="[README #3973] Physique")]
    r = ts.tirer(1, issues, tmp_path / "s", sans_pr, 200, maintenant=MAINTENANT)
    grains = bq.grains_du_belt(r)
    assert grains[0]["number"] == 5 and grains[0]["title"].startswith("[README")


def test_les_epics_ne_prennent_pas_les_places_des_grains():
    issues = [issue(n, f"2026-07-{n:02d}T00:00:00Z", titre=f"[EPIC] e{n}") for n in range(1, 6)]
    issues += [issue(n, f"2026-08-{n - 9:02d}T00:00:00Z") for n in range(10, 13)]
    grains, conteneurs, _, _ = ts.ordonner(issues, {}, sans_pr, n=2, n_conteneurs=3,
                                           maintenant=MAINTENANT)
    assert ordre(grains) == [10, 11]
    assert ordre(conteneurs) == [1, 2, 3]


def test_une_decision_future_retient_et_une_echue_ne_donne_pas_de_priorite():
    issues = [issue(n, f"2026-08-0{n}T00:00:00Z") for n in (1, 2, 3)]
    decisions = {2: {"prochain": "2026-11-20"}, 3: {"prochain": "2026-12-10"}}
    servis, _, _, attente = ts.ordonner(issues, {}, sans_pr, n=3, decisions=decisions,
                                        maintenant=MAINTENANT)
    assert ordre(servis) == [1, 2]
    assert attente == 1


def test_une_cadence_retient_apres_la_derniere_pr():
    issues = [issue(1, "2026-08-01T00:00:00Z"), issue(2, "2026-08-02T00:00:00Z")]
    decisions = {1: {"cadence": 14}}
    servis, _, _, attente = ts.ordonner(issues, {}, prs({1: ["2026-11-25T00:00:00Z"]}), n=2,
                                        decisions=decisions, maintenant=MAINTENANT)
    assert ordre(servis) == [2] and attente == 1


def test_une_decision_est_consommee_par_une_pr_posterieure():
    assert ts.echeance({"prochain": "2026-11-20"}, "2026-11-21T08:00:00Z") is None
    assert ts.echeance({"prochain": "2026-11-20"}, "2026-11-10T08:00:00Z") == "2026-11-20T00:00:00Z"
    assert ts.echeance({"prochain": "2026-11-20", "cadence": 14},
                       "2026-11-21T08:00:00Z") == "2026-12-05T00:00:00Z"
    assert ts.echeance(None, "2026-11-21T08:00:00Z") is None


def test_la_garde_refuse_le_sous_hebdomadaire_hors_consolidation():
    assert ts.verifier_decision(None, 3, False, MAINTENANT)
    assert ts.verifier_decision("2026-12-02", None, False, MAINTENANT)
    assert ts.verifier_decision(None, 3, True, MAINTENANT) is None
    assert ts.verifier_decision("2026-12-08", 14, False, MAINTENANT) is None
    assert ts.verifier_decision(ts.JAMAIS, None, False, MAINTENANT) is None


def test_decisions_lues_depuis_les_items_du_project():
    noeuds = [
        {"content": {"number": 7, "repository": {"nameWithOwner": "jsboige/CoursIA"}},
         "fieldValues": {"nodes": [
             {"date": "2026-12-05", "field": {"name": "Prochain tirage"}},
             {"number": 14.0, "field": {"name": "Cadence (j)"}},
             {"number": 3.0, "field": {"name": "Grains restants"}},
             {}]}},
        {"content": {"number": 8, "repository": {"nameWithOwner": "autre/depot"}},
         "fieldValues": {"nodes": [{"date": "2026-12-01", "field": {"name": "Prochain tirage"}}]}},
    ]
    assert ts.decisions_des_items(noeuds) == {
        7: {"prochain": "2026-12-05", "cadence": 14, "restants": 3}}


def test_la_couverture_compte_les_issues_sans_pr():
    issues = [issue(1, "2026-08-01T00:00:00Z"), issue(2, "2026-11-27T00:00:00Z"),
              issue(3, "2026-08-01T00:00:00Z"), issue(4, "2026-08-01T00:00:00Z")]
    cache = {1: {"derniere_pr": None}, 2: {"derniere_pr": None},
             3: {"derniere_pr": "2026-11-25T00:00:00Z"}}
    c = ts.couverture(issues, cache, {9: {"cadence": 3}}, MAINTENANT)
    assert c["sans_pr"] == 2 and c["sans_pr_depuis_14j"] == 1 and c["non_lues"] == 1
    assert c["plus_vieille"]["numero"] == 1 and c["cadences_sous_7j"] == [9]


def test_le_texte_se_rend(tmp_path):
    issues = [issue(1, "2026-07-01T00:00:00Z")]
    r = ts.tirer(1, issues, tmp_path / "s", sans_pr, 200, maintenant=MAINTENANT)
    assert "1 issues sans aucune PR" in ts.texte(r)


def test_un_lot_en_echec_se_coupe_en_deux():
    appels = []

    def lot(numeros):
        appels.append(len(numeros))
        if len(numeros) > 2:
            return None
        return {n: [f"2026-11-0{n}T00:00:00Z"] for n in numeros}

    r = ts.lire_prs_gh([1, 2, 3, 4, 5], lot)
    assert r == {n: [f"2026-11-0{n}T00:00:00Z"] for n in (1, 2, 3, 4, 5)}
    assert appels[0] == 5
    assert ts.lire_prs_gh([1, 2, 3], lambda numeros: None) is None


def test_le_balayage_lit_le_titre_et_les_backticks():
    prs_recentes = [
        {"number": 29417, "title": "Add(notebooks,#29240): Causalite-11",
         "body": "`Closes #29240` et `Part of #19309`", "createdAt": "2026-11-29T00:46:00Z"},
        {"number": 29418, "title": "Fix(x): rien", "body": "voir #19309 et #99999",
         "createdAt": "2026-11-30T01:00:00Z"},
    ]
    refs = ts.refs_de_prs(prs_recentes, ouvertes={29240, 19309})
    assert refs == {29240: "2026-11-29T00:46:00Z", 19309: "2026-11-30T01:00:00Z"}


def test_une_pr_du_balayage_fait_reculer_une_issue_sans_reference_croisee(tmp_path):
    issues = [issue(10, "2026-07-01T00:00:00Z"), issue(20, "2026-07-02T00:00:00Z")]
    scan = [{"number": 900, "title": "Add(x,#10): livraison", "body": "",
             "createdAt": "2026-11-29T00:00:00Z"}]
    r = ts.tirer(2, issues, tmp_path / "s", sans_pr, 200, maintenant=MAINTENANT,
                 scanner=lambda depuis: scan)
    assert ordre(r["grains"]) == [20, 10]
    assert r["grains"][1]["derniere_pr"] == "2026-11-29T00:00:00Z"
    assert r["couverture"]["sans_pr"] == 1 and r["scan_prs"].startswith("1 PR")


def test_un_balayage_illisible_se_dit():
    issues = [issue(1, "2026-07-01T00:00:00Z")]
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        r = ts.tirer(1, issues, Path(d), sans_pr, 200, maintenant=MAINTENANT,
                     scanner=lambda depuis: None)
    assert r["scan_prs"].startswith("ILLISIBLE") and ordre(r["grains"]) == [1]
