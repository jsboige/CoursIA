"""Tests du tapis simple : attente depuis la derniere PR effective, retenue par le tampon seul."""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import tapis_simple as ts

MAINTENANT = "2026-11-30T08:00:00Z"


def issue(n: int, cree: str, titre: str = "", labels=()) -> dict:
    return {"number": n, "title": titre or f"issue {n}", "createdAt": cree,
            "updatedAt": cree, "labels_noms": list(labels)}


def pr(n: int, fusion: str | None, titre: str = "x", corps: str = "", cree: str | None = None,
       maj: str | None = None, liens=()) -> dict:
    return {"number": n, "title": titre, "body": corps, "mergedAt": fusion,
            "createdAt": cree or (fusion or "2026-11-01T00:00:00Z"),
            "updatedAt": maj or fusion or cree or "2026-11-01T00:00:00Z",
            "closingIssuesReferences": {"nodes": [{"number": k} for k in liens]}}


def historique(*prs_fusionnees: dict) -> dict:
    etat = ts.historique_vide()
    for p in prs_fusionnees:
        ts.noter(etat, p, MAINTENANT)
    return etat


def ordre(liste):
    return [g["numero"] for g in liste]


def faux_lecteur(prs: list[dict], appels: list | None = None, panne=None):
    """Lecteur de pages GitHub simule : tri decroissant, curseur = position."""
    def lire(ordre_, curseur, taille):
        if appels is not None:
            appels.append((ordre_, curseur, taille))
        if panne and panne(ordre_, taille):
            raise ValueError("HTTP 502")
        cle = "updatedAt" if ordre_ == "UPDATED_AT" else "createdAt"
        tri = sorted((p for p in prs if p.get("mergedAt")), key=lambda p: p[cle], reverse=True)
        debut = int(curseur or 0)
        page = tri[debut:debut + taille]
        fin = debut + len(page)
        return page, {"hasNextPage": fin < len(tri), "endCursor": str(fin)}
    return lire


# --- ce qui fait une PR effective ---------------------------------------------

def test_cibles_titre_fermeture_part_of_et_liens():
    p = {"number": 900, "title": "Add(notebooks,#29240): carnet",
         "body": "Closes #11\nfixed: #12\nResolves #13\nPart of #14\nvoir #15 et #16",
         "closingIssuesReferences": {"nodes": [{"number": 17}]}}
    assert ts.cibles_de_pr(p) == {29240, 11, 12, 13, 14, 17}


def test_une_simple_mention_n_est_pas_une_cible():
    assert ts.cibles_de_pr({"number": 900, "title": "Fix(x): rien",
                            "body": "voir #19309, suite de #99999"}) == set()


def test_la_pr_ne_se_vise_pas_elle_meme_et_les_liens_en_liste_se_lisent():
    p = {"number": 900, "title": "Fix(x,#900): y", "body": "",
         "closingIssuesReferences": [{"number": 21}]}
    assert ts.cibles_de_pr(p) == {21}


def test_une_pr_non_fusionnee_ne_compte_pas():
    etat = historique(pr(900, None, titre="Add(x,#10): ouverte ou fermee"))
    assert etat["par_issue"] == {}


def test_la_fusion_la_plus_recente_l_emporte():
    etat = historique(pr(901, "2026-11-28T00:00:00Z", titre="Add(x,#10): b"),
                      pr(900, "2026-09-01T00:00:00Z", titre="Add(x,#10): a"))
    assert etat["par_issue"][10] == ["2026-11-28T00:00:00Z", 901]


# --- l'ordre --------------------------------------------------------------------

def test_l_attente_la_plus_longue_d_abord():
    # 1 : vieille, servie le 28/11 ; 2 : recente sans PR ; 3 : servie le 01/09
    issues = [issue(11, "2026-05-20T00:00:00Z"), issue(12, "2026-11-20T00:00:00Z"),
              issue(13, "2026-08-01T00:00:00Z")]
    etat = historique(pr(900, "2026-11-28T00:00:00Z", titre="Add(x,#11): a"),
                      pr(901, "2026-09-01T00:00:00Z", titre="Add(x,#13): b"))
    servis, _, _ = ts.ordonner(issues, etat["par_issue"], n=3, maintenant=MAINTENANT)
    assert ordre(servis) == [13, 12, 11]
    assert [g["source"] for g in servis] == ["PR #901", "creation", "PR #900"]


def test_une_issue_recente_sans_pr_ne_passe_pas_devant_une_vieille_en_souffrance():
    issues = [issue(11, "2026-11-29T00:00:00Z"), issue(12, "2026-06-01T00:00:00Z")]
    etat = historique(pr(900, "2026-07-15T00:00:00Z", titre="Add(x,#12): a"))
    servis, _, _ = ts.ordonner(issues, etat["par_issue"], n=2, maintenant=MAINTENANT)
    assert ordre(servis) == [12, 11]


def test_meme_jour_la_consolidation_puis_la_plus_ancienne():
    issues = [issue(11, "2026-06-01T00:00:00Z"), issue(12, "2026-05-01T00:00:00Z"),
              issue(13, "2026-07-01T00:00:00Z", labels=["consolidation"]),
              issue(14, "2026-04-01T00:00:00Z")]
    jour = "2026-09-01T"
    etat = historique(pr(900, jour + "10:00:00Z", titre="Add(x,#11): a"),
                      pr(901, jour + "08:00:00Z", titre="Add(x,#12): b"),
                      pr(902, jour + "23:00:00Z", titre="Add(x,#13): c"),
                      pr(903, "2026-09-02T01:00:00Z", titre="Add(x,#14): d"))
    servis, _, _ = ts.ordonner(issues, etat["par_issue"], n=4, maintenant=MAINTENANT)
    # meme jour (01/09) : la consolidation 3, puis 2 (creee en mai), puis 1 ; 4 le lendemain
    assert ordre(servis) == [13, 12, 11, 14]
    assert servis[0]["consolidation"]


def test_une_mention_repetee_ne_fait_pas_reculer_l_issue():
    issues = [issue(11, "2026-06-01T00:00:00Z"), issue(12, "2026-07-01T00:00:00Z")]
    etat = historique(*[pr(900 + k, f"2026-11-2{k}T00:00:00Z", corps="voir #11")
                        for k in range(5)])
    servis, _, _ = ts.ordonner(issues, etat["par_issue"], n=2, maintenant=MAINTENANT)
    assert ordre(servis) == [11, 12] and servis[0]["source"] == "creation"


def test_le_tampon_retient_et_ne_donne_aucune_priorite():
    issues = [issue(n, f"2026-08-0{n}T00:00:00Z") for n in (1, 2, 3)]
    decisions = {2: {"prochain": "2026-11-20"}, 3: {"prochain": "2026-12-10"}}
    servis, _, retenues = ts.ordonner(issues, {}, n=3, decisions=decisions,
                                      maintenant=MAINTENANT)
    assert ordre(servis) == [1, 2] and retenues == [3]


def test_une_cadence_retient_apres_la_derniere_pr_effective():
    issues = [issue(11, "2026-08-01T00:00:00Z"), issue(12, "2026-08-02T00:00:00Z")]
    etat = historique(pr(900, "2026-11-25T00:00:00Z", titre="Add(x,#11): a"))
    servis, _, retenues = ts.ordonner(issues, etat["par_issue"], n=2,
                                      decisions={11: {"cadence": 14}}, maintenant=MAINTENANT)
    assert ordre(servis) == [12] and retenues == [11]


def test_une_decision_est_consommee_par_une_pr_posterieure():
    assert ts.echeance({"prochain": "2026-11-20"}, "2026-11-21T08:00:00Z") is None
    assert ts.echeance({"prochain": "2026-11-20"}, "2026-11-10T08:00:00Z") == "2026-11-20T00:00:00Z"
    assert ts.echeance({"prochain": "2026-11-20", "cadence": 14},
                       "2026-11-21T08:00:00Z") == "2026-12-05T00:00:00Z"
    assert ts.echeance(None, "2026-11-21T08:00:00Z") is None


def test_les_epics_ne_prennent_pas_les_places_des_grains():
    issues = [issue(n, f"2026-07-{n:02d}T00:00:00Z", titre=f"[EPIC] e{n}") for n in range(1, 6)]
    issues += [issue(n, f"2026-08-{n - 9:02d}T00:00:00Z") for n in range(10, 13)]
    grains, conteneurs, _ = ts.ordonner(issues, {}, n=2, n_conteneurs=3, maintenant=MAINTENANT)
    assert ordre(grains) == [10, 11] and ordre(conteneurs) == [1, 2, 3]


# --- la table des parents (residu 3 de #29540) ----------------------------------

def test_la_pr_d_une_fille_avance_son_parent_dans_la_cle():
    """Mandat du 19/11 : une PR dans une fille compte pour le parent -- le parent
    quitte donc la tete des qu'une fille a ete servie plus recemment que lui."""
    issues = [issue(11, "2026-01-10T00:00:00Z"),   # parent, servie le 01/06
              issue(12, "2026-02-10T00:00:00Z"),   # sa fille, servie le 28/11
              issue(13, "2026-06-15T00:00:00Z")]   # sans PR
    etat = historique(pr(900, "2026-06-01T00:00:00Z", titre="Add(x,#11): a"),
                      pr(901, "2026-11-28T00:00:00Z", titre="Add(x,#12): b"))
    sans, _, _ = ts.ordonner(issues, etat["par_issue"], n=3, maintenant=MAINTENANT)
    avec, _, _ = ts.ordonner(issues, etat["par_issue"], n=3, maintenant=MAINTENANT,
                             parents={12: 11})
    assert ordre(sans) == [11, 13, 12]
    assert ordre(avec) == [13, 11, 12]
    parent = avec[1]
    assert parent["numero"] == 11 and parent["source"] == "PR #901"
    assert parent["attente_depuis"] == "2026-11-28T00:00:00Z"


def test_la_propagation_ne_remonte_pas_deux_niveaux():
    """Une petite-fille n'avance pas son grand-parent : la table dit la parente
    directe, et ``service_effectif`` monte d'un seul niveau (mandat du 19/11)."""
    etat = historique(pr(900, "2026-06-01T00:00:00Z", titre="Add(x,#11): a"),
                      pr(902, "2026-11-20T00:00:00Z", titre="Add(x,#13): c"))
    depuis, numero = ts.attente(issue(11, "2026-01-10T00:00:00Z"), etat["par_issue"],
                                {12: 11, 13: 12})
    assert (depuis, numero) == ("2026-06-01T00:00:00Z", 900)


def test_la_couverture_voit_la_pr_d_une_fille_comme_une_avancee_du_parent():
    etat = historique(pr(901, "2026-11-28T00:00:00Z", titre="Add(x,#12): b"))
    servables = [issue(11, "2026-01-10T00:00:00Z"), issue(12, "2026-02-10T00:00:00Z")]
    sans = ts.couverture(servables, etat, [], [], {}, MAINTENANT)
    avec = ts.couverture(servables, etat, [], [], {}, MAINTENANT, parents={12: 11})
    assert sans["sans_pr_effective"] == 1
    assert avec["sans_pr_effective"] == 0


def test_lister_parents_rend_la_table_ou_none(monkeypatch):
    pages = [
        {"repository": {"issues": {"pageInfo": {"hasNextPage": True, "endCursor": "c1"},
                                   "nodes": [{"number": 12, "parent": {"number": 11}},
                                             {"number": 13, "parent": None}]}}},
        {"repository": {"issues": {"pageInfo": {"hasNextPage": False, "endCursor": None},
                                   "nodes": [{"number": 20, "parent": {"number": 19}}]}}},
    ]
    monkeypatch.setattr(ts, "_graphql", lambda requete, variables: pages.pop(0))
    assert ts.lister_parents() == {12: 11, 20: 19}

    def panne(requete, variables):
        raise ValueError("HTTP 502")

    monkeypatch.setattr(ts, "_graphql", panne)
    assert ts.lister_parents() is None


def test_lister_parents_atteint_pages_max_rend_none(monkeypatch):
    """R1 de la revue Hermes (#30606) : `pages_max` atteint est une lecture
    interrompue -- une panne, jamais une table partielle. Un mutant qui rend la
    table au lieu de `None` fait echouer ce test."""
    def page_infinie(requete, variables):
        return {"repository": {"issues": {
            "pageInfo": {"hasNextPage": True, "endCursor": "c"},
            "nodes": [{"number": 12, "parent": {"number": 11}}]}}}

    monkeypatch.setattr(ts, "_graphql", page_infinie)
    assert ts.lister_parents(pages_max=3) is None


def _tirage_cli(monkeypatch, tmp_path, parents):
    monkeypatch.setattr(ts, "lister_issues", lambda: [issue(11, "2026-01-10T00:00:00Z")])
    monkeypatch.setattr(ts, "store_dir", lambda: tmp_path)
    monkeypatch.setattr(ts, "projet_cible", lambda: None)
    monkeypatch.setattr(ts.tapis_tampon, "decisions_gh", lambda *a, **k: ({}, []))
    monkeypatch.setattr(ts, "lister_prs_ouvertes_gh", list)
    monkeypatch.setattr(ts, "lire_page_gh", lambda *a, **k: ([], {"hasNextPage": False}))
    monkeypatch.setattr(ts, "lister_parents", parents)


def test_le_tirage_dit_quand_la_table_des_parents_est_illisible(monkeypatch, tmp_path, capsys):
    _tirage_cli(monkeypatch, tmp_path, lambda: None)
    assert ts.main(["tirer", "--n", "2"]) == 0
    sortie = capsys.readouterr()
    assert "table des parents illisible" in sortie.err
    assert "ILLISIBLE" in sortie.out


def test_le_tirage_sans_parents_ne_lit_pas_la_table(monkeypatch, tmp_path, capsys):
    def interdit():
        raise AssertionError("lister_parents appele alors que --sans-parents le refuse")

    _tirage_cli(monkeypatch, tmp_path, interdit)
    assert ts.main(["tirer", "--sans-parents", "--n", "2"]) == 0
    assert "non demandee (--sans-parents)" in capsys.readouterr().out


# --- l'historique ---------------------------------------------------------------

def _pool():
    return [pr(900 + k, f"2026-{6 + k // 10:02d}-{1 + k % 10:02d}T00:00:00Z",
               titre=f"Add(x,#{k % 4 + 11}): p{k}") for k in range(40)]


def test_la_remontee_puis_le_filigrane():
    prs = _pool()
    etat = ts.historique_vide()
    appels: list = []
    pages = ts.mettre_a_jour(etat, faux_lecteur(prs, appels), "2026-05-01T00:00:00Z", MAINTENANT)
    assert etat["remontee"]["complete"] and etat["erreur"] is None
    assert etat["filigrane"] == max(p["updatedAt"] for p in prs)
    assert pages == 2 and [a[0] for a in appels] == ["UPDATED_AT", "CREATED_AT"]
    # une PR fusionnee apres coup : seule une page du recent est relue
    prs.append(pr(990, "2026-11-29T00:00:00Z", titre="Add(x,#17): neuve",
                  cree="2026-05-02T00:00:00Z"))
    appels.clear()
    ts.mettre_a_jour(etat, faux_lecteur(prs, appels), "2026-05-01T00:00:00Z", MAINTENANT)
    assert [a[0] for a in appels] == ["UPDATED_AT"]
    assert etat["par_issue"][17] == ["2026-11-29T00:00:00Z", 990]


def test_la_remontee_reprend_ou_elle_s_est_arretee(tmp_path):
    prs = _pool()
    lire = faux_lecteur(prs)
    etat = ts.historique_vide()
    ts.mettre_a_jour(etat, lambda o, c, t: lire(o, c, 10), "2026-05-01T00:00:00Z", MAINTENANT,
                     pages_max=2)
    assert not etat["remontee"]["complete"] and etat["remontee"]["curseur"] == "10"
    ts.ecrire_historique(tmp_path, etat)
    etat = ts.lire_historique(tmp_path)
    ts.mettre_a_jour(etat, lambda o, c, t: lire(o, c, 10), "2026-05-01T00:00:00Z", MAINTENANT)
    assert etat["remontee"]["complete"]
    assert set(etat["par_issue"]) == {11, 12, 13, 14}


def test_la_remontee_s_arrete_a_la_plus_vieille_issue_ouverte():
    appels: list = []
    etat = ts.historique_vide()
    ts.mettre_a_jour(etat, faux_lecteur(_pool(), appels), "2026-09-05T00:00:00Z", MAINTENANT)
    assert etat["remontee"]["complete"] and etat["remontee"]["jusqu_a"] < "2026-09-05"


def test_une_page_en_echec_replie_sa_taille():
    appels: list = []
    etat = ts.historique_vide()
    ts.mettre_a_jour(etat, faux_lecteur(_pool(), appels, panne=lambda o, t: t == ts.PAGE),
                     "2026-05-01T00:00:00Z", MAINTENANT)
    assert etat["remontee"]["complete"] and etat["erreur"] is None
    assert appels[0][2] == ts.PAGE and appels[1][2] == ts.PAGES_REPLI[0]


def test_une_panne_se_note_sans_lever_et_l_historique_se_dit_inexact(tmp_path):
    issues = [issue(1, "2026-07-01T00:00:00Z")]
    r = ts.tirer(1, issues, tmp_path, faux_lecteur([], panne=lambda o, t: True),
                 maintenant=MAINTENANT)
    h = r["couverture"]["historique"]
    assert h["erreur"] and not h["complet"] and h["non_exactes"] == 1
    assert ordre(r["grains"]) == [1] and not r["grains"][0]["historique_exact"]


def test_l_historique_est_exact_pour_une_issue_plus_recente_que_la_remontee():
    etat = ts.historique_vide()
    etat["remontee"]["jusqu_a"] = "2026-10-01T00:00:00Z"
    assert ts.historique_exact(etat, issue(1, "2026-10-05T00:00:00Z"))
    assert not ts.historique_exact(etat, issue(2, "2026-09-05T00:00:00Z"))


# --- le tirage ------------------------------------------------------------------

def test_tirer_ecarte_l_urne_et_la_pause_et_garde_les_epics(tmp_path):
    issues = [issue(1, "2026-07-01T00:00:00Z", labels=["candidate-delivered"]),
              issue(2, "2026-07-02T00:00:00Z", labels=["pause"]),
              issue(3, "2026-07-03T00:00:00Z", titre="[EPIC] Consolidation"),
              issue(4, "2026-07-04T00:00:00Z")]
    r = ts.tirer(10, issues, tmp_path, faux_lecteur([]), maintenant=MAINTENANT)
    assert ordre(r["grains"]) == [4] and ordre(r["conteneurs"]) == [3]
    assert r["urne"] == 1 and r["pause"] == 1
    assert r["urne_plus_vieilles"][0]["numero"] == 1


def test_les_prs_ouvertes_sont_rendues_a_cote_sans_deplacer_l_issue(tmp_path):
    issues = [issue(11, "2026-07-01T00:00:00Z"), issue(12, "2026-07-02T00:00:00Z")]
    ouvertes = [pr(950, None, titre="Add(x,#11): en revue")]
    r = ts.tirer(2, issues, tmp_path, faux_lecteur([]), maintenant=MAINTENANT,
                 prs_ouvertes=ouvertes)
    assert ordre(r["grains"]) == [11, 12]
    assert r["grains"][0]["prs_ouvertes"] == [950] and r["prs_ouvertes"] == "1 lues"


def test_la_couverture_mesure_l_attente_les_recentes_et_la_monoculture(tmp_path):
    issues = [issue(11, "2026-06-01T00:00:00Z"), issue(12, "2026-11-25T00:00:00Z"),
              issue(13, "2026-06-01T00:00:00Z"), issue(13410, "2026-06-01T00:00:00Z",
                                                       titre="[EPIC] densite")]
    prs = [pr(900 + k, f"2026-11-30T0{k}:00:00Z", titre="Docs(nb,#13410): densite")
           for k in range(3)]
    prs.append(pr(910, "2026-11-29T12:00:00Z", titre="Add(x,#13): a"))
    r = ts.tirer(5, issues, tmp_path, faux_lecteur(prs), maintenant=MAINTENANT)
    c = r["couverture"]
    assert c["sans_pr_effective"] == 2 and c["attente_plus_de_14j"] == 1
    assert c["plus_longue_attente"]["numero"] == 11
    assert c["grains_crees_depuis_14j"] == 1
    assert c["monoculture"]["fusions"] == 4
    assert c["monoculture"]["top"][0] == {"numero": 13410, "fusions": 3, "part": 0.75}


def test_le_json_se_lit_par_belt_queues(tmp_path):
    import belt_queues as bq
    issues = [issue(5, "2026-07-01T00:00:00Z", titre="[README #3973] Physique",
                    labels=["consolidation"])]
    r = ts.tirer(1, issues, tmp_path, faux_lecteur([]), maintenant=MAINTENANT)
    grains = bq.grains_du_belt(r)
    assert grains[0]["number"] == 5 and grains[0]["title"].startswith("[README")
    assert grains[0]["consolidation"] is True


def test_le_texte_se_rend(tmp_path):
    issues = [issue(1, "2026-07-01T00:00:00Z", labels=["consolidation"])]
    r = ts.tirer(1, issues, tmp_path, faux_lecteur([]), maintenant=MAINTENANT)
    t = ts.texte(r)
    assert "1 issues sans PR effective" in t and "[consolidation]" in t
    assert "Historique : complet" in t


# --- le tampon (Project des decisions) ------------------------------------------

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


def test_lire_page_gh_refuse_un_ordre_inconnu():
    with pytest.raises(ValueError):
        ts.lire_page_gh("COMMENTS", None, 10)
