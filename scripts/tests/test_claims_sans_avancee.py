"""Tests hors ligne de ``claims_sans_avancee`` (mesure seule, #c0201).

Aucun appel reseau, aucun ``subprocess`` : les fixtures portent les fils, et
les trois predicats couteux de la section ``branches`` sont injectes.
"""
import json
from datetime import datetime, timezone

import branches_parquees as bp
import claims_sans_avancee as csa

MAINTENANT = datetime(2026, 11, 30, 12, 0, 0, tzinfo=timezone.utc)
SEUIL = 8.0


def _comment(body, quand, url="u"):
    return {"body": body, "createdAt": quand,
            "author": {"login": "jsboige"}, "url": url}


def _issue(numero, titre, commentaires, tronque=False):
    issue = {"number": numero, "title": titre, "comments": commentaires}
    if tronque:
        issue["tronque"] = True
    return issue


# --- claims -----------------------------------------------------------------

def test_claim_stale_sans_avancee():
    issues = [_issue(100, "Grains A", [
        _comment("[CLAIMED] lane myia-po-2024:CoursIA -- paths: a/**",
                 "2026-11-27T00:00:00Z"),
    ])]
    r = csa.analyser_claims(issues, [], MAINTENANT, SEUIL)
    assert r["sans_avancee"] == 1
    assert r["avec_avancee"] == 0
    entree = r["claims"][0]
    assert entree["issue"] == 100
    assert entree["lane"] == "myia-po-2024:CoursIA"
    assert entree["derniere_avancee"] is None
    assert entree["attribution"] == "aucune"
    assert entree["age_heures"] == 84.0


def test_claim_recent_ignore():
    issues = [_issue(101, "Grains B", [
        _comment("[CLAIMED] lane myia-po-2024:CoursIA -- b",
                 "2026-11-30T08:00:00Z"),
    ])]
    r = csa.analyser_claims(issues, [], MAINTENANT, SEUIL)
    assert r["sans_avancee"] == 0
    assert r["anciens_total"] == 0


def test_delivered_ferme_le_claim():
    issues = [_issue(102, "Grains C", [
        _comment("[CLAIMED] lane myia-po-2024:CoursIA -- c",
                 "2026-11-27T00:00:00Z"),
        _comment("[DELIVERED] lane myia-po-2024:CoursIA -- PR #900 -- c/**",
                 "2026-11-28T00:00:00Z"),
    ])]
    r = csa.analyser_claims(issues, [], MAINTENANT, SEUIL)
    assert r["sans_avancee"] == 0
    assert r["anciens_total"] == 0


def test_released_meme_lane_ferme_le_claim():
    issues = [_issue(103, "Grains D", [
        _comment("[CLAIMED] lane myia-po-2024:CoursIA -- d",
                 "2026-11-27T00:00:00Z"),
        _comment("[RELEASED] lane myia-po-2024:CoursIA -- d",
                 "2026-11-28T00:00:00Z"),
    ])]
    r = csa.analyser_claims(issues, [], MAINTENANT, SEUIL)
    assert r["sans_avancee"] == 0


def test_amend_ne_remet_pas_le_compteur():
    """Mode B1 (analyse du tapis, 30/11) : redire le perimetre n'avance rien."""
    issues = [_issue(104, "Grains E", [
        _comment("[CLAIMED] lane myia-po-2024:CoursIA -- e",
                 "2026-11-25T00:00:00Z"),
        _comment("[CLAIMED-AMEND] lane myia-po-2024:CoursIA -- paths: e/**",
                 "2026-11-30T10:00:00Z"),
    ])]
    r = csa.analyser_claims(issues, [], MAINTENANT, SEUIL)
    assert r["sans_avancee"] == 1
    entree = r["claims"][0]
    assert entree["chaine_depuis"] == "2026-11-25T00:00:00Z"
    assert entree["claim_created_at"] == "2026-11-30T10:00:00Z"


def test_released_puis_reclaim_ouvre_une_chaine_neuve():
    issues = [_issue(108, "Grains I", [
        _comment("[CLAIMED] lane myia-po-2024:CoursIA -- i",
                 "2026-11-20T00:00:00Z"),
        _comment("[RELEASED] lane myia-po-2024:CoursIA -- i",
                 "2026-11-21T00:00:00Z"),
        _comment("[CLAIMED] lane myia-po-2024:CoursIA -- i bis",
                 "2026-11-30T10:00:00Z"),
    ])]
    r = csa.analyser_claims(issues, [], MAINTENANT, SEUIL)
    assert r["sans_avancee"] == 0
    assert r["anciens_total"] == 0


def test_marqueur_de_la_lane_ne_vaut_pas_avancee():
    """Un [CLAIMED-AMEND] posterieur ne sort pas le claim de la liste."""
    issues = [_issue(109, "Grains J", [
        _comment("[CLAIMED] lane myia-po-2024:CoursIA -- j",
                 "2026-11-24T00:00:00Z"),
        _comment("[CLAIMED-AMEND] lane myia-po-2024:CoursIA -- paths: j/**",
                 "2026-11-26T00:00:00Z"),
    ])]
    r = csa.analyser_claims(issues, [], MAINTENANT, SEUIL)
    assert r["sans_avancee"] == 1
    assert r["avec_avancee"] == 0


def test_pr_closes_compte_comme_avancee_issue_niveau():
    issues = [_issue(105, "Grains F", [
        _comment("[CLAIMED] lane myia-po-2024:CoursIA -- f",
                 "2026-11-27T00:00:00Z"),
    ])]
    prs = [{"number": 901, "title": "Fix quelque chose",
            "body": "Closes #105\n\nCorrection.", "createdAt": "2026-11-28T00:00:00Z"}]
    r = csa.analyser_claims(issues, prs, MAINTENANT, SEUIL)
    assert r["sans_avancee"] == 0
    assert r["avec_avancee"] == 1
    entree = r["claims_avec_avancee"][0]
    assert entree["derniere_avancee"]["type"] == "pr"
    assert entree["attribution"] == "issue-niveau"


def test_pr_titre_diese_compte():
    issues = [_issue(106, "Grains G", [
        _comment("[CLAIMED] lane myia-po-2024:CoursIA -- g",
                 "2026-11-27T00:00:00Z"),
    ])]
    prs = [{"number": 902, "title": "Docs(#106): un truc", "body": "",
            "createdAt": "2026-11-28T00:00:00Z"}]
    r = csa.analyser_claims(issues, prs, MAINTENANT, SEUIL)
    assert r["avec_avancee"] == 1


def test_pr_avec_trailer_lane():
    issues = [_issue(107, "Grains H", [
        _comment("[CLAIMED] lane myia-po-2024:CoursIA -- h",
                 "2026-11-27T00:00:00Z"),
    ])]
    prs = [{"number": 903, "title": "Travail",
            "body": "Part of #107\n\nLane: myia-po-2024:CoursIA\n",
            "createdAt": "2026-11-28T00:00:00Z"}]
    r = csa.analyser_claims(issues, prs, MAINTENANT, SEUIL)
    assert r["claims_avec_avancee"][0]["attribution"] == "lane-trailer"


def test_pr_anterieure_au_claim_ne_compte_pas():
    issues = [_issue(108, "Grains I", [
        _comment("[CLAIMED] lane myia-po-2024:CoursIA -- i",
                 "2026-11-27T00:00:00Z"),
    ])]
    prs = [{"number": 904, "title": "Travail", "body": "Closes #108",
            "createdAt": "2026-11-26T00:00:00Z"}]
    r = csa.analyser_claims(issues, prs, MAINTENANT, SEUIL)
    assert r["sans_avancee"] == 1
    assert r["avec_avancee"] == 0


def test_pr_autre_issue_ne_compte_pas():
    issues = [_issue(109, "Grains J", [
        _comment("[CLAIMED] lane myia-po-2024:CoursIA -- j",
                 "2026-11-27T00:00:00Z"),
    ])]
    prs = [{"number": 905, "title": "Travail", "body": "Closes #999",
            "createdAt": "2026-11-28T00:00:00Z"}]
    r = csa.analyser_claims(issues, prs, MAINTENANT, SEUIL)
    assert r["sans_avancee"] == 1


def test_delivered_autre_lane_ne_ferme_pas():
    issues = [_issue(110, "Grains K", [
        _comment("[CLAIMED] lane myia-po-2024:CoursIA -- k",
                 "2026-11-27T00:00:00Z"),
        _comment("[DELIVERED] lane myia-po-2025:CoursIA-2 -- PR #906",
                 "2026-11-28T00:00:00Z"),
    ])]
    r = csa.analyser_claims(issues, [], MAINTENANT, SEUIL)
    assert r["sans_avancee"] == 1
    assert r["claims"][0]["lane"] == "myia-po-2024:CoursIA"


def test_deux_lanes_groupes_par_lane():
    issues = [
        _issue(111, "L1", [_comment("[CLAIMED] lane A:W -- x",
                                    "2026-11-27T00:00:00Z")]),
        _issue(112, "L2", [_comment("[CLAIMED] lane A:W -- y",
                                    "2026-11-27T00:00:00Z")]),
        _issue(113, "L3", [_comment("[CLAIMED] lane B:W -- z",
                                    "2026-11-27T00:00:00Z")]),
    ]
    r = csa.analyser_claims(issues, [], MAINTENANT, SEUIL)
    assert r["sans_avancee"] == 3
    assert r["par_lane"]["A:W"]["sans_avancee"] == 2
    assert r["par_lane"]["B:W"]["sans_avancee"] == 1


def test_fil_tronque_signale():
    issues = [_issue(114, "L4", [_comment("[CLAIMED] lane A:W -- x",
                                          "2026-11-27T00:00:00Z")], tronque=True)]
    r = csa.analyser_claims(issues, [], MAINTENANT, SEUIL)
    assert r["fils_tronques"] == [114]


def test_issues_citees():
    pr = {"title": "Docs(#12) et #34", "body": "Closes #56\nPart of #78\n"}
    assert csa.issues_citees(pr) == {12, 34, 56, 78}


def test_texte_claims_contient_le_lane():
    issues = [_issue(115, "Titre lisible", [
        _comment("[CLAIMED] lane Z:W -- x", "2026-11-27T00:00:00Z", "url-x")])]
    r = csa.analyser_claims(issues, [], MAINTENANT, SEUIL)
    texte = csa.texte_claims(r, 2, 4.0)
    assert "Z:W (1)" in texte
    assert "#115" in texte
    assert "url-x" in texte


# --- codes de sortie --------------------------------------------------------

def test_main_claims_from_json_retourne_3(tmp_path):
    fixture = {"issues": [_issue(120, "T", [
        _comment("[CLAIMED] lane A:W -- x", "2026-11-27T00:00:00Z")])],
        "pull_requests": []}
    chemin = tmp_path / "f.json"
    chemin.write_text(json.dumps(fixture), encoding="utf-8")
    assert csa.main(["claims", "--from-json", str(chemin), "--json"]) == 3


def test_main_claims_from_json_retourne_0(tmp_path, monkeypatch):
    # L'instant est fige : sans cela, main() lit l'horloge reelle et le claim
    # de 11:00Z depasse le seuil de 8 h des 19:00Z le jour meme (#29640).
    monkeypatch.setattr(csa, "maintenant_utc", lambda: MAINTENANT)
    fixture = {"issues": [_issue(121, "T", [
        _comment("[CLAIMED] lane A:W -- x", "2026-11-30T11:00:00Z")])]}
    chemin = tmp_path / "f.json"
    chemin.write_text(json.dumps(fixture), encoding="utf-8")
    assert csa.main(["claims", "--from-json", str(chemin), "--json"]) == 0


def test_filtrer_lane_restreint_et_recompte():
    issues = [
        _issue(130, "T", [_comment("[CLAIMED] lane A:W -- x", "2026-11-27T00:00:00Z")]),
        _issue(131, "T", [_comment("[CLAIMED] lane B:W -- y", "2026-11-27T00:00:00Z")]),
    ]
    r = csa.analyser_claims(issues, [], MAINTENANT, SEUIL)
    assert r["sans_avancee"] == 2
    f = csa.filtrer_lane(r, "B:W")
    assert [e["issue"] for e in f["claims"]] == [131]
    assert f["sans_avancee"] == 1 and f["anciens_total"] == 1
    assert list(f["par_lane"]) == ["B:W"]
    assert csa.filtrer_lane(r, None) is r


def test_main_claims_lane_sans_claim_retourne_0(tmp_path):
    fixture = {"issues": [_issue(132, "T", [
        _comment("[CLAIMED] lane A:W -- x", "2026-11-27T00:00:00Z")])]}
    chemin = tmp_path / "f.json"
    chemin.write_text(json.dumps(fixture), encoding="utf-8")
    assert csa.main(["claims", "--from-json", str(chemin), "--json"]) == 3
    assert csa.main(["claims", "--from-json", str(chemin), "--lane", "Z:W",
                     "--json"]) == 0


def test_main_claims_fixture_absente_retourne_1(tmp_path):
    assert csa.main(["claims", "--from-json", str(tmp_path / "absent.json")]) == 1


# --- lecture groupee (run injecte) -----------------------------------------

def test_lire_issues_gh_lit_la_queue():
    def faux_run(argv, timeout):
        assert "graphql" in argv
        return json.dumps({"data": {"repository": {
            "i7": {"number": 7, "title": "Sept", "state": "OPEN",
                   "createdAt": "2026-11-01T00:00:00Z",
                   "comments": {"totalCount": 2, "nodes": [
                       {"createdAt": "2026-11-02T00:00:00Z",
                        "author": {"login": "x"}, "body": "[CLAIMED] lane A:W",
                        "url": "u"},
                       {"createdAt": "2026-11-03T00:00:00Z",
                        "author": None, "body": "suite", "url": "v"},
                   ]}}
        }}})

    issues = csa.lire_issues_gh([7], queue=100, run=faux_run)
    assert issues[7]["title"] == "Sept"
    assert len(issues[7]["comments"]) == 2
    assert issues[7]["comments"][1]["author"]["login"] is None
    assert "tronque" not in issues[7]


def test_lire_issues_gh_alias_absent_leve():
    def faux_run(argv, timeout):
        return json.dumps({"data": {"repository": {}}})

    try:
        csa.lire_issues_gh([8], run=faux_run)
    except csa.LectureIncomplete:
        return
    raise AssertionError("une issue absente doit rendre la lecture incomplete")


def test_lire_issues_gh_marque_tronque():
    def faux_run(argv, timeout):
        return json.dumps({"data": {"repository": {
            "i9": {"number": 9, "title": "Neuf", "state": "OPEN",
                   "createdAt": "", "comments": {"totalCount": 500, "nodes": []}}
        }}})

    issues = csa.lire_issues_gh([9], run=faux_run)
    assert issues[9]["tronque"] is True


def test_lire_pr_heads_depuis_tsv(tmp_path):
    chemin = tmp_path / "heads.tsv"
    chemin.write_text("feature/a\tOPEN\nfix/b\tMERGED\n\n", encoding="utf-8")
    assert bp.lire_pr_heads(chemin) == {"feature/a", "fix/b"}


def test_lire_references_pr_lit_la_timeline():
    def noeud(numero, titre, corps):
        return {"createdAt": "2026-11-28T00:00:00Z", "willCloseTarget": False,
                "source": {"number": numero, "title": titre, "body": corps,
                           "createdAt": "2026-11-28T00:00:00Z", "state": "MERGED"}}

    def faux_run(argv, timeout):
        assert "CROSS_REFERENCED_EVENT" in " ".join(argv)
        return json.dumps({"data": {"repository": {
            "i200": {"timelineItems": {"totalCount": 3, "nodes": [
                noeud(900, "Fix(#200): a", "Closes #200"),
                noeud(900, "Fix(#200): a", "Closes #200"),
                {"createdAt": "x", "source": {"number": 199}},
            ]}},
            "i201": {"timelineItems": {"totalCount": 99, "nodes": [
                noeud(901, "Autre", "Closes #201")]}}
        }}})

    prs, tronquees = csa.lire_references_pr([200, 201], run=faux_run)
    assert [p["number"] for p in prs] == [900, 901]  # doublon deduplique
    assert prs[0]["cite"] == 200
    assert tronquees == [201]


def test_lire_references_pr_alias_absent_leve():
    def faux_run(argv, timeout):
        return json.dumps({"data": {"repository": {}}})

    try:
        csa.lire_references_pr([202], run=faux_run)
    except csa.LectureIncomplete:
        return
    raise AssertionError("une issue absente doit rendre la lecture incomplete")


def test_lire_references_pr_coupe_le_lot_sur_504():
    appels: list[int] = []

    def faux_run(argv, timeout):
        alias = argv[4].count("issue(number:")
        appels.append(alias)
        if alias > 1:
            raise RuntimeError("gh a echoue (rc=1) : gh: HTTP 504")
        numero = int(argv[4].split("issue(number:")[1].split(")")[0])
        return json.dumps({"data": {"repository": {f"i{numero}": {
            "timelineItems": {"totalCount": 1, "nodes": [{
                "createdAt": "2026-11-28T00:00:00Z", "willCloseTarget": True,
                "source": {"number": 900 + numero, "title": "t", "body": "Closes",
                           "createdAt": "2026-11-28T00:00:00Z", "state": "OPEN"}}]}}}}})

    prs, tronquees = csa.lire_references_pr(
        [210, 211, 212, 213], run=faux_run, echelons=((4, 60), (1, 30)))
    assert appels == [4, 1, 1, 1, 1]
    assert [p["cite"] for p in prs] == [210, 211, 212, 213]
    assert tronquees == []


def test_lire_references_pr_504_persistant_est_incomplet():
    def faux_run(argv, timeout):
        raise RuntimeError("gh: HTTP 504")

    try:
        csa.lire_references_pr([214], run=faux_run, echelons=((1, 30),))
    except csa.LectureIncomplete:
        return
    raise AssertionError("un 504 persistant doit rendre la lecture incomplete")


def test_lire_references_pr_erreur_non_transitoire_ne_reessaie_pas():
    appels = []

    def faux_run(argv, timeout):
        appels.append(1)
        raise RuntimeError("gh a echoue (rc=1) : gh: Bad credentials")

    try:
        csa.lire_references_pr([215], run=faux_run, echelons=((1, 30), (1, 10)))
    except RuntimeError as exc:
        assert "Bad credentials" in str(exc)
        assert appels == [1]
        return
    raise AssertionError("une erreur d'auth ne doit pas etre avalee")


def test_pr_de_la_timeline_na_compte_que_pour_son_issue():
    # la PR mentionne #300 dans le corps mais a ete lue dans la timeline de #301
    issues = [_issue(301, "T", [
        _comment("[CLAIMED] lane A:W -- x", "2026-11-27T00:00:00Z")])]
    prs = [{"number": 950, "title": "Titre", "body": "Closes #300",
            "createdAt": "2026-11-28T00:00:00Z", "cite": 301}]
    r = csa.analyser_claims(issues, prs, MAINTENANT, SEUIL)
    assert r["sans_avancee"] == 1


def test_pr_part_of_compte():
    issues = [_issue(302, "T", [
        _comment("[CLAIMED] lane A:W -- x", "2026-11-27T00:00:00Z")])]
    prs = [{"number": 951, "title": "Titre", "body": "part of #302",
            "createdAt": "2026-11-28T00:00:00Z", "cite": 302}]
    r = csa.analyser_claims(issues, prs, MAINTENANT, SEUIL)
    assert r["avec_avancee"] == 1


# --- branches ---------------------------------------------------------------

def _ref(nom, sha, date, sujet=""):
    return {"name": nom, "sha": sha, "date": date, "subject": sujet}


def _analyser(refs, pr_heads=frozenset(), ancetres=(), jours=30,
              fichiers=None, lanes=None):
    ancetres = set(ancetres)
    fichiers = fichiers or {}
    lanes = lanes or {}
    return bp.analyser_branches(
        refs, set(pr_heads), MAINTENANT, jours,
        lambda sha: sha in ancetres,
        lambda branche: fichiers.get(branche),
        lambda sha: lanes.get(sha),
    )


def test_branche_parquee():
    refs = [_ref("origin/feature/x-12345", "s1", "2026-11-28T00:00:00Z",
                 "Docs: un truc")]
    r = _analyser(refs, fichiers={"feature/x-12345": 4},
                  lanes={"s1": "myia-po-2024:CoursIA"})
    assert r["parquees"] == 1
    entree = r["branches"][0]
    assert entree["branche"] == "feature/x-12345"
    assert entree["lane"] == "myia-po-2024:CoursIA"
    assert entree["issue"] == 12345
    assert entree["fichiers"] == 4


def test_branche_avec_pr_exclue():
    refs = [_ref("origin/feature/a", "s1", "2026-11-28T00:00:00Z")]
    r = _analyser(refs, pr_heads={"feature/a"})
    assert r["parquees"] == 0
    assert r["exclues"]["avec_pr"] == 1


def test_branche_ancetre_de_main_exclue():
    refs = [_ref("origin/feature/b", "s2", "2026-11-28T00:00:00Z")]
    r = _analyser(refs, ancetres={"s2"})
    assert r["parquees"] == 0
    assert r["exclues"]["deja_dans_main"] == 1


def test_branche_trop_ancienne_exclue():
    refs = [_ref("origin/feature/c", "s3", "2026-10-01T00:00:00Z")]
    r = _analyser(refs, jours=30)
    assert r["parquees"] == 0
    assert r["exclues"]["trop_ancienne"] == 1


def test_backup_et_preserve_comptes_a_part():
    refs = [
        _ref("origin/backup/11601-x", "s4", "2026-11-28T00:00:00Z"),
        _ref("origin/preserve/abc", "s5", "2026-11-28T00:00:00Z"),
    ]
    r = _analyser(refs)
    assert r["parquees"] == 0
    assert r["exclues"]["backup"] == 1
    assert r["exclues"]["preserve"] == 1


def test_main_et_ref_bare_exclus():
    refs = [
        _ref("origin", "s6", "2026-11-28T00:00:00Z"),
        _ref("origin/main", "s7", "2026-11-28T00:00:00Z"),
        _ref("origin/HEAD", "s8", "2026-11-28T00:00:00Z"),
    ]
    r = _analyser(refs)
    assert r["parquees"] == 0
    assert r["exclues"]["avec_pr"] == 0


def test_lane_inconnue_groupee():
    refs = [_ref("origin/feature/d", "s9", "2026-11-28T00:00:00Z")]
    r = _analyser(refs)
    assert r["par_lane"] == {"(inconnue)": 1}
    assert "(inconnue)" in bp.texte_branches(r)


def test_deviner_issue():
    assert bp.deviner_issue("fix/29415-catalog-health") == 29415
    assert bp.deviner_issue("feature/qc-py-22-split") is None
    assert bp.deviner_issue("feature/x", "Docs(#12): truc") == 12
    assert bp.deviner_issue("backup/11601-abc") == 11601


def test_texte_branches_contient_les_compteurs():
    refs = [
        _ref("origin/backup/x", "s1", "2026-11-28T00:00:00Z"),
        _ref("origin/feature/y-5555", "s2", "2026-11-28T00:00:00Z", "sujet"),
    ]
    r = _analyser(refs, fichiers={"feature/y-5555": 2},
                  lanes={"s2": "L:W"})
    texte = bp.texte_branches(r)
    assert "1 branche(s) parquee(s)" in texte
    assert "backup 1" in texte
    assert "L:W (1)" in texte
