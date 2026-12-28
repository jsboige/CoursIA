"""Tests de la couche de décision du tapis simple (#26364, tranche T7).

``scripts/coordination/tapis_simple_decision.py`` porte la part qui DÉCIDE de
l'organe ``scripts/coordination/tapis_simple.py`` : dates, prédicats, cibles de
PR, attente, échéance, clé de tri, tirage conservatif, historique, décisions du
Project, garde du tampon, couverture. Le module est PUR : ni disque, ni réseau,
ni horloge, ni journal, ni ``print`` ; il n'importe jamais l'organe.

Ce fichier vérifie quatre choses :

- le CONTRAT DE PURETÉ, sur l'ARBRE SYNTAXTIQUE du module, avec un témoin négatif ;
- le COMPORTEMENT du module, cas par cas ;
- le RACCORDEMENT : l'organe ré-exporte les fonction déplacées et n'en redéfinit
  aucune (un test échoue si l'organe redéfinit une fonction déplacée) ;
- ce qui RESTE dans l'organe : ``tirer`` (disque, réseau, horloge) et
  ``concentration`` (délégation à ``tapis_alarme.mesurer``).

Run: python -m pytest scripts/tests/test_tapis_simple_decision.py -q
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent
COORDINATION = SCRIPTS / "coordination"
MODULE_PATH = COORDINATION / "tapis_simple_decision.py"
ORGANE_PATH = COORDINATION / "tapis_simple.py"

for _dossier in (SCRIPTS, COORDINATION):
    if str(_dossier) not in sys.path:
        sys.path.insert(0, str(_dossier))

import tapis_simple as ts  # noqa: E402
import tapis_simple_decision as decision  # noqa: E402

MAINTENANT = "2026-11-30T08:00:00Z"

FONCTIONS_DEPLACEES = (
    "plus_jours", "moins_heures", "jours_entre", "cibles_de_pr",
    "historique_vide", "historique_exact", "est_conteneur",
    "est_consolidation", "attente", "echeance_de", "cle_de_tri", "echeance",
    "index_prs_ouvertes", "decisions_des_items", "verifier_decision",
)

# Enveloppes gardées dans l'organe : elles lui font porter l'horloge, le siège de
# fusion, la mesure d'alarme et les types d'erreur de lecture ; leur corps doit
# n'être qu'une délégation au module.
FONCTIONS_ENVELOPPE = ("ordonner", "noter", "mettre_a_jour", "couverture", "_page")


# --- La pureté du module, sur son ARBRE SYNTAXTIQUE ------------------------

MODULES_AUTORISES = {
    "__future__", "re", "collections", "datetime", "service_effectif", "tapis_couverture",
    "coordination",
}
# Les freres purs que le module peut importer par `coordination.X` (repli paquet).
FRERES_PURS = {"service_effectif", "tapis_couverture"}

APPELS_INTERDITS = {
    "open", "print", "exec", "eval", "compile", "__import__", "input", "sleep",
    "system", "run", "Popen", "urlopen", "urlretrieve", "getLogger",
    "read_text", "write_text", "read_bytes", "write_bytes", "mkdir", "unlink",
    "rmtree", "remove", "rename", "listdir", "is_file", "exists", "glob",
    "now", "utcnow", "today", "time", "monotonic", "time_ns",
}


def _violations(arbre: ast.Module) -> list[str]:
    """Les manquements au contrat de pureté d'un arbre syntaxique."""
    fautes: list[str] = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine not in MODULES_AUTORISES:
                    fautes.append("import interdit : " + alias.name)
                if alias.name == "collections":
                    fautes.append("import interdit : " + alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            module = noeud.module or ""
            racine = module.split(".")[0]
            noms = {alias.name for alias in noeud.names}
            if racine not in MODULES_AUTORISES:
                fautes.append("import interdit : " + module)
            if racine == "collections" and module != "collections.abc":
                fautes.append("import interdit : " + module)
            if racine == "coordination" and noms - FRERES_PURS:
                fautes.append("import interdit : coordination." + ", ".join(sorted(noms)))
            if racine == "datetime" and noms - {"datetime", "timedelta"}:
                fautes.append("nom datetime interdit : " + ", ".join(sorted(noms)))
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            base = nom.rsplit(".", 1)[-1]
            if nom == "re.compile":
                continue
            if nom in APPELS_INTERDITS or base in APPELS_INTERDITS:
                fautes.append("appel interdit : " + nom + "()")
    return fautes


def _arbre_du_module() -> ast.Module:
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


def test_le_module_ne_fait_aucun_effet_sur_son_arbre_syntaxique():
    assert _violations(_arbre_du_module()) == []


def test_le_controle_de_purete_rougit_sur_un_module_sabote():
    """Témoin négatif : le contrôle doit voir l'effet, pas seulement passer."""
    sabote = ast.parse(
        "import os\n\n"
        "def f():\n"
        "    open('x')\n"
        "    print('y')\n"
        "    return __import__('subprocess').run(['gh'])\n"
        "from datetime import datetime\n"
        "def g():\n"
        "    return datetime.now()\n"
    )
    fautes = _violations(sabote)
    assert any("open()" in faute for faute in fautes)
    assert any("print()" in faute for faute in fautes)
    assert any("now()" in faute for faute in fautes)
    assert any("os" in faute for faute in fautes)


def test_le_module_ne_depend_pas_de_l_organe_ni_d_un_frere_impur():
    racines = set()
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            racines.update(alias.name.split(".")[0] for alias in noeud.names)
        elif isinstance(noeud, ast.ImportFrom) and noeud.module:
            racines.add(noeud.module.split(".")[0])
    assert "tapis_simple" not in racines
    assert "tapis_alarme" not in racines
    assert "seat_production" not in racines


def test_le_module_ne_tient_aucun_etat_global_mutable():
    for noeud in _arbre_du_module().body:
        if isinstance(noeud, ast.Assign):
            for cible in noeud.targets:
                assert isinstance(cible, ast.Name) and cible.id[:1].isupper(), (
                    f"le module de décision tient un état global : {ast.unparse(cible)}")
        elif isinstance(noeud, ast.AnnAssign):
            cible = noeud.target
            assert isinstance(cible, ast.Name) and cible.id[:1].isupper(), (
                f"le module de décision tient un état global : {ast.unparse(cible)}")


def test_le_module_ne_porte_que_des_definitions_des_constantes_et_un_import_secouru():
    """Aucun signal d'exécution au niveau module (hors docstring, imports, repli)."""
    autorises = (ast.Expr, ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign,
                 ast.FunctionDef, ast.ClassDef, ast.Try)
    for noeud in _arbre_du_module().body:
        assert isinstance(noeud, autorises), (
            f"nœud inattendu au niveau module : {type(noeud).__name__}")
        if isinstance(noeud, ast.Expr):
            assert isinstance(noeud.value, ast.Constant), "une expression exécutée au niveau module"
        if isinstance(noeud, ast.Try):
            assert len(noeud.body) == 1 and isinstance(noeud.body[0], (ast.Import, ast.ImportFrom))
            assert len(noeud.handlers) == 1
            assert isinstance(noeud.handlers[0].type, ast.Name)
            assert noeud.handlers[0].type.id == "ImportError"
            assert not noeud.orelse and not noeud.finalbody
            for instruction in noeud.handlers[0].body:
                assert isinstance(instruction, (ast.Import, ast.ImportFrom))


# --- Le raccordement organe <-> module --------------------------------------


def _arbre_organe() -> ast.Module:
    return ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))


def _corps_sans_docstring(noeud: ast.FunctionDef) -> list[ast.stmt]:
    corps = list(noeud.body)
    if corps and isinstance(corps[0], ast.Expr) and isinstance(corps[0].value, ast.Constant):
        corps = corps[1:]
    return corps


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    """Échec si l'organe redéfinit une fonction déplacée.

    Une redéfinition dans l'organe masquerait le module en silence : le nom
    garderait une seconde implémentation, et la preuve d'équivalence ne porterait
    plus sur le code réellement exécuté.
    """
    redefinies = {
        noeud.name
        for noeud in _arbre_organe().body
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
        and noeud.name in FONCTIONS_DEPLACEES
    }
    assert redefinies == set(), (
        "l'organe redéfinit des fonctions déplacées : " + ", ".join(sorted(redefinies)))


def test_l_organe_reexporte_les_fonctions_deplacees_par_alias_du_module():
    alias: dict[str, str] = {}
    for noeud in _arbre_organe().body:
        if isinstance(noeud, ast.Assign) and len(noeud.targets) == 1:
            cible = noeud.targets[0]
            valeur = noeud.value
            if (isinstance(cible, ast.Name) and isinstance(valeur, ast.Attribute)
                    and isinstance(valeur.value, ast.Name)
                    and valeur.value.id == "tapis_simple_decision"):
                alias[cible.id] = valeur.attr
    manquantes = [nom for nom in FONCTIONS_DEPLACEES if alias.get(nom) != nom]
    assert manquantes == [], (
        "l'organe ne ré-exporte pas du module : " + ", ".join(manquantes))
    for nom in FONCTIONS_DEPLACEES:
        assert getattr(ts, nom) is getattr(decision, nom), nom


def test_les_enveloppes_de_l_organe_ne_sont_que_des_delegations_au_module():
    """Un corps qui réimplémenterait la décision échouerait ici."""
    fonctions = {
        noeud.name: noeud
        for noeud in _arbre_organe().body
        if isinstance(noeud, ast.FunctionDef)
    }
    for nom in FONCTIONS_ENVELOPPE:
        assert nom in fonctions, f"enveloppe absente de l'organe : {nom}"
        corps = _corps_sans_docstring(fonctions[nom])
        assert len(corps) == 1 and isinstance(corps[0], ast.Return), (
            f"l'enveloppe {nom} porte plus qu'une délégation : "
            + ", ".join(type(n).__name__ for n in corps))
        appel = corps[0].value
        assert isinstance(appel, ast.Call) and isinstance(appel.func, ast.Attribute), nom
        assert isinstance(appel.func.value, ast.Name), nom
        assert appel.func.value.id == "tapis_simple_decision", nom
        assert appel.func.attr == nom, nom


def test_ce_qui_reste_dans_l_organe_n_est_pas_dans_le_module():
    """``tirer`` (disque, réseau, horloge) et ``concentration`` restent dehors."""
    noms_module = {
        noeud.name for noeud in _arbre_du_module().body if isinstance(noeud, ast.FunctionDef)
    }
    noms_organe = {
        noeud.name for noeud in _arbre_organe().body if isinstance(noeud, ast.FunctionDef)
    }
    assert "tirer" in noms_organe and "tirer" not in noms_module
    assert "concentration" in noms_organe and "concentration" not in noms_module
    assert "maintenant_iso" in noms_organe and "maintenant_iso" not in noms_module


def test_l_organe_garde_l_horloge_pour_ordonner(monkeypatch):
    assert ts.ordonner([], {}, 1) == ([], [], [])
    with_clock = ts.ordonner([issue(1, "2026-07-01T00:00:00Z")], {}, 1)
    monkeypatch.setattr(ts, "maintenant_iso", lambda: MAINTENANT)
    fixed = ts.ordonner([issue(1, "2026-07-01T00:00:00Z")], {}, 1)
    assert fixed[0][0]["echeance"] == ts.echeance_de(issue(1, "2026-07-01T00:00:00Z"), {})
    assert with_clock[0][0]["numero"] == fixed[0][0]["numero"] == 1


def test_les_constantes_reexportees_ont_une_seule_source():
    for nom in ("DEPOT", "JAMAIS", "PAGE", "PAGES_REPLI", "CADENCE_MIN",
                "VIEILLE_JOURS", "CHAMP_PROCHAIN", "CHAMP_CADENCE",
                "CHAMP_RESTANTS", "LABEL_CONSOLIDATION"):
        assert getattr(ts, nom) == getattr(decision, nom), nom


def test_le_module_et_sa_suite_restent_sous_le_plafond_de_800_lignes():
    assert len(MODULE_PATH.read_text(encoding="utf-8").splitlines()) < 800
    assert len(Path(__file__).read_text(encoding="utf-8").splitlines()) < 800


# --- Le comportement du module ----------------------------------------------


def issue(n: int, cree: str, titre: str = "", labels=()) -> dict:
    return {"number": n, "title": titre or f"issue {n}", "createdAt": cree,
            "updatedAt": cree, "labels_noms": list(labels)}


def pr(n: int, fusion: str | None, titre: str = "x", corps: str = "",
       cree: str | None = None, maj: str | None = None, liens=()) -> dict:
    return {"number": n, "title": titre, "body": corps, "mergedAt": fusion,
            "createdAt": cree or (fusion or "2026-11-01T00:00:00Z"),
            "updatedAt": maj or fusion or cree or "2026-11-01T00:00:00Z",
            "closingIssuesReferences": {"nodes": [{"number": k} for k in liens]}}


def historique(*prs_fusionnees: dict) -> dict:
    etat = decision.historique_vide()
    for p in prs_fusionnees:
        decision.noter(etat, p, MAINTENANT, siege_de=lambda _pr: "siege-test")
    return etat


def ordre(liste):
    return [g["numero"] for g in liste]


def test_dates_du_tapis():
    assert decision.plus_jours("2026-11-10T00:00:00Z", 7) == "2026-11-17T00:00:00Z"
    assert decision.plus_jours("2026-11-30T08:00:00Z", -7) == "2026-11-23T00:00:00Z"
    assert decision.moins_heures("2026-11-30T08:00:00Z", 2) == "2026-11-30T06:00:00Z"
    assert decision.jours_entre("2026-11-20T08:00:00Z", "2026-11-30T08:00:00Z") == 10.0
    assert decision.jours_entre("2026-11-30T08:00:00Z", "2026-11-29T20:00:00Z") == -0.5


def test_predicats_d_issue():
    assert decision.est_conteneur(issue(1, "2026-01-01T00:00:00Z", titre="[EPIC] e"))
    assert decision.est_conteneur(issue(2, "2026-01-01T00:00:00Z", labels=["Epic"]))
    assert not decision.est_conteneur(issue(3, "2026-01-01T00:00:00Z", titre="EPICAGNE"))
    assert decision.est_consolidation(issue(4, "2026-01-01T00:00:00Z", labels=["consolidation"]))
    assert decision.est_consolidation(issue(5, "2026-01-01T00:00:00Z", labels=["Consolidation"]))
    assert not decision.est_consolidation(issue(6, "2026-01-01T00:00:00Z", labels=["pause"]))


def test_cibles_de_pr_suit_le_canon():
    p = {"number": 900, "title": "Add(notebooks,#29240): carnet",
         "body": "Closes #11\nfixed: #12\nResolves #13\nPart of #14\nvoir #15 et #16",
         "closingIssuesReferences": {"nodes": [{"number": 17}]}}
    assert decision.cibles_de_pr(p) == {29240, 11, 12, 13, 14, 17}
    assert decision.cibles_de_pr({"number": 900, "title": "Fix(x): rien",
                                  "body": "voir #19309"}) == set()
    assert decision.cibles_de_pr({"number": 900, "title": "Fix(x,#900): y", "body": "",
                                  "closingIssuesReferences": [{"number": 21}]}) == {21}


def test_noter_range_la_fusion_recente_et_ne_devine_pas_le_siege():
    etat = decision.historique_vide()
    appels: list[int] = []

    def siege(p):
        appels.append(p["number"])
        return "lane-x:CoursIA"

    decision.noter(etat, pr(900, "2026-11-28T00:00:00Z", titre="Add(x,#10): a"),
                   MAINTENANT, siege_de=siege)
    assert etat["par_issue"][10] == ["2026-11-28T00:00:00Z", 900]
    assert etat["recentes"][900] == ["2026-11-28T00:00:00Z", [10], "lane-x:CoursIA"]
    assert appels == [900]
    # une fusion hors de la fenetre de 7 jours avance par_issue mais n'entre pas dans recentes
    decision.noter(etat, pr(901, "2026-11-01T00:00:00Z", titre="Add(x,#10): b"),
                   MAINTENANT, siege_de=siege)
    assert etat["par_issue"][10] == ["2026-11-28T00:00:00Z", 900]
    assert 901 not in etat["recentes"] and appels == [900]
    # une PR non fusionnee n'ecrit rien et n'attribue aucun siege
    decision.noter(etat, pr(902, None, titre="Add(x,#10): c"), MAINTENANT, siege_de=siege)
    assert appels == [900] and 902 not in etat["recentes"]


def test_historique_exact_et_vide():
    etat = decision.historique_vide()
    assert etat == {"version": 2, "filigrane": None, "prs_lues": 0, "erreur": None,
                    "remontee": {"curseur": None, "jusqu_a": None, "complete": False},
                    "par_issue": {}, "recentes": {}}
    assert not decision.historique_exact(etat, issue(1, "2026-01-01T00:00:00Z"))
    etat["remontee"]["jusqu_a"] = "2026-10-01T00:00:00Z"
    assert decision.historique_exact(etat, issue(1, "2026-10-05T00:00:00Z"))
    assert not decision.historique_exact(etat, issue(2, "2026-09-05T00:00:00Z"))
    etat["remontee"]["complete"] = True
    assert decision.historique_exact(etat, issue(2, "2026-09-05T00:00:00Z"))


def test_attente_et_propagation_d_un_seul_niveau():
    etat = historique(pr(900, "2026-06-01T00:00:00Z", titre="Add(x,#11): a"),
                      pr(902, "2026-11-20T00:00:00Z", titre="Add(x,#13): c"))
    assert decision.attente(issue(11, "2026-01-10T00:00:00Z"), etat["par_issue"],
                            {12: 11, 13: 12}) == ("2026-06-01T00:00:00Z", 900)
    assert decision.attente(issue(12, "2026-01-10T00:00:00Z"), etat["par_issue"],
                            {12: 11}) == ("2026-01-10T00:00:00Z", None)


def test_echeance_et_cle_de_tri():
    servie = issue(31, "2026-09-01T00:00:00Z")
    par_issue = historique(pr(931, "2026-11-10T00:00:00Z", titre="Add(x,#31): a"))["par_issue"]
    assert decision.echeance_de(servie, par_issue) == "2026-11-17T00:00:00Z"
    assert decision.echeance_de(servie, par_issue, None, {"cadence": 21}) == "2026-12-01T00:00:00Z"
    assert decision.echeance_de(servie, par_issue, None,
                                {"cadence": 21, "prochain": "2026-12-10"}) == "2026-12-10T00:00:00Z"
    assert decision.echeance_de(issue(32, "2026-11-25T00:00:00Z"), {}) == "2026-12-02T00:00:00Z"
    assert decision.echeance({"prochain": "2026-11-20"}, "2026-11-10T08:00:00Z") == (
        "2026-11-20T00:00:00Z")
    assert decision.echeance({"prochain": "2026-11-20"}, "2026-11-21T08:00:00Z") is None
    assert decision.echeance(None, "2026-11-21T08:00:00Z") is None
    conso = issue(33, "2026-07-01T00:00:00Z", labels=["consolidation"])
    autre = issue(34, "2026-07-01T00:00:00Z")
    assert decision.cle_de_tri(conso, {}, None, {})[:2] == ("2026-07-08", 0)
    assert decision.cle_de_tri(autre, {}, None, {})[:2] == ("2026-07-08", 1)
    assert decision.cle_de_tri(conso, {}, None, {}) < decision.cle_de_tri(autre, {}, None, {})


def test_ordonner_attente_consolidation_et_retenue():
    issues = [issue(11, "2026-05-20T00:00:00Z"), issue(12, "2026-11-20T00:00:00Z"),
              issue(13, "2026-08-01T00:00:00Z")]
    etat = historique(pr(900, "2026-11-28T00:00:00Z", titre="Add(x,#11): a"),
                      pr(901, "2026-09-01T00:00:00Z", titre="Add(x,#13): b"))
    servis, _, _ = decision.ordonner(issues, etat["par_issue"], n=3, maintenant=MAINTENANT)
    assert ordre(servis) == [13, 12, 11]
    assert [g["source"] for g in servis] == ["PR #901", "creation", "PR #900"]

    issues = [issue(21, "2026-06-01T00:00:00Z"), issue(22, "2026-05-01T00:00:00Z"),
              issue(23, "2026-07-01T00:00:00Z", labels=["consolidation"]),
              issue(24, "2026-04-01T00:00:00Z")]
    jour = "2026-09-01T"
    etat = historique(pr(920, jour + "10:00:00Z", titre="Add(x,#21): a"),
                      pr(921, jour + "08:00:00Z", titre="Add(x,#22): b"),
                      pr(922, jour + "23:00:00Z", titre="Add(x,#23): c"),
                      pr(923, "2026-09-02T01:00:00Z", titre="Add(x,#24): d"))
    servis, _, _ = decision.ordonner(issues, etat["par_issue"], n=4, maintenant=MAINTENANT)
    assert ordre(servis) == [23, 22, 21, 24] and servis[0]["consolidation"]

    issues = [issue(n, f"2026-08-0{n}T00:00:00Z") for n in (1, 2, 3)]
    decisions = {2: {"prochain": "2026-11-20"}, 3: {"prochain": "2026-12-10"}}
    servis, _, retenues = decision.ordonner(issues, {}, n=3, decisions=decisions,
                                            maintenant=MAINTENANT)
    assert ordre(servis) == [1, 2] and retenues == [3]


def test_ordonner_cadence_conservative_et_conteneurs():
    lente, chaude = issue(61, "2026-09-01T00:00:00Z"), issue(62, "2026-09-01T00:00:00Z")
    par_issue = historique(pr(961, "2026-11-22T00:00:00Z", titre="Add(x,#61): l"),
                           pr(962, "2026-11-22T00:00:00Z", titre="Add(x,#62): c"))["par_issue"]
    sans = decision.ordonner([lente, chaude], par_issue, 2, maintenant=MAINTENANT)[0]
    avec = decision.ordonner([lente, chaude], par_issue, 2, decisions={61: {"cadence": 21}},
                             maintenant=MAINTENANT)[0]
    assert ordre(sans) == [61, 62] and ordre(avec) == [62, 61]
    assert avec[0]["echue"] is True and avec[1]["echue"] is False

    epiques = [issue(n, f"2026-07-{n:02d}T00:00:00Z", titre=f"[EPIC] e{n}") for n in range(1, 6)]
    grains = [issue(n, f"2026-08-{n - 9:02d}T00:00:00Z") for n in range(10, 13)]
    servis, conteneurs, _ = decision.ordonner(epiques + grains, {}, n=2, n_conteneurs=3,
                                              maintenant=MAINTENANT)
    assert ordre(servis) == [10, 11] and ordre(conteneurs) == [1, 2, 3]


def test_ordonner_parents_prs_ouvertes_et_exact():
    issues = [issue(11, "2026-01-10T00:00:00Z"), issue(12, "2026-02-10T00:00:00Z"),
              issue(13, "2026-06-15T00:00:00Z")]
    etat = historique(pr(900, "2026-06-01T00:00:00Z", titre="Add(x,#11): a"),
                      pr(901, "2026-11-28T00:00:00Z", titre="Add(x,#12): b"))
    ouvertes = [pr(950, None, titre="Add(x,#12): en revue"),
                pr(951, None, titre="Add(x,#12): bis"), pr(952, None, titre="Add(x,#13): c")]
    servis, _, _ = decision.ordonner(
        issues, etat["par_issue"], n=3, maintenant=MAINTENANT, parents={12: 11},
        prs_ouvertes=decision.index_prs_ouvertes(ouvertes),
        exact=lambda it: it["number"] == 13)
    assert ordre(servis) == [13, 11, 12]
    assert servis[0]["prs_ouvertes"] == [952] and servis[0]["historique_exact"] is True
    assert servis[1]["source"] == "PR #901" and servis[1]["historique_exact"] is False
    assert servis[2]["prs_ouvertes"] == [950, 951]
    assert decision.index_prs_ouvertes(ouvertes) == {12: [950, 951], 13: [952]}


def test_ordonner_exige_maintenant():
    import pytest
    with pytest.raises(ValueError, match="maintenant"):
        decision.ordonner([], {}, 1)
    with pytest.raises(ValueError, match="maintenant"):
        decision.ordonner([], {}, 1, maintenant="")


def test_decisions_des_items_et_garde_du_tampon():
    noeuds = [
        {"content": {"number": 7, "repository": {"nameWithOwner": "jsboige/CoursIA"}},
         "fieldValues": {"nodes": [
             {"date": "2026-12-05", "field": {"name": "Prochain tirage"}},
             {"number": 14.0, "field": {"name": "Cadence (j)"}},
             {"number": 3.0, "field": {"name": "Grains restants"}}, {}]}},
        {"content": {"number": 8, "repository": {"nameWithOwner": "autre/depot"}},
         "fieldValues": {"nodes": [{"date": "2026-12-01", "field": {"name": "Prochain tirage"}}]}},
    ]
    assert decision.decisions_des_items(noeuds) == {
        7: {"prochain": "2026-12-05", "cadence": 14, "restants": 3}}
    assert decision.verifier_decision(None, 3, False, MAINTENANT)
    assert decision.verifier_decision("2026-12-02", None, False, MAINTENANT)
    assert decision.verifier_decision(None, 3, True, MAINTENANT) is None
    assert decision.verifier_decision("2026-12-08", 14, False, MAINTENANT) is None
    assert decision.verifier_decision(decision.JAMAIS, None, False, MAINTENANT) is None


def _lecteur(prs: list[dict], appels: list | None = None, panne=None, erreur=ValueError):
    def lire(ordre_, curseur, taille):
        if appels is not None:
            appels.append((ordre_, curseur, taille))
        if panne and panne(ordre_, taille):
            raise erreur("HTTP 502")
        cle = "updatedAt" if ordre_ == "UPDATED_AT" else "createdAt"
        tri = sorted((p for p in prs if p.get("mergedAt")), key=lambda p: p[cle], reverse=True)
        debut = int(curseur or 0)
        page = tri[debut:debut + taille]
        fin = debut + len(page)
        return page, {"hasNextPage": fin < len(tri), "endCursor": str(fin)}
    return lire


def test_mettre_a_jour_remontee_filigrane_et_siege():
    prs = [pr(900 + k, f"2026-11-{28 + k:02d}T00:00:00Z", titre=f"Add(x,#{10 + k}): p")
           for k in range(3)]
    etat = decision.historique_vide()
    appels: list = []
    pages = decision.mettre_a_jour(
        etat, _lecteur(prs, appels), "2026-05-01T00:00:00Z", MAINTENANT,
        siege_de=lambda p: f"siege-{p['number']}")
    assert pages == 2 and [a[0] for a in appels] == ["UPDATED_AT", "CREATED_AT"]
    assert etat["remontee"]["complete"] and etat["erreur"] is None
    assert etat["filigrane"] == max(p["updatedAt"] for p in prs)
    assert etat["recentes"][900] == ["2026-11-28T00:00:00Z", [10], "siege-900"]
    assert etat["recentes"][901][2] == "siege-901"


def test_mettre_a_jour_replie_la_taille_et_garde_les_erreurs_injectees():
    prs = [pr(900 + k, f"2026-11-{10 + k:02d}T00:00:00Z", titre=f"Add(x,#{10 + k}): p")
           for k in range(3)]
    appels: list = []
    etat = decision.historique_vide()
    decision.mettre_a_jour(
        etat, _lecteur(prs, appels, panne=lambda o, t: t == decision.PAGE),
        "2026-05-01T00:00:00Z", MAINTENANT, siege_de=lambda p: "s")
    assert appels[0][2] == decision.PAGE and appels[1][2] == decision.PAGES_REPLI[0]
    assert etat["remontee"]["complete"] and etat["erreur"] is None

    # le type d'erreur est injecte par l'organe : un RuntimeError leve par le
    # lecteur n'est replie que si l'appelant l'a declare
    etat = decision.historique_vide()
    decision.mettre_a_jour(
        etat, _lecteur(prs, panne=lambda o, t: True, erreur=RuntimeError),
        "2026-05-01T00:00:00Z", MAINTENANT, siege_de=lambda p: "s",
        erreurs=(RuntimeError,))
    assert etat["erreur"] is not None


def test_mettre_a_jour_une_panne_se_note_sans_lever_et_le_sauve_appelle():
    etat = decision.historique_vide()
    pages = decision.mettre_a_jour(
        etat, _lecteur([], panne=lambda o, t: True), "2026-05-01T00:00:00Z", MAINTENANT,
        siege_de=lambda p: "s")
    assert pages == 0 and "illisible" in etat["erreur"] and not etat["remontee"]["complete"]

    # 1 page UPDATED_AT puis des pages CREATED_AT sans fin : le sauveur est
    # appele tous les SAUVER_TOUTES pages (page 20 comprise)
    vus: list[int] = []
    etat = decision.historique_vide()
    compteur = {"n": 899}

    def lire(ordre_, curseur, taille):
        if ordre_ == "UPDATED_AT":
            return [], {"hasNextPage": False, "endCursor": None}
        compteur["n"] += 1
        p = pr(compteur["n"], "2026-11-28T00:00:00Z", titre=f"Add(x,#{compteur['n']}): p")
        return [p], {"hasNextPage": True, "endCursor": str(compteur["n"])}

    pages = decision.mettre_a_jour(
        etat, lire, "2026-05-01T00:00:00Z", MAINTENANT, pages_max=21,
        sauver=lambda e: vus.append(e["prs_lues"]), siege_de=lambda p: "s")
    assert pages == 21 and len(vus) == 1 and vus[0] == 19
    assert not etat["remontee"]["complete"]


def test_couverture_avec_mesure_injectee_et_organe():
    etat = historique(pr(901, "2026-11-28T00:00:00Z", titre="Add(x,#12): b"))
    servables = [issue(11, "2026-01-10T00:00:00Z"), issue(12, "2026-02-10T00:00:00Z"),
                 issue(13, "2026-11-25T00:00:00Z")]
    grains = [{"creee": "2026-11-29T00:00:00Z", "numero": 13}]
    decisions = {13: {"cadence": 3}, 12: {"cadence": 14}}
    c = decision.couverture(
        servables, etat, [11], grains, decisions, MAINTENANT, parents={12: 11},
        concentration=lambda e, m, parents=None: {"marque": m, "parents": parents})
    assert c["actives"] == 2 and c["retenues"] == 1
    assert c["sans_pr_effective"] == 1 and c["attente_plus_de_14j"] == 0
    assert c["plus_longue_attente"] == {"numero": 13, "depuis": "2026-11-25T00:00:00Z",
                                        "source": "creation"}
    assert c["grains_crees_depuis_14j"] == 1 and c["grains"] == 1
    assert c["historique"] == {"complet": False, "jusqu_a": None, "filigrane": None,
                               "prs_lues": 0, "erreur": None, "non_exactes": 2}
    assert c["monoculture"] == {"marque": MAINTENANT, "parents": {12: 11}}
    assert c["decisions"] == 2 and c["cadences_sous_7j"] == [13]
    # l'organe fournit sa concentration a la couverture du module
    via_organe = ts.couverture(servables, etat, [11], grains, decisions, MAINTENANT,
                               parents={12: 11})
    assert via_organe["monoculture"] == ts.concentration(etat, MAINTENANT, parents={12: 11})
