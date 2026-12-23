#!/usr/bin/env python3
"""La COUCHE DE DÉTECTION des récurrences de famille (#26364, tranche T7).

scripts/coordination/family_recurrence_detect.py porte la part qui DÉCIDE de
l'organe scripts/coordination/detect_family_recurrence.py : clés de famille,
clé primaire, signaux de soutien, hôte d'une famille, récurrences, table de
consolidation, statut du pool. Le module reçoit des issues et des noms
d'organes déjà lus et rend des structures ; il est PUR (ni disque, ni réseau,
ni horloge, ni journal, ni sortie) et n'importe jamais l'organe.

Ce fichier vérifie quatre choses :

- le CONTRAT DE PURETÉ, sur l'ARBRE SYNTAXTIQUE du module, avec un témoin
  négatif qui prouve que le détecteur mord ;
- le COMPORTEMENT du module, cas par cas ;
- le RACCORDEMENT : l'organe importe les fonctions déplacées et n'en
  redéfinit aucune (un test échoue si l'organe en redéfinit une) ; ses
  enveloppes impures detect et _parse_ts délèguent au module ;
- la SORTIE du module hors de l'organe : les lectures impures (inventaire
  disque, pour du contrôle, horloge) restent dans l'organe.

Run: python -m pytest scripts/tests/test_family_recurrence_detect.py -q
"""
from __future__ import annotations

import ast
import importlib.util
import inspect
import sys
from datetime import datetime, timezone
from pathlib import Path

import pytest

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent
COORD = SCRIPTS / "coordination"
MODULE_PATH = COORD / "family_recurrence_detect.py"
ORGANE_PATH = COORD / "detect_family_recurrence.py"

for _dossier in (SCRIPTS, COORD):
    if str(_dossier) not in sys.path:
        sys.path.insert(0, str(_dossier))

import family_recurrence_detect as frd  # noqa: E402

_spec = importlib.util.spec_from_file_location(
    "detect_family_recurrence_t7_139", ORGANE_PATH)
assert _spec and _spec.loader, f"impossible de charger {ORGANE_PATH}"
organe = importlib.util.module_from_spec(_spec)
sys.modules["detect_family_recurrence_t7_139"] = organe
_spec.loader.exec_module(organe)

NOW = datetime(2026, 11, 4, 12, 0, tzinfo=timezone.utc)

FONCTIONS_DEPLACEES = (
    "title_skeleton", "family_keys", "primary_key", "supporting_keys",
    "_is_container", "_is_audit_partition", "declared_parent", "_names_family",
    "_gathered_siblings", "_host_rank", "_host_score", "family_table",
    "delivered_candidates", "_pool_status",
)
CLASSES_DEPLACEES = ("Issue", "Recurrence")
ENVELOPPES_HORLOGE = ("detect", "_parse_ts")
IMPUTES_RESTEES = ("organ_inventory", "_pour_control", "_now")


def _issue(number, title, body="", created="2026-11-02T10:00:00Z", labels=None):
    return frd.Issue(number=number, title=title, body=body, createdAt=created,
                     labels=list(labels or []))


# --- Le CONTRAT DE PURETÉ, sur l'arbre syntaxique ---------------------------

MODULES_AUTORISES = {
    "__future__", "re", "collections", "dataclasses", "datetime",
    "issue_containers",
}
APPELS_INTERDITS = {
    "open", "print", "exec", "eval", "compile", "input", "sleep", "system",
    "run", "Popen", "urlopen", "urlretrieve", "getLogger", "read_text",
    "write_text", "read_bytes", "write_bytes", "mkdir", "unlink", "rmtree",
    "remove", "rename", "now", "utcnow", "today", "time", "monotonic",
    "perf_counter", "exit", "SystemExit", "getenv", "environ", "read",
    "write", "chdir", "listdir", "rglob", "glob", "is_dir", "is_file",
}


def _violations(source: str) -> list[str]:
    """Les fautes de pureté d'un texte source, sur son ARBRE SYNTAXTIQUE."""
    arbre = ast.parse(source)
    fautes: list[str] = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine not in MODULES_AUTORISES:
                    fautes.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine not in MODULES_AUTORISES:
                fautes.append(f"import {noeud.module}")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            base = nom.rsplit(".", 1)[-1]
            if nom == "re.compile":
                continue
            if nom in APPELS_INTERDITS or base in APPELS_INTERDITS:
                fautes.append(f"appel {nom}()")
        elif isinstance(noeud, ast.Attribute):
            if isinstance(noeud.value, ast.Name):
                if noeud.value.id in {"os", "sys", "subprocess", "socket",
                                      "pathlib", "io", "logging", "time"}:
                    fautes.append(f"acces {noeud.value.id}.{noeud.attr}")
    permis = (ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign,
              ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            constante = (isinstance(noeud.value, ast.Constant)
                         and isinstance(noeud.value.value, str))
            if not constante:
                fautes.append(f"effet au niveau module (ligne {noeud.lineno})")
        elif not isinstance(noeud, permis):
            fautes.append(f"noeud inattendu au niveau module (ligne {noeud.lineno})")
    return fautes


def test_le_module_ne_parle_a_personne():
    """Ni réseau, ni horloge, ni disque, ni journal, ni print -- sur l'arbre."""
    fautes = _violations(MODULE_PATH.read_text(encoding="utf-8"))
    assert not fautes, "le module n'est plus pur : " + ", ".join(fautes)


def test_le_module_n_importe_jamais_l_organe():
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "detect_family_recurrence" not in alias.name
        if isinstance(noeud, ast.ImportFrom):
            assert "detect_family_recurrence" not in (noeud.module or "")


def test_le_module_ne_tient_aucun_etat_global_mutable():
    for noeud in ast.parse(MODULE_PATH.read_text(encoding="utf-8")).body:
        if isinstance(noeud, ast.Assign):
            for cible in noeud.targets:
                assert not isinstance(cible, ast.Name) or cible.id.isupper(), (
                    f"le module tient un état global : {cible.id}")


def test_le_detecteur_de_purete_mord():
    """TÉMOIN NÉGATIF : le détecteur voit une faute quand il y en a une."""
    fautes = _violations(
        "import subprocess\n"
        "import time\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    return datetime.now(timezone.utc)\n"
        "def c():\n"
        "    subprocess.run([])\n"
        "print('au niveau module')\n"
    )
    for attendu in ("import subprocess", "import time", "appel open()",
                    "appel datetime.now()", "acces subprocess.run",
                    "effet au niveau module"):
        assert any(attendu in faute for faute in fautes), (attendu, fautes)


def test_detect_exige_un_horodatage_fourni_par_l_appelant():
    """Le module ne lit jamais l'horloge : now est un paramètre requis."""
    sig = inspect.signature(frd.detect)
    assert sig.parameters["now"].default is inspect.Parameter.empty
    with pytest.raises(TypeError):
        frd.detect([], set())


# --- Issue et Recurrence ----------------------------------------------------

def test_issue_from_gh_dict_normalise_les_champs():
    issue = frd.Issue.from_gh_dict({
        "number": "42", "title": "  check_a.py : cas  ",
        "body": "corps", "createdAt": "2026-11-02T10:00:00Z",
        "labels": [{"name": "bug"}, {"name": ""}, {"name": "candidate-delivered"}],
    })
    assert issue.number == 42
    assert issue.title == "check_a.py : cas"
    assert issue.labels == ["bug", "candidate-delivered"]
    issue2 = frd.Issue.from_gh_dict({"number": 7, "title": "x", "labels": ["a", ""]})
    assert issue2.labels == ["a"]
    assert issue2.body == "" and issue2.createdAt == ""
    assert issue.text == "check_a.py : cas\ncorps"
    assert issue2.text == "x\n"


def test_recurrence_confidence_classe_les_quatre_etats():
    def rec(**kw):
        base = dict(issue=2, host=1, signal="organ", detail="check_a.py",
                    shared=1, host_score=4, names_family=True, group_size=2,
                    title="check_a.py : cas", one_line="#2 — check_a.py : cas")
        base.update(kw)
        return frd.Recurrence(**base)

    assert rec().confidence == "forte"
    assert rec(declared_parent=1).confidence == "filiation_confirmee"
    assert rec(declared_parent=9).confidence == "a_arbitrer"
    assert rec(host_score=3).confidence == "faible"
    assert rec(names_family=False).confidence == "faible"
    assert rec(host_score=3, declared_parent=9).confidence == "faible"


def test_recurrence_as_dict_ordonne_les_cles():
    r = frd.Recurrence(issue=2, host=1, signal="organ", detail="check_a.py",
                       shared=2, host_score=4, names_family=True, group_size=3,
                       title="t", one_line="#2 — t", declared_parent=None)
    assert list(r.as_dict()) == [
        "issue", "host", "signal", "detail", "shared", "host_score",
        "names_family", "group_size", "confidence", "declared_parent",
        "title", "one_line",
    ]
    assert r.as_dict()["confidence"] == "forte"


# --- Les clés et les prédicats ----------------------------------------------

def test_title_skeleton_retire_le_bruit():
    assert frd.title_skeleton("Fix(lean,#21001): le lac ne compile pas") == (
        "fix lean #n le lac ne compile pas")
    assert frd.title_skeleton("  ") == ""
    assert frd.title_skeleton("\x60scan_x.py\x60 cas #12 \"citation\" 'autre'") == (
        "cas #n")


def test_family_keys_organe_et_gabarit():
    issue = _issue(1, "check_a.py : faux positif", body="voir paths/check_b.py")
    cles = frd.family_keys(issue, {"check_a.py", "check_b.py"})
    assert cles == {"organ:check_a.py", "organ:check_b.py",
                    "title:check_a py faux positif"}
    assert frd.family_keys(issue, set()) == {"title:check_a py faux positif"}


def test_family_keys_ignore_un_script_hors_depot_et_un_titre_court():
    issue = _issue(1, "life.py", body="life.py")
    assert frd.family_keys(issue, {"check_a.py"}) == set()


def test_family_keys_exclut_une_partition_audit_sur_les_deux_routes():
    partition = _issue(300, "[Audit #17073] Serie Lean — partition Hermes",
                       body="check_a.py")
    assert frd.family_keys(partition, {"check_a.py"}) == set()


def test_primary_key_priorite_titre_puis_corps_puis_gabarit():
    organs = {"check_a.py", "check_b.py"}
    titre = _issue(1, "check_b.py : cas", body="check_a.py aussi")
    assert frd.primary_key(titre, organs) == "organ:check_b.py"
    corps = _issue(2, "un titre ordinaire", body="check_b.py puis check_a.py")
    assert frd.primary_key(corps, organs) == "organ:check_b.py"
    gabarit = _issue(3, "Fix(lean,#21001): le lac ne compile pas", body="rien")
    assert frd.primary_key(gabarit, organs) == (
        "title:fix lean #n le lac ne compile pas")
    court = _issue(4, "court", body="rien")
    assert frd.primary_key(court, organs) is None
    partition = _issue(5, "[Audit #17073] Serie Lean — partition Hermes",
                       body="check_a.py")
    assert frd.primary_key(partition, organs) is None


def test_supporting_keys_rend_les_series_citees():
    issue = _issue(1, "t", body="MyIA.AI.Notebooks/SymbolicAI/a.ipynb "
                                 "MyIA.AI.Notebooks/SymbolicAI/b.ipynb "
                                 "MyIA.AI.Notebooks/GameTheory/c.ipynb")
    assert frd.supporting_keys(issue) == {
        "series:SymbolicAI", "series:GameTheory"}


def test_is_audit_partition_reconnait_le_marqueur_pas_le_gabarit():
    assert frd._is_audit_partition(
        _issue(1, "[Audit #17073] Serie Lean — partition Hermes"))
    assert frd._is_audit_partition(_issue(2, "  [audit #12] autre"))
    assert not frd._is_audit_partition(
        _issue(3, "Serie Lean — partition Hermes"))
    assert not frd._is_audit_partition(
        _issue(4, "Un audit sans marqueur"))


def test_is_container_lit_le_predicat_partage():
    assert frd._is_container(_issue(1, "[EPIC] grand projet"))
    assert frd._is_container(_issue(2, "Serie — partition Hermes"))
    tache = "- [ ] #12\n- [x] #34\n"
    assert frd._is_container(_issue(3, "tache", body=tache))
    assert not frd._is_container(_issue(4, "cas ordinaire", body="texte"))


def test_declared_parent_lit_le_preambule_et_ignore_soi_meme():
    assert frd.declared_parent(_issue(1, "t", body="Part of #102")) == 102
    assert frd.declared_parent(_issue(1, "t", body="parent: **#55**")) == 55
    assert frd.declared_parent(_issue(1, "t", body="Récurrence de #77")) == 77
    assert frd.declared_parent(_issue(1, "t", body="filiation de #88")) == 88
    assert frd.declared_parent(_issue(1, "t", body="Part of #1")) is None
    assert frd.declared_parent(_issue(1, "t", body="rien")) is None
    assert frd.declared_parent(
        _issue(1, "t", body=("x" * 1300) + " Part of #99")) is None


def test_names_family_distingue_about_et_using():
    key = "organ:check_a.py"
    assert frd._names_family(_issue(1, "check_a.py : cas"), "organ", "check_a.py")
    assert frd._names_family(_issue(1, "check_a sans extension"), "organ",
                             "check_a.py")
    assert frd._names_family(_issue(1, "Organe #22910 : cas"), "organ",
                             "check_a.py")
    assert frd._names_family(_issue(1, "voir #100 et #101"), "organ",
                             "check_a.py", {100, 101})
    assert not frd._names_family(_issue(1, "un carnet cite l organe",
                                        body="check_a.py"), "organ", "check_a.py")
    assert frd._names_family(_issue(1, "gabarit"), "title", "gabarit")


def test_gathered_siblings_compte_les_freres_sans_soi_meme():
    issue = _issue(100, "t", body="voir #100 #101 #102 #102 et #999")
    assert frd._gathered_siblings(issue, {100, 101, 102, 300}) == 2
    assert frd._gathered_siblings(_issue(100, "t", body="voir #101"), {100, 101}) == 1


def test_host_rank_est_lexicographique():
    key = "organ:check_a.py"
    groupes = {100, 200, 300, 400}
    rassembleur = _issue(400, "Tapis : refondre", body="- [ ] #100\n- [x] #200\n",
                         created="2026-11-01T10:00:00Z")
    nommant = _issue(300, "check_a.py : cas", created="2026-11-02T10:00:00Z")
    conteneur = _issue(200, "[EPIC] chantier", created="2026-10-01T10:00:00Z")
    ordinaire = _issue(100, "un titre", created="2026-09-01T10:00:00Z")
    rangs = {i.number: frd._host_rank(i, key, groupes)
             for i in (rassembleur, nommant, conteneur, ordinaire)}
    assert rangs[400] < rangs[300] < rangs[200] < rangs[100]


def test_host_score_recompense_nommer_et_conteneur():
    key = "organ:check_a.py"
    assert frd._host_score(_issue(1, "check_a.py : cas"), key) == 4
    assert frd._host_score(_issue(1, "Organe #22910 : cas"), key) == 4
    assert frd._host_score(_issue(1, "cas ordinaire", body="check_a.py"), key) == 0
    assert frd._host_score(_issue(1, "[EPIC] chantier", body="check_a.py"), key) == 1


# --- detect, family_table, delivered_candidates, statut du pool -------------

def test_detect_classe_les_quatre_confiances():
    organs = {"check_a.py"}
    base = [
        _issue(100, "check_a.py : le cas de reference", body="check_a.py",
               created="2026-10-30T10:00:00Z"),
    ]
    forte = frd.detect(base + [
        _issue(101, "check_a.py : faux positif", body="check_a.py")],
        organs, now=NOW)
    assert len(forte) == 1 and forte[0].confidence == "forte"
    assert (forte[0].issue, forte[0].host) == (101, 100)

    faible = frd.detect(base + [
        _issue(102, "un autre sujet", body="check_a.py")], organs, now=NOW)
    assert len(faible) == 1 and faible[0].confidence == "faible"

    arbitrer = frd.detect(base + [
        _issue(103, "check_a.py : cas", body="check_a.py\n\nPart of #999")],
        organs, now=NOW)
    assert arbitrer[0].confidence == "a_arbitrer"
    assert arbitrer[0].declared_parent == 999

    confirmee = frd.detect(base + [
        _issue(104, "check_a.py : cas", body="check_a.py\n\nPart of #100")],
        organs, now=NOW)
    assert confirmee[0].confidence == "filiation_confirmee"


def test_detect_ne_garde_que_les_recurrences_recentes():
    organs = {"check_a.py"}
    vieux = [
        _issue(1, "check_a.py : reference", body="check_a.py",
               created="2026-09-01T10:00:00Z"),
        _issue(2, "check_a.py : ancien cas", body="check_a.py",
               created="2026-09-02T10:00:00Z"),
    ]
    assert frd.detect(vieux, organs, now=NOW) == []
    recent = _issue(3, "check_a.py : nouveau cas", body="check_a.py",
                    created="2026-11-02T10:00:00Z")
    resultat = frd.detect(vieux + [recent], organs, window_days=14, now=NOW)
    assert len(resultat) == 1
    assert (resultat[0].issue, resultat[0].host) == (3, 1)


def test_detect_exclut_les_livrees_et_les_partitions_audit():
    organs = {"check_a.py"}
    issues = [
        _issue(100, "check_a.py : reference", body="check_a.py",
               created="2026-10-30T10:00:00Z"),
        _issue(101, "check_a.py : deja livre", body="check_a.py",
               labels=["candidate-delivered"]),
        _issue(300, "[Audit #17073] Serie Lean — partition Hermes",
               body="check_a.py", created="2026-10-05T10:00:00Z"),
    ]
    resultat = frd.detect(issues, organs, now=NOW)
    assert resultat == []
    table = frd.family_table(issues, organs)
    assert len(table) == 1 and table[0]["host"] == 100
    assert table[0]["n_open"] == 1 and table[0]["members"] == []


def test_detect_gere_un_horodatage_illisible_comme_recent():
    organs = {"check_a.py"}
    issues = [
        _issue(100, "check_a.py : reference", body="check_a.py",
               created="2026-10-30T10:00:00Z"),
        _issue(101, "check_a.py : cas", body="check_a.py",
               created="date illisible"),
    ]
    resultat = frd.detect(issues, organs, now=NOW)
    assert len(resultat) == 1 and resultat[0].issue == 101


def test_detect_trie_par_hote_puis_par_numero():
    organs = {"check_a.py", "check_b.py"}
    issues = [
        _issue(10, "check_a.py : ref", body="check_a.py",
               created="2026-10-30T10:00:00Z"),
        _issue(20, "check_b.py : ref", body="check_b.py",
               created="2026-10-29T10:00:00Z"),
        _issue(21, "check_b.py : cas", body="check_b.py"),
        _issue(11, "check_a.py : cas", body="check_a.py"),
    ]
    resultat = frd.detect(issues, organs, now=NOW)
    assert [(r.host, r.issue) for r in resultat] == [(10, 11), (20, 21)]


def test_family_table_est_une_partition_et_trie_les_membres():
    organs = {"check_a.py", "check_b.py"}
    issues = [
        _issue(100, "check_a.py : reference", body="check_a.py",
               created="2026-10-01T10:00:00Z"),
        _issue(102, "check_a.py : autre", body="check_a.py",
               created="2026-10-29T10:00:00Z"),
        _issue(101, "check_a.py : cas", body="check_a.py",
               created="2026-10-28T10:00:00Z"),
        _issue(200, "check_b.py : reference", body="check_b.py"),
        _issue(300, "check_a.py : livree", body="check_a.py",
               labels=["candidate-delivered"]),
    ]
    table = frd.family_table(issues, organs)
    vus = []
    for row in table:
        vus.append(row["host"])
        vus.extend(m["issue"] for m in row["members"])
    assert sorted(vus) == [100, 101, 102, 200]
    assert len(vus) == len(set(vus))
    row_a = next(row for row in table if row["host"] == 100)
    assert row_a["key"] == "organ:check_a.py"
    assert row_a["n_open"] == 3
    assert [m["issue"] for m in row_a["members"]] == [101, 102]
    assert frd.delivered_candidates(issues) == [
        {"issue": 300, "title": "check_a.py : livree"}]


def test_pool_status_rend_le_departage_et_la_completude():
    assert frd._pool_status(400, 596) == (196, False)
    assert frd._pool_status(596, 596) == (0, True)
    assert frd._pool_status(10, None) == (None, None)


def test_parse_ts_rend_le_repli_si_la_date_est_illisible():
    assert frd._parse_ts("2026-11-02T10:00:00Z", NOW) == datetime(
        2026, 11, 2, 10, tzinfo=timezone.utc)
    assert frd._parse_ts("pas une date", NOW) is NOW


# --- Le raccordement organe <-> module --------------------------------------

def _arbre_organe() -> ast.Module:
    return ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))


def _defs_organe() -> dict:
    return {noeud.name: noeud for noeud in _arbre_organe().body
            if isinstance(noeud, ast.FunctionDef)}


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    """Échec si l'organe redéfinit une fonction déplacée vers le module."""
    definies = set(_defs_organe())
    redefinies = definies & set(FONCTIONS_DEPLACEES)
    assert redefinies == set(), (
        "l'organe redéfinit des fonctions déplacées : "
        + ", ".join(sorted(redefinies)))
    classes = {noeud.name for noeud in _arbre_organe().body
               if isinstance(noeud, ast.ClassDef)}
    redefinies_cls = classes & set(CLASSES_DEPLACEES)
    assert redefinies_cls == set(), (
        "l'organe redéfinit des classes déplacées : "
        + ", ".join(sorted(redefinies_cls)))


def test_l_organe_importe_toutes_les_fonctions_deplacees():
    importees: set[str] = set()
    for noeud in _arbre_organe().body:
        if isinstance(noeud, ast.ImportFrom) and (
                noeud.module == "family_recurrence_detect"):
            importees.update(alias.name for alias in noeud.names)
    manquantes = (set(FONCTIONS_DEPLACEES) | set(CLASSES_DEPLACEES)) - importees
    assert manquantes == set(), (
        "l'organe n'importe pas du module : " + ", ".join(sorted(manquantes)))


def test_l_organe_expose_les_memes_objets_que_le_module():
    for nom in FONCTIONS_DEPLACEES + CLASSES_DEPLACEES:
        assert hasattr(organe, nom), nom
        assert getattr(organe, nom) is getattr(frd, nom), nom
    assert organe._TITLE_NOISE_RES == frd._TITLE_NOISE_RES
    assert organe._MIN_SKELETON_CHARS == frd._MIN_SKELETON_CHARS


def test_les_enveloppes_impures_de_l_organe_deleguent_au_module():
    defs = _defs_organe()
    attendus = {"detect": "_detect_pur", "_parse_ts": "_parse_ts_pur"}
    for nom, cible in attendus.items():
        corps = [s for s in defs[nom].body if isinstance(s, ast.Return)]
        assert len(corps) == 1, f"{nom} doit n'avoir qu'un seul retour"
        appel = corps[0].value
        assert isinstance(appel, ast.Call)
        assert isinstance(appel.func, ast.Name) and appel.func.id == cible, (
            f"{nom} doit déléguer au cœur pur {cible}")


def test_les_enveloppes_de_l_organe_fournissent_l_horloge(monkeypatch):
    monkeypatch.setattr(organe, "_now", lambda: NOW)
    issues = [
        _issue(100, "check_a.py : reference", body="check_a.py",
               created="2026-10-30T10:00:00Z"),
        _issue(101, "check_a.py : cas", body="check_a.py"),
    ]
    assert organe.detect(issues, {"check_a.py"}) == frd.detect(
        issues, {"check_a.py"}, now=NOW)
    assert organe._parse_ts("illisible") == NOW
    assert organe._parse_ts("2026-11-02T10:00:00Z") == datetime(
        2026, 11, 2, 10, tzinfo=timezone.utc)


def test_les_lectures_impures_restent_dans_l_organe():
    for nom in IMPUTES_RESTEES:
        assert nom in _defs_organe(), nom
        assert not hasattr(frd, nom), f"le module ne doit pas porter {nom}"
    assert "main" in _defs_organe()
    assert "_gh_issue_list" in _defs_organe()
    assert "_gh_issue_view" in _defs_organe()
    assert "_open_issue_total" in _defs_organe()
