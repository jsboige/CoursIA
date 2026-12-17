"""Tests de la couche de décision de la saturation des séries (#26364, T7).

`scripts/coordination/series_saturation_decision.py` est la COUCHE DE DÉCISION
de l'organe `scripts/coordination/series_saturation.py` : elle reçoit des
textes et des structures DÉJÀ lues et rend des structures. Ce module ne parle
à PERSONNE — ni disque, ni réseau, ni horloge, ni journal, ni code de sortie ;
un contrôle le vérifie sur son ARBRE SYNTAXTIQUE, avec son témoin négatif.
"""
from __future__ import annotations

import ast
import datetime as dt
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
COORD_DIR = REPO_ROOT / "scripts" / "coordination"
CI_DIR = REPO_ROOT / "scripts" / "ci"
sys.path.insert(0, str(CI_DIR))
sys.path.insert(0, str(COORD_DIR))

import series_saturation as ss  # noqa: E402
import series_saturation_decision as ssd  # noqa: E402
from gh_payload_cache import cache_key  # noqa: E402

MODULE_PATH = COORD_DIR / "series_saturation_decision.py"
ORGANE_PATH = COORD_DIR / "series_saturation.py"

NOMS_DEPLACES = (
    "measure_delivery", "saturation", "family_from_text", "resolve_family",
    "zone_umbrellas", "enrich_parent_families", "zone_balance", "parent_issue",
    "last_delivery_per_issue", "cited_issues", "_is_distinctive", "polarity",
    "_informative", "delivery_factor", "is_area_umbrella", "zone_verdict",
    "_rest_slice_key", "family_of", "is_runaway", "_is_series",
)

ZONE = "MyIA.AI.Notebooks/GenAI/Texte"
AUTRE = "MyIA.AI.Notebooks/Search/Part4-Metaheuristics"
SANS_SERIE = "scripts/coordination"


# --- parent_issue
def test_parent_issue_forme_structurelle():
    assert ssd.parent_issue("Enfant de l'Epic #12373") == 12373
    assert ssd.parent_issue("Paire 9/9 de l'EPIC #12373") == 12373


def test_parent_issue_declaration_nue_en_tete_de_corps():
    assert ssd.parent_issue("## Contexte\nSous-grain de l'EPIC #1454") == 1454
    assert ssd.parent_issue("EPIC #12373") == 12373


def test_parent_issue_renvoi_mi_corps_ignore():
    body = "Ligne un\nLigne deux\nLigne trois\nL'EPIC #12373 porte la consolidation"
    assert ssd.parent_issue(body) is None


def test_parent_issue_corps_vide():
    assert ssd.parent_issue("") is None
    assert ssd.parent_issue(None) is None


# --- cited_issues
def test_cited_issues_declaration_et_refs_de_titre():
    pr = {"number": 10, "title": "Grain #2222", "body": "Closes #3333."}
    assert ssd.cited_issues(pr) == {3333, 2222}


def test_cited_issues_forme_structurelle_et_renvois_exclus():
    pr = {"number": 10, "title": "", "body": (
        "Voir #4444. prev: #5555\nEnfant de l'Epic #6666")}
    assert ssd.cited_issues(pr) == {6666}


def test_cited_issues_s_exclut_elle_meme():
    assert ssd.cited_issues({"number": 3333, "title": "Closes #3333", "body": ""}) == set()


# --- family_of
def test_family_of_trois_niveaux_pour_les_notebooks():
    assert ssd.family_of("MyIA.AI.Notebooks/GenAI/Texte/x.ipynb") == ZONE


def test_family_of_deux_niveaux_ailleurs():
    assert ssd.family_of("scripts/coordination/a.py") == SANS_SERIE
    assert ssd.family_of("README.md") == "README.md"


# --- _rest_slice_key
def test_rest_slice_key_est_la_cle_du_cache():
    attendu = cache_key("jsboige/CoursIA", "series-rest-slice", [
        "gh", "api", "pulls", "--repo", "jsboige/CoursIA",
        "--slice", "2026-01-01", "2026-01-03", "--json", "number,title",
    ])
    assert ssd._rest_slice_key("2026-01-01", "2026-01-03", "number,title") == attendu


def test_rest_slice_key_change_avec_les_arguments():
    base = ssd._rest_slice_key("2026-01-01", "2026-01-03", "number,title")
    assert base != ssd._rest_slice_key("2026-01-02", "2026-01-03", "number,title")
    assert base != ssd._rest_slice_key("2026-01-01", "2026-01-03", "number,body")


# --- delivery_factor
def test_delivery_factor_graduation():
    assert ssd.delivery_factor(ssd.DELIVERY_DELIVERED, 0, 14, 0.5) == 1.0
    assert ssd.delivery_factor(ssd.DELIVERY_DELIVERED, 7, 14, 0.5) == 1.25
    assert ssd.delivery_factor(ssd.DELIVERY_DELIVERED, 99, 14, 0.5) == 1.5
    assert ssd.delivery_factor(ssd.DELIVERY_NONE_IN_WINDOW, None, 14, 0.5) == 1.5


def test_delivery_factor_etats_neutres():
    assert ssd.delivery_factor(ssd.DELIVERY_UNAVAILABLE, 14, 14, 0.5) == 1.0
    assert ssd.delivery_factor(ssd.DELIVERY_EMPTY_CORPUS, 14, 14, 0.5) == 1.0
    assert ssd.delivery_factor(ssd.DELIVERY_DELIVERED, 7, 14, 0.0) == 1.0
    assert ssd.delivery_factor(ssd.DELIVERY_DELIVERED, 7, 0, 0.5) == 1.0


# --- last_delivery_per_issue
PRS = [
    {"number": 1, "title": "Ajoute un notebook", "body": "Closes #1000",
     "mergedAt": "2026-03-10T00:00:00Z"},
    {"number": 2, "title": "x", "body": "Closes #1000",
     "mergedAt": "2026-03-14T00:00:00Z"},
]
NOW = dt.datetime(2026, 3, 15, 12, 0, tzinfo=dt.timezone.utc)


def test_last_delivery_per_issue_rend_la_plus_recente():
    assert ssd.last_delivery_per_issue(PRS, [1000, 2000]) == {
        1000: "2026-03-14T00:00:00Z", 2000: None}


def test_last_delivery_per_issue_ignore_sans_date():
    prs = PRS + [{"number": 3, "title": "", "body": "Closes #1000"}]
    assert ssd.last_delivery_per_issue(prs, [1000])[1000] == "2026-03-14T00:00:00Z"


# --- measure_delivery
def test_measure_delivery_livraison_datee():
    sig = ssd.measure_delivery(PRS, [1000, 2000], now=NOW, days=14)
    assert sig["corpus_size"] == 2
    assert sig["window_days_effective"] == 5.5
    livre = sig["items"][1000]
    assert livre["state"] == ssd.DELIVERY_DELIVERED
    assert livre["last_delivery"] == "2026-03-14T00:00:00Z"
    assert livre["age_days"] == 1.5
    assert livre["deliveries"] == 2
    assert livre["factor_theoretical"] == 1.1364
    assert livre["body_route"] is None


def test_measure_delivery_aucune_declaration():
    sig = ssd.measure_delivery(PRS, [2000], now=NOW, days=14, calibration_max=0.5)
    item = sig["items"][2000]
    assert item["state"] == ssd.DELIVERY_NONE_IN_WINDOW
    assert item["body_route"] == "coord_update_13906"
    assert item["factor_theoretical"] == 1.5


def test_measure_delivery_corpus_indisponible():
    sig = ssd.measure_delivery([], [1000], now=NOW, days=14, fetch_error="boom")
    assert sig["corpus_error"] == "boom"
    assert sig["items"][1000]["state"] == ssd.DELIVERY_UNAVAILABLE
    assert sig["items"][1000]["factor_theoretical"] == 1.0


def test_measure_delivery_corpus_vide():
    sig = ssd.measure_delivery([], [1000], now=NOW, days=14)
    assert sig["items"][1000]["state"] == ssd.DELIVERY_EMPTY_CORPUS


def test_measure_delivery_troncature_explicite():
    sig = ssd.measure_delivery(PRS, [1000], now=NOW, days=14, fetch_limit=2)
    assert sig["truncated"] is True
    assert ssd.measure_delivery(PRS, [1000], now=NOW, days=14)["truncated"] is False


# --- _is_distinctive / _is_series
def test_is_distinctive():
    assert ssd._is_distinctive("Texte") is False
    assert ssd._is_distinctive("abcdefghij") is False
    assert ssd._is_distinctive("DataScienceWithAgents") is True
    assert ssd._is_distinctive("Part4-Metaheuristics") is True


def test_is_series():
    assert ssd._is_series(ZONE) is True
    assert ssd._is_series(SANS_SERIE) is False
    assert ssd._is_series("MyIA.AI.Notebooks\\GenAI\\Texte") is True
    assert ssd._is_series("") is False


# --- saturation
def _pr(numero, chemin, additions=300, deletions=0, corps="", titre="Ajout"):
    return {"number": numero, "title": titre, "body": corps,
            "files": [{"path": chemin, "additions": additions,
                       "deletions": deletions}]}


def test_saturation_zones_et_carte_des_issues():
    zones, i2f = ssd.saturation([
        _pr(11, ZONE + "/New-1.ipynb", corps="Closes #9001"),
        _pr(12, "scripts/coordination/x.py", corps="Closes #9002"),
    ])
    assert zones[ZONE] == {"prs": 1, "new_notebooks": 1, "numbers": [11]}
    assert zones[SANS_SERIE]["new_notebooks"] == 0
    assert i2f == {9001: ZONE, 9002: SANS_SERIE}


def test_saturation_seuil_du_notebook_neuf():
    zones, _ = ssd.saturation([
        _pr(1, ZONE + "/a.ipynb", additions=200, deletions=0),
        _pr(2, ZONE + "/b.ipynb", additions=199, deletions=0),
        _pr(3, ZONE + "/c.ipynb", additions=300, deletions=1),
    ])
    assert zones[ZONE]["new_notebooks"] == 1
    assert zones[ZONE]["prs"] == 3


def test_saturation_promotion_vers_une_serie():
    zones, i2f = ssd.saturation([
        _pr(1, "scripts/coordination/x.py", additions=10, corps="Closes #8000"),
        _pr(2, ZONE + "/New.ipynb", additions=300, corps="Closes #8000"),
    ])
    assert i2f[8000] == ZONE
    assert zones[SANS_SERIE]["prs"] == 1


# --- polarity
def test_polarity_le_titre_prime_sur_le_corps():
    assert ssd.polarity("Renumeration et consolidation", "nouveau notebook") == (
        ssd.CONSOLIDATION)
    assert ssd.polarity("Ajout de notebook", "consolidation") == ssd.EXPANSION


def test_polarity_corps_puis_neutre():
    assert ssd.polarity("x", "un ajout de notebook") == ssd.EXPANSION
    assert ssd.polarity("x", "y") == ssd.NEUTRAL
    assert ssd.polarity("", "") == ssd.NEUTRAL


# --- family_from_text
FAMS = (ZONE, AUTRE, ".claude/rules")


def test_family_from_text_la_frequence_bat_la_longueur():
    texte = ("ML/DataScienceWithAgents cite ML/DataScienceWithAgents puis "
             "Search/Part4-Metaheuristics")
    fams = (AUTRE, "MyIA.AI.Notebooks/ML/DataScienceWithAgents")
    assert ssd.family_from_text(texte, fams) == "MyIA.AI.Notebooks/ML/DataScienceWithAgents"


def test_family_from_text_titre_familier_et_vide():
    assert ssd.family_from_text("GenAI/Texte : renumeration", FAMS) == ZONE
    assert ssd.family_from_text("", FAMS) is None
    assert ssd.family_from_text("rien de nomme", FAMS) is None


# --- enrich_parent_families
def test_enrich_parent_families_rend_la_zone_aux_enfants():
    zones = {ZONE: {"new_notebooks": 2}}
    out = ssd.enrich_parent_families(
        [{"number": 1, "parent": 500}], {1: ZONE}, zones)
    assert out[500] == ZONE


def test_enrich_parent_families_ne_remplace_pas_une_attribution_informative():
    zones = {ZONE: {"new_notebooks": 2}, AUTRE: {"new_notebooks": 1}}
    out = ssd.enrich_parent_families(
        [{"number": 1, "parent": 500}], {1: ZONE, 500: AUTRE}, zones)
    assert out[500] == AUTRE


def test_enrich_parent_families_departage_deterministe():
    zones = {ZONE: {"new_notebooks": 1}, AUTRE: {"new_notebooks": 1}}
    out = ssd.enrich_parent_families(
        [{"number": 1, "parent": 77}, {"number": 2, "parent": 77}],
        {1: AUTRE, 2: ZONE}, zones)
    # a égalité de voix, la plus grande zone par ordre alphabétique l'emporte
    assert out[77] == AUTRE


# --- _informative
def test_informative():
    assert ssd._informative([], None) is False
    assert ssd._informative(["x"], None) is True
    assert ssd._informative(["x"], {ZONE: {"new_notebooks": 0}}) is False
    assert ssd._informative([ZONE], {ZONE: {"new_notebooks": 1}}) is True


# --- resolve_family
def test_resolve_family_cascade():
    assert ssd.resolve_family(
        {"number": 1, "title": "", "body": ""}, {1: ZONE}) == ZONE
    assert ssd.resolve_family(
        {"number": 2, "parent": 500, "title": "", "body": ""}, {500: AUTRE}) == AUTRE
    assert ssd.resolve_family(
        {"number": 3, "title": "", "body": ""}, {}) is None


def test_resolve_family_texte_quand_la_source_est_muette():
    zones = {ZONE: {"new_notebooks": 3}, SANS_SERIE: {"new_notebooks": 0}}
    item = {"number": 9, "title": "GenAI/Texte : renumeration", "body": ""}
    assert ssd.resolve_family(item, {9: SANS_SERIE}, tuple(zones), zones) == ZONE
    assert ssd.resolve_family(item, {}, tuple(zones), zones) == ZONE


# --- zone_balance
def test_zone_balance_compte_polarite_et_neutres():
    zones = {ZONE: {"new_notebooks": 3}}
    i2f = {9001: ZONE, 9003: ZONE, 9004: ZONE}
    pool = [
        {"number": 9001, "title": "Ajout notebook", "body": ""},
        {"number": 9003, "title": "Renumeration", "body": ""},
        {"number": 9004, "title": "truc", "body": ""},
    ]
    out = ssd.zone_balance(zones, i2f, pool)[ZONE]
    assert out[ssd.EXPANSION] == 1
    assert out[ssd.CONSOLIDATION] == 1
    assert out[ssd.NEUTRAL] == 1
    assert out["neutral_issues"] == [9004]
    assert out["new_notebooks"] == 3


# --- zone_verdict / is_runaway
def test_zone_verdict():
    assert ssd.zone_verdict({}) == ssd.NO_REMEDY
    assert ssd.zone_verdict({ssd.EXPANSION: 1, ssd.CONSOLIDATION: 1}) == ssd.BALANCED
    assert ssd.zone_verdict({ssd.EXPANSION: 2, ssd.CONSOLIDATION: 1}) == ssd.IMBALANCED


def test_is_runaway():
    assert ssd.is_runaway({"new_notebooks": 6, ssd.CONSOLIDATION: 1}) is True
    assert ssd.is_runaway({"new_notebooks": 6, ssd.CONSOLIDATION: 2}) is True
    assert ssd.is_runaway({"new_notebooks": 6, ssd.CONSOLIDATION: 3}) is False
    assert ssd.is_runaway({"new_notebooks": 5, ssd.CONSOLIDATION: 0}) is False


# --- zone_umbrellas / is_area_umbrella
def test_zone_umbrellas_parents_et_racines_attestees():
    pool = [
        {"number": 9001, "title": "a", "body": "", "parent": 12373, "labels": []},
        {"number": 9005, "title": "[EPIC] tracker", "body": "", "parent": None,
         "labels": []},
        {"number": 9006, "title": "tranches", "body": "", "parent": 9999,
         "labels": ["epic"]},
    ]
    out = ssd.zone_umbrellas({9001: ZONE, 9005: ZONE}, pool, (ZONE,))
    assert out == {ZONE: {12373: 1, 9005: 1}}


def test_is_area_umbrella():
    assert ssd.is_area_umbrella({"title": "EPIC truc", "body": ""}) is True
    assert ssd.is_area_umbrella({"title": "[EPIC] x", "body": ""}) is True
    assert ssd.is_area_umbrella({"title": "queue de tranches", "body": ""}) is True
    assert ssd.is_area_umbrella({"title": "x", "body": "des tranches\n"} ) is True
    assert ssd.is_area_umbrella({"title": "x", "body": "y"}) is False
    assert ssd.is_area_umbrella({"title": "x", "labels": ["epic"]}) is True


# --- La PURETÉ du module (vérifiée sur son ARBRE SYNTAXTIQUE)
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "time", "socket", "urllib", "requests", "pathlib",
    "shutil", "logging", "io", "tempfile", "threading", "concurrent", "importlib",
    "pickle", "http", "ftplib",
}

MODULES_PERMIS = {"__future__", "datetime", "re", "gh_payload_cache"}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "quit", "eval", "exec", "compile",
    "breakpoint", "__import__", "system", "run", "Popen", "sleep",
    "read_text", "write_text", "read_bytes", "write_bytes", "resolve", "exists",
    "is_file", "is_dir", "mkdir", "unlink", "rmdir", "rename", "replace",
    "iterdir", "rglob", "glob", "stat", "now", "today", "utcnow", "monotonic",
    "perf_counter", "time", "getLogger", "urlopen", "request", "evaluate",
    "send", "apply",
}

ATTRS_TEMPS = {"now", "today", "utcnow", "monotonic", "perf_counter"}


def _violations(source: str) -> list[str]:
    """Les fautes de pureté d'un code source, lues sur son AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in MODULES_INTERDITS:
                    fautes.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            if (noeud.module or "").split(".")[0] in MODULES_INTERDITS:
                fautes.append(f"import {noeud.module}")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                fautes.append(f"appel {nom}()")
        elif isinstance(noeud, ast.Attribute):
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append(f"acces {noeud.value.id}.{noeud.attr}")
            if noeud.attr in ATTRS_TEMPS:
                fautes.append(f"horloge {ast.unparse(noeud)}")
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
    """Ni réseau, ni horloge, ni disque, ni journal -- sur l'ARBRE."""
    fautes = _violations(MODULE_PATH.read_text(encoding="utf-8"))
    assert not fautes, "le module n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_n_importe_que_des_modules_permis():
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] in MODULES_PERMIS, alias.name
        elif isinstance(noeud, ast.ImportFrom):
            assert (noeud.module or "").split(".")[0] in MODULES_PERMIS, noeud.module


def test_le_module_n_importe_jamais_l_organe():
    """La flèche est à sens unique : l'organe importe le module."""
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "series_saturation" != alias.name
        if isinstance(noeud, ast.ImportFrom):
            assert "series_saturation" not in (noeud.module or "")


def test_le_module_ne_rend_aucun_code_de_sortie():
    for nom in dir(ssd):
        objet = getattr(ssd, nom)
        if nom.startswith("_") or not callable(objet) or isinstance(objet, type):
            continue
        assert not getattr(objet, "__module__", "").startswith("sys"), nom


def test_le_detecteur_de_purete_mord():
    """TEMOIN NÉGATIF : le détecteur voit une faute quand il y en a une."""
    fautes = _violations(
        "import subprocess\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "def c():\n"
        "    return dt.datetime.now()\n"
        "print('au niveau module')\n"
    )
    for attendu in ("import subprocess", "appel open()", "acces subprocess.run",
                    "horloge dt.datetime.now", "effet au niveau module (ligne 9)"):
        assert attendu in fautes, (attendu, fautes)


def test_le_module_est_deterministe():
    """Mêmes entrées, mêmes sorties : le module ne tire rien du sien."""
    prs = [_pr(11, ZONE + "/New.ipynb", corps="Closes #9001")]
    assert ssd.saturation(prs) == ssd.saturation(prs)
    assert ssd.measure_delivery(PRS, [1000], now=NOW, days=14) == (
        ssd.measure_delivery(PRS, [1000], now=NOW, days=14))


def test_le_module_ne_mute_pas_ses_entrees():
    item = {"number": 9, "title": "GenAI/Texte : renumeration", "body": ""}
    avant = dict(item)
    ssd.resolve_family(item, {}, FAMS, None)
    zones = {ZONE: {"new_notebooks": 2}}
    avant_zones = {k: dict(v) for k, v in zones.items()}
    ssd.zone_balance(zones, {1: ZONE}, [item])
    assert item == avant
    assert zones == avant_zones


def test_le_module_reste_sous_la_limite():
    assert len(MODULE_PATH.read_text(encoding="utf-8").splitlines()) < 800


# --- Le CONTRAT avec l'organe
def test_l_organe_expose_les_noms_extraits():
    for nom in NOMS_DEPLACES:
        assert hasattr(ss, nom), nom


def test_l_organe_et_le_module_partagent_les_memes_objets():
    for nom in NOMS_DEPLACES:
        assert getattr(ss, nom) is getattr(ssd, nom), nom


def test_l_organe_expose_les_constantes_deplacees():
    for nom in ("EXPANSION", "CONSOLIDATION", "NEUTRAL", "BALANCED",
                "IMBALANCED", "NO_REMEDY", "RUNAWAY", "RUNAWAY_MIN_LANDED",
                "RUNAWAY_RATIO", "DELIVERY_DELIVERED", "DELIVERY_EMPTY_CORPUS",
                "DELIVERY_NONE_IN_WINDOW", "DELIVERY_UNAVAILABLE",
                "NEW_NB_MIN_ADDITIONS", "REPO"):
        assert getattr(ss, nom) == getattr(ssd, nom), nom


def test_l_organe_ne_redefinit_plus_les_fonctions_deplacees():
    """ANTI-DRIFT : l'organe ne doit plus porter de copie des fonctions."""
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    definies = {
        n.name for n in arbre.body
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))
    }
    for nom in NOMS_DEPLACES:
        assert nom not in definies, (
            f"{nom} est encore défini dans l'organe : c'est une copie inline, "
            "elle se dériverait du module")


def test_l_organe_garde_la_couche_de_mesure():
    """L'organe reste l'organe : fetch, cache et code de sortie sont à lui."""
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    definies = {
        n.name for n in arbre.body
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))
    }
    for nom in ("fetch_merged", "fetch_series_visits", "main"):
        assert nom in definies, nom
