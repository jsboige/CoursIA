#!/usr/bin/env python3
"""La COUCHE D'ANALYSE et de RENDU du grand tapis des portages Rust (#26364).

« scripts/coordination/rust_tapis_analyse.py » porte la part qui DÉCIDE de
l'organe « scripts/coordination/rust_tapis.py » : pool des pages C# sans
jumeau Rust, prix des claims, couverture par une clause `paths:`, état d'une
page, signaux de claim, tableaux markdown et synthèse. Le module est PUR : ni
disque, ni réseau, ni horloge, ni journal ; il n'importe jamais l'organe.

Ce fichier vérifie quatre choses :

- le CONTRAT DE PURETÉ, sur l'ARBRE SYNTAXTIQUE du module, avec son témoin
  négatif (un code fautif doit être dénoncé) ;
- le COMPORTEMENT du module, cas par cas ;
- le RACCORDEMENT : l'organe importe les noms déplacés et n'en redéfinit
  aucun (un test échoue si l'organe redéfinit une fonction déplacée) ;
- la SORTIE du module hors de l'organe : les fonctions impures (git, gh,
  cache, horloge, sortie) restent dans l'organe et ne sont pas dans le module.

Run: python -m pytest scripts/coordination/tests/test_rust_tapis_analyse.py -q
"""
from __future__ import annotations

import ast
import datetime
import json
import re
import sys
from pathlib import Path

TESTS = Path(__file__).resolve().parent
COORDINATION = TESTS.parent
SCRIPTS = COORDINATION.parent
MODULE_PATH = COORDINATION / "rust_tapis_analyse.py"
ORGANE_PATH = COORDINATION / "rust_tapis.py"
TRANSPORT_PATH = COORDINATION / "rust_tapis_gh.py"

for _dossier in (SCRIPTS, COORDINATION):
    if str(_dossier) not in sys.path:
        sys.path.insert(0, str(_dossier))

import rust_tapis_analyse as analyse  # noqa: E402
import rust_tapis_gh as transport  # noqa: E402
from coordination import rust_tapis as organe  # noqa: E402

RACINE = "MyIA.AI.Notebooks/"
MAINTENANT = datetime.datetime(2026, 12, 15, 10, 0, tzinfo=datetime.timezone.utc)

NOMS_DEPLACES = (
    "Page", "Claim", "Ligne",
    "_serie_de", "_station_de", "pool_pages", "_forme_graphql",
    "claims_actifs", "_cellule_claim", "_couvre_chemin", "_couvre",
    "_pages_de_lot", "_mots", "_issue_de_page", "_issue_de_station",
    "_specifieur", "_statut_spec", "_amorce", "_codeur", "_age_heures",
    "_couvre_epic_wide", "etat_de_page", "signaux", "lanes_actives",
    "detecter_doubles", "_reconstruire", "prs_rust", "_cellule",
    "table_station", "corps_synthese", "est_issue_du_chemin",
)

NOMS_IMPURS_RESTES = (
    "_fichiers_tracked", "_gh", "_api", "_issues_du_chemin", "_commentaires",
    "_prs_ouvertes", "_fichiers_pr", "_parse_claims", "prs_par_fichier",
    "_upsert", "corps_station", "corps_hors_chemin", "publier",
    "_charger_cache", "_ecrire_cache", "collecter", "main",
    "_etats_pr", "_etats_pr_par_lots",
)

#: Les noms que l'organe reimporte du module de transport (#26364, scission T8).
NOMS_TRANSPORT = (
    "DEPOT_GH", "_api", "_commentaires", "_etats_pr", "_etats_pr_par_lots",
    "_fichiers_pr", "_gh", "_issues_du_chemin", "_prs_ouvertes",
)

# --- La pureté du module, sur son ARBRE SYNTAXTIQUE ------------------------

MODULES_INTERDITS = {
    "os", "sys", "subprocess", "socket", "urllib", "requests", "http",
    "logging", "io", "tempfile", "shutil", "time", "ftplib", "smtplib",
    "sqlite3", "pickle", "asyncio", "signal", "threading", "uuid", "secrets",
    "random", "importlib", "concurrent",
}

MODULES_PERMIS = {"__future__", "dataclasses", "datetime", "fnmatch",
                  "pathlib", "re"}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "quit", "eval", "exec", "compile",
    "breakpoint", "__import__", "system", "run", "Popen", "sleep",
    "read_text", "write_text", "read_bytes", "write_bytes", "exists",
    "is_file", "is_dir", "mkdir", "unlink", "rmdir", "rename", "iterdir",
    "rglob", "glob", "stat", "now", "today", "utcnow", "monotonic",
    "perf_counter", "time", "getLogger", "urlopen", "request", "send",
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
            base = nom.rsplit(".", 1)[-1]
            if nom == "re.compile":
                continue
            if nom in APPELS_INTERDITS:
                fautes.append(f"appel {nom}()")
            elif base in APPELS_INTERDITS:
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
                assert alias.name.split(".")[0] != "rust_tapis"
        if isinstance(noeud, ast.ImportFrom):
            assert (noeud.module or "").split(".")[0] != "rust_tapis"


def test_le_module_ne_tient_aucun_etat_global():
    for noeud in ast.parse(MODULE_PATH.read_text(encoding="utf-8")).body:
        if isinstance(noeud, ast.Assign):
            for cible in noeud.targets:
                assert not isinstance(cible, ast.Name) or cible.id.isupper(), (
                    f"le module tient un état global : {cible.id}")
        elif isinstance(noeud, ast.AnnAssign):
            cible = noeud.target
            assert not isinstance(cible, ast.Name) or cible.id.isupper(), (
                f"le module tient un état global : {cible.id}")


def test_le_detecteur_de_purete_mord():
    """TÉMOIN NÉGATIF : le détecteur voit une faute quand il y en a une."""
    fautes = _violations(
        "import subprocess\n"
        "import datetime\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "def c():\n"
        "    return datetime.datetime.now()\n"
        "def d(p):\n"
        "    return p.read_text()\n"
        "print('au niveau module')\n"
    )
    for attendu in ("import subprocess", "appel open()", "acces subprocess.run",
                    "horloge datetime.datetime.now", "appel p.read_text()",
                    "effet au niveau module (ligne 12)"):
        assert attendu in fautes, (attendu, fautes)


def test_le_module_est_deterministe():
    page = _page("Sudoku-08-HumanStrategies")
    claims = {"lane-a": analyse.Claim(
        lane="lane-a", issue=32244, marker="CLAIMED",
        created_at="2026-12-10T08:00:00Z", paths=(page.chemin_rust,))}
    assert (analyse.etat_de_page(page, [], claims, {}, MAINTENANT, {})
            == analyse.etat_de_page(page, [], claims, {}, MAINTENANT, {}))


# --- Le raccordement organe <-> module --------------------------------------


def _corps_organe() -> ast.Module:
    return ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))


def _corps_transport() -> ast.Module:
    return ast.parse(TRANSPORT_PATH.read_text(encoding="utf-8"))


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    """Échec si l'organe redéfinit une fonction ou classe déplacée."""
    redefinies = {
        noeud.name for noeud in _corps_organe().body
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
        and noeud.name in NOMS_DEPLACES
    }
    assert redefinies == set(), (
        "l'organe redéfinit des noms déplacés : " + ", ".join(sorted(redefinies)))


def test_l_organe_importe_tous_les_noms_deplaces():
    importes: set[str] = set()
    for noeud in _corps_organe().body:
        if (isinstance(noeud, ast.ImportFrom)
                and noeud.module == "rust_tapis_analyse"):
            importes.update(alias.name for alias in noeud.names)
    manquants = set(NOMS_DEPLACES) - importes
    assert manquants == set(), (
        "l'organe n'importe pas du module : " + ", ".join(sorted(manquants)))


def test_l_organe_expose_les_noms_deplaces_dans_son_espace_de_noms():
    for nom in NOMS_DEPLACES:
        assert hasattr(organe, nom), f"l'organe n'expose plus {nom}"


def test_les_fonctions_impures_restent_dans_un_module_impur():
    """Une fonction impure vit dans l'organe ou dans son module de transport.

    Elle ne vit **jamais** dans le module pur `rust_tapis_analyse.py` : le
    contrat de purete porte sur la couche d'analyse, pas sur la presence
    du code dans l'organe lui-meme. Depuis la scission T8, le transport
    GitHub (`rust_tapis_gh.py`) est le deuxieme module impur du tapis.
    """
    def _noms(module: ast.Module) -> set[str]:
        return {
            noeud.name for noeud in module.body
            if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
        }

    impurs = _noms(_corps_organe()) | _noms(_corps_transport())
    for nom in NOMS_IMPURS_RESTES:
        assert nom in impurs, f"{nom} doit rester dans un module impur"
        assert not hasattr(analyse, nom), f"{nom} ne doit pas être dans le module"


def test_l_organe_importe_les_noms_du_transport():
    """L'organe reimporte le transport : son espace de noms ne change pas."""
    importes: set[str] = set()
    for noeud in _corps_organe().body:
        if (isinstance(noeud, ast.ImportFrom)
                and noeud.module == "rust_tapis_gh"):
            importes.update(alias.name for alias in noeud.names)
    manquants = set(NOMS_TRANSPORT) - importes
    assert manquants == set(), (
        "l'organe n'importe pas du transport : " + ", ".join(sorted(manquants)))
    for nom in NOMS_TRANSPORT:
        assert hasattr(organe, nom), f"l'organe n'expose plus {nom}"


# --- Le pool ---------------------------------------------------------------


def _tracked(*noms: str) -> list[str]:
    return [RACINE + nom for nom in noms]


def _page(nom: str, serie: str = "Sudoku", station: int | None = 1) -> analyse.Page:
    return analyse.Page(
        station=station, serie=serie, nom=nom,
        chemin_csharp=f"{RACINE}{serie}/{nom}-CSharp.ipynb",
        chemin_python=f"{RACINE}{serie}/{nom}-Python.ipynb",
        chemin_rust=f"{RACINE}{serie}/{nom}-Rust.ipynb",
    )


def test_le_pool_ne_garde_que_les_c_sans_rust():
    suivis = _tracked(
        "Sudoku/Sudoku-01-Backtracking-CSharp.ipynb",
        "Sudoku/Sudoku-01-Backtracking-Rust.ipynb",
        "Sudoku/Sudoku-02-DancingLinks-CSharp.ipynb",
        "Sudoku/Sudoku-02-DancingLinks-Python.ipynb",
    )
    pages = analyse.pool_pages(suivis)
    assert [p.nom for p in pages] == ["Sudoku-02-DancingLinks"]
    assert pages[0].chemin_python.endswith("-Python.ipynb")
    assert analyse.pool_pages(_tracked("X/Y-CSharp.ipynb"))[0].chemin_python is None


def test_le_pool_trie_stations_puis_hors_chemin():
    suivis = _tracked(
        "IIT/ICT-Series/X-CSharp.ipynb",
        "GameTheory/Y-CSharp.ipynb",
        "Sudoku/Z-CSharp.ipynb",
    )
    pages = analyse.pool_pages(suivis)
    assert [p.station for p in pages] == [1, 3, None]
    assert pages[-1].hors_chemin is True
    assert pages[0].hors_chemin is False
    assert pages[0].dossier == f"{RACINE}Sudoku"


def test_la_serie_prend_deux_segments_et_la_station_vient_du_trace():
    assert analyse._serie_de("GameTheory/SocialChoice/X.ipynb") == "GameTheory/SocialChoice"
    assert analyse._serie_de("GameTheory/X.ipynb") == "GameTheory"
    assert analyse._serie_de("X.ipynb") == "X.ipynb"
    assert analyse._station_de("Sudoku/Sudoku-01-CSharp.ipynb") == 1
    assert analyse._station_de("Search/Part2-CSP/X-CSharp.ipynb") == 2
    assert analyse._station_de("SciencesCalcul/Droit/X-CSharp.ipynb") == 7
    # La serie d'apprentissage symbolique a change de chemin sur `main`
    # (#17417) : `ML/ApprentissageSymbolique`, plus `SymbolicAI/SymbolicLearning`.
    assert analyse._station_de("ML/ApprentissageSymbolique/X-CSharp.ipynb") == 4
    assert analyse._station_de("IIT/ICT-Series/X-CSharp.ipynb") is None


# --- Les claims -------------------------------------------------------------


def test_la_forme_graphql_traduit_le_commentaire_rest():
    commentaire = {"body": "x", "user": {"login": "jsboige"},
                   "created_at": "2026-12-15T08:00:00Z",
                   "html_url": "https://example.invalid/c/1"}
    forme = analyse._forme_graphql(commentaire)
    assert forme == {
        "body": "x", "author": {"login": "jsboige"},
        "createdAt": "2026-12-15T08:00:00Z",
        "url": "https://example.invalid/c/1",
    }
    assert analyse._forme_graphql({})["author"] == {"login": None}


def test_le_reducteur_de_claims_ouvre_et_ferme():
    claims = [
        analyse.Claim(lane="lane-a", issue=1, marker="CLAIMED",
                      created_at="2026-12-15T08:00:00Z", paths=("a",)),
        analyse.Claim(lane="lane-b", issue=2, marker="CLAIMED",
                      created_at="2026-12-15T07:00:00Z", paths=("b",)),
        analyse.Claim(lane="lane-a", issue=1, marker="CLAIMED-AMEND",
                      created_at="2026-12-15T09:00:00Z", paths=("c",)),
        analyse.Claim(lane="lane-b", issue=2, marker="RELEASED",
                      created_at="2026-12-15T10:00:00Z", paths=None,
                      action="close"),
    ]
    actifs = analyse.claims_actifs(claims)
    assert list(actifs) == ["lane-a"]
    assert actifs["lane-a"].paths == ("c",)


def test_le_reducteur_v2_ne_libere_pas_une_livraison_en_vol():
    """Une `[DELIVERED]` dont la PR est ouverte ne libere pas la lane (#12386).

    Semantique v2 du protocole de claim : la substance est en vol, la lane
    reste bloquee sur le perimetre livre jusqu'a la fusion de la PR. Avant ce
    correctif, la livraison fermait le verrou : les autres pages du meme lot
    passaient en « portee sans claim », un signal **faux** (mesure a 12 pages
    de la campagne le 2027-01-01).
    """
    page = RACINE + "Sudoku/Sudoku-01-Backtracking-Rust.ipynb"
    claims = [
        analyse.Claim(lane="lane-a", issue=1, marker="CLAIMED",
                      created_at="2027-01-01T10:00:00Z", paths=(page,)),
        analyse.Claim(lane="lane-a", issue=1, marker="DELIVERED",
                      created_at="2027-01-01T11:00:00Z", paths=(page,),
                      action="close", pr_ref=36500),
    ]
    # PR ouverte : la lane reste bloquee sur la page livree.
    actifs = analyse.claims_actifs(claims, {36500: "OPEN"})
    assert "lane-a" in actifs, "une livraison en vol ne libere pas la lane"
    assert actifs["lane-a"].paths == (page,)
    # PR fusionnee : la lane reste bloquee (v2 : open_locked).
    assert "lane-a" in analyse.claims_actifs(claims, {36500: "MERGED"})
    # PR fermee sans fusion : la livraison libere.
    assert analyse.claims_actifs(claims, {36500: "CLOSED"}) == {}
    # Livraison sans reference de PR : fermeture (v1).
    sans_pr = [analyse.Claim(lane="lane-a", issue=1, marker="DELIVERED",
                              created_at="2027-01-01T11:00:00Z", paths=(page,),
                              action="close")]
    assert analyse.claims_actifs(sans_pr) == {}


def test_les_titres_de_la_campagne_sont_retenus():
    """Toutes les variantes de titre de la campagne portent des claims.

    Le filtre ne lisait que les lots « Rust std » : les lots « Rust · vllm
    n°47 » et le grand tapis « Pli 2 bis » (ou les claims de pages sont
    poses) etaient **ignores** -- leurs commentaires n'etaient jamais lus et
    leurs pages semblaient sans claim actif.
    """
    assert analyse.est_issue_du_chemin(
        "[Origami Rust] Lot « Rust · vllm n°47 » — cinq jumeaux Rust")
    assert analyse.est_issue_du_chemin(
        "[Origami Rust · Pli 2 bis] Le grand tapis des portages Rust")
    assert analyse.est_issue_du_chemin(
        "[Origami Rust] Lot « Rust std · Vibe n°13 » — NLP,IIT,MIMO")
    assert analyse.est_issue_du_chemin("[Chemin Rust · Station 2] Search fondations")
    assert analyse.est_issue_du_chemin("Spec portage Rust -- Sudoku-01-Backtracking")
    assert not analyse.est_issue_du_chemin("Un ticket sans rapport")
    assert not analyse.est_issue_du_chemin("")


def test_la_cellule_claim_tronque_le_perimetre():
    court = analyse.Claim(lane="lane", issue=1, marker="CLAIMED",
                          created_at="2026-12-15T08:00:00Z", paths=("a/b",))
    assert analyse._cellule_claim(court, largeur=70) == (
        "lane — 1 chemin(s) : a/b — 2026-12-15T08:00:00Z")
    large = analyse.Claim(lane="lane", issue=1, marker="CLAIMED",
                          created_at="2026-12-15T08:00:00Z",
                          paths=("x" * 100,))
    cellule = analyse._cellule_claim(large, largeur=20)
    assert cellule.startswith("lane — 1 chemin(s) : ") and "..." in cellule
    epic = analyse.Claim(lane="lane", issue=1, marker="CLAIMED",
                         created_at="t", paths=None)
    assert "epic-wide" in analyse._cellule_claim(epic)


def test_la_couverture_par_paths_et_par_glob():
    page = _page("Sudoku-01-Backtracking")
    assert analyse._couvre_chemin(page.chemin_rust, page.chemin_rust)
    assert analyse._couvre_chemin(f"{RACINE}Sudoku/**", page.chemin_rust)
    assert analyse._couvre_chemin(f"{RACINE}Sudoku/*.ipynb", page.chemin_rust)
    assert not analyse._couvre_chemin(f"{RACINE}Sudoku/**", f"{RACINE}GameTheory/x")
    claim = analyse.Claim(lane="lane", issue=1, marker="CLAIMED",
                          created_at="t", paths=(page.chemin_python,))
    assert analyse._couvre(claim, page)
    assert not analyse._couvre(claim, _page("Sudoku-02-DancingLinks"))
    sans_paths = analyse.Claim(lane="lane", issue=1, marker="CLAIMED",
                               created_at="t", paths=None)
    assert not analyse._couvre(sans_paths, page)


def test_les_pages_d_un_lot_et_l_ambiguite():
    pages = [
        _page("A", serie="SciencesCalcul/Informatique", station=7),
        _page("B", serie="SciencesCalcul/Physique", station=7),
    ]
    titre = "[Origami Rust] Lot Rust std · Informatique"
    assert [p.nom for p in analyse._pages_de_lot(titre, pages)] == ["A"]
    assert analyse._pages_de_lot("pas un lot", pages) is None
    assert analyse._pages_de_lot(
        "[Origami Rust] Lot Rust std · Inconnu", pages) is None
    quatre = [
        _page(f"P{i}", serie=f"Serie{i}/Sous", station=1) for i in range(4)
    ]
    ambigu = "[Origami Rust] Lot Rust std · Serie"
    assert analyse._pages_de_lot(ambigu, quatre) is None


# --- L'état d'une page ------------------------------------------------------


def test_les_mots_et_l_issue_de_page():
    assert analyse._mots("Complexity-06c ClassicalAtHeart") == frozenset(
        {"complexity", "06c", "classicalatheart"})
    issues = [{
        "number": 32252,
        "title": "Spec portage Rust -- Complexity-06c ClassicalAtHeart "
                 "(lot Rust std · Informatique)",
        "body": "",
    }]
    page = _page("Complexity-06c-ClassicalAtHeart",
                 serie="SciencesCalcul/Informatique", station=7)
    assert analyse._issue_de_page(issues, page) is not None
    autre = _page("Sudoku-22-SymmetryDistribution")
    assert analyse._issue_de_page(issues, autre) is None
    double = issues + [dict(issues[0], number=32253)]
    assert analyse._issue_de_page(double, page) is None


def test_la_station_d_une_issue_se_lit_dans_le_titre():
    assert analyse._issue_de_station("[Chemin Rust · Station 4] SymbolicAI") == 4
    assert analyse._issue_de_station("Spec portage Rust -- X") is None


def test_la_spec_l_amorce_le_specifieur_et_le_codeur():
    issue = {
        "number": 32252,
        "title": "Spec portage Rust -- Complexity-06c ClassicalAtHeart",
        "body": ("**Statut : [SPEC-DRAFT]**\n"
                 "Grain: portage-rust/Informatique -- lane myia-ai-01:vllm\n"
                 "amorce compilee sous evcxr 1.100.0\n"),
    }
    assert analyse._specifieur(issue) == "myia-ai-01:vllm"
    assert analyse._statut_spec(issue) == "SPEC-DRAFT"
    assert analyse._amorce(issue) == "oui"
    assert analyse._amorce({"body": "amorce ecrite"}) == "non"
    assert analyse._amorce({"body": "[SPEC-DRAFT]"}) == analyse.A_QUALIFIER
    assert analyse._statut_spec({"body": ""}) == "spec ouverte"
    assert analyse._specifieur({"body": "lane myia-ai-01:CoursIA-2"}) == (
        "myia-ai-01:CoursIA-2")
    assert analyse._specifieur({"body": "rien"}) == "(a lire dans le body)"
    assert analyse._codeur({"head": {"ref": "nbcoder/x"}}) == (
        "myia-ai-01:vllm (modele nb_coder)")
    assert analyse._codeur({"head": {"ref": "feat/x"}}) == "lane a confirmer"


def test_l_age_d_un_claim_et_ses_bords():
    assert analyse._age_heures("2026-12-15T04:00:00Z", MAINTENANT) == 6.0
    assert analyse._age_heures("", MAINTENANT) is None
    assert analyse._age_heures("pas une date", MAINTENANT) is None


def test_le_claim_epic_wide_couvre_son_issue_ou_sa_station():
    page = _page("Sudoku-08-HumanStrategies")
    claim = analyse.Claim(lane="lane", issue=32244, marker="CLAIMED",
                          created_at="t", paths=None,
                          titre_issue="[Chemin Rust · Station 1] Sudoku")
    assert analyse._couvre_epic_wide(claim, page, {})
    autre = analyse.Claim(lane="lane", issue=999, marker="CLAIMED",
                          created_at="t", paths=None, titre_issue="autre")
    assert not analyse._couvre_epic_wide(autre, page, {})
    avec_spec = analyse.Claim(lane="lane", issue=32252, marker="CLAIMED",
                              created_at="t", paths=None)
    assert analyse._couvre_epic_wide(
        avec_spec, page, {page.chemin_rust: {"number": 32252}})
    avec_paths = analyse.Claim(lane="lane", issue=32244, marker="CLAIMED",
                               created_at="t", paths=(page.chemin_rust,))
    assert not analyse._couvre_epic_wide(avec_paths, page, {})


def test_etat_de_page_couvre_spec_pr_claim_perime_et_portee_sans_claim():
    page = _page("Sudoku-08-HumanStrategies")
    issue = {"number": 32252, "title": "Spec portage Rust -- Sudoku-08 HumanStrategies",
             "body": "[SPEC-DRAFT]\namorce evcxr\nGrain: x -- lane l:1"}
    issue_par_page = {page.chemin_rust: issue}
    ligne = analyse.etat_de_page(page, [issue], {}, {}, MAINTENANT, issue_par_page)
    assert ligne.spec == "SPEC-DRAFT" and ligne.amorce == "oui"
    assert ligne.etat == "amorcee"
    claims = {"lane-a": analyse.Claim(
        lane="lane-a", issue=32244, marker="CLAIMED",
        created_at="2026-12-10T08:00:00Z", paths=(page.chemin_rust,))}
    perime = analyse.etat_de_page(page, [], claims, {}, MAINTENANT, {})
    assert perime.etat == "claim perime"
    assert any("claim sans PR depuis" in note for note in perime.notes)
    recent = {"lane-a": analyse.Claim(
        lane="lane-a", issue=32244, marker="CLAIMED",
        created_at="2026-12-15T06:00:00Z", paths=(page.chemin_rust,))}
    assert analyse.etat_de_page(page, [], recent, {}, MAINTENANT, {}).etat != (
        "claim perime")
    prs = {page.chemin_rust: [{"number": 32260, "title": "Add Rust", "head": {}}]}
    portee = analyse.etat_de_page(page, [], {}, prs, MAINTENANT, {})
    assert portee.etat == "portee sans claim" and portee.pr == "#32260"
    assert portee.codeur == "lane a confirmer"


def test_les_signaux_les_lanes_et_les_doubles():
    page = _page("Sudoku-08-HumanStrategies")
    parts = _page("Sudoku-09-Autre")
    claims = {
        "lane-a": analyse.Claim(lane="lane-a", issue=1, marker="CLAIMED",
                                created_at="2026-12-15T06:00:00Z",
                                paths=(page.chemin_rust,)),
        "lane-b": analyse.Claim(lane="lane-b", issue=1, marker="CLAIMED",
                                created_at="2026-12-15T07:00:00Z",
                                paths=(page.chemin_rust,)),
    }
    ligne = analyse.etat_de_page(page, [], claims, {}, MAINTENANT, {})
    autre = analyse.Ligne(page=parts, etat="portee sans claim")
    perime = analyse.Ligne(page=parts, etat="claim perime")
    signaux = analyse.signaux([ligne, autre, perime], MAINTENANT)
    assert len(signaux["perime"]) == 1 and len(signaux["absent"]) == 1
    assert signaux["double"] == []
    assert analyse.lanes_actives([ligne], claims) == {"lane-a": 1, "lane-b": 1}
    doubles = analyse.detecter_doubles([ligne], claims)
    assert doubles == [{"page": page.chemin_rust, "lanes": ["lane-a", "lane-b"]}]


def test_la_reconstruction_et_le_criblage_des_prs():
    page = _page("Sudoku-01-Backtracking")
    claim = analyse.Claim(lane="lane", issue=1, marker="CLAIMED",
                          created_at="t", paths=("x",))
    donnees = {"pages": [vars(page)], "issues": [{"number": 1}],
               "claims": [vars(claim)], "prs_index": {"x": []}}
    pages, issues, claims, prs_index = analyse._reconstruire(donnees)
    assert pages == [page] and issues == [{"number": 1}]
    assert claims == [claim] and prs_index == {"x": []}
    prs = [
        {"number": 1, "title": "Add(notebooks): X-Rust", "head": {"ref": "a"}},
        {"number": 2, "title": "Docs", "head": {"ref": "feat/rust-x"}},
        {"number": 3, "title": "Docs", "head": {"ref": "feat/x"}},
    ]
    assert [p["number"] for p in analyse.prs_rust(prs)] == [1, 2]


# --- Le rendu ---------------------------------------------------------------


def test_le_tableau_markdown_et_sa_cellule():
    page = _page("Sudoku-08-HumanStrategies")
    ligne = analyse.Ligne(page=page, amorce="oui")
    tableau = analyse.table_station(1, [ligne])
    lignes = tableau.splitlines()
    assert lignes[0] == "### Station 1 — 1 page(s)"
    assert "Amorce executee" in lignes[2] and "| oui |" in tableau
    assert sum(1 for l in lignes if l.startswith("|")) == 3
    hors = analyse.table_station(None, [analyse.Ligne(page=_page("X", station=None))])
    assert "Hors chemin" in hors and "hors chemin" in hors
    assert "|" not in analyse._cellule("a | b")
    assert analyse._cellule("") == "-"
    assert "\n" not in analyse._cellule("a\nb")


def test_le_commentaire_de_synthese_publie_les_signaux():
    page = _page("Sudoku-08-HumanStrategies")
    ligne = analyse.etat_de_page(page, [], {}, {}, MAINTENANT, {})
    signaux = analyse.signaux([ligne], MAINTENANT)
    corps = analyse.corps_synthese({1: [ligne]}, signaux, [ligne], MAINTENANT,
                                   {"lane-a": 2})
    assert analyse.MARQUEUR_SYNTHESE in corps
    assert analyse.FIN_SYNTHESE in corps
    assert "Signaux de claim" in corps
    assert "lane-a" in corps and "2 page(s)" in corps
    assert str(analyse.ISSUE_QUALIFICATION) in corps
    assert "2026-12-15T10:00:00Z" in corps


# --- La lecture des etats de PR par lots GraphQL ----------------------------


def test_les_etats_de_pr_se_lisent_par_lots_et_non_pr_par_pr(monkeypatch):
    """Un lot GraphQL de 50 alias remplace un appel REST par PR."""
    appels: list[str] = []

    def faux_gh(args, timeout=90):
        appels.append(args[-1])
        # La requete porte les alias ``pN`` : on rend l'etat de chaque alias.
        import re as _re
        alias = [int(n) for n in _re.findall(r"p(\d+): pullRequest", args[-1])]
        etats = {n: ("MERGED" if n % 3 == 0 else "CLOSED") for n in alias}
        return json.dumps({"data": {"repository": {
            f"p{n}": {"state": e} for n, e in etats.items()}}})

    monkeypatch.setattr(transport, "_gh", faux_gh)
    refs = list(range(1, 121))
    etats = organe._etats_pr_par_lots(refs, taille=50)
    assert len(appels) == 3, "120 PRs doivent se lire en 3 lots, pas en 120 appels"
    assert etats[3] == "MERGED" and etats[1] == "CLOSED"
    assert set(etats) == set(refs)


def test_une_pr_illisible_vaut_closed_et_ne_bloque_pas(monkeypatch):
    def faux_gh(args, timeout=90):
        raise RuntimeError("réseau indisponible")

    monkeypatch.setattr(transport, "_gh", faux_gh)
    etats = organe._etats_pr({4242, 7}, [{"number": 7}])
    assert etats[7] == "OPEN"
    assert etats[4242] == "CLOSED"


# --- Le cache de transport : une difference de forme degrade, ne plante pas --


def test_un_cache_avec_un_champ_inconnu_ne_casse_pas_la_reconstruction():
    """Un payload de cache ecrit par une autre version reste lisible."""
    donnees = {
        "pages": [{
            "station": 7, "serie": "Grothendieck", "nom": "GROTH-13",
            "chemin_csharp": "X-CSharp.ipynb", "chemin_python": "X-Python.ipynb",
            "chemin_rust": "X-Rust.ipynb",
            "champ_ajoute_par_une_autre_version": 42,
        }],
        "issues": [],
        "claims": [{
            "lane": "myia-a:CoursIA-2", "issue": 32251, "marker": "CLAIMED",
            "created_at": "2026-12-15T10:00:00Z", "paths": None, "url": "",
            "action": "open", "titre_issue": "Rust", "pr_ref": 36493,
            "champ_ajoute_par_une_autre_version": 42,
        }],
        "prs_index": {},
    }
    pages, issues, claims, prs_index = analyse._reconstruire(donnees)
    assert len(pages) == 1 and pages[0].nom == "GROTH-13"
    assert len(claims) == 1
    assert claims[0].pr_ref == 36493
    assert not hasattr(claims[0], "champ_ajoute_par_une_autre_version")


def test_le_cache_de_transport_ignore_un_cache_d_une_autre_version(tmp_path,
                                                                 monkeypatch):
    """Un cache ecrit par une autre version de l'organe est relu, pas lu."""
    monkeypatch.setattr(organe, "_cache_path", lambda repo: tmp_path / "cache.json")
    donnees = {"pages": [], "issues": [], "claims": [], "prs_index": {}}
    organe._ecrire_cache("repo", donnees)
    assert organe._charger_cache("repo", 3600) == donnees

    # Une version de cache anterieure (schema different) est refusee.
    chemin = tmp_path / "cache.json"
    brut = json.loads(chemin.read_text(encoding="utf-8"))
    brut["version"] = organe.VERSION_CACHE - 1
    chemin.write_text(json.dumps(brut), encoding="utf-8")
    assert organe._charger_cache("repo", 3600) is None
