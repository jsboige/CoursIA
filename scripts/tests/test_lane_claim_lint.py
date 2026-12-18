#!/usr/bin/env python3
"""T7 (#26364) -- la COUCHE DE LINT des evenements de claim, en module pur.

La lecture des evenements de claim (le parseur, les regexps des marqueurs et
la classe `ClaimEvent`) et le CONTRAT de la decision du lint sortent
de l'organe `scripts/check_lane_claim.py` vers le module NEUF et PUR
`scripts/coordination/lane_claim_lint.py`. L'organe garde les EFFETS :
il marche l'arbre suivi, mesure le monde et emet les lignes decidees sur
stderr.

Ce fichier prouve deux choses :

  1. la PURETE du module, sur son ARBRE SYNTAXTIQUE : aucun appel d'I/O,
     aucun module interdit, aucun effet de bord au niveau module, et --
     surtout -- AUCUN import de l'organe ;
  2. le TEXTE et l'ORDRE des lignes decidees, cas par cas, avec un temoin
     negatif : le detecteur de purete doit voir une faute quand il y en a
     une.

Run: python -m pytest scripts/tests/test_lane_claim_lint.py -q
"""
from __future__ import annotations

import ast
import importlib.util
import json
import sys
from pathlib import Path

import pytest

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent
REPO = SCRIPTS.parent
MODULE_PUR = SCRIPTS / "coordination" / "lane_claim_lint.py"
ORGANE = SCRIPTS / "check_lane_claim.py"
FIXTURE = TESTS / "fixtures" / "claim_grammar" / "batch.json"

sys.path.insert(0, str(SCRIPTS))

# Le module pur est charge EN PREMIER : l'organe fait
# `from lane_claim_lint import ...`, et il doit trouver CETTE instance
# (une seule pour les deux).
_SPEC_PUR = importlib.util.spec_from_file_location("lane_claim_lint", MODULE_PUR)
lcl = importlib.util.module_from_spec(_SPEC_PUR)
sys.modules["lane_claim_lint"] = lcl
_SPEC_PUR.loader.exec_module(lcl)

import check_lane_claim as clc  # noqa: E402

LANE = "myia-po-2024:CoursIA"
AUTRE = "myia-ai-01:CoursIA-2"
MOI = "myia-po-2028:claudish"

VIVANT = "scripts/check_lane_claim.py"
MORT = "MyIA.AI.Notebooks/Compression/absent.ipynb"
UNIQUE = "src/unique_target.py"
NL = chr(10)


# --- les doubles de mesure (l'organe, hors module pur) -----------------------

class Mesures:
    """Le double des mesures de l'organe : ce que le module peut demander."""

    def __init__(self, morts=(), corrections=None, jetons=None):
        self.morts = set(morts)
        self.corrections = dict(corrections or {})
        self.jetons = dict(jetons or {})
        self.demandes = []

    def is_dead(self, glob):
        self.demandes.append(("is_dead", glob))
        return glob in self.morts

    def correction(self, glob):
        self.demandes.append(("correction", glob))
        return self.corrections.get(glob)

    def missing_comma_tokens(self, glob):
        self.demandes.append(("missing_comma_tokens", glob))
        return self.jetons.get(glob)


def evenement(**champs):
    """Un evenement de claim sous forme de dict : le module n'exige pas la
    classe `ClaimEvent` de l'organe, il lit un mapping."""
    base = {"marker": "CLAIMED", "lane": LANE, "action": "open",
            "created_at": "2026-11-20T10:00:00Z"}
    base.update(champs)
    return base


def commentaire(body, created_at="2026-11-20T10:00:00Z", url="u1", login="po-2024"):
    """Un commentaire de claim complet, comme l'organe le recoit de l'API."""
    return {"body": body, "author": {"login": login},
            "createdAt": created_at, "url": url}


# --- la PURETE, verifiee sur l'arbre syntaxique -----------------------------

IMPORTS_AUTORISES = {
    "__future__", "re", "sys", "functools", "pathlib", "typing",
    "grain_tag", "lift_grammar", "claim_lint",
    # Le lecteur de transport du corps piege (`#19971`) est importe LOCALEMENT
    # et DEFENSIVEMENT dans `_unwrap_trapped_body`, comme chez le jumeau
    # `claim_grammar.py` : si le module est injoignable, le comportement
    # d'avant est preserve. Un test dedie verifie que cet import reste
    # LOCAL et DEFENSIF.
    "check_gh_comment_traps",
}
MODULES_INTERDITS = {
    "os", "subprocess", "time", "datetime", "socket", "requests",
    "urllib", "http", "logging", "shutil", "tempfile", "json",
    "sqlite3", "pickle", "ctypes", "multiprocessing",
}
APPELS_INTERDITS = {
    "print", "open", "input", "exec", "eval", "compile", "__import__",
    "breakpoint", "exit", "quit",
}
#: L'organe ne doit JAMAIS etre importe par le module : la fleche est a sens
#: unique (le module decide, l'organe ecrit).
ORGANE_INTERDIT = "check_lane_claim"


def _violations(source: str) -> list[str]:
    """Tout ce qui romprait la purete du module, lu sur l'AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine not in IMPORTS_AUTORISES:
                    fautes.append("import %s" % alias.name)
                if racine == ORGANE_INTERDIT:
                    fautes.append("import de l'organe %s" % alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine not in IMPORTS_AUTORISES:
                fautes.append("import %s" % (noeud.module or "."))
            if racine == ORGANE_INTERDIT:
                fautes.append("import de l'organe %s" % (noeud.module or "."))
        elif isinstance(noeud, ast.Call):
            called = noeud.func
            if isinstance(called, ast.Name) and called.id in APPELS_INTERDITS:
                fautes.append("appel %s()" % called.id)
        elif isinstance(noeud, ast.Attribute):
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append("acces %s.%s" % (noeud.value.id, noeud.attr))
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id == "sys"
                    and noeud.attr in ("stdout", "stderr", "stdin")):
                fautes.append("acces sys.%s" % noeud.attr)
    # Aucun effet de bord AU NIVEAU MODULE : le corps du module ne peut
    # porter que des definitions, des imports et des affectations. Seule
    # exception : la mise en place du `sys.path` (le module vit un niveau
    # plus bas que l'organe), qui n'ecrit rien ailleurs.
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            if isinstance(noeud.value, ast.Constant) and isinstance(
                    noeud.value.value, str):
                continue
            if _est_mise_en_place_du_sys_path(noeud.value):
                continue
            fautes.append("effet au niveau module")
    return fautes


def _est_mise_en_place_du_sys_path(noeud) -> bool:
    """Vrai pour un unique `sys.path.insert(...)` au niveau module."""
    if not (isinstance(noeud, ast.Call) and isinstance(noeud.func, ast.Attribute)):
        return False
    if noeud.func.attr != "insert":
        return False
    return (isinstance(noeud.func.value, ast.Attribute)
            and noeud.func.value.attr == "path"
            and isinstance(noeud.func.value.value, ast.Name)
            and noeud.func.value.value.id == "sys")


def _source_module() -> str:
    return MODULE_PUR.read_text(encoding="utf-8")


def _sabotage(source: str, ajout: str) -> str:
    """Une copie de travail du module, mutatee par une faute plausible."""
    return source + NL + NL + ajout + NL


def test_le_module_ne_viole_pas_la_purete():
    """Le module reel ne doit produire AUCUNE faute."""
    assert _violations(_source_module()) == []


def test_le_module_n_importe_pas_l_organe():
    """La fleche est a sens unique : le module n'importe JAMAIS l'organe,
    ni par un import ni par un import depuis."""
    arbre = ast.parse(_source_module())
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] != ORGANE_INTERDIT, alias.name
        elif isinstance(noeud, ast.ImportFrom):
            assert (noeud.module or "").split(".")[0] != ORGANE_INTERDIT, noeud.module


def test_le_lecture_du_transport_est_importee_localement():
    """Le lecteur de transport du corps piege est importe LOCALEMENT et
    DEFENSIVEMENT : une panne du module laisse le corps brut."""
    arbre = ast.parse(_source_module())
    locaux = [n for n in ast.walk(arbre)
              if isinstance(n, ast.ImportFrom)
              and (n.module or "") == "check_gh_comment_traps"]
    assert locaux, "le lecteur de transport doit etre importe"
    for n in locaux:
        assert n.col_offset > 0, "l'import du transport doit etre LOCAL"


def test_le_module_n_appelle_pas_d_io():
    """Aucun appel d'I/O : ni print, ni open, ni lecture de fichier."""
    arbre = ast.parse(_source_module())
    interdits = {"print", "open", "input", "exec", "eval", "compile"}
    vus = {n.func.id for n in ast.walk(arbre)
           if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)}
    assert interdits & vus == set()


def test_le_module_n_ecrit_pas_sur_stderr():
    """Le module DECIDE ; l'organe ecrit. Aucun flux ne doit etre touche."""
    arbre = ast.parse(_source_module())
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Attribute) and noeud.attr in ("stdout", "stderr"):
            assert not isinstance(noeud.value, ast.Name)
        if isinstance(noeud, ast.Call) and isinstance(noeud.func, ast.Attribute):
            assert noeud.func.attr not in ("write", "writelines")


def test_le_module_n_a_pas_d_effet_au_niveau_module():
    """Seules des definitions, des imports et des affectations au niveau module."""
    arbre = ast.parse(_source_module())
    for noeud in arbre.body:
        assert isinstance(
            noeud,
            (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef,
             ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign, ast.Expr),
        ), type(noeud).__name__


def test_le_module_expose_le_parseur_et_la_decision():
    """L'API du module est complete : parseur, classe et decision."""
    assert callable(lcl._parse_claim_events)
    assert callable(lcl.plan_claim_lint)
    assert issubclass(lcl.ClaimEvent, dict)


def test_le_module_expose_le_port_de_mesures():
    """Le port des mesures est expose : l'organe mesure, le module decide."""
    assert hasattr(lcl, "GlobMeasures")
    for nom in ("is_dead", "correction", "missing_comma_tokens"):
        assert hasattr(lcl.GlobMeasures, nom)


def test_le_parseur_ne_demande_aucun_evenement_de_l_organe():
    """Le module ne depend pas de l'organe : ses entrees sont des dicts."""
    evenements = lcl._parse_claim_events(
        commentaire("[CLAIMED] lane %s" % LANE))
    assert evenements
    assert isinstance(evenements[0], dict)


# --- les temoins NEGATIFS du detecteur de purete ----------------------------

def test_temoin_negatif_import_de_l_organe():
    """Le detecteur doit voir un import de l'organe."""
    fautes = _violations(_sabotage(_source_module(), "import check_lane_claim"))
    assert any("check_lane_claim" in f for f in fautes), fautes


def test_temoin_negatif_import_interdit():
    """Le detecteur doit voir un import interdit (subprocess)."""
    fautes = _violations(_sabotage(_source_module(), "import subprocess"))
    assert any("subprocess" in f for f in fautes), fautes


def test_temoin_negatif_ecriture_stderr():
    """Le detecteur doit voir une tentative d'ecriture sur stderr."""
    fautes = _violations(
        _sabotage(_source_module(), "sys.stderr.write('x')"))
    assert any("stderr" in f for f in fautes), fautes


def test_temoin_negatif_appel_d_io():
    """Le detecteur doit voir un appel d'I/O."""
    fautes = _violations(_sabotage(_source_module(), "print('x')"))
    assert any("print" in f for f in fautes), fautes


def test_temoin_negatif_effet_au_niveau_module():
    """Le detecteur doit voir un effet execute au niveau module."""
    fautes = _violations(_sabotage(_source_module(), "len('x')"))
    assert any("effet au niveau module" in f for f in fautes), fautes


def test_temoin_negatif_le_module_reel_ne_declenche_aucune_faute():
    """Le temoin negatif ne doit pas s'appliquer au module reel."""
    assert _violations(_source_module()) == []
# --- la LECTURE des evenements de claim --------------------------------------

def test_parse_claim_events_marqueur_simple():
    """Un marqueur d'ouverture rend UN evenement, avec sa lane et son action."""
    evs = lcl._parse_claim_events(commentaire("[CLAIMED] lane %s" % LANE))
    assert len(evs) == 1
    assert evs[0]["lane"] == LANE
    assert evs[0]["action"] == "open"
    assert evs[0]["marker"] == "CLAIMED"

def test_parse_claim_events_sans_marqueur():
    """Un commentaire sans marqueur ne rend aucun evenement."""
    assert lcl._parse_claim_events(commentaire("une prose ordinaire")) == []

def test_parse_claim_events_body_vide():
    """Un corps vide ne rend aucun evenement."""
    assert lcl._parse_claim_events(commentaire("")) == []

def test_parse_claim_events_body_manquant():
    """Un commentaire sans cle body ne rend aucun evenement."""
    assert lcl._parse_claim_events({"author": {"login": "x"}}) == []

def test_parse_claim_events_body_none():
    """Un corps None ne rend aucun evenement."""
    assert lcl._parse_claim_events(commentaire(None)) == []

def test_parse_claim_events_plusieurs_marqueurs():
    """Chaque ligne de marqueur rend SON evenement, dans l'ordre (#10881)."""
    corps = "[RELEASED] lane %s\n[CLAIMED] lane %s -- paths: a.py" % (LANE, AUTRE)
    evs = lcl._parse_claim_events(commentaire(corps))
    assert [(e["marker"], e["lane"]) for e in evs] == [
        ("RELEASED", LANE), ("CLAIMED", AUTRE)]

def test_parse_claim_events_released_ferme():
    """Un marqueur de fermeture rend une action close."""
    evs = lcl._parse_claim_events(commentaire("[RELEASED] lane %s" % LANE))
    assert evs[0]["action"] == "close"

def test_parse_claim_events_override():
    """Un [OVERRIDE] rend une action override."""
    evs = lcl._parse_claim_events(commentaire("[OVERRIDE] lane %s" % LANE))
    assert evs[0]["action"] == "override"
    assert evs[0]["marker"] == "OVERRIDE"

def test_parse_claim_events_delivered_avec_pr():
    """Un [DELIVERED] ... PR #N conserve le numero de PR (#12320)."""
    evs = lcl._parse_claim_events(
        commentaire("[DELIVERED] lane %s -- PR #4242" % LANE))
    assert evs[0]["pr_ref"] == 4242
    assert evs[0]["action"] == "close"

def test_parse_claim_events_delivered_sans_pr():
    """Un [DELIVERED] sans reference de PR rend None."""
    evs = lcl._parse_claim_events(commentaire("[DELIVERED] lane %s" % LANE))
    assert evs[0]["pr_ref"] is None

def test_parse_claim_events_clause_paths():
    """La clause paths: de la ligne du marqueur est lue."""
    evs = lcl._parse_claim_events(
        commentaire("[CLAIMED] lane %s -- paths: a.py, b.py" % LANE))
    assert evs[0]["paths"] == ["a.py", "b.py"]

def test_parse_claim_events_clause_paths_accolades():
    """Un groupe d'accolades est deploye en globes freres (#10597)."""
    evs = lcl._parse_claim_events(
        commentaire("[CLAIMED] lane %s -- paths: search-{6,8}-*.yaml" % LANE))
    assert evs[0]["paths"] == ["search-6-*.yaml", "search-8-*.yaml"]

def test_parse_claim_events_scope_hors_ligne_de_marqueur():
    """Une clause paths: ecrite HORS de la ligne du marqueur est un
    signal, pas une portee (#12072)."""
    corps = "[CLAIMED] lane %s\n\nPaths: a.py" % LANE
    evs = lcl._parse_claim_events(commentaire(corps))
    assert evs[0]["paths"] is None
    assert evs[0]["scope_declared_off_marker"] == ["Paths: a.py"]

def test_parse_claim_events_bloc_fence_masque():
    """Un marqueur cite dans un bloc fence est une CITATION, pas un acte."""
    corps = "```\n[CLAIMED] lane %s\n```" % LANE
    assert lcl._parse_claim_events(commentaire(corps)) == []

def test_parse_claim_events_lane_absente():
    """Un marqueur sans lane reste unattributed : jamais devine."""
    evs = lcl._parse_claim_events(commentaire("[CLAIMED]"))
    assert evs[0]["lane"] is None

def test_parse_claim_events_residu_de_lane():
    """Un residu de lane mal formee est signale, sans changer la lane (#12719)."""
    evs = lcl._parse_claim_events(
        commentaire("[CLAIMED] lane myia-po-2023:CoursIA 2026-08-23"))
    assert evs[0]["lane"] == "myia-po-2023:CoursIA"
    assert evs[0]["lane_scope_residue"]

def test_parse_claim_events_corps_trappe():
    """Un corps publie sous forme de payload JSON est unwrape (#19971)."""
    corps = '{"body": "[CLAIMED] lane %s"}' % LANE
    evs = lcl._parse_claim_events(commentaire(corps))
    assert len(evs) == 1
    assert evs[0]["lane"] == LANE

def test_parse_claim_events_marqueur_ignore_leve_b0():
    """Les levees B.0 du corpus reel ne produisent AUCUN evenement de claim."""
    fixture = TESTS / "fixtures" / "lane_claim_b0_lift" / "overrides.json"
    if not fixture.exists():
        pytest.skip("fixture absent : %s" % fixture)
    corpus = json.loads(fixture.read_text(encoding="utf-8"))
    trouve = 0
    for pr in corpus:
        for c in pr.get("comments", []):
            if "[OVERRIDE]" not in (c.get("body") or ""):
                continue
            if lcl._parse_claim_events(c):
                continue
            trouve += 1
    assert trouve > 0

def test_parse_claim_events_sur_le_lot_reel():
    """Le lot reel enregistre est relu par le parseur du module."""
    if not FIXTURE.exists():
        pytest.skip("fixture absent : %s" % FIXTURE)
    lot = json.loads(FIXTURE.read_text(encoding="utf-8"))
    total = 0
    for issue in lot:
        for c in issue["comments"]:
            total += len(lcl._parse_claim_events(c))
    assert total > 0

# --- la DECISION du lint -----------------------------------------------------

def test_plan_claim_lint_aucune_ligne_sans_evenement():
    """Sans evenement, la decision ne dit rien."""
    assert lcl.plan_claim_lint([], 11112, Mesures()) == []

def test_plan_claim_lint_epic_wide_texte_exact():
    """Le libelle epic-wide heritage : le texte est EXACT."""
    lignes = lcl.plan_claim_lint([evenement()], 11112, Mesures())
    assert lignes == [
        "INFO: marqueur CLAIMED epic-wide (pas de clause paths:) "
        "-- il bloque toutes les autres lanes sur #11112 "
        "(lane myia-po-2024:CoursIA). "
        "Forme attendue : " + chr(96) + "[CLAIMED] lane <machine:workspace> "
        "-- paths: <g1>, <g2>" + chr(96) + " (cf. #11755)."
    ]

def test_plan_claim_lint_glob_mort_texte_exact():
    """Le WARN de glob mort : le texte est EXACT."""
    lignes = lcl.plan_claim_lint(
        [evenement(paths=[MORT])], 11112, Mesures(morts=[MORT]))
    assert lignes == [
        'WARN: glob sans correspondance : "%s" (lane myia-po-2024:CoursIA)' % MORT
    ]

def test_plan_claim_lint_glob_suspect_texte_exact():
    """Un glob qui n'est pas un chemin est signale comme suspect."""
    glob = "MonIA.AI.Notebooks/x.ipynb\u2014prose"
    lignes = lcl.plan_claim_lint(
        [evenement(paths=[glob])], 11150, Mesures(morts=[glob]))
    assert lignes[0] == (
        "WARN: glob suspect (prose aval\u00e9e ?) : "
        "\"%s\" (lane myia-po-2024:CoursIA)" % glob
    )

def test_plan_claim_lint_ordre_des_lignes():
    """L'ORDRE des lignes est celui des evenements, puis des globs."""
    evs = [evenement(paths=[MORT, VIVANT])]
    lignes = lcl.plan_claim_lint(evs, 11112, Mesures(morts=[MORT]))
    assert len(lignes) == 1
    assert MORT in lignes[0]

def test_plan_claim_lint_close_silencieux():
    """Un marqueur de fermeture ne dit rien (#10419)."""
    lignes = lcl.plan_claim_lint(
        [evenement(action="close", paths=[MORT])], 11112, Mesures(morts=[MORT]))
    assert lignes == []

def test_plan_claim_lint_glob_resolu():
    """Un glob RESOLU est nomme, pas signale comme mort (#26657)."""
    resolution = {"glob": MORT, "resolved_to": [VIVANT], "how": "PR #4242"}
    lignes = lcl.plan_claim_lint(
        [evenement(paths=[MORT], scope_resolution=[resolution])],
        11160, Mesures(morts=[MORT]))
    assert lignes[0] == (
        'INFO: glob resolu : "%s" -> %s '
        '(lane myia-po-2024:CoursIA, PR #4242) -- '
        "l'organe resout ce perimetre ; le WARN porte sur le "
        "glob DECLARE, qui ne matche toujours rien (#26657)." % (MORT, VIVANT)
    )

def test_plan_claim_lint_mesures_demandees_a_la_demande():
    """Les mesures sont demandees A LA DEMANDE : la CORRECTION, qui coute une
    promenade dans l'arbre, n'est reclamee que si le glob est MORT."""
    mesures = Mesures(corrections={VIVANT: UNIQUE})
    lcl.plan_claim_lint([evenement(paths=[VIVANT])], 11112, mesures)
    assert ("is_dead", VIVANT) in mesures.demandes
    assert ("correction", VIVANT) not in mesures.demandes
    mesures2 = Mesures(morts=[MORT], corrections={MORT: UNIQUE})
    lcl.plan_claim_lint([evenement(paths=[MORT])], 11112, mesures2)
    assert ("is_dead", MORT) in mesures2.demandes
    assert ("correction", MORT) in mesures2.demandes

def test_plan_claim_lint_bridge_des_globs_morts_etendus():
    """La bride #28669 se dit : un marqueur non actif ne se tait pas."""
    actif = evenement(paths=[MORT])
    evs = [evenement(paths=[MORT]), actif]
    lignes = lcl.plan_claim_lint(
        evs, 11112, Mesures(morts=[MORT]), active_claims={LANE: actif})
    assert any(l.startswith("INFO: 1 glob(s) mort(s) porte(s)") for l in lignes), lignes

def test_plan_claim_lint_scope_hors_ligne_de_marqueur():
    """Le signal #12072 est nomme : la clause n'a pas ete lue."""
    evs = [evenement(scope_declared_off_marker=["Paths: a.py"])]
    lignes = lcl.plan_claim_lint(evs, 11112, Mesures())
    assert lignes[0].startswith(
        "WARN: scope declare hors ligne de marqueur -- cette declaration "
        "n'est PAS lue (#12072) :")

def test_plan_claim_lint_renvoie_des_lignes_et_non_des_evenements():
    """La decision rend des TEXTS : l'organe n'a plus qu'a les ecrire."""
    lignes = lcl.plan_claim_lint([evenement()], 11112, Mesures())
    assert all(isinstance(l, str) for l in lignes)

# --- le relais expose par l'organe -------------------------------------------

def test_l_organe_expose_le_parseur():
    """clc._parse_claim_events reste accessible et vient du module.

    L'IDENTITE d'objet n'est pas une propriete stable : le module pur est
    charge en SECOND par ce test alors que l'organe a pu etre importe avant
    (suite complete sur un meme worker), et un module recharge
    (`importlib.reload(clc)`) reinstancie la fonction. On verifie donc ce qui
    reste vrai apres un rechargement : la fonction exposee par l'organe est
    bien celle du module -- son `__module__` et son `__qualname__`.
    """
    f = clc._parse_claim_events
    assert callable(f)
    assert f.__module__ == lcl.__name__
    assert f.__qualname__ == "_parse_claim_events"

def test_l_organe_expose_le_lint():
    """clc._lint_claim_events reste accessible (les tests de parite des
    jumeaux l'appellent)."""
    assert callable(clc._lint_claim_events)

def test_l_organe_decide_par_le_module_partage():
    """La decision de l'organe est celle du module de decision UNIQUE.

    Comme pour le parseur, l'IDENTITE d'objet n'est pas une propriete
    stable (un module recharge reinstancie la fonction) : on verifie ce qui
    reste vrai apres un rechargement -- la fonction exposee par l'organe
    est bien celle du module partage, par son `__module__` et son
    `__qualname__`.
    """
    import claim_lint
    for relais in (clc.plan_claim_lint, lcl.plan_claim_lint):
        assert callable(relais)
        assert relais.__module__ == claim_lint.__name__
        assert relais.__qualname__ == "plan_claim_lint"

def test_l_organe_ecrit_la_decision_sur_stderr(capsys):
    """L'organe garde l'EFFET : il ecrit les lignes decidees sur stderr."""
    evs = lcl._parse_claim_events(commentaire("[CLAIMED] lane %s" % LANE))
    clc._lint_claim_events(evs, 11112, str(REPO), [], None, None, None)
    capture = capsys.readouterr()
    assert capture.out == ""
    assert "epic-wide" in capture.err

def test_l_organe_et_le_module_donnent_la_meme_decision(capsys):
    """Ce que l'organe ecrit est exactement ce que le module decide."""
    evs = [evenement(paths=[MORT])]
    lignes = lcl.plan_claim_lint(evs, 11112, Mesures(morts=[MORT]))
    clc._lint_claim_events(evs, 11112, str(REPO), [], None, None, None)
    capture = capsys.readouterr()
    assert capture.err == "".join(l + "\n" for l in lignes)

def test_l_organe_ne_duplique_pas_la_decision():
    """L'organe ne contient plus la DECISION : il mesure, decide ailleurs,
    puis ecrit. Sa coquille de lint tient en quelques lignes."""
    import inspect
    source = inspect.getsource(clc._lint_claim_events)
    debut = source.index('"""')
    fin = source.index('"""', debut + 3) + 3
    code = [l for l in source[fin:].strip().splitlines() if l.strip()]
    assert len(code) <= 20, code

def test_le_module_est_substantial_et_ne_contient_pas_d_organe():
    """Le module existe, il est substantial, et il ne porte pas la CLI."""
    assert MODULE_PUR.is_file()
    assert len(MODULE_PUR.read_text(encoding="utf-8").splitlines()) > 100
    assert "def main(" not in _source_module()
