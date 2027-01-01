#!/usr/bin/env python3
"""T7 (#26364) -- la couche de RENDU du tableau des files, en module pur.

Le rendu du tableau des files (le texte que le coordinateur lit, le JSON
qu'il archive, les libellés qu'il reçoit) sortait de l'organe
`scripts/coordination/belt_queues.py`. La tranche T7 le sort dans un module
NEUF et PUR (`scripts/coordination/belt_queues_render.py`), et ne laisse à
l'organe que la LECTURE des files, la MESURE et les EFFETS.

Ce fichier prouve deux choses :

  1. la PURETE du module, sur son ARBRE SYNTAXTIQUE : aucun import d'I/O, de
     réseau ou d'horloge, aucun appel d'I/O, aucun effet de bord au niveau
     module, et -- surtout -- AUCUN import de l'organe ;
  2. le TEXTE rendu, section par section : le tableau vide, le triage des
     familles, les libellés de contraintes, les largeurs, les accents, le
     cap, l'adhérence, l'équité, le parcage origami, les lectures impossibles,
     et les messages que l'organe dit à l'opérateur.

Le détecteur de pureté est lui-même testé sur un TÉMOIN NÉGATIF : sans lui,
le test de pureté ne distinguerait pas « une seule occurrence » de
« détecteur aveugle ».

Run: python -m pytest scripts/tests/test_belt_queues_render.py -q
"""
from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent
MODULE_PUR = SCRIPTS / "coordination" / "belt_queues_render.py"
ORGANE = SCRIPTS / "coordination" / "belt_queues.py"

# Le module pur est charge depuis `scripts/coordination/`, comme ses freres :
# le repertoire est sur la `sys.path`, pose ici et par l'organe.
sys.path.insert(0, str(SCRIPTS / "coordination"))

def _instance(nom: str, chemin: Path):
    """Le module deja charge par un autre test est REUTILISE.

    Deux instances du meme organe ne se verraient pas : l'egalite
    d'identite (l'organe rend par le module pur) n'aurait alors aucun sens.
    """
    deja = sys.modules.get(nom)
    if deja is not None:
        return deja
    spec = importlib.util.spec_from_file_location(nom, chemin)
    module = importlib.util.module_from_spec(spec)
    sys.modules[nom] = module
    spec.loader.exec_module(module)
    return module


bqr = _instance("belt_queues_render", MODULE_PUR)
bq = _instance("belt_queues", ORGANE)

A = "myia-po-2023:CoursIA"
B = "myia-po-2027:CoursIA-2"


# --- les fixtures du tableau ------------------------------------------------


def _item(n, title="t", since=None, needs=()):
    """Un grain tel que `board` le rend dans une famille."""
    return {"number": n, "title": title, "since_visit": since,
            "needs": list(needs)}


def _famille(nom, items, rang=0):
    return {"family": nom, "rank": rang, "items": list(items)}


def _lane(assigned=0, remaining=(), recette=None, adherence=None, cap=None):
    return {"assigned": assigned,
            "remaining": [{"number": n} for n in remaining],
            "arc": None, "recette": recette, "adherence": adherence,
            "cap": cap}


def _board(**kw):
    """Un tableau minimal, complet : les sections absentes sont vides."""
    b = {
        "drawn": 0,
        "families": [],
        "lanes": {},
        "previous_at": None,
        "adherence": {"measured": False, "lanes": {}, "sans_lane": 0},
        "equite_pool": {},
        "origami_parked": [],
        "origami_parking": {"measured": False, "count": 0},
        "unreadable": [],
    }
    b.update(kw)
    return b


# --- la PURETE, verifiee sur l'arbre syntaxique -----------------------------

#: Le module pur n'a besoin que de la bibliothèque standard (le JSON du
#: tableau) et d'un module local SANS effet de bord (`belt_cap`, qui ne porte
#: que les deux libellés de la portée du cap).
IMPORTS_AUTORISES = {"__future__", "json", "belt_cap"}
MODULES_INTERDITS = {
    "os", "subprocess", "sys", "time", "datetime", "socket", "requests",
    "urllib", "http", "logging", "pathlib", "shutil", "tempfile",
    "sqlite3", "pickle", "ctypes", "multiprocessing",
}
APPELS_INTERDITS = {
    "print", "open", "input", "exec", "eval", "compile", "__import__",
    "breakpoint", "exit", "quit",
}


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
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine not in IMPORTS_AUTORISES:
                fautes.append("import %s" % (noeud.module or "."))
        elif isinstance(noeud, ast.Call):
            called = noeud.func
            if isinstance(called, ast.Name) and called.id in APPELS_INTERDITS:
                fautes.append("appel %s()" % called.id)
        elif isinstance(noeud, ast.Attribute):
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append("acces %s.%s" % (noeud.value.id, noeud.attr))
    # Aucun effet de bord AU NIVEAU MODULE : le corps du module ne peut
    # porter que des définitions, des imports et des affectations.
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            if not (isinstance(noeud.value, ast.Constant)
                    and isinstance(noeud.value.value, str)):
                fautes.append("effet au niveau module (ligne %d)" % noeud.lineno)
        elif not isinstance(noeud, (ast.Import, ast.ImportFrom, ast.Assign,
                                    ast.AnnAssign, ast.FunctionDef,
                                    ast.AsyncFunctionDef, ast.ClassDef)):
            fautes.append("noeud inattendu au niveau module (ligne %d)"
                          % noeud.lineno)
    return fautes


def test_le_module_pur_n_importe_que_le_json_et_belt_cap():
    """La frontière tient par les IMPORTS : le module ne peut pas lire le
    disque, le réseau ou l'horloge sans importer un module de système."""
    fautes = _violations(MODULE_PUR.read_text(encoding="utf-8"))
    assert not fautes, "le module pur n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_pur_n_importe_jamais_l_organe():
    """L'organe ne peut pas être une dépendance du module pur : ce serait
    une boucle (l'organe importe le module, le module importe l'organe).

    La règle porte sur les IMPORTS, lus sur l'AST : une mention de l'organe
    dans la prose du module est légitime (elle dit qui l'appelle), une
    importation ne l'est pas.
    """
    arbre = ast.parse(MODULE_PUR.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "belt_queues" not in alias.name, (
                    "le module pur importe %s" % alias.name)
        if isinstance(noeud, ast.ImportFrom):
            assert "belt_queues" not in (noeud.module or ""), (
                "le module pur importe %s" % noeud.module)


def test_le_detecteur_de_purete_mord():
    """TÉMOIN NÉGATIF : le détecteur doit voir une faute quand il y en a une.
    Sans ce témoin, le test précédent ne distingue pas « une seule
    occurrence » de « détecteur aveugle ».
    """
    source = (
        "import subprocess\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "print('au niveau module')\n"
    )
    fautes = _violations(source)
    assert len(fautes) == 5, fautes
    assert "import subprocess" in fautes
    assert "appel open()" in fautes
    assert "appel print()" in fautes
    assert "acces subprocess.run" in fautes
    assert "effet au niveau module (ligne 7)" in fautes


def test_l_organe_rend_le_tableau_par_le_module_pur():
    """L'organe ne rend plus le tableau lui-même : il appelle le module pur.
    Le nom public `belt_queues.render_board` reste, pour les appelants
    d'AVANT.
    """
    assert bq.render_board is bqr.render_board
    source = ORGANE.read_text(encoding="utf-8")
    arbre = ast.parse(source)
    rendus = [n for n in ast.walk(arbre)
              if isinstance(n, ast.FunctionDef) and n.name == "render_board"]
    assert not rendus, "l'organe porte encore sa propre fonction de rendu"


# --- le TABLEAU, section par section ----------------------------------------


def test_le_tableau_vide_reste_rendu():
    """Un tableau sans issue reste un tableau : les sections y sont."""
    texte = bqr.render_board(_board())
    assert texte.startswith("0 issues tirees ; repartition precedente : aucune")
    assert "# Familles (ordre du tapis ; jours depuis la derniere visite)" in texte
    assert "# Lanes" in texte
    assert "# Origami en attente de depliage" in texte
    assert "# Lectures impossibles" not in texte
    # Sans mesure d'equite du tout, la section n'est pas rendue : le tableau
    # ne montre pas un avis qu'il n'a pas.
    assert "# Equite du pool" not in texte


def test_les_familles_sont_rendues_dans_l_ordre_du_tapis():
    """Le module ne trie pas : il rend l'ordre qu'il recoit."""
    b = _board(drawn=3, families=[
        _famille("X", [_item(1, "a"), _item(3, "c")], rang=0),
        _famille("Y", [_item(2, "b")], rang=1),
    ])
    texte = bqr.render_board(b)
    assert texte.index("## X (2)") < texte.index("## Y (1)")
    assert "  #1  a" in texte
    assert "  #3  c" in texte


def test_un_grain_jamais_visite_n_affecte_pas_l_age():
    """Pas de visite connue : pas d'âge -- pas de « None j », pas de « 0 j »."""
    b = _board(families=[_famille("X", [_item(1, "a", since=None),
                                          _item(2, "b", since=3.5)])])
    texte = bqr.render_board(b)
    assert "#1  a" in texte
    assert "#2 3.5 j b" in texte
    assert "None" not in texte


def test_les_contraintes_sont_rendues_entre_crochets():
    """Les contraintes repérées (vision, vllm-local) sont nommées."""
    b = _board(families=[_famille("X", [_item(1, "a", needs=["vision"]),
                                          _item(2, "b", needs=["vision", "vllm-local"]),
                                          _item(3, "c")])])
    texte = bqr.render_board(b)
    assert "#1  [vision] a" in texte
    assert "#2  [vision, vllm-local] b" in texte
    assert "#3  c" in texte


def test_un_titre_accentue_est_rendu_tel_quel():
    """Les accents et les em-dashes du titre ne sont ni échappés ni
    normalisés : le texte du tableau est ce que le titre dit."""
    b = _board(families=[_famille("Famille accentuée",
                                  [_item(1, "Recherche causale — l'effet ожиé")])])
    texte = bqr.render_board(b)
    assert "## Famille accentuée (1)" in texte
    assert "Recherche causale — l'effet ожиé" in texte


def test_un_titre_absent_ne_laisse_pas_de_trou():
    """Un grain sans titre est rendu vide, pas « None »."""
    b = _board(families=[_famille("X", [_item(1, None)])])
    assert "#1  " in bqr.render_board(b)
    assert "None" not in bqr.render_board(b)


def test_la_ligne_de_lane_nomme_l_assiette_et_la_recette():
    """La ligne d'une lane dit ce qui reste, ce qui est rendu, et la
    recette du tour."""
    b = _board(lanes={
        A: _lane(assigned=3, remaining=[11, 12],
                 recette={"verdict": "DUE", "issue": 17586}),
        B: _lane(assigned=1, remaining=[], recette={"verdict": "OK"}),
    })
    texte = bqr.render_board(b)
    assert f"  {A} : 1/3 rendues, assiette [11, 12] | recette DUE #17586" in texte
    assert f"  {B} : 1/1 rendues, assiette [] | recette OK" in texte


def test_le_cap_est_rendu_avec_sa_portee_et_jamais_comme_un_refus():
    """Le cap est une LIGNE D'AVERTISSEMENT : il porte sa portée, et sa
    formule l'interdit reste passée."""
    import belt_cap as bc

    b = _board(lanes={A: _lane(cap={"etat": "mesuree", "charge": 5})})
    texte = bqr.render_board(b)
    assert f"cap : 5 ({bc.PORTEE_MESUREE}) -- avertissement, jamais un refus" in texte

    b = _board(lanes={A: _lane(cap={"etat": "partielle", "charge": 2})})
    assert f"cap : 2 ({bc.PORTEE_PARTIELLE})" in bqr.render_board(b)

    b = _board(lanes={A: _lane(cap={"etat": "non mesuree", "charge": None})})
    assert "cap : NON MESUREE -- avertissement, jamais un refus" in bqr.render_board(b)


def test_l_adherence_non_mesuree_est_dite():
    """Pas de mesure d'adhérence : le tableau le DIT (une mesure absente
    n'est pas une mesure de zéro)."""
    b = _board(lanes={A: _lane(adherence={"measured": False})})
    assert "adherence : NON MESUREE" in bqr.render_board(b)


def test_l_adherence_partielle_porte_la_reserve_du_journal_local():
    """Une lane d'une autre machine : la part tapis n'est pas mesurable ici,
    et le rendu le dit -- jamais un zero nu."""
    adh = {"measured": True, "assigned": 1, "self_drawn": None,
           "off_belt": 0, "non_mesure": 2, "total": 3, "adherence": None}
    b = _board(lanes={A: _lane(adherence=adh)})
    texte = bqr.render_board(b)
    assert "adherence : file 1 / tapis 0/2 (journal local) / hors 0 (= n/a sur 3 PR(s))" in texte


def test_equite_non_mesuree_est_dite():
    """La mesure d'equite existe mais ne porte pas les visites : le tableau
    le DIT, il ne laisse pas croire qu'aucune issue n'a jamais ete servie."""
    b = _board(equite_pool={"mesure": "non mesuree", "jamais": [],
                            "servies": [], "total": 0})
    assert "# Equite du pool -- NON MESUREE" in bqr.render_board(b)


def test_l_equite_du_pool_est_rendue():
    """Les issues jamais servies passent devant les autres : le tableau
    les montre, avec le compte des visites."""
    equite = {"mesure": "visites", "jamais": [{"number": 1, "title": "x"}],
              "servies": [{"number": 27338, "title": "y", "visites": 8}],
              "total": 12}
    b = _board(equite_pool=equite)
    texte = bqr.render_board(b)
    assert "# Equite du pool -- les jamais servies d'abord" in texte
    assert "1 issue(s) jamais servie(s) sur 12" in texte
    assert "deja servies : #27338 (8x)" in texte


def test_le_parcage_origami_est_rendu():
    """Ce qui attend le geste du coordinateur : le pli suivant est nomme."""
    b = _board(
        origami_parking={"measured": True, "reason": None, "count": 1},
        origami_parked=[{"number": 19309, "title": "constellation causale",
                          "next_pli": 4, "reason": "pli termine"}])
    texte = bqr.render_board(b)
    assert "#19309 -- pli 4 constellation causale" in texte

    b = _board(origami_parking={"measured": False, "reason": "mesure absente",
                                "count": 0})
    assert "(non mesure : mesure absente)" in bqr.render_board(b)


def test_les_lectures_impossibles_sont_nommees():
    """Une lecture impossible est nommee, avec sa cause -- l'issue reste
    en assiette, mais le tableau la signale."""
    b = _board(unreadable=[
        {"kind": "issue", "lane": A, "number": 11, "error": "gh rc=1"},
        {"kind": "recette", "lane": B, "number": None, "error": "json illisible"},
    ])
    texte = bqr.render_board(b)
    assert "# Lectures impossibles (la mesure a echoue pour ces la)" in texte
    assert f"  {A} : #11 — gh rc=1" in texte
    assert f"  {B} : tour de recette — json illisible" in texte


def test_le_rendu_est_deterministe():
    """Le meme tableau rend le meme texte, deux fois : le module ne garde
    aucun etat entre deux appels."""
    b = _board(drawn=2, families=[_famille("X", [_item(1, "a")])],
               lanes={A: _lane(assigned=1, remaining=[1])})
    assert bqr.render_board(b) == bqr.render_board(b)


def test_le_json_du_tableau_est_identique_a_un_json_dumps():
    """La forme JSON est celle de l'organe d'AVANT : memes separateurs,
    memes accents, memes indentations."""
    import json

    b = _board(drawn=1, families=[_famille("X", [_item(1, "accentué")])])
    assert bqr.render_board_json(b) == json.dumps(b, ensure_ascii=False, indent=1)
    assert "accentué" in bqr.render_board_json(b)


# --- les LIBELLES que l'organe dit a l'operateur -----------------------------


def test_le_refus_d_un_grain_attribuee_deux_fois_nomme_les_deux_lanes():
    assert bqr.refus_attribuee_deux_fois(5, A, B) == f"#5 attribuee deux fois ({A} et {B})"


def test_le_refus_d_un_grain_delivered_nomme_l_urne_triee():
    """Les urnes de clôture sont TRIÉES : l'ordre d'un ensemble ne doit
    pas commander le texte."""
    urnes = {"myia-po-2028:CoursIA-3", "myia-ai-01:CoursIA",
             "myia-po-2025:CoursIA-2"}
    texte = bqr.refus_grain_delivered(7, "myia-po-2029:CoursIA", urnes)
    assert texte == (
        "#7 est un grain `delivered` (label `candidate-delivered`) : "
        "l'urne de cloture n'appartient pas a la lane worker myia-po-2029:CoursIA "
        "(myia-ai-01:CoursIA, myia-po-2025:CoursIA-2, myia-po-2028:CoursIA-3)")


def test_les_messages_du_cli_sont_les_libelles_de_l_organe():
    """Chaque message dit ce qu'il dit, et rien de plus."""
    assert bqr.msg_refus(ValueError("#5 attribuee deux fois")) == (
        "REFUS: #5 attribuee deux fois")
    assert bqr.msg_repartition_enregistree("/tmp/draw.json", 3) == (
        "repartition enregistree : /tmp/draw.json (3 issues)")
    assert bqr.msg_avertissement_cap(A, 9, "charge : 3") == (
        f"AVERTISSEMENT cap : {A} #9 -- charge : 3")
    assert bqr.msg_avertissement_flux(A, 99, "sans flux declare") == (
        f"AVERTISSEMENT flux : {A} #99 -- sans flux declare")
    assert bqr.msg_flux_non_mesure("gh rc=1") == (
        "(flux NON MESURE : lecture du fil impossible -- gh rc=1)")
    assert bqr.msg_prs_non_mesurees("gh rc=1") == (
        "(PRs ouvertes NON MESUREES : lecture impossible -- gh rc=1)")
    assert bqr.msg_adherence_non_mesuree("gh rc=1") == (
        "(adherence NON MESUREE : lecture des PRs ouvertes impossible -- gh rc=1)")
    assert bqr.msg_injoignable("FileNotFoundError", "binaire gh introuvable") == (
        "UNKNOWN: belt_queues injoignable (FileNotFoundError) — binaire gh introuvable")
    assert bqr.msg_illisible(2, 2, 11, "gh rc=1") == (
        "UNKNOWN: belt_queues illisible (2/2 issues de l'assiette non lisibles) "
        "— premiere : #11 (gh rc=1)")


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
