"""Tests du module pur d'analyse de l'effondrement de source (#26364, T7).

`scripts/notebook_tools/source_collapse_analyse.py` est la COUCHE D'ANALYSE
de l'organe `scripts/notebook_tools/check_source_collapse.py` : il reçoit des
carnets déjà parsés et rend des structures. Aucune lecture de fichier, aucun
réseau, aucune écriture, aucune horloge, aucun journal, aucun `print` ; la
pureté est vérifiée sur l'ARBRE SYNTAXTIQUE, avec un témoin négatif, et
l'organe ne doit plus redéfinir les fonctions déplacées.
"""
from __future__ import annotations

import ast
import sys
from collections import Counter
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
TOOLS_DIR = REPO_ROOT / "scripts" / "notebook_tools"
sys.path.insert(0, str(TOOLS_DIR))

import check_source_collapse as csc  # noqa: E402
import source_collapse_analyse as sca  # noqa: E402

MODULE_PATH = TOOLS_DIR / "source_collapse_analyse.py"
ORGANE_PATH = TOOLS_DIR / "check_source_collapse.py"

NOMS_DEPLACES = (
    "analyze",
    "_python_statements",
    "_unterminated_count",
    "_has_ipython_magic",
    "_moved_fraction",
    "_format_delta",
    "_diagnostic_fraction",
    "_code_cells",
    "_normalize",
    "_cell_chars",
    "_removed_lines",
)

CONSTANTES = (
    "BASE_FLOOR",
    "LOSS_FLOOR",
    "LOSS_FRACTION",
    "MOVED_FRACTION",
    "MIN_MOVED_LINE_CHARS",
    "DIAGNOSTIC_LINE_FRACTION",
    "UNTERMINATED_DELTA_FLOOR",
)


def code_cell(cid, source, outputs=None):
    return {"cell_type": "code", "id": cid, "source": source,
            "outputs": outputs if outputs is not None else []}


def nb(code_cells):
    return {"cells": [code_cell(*c) for c in code_cells],
            "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


def nb_python(code_cells, added=False):
    """Carnet à noyau Python ; None quand le carnet est AJOUTÉ par la branche."""
    if added:
        return None
    carnet = nb(code_cells)
    carnet["metadata"] = {"kernelspec": {"name": "python3",
                                         "language": "python"}}
    return carnet


BIG = "\n".join("ligne_de_code_%d = %d" % (i, i) for i in range(400))
WARNINGS = "\n".join(
    "# warning CS8632: reference nullable requise %d" % i for i in range(60))
MOVED_BLOCK = "\n".join("bloc_deplace_%d = %d" % (i, i) for i in range(120))
STREAM = [{"output_type": "stream", "name": "stdout", "text": "resultat"}]


def kinds(row):
    return [f["kind"] for f in row["cells"]]


# --- Le comportement de `analyze` ------------------------------------------
def test_le_cas_fondateur_de_volume_sonne():
    """8425 -> 5309 : la perte mesurée de #15901 doit sonner."""
    base_src = "x" * 8425
    row = sca.analyze(nb_python([("c989_independent_v2", base_src)]),
                      nb([("c989_independent_v2", base_src[:5309])]))
    assert kinds(row) == ["magnitude"]
    assert row["regressed"] is True
    f = row["cells"][0]
    assert f["base"] == 8425 and f["head"] == 5309
    assert f["loss"] == 3116


def test_le_ratio_silencie_le_bruit_benin():
    row = sca.analyze(nb_python([("a", BIG)]), nb([("a", BIG[:7600])]))
    assert row["cells"] == [] and row["regressed"] is False


def test_le_plancher_absolu_silencie_une_petite_perte():
    small = "\n".join("x_%d = %d" % (i, i) for i in range(60))
    row = sca.analyze(nb_python([("a", small)]), nb([("a", small[:300])]))
    assert row["cells"] == []


def test_une_base_sous_le_plancher_reste_muette():
    row = sca.analyze(nb_python([("a", "x" * 400)]), nb([("a", "")]))
    assert row["cells"] == []


def test_une_croissance_reste_muette():
    row = sca.analyze(nb_python([("a", BIG)]), nb([("a", BIG + BIG)]))
    assert row["cells"] == []


def test_une_cellule_supprimee_ne_produit_aucun_constat():
    row = sca.analyze(nb_python([("a", BIG), ("b", BIG)]), nb([("a", BIG)]))
    assert row["cells"] == []


def test_un_carnet_ajoute_n_est_jamais_juge():
    row = sca.analyze(None, nb([("a", BIG)]))
    assert row["added"] is True and row["regressed"] is False
    assert row["cells"] == []


def test_le_contenu_deplace_est_exempte():
    base_head = MOVED_BLOCK + "\n" + BIG[:2000]
    row = sca.analyze(
        nb_python([("a", base_head), ("b", "court = 1")]),
        nb([("a", BIG[:2000]), ("b", MOVED_BLOCK + "\ncourt = 1")]))
    assert kinds(row) == ["exempt-moved"]
    assert row["regressed"] is False


def test_la_purge_de_diagnostic_est_exemptee():
    row = sca.analyze(nb_python([("a", WARNINGS + "\n" + BIG[:1500])]),
                      nb([("a", BIG[:1500])]))
    assert kinds(row) == ["exempt-diagnostic"]
    assert row["regressed"] is False


def test_une_purge_qui_avale_du_code_reste_signalee():
    mixed = WARNINGS + "\n" + BIG[:2500]
    row = sca.analyze(nb_python([("a", mixed)]), nb([("a", BIG[:300])]))
    assert kinds(row) == ["magnitude"]


def test_une_cellule_repliee_en_commentaire_est_structure():
    folded = "# " + BIG.replace("\n", "")
    row = sca.analyze(nb_python([("a", BIG)]),
                      nb_python([("a", folded, STREAM)]))
    assert kinds(row) == ["structure"]
    f = row["cells"][0]
    assert "emptied" in f["signals"] and "orphan-output" in f["signals"]
    assert f["base_body"] > 0 and f["head_body"] == 0
    assert row["regressed"] is True


def test_une_magic_line_est_un_producteur():
    row = sca.analyze(
        nb_python([("a", BIG)]),
        nb_python([("a", "# Telecharger\n!python x.py --symbols SPY",
                    STREAM)]))
    assert all(f["kind"] != "structure" for f in row["cells"])
    assert not any("orphan-output" in f["signals"] or "emptied" in f["signals"]
                   for f in row["cells"])


def test_le_signal_independant_du_kernel_sonne_sur_le_delta():
    base_items = [s + "\n" for s in BIG.split("\n")]
    head_items = [s for s in BIG.split("\n")]
    row = sca.analyze(nb_python([("a", base_items)]),
                      nb([("a", head_items)]))
    assert kinds(row) == ["unterminated"]
    f = row["cells"][0]
    assert f["signals"] == ["unterminated-items"]
    assert f["head_unterminated"] - f["base_unterminated"] >= 4
    assert row["regressed"] is True


def test_une_serialisation_caractere_par_caractere_reste_muette():
    perchar = list(BIG)
    row = sca.analyze(nb_python([("a", perchar)]), nb([("a", perchar)]))
    assert row["cells"] == []


def test_un_seul_item_sans_saut_de_ligne_reste_muet():
    base_items = ["ligne_1 = 1\n", "ligne_2 = 2\n", "ligne_3 = 3"]
    row = sca.analyze(nb_python([("a", base_items)]),
                      nb([("a", list(base_items))]))
    assert row["cells"] == []


def test_un_delta_sous_le_plancher_reste_muet():
    near = ["ligne_%d = %d\n" % (i, i) for i in range(10)]
    base_items = list(near)
    head_items = list(near)
    for i in (5, 6, 7):
        head_items[i] = head_items[i][:-1]
    row = sca.analyze(nb_python([("a", base_items)]),
                      nb([("a", head_items)]))
    assert row["cells"] == []


def test_un_noyau_non_python_ne_passe_pas_par_l_ast():
    carnet_base = {"cells": [code_cell("a", BIG)], "metadata": {}}
    carnet_tete = {"cells": [code_cell("a", "# commentaire", STREAM)],
                   "metadata": {}}
    row = sca.analyze(carnet_base, carnet_tete)
    assert all(f["kind"] != "structure" for f in row["cells"])


# --- Les assistants purs ---------------------------------------------------
def test_normalize_retire_les_accents_et_les_majuscules():
    assert sca._normalize("Référence") == "reference"
    assert sca._normalize("WARNING") == "warning"


def test_cell_chars_compte_la_source_jointe():
    assert sca._cell_chars(code_cell("a", ["ab", "cd"])) == 4
    assert sca._cell_chars(code_cell("a", "abc")) == 3


def test_unterminated_count_compte_les_items_sans_saut_de_ligne():
    assert sca._unterminated_count(None) == 0
    assert sca._unterminated_count({"source": "abc"}) == 0
    assert sca._unterminated_count(
        {"source": ["a\n", "b", "c\n"]}) == 1


def test_code_cells_ne_retient_que_les_cellules_de_code():
    carnet = {"cells": [
        {"cell_type": "markdown", "source": "x"},
        code_cell("a", "x"),
        {"cell_type": "code", "source": "y"},
    ]}
    cells = sca._code_cells(carnet)
    assert set(cells) == {"a", "@2"}
    assert sca._code_cells(None) == {}


def test_removed_lines_est_un_multiset():
    removed = sca._removed_lines("a\nb\nb\n", "a\n")
    assert removed == Counter({"b": 2})


def test_has_ipython_magic_suit_la_ligne_logique():
    assert sca._has_ipython_magic("!pip install x") is True
    assert sca._has_ipython_magic("x = 1\n%time y = 2\n") is True
    assert sca._has_ipython_magic('print("a"\n      % (b, c))\n') is False
    assert sca._has_ipython_magic("# %pas une magic\n") is False
    assert sca._has_ipython_magic("x = 1\n") is False


def test_python_statements_rend_none_quand_non_mesurable():
    assert sca._python_statements("") is None
    assert sca._python_statements("   \n\n") is None
    assert sca._python_statements("%matplotlib inline") is None
    assert sca._python_statements("!pip install x") is None
    assert sca._python_statements("def f(:\n") is None
    assert sca._python_statements("# rien\n") == 0
    assert sca._python_statements("x = 1\n") == 1
    assert sca._python_statements("%time\nx = 1\n") == 1


def test_diagnostic_fraction_est_ponderee_par_caracteres():
    removed = sca._removed_lines(
        "# warning CS8632: longue ligne de diagnostic\nx = 1\n", "")
    frac = sca._diagnostic_fraction(removed)
    assert 0.0 < frac < 1.0
    assert sca._diagnostic_fraction(Counter()) == 0.0


def test_moved_fraction_ignore_les_lignes_courtes():
    removed = sca._removed_lines(
        "    \n}\n)\n" + "vraie_ligne_longue = 1\n", "")
    assert sca._moved_fraction(removed, "    \n}\n)\n") < sca.MOVED_FRACTION
    assert sca._moved_fraction(Counter(), "") == 0.0


def test_format_delta_est_signe_et_nomme_l_absence_de_base():
    assert sca._format_delta({"loss": None, "ratio": None}) == "no baseline"
    assert sca._format_delta({"loss": -3116, "ratio": 0.37}) == (
        "-3116 chars, 37%")
    assert sca._format_delta({"loss": 50, "ratio": None}) == "+50 chars, n/a"


# --- La PURETÉ du module (vérifiée sur son ARBRE SYNTAXTIQUE) --------------
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "time", "socket", "urllib", "requests", "pathlib",
    "shutil", "logging", "io", "tempfile", "threading", "concurrent", "importlib",
    "pickle", "http", "ftplib", "datetime", "argparse", "asyncio",
}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "quit", "eval", "exec", "compile",
    "breakpoint", "__import__", "system", "run", "Popen", "sleep",
    "read_text", "write_text", "read_bytes", "write_bytes", "resolve", "exists",
    "is_file", "is_dir", "mkdir", "unlink", "rmdir", "rename", "replace",
    "iterdir", "rglob", "glob", "stat", "now", "today", "utcnow", "monotonic",
    "perf_counter", "time", "getLogger", "urlopen", "request", "connect",
    "socket", "touch", "remove", "rmtree", "main",
}

# La surface d'import est explicite : des bibliothèques standards sans effet
# (ast, re, unicodedata, collections) et les assistants purs des frères.
IMPORTS_PERMIS = {
    "__future__", "ast", "re", "unicodedata", "collections",
    "check_cell_source_parses", "check_output_failure_text",
    "check_output_flood",
}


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
            racine = (noeud.module or "").split(".")[0]
            if racine in MODULES_INTERDITS:
                fautes.append(f"import {noeud.module}")
            if racine == "check_source_collapse":
                fautes.append("import de l'organe")
        elif isinstance(noeud, ast.Call):
            plein = ast.unparse(noeud.func)
            nom = plein.split(".")[-1]
            if nom in APPELS_INTERDITS and plein != "re.compile":
                fautes.append(f"appel {nom}()")
        elif isinstance(noeud, ast.Attribute):
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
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
    """Ni réseau, ni horloge, ni disque, ni journal -- sur l'ARBRE."""
    fautes = _violations(MODULE_PATH.read_text(encoding="utf-8"))
    assert not fautes, "le module n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_n_importe_que_sa_surface_pure():
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    racines = set()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            racines.update(a.name.split(".")[0] for a in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            racines.add((noeud.module or "").split(".")[0])
    assert racines <= IMPORTS_PERMIS, racines


def test_le_module_n_importe_jamais_l_organe():
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_source_collapse" not in alias.name
        if isinstance(noeud, ast.ImportFrom):
            assert "check_source_collapse" not in (noeud.module or "")


def test_le_detecteur_de_purete_mord():
    """TEMOIN NÉGATIF : le détecteur doit voir une faute quand il y en a une."""
    fautes = _violations(
        "import subprocess\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "print('au niveau module')\n"
    )
    for attendu in ("import subprocess", "appel open()", "acces subprocess.run",
                    "effet au niveau module (ligne 7)"):
        assert attendu in fautes


def test_le_module_est_deterministe():
    """Mêmes entrées, mêmes sorties : le module ne tire rien du sien."""
    gauche = sca.analyze(nb_python([("a", BIG), ("b", BIG[:2000])]),
                         nb([("a", BIG[:5000]), ("b", BIG[:2000])]))
    droite = sca.analyze(nb_python([("a", BIG), ("b", BIG[:2000])]),
                         nb([("a", BIG[:5000]), ("b", BIG[:2000])]))
    assert gauche == droite


# --- Le CONTRAT avec l'organe ----------------------------------------------
def test_l_organe_expose_les_noms_extraits():
    for nom in NOMS_DEPLACES + CONSTANTES:
        assert hasattr(csc, nom), nom


def test_l_organe_et_le_module_partagent_les_memes_objets():
    for nom in NOMS_DEPLACES:
        assert getattr(csc, nom) is getattr(sca, nom), nom
    for nom in CONSTANTES:
        assert getattr(csc, nom) == getattr(sca, nom), nom


def test_l_organe_ne_redefinit_plus_les_fonctions_deplacees():
    """ANTI-DRIFT : l'organe ne doit plus porter de copie des fonctions."""
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    definies = {n.name for n in arbre.body if isinstance(n, ast.FunctionDef)}
    for nom in NOMS_DEPLACES:
        assert nom not in definies, (
            f"{nom} est encore défini dans l'organe : c'est une copie "
            "inline, elle se dériverait du module")
