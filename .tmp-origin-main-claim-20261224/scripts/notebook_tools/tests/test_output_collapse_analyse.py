"""Tests de la couche d'analyse pure output_collapse_analyse.py (T7, #26364).

Trois familles : comportement du module (signature, magnitude, exemptions,
justification de corps de PR, decompte des non traites), controle de purete
sur l'arbre syntaxique (aucune E/S, aucune horloge, aucun print), et controle
que l'organe check_output_collapse.py ne redefinit aucune fonction deplacee
et continue d'exposer les noms extraits.
"""
import ast
import copy
import sys
from pathlib import Path

ICI = Path(__file__).resolve().parent
OUTILS = ICI.parent
sys.path.insert(0, str(OUTILS))

import output_collapse_analyse as analyse  # noqa: E402
import check_output_collapse as organe  # noqa: E402

SOURCE_MODULE = OUTILS / "output_collapse_analyse.py"
SOURCE_ORGANE = OUTILS / "check_output_collapse.py"

FONCTIONS_DEPLACEES = (
    "analyze",
    "parse_collapse_justification",
    "classify_justification_reason",
    "_unaddressed",
    "_strip_exempt_lines",
    "_diagnostic_fraction",
    "_apply_moved_content",
    "_cell_output_text",
    "_code_cells",
    "_normalize",
    "_text_of",
    "_cell_chars",
)

CONSTANTES_DEPLACEES = (
    "BASE_FLOOR",
    "MAGNITUDE_FACTOR",
    "SIGNATURE_FACTOR",
    "MOVED_GAIN_FRACTION",
    "DIAGNOSTIC_LINE_FRACTION",
    "DEGRADATION_RE",
    "EXEMPT_FP_PATTERNS",
    "DIAGNOSTIC_RE",
    "JUSTIFICATION_HEADER",
    "JUSTIFICATION_CELL",
    "ACCEPTED_JUSTIFICATION_RE",
    "REFUSED_JUSTIFICATION_RE",
)

LONG = "x" * 1000
SKIP_NOTICE = ("[INFO] API non configuree - execution sautee\n"
               "Configurez OPENAI_API_KEY pour executer les exemples\n")
AVERTISSEMENTS = "".join(
    "warning CS8632: Une reference nullable est requise %d\n" % i
    for i in range(30))
BASE_EXEMPT = "x" * 600
TETES_EXEMPTES = {
    "transformers": (
        "[transformers] the fast path is not available because one of the"
        " required library is not installed.\n"
        "Falling back to torch implementation.\n"
        "loading weights: 0%|          | 0/320\n"),
    "sdpa fallback": (
        "Loading checkpoint: sdpa fallback engaged due to flash attention"
        " absence.\n"
        "model output: tensor([0.1, 0.2, 0.3])\n"),
    "allow_fallback": (
        "torch.backends.cuda.allow_fallback = True\n"
        "model output: tensor([0.1, 0.2, 0.3])\n"),
    "flash-attn": (
        "flash-attn fallback engaged, torch native attention used\n"
        "model output: tensor([0.1, 0.2, 0.3])\n"),
    ".env non trouve": (
        "warning: .env non trouve, utilisation variables environnement\n"
        "verification gpu...\n"
        "model output: tensor([0.1, 0.2, 0.3])\n"),
}


def cellule_code(cid, text):
    sortie = {"output_type": "stream", "name": "stdout", "text": text}
    if cid is None:
        return {"cell_type": "code", "outputs": [sortie]}
    return {"cell_type": "code", "id": cid, "outputs": [sortie]}


def carnet(code_cells):
    return {"cells": [cellule_code(k, t) for k, t in code_cells],
            "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


def base(code_cells, added=False):
    return None if added else carnet(code_cells)


# --- comportement : les deux signaux ---------------------------------------

def test_la_signature_sonne_sur_le_motif_nouveau():
    got = analyse.analyze(base([("a", LONG)]), carnet([("a", SKIP_NOTICE)]))
    assert got["regressed"]
    assert [f["kind"] for f in got["cells"]] == ["signature"]
    assert got["cells"][0]["cell"] == "a"
    assert got["cells"][0]["base"] == len(LONG)
    assert got["cells"][0]["head"] == len(SKIP_NOTICE)
    assert got["cells"][0]["motif"] == "non configure"


def test_la_signature_est_aveugle_aux_accents():
    got = analyse.analyze(
        base([("a", LONG)]),
        carnet([("a", "Execution sautée (API non configurée)\n")]))
    assert got["cells"] and got["cells"][0]["kind"] == "signature"


def test_la_signature_sonne_meme_quand_la_cellule_grossit():
    got = analyse.analyze(
        base([("a", LONG)]), carnet([("a", "skipped 0 tests\n" + "x" * 1500)]))
    assert any(f["kind"] == "signature" for f in got["cells"]), got["cells"]


def test_la_signature_ne_sonne_pas_si_le_motif_etait_deja_en_base():
    got = analyse.analyze(
        base([("a", "execution sautee\n" + LONG)]),
        carnet([("a", "execution sautee\n" + "y" * 40)]))
    assert [f["kind"] for f in got["cells"]] == ["magnitude"]


def test_la_magnitude_sonne_sur_une_perte_d_un_ordre_de_grandeur():
    got = analyse.analyze(base([("a", LONG)]), carnet([("a", "y" * 40)]))
    assert got["regressed"]
    assert [f["kind"] for f in got["cells"]] == ["magnitude"]
    assert got["cells"][0]["factor"] == 25.0


def test_la_magnitude_ne_sonne_pas_juste_sous_le_facteur():
    got = analyse.analyze(base([("a", "x" * 1000)]), carnet([("a", "x" * 101)]))
    assert got["cells"] == []


def test_la_magnitude_sonne_au_seuil_exact_du_facteur():
    got = analyse.analyze(base([("a", "x" * 1000)]), carnet([("a", "x" * 100)]))
    assert [f["kind"] for f in got["cells"]] == ["magnitude"]
    assert got["cells"][0]["factor"] == 10.0


def test_variation_benigne_silencieuse():
    got = analyse.analyze(base([("a", LONG)]), carnet([("a", "x" * 700)]))
    assert got["cells"] == [] and not got["regressed"]


def test_base_sous_le_plancher_silencieuse():
    got = analyse.analyze(base([("a", "x" * 499)]), carnet([("a", "y")]))
    assert got["cells"] == []


def test_base_au_plancher_est_jugee():
    got = analyse.analyze(base([("a", "x" * 500)]), carnet([("a", "y")]))
    assert [f["kind"] for f in got["cells"]] == ["magnitude"]


def test_croissance_silencieuse():
    got = analyse.analyze(base([("a", LONG)]), carnet([("a", "x" * 5000)]))
    assert got["cells"] == []


def test_cellule_supprimee_silencieuse():
    got = analyse.analyze(base([("a", LONG), ("b", LONG)]),
                          carnet([("a", LONG)]))
    assert got["cells"] == [] and not got["regressed"]


def test_carnet_ajoute_jamais_juge():
    got = analyse.analyze(None, carnet([("a", SKIP_NOTICE)]))
    assert got["added"] is True and not got["regressed"]
    assert got["cells"] == []
    assert got["head_total"] == len(SKIP_NOTICE)


def test_decalage_d_indice_non_impute():
    got = analyse.analyze(base([("a", LONG)]),
                          carnet([("zz", "y"), ("a", LONG)]))
    assert got["cells"] == []


def test_totaux_de_volume():
    got = analyse.analyze(base([("a", "x" * 600), ("b", "y" * 600)]),
                          carnet([("a", "x" * 600), ("b", "z" * 10)]))
    assert got["base_total"] == 1200
    assert got["head_total"] == 610
    assert [f["cell"] for f in got["cells"]] == ["b"]


def test_l_ordre_des_constats_suit_les_cellules_de_tete():
    got = analyse.analyze(
        base([("a", LONG), ("b", LONG)]),
        carnet([("b", "skipped\n"), ("a", "skipped\n")]))
    assert [f["cell"] for f in got["cells"]] == ["b", "a"]


def test_analyze_ne_mute_pas_ses_entrees():
    b = base([("a", LONG)])
    h = carnet([("a", "y" * 40)])
    b_copie, h_copie = copy.deepcopy(b), copy.deepcopy(h)
    analyse.analyze(b, h)
    assert b == b_copie and h == h_copie


# --- comportement : exemptions ---------------------------------------------

def test_purge_de_diagnostic_exempte():
    got = analyse.analyze(base([("a", AVERTISSEMENTS)]),
                          carnet([("a", "Build succeeded.\n")]))
    assert got["cells"][0]["kind"] == "exempt-diagnostic"
    assert got["cells"][0]["diagnostic_fraction"] >= 0.8
    assert not got["regressed"]


def test_purge_qui_avale_une_vraie_sortie_sonne():
    got = analyse.analyze(
        base([("a", AVERTISSEMENTS + "real: " + "z" * 900 + "\n")]),
        carnet([("a", "real: " + "z" * 50 + "\n")]))
    assert got["cells"][0]["kind"] == "magnitude"
    assert got["regressed"]


def test_chaque_marqueur_exempt_tait_sa_propre_ligne():
    for label, tete in TETES_EXEMPTES.items():
        got = analyse.analyze(base([("x", BASE_EXEMPT)]),
                              carnet([("x", tete)]))
        assert got["cells"] == [], (label, got["cells"])


def test_cooccurrence_ligne_exempte_plus_degradation_sonne():
    tete = ("Loading checkpoint: sdpa fallback engaged due to flash attention"
            " absence.\n"
            "ComfyUI non disponible : generation skippee.\n"
            "model output: tensor([0.1, 0.2, 0.3])\n")
    got = analyse.analyze(base([("x", BASE_EXEMPT)]), carnet([("x", tete)]))
    assert len(got["cells"]) == 1
    assert got["cells"][0]["kind"] == "signature"
    assert "non disponible" in got["cells"][0]["motif"]


def test_retrait_de_ligne_et_non_du_motif():
    tete = TETES_EXEMPTES["transformers"]
    assert "not available" in tete
    got = analyse.analyze(base([("x", BASE_EXEMPT)]), carnet([("x", tete)]))
    assert got["cells"] == []


# --- comportement : contenu deplace au niveau du diff ----------------------

def test_contenu_deplace_exempte_au_niveau_du_diff():
    rows = [analyse.analyze(base([("a", LONG * 3)]), carnet([("a", "y" * 30)])),
            analyse.analyze(None, carnet([("b", "z" * 1500)]))]
    analyse._apply_moved_content(rows)
    assert rows[0]["cells"][0]["kind"] == "exempt-moved"
    assert rows[0]["cells"][0]["moved_gain"] == 1500
    assert not rows[0]["regressed"]


def test_gain_deplace_insuffisant_n_exempte_pas():
    rows = [analyse.analyze(base([("a", LONG * 3)]), carnet([("a", "y" * 30)])),
            analyse.analyze(None, carnet([("b", "z" * 300)]))]
    analyse._apply_moved_content(rows)
    assert rows[0]["cells"][0]["kind"] == "magnitude"
    assert rows[0]["regressed"]


def test_contenu_deplace_n_exempte_jamais_une_signature():
    rows = [analyse.analyze(base([("a", LONG)]), carnet([("a", SKIP_NOTICE)])),
            analyse.analyze(None, carnet([("b", "z" * 5000)]))]
    analyse._apply_moved_content(rows)
    assert rows[0]["cells"][0]["kind"] == "signature"
    assert rows[0]["regressed"]


def test_contenu_deplace_sans_constat_ne_mute_rien():
    rows = [analyse.analyze(base([("a", LONG)]), carnet([("a", LONG)])),
            analyse.analyze(None, carnet([("b", "z" * 1500)]))]
    analyse._apply_moved_content(rows)
    assert rows[0]["cells"] == [] and not rows[0]["regressed"]


def test_contenu_deplace_sur_plusieurs_lignes():
    rows = [analyse.analyze(base([("a", LONG * 4), ("b", LONG * 4)]),
                            carnet([("a", "y" * 30), ("b", "y" * 30)])),
            analyse.analyze(None, carnet([("c", "z" * 9000)]))]
    analyse._apply_moved_content(rows)
    assert {f["kind"] for f in rows[0]["cells"]} == {"exempt-moved"}
    assert not rows[0]["regressed"]


# --- comportement : cellules et textes -------------------------------------

def test_text_of_accepte_chaine_et_liste():
    assert analyse._text_of("abc") == "abc"
    assert analyse._text_of(["a", "b", 3]) == "ab3"
    assert analyse._text_of(None) == ""
    assert analyse._text_of(42) == "42"


def test_cell_output_text_concatene_text_et_text_plain():
    cell = {"outputs": [
        {"output_type": "stream", "text": ["a", "b"]},
        {"output_type": "execute_result", "data": {"text/plain": ["c", 1]}},
        {"output_type": "display_data", "data": {"image/png": "xxx"}},
        {"output_type": "error", "traceback": ["ignored"]},
    ]}
    assert analyse._cell_output_text(cell) == "abc1"
    assert analyse._cell_chars(cell) == 4


def test_cell_output_text_tolere_outputs_absents_ou_nuls():
    assert analyse._cell_output_text({}) == ""
    assert analyse._cell_output_text({"outputs": None}) == ""
    assert analyse._cell_chars({"outputs": []}) == 0


def test_code_cells_par_id_et_position():
    nb = {"cells": [
        {"cell_type": "markdown", "id": "md"},
        {"cell_type": "code", "id": "a", "outputs": []},
        {"cell_type": "code", "outputs": []},
        {"cell_type": "raw", "outputs": []},
        {"cell_type": "code", "id": "b", "outputs": []},
    ]}
    got = analyse._code_cells(nb)
    assert list(got) == ["a", "@2", "b"]
    assert got["@2"] is nb["cells"][2]


def test_code_cells_sur_carnet_absent():
    assert analyse._code_cells(None) == {}
    assert analyse._code_cells({}) == {}
    assert analyse._code_cells({"cells": None}) == {}


def test_normalize_minuscule_sans_accents():
    assert analyse._normalize("Exécution Sautée (non configuré)") == (
        "execution sautee (non configure)")


def test_strip_exempt_lines_retire_les_lignes_exemptes():
    texte = ("premiere ligne\nsdpa fallback engaged\ntroisieme ligne\n")
    assert analyse._strip_exempt_lines(texte) == "premiere ligne\ntroisieme ligne"
    assert analyse._strip_exempt_lines("") == ""


def test_diagnostic_fraction_ponderee_par_les_caracteres():
    reelle = "z" * 900
    assert analyse._diagnostic_fraction(AVERTISSEMENTS + reelle + "\n",
                                        reelle + "\n") == 1.0
    assert analyse._diagnostic_fraction(AVERTISSEMENTS + reelle + "\n",
                                        "\n") < 0.8
    assert analyse._diagnostic_fraction("", "") == 0.0


def test_diagnostic_fraction_compte_les_doublons():
    assert analyse._diagnostic_fraction("warning CS8632\n" * 21, "") == 1.0
    assert analyse._diagnostic_fraction("warning CS8632\nwarning CS8632\n",
                                        "warning CS8632\n") == 1.0
    # Une ligne conservee ne masque pas la ligne reelle retiree.
    assert analyse._diagnostic_fraction("warning CS8632\nreel\n",
                                        "warning CS8632\n") == 0.0


# --- comportement : justification de corps de PR ---------------------------

def test_justification_absente_ou_vide():
    assert analyse.parse_collapse_justification("") == {}
    assert analyse.parse_collapse_justification("## autre section") == {}
    assert analyse.parse_collapse_justification(
        "## Output-collapse justification\naucune cellule") == {}


def test_justification_forme_dash_cell():
    corps = ("## Output-collapse justification\n"
             "- Lean-7b-Examples.ipynb cell eb711ddb: API key absent\n"
             "## Section suivante\n")
    just = analyse.parse_collapse_justification(corps)
    assert just == {("Lean-7b-Examples.ipynb", "eb711ddb"): "API key absent"}


def test_justification_forme_diese_et_tiret_dans_l_id():
    corps = ("## Output-collapse justification\n"
             "- MyIA.AI.Notebooks/GenAI/Audio/Audio.ipynb#cell-text-to-music:"
             " faux positif\n")
    just = analyse.parse_collapse_justification(corps)
    assert ("MyIA.AI.Notebooks/GenAI/Audio/Audio.ipynb",
            "cell-text-to-music") in just


def test_justification_id_positionnel_et_motif_tronque():
    long_motif = "allegement declare " + "x" * 300
    corps = ("## Output-collapse justification\n"
             "- a/b.ipynb cell @8: " + long_motif + "\n")
    just = analyse.parse_collapse_justification(corps)
    assert ("a/b.ipynb", "@8") in just
    assert len(just[("a/b.ipynb", "@8")]) == 240


def test_justification_raison_vide():
    corps = "## Output-collapse justification\n- a/b.ipynb cell item:\n"
    just = analyse.parse_collapse_justification(corps)
    assert just == {("a/b.ipynb", "item"): ""}


def test_classification_des_raisons():
    for raison in ["API key not configured", "cle api absente",
                   "mode degrade accepte", "GPU absent", "skipped",
                   "demonstration sautee", "non disponible", "non installe",
                   "out of scope", "just prose"]:
        assert analyse.classify_justification_reason(raison) == "refused"
    for raison in ["faux positif (avertissement transformers)",
                   "allègement déclaré", "contenu déplacé",
                   "deplace vers cellule 6", "moved content"]:
        assert analyse.classify_justification_reason(raison) == "accepted"
    assert analyse.classify_justification_reason("") == "empty"
    assert analyse.classify_justification_reason("   ") == "empty"


def test_un_refus_prime_sur_un_motif_accepte():
    assert analyse.classify_justification_reason(
        "contenu deplace mais API key missing") == "refused"


def test_unaddressed_ne_garde_que_les_cellules_non_couvertes():
    corps = ("## Output-collapse justification\n"
             "- Foo.ipynb cell a: faux positif\n"
             "- Foo.ipynb cell b: API key not configured\n"
             "- Foo.ipynb cell c: allègement déclaré\n")
    just = analyse.parse_collapse_justification(corps)
    lignes = [{"notebook": "Foo.ipynb", "cells": [
        {"cell": "a", "kind": "signature", "factor": 5,
         "base": 100, "head": 20},
        {"cell": "b", "kind": "signature", "factor": 5,
         "base": 100, "head": 20},
        {"cell": "c", "kind": "signature", "factor": 5,
         "base": 100, "head": 20},
        {"cell": "d", "kind": "exempt-moved", "factor": 5,
         "base": 100, "head": 20},
    ]}]
    reste = analyse._unaddressed(lignes, just)
    assert [u["cell"] for u in reste] == ["b"]
    assert liste_keys(reste[0]) == ["notebook", "cell", "kind", "factor",
                                    "base", "head"]


def test_unaddressed_forme_de_chaque_entree():
    lignes = [{"notebook": "Bar.ipynb", "cells": [
        {"cell": "x", "kind": "magnitude", "factor": 12.5,
         "base": 900, "head": 70}]}]
    assert analyse._unaddressed(lignes, {}) == [
        {"notebook": "Bar.ipynb", "cell": "x", "kind": "magnitude",
         "factor": 12.5, "base": 900, "head": 70}]


def liste_keys(dico):
    return list(dico.keys())


def test_constantes_epinglees():
    assert analyse.BASE_FLOOR == 500
    assert analyse.MAGNITUDE_FACTOR == 10
    assert analyse.SIGNATURE_FACTOR == 2
    assert analyse.MOVED_GAIN_FRACTION == 0.5
    assert analyse.DIAGNOSTIC_LINE_FRACTION == 0.8


# --- purete : controle sur l'arbre syntaxique ------------------------------

MODULES_INTERDITS = {
    "os", "sys", "pathlib", "subprocess", "json", "time", "datetime",
    "random", "logging", "socket", "urllib", "requests", "shutil", "tempfile",
    "io", "builtins", "importlib", "signal", "threading", "multiprocessing",
}
MODULES_PERMIS = {"re", "unicodedata", "collections"}
APPELS_INTERDITS = {
    "open", "print", "input", "eval", "exec", "compile", "__import__",
    "exit", "quit", "breakpoint",
}


def _arbre_module():
    return ast.parse(SOURCE_MODULE.read_text(encoding="utf-8"))


def test_aucun_import_interdit_dans_le_module():
    arbre = _arbre_module()
    for node in ast.walk(arbre):
        if isinstance(node, ast.Import):
            for alias in node.names:
                racine = alias.name.split(".")[0]
                assert racine in MODULES_PERMIS, alias.name
                assert racine not in MODULES_INTERDITS, alias.name
        if isinstance(node, ast.ImportFrom):
            racine = (node.module or "").split(".")[0]
            assert node.level == 0, "import relatif interdit"
            assert racine in MODULES_PERMIS, node.module


def test_aucun_appel_interdit_dans_le_module():
    arbre = _arbre_module()
    for node in ast.walk(arbre):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in APPELS_INTERDITS, node.func.id


def test_le_module_n_ouvre_rien_et_n_a_pas_de_point_d_entree():
    arbre = _arbre_module()
    for node in ast.walk(arbre):
        assert not isinstance(node, ast.With), "bloc with (E/S) interdit"
        assert not isinstance(node, ast.AsyncWith), "bloc async with interdit"
    for node in arbre.body:
        if isinstance(node, ast.If):
            test = node.test
            assert not isinstance(test, ast.Compare), "garde __main__ interdite"
    assert not any(
        isinstance(node, ast.Attribute) and node.attr in (
            "environ", "system", "popen", "remove", "unlink", "write_text")
        for node in ast.walk(arbre))


def test_le_module_ne_reference_aucune_horloge():
    arbre = _arbre_module()
    noms = {node.id for node in ast.walk(arbre) if isinstance(node, ast.Name)}
    for interdit in ("time", "datetime", "monotonic", "perf_counter", "now"):
        assert interdit not in noms


def test_le_module_ne_journalise_ni_n_imprime():
    arbre = _arbre_module()
    for node in ast.walk(arbre):
        if isinstance(node, ast.Attribute):
            assert node.attr not in ("debug", "info", "warning", "error",
                                     "critical", "log")


# --- l'organe ne redefinit pas ce qui est deplace --------------------------

def _fonctions_toplevel(source):
    arbre = ast.parse(source)
    return {node.name for node in arbre.body
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))}


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    definies = _fonctions_toplevel(SOURCE_ORGANE.read_text(encoding="utf-8"))
    redefinies = sorted(set(FONCTIONS_DEPLACEES) & definies)
    assert not redefinies, (
        "l'organe redefinit une fonction deplacee dans le module pur : "
        + ", ".join(redefinies))


def test_l_organe_garde_ses_fonctions_impures():
    definies = _fonctions_toplevel(SOURCE_ORGANE.read_text(encoding="utf-8"))
    for nom in ("compare", "_git", "_cell_chars_at", "_find_restore_point",
                "history", "self_test", "_load_pr_body", "main"):
        assert nom in definies, nom


def test_l_organe_importe_le_module_pur():
    arbre = ast.parse(SOURCE_ORGANE.read_text(encoding="utf-8"))
    noms_importes = set()
    for node in arbre.body:
        if isinstance(node, ast.ImportFrom) and node.module == (
                "output_collapse_analyse"):
            noms_importes.update(alias.name for alias in node.names)
    assert set(FONCTIONS_DEPLACEES) <= noms_importes
    assert set(CONSTANTES_DEPLACEES) <= noms_importes


def test_l_organe_expose_les_memes_objets_que_le_module():
    for nom in FONCTIONS_DEPLACEES + CONSTANTES_DEPLACEES:
        assert hasattr(organe, nom), nom
        assert getattr(organe, nom) is getattr(analyse, nom), nom


def test_l_organe_garde_le_module_pur_dans_son_espace_de_noms():
    assert organe.analyze.__module__ == "output_collapse_analyse"
    assert organe.analyze is analyse.analyze
