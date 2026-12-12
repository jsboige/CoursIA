"""Tests du module pur scripts/notebook_tools/solution_leaks_detect.py.

Le module est PUR : il recoit du texte ou des structures deja lues et rend des
structures. Les tests ci-dessous couvrent les cas nominaux, les bords (source
vide, entree absente), les cas propres au domaine (faux positifs connus,
rappels de fiabilite) et la PURETE du module, prouvee sur son ARBRE
SYNTAXIQUE -- avec son TEMOIN NEGATIF : le detecteur d'impurete doit rougir
sur un module impur, sinon il ne prouve rien.
"""
import ast
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from solution_leaks_detect import (  # noqa: E402
    commented_template_stub,
    exercise_with_run_lean_snippet,
    get_parent_header_key,
    intervening_section_breaks_attribution,
    scan_cells,
    skeleton_with_instructions_stub,
)

MODULE = Path(__file__).resolve().parent.parent / "solution_leaks_detect.py"


# --- helpers ------------------------------------------------------------------

def _md(*lignes):
    """Une cellule markdown."""
    return {"cell_type": "markdown", "metadata": {}, "source": list(lignes)}


def _code(*lignes):
    """Une cellule de code."""
    return {
        "cell_type": "code",
        "execution_count": None,
        "metadata": {},
        "outputs": [],
        "source": list(lignes),
    }


def _pos(source, marqueur):
    """La position du marqueur dans la source (le match de l'enonce)."""
    return source.index(marqueur)


# --- get_parent_header_key -----------------------------------------------------

def test_parent_sans_cellule_rend_root():
    assert get_parent_header_key([], 0, current_level=3) == "root"


def test_parent_cellule_sans_entete_rend_root():
    assert get_parent_header_key([_md("du texte")], 0, current_level=3) == "root"


def test_parent_un_ancetre_de_niveau_1():
    cells = [_md("# Partie A"), _md("## Exercices")]
    assert get_parent_header_key(cells, 1, current_level=3) == "1:Partie A"


def test_parent_deux_niveaux_d_ancetres():
    cells = [_md("# Partie A"), _md("## Exercices"), _md("### Exercice 1")]
    cle = get_parent_header_key(cells, 2, current_level=3)
    assert cle == "1:Partie A|2:Exercices"


def test_parent_meme_niveau_le_dernier_gagne():
    source = "## S1\n\n## S2\n\n### Exercice 1"
    cells = [_md(source)]
    cle = get_parent_header_key(
        cells, 0, current_level=3, match_pos=_pos(source, "### Exercice 1")
    )
    assert cle == "2:S2"


def test_parent_un_entete_apres_le_match_nest_pas_un_ancetre():
    source = "### Exercice 1\n\n## Plus tard"
    cells = [_md(source)]
    assert get_parent_header_key(cells, 0, current_level=3, match_pos=0) == "root"


def test_parent_niveau_deduit_du_cellule_quand_il_manque():
    source = "## Exercices\n\n### Exercice 1"
    cells = [_md(source)]
    assert get_parent_header_key(cells, 0, current_level=0) == "2:Exercices"


def test_parent_ancetre_de_niveau_superieur_a_l_exercice_ignore():
    source = "# Partie A\n\n## Exercices"
    cells = [_md(source)]
    assert get_parent_header_key(cells, 0, current_level=2) == "1:Partie A"


def test_parent_deux_grand_parents_differents_donnent_des_cles_differentes():
    a = [_md("# Partie A"), _md("## Exercices")]
    b = [_md("# Partie B"), _md("## Exercices")]
    assert get_parent_header_key(a, 1, current_level=3) != get_parent_header_key(
        b, 1, current_level=3
    )


def test_parent_cellule_non_markdown_au_bord():
    assert get_parent_header_key([_code("x = 1")], 0, current_level=3) == "root"


def test_parent_index_hors_plage_leve_une_erreur():
    with pytest.raises(IndexError):
        get_parent_header_key([], 7, current_level=3)


def test_parent_la_cle_est_stable_d_un_appel_a_l_autre():
    cells = [_md("# Partie A"), _md("## Exercices")]
    assert get_parent_header_key(
        cells, 1, current_level=3
    ) == get_parent_header_key(cells, 1, current_level=3)


def test_parent_absence_de_cells_leve_une_erreur():
    with pytest.raises(TypeError):
        get_parent_header_key(None, 0, current_level=3)


# --- intervening_section_breaks_attribution ----------------------------------

def test_rupture_entete_de_meme_niveau_coupe():
    cells = [_md("## Exercice 1 : faire"), _md("## Conclusion"), _code("x = 1")]
    assert intervening_section_breaks_attribution(cells, 0, 2) is True


def test_rupture_entete_plus_haut_coupe():
    cells = [_md("## Exercice 1"), _md("# Conclusion"), _code("x = 1")]
    assert intervening_section_breaks_attribution(cells, 0, 2) is True


def test_rupture_sous_entete_plus_profond_ne_coupe_pas():
    cells = [_md("## Exercice 1"), _md("### Indice"), _code("x = 1")]
    assert intervening_section_breaks_attribution(cells, 0, 2) is False


def test_rupture_aucun_entete_entre_ne_coupe_pas():
    cells = [_md("## Exercice 1"), _code("x = 1")]
    assert intervening_section_breaks_attribution(cells, 0, 1) is False


def test_rupture_cellule_d_enonce_sans_exercice_ne_coupe_pas():
    cells = [_md("## Introduction"), _md("## Conclusion"), _code("x = 1")]
    assert intervening_section_breaks_attribution(cells, 0, 2) is False


def test_rupture_sous_section_numerotee_coupe_toujours():
    cells = [_md("## Exercice 1"), _md("### 3.4 MaxSAT"), _code("x = 1")]
    assert intervening_section_breaks_attribution(cells, 0, 2) is True


def test_rupture_enonce_sans_numero_compte():
    cells = [_md("## Exercices"), _md("## Conclusion"), _code("x = 1")]
    assert intervening_section_breaks_attribution(cells, 0, 2) is True


def test_rupture_cellule_non_markdown_ignoree():
    cells = [_md("## Exercice 1"), _code("x = 1"), _code("y = 2")]
    assert intervening_section_breaks_attribution(cells, 0, 2) is False


def test_rupture_cellules_vides_renvoient_false():
    assert intervening_section_breaks_attribution([_md("## Exercice 1")], 0, 0) is False


# --- commented_template_stub ---------------------------------------------------

def test_commentaire_solution_commentee_avec_prompt_acceptee():
    source = "# solution commentee\nx = 1\nprint('Exercice a completer')"
    assert commented_template_stub(source) is True


def test_commentaire_definition_executable_refusee():
    source = "# commentaire\ndef foo():\n    return 1\nprint('TODO')"
    assert commented_template_stub(source) is False


def test_commentaire_ligne_executable_non_triviale_refusee():
    source = "# commentaire\nfor i in range(3):\n    print(i)\n# TODO"
    assert commented_template_stub(source) is False


def test_commentaire_sans_marqueur_de_prompt_refusee():
    assert commented_template_stub("x = 1\ny = 2") is False


def test_commentaire_source_vide_refusee():
    assert commented_template_stub("") is False


def test_commentaire_seulement_des_commentaires_sans_prompt_refuse():
    assert commented_template_stub("# juste un commentaire") is False


def test_commentaire_entree_absente_leve_une_erreur():
    with pytest.raises(AttributeError):
        commented_template_stub(None)


# --- skeleton_with_instructions_stub -------------------------------------------

def test_squelette_deux_marques_et_pass_final_accepte():
    source = (
        "# Instructions : 1. faire\n"
        "# Objectif : completer\n"
        "def foo():\n"
        "    pass"
    )
    assert skeleton_with_instructions_stub(source) is True


def test_squelette_une_seule_marque_refusee():
    source = "# Instructions : 1. faire\ndef foo():\n    pass"
    assert skeleton_with_instructions_stub(source) is False


def test_squelette_sans_pass_final_refuse():
    source = "# Instructions : x\n# Objectif : y\ndef foo():\n    return 1"
    assert skeleton_with_instructions_stub(source) is False


def test_squelette_print_apres_le_pass_accepte():
    source = (
        "# Instructions : x\n"
        "# Objectif : y\n"
        "def foo():\n"
        "    pass\n"
        "print('Fonction definie')"
    )
    assert skeleton_with_instructions_stub(source) is True


def test_squelette_pass_commente_exercice_accepte():
    source = "# Instructions : x\n# Objectif : y\n    pass  # Exercice 1"
    assert skeleton_with_instructions_stub(source) is True


def test_squelette_source_vide_refusee():
    assert skeleton_with_instructions_stub("") is False


def test_squelette_entree_absente_leve_une_erreur():
    with pytest.raises(TypeError):
        skeleton_with_instructions_stub(None)


# --- exercise_with_run_lean_snippet --------------------------------------------

_GUILLEMETS = chr(34) * 3

_HARNESS_LEAN = (
    "# Exercice 1 : observer le snippet\n"
    "snippet_ex1 = " + _GUILLEMETS + "import Lean\n"
    "#check 1 + 1\n"
    "#eval 2 + 2\n"
    + _GUILLEMETS + "\n"
    "resultat_ex1 = run_lean(snippet_ex1, timeout_s=30)\n"
    "print(resultat_ex1)\n"
)


def test_lean_harnais_complet_accepte():
    assert exercise_with_run_lean_snippet(_HARNESS_LEAN) is True


def test_lean_sans_appel_run_lean_refuse():
    source = _HARNESS_LEAN.replace("run_lean(", "execute(")
    assert exercise_with_run_lean_snippet(source) is False


def test_lean_sans_litteral_snippet_refuse():
    source = _HARNESS_LEAN.replace(
        "snippet_ex1 = " + _GUILLEMETS, "snippet_ex1 = '"
    )
    assert exercise_with_run_lean_snippet(source) is False


def test_lean_sans_entete_exercice_refuse():
    source = _HARNESS_LEAN.replace("# Exercice 1 : observer le snippet", "# Lecture")
    assert exercise_with_run_lean_snippet(source) is False


def test_lean_sans_capture_du_resultat_refuse():
    source = _HARNESS_LEAN.replace("resultat_ex1 = run_lean(", "run_lean(")
    assert exercise_with_run_lean_snippet(source) is False


def test_lean_une_preuve_dans_le_snippet_refusee():
    source = _HARNESS_LEAN.replace(
        "#check 1 + 1", "theorem foo : 1 + 1 = 2 := by rfl"
    )
    assert exercise_with_run_lean_snippet(source) is False


def test_lean_source_vide_refuse():
    assert exercise_with_run_lean_snippet("") is False


def test_lean_entree_absente_leve_une_erreur():
    with pytest.raises(TypeError):
        exercise_with_run_lean_snippet(None)


# --- scan_cells ----------------------------------------------------------------

def _code_complet():
    return _code("\n".join(f"ligne_{i} = {i}" for i in range(12)))


def test_scan_cellules_vides_ne_rendent_rien():
    assert scan_cells([], "n.ipynb") == []


def test_scan_exercice_avec_code_complet_donne_un_high():
    cells = [_md("## Exercice 1 : faire"), _code_complet()]
    constats = scan_cells(cells, "n.ipynb")
    assert [c["severity"] for c in constats] == ["HIGH"]


def test_scan_exercice_avec_squelette_ne_rend_rien():
    cells = [_md("## Exercice 1 : faire"), _code("pass")]
    assert scan_cells(cells, "n.ipynb") == []


def test_scan_doublon_dans_le_meme_parent_donne_un_medium():
    cells = [
        _md("## Exercices"),
        _md("### Exercice 1 : a"),
        _code("pass"),
        _md("### Exercice 1 : b"),
        _code("pass"),
    ]
    constats = scan_cells(cells, "n.ipynb")
    assert [c["severity"] for c in constats] == ["MEDIUM"]


def test_scan_doublon_dans_des_parents_differents_ne_rend_rien():
    cells = [
        _md("# Partie A"),
        _md("## Exercices"),
        _md("### Exercice 1 : a"),
        _code("pass"),
        _md("# Partie B"),
        _md("## Exercices"),
        _md("### Exercice 1 : b"),
        _code("pass"),
    ]
    assert scan_cells(cells, "n.ipynb") == []


def test_scan_soumis_par_avec_code_complet_donne_un_high():
    cells = [
        _md("## Exercice 1 : faire\n\nsoumis par un etudiant"),
        _code_complet(),
    ]
    constats = scan_cells(cells, "n.ipynb")
    assert [c["severity"] for c in constats] == ["HIGH"]
    assert "soumis par" in constats[0]["message"]


def test_scan_squelette_fuant_donne_un_low():
    cells = [
        _md("## Exercice 1 : faire"),
        _code("# def foo():\n#     return 1\n# TODO completer"),
    ]
    constats = scan_cells(cells, "n.ipynb")
    assert [c["severity"] for c in constats] == ["LOW"]


def test_scan_le_chemin_est_porte_par_le_constat():
    cells = [_md("## Exercice 1 : faire"), _code_complet()]
    constats = scan_cells(cells, "mon/carnet.ipynb")
    assert constats[0]["path"] == "mon/carnet.ipynb"


def test_scan_cellules_absentes_levent_une_erreur():
    with pytest.raises(TypeError):
        scan_cells(None, "n.ipynb")


# --- purete : l'arbre syntaxique du module -------------------------------------

MODULES_INTERDITS = frozenset({
    "argparse", "asyncio", "datetime", "http", "io", "logging", "os", "pathlib",
    "pickle", "random", "requests", "shutil", "socket", "sqlite3", "subprocess",
    "tempfile", "time", "urllib", "uuid",
})

APPELS_INTERDITS = frozenset({
    "open", "print", "input", "eval", "exec", "compile", "exit", "quit",
    "__import__", "breakpoint",
})


def impuretes(source):
    """Les impuretés d'un module, lues sur son ARBRE SYNTAXIQUE.

    Un module est impur s'il importe un module a effet de bord (le disque, le
    reseau, l'horloge), s'il appelle une fonction a effet de bord, s'il leve
    SystemExit ou s'il porte un point d'entree. La lecture est STATIQUE : elle
    ne suppose rien du contexte d'execution.
    """
    arbre = ast.parse(source)
    trouvees = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in MODULES_INTERDITS:
                    trouvees.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            if noeud.level == 0 and noeud.module:
                if noeud.module.split(".")[0] in MODULES_INTERDITS:
                    trouvees.append(f"from {noeud.module} import ...")
        elif isinstance(noeud, ast.Call):
            # Seuls les appels NOMMES sont signales : un appel par attribut
            # (re.compile, str.join, ...) n'a pas d'effet de bord par
            # lui-meme -- l'import d'un module a effet de bord, lui, l'est.
            if isinstance(noeud.func, ast.Name) and noeud.func.id in APPELS_INTERDITS:
                trouvees.append(f"appel {noeud.func.id}()")
        elif isinstance(noeud, ast.Raise):
            exc = noeud.exc
            if isinstance(exc, ast.Call) and isinstance(exc.func, ast.Name):
                if exc.func.id == "SystemExit":
                    trouvees.append("raise SystemExit")
        elif isinstance(noeud, ast.If):
            test = noeud.test
            if (
                isinstance(test, ast.Compare)
                and isinstance(test.left, ast.Name)
                and test.left.id == "__name__"
            ):
                trouvees.append("point d'entree __main__")
    return trouvees


def test_purete_le_module_ne_porte_aucune_impurete():
    assert impuretes(MODULE.read_text(encoding="utf-8")) == []


def test_purete_temoin_negatif_le_detecteur_rogit_sur_un_module_impur():
    impur = """
import os
from pathlib import Path


def lire(chemin):
    with open(chemin, "r", encoding="utf-8") as f:
        return f.read()


def main():
    print(lire(os.getcwd()))
    raise SystemExit(1)


if __name__ == "__main__":
    main()
"""
    trouvees = impuretes(impur)
    assert "import os" in trouvees
    assert "from pathlib import ..." in trouvees
    assert "appel open()" in trouvees
    assert "appel print()" in trouvees
    assert "raise SystemExit" in trouvees
    assert "point d'entree __main__" in trouvees


def test_purete_temoin_le_detecteur_accepte_un_module_pur():
    pur = """
import re


def sous_titre(source):
    return re.sub(r"^#+\s*", "", source)
"""
    assert impuretes(pur) == []


def test_purete_le_module_n_importe_pas_l_organe():
    """Le module n'importe ni l'organe ni lui-meme : pas d'aller-retour."""
    arbre = ast.parse(MODULE.read_text(encoding="utf-8"))
    importes = set()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                importes.add(alias.name.split(".")[0])
        elif isinstance(noeud, ast.ImportFrom) and noeud.level == 0 and noeud.module:
            importes.add(noeud.module.split(".")[0])
    assert "detect_solution_leaks" not in importes
    assert "solution_leaks_detect" not in importes
