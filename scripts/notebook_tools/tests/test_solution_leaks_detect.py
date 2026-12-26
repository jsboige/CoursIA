"""Tests du module pur scripts/notebook_tools/curriculum/solution_leaks_detect.py.

Le module est PUR : il recoit du texte ou des structures deja lues et rend des
structures. Les tests ci-dessous couvrent les cas nominaux, les bords (source
vide, entree absente), les cas propres au domaine (faux positifs connus,
rappels de fiabilite) et la PURETE du module, prouvee sur son ARBRE
SYNTAXIQUE -- avec son TEMOIN NEGATIF : le detecteur d'impurete doit rougir
sur un module impur, sinon il ne prouve rien.

Deux sites du module ne sont atteints par AUCUN carnet du depot : le constat
HIGH « soumis par » et l'aide `_numbered_subsection_header_between`. Les tests
ci-dessous les exercent nominalement, pour qu'une regression de ces branches
rougisse ici plutot qu'en production. Les derniers verrouillent le shim
d'import de l'organe : il ne touche a ``sys.path`` que si l'import echoue.
"""
import ast
import importlib.util
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from curriculum.solution_leaks_detect import (  # noqa: E402
    _numbered_subsection_header_between,
    commented_template_stub,
    exercise_with_run_lean_snippet,
    get_parent_header_key,
    intervening_section_breaks_attribution,
    scan_cells,
    skeleton_with_instructions_stub,
)

MODULE = Path(__file__).resolve().parent.parent / "curriculum" / "solution_leaks_detect.py"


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


# --- site 1 : le constat HIGH « soumis par » ------------------------------------
# Aucun carnet du depot ne porte « soumis par » sous un enonce : la branche
# n'est atteinte que par ces tests.

def test_scan_soumis_par_porte_la_cellule_et_le_remediateur():
    cells = [
        _md("## Exercice 1 : faire\n\nsoumis par un etudiant"),
        _code_complet(),
    ]
    constats = scan_cells(cells, "n.ipynb")
    assert len(constats) == 1
    assert constats[0]["severity"] == "HIGH"
    assert constats[0]["cell_type"] == "code"
    assert constats[0]["cell_index"] == 1
    assert constats[0]["exercise_num"] == "1"
    assert constats[0]["fix"] == "Relabel cell 0 from 'Exercice' to 'Exemple guide'"


def test_scan_soumis_par_avec_squelette_ne_donne_rien():
    cells = [
        _md("## Exercice 1 : faire\n\nsoumis par un etudiant"),
        _code("pass"),
    ]
    assert scan_cells(cells, "n.ipynb") == []


def test_scan_soumis_par_avec_code_trop_court_ne_donne_rien():
    # Une seule ligne de code : un squelette, pas une solution.
    cells = [
        _md("## Exercice 1 : faire\n\nsoumis par un etudiant"),
        _code("x = 1"),
    ]
    assert scan_cells(cells, "n.ipynb") == []


def test_scan_soumis_par_en_anglais_donne_le_meme_high():
    cells = [
        _md("## Exercise 2 : build\n\nSubmitted By a student"),
        _code_complet(),
    ]
    constats = scan_cells(cells, "n.ipynb")
    assert [c["severity"] for c in constats] == ["HIGH"]
    assert "soumis par" in constats[0]["message"]


def test_scan_soumis_par_avec_squelette_fuant_donne_le_low_seulement():
    # L'advisory LOW (squelette fuyant) est pose AVANT la sortie « soumis par » :
    # le constat est LOW, jamais HIGH.
    cells = [
        _md("## Exercice 1 : faire\n\nsoumis par un etudiant"),
        _code("# def foo():\n#     return 1\n# TODO completer"),
    ]
    constats = scan_cells(cells, "n.ipynb")
    assert [c["severity"] for c in constats] == ["LOW"]


# --- site 2 : `_numbered_subsection_header_between` ----------------------------
# Cette aide n'a AUCUN appelant de production : ni dans l'organe d'origine, ni
# dans le module, `intervening_section_breaks_attribution` ne l'invoque -- elle
# cherche le motif NUMEROTE directement (meme expression rationnelle, plus
# haut dans le module). L'aide reste un nom public, re-exporte par l'organe :
# ces tests l'exercent pour elle-meme, puis verifient qu'elle dit ce que dit
# le chemin de production.

def test_sous_section_numerotee_strictement_entre_rend_vrai():
    cells = [_md("## Exercice 1"), _md("### 3.4 MaxSAT"), _code("x = 1")]
    assert _numbered_subsection_header_between(cells, 0, 2) is True


def test_sous_section_numerotee_aux_bornes_ne_compte_pas():
    # Les bornes sont EXCLUSIVES : le motif dans l'enonce ou dans la cellule de
    # code ne rompt pas l'attribution.
    enonce_porteur = [_md("## Exercice 1\n\n### 3.4 MaxSAT"), _code("x = 1")]
    assert _numbered_subsection_header_between(enonce_porteur, 0, 1) is False
    code_porteur = [_md("## Exercice 1"), _md("### 3.4 MaxSAT")]
    assert _numbered_subsection_header_between(code_porteur, 0, 1) is False


def test_sous_entete_interne_d_exercice_ne_compte_pas():
    for interne in ("### Indice", "### Etape 1 : lire", "### Solution", "### Reponses"):
        cells = [_md("## Exercice 1"), _md(interne), _code("x = 1")]
        assert _numbered_subsection_header_between(cells, 0, 2) is False, interne


def test_sous_section_numerotee_de_niveau_2_compte_aussi():
    cells = [_md("### Exercice 1"), _md("## 6.1 Diagrammes 2D"), _code("x = 1")]
    assert _numbered_subsection_header_between(cells, 0, 2) is True


def test_sous_section_numerotee_au_milieu_d_une_cellule_compte():
    cells = [_md("## Exercice 1"), _md("du texte\n\n### 3.4 MaxSAT\n\nsuite"), _code("x = 1")]
    assert _numbered_subsection_header_between(cells, 0, 2) is True


def test_sous_section_numerotee_sans_titre_ne_compte_pas():
    # « ### 3 » sans titre apres le numero n'est pas une sous-section numerotee.
    cells = [_md("## Exercice 1"), _md("### 3"), _code("x = 1")]
    assert _numbered_subsection_header_between(cells, 0, 2) is False


def test_sous_section_numerotee_dans_une_cellule_de_code_ne_compte_pas():
    cells = [_md("## Exercice 1"), _code("# ### 3.4 MaxSAT"), _code("x = 1")]
    assert _numbered_subsection_header_between(cells, 0, 2) is False


def test_sous_section_numerotee_bornes_vides_rend_faux():
    assert _numbered_subsection_header_between([_md("## Exercice 1")], 0, 0) is False


def test_sous_section_numerotee_l_aide_et_le_chemin_de_production_disent_la_meme_chose():
    # Le chemin de production (intervening_section_breaks_attribution) et l'aide
    # rendent le meme verdict sur une sous-section numerotee PLUS PROFONDE que
    # l'enonce : c'est le seul cas ou l'aide apporterait quelque chose.
    cells = [_md("## Exercice 1 : faire"), _md("### 3.4 MaxSAT"), _code_complet()]
    assert _numbered_subsection_header_between(cells, 0, 2) is True
    assert intervening_section_breaks_attribution(cells, 0, 2) is True
    # De bout en bout : la sous-section numerotee rompt l'attribution, le code
    # complet n'est pas un constat de l'exercice.
    assert scan_cells(cells, "n.ipynb") == []


def test_scan_sans_sous_section_numerotee_garde_le_high():
    # Temoin : un sous-entete d'exercice, plus profond et NON numerote, ne rompt
    # pas l'attribution -- le HIGH est rendu.
    cells = [_md("## Exercice 1 : faire"), _md("### Indice"), _code_complet()]
    constats = scan_cells(cells, "n.ipynb")
    assert [c["severity"] for c in constats] == ["HIGH"]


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
    pur = r"""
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


# --- l'organe : import du module sans effet de bord ----------------------------
# L'organe scripts/notebook_tools/detect_solution_leaks.py importe le module
# SANS toucher a ``sys.path`` quand il est deja importable (un test, un import
# voisin, le mode script ou le dossier du script est deja sur ``sys.path``).
# Son dossier n'y est insere QUE sur l'echec de l'import propre -- meme shim
# que scripts/check_pr_perimeter.py. Ces tests verrouillent les deux branches
# et les modes d'entree de l'organe (script isole, ``-m`` depuis la racine,
# chargement par son chemin).

ORGANE = MODULE.parent.parent / "detect_solution_leaks.py"
RACINE = MODULE.parents[3]


def _charge_organe(nom):
    """Charge l'organe par son chemin, sous un nom de module distinct."""
    spec = importlib.util.spec_from_file_location(nom, ORGANE)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_organe_ne_touche_pas_sys_path_quand_le_module_est_importable():
    avant = list(sys.path)
    organe = _charge_organe("detect_solution_leaks_sonde")
    # Egalite EXACTE de la liste : le dossier est deja sur ``sys.path`` (cette
    # suite l'y a mis), une insertion le DUPLIQUERAIT en tete -- un test par
    # appartenance ne verrait rien.
    assert sys.path == avant
    # Identite unique : l'organe re-exporte le module DEJA importe par cette
    # suite, pas une seconde copie chargee par un autre chemin.
    assert organe.scan_cells is sys.modules["curriculum.solution_leaks_detect"].scan_cells
    assert organe.scan_cells([], "x.ipynb") == []


def test_organe_insere_son_dossier_seulement_sur_l_echec_de_l_import(monkeypatch):
    # L'organe insere le dossier notebook_tools (son propre dossier, un
    # cran au-dessus de `curriculum/`) pour rendre le paquet importable.
    outils = str(MODULE.parent.parent)
    # On masque ce dossier et on oublie le module deja importe :
    # l'import propre doit echouer, l'organe doit alors inserer son dossier.
    # Une COPIE : l'organe insere dans la liste qu'il reçoit, qui est celle-ci.
    masque = [p for p in sys.path if str(Path(p).resolve()) != str(Path(outils).resolve())]
    avant = list(masque)
    monkeypatch.setattr(sys, "path", masque)
    monkeypatch.delitem(sys.modules, "curriculum.solution_leaks_detect", raising=False)
    organe = _charge_organe("detect_solution_leaks_sondes")
    ajoutes = [p for p in sys.path if p not in avant]
    assert len(ajoutes) == 1
    assert str(Path(ajoutes[0]).resolve()) == str(Path(outils).resolve())
    assert callable(organe.scan_cells)
    assert organe.scan_cells([], "x.ipynb") == []
    # Le module charge par le shim est bien le module du dossier, pas un autre.
    assert Path(sys.modules["curriculum.solution_leaks_detect"].__file__).resolve() == Path(MODULE).resolve()


def _carnet_soumis(cible):
    """Un carnet d'une cellule : enonce « soumis par » + code complet."""
    carnet = {
        "cells": [
            {"cell_type": "markdown", "metadata": {}, "source": ["## Exercice 1 : faire\n", "soumis par un etudiant"]},
            {"cell_type": "code", "execution_count": None, "metadata": {}, "outputs": [],
             "source": ["def f(x):\n", "    return x + 1\n", "\n", "f(1)"]},
        ]
    }
    cible.write_text(json.dumps(carnet), encoding="utf-8")
    return str(cible)


def _run_python(args, cwd):
    # PYTHONPATH retire : le chemin d'import doit venir de l'organe seul.
    env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
    # -X utf8 : la sortie de l'organe (tirets cadratins, accents) est de l'UTF-8
    # sur tout hote, y compris cp1252 ; -I l'ignore comme variable, pas comme option.
    return subprocess.run(
        [sys.executable, "-X", "utf8"] + args, cwd=str(cwd), env=env,
        capture_output=True, encoding="utf-8", errors="replace", timeout=120,
    )


def test_organe_en_script_sous_python_isole_trouve_le_high(tmp_path):
    # Ni le dossier du script ni le repertoire courant ne sont sur sys.path :
    # c'est la branche ImportError du shim qui porte l'import.
    carnet = _carnet_soumis(tmp_path / "carnet.ipynb")
    r = _run_python(["-I", str(ORGANE), "--scan", carnet], tmp_path)
    assert r.returncode == 0, r.stderr
    assert "Results: 1 HIGH (leaks)" in r.stdout


def test_organe_en_module_depuis_la_racine_trouve_le_high(tmp_path):
    carnet = _carnet_soumis(tmp_path / "carnet.ipynb")
    r = _run_python(["-m", "scripts.notebook_tools.detect_solution_leaks", "--scan", carnet], RACINE)
    assert r.returncode == 0, r.stderr
    assert "Results: 1 HIGH (leaks)" in r.stdout


def test_organe_charge_par_chemin_sous_python_isole_fonctionne(tmp_path):
    # Chargement par importlib, sous python -I, depuis un repertoire sans lien
    # avec le depot : le module est atteint grace au shim, et l'identite importee
    # n'est PAS une copie parallele du paquet.
    sonde = (
        "import importlib.util, sys\n"
        f"spec = importlib.util.spec_from_file_location('sonde_dsl', r'{ORGANE}')\n"
        "m = importlib.util.module_from_spec(spec)\n"
        "spec.loader.exec_module(m)\n"
        "assert m.scan_cells([], 'x.ipynb') == []\n"
        "print('MODULE', sys.modules['curriculum.solution_leaks_detect'].__name__)\n"
    )
    r = _run_python(["-I", "-c", sonde], tmp_path)
    assert r.returncode == 0, r.stderr
    assert "MODULE curriculum.solution_leaks_detect" in r.stdout
