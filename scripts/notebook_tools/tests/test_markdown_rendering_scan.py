"""Tests du module PUR `markdown_rendering_scan` (#26364, tranche T7).

La couche de BALAYAGE d'une cellule markdown est sortie de l'organe
`scripts/notebook_tools/detect_markdown_rendering.py` vers ce module, qui ne
parle a PERSONNE : ni réseau, ni disque, ni horloge, ni journal. Ce fichier
vérifie deux choses.

1. LA PURETÉ, sur l'ARBRE SYNTAXTIQUE du module : la liste blanche des
   imports (`__future__`, `hashlib`, `re` -- rien d'autre), l'absence
   d'import de l'organe, l'absence de tout effet de bord (`open`, `print`,
   `exit`...). Un TÉMOIN NÉGATIF vérifie que le détecteur n'accepte pas
   n'importé quoi : un module volontairement impur est signale.

2. LE COMPORTEMENT, fonction par fonction : `scan_cell` (une fonction de
   surface par règle, plus les bords : cellule de code, source vide, source
   `None`, cellule sans cle), `_is_yaml_block_open_no_close`,
   `_unclosed_bold_cell`, et les aides dont ils dependent.

Tous les fixtures sont des chaines markdown synthetiques : aucun carnet, aucun
réseau, aucune horloge. Le temps d'execution est negligeable.
"""

from __future__ import annotations

import ast
import os
import sys
from pathlib import Path

import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from prose import markdown_rendering_scan as scan  # noqa: E402

SOURCE = Path(scan.__file__).resolve().read_text(encoding="utf-8")

#: Les SEULS imports qu'un module pur de cette couche peut porter.
IMPORTS_PURES = frozenset({"__future__", "hashlib", "re"})

#: Les appels qui sont un effet de bord ou une sortie de programme.
APPELS_INTERDITS = frozenset({
    "open", "input", "print", "exit", "quit", "eval", "exec", "compile",
    "__import__", "breakpoint",
})

#: Les modules dont la mère présence révèle un effet (horloge, disque, réseau).
MODULES_EFFETS = frozenset({
    "os", "sys", "time", "datetime", "subprocess", "socket", "pathlib",
    "shutil", "tempfile", "random", "urllib", "requests", "http", "glob",
    "json", "pickle", "sqlite3",
})


def _modules_importes(source: str) -> set[str]:
    """Les modules de premier niveau importés par `source`."""
    modules: set[str] = set()
    for noeud in ast.walk(ast.parse(source)):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                modules.add(alias.name.split(".")[0])
        elif isinstance(noeud, ast.ImportFrom):
            modules.add((noeud.module or "").split(".")[0])
    return modules


def _appels_interdits(source: str) -> set[str]:
    """Les appels de fonction interdits (par leur NOM, nu) dans `source`."""
    trouves: set[str] = set()
    for noeud in ast.walk(ast.parse(source)):
        if isinstance(noeud, ast.Call) and isinstance(noeud.func, ast.Name):
            trouves.add(noeud.func.id)
    return trouves & APPELS_INTERDITS


def _md(source):
    """Une cellule markdown (forme `source` en chaîne)."""
    return {"cell_type": "markdown", "source": source, "metadata": {}}


def _regles(source) -> list[str]:
    """La liste des règles déclenchées par une cellule markdown."""
    return [f["rule"] for f in scan.scan_cell(_md(source))]


def _constante(source) -> list[str]:
    """La liste des règles déclenchées par une cellule `source` en liste."""
    return [f["rule"] for f in scan.scan_cell(_md(source))]


# ---------------------------------------------------------------------------
# 1. LA PURETÉ, sur l'arbre syntaxique
# ---------------------------------------------------------------------------

def test_le_module_n_importe_que_la_liste_blanche():
    """Un module pur n'importe que `__future__`, `hashlib` et `re`."""
    importes = _modules_importes(SOURCE)
    hors_liste = sorted(importes - IMPORTS_PURES)
    assert not hors_liste, (
        "le module de balayage importe des modules hors liste blanche : "
        + ", ".join(hors_liste))


def test_le_module_n_importe_pas_l_organe():
    """Le module ne doit JAMAIS importer l'organe : ce serait un cycle.

    La docstring du module peut NOMMER le fichier de l'organe (elle dit
    d'ou vient le code) ; ce qui est interdit, c'est de l'importer ou de
    l'utiliser.
    """
    assert "detect_markdown_rendering" not in _modules_importes(SOURCE)
    for noeud in ast.walk(ast.parse(SOURCE)):
        if isinstance(noeud, ast.Attribute) and isinstance(noeud.value, ast.Name):
            assert noeud.value.id != "detect_markdown_rendering", (
                "le module de balayage utilise l'organe : "
                f"{noeud.value.id}.{noeud.attr}")


def test_le_module_n_appelle_aucun_effet_de_bord():
    """Ni `open`, ni `print`, ni `exit` : le module ne parle à personne."""
    trouves = sorted(_appels_interdits(SOURCE))
    assert not trouves, (
        "le module de balayage appelle des fonctions a effet de bord : "
        + ", ".join(trouves))


def test_le_module_n_a_pas_de_bloc_main():
    """Un module pur n'a pas de point d'entrée : il est importé, pas exécuté."""
    arbre = ast.parse(SOURCE)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.If):
            test = ast.dump(noeud.test)
            if "__name__" in test:
                pytest.fail("le module de balayage porte un bloc __main__")


def test_le_module_ne_nomme_aucun_module_a_effet():
    """Les modules a effet (horloge, disque, réseau) ne sont même pas cités."""
    cites = {
        noeud.id for noeud in ast.walk(ast.parse(SOURCE))
        if isinstance(noeud, ast.Name)
    }
    assert not (cites & MODULES_EFFETS), (
        "le module de balayage cite un module a effet : "
        + ", ".join(sorted(cites & MODULES_EFFETS)))


def test_le_temoin_negatif_purete_est_detecte():
    """TÉMOIN NÉGATIF : le détecteur de pureté doit REJETER un module impur.

    Sans ce temoin, une liste blanche qui accepte tout passerait le test
    `test_le_module_n_importe_que_la_liste_blanche` sans rien prouver.
    """
    impur = (
        "import os\n"
        "import socket\n"
        "from pathlib import Path\n"
        "\n"
        "def lire(p):\n"
        "    with open(p) as f:\n"
        "        return f.read()\n"
        "    print('rien')\n"
        "    return os.getcwd()\n"
    )
    assert _modules_importes(impur) - IMPORTS_PURES, (
        "le temoin negatif aurait du etre signale par la liste blanche")
    assert _modules_importes(impur) & MODULES_EFFETS, (
        "le temoin negatif aurait du etre signale comme module a effet")
    assert _appels_interdits(impur), (
        "le temoin negatif aurait du etre signale pour ses appels a effet")
    # et le module NEUF, lui, passe les trois contrôles
    assert not (_modules_importes(SOURCE) - IMPORTS_PURES)
    assert not (_appels_interdits(SOURCE))
    assert not (_modules_importes(SOURCE) & MODULES_EFFETS)


def test_les_trois_fonctions_de_surface_existent():
    """Les trois fonctions que la tranche sort de l'organe."""
    for nom in ("scan_cell", "_is_yaml_block_open_no_close", "_unclosed_bold_cell"):
        assert callable(getattr(scan, nom)), f"{nom} est absente du module"


# ---------------------------------------------------------------------------
# 2. scan_cell -- une fonction par règle
# ---------------------------------------------------------------------------

def test_frontmatter_supersize():
    """Un bloc YAML dont la fermeture est soulignée par `---` rend un H2 géant."""
    assert _regles("---\ntitle: X\ncost: 1\n---") == ["frontmatter_supersize"]


def test_frontmatter_rawyaml():
    """Un bloc YAML fermé après une ligne vide : le YAML est deversé en prose."""
    assert _regles("---\ntitle: X\ncost: 1\n\n---") == ["frontmatter_rawyaml"]


def test_yaml_block_open_no_close():
    """Un `---` d'ouverture sans fermeture : Pandoc ouvre un bloc YAML."""
    assert _regles("---\n### Dataset N -- suite") == ["yaml_block_open_no_close"]


def test_setext_oversized():
    """Une prose soulignée par `---` devient un titre surdimensionné."""
    assert _regles("Une phrase de prose assez longue pour compter.\n---") == [
        "setext_oversized"]


def test_oversized_hint():
    """Un indice écrit en titre H1 rend plus gros que le corps du texte."""
    assert "oversized_hint" in _regles("# Indice : regarde bien")


def test_heading_in_list():
    """Un titre imbriqué dans une puce rend un H1 géant."""
    assert _regles("- # Indice : regarde bien") == ["heading_in_list"]


def test_naked_marker_heading():
    """Un marqueur d'exercice en H1 nu rend un H1 géant."""
    assert "naked_marker_heading" in _regles("# Indice : regarde bien")


def test_heading_continuation():
    """Une ligne de continuation commencée par `#` rend un titre géant."""
    assert _regles("  #pas un titre mais rendu geant") == ["heading_continuation"]


def test_table_adjacent_prose():
    """Une prose collée à une ligne de tableau est absorbée par le tableau."""
    assert _regles("| a | b |\n| --- | --- |\nUne note sous le tableau.") == [
        "table_adjacent_prose"]


def test_code_stmt_in_markdown():
    """Une instruction de code nue dans une cellule markdown rend en prose."""
    assert _regles("print('hello')") == ["code_stmt_in_markdown"]


def test_unclosed_bold():
    """Un nombre impair de `**` ne peut pas se fermer : il rend littéral."""
    assert _regles("du **texte non ferme") == ["unclosed_bold"]


def test_cjk_in_prose():
    """Un caractère CJK au milieu d'une phrase française est illisible."""
    assert _regles("le mot 均匀 est la") == ["cjk_in_prose"]


def test_math_paren_delims():
    """Le délimiteur inline `\\(` n'est typesété par aucun rendu par défaut."""
    assert _regles("une formule \\( x \\) ici") == ["math_paren_delims"]


def test_math_bare_macro():
    """Une macro LaTeX nue hors span math rend en texte brut."""
    assert _regles("une macro \\alpha ici") == ["math_bare_macro"]


def test_math_odd_dollars():
    """Un nombre impair de `$` laisse un délimiteur jamais fermé."""
    assert _regles("un dollar $ ici") == ["math_odd_dollars"]


def test_repr_quoted_source_entries():
    """Une entrée de source JSON-dumpée rend en texte échappé, pas en prose."""
    assert _regles('    "# 4.2e -- section heading\\n",') == [
        "repr_quoted_source_entries"]


def test_source_list_missing_newlines_multi():
    """Une `source` en liste sans `\\n` perd toute sa structure de lignes."""
    assert _constante(["a" * 25, "b" * 25]) == ["source_list_missing_newlines"]


def test_source_list_missing_newlines_single():
    """Une `source` d'un seul élément colle le titre à son corps."""
    assert _constante(["# Titre " + "x" * 90]) == ["source_list_missing_newlines"]


def test_source_list_broken_words():
    """Une `source` en liste coupe un mot en deux : le rendu ne le montre pas."""
    assert _constante(["une phrase cou", "pee au milieu"]) == [
        "source_list_broken_words"]


# ---------------------------------------------------------------------------
# 3. scan_cell -- les bords
# ---------------------------------------------------------------------------

def test_une_cellule_de_code_ne_rend_rien():
    """Le balayage est le filtre markdown : une cellule de code est ignorée."""
    assert scan.scan_cell({"cell_type": "code", "source": "print(1)"}) == []


def test_une_source_vide_ne_rend_rien():
    """Une cellule markdown vide ne rend aucun constat."""
    assert scan.scan_cell(_md("")) == []


def test_une_source_none_ne_rend_rien():
    """Une `source` absente (`None`) ne rend aucun constat et ne lève pas."""
    assert scan.scan_cell(_md(None)) == []


def test_une_source_blanche_ne_rend_rien():
    """Une cellule qui ne contient que des blancs ne rend aucun constat."""
    assert scan.scan_cell(_md("   \n\n  ")) == []


def test_une_cellule_sans_cle_ne_rend_rien():
    """Une cellule sans `cell_type` ne lève pas : le filtre markdown l'écarte."""
    assert scan.scan_cell({}) == []


def test_une_cellule_saine_ne_rend_rien():
    """Une cellule ordinaire ne rend aucun constat."""
    assert _regles("Du texte ordinaire.\n\nUne autre phrase.") == []


def test_deux_constats_peuvent_coexister():
    """Le constat du bloc YAML n'efface pas le constat de titre imbriqué."""
    assert _regles("---\n- # Indice : x\n\nsuite") == [
        "yaml_block_open_no_close", "heading_in_list"]


def test_chaque_constat_porte_ses_cinq_cles():
    """Chaque constat porte la règle, la sévérité, le message, la preuve, le hash."""
    for constat in scan.scan_cell(_md("# Indice : regarde bien")):
        assert set(constat) == {
            "rule", "severity", "message", "evidence", "hash"}
        assert constat["severity"] in (scan.ERROR, scan.WARN)
        assert constat["evidence"]
        assert constat["message"]


def test_le_hash_est_stable_et_sensible_au_contenu():
    """Le hash identifie le constat par son contenu, pas par sa position."""
    a = scan.scan_cell(_md("du **texte non ferme"))[0]["hash"]
    b = scan.scan_cell(_md("du **texte non ferme"))[0]["hash"]
    c = scan.scan_cell(_md("du **autre texte non ferme"))[0]["hash"]
    assert a == b
    assert a != c


def test_une_source_en_liste_et_une_source_chaine_donnent_le_meme():
    """La forme `source` en liste et la forme chaîne donnent le même verdict."""
    assert _constante(["du **texte non ferme"]) == _regles("du **texte non ferme")


# ---------------------------------------------------------------------------
# 4. _is_yaml_block_open_no_close
# ---------------------------------------------------------------------------

def test_yaml_ouvert_sans_fermeture():
    """Un `---` en tête sans `---` plus loin ouvre un bloc YAML."""
    assert scan._is_yaml_block_open_no_close(["---", "titre"], set()) is True


def test_yaml_ferme_par_un_separateur():
    """Un second `---` ferme le bloc : ce n'est plus un bloc ouvert."""
    assert scan._is_yaml_block_open_no_close(["---", "titre", "---"], set()) is False


def test_un_separateur_seul_est_un_theme_break():
    """Une cellule qui ne porte QUE `---` est un saut de ligne, pas un bloc."""
    assert scan._is_yaml_block_open_no_close(["---"], set()) is False


def test_yaml_non_ouvert_en_tete():
    """Le `---` doit être la première ligne non blanche."""
    assert scan._is_yaml_block_open_no_close(["prose", "---"], set()) is False


def test_un_separateur_dans_une_fence_ne_ferme_pas():
    """Un `---` dans un bloc verbatim est du texte, pas un séparateur."""
    lignes = ["---", "```", "---", "```"]
    assert scan._is_yaml_block_open_no_close(lignes, {2}) is True


def test_yaml_sur_une_cellule_vide():
    """Une cellule vide n'ouvre rien."""
    assert scan._is_yaml_block_open_no_close([], set()) is False


# ---------------------------------------------------------------------------
# 5. _unclosed_bold_cell
# ---------------------------------------------------------------------------

def test_bold_au_nombre_impair():
    """Un `**` non apparié rend littéral ou déborde en gras."""
    assert scan._unclosed_bold_cell(["du **texte"], set()) == "du **texte"


def test_bold_au_nombre_pair():
    """Un `**` apparié ne rend aucun constat."""
    assert scan._unclosed_bold_cell(["du **texte** ici"], set()) is None


def test_bold_dans_un_code_span():
    """Le contenu d'un code span est littéral : ses `**` ne comptent pas."""
    assert scan._unclosed_bold_cell(["du `**literal**` ici"], set()) is None


def test_bold_une_puce_ouvre_un_paragraphe():
    """Chaque puce est son propre paragraphe : l'emphasis ne franchit pas la puce."""
    assert scan._unclosed_bold_cell(["- **a**", "- **b"], set()) == "- **b"


def test_bold_un_titre_ouvre_un_paragraphe():
    """Un titre ATX est son propre paragraphe."""
    assert scan._unclosed_bold_cell(["# **a**", "texte"], set()) is None


def test_bold_un_saut_de_ligne_ferme_le_paragraphe():
    """Un saut de ligne thématique est une frontière de bloc."""
    assert scan._unclosed_bold_cell(["du **texte", "---", "suite"], set()) == (
        "du **texte")


def test_bold_sur_une_cellule_vide():
    """Une cellule vide ne rend aucun paragraphe fautif."""
    assert scan._unclosed_bold_cell([], set()) is None


# ---------------------------------------------------------------------------
# 6. Les aides dont dépendent les trois fonctions
# ---------------------------------------------------------------------------

def test_as_text_joint_les_listes_et_survit_au_none():
    """`_as_text` joint les éléments d'une liste et tolère `None`."""
    assert scan._as_text(["a", "b"]) == "ab"
    assert scan._as_text("a") == "a"
    assert scan._as_text(None) == ""
    assert scan._as_text([]) == ""


def test_nonblank_ne_garde_que_le_plein():
    """`_nonblank` retire les lignes blanches."""
    assert scan._nonblank(["a", "", "  ", "b"]) == ["a", "b"]


def test_cell_hash_est_stable_et_sensible():
    """Le hash de cellule est stable à contenu égal et change avec lui."""
    assert scan._cell_hash("regle", "texte") == scan._cell_hash("regle", "texte")
    assert scan._cell_hash("regle", "texte") != scan._cell_hash("autre", "texte")
    assert scan._cell_hash("regle", "texte") != scan._cell_hash("regle", "autre")


def test_broken_words_in_list_signale_le_mot_coupe():
    """Deux segments qui se collent sans `\\n` coupent un mot en deux."""
    assert scan._broken_words_in_list(["une phrase cou", "pee au milieu"]) == (
        "'une phrase cou' + 'pee au milieu'")
    assert scan._broken_words_in_list(["une phrase cou\n", "pee au milieu"]) is None


def test_strip_inline_code_retire_le_contenu_du_span():
    """Le contenu d'un code span est littéral : il ne compte pas."""
    assert scan._strip_inline_code("a `c` b") == "a  b"
    assert scan._strip_inline_code("a `c b") == "a "


def test_inside_fence_lines_encadre_le_contenu_verbatim():
    """Les lignes entre deux marqueurs de fence rendent verbatim."""
    assert sorted(scan._inside_fence_lines(["```", "x", "```", "y"])) == [1]
    assert sorted(scan._inside_fence_lines(["~~~", "x", "~~~"])) == [1]
    assert sorted(scan._inside_fence_lines(["```", "x", "y"])) == [1, 2]


def test_is_frontmatter_block_distingue_le_bloc_du_diviseur():
    """Le discriminant est la ligne qui suit l'ouverture : vide = diviseur."""
    assert scan._is_frontmatter_block(["---", "a: 1", "---"]) is True
    assert scan._is_frontmatter_block(["---", "", "### Titre"]) is False
    assert scan._is_frontmatter_block(["---", "a: 1"]) is False
    assert scan._is_frontmatter_block([]) is False


def test_repr_quoted_entries_reconnait_l_entree_json_dumpée():
    """Une entrée de source JSON-dumpée est reconnue, hors fence."""
    ligne = '    "# 4.2e -- section heading\\n",'
    assert scan._is_repr_quoted_entry(ligne) is True
    assert scan._repr_quoted_entries([ligne], set()) == [(0, ligne)]
    assert scan._repr_quoted_entries([ligne], {0}) == []


def test_math_prose_text_retire_les_fences_et_les_code_spans():
    """La prose des règles math ignore les fences et les code spans."""
    assert scan._math_prose_text(["a `c`", "b"], set()) == "a \nb"
    assert scan._math_prose_text(["a", "b"], {0}) == "b"


def test_looks_like_prose_reconnait_la_prose():
    """Une prose est longue, multiligne ou ponctuée ; un titre court ne l'est pas."""
    assert scan._looks_like_prose("x" * 80) is True
    assert scan._looks_like_prose("court") is False
    assert scan._looks_like_prose("Une phrase. Avec huit mots au moins ici.") is True


def test_frontmatter_supersizes_exige_une_ligne_au_dessus():
    """Un `---` seul sur sa ligne est un saut de ligne, pas un soulignement."""
    assert scan._frontmatter_supersizes(["texte", "---"], set()) is True
    assert scan._frontmatter_supersizes(["texte", "", "---"], set()) is False


# ---------------------------------------------------------------------------
# 7. La table des sévérités
# ---------------------------------------------------------------------------

def test_chaque_regle_du_balayage_a_une_severite():
    """Toute règle rendue par le balayage est dans la table des sévérités."""
    rendues = {
        "frontmatter_supersize", "frontmatter_rawyaml", "yaml_block_open_no_close",
        "setext_oversized", "oversized_hint", "unclosed_bold",
        "source_list_missing_newlines", "source_list_broken_words",
        "repr_quoted_source_entries", "heading_in_list",
        "naked_marker_heading", "heading_continuation", "table_adjacent_prose",
        "code_stmt_in_markdown", "cjk_in_prose", "math_paren_delims",
        "math_bare_macro", "math_odd_dollars",
    }
    assert rendues <= set(scan.RULE_SEVERITY), (
        "regles sans severite : " + ", ".join(sorted(rendues - set(scan.RULE_SEVERITY))))


def test_les_severites_sont_connues():
    """La table des sévérités ne porte que les deux sévérités connues."""
    assert set(scan.RULE_SEVERITY.values()) <= {scan.ERROR, scan.WARN}
    assert scan.ERROR == "error"
    assert scan.WARN == "warn"


@pytest.mark.parametrize("nom, attendu", [
    ("scan_cell", True),
    ("_is_yaml_block_open_no_close", True),
    ("_unclosed_bold_cell", True),
    ("_selfcheck", False),
    ("scan_notebook", False),
])
def test_le_module_ne_contient_que_la_couche_de_balayage(nom, attendu):
    """Le module porte la couche de balayage, pas la lecture des carnets."""
    assert hasattr(scan, nom) is attendu
