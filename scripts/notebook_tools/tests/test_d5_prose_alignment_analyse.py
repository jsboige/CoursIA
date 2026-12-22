"""Tests du module pur d'analyse de l'alignement prose <-> outputs.

#26364 (tranche T7) : le module d5_prose_alignment_analyse.py porte la
COUCHE D'ANALYSE sortie de l'organe scan_d5_prose_outputs_alignment.py.
Il ne parle a personne : ni disque, ni reseau, ni horloge, ni journal.

Ces tests prouvent cette purete sur l'ARBRE SYNTAXTIQUE -- avec un
temoin NEGATIF qui montre que le detecteur voit quelque chose -- et
couvrent le comportement du domaine : cas nominaux, bords, entrees vides,
et les faux positifs que le detecteur doit reconnaitre (reference
bibliographique, reference croisee vers un autre carnet, parametre de code
cite entre backticks, enumeration annoncee dans la prose).
"""
from __future__ import annotations

import ast
import os
import sys
from pathlib import Path

import pytest

_HERE = os.path.dirname(os.path.abspath(__file__))
_ROOT = os.path.dirname(_HERE)
if _ROOT not in sys.path:
    sys.path.insert(0, _ROOT)

import analyse.d5_prose_alignment_analyse as da  # noqa: E402

MODULE_PATH = Path(da.__file__)
ORGAN_PATH = Path(_ROOT) / "scan_d5_prose_outputs_alignment.py"


# --------------------------------------------------------------------------- #
#  1. Le module ne parle a personne
# --------------------------------------------------------------------------- #


def _imports_de_premier_niveau(src: str) -> list[str]:
    """Les imports du module, lus par AST : la frontiere se voit sur le code."""
    trouve = []
    for node in ast.parse(src).body:
        if isinstance(node, ast.Import):
            trouve.extend(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            trouve.append(node.module or "")
    return trouve


def _appels(src: str) -> list[str]:
    """Les NOMS d'appels du module, lus par AST (dernier segment)."""
    trouve = []
    for node in ast.walk(ast.parse(src)):
        if isinstance(node, ast.Call):
            trouve.append(ast.unparse(node.func).split(".")[-1])
    return trouve


def test_le_module_ne_parle_a_ni_reseau_ni_horloge_ni_journal():
    """Un module d'analyse pur n'importe ni le reseau, ni l'horloge, ni le
    systeme de fichiers, ni le journal : c'est ce qui permet de le tester
    hors ligne, sur des textes enregistres.

    La lecture se fait sur l'ARBRE SYNTAXTIQUE : la docstring du module
    parle de disque et d'horloge pour dire ce que le module ne fait PAS.
    """
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    modules_interdits = {
        "time", "subprocess", "socket", "datetime", "os", "sys", "shutil",
        "pathlib", "logging", "requests", "http", "ftplib", "smtplib",
        "asyncio", "multiprocessing", "tempfile", "glob", "io", "csv",
        "urllib", "random", "secrets",
    }
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module d'analyse n'importe pas {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            module = noeud.module or ""
            assert module.split(".")[0] not in modules_interdits, (
                f"le module d'analyse n'importe pas {module}")


def test_le_module_n_appelle_personne():
    """Le module ne fait AUCUN appel exterieur : ni ecriture, ni lecture, ni
    impression, ni sous-processus.

    Le nomrie porte sur le DERNIER segment du nom appele : un appel
    open(...) cache derriere un attribut (os.open) ne passe pas.
    """
    src = MODULE_PATH.read_text(encoding="utf-8")
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "run", "Popen", "system", "exists",
        "iterdir", "glob", "mkdir", "unlink", "stat", "is_file", "is_dir",
        "remove", "rmdir", "getcwd", "environ", "urlopen", "now", "today",
        "read", "write",
    }
    for nom in _appels(src):
        assert nom not in appels_interdits, f"le module d'analyse appelle {nom}()"


def test_le_module_ne_tient_aucun_etat_global_mutable():
    """Un etat global mutable rendrait le module dependent de l'ordre de ses
    appels : deux rendus successifs ne rendraient pas la meme chose.

    Les tables du module (motifs, tolerances, seuils) sont des CONSTANTES :
    des regex compilees et des lectures seules, jamais des dicts que l'on
    pourrait modifier en cours de route.
    """
    mutables = [
        nom for nom, valeur in vars(da).items()
        if not nom.startswith("__") and isinstance(valeur, (dict, list, set))
    ]
    assert mutables == [], f"le module tient un etat global mutable : {mutables}"


def test_le_module_ne_depend_pas_de_l_organe():
    """Le module ne doit JAMAIS importer l'organe : la dependance va dans un
    seul sens, sinon les deux modules s'importent et aucun n'est pur."""
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert not alias.name.startswith("scan_d5_prose_outputs"), alias.name
        elif isinstance(noeud, ast.ImportFrom):
            module = noeud.module or ""
            assert not module.startswith("scan_d5_prose_outputs"), module


def test_les_detecteurs_voient_un_etat_de_trop():
    """Temoin NEGATIF : les deux detecteurs doivent VOIR un hote de trop.

    Sans ce temoin, un detecteur qui ne verrait rien passerait ses tests
    sans rien controler.
    """
    temoin = "import subprocess\nimport socket\n"
    assert _imports_de_premier_niveau(temoin) == ["subprocess", "socket"]
    assert "open" in _appels("open('x')\n")
    assert "print" in _appels("print('y')\n")
    assert "read_text" in _appels("Path('x').read_text()\n")


def test_le_module_n_utilise_que_re_et_dataclasses():
    """Le module n'a besoin que de la bibliotheque standard : `re` pour les
    motifs, `dataclasses` pour les resultats. Un import de plus serait un
    pied de plus vers le monde exterieur."""
    assert _imports_de_premier_niveau(MODULE_PATH.read_text(encoding="utf-8")) == [
        "__future__", "re", "dataclasses",
    ]


# --------------------------------------------------------------------------- #
#  2. L'organe delegue, et garde les effets
# --------------------------------------------------------------------------- #


def test_l_organe_appelle_le_module_d_analyse():
    """Le module n'est pas un parallel : l'organe l'appelle.

    Ce test echoue si l'organe decide encore sur place -- il rapporterait
    alors des findings differents de ceux du module.
    """
    source = ORGAN_PATH.read_text(encoding="utf-8")
    assert "import analyse.d5_prose_alignment_analyse as analyse" in source
    assert "analyse.analyze_notebook_dict(" in source


def test_l_organe_ne_decide_plus_sur_place():
    """Les fonctions d'analyse extraites ne sont PLUS dans l'organe : sans
    cela la copie pourrait diverger de l'original, et le cliquet de taille
    ne bornerait plus rien."""
    source = ORGAN_PATH.read_text(encoding="utf-8")
    for nom in (
        "_extract_prose_numbers",
        "_is_bibliographic_reference",
        "_is_notebook_cross_reference",
        "_is_code_defined_value",
        "_detect_prose_enumeration",
        "_is_stub_code_cell",
        "_distinct_levels",
    ):
        assert f"def {nom}(" not in source, f"l'organe decide encore : {nom}"


def test_l_organe_garde_la_lecture_du_carnet():
    """L'organe garde ce qui parle au monde : la LECTURE du carnet sur
    disque. La fonction impure analyze_notebook reste ici, et le module ne
    porte que le coeur pur (analyze_notebook_dict)."""
    source = ORGAN_PATH.read_text(encoding="utf-8")
    assert "def analyze_notebook(" in source
    assert "read_text" in source
    assert "def analyze_notebook(" not in MODULE_PATH.read_text(encoding="utf-8")


def test_l_organe_reexporte_les_noms_deplaces():
    """Les noms qui ont change de module restent accessibles depuis
    l'organe : d'autres scripts les importent deja depuis la
    (scan_quant_classify.py, scripts/tests/test_scan_text_html_channel.py)."""
    source = ORGAN_PATH.read_text(encoding="utf-8")
    for nom in (
        "_extract_prose_numbers",
        "_parse_fr_number",
        "_extract_output_numbers",
        "_is_bibliographic_reference",
        "_is_code_defined_value",
        "_is_notebook_cross_reference",
        "_detect_prose_enumeration",
        "_distinct_levels",
        "_distinct_level_values",
        "_is_close",
        "_closest_output",
        "_is_stub_code_cell",
        "AlignmentFinding",
        "NotebookAlignment",
    ):
        assert hasattr(da, nom), f"le module ne porte pas {nom}"
        assert f"    {nom}," in source or f"    {nom} " in source, (
            f"l'organe ne reexporte pas {nom}")


# --------------------------------------------------------------------------- #
#  3. L'extraction des nombres
# --------------------------------------------------------------------------- #


def test_extract_prose_numbers_chaine_vide():
    """Une entree vide ne rend aucun nombre -- pas d'exception non plus."""
    assert da._extract_prose_numbers("") == []


def test_extract_prose_numbers_none():
    """Une entree absente (None) ne rend aucun nombre."""
    assert da._extract_prose_numbers(None) == []


def test_extract_prose_numbers_entier_et_decimal():
    """Les formes nominales FR et EN sont rendues en flottants."""
    assert da._extract_prose_numbers("le score est 0,41 et RMSE = 2,33") == [0.41, 2.33]
    assert da._extract_prose_numbers("the score is 0.41 and 2.33") == [0.41, 2.33]


def test_extract_prose_numbers_filtre_le_titre_atx():
    """Un nombre dans un titre markdown est un numero de section, jamais une
    mesure."""
    assert da._extract_prose_numbers("# Titre 3\nsuite 1,5") == [1.5]


def test_extract_prose_numbers_filtre_le_marqueur_de_liste():
    """L'indice d'un item de liste ordonnee n'est pas une mesure."""
    assert da._extract_prose_numbers("1. Premier item\n2. Second") == []


def test_extract_prose_numbers_filtre_la_table_gfm():
    """Les cellules d'une table markdown sont des donnees structurelles."""
    assert da._extract_prose_numbers("| a | b |\n| 1 | 2 |") == []


def test_extract_prose_numbers_filtre_la_math_latex():
    """Un nombre dans une formule est une constante mathematique."""
    assert da._extract_prose_numbers("la formule $2^n - 1$ vaut 3") == [3.0]


def test_extract_prose_numbers_filtre_la_couleur_hex():
    """Un code couleur de diagramme n'est pas une mesure."""
    assert da._extract_prose_numbers("style fill:#084298 et 5 valeurs") == [5.0]


def test_extract_prose_numbers_filtre_l_exposant_plain():
    """La base et l'exposant d'une puissance ne sont pas deux mesures."""
    assert da._extract_prose_numbers("2^3 combinaisons") == []


def test_extract_prose_numbers_filtre_le_bruit_temporel():
    """Une annee seule n'est pas une mesure."""
    assert da._extract_prose_numbers("en 2024 le score 0,5") == [0.5]


def test_extract_prose_numbers_filtre_le_doi():
    """Un identifiant de reference est parse comme un nombre, jamais mesure."""
    assert da._extract_prose_numbers("10.1145/564376.564421 et 2") == [2.0]


def test_parse_fr_number_entree_vide():
    """Une chaine vide ne rend aucun nombre.

    L'absence (None) n'est pas un cas tolere par ce parseur : il attend une
    chaine, et le comportement d'avant l'extraction est preserve (le
    parseur est utilise sur des tokens, jamais sur None).
    """
    assert da._parse_fr_number("") is None
    with pytest.raises(AttributeError):
        da._parse_fr_number(None)


def test_parse_fr_number_separateurs_mixes():
    """Le dernier separateur est le separateur decimal, les autres sont des
    separateurs de milliers."""
    assert da._parse_fr_number("1.234,56") == 1234.56
    assert da._parse_fr_number("1,234.56") == 1234.56


def test_parse_fr_number_hors_bornes():
    """Un nombre triviaux ou astronomique est refuse."""
    assert da._parse_fr_number("1e20") is None
    assert da._parse_fr_number("0.0000000001") is None


def test_parse_fr_number_non_numerique():
    """Un token qui n'est pas un nombre ne rend rien."""
    assert da._parse_fr_number("abc") is None



# --------------------------------------------------------------------------- #
#  4. Les faux positifs du domaine
# --------------------------------------------------------------------------- #


def test_reference_bibliographique_volume_et_page():
    """Le volume et les pages d'une citation ne sont pas des mesures."""
    texte = "Comptes Rendus 25:536-538"
    assert da._is_bibliographic_reference(25, texte) is True
    assert da._is_bibliographic_reference(536, texte) is True
    assert da._is_bibliographic_reference(538, texte) is True


def test_reference_bibliographique_sans_contexte():
    """Sans marqueur bibliographique autour, le nombre reste un orphelin a
    signaler (le filtre est conservateur)."""
    assert da._is_bibliographic_reference(25, "intervalle 25:536-538") is False


def test_reference_bibliographique_une_decimale_n_est_jamais_un_volume():
    """Un volume est un entier : une decimale n'est jamais filtree par cette
    voie."""
    assert da._is_bibliographic_reference(25.5, "Comptes Rendus 25:536-538") is False


def test_reference_croisee_dans_un_lien_notebook():
    """L'indice du carnet pointe par un lien markdown n'est pas une mesure."""
    texte = "la theorie du [2.8](2.8-Theorie-PAC.ipynb)"
    assert da._is_notebook_cross_reference(2.8, texte) is True


def test_reference_croisee_une_occurrence_hors_lien_survive():
    """Si la valeur apparait aussi hors lien, elle peut etre une vraie
    mesure : le filtre ne s'applique pas (SAFE par construction)."""
    assert da._is_notebook_cross_reference(2.8, "[2.8](x.ipynb) et 2.8 en prose") is False


def test_parametre_de_code_entre_backticks():
    """Un parametre configure entre backticks est un input, pas une mesure."""
    assert da._is_code_defined_value(3, "K-Means avec `n_clusters=3`") is True


def test_metrique_restituee_en_gras_n_est_pas_filtree():
    """Une metrique restituee en prose narrative n'est jamais backtickee :
    elle doit rester un orphelin a signaler."""
    assert da._is_code_defined_value(0.41, "**MAE = 0,41**") is False


def test_parametre_de_code_le_rhs_doit_etre_complet():
    """Une formule (`MONEY = 10000·M`) n'est pas un parametre : le RHS
    n'est pas complet."""
    assert da._is_code_defined_value(10000, "`MONEY = 10000·M`") is False


def test_parametre_de_code_exclut_les_variables_de_solution():
    """`x_1 = 0.5` est une variable de resultat, pas un parametre."""
    assert da._is_code_defined_value(0.5, "`x_1 = 0.5`") is False



# --------------------------------------------------------------------------- #
#  5. L'enumeration annoncee dans la prose
# --------------------------------------------------------------------------- #


def test_enumeration_avec_le_mot_cle_et_le_compte():
    """« 3 niveaux : 0,19, 0,69, 2,31 » rend les trois valeurs, dans
    l'ordre."""
    assert da._detect_prose_enumeration("3 niveaux : 0,19, 0,69, 2,31") == [0.19, 0.69, 2.31]


def test_enumeration_les_valeurs_sont():
    """La formulation « les 3 valeurs sont » rend la liste annoncee."""
    assert da._detect_prose_enumeration("les 3 valeurs sont 0,19 et 2,31") == [0.19, 2.31]


def test_enumeration_absence_de_mot_cle_annonce():
    """Sans mot-cle d'annonce, la cellule ne declare pas d'enumeration."""
    assert da._detect_prose_enumeration("il y a plusieurs pics") is None


def test_enumeration_une_borne_de_domaine_n_est_pas_une_enumeration():
    """« 81 valeurs (1-9) » denote les bornes de l'espace des valeurs, pas
    deux niveaux observes."""
    assert da._detect_prose_enumeration("81 valeurs (1-9)") is None


def test_niveaux_distincts():
    """Le groupement par tolerance relative compte les niveaux."""
    assert da._distinct_levels([]) == 0
    assert da._distinct_levels([1.0]) == 1
    assert da._distinct_levels([1.0, 1.02, 5.0]) == 2


def test_representants_des_niveaux_distincts():
    """Le representant est la premiere valeur de chaque groupe de tolerance."""
    assert da._distinct_level_values([]) == []
    assert da._distinct_level_values([0.1875, 0.6875, 2.3125]) == [0.1875, 0.6875, 2.3125]



# --------------------------------------------------------------------------- #
#  6. L'analyse complete d'un carnet deja lu
# --------------------------------------------------------------------------- #


def _markdown(source: str) -> dict:
    return {"cell_type": "markdown", "metadata": {}, "source": [source]}


def _code(source: str, outputs: list[dict]) -> dict:
    return {
        "cell_type": "code", "metadata": {}, "source": [source],
        "outputs": outputs, "execution_count": 1,
    }


def test_analyze_notebook_dict_carnet_vide():
    """Un carnet sans cellule ne rend aucun finding et aucun compte faux."""
    resultat = da.analyze_notebook_dict({"cells": []}, "vide.ipynb")
    assert resultat.total_findings == 0
    assert resultat.findings == []
    assert resultat.n_markdown_cells == 0
    assert resultat.n_code_cells == 0
    assert resultat.path == "vide.ipynb"
    assert resultat.is_pathological is False


def test_analyze_notebook_dict_compte_les_cellules():
    """Le module compte les cellules markdown et code du carnet lu."""
    carnet = {"cells": [_markdown("a"), _code("x = 1", []), _markdown("b")]}
    resultat = da.analyze_notebook_dict(carnet, "deux.md.ipynb")
    assert resultat.n_markdown_cells == 2
    assert resultat.n_code_cells == 1


def test_analyze_notebook_dict_nombre_orphelin_signale():
    """Un nombre affirme dans la prose et absent des outputs est signale."""
    carnet = {"cells": [
        _markdown("le pic vaut 0,69"),
        _code("x = 1", [{"text": "0.1875"}]),
    ]}
    resultat = da.analyze_notebook_dict(carnet, "pic.ipynb")
    assert resultat.total_findings == 1
    finding = resultat.findings[0]
    assert finding.category == "MISSING_FROM_OUTPUTS"
    assert finding.prose_number == 0.69
    assert finding.closest_output_number is None
    assert finding.cell_index == 0
    assert finding.notebook == "pic.ipynb"


def test_analyze_notebook_dict_cellule_d_enonce_avant_un_stub():
    """La prose d'un enonce qui precede un stub decrit le probleme : ses
    nombres ne sont pas des mesures."""
    carnet = {"cells": [
        _markdown("la prime est 5 000"),
        _code("pass", [{"text": "Exercice a completer"}]),
    ]}
    resultat = da.analyze_notebook_dict(carnet, "enonce.ipynb")
    assert resultat.total_findings == 0


def test_analyze_notebook_dict_enumeration_plus_niveaux_que_la_prose():
    """La prose annonce deux niveaux, les outputs en exhibent trois : un
    niveau output n'est pas couvert par l'enumeration."""
    carnet = {"cells": [
        _code("x = 1", [{"text": "0.1875"}]),
        _code("y = 2", [{"text": "0.6875"}]),
        _code("z = 3", [{"text": "2.3125"}]),
        _markdown("2 niveaux : 0,19 et 2,31"),
    ]}
    resultat = da.analyze_notebook_dict(carnet, "enum.ipynb")
    categories = [f.category for f in resultat.findings]
    assert "MISSING_FROM_PROSE_ENUMERATION" in categories
    finding = [f for f in resultat.findings
                if f.category == "MISSING_FROM_PROSE_ENUMERATION"][0]
    assert finding.prose_number == 2.0
    assert finding.closest_output_number == 0.6875


def test_analyze_notebook_dict_le_detail_describe_le_critere():
    """Le detail du finding porte la regle appliquee (il est ecrit dans le
    JSON de --json-out)."""
    carnet = {"cells": [
        _code("x = 1", [{"text": "0.1875"}]),
        _code("y = 2", [{"text": "0.6875"}]),
        _code("z = 3", [{"text": "2.3125"}]),
        _markdown("2 niveaux : 0,19 et 2,31"),
    ]}
    resultat = da.analyze_notebook_dict(carnet, "enum.ipynb")
    finding = [f for f in resultat.findings
                if f.category == "MISSING_FROM_PROSE_ENUMERATION"][0]
    assert "prose enumere 2 niveaux distincts" in finding.details
    assert "orphelin 0.6875" in finding.details


def test_analyze_notebook_dict_est_deterministe():
    """Deux analyses du meme carnet rendent le meme verdict : le module ne
    tient aucun etat entre deux appels."""
    carnet = {"cells": [
        _markdown("le pic vaut 0,69"),
        _code("x = 1", [{"text": "0.1875"}]),
    ]}
    premier = da.analyze_notebook_dict(carnet, "pic.ipynb")
    second = da.analyze_notebook_dict(carnet, "pic.ipynb")
    assert premier == second


def test_le_module_ne_definit_pas_la_fonction_impure():
    """Le module ne porte QUE le coeur pur : la lecture du carnet reste dans
    l'organe."""
    source = MODULE_PATH.read_text(encoding="utf-8")
    assert "def analyze_notebook_dict(" in source
    assert "def analyze_notebook(" not in source
    assert "read_text" not in source
