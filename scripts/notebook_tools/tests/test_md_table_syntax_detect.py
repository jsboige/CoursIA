"""Tests de la couche de detection pure des tableaux Markdown (#26364, T7).

Trois familles de controles :
  - comportement du module md_table_syntax_detect : comptage de colonnes,
    predicats de pipes, etat de fences, blocs de table, pathologies detectees ;
  - purete du module verifiee sur son arbre syntaxique : aucun import d'E/S,
    d'horloge, de journalisation ou de reseau, aucun appel a open/print ;
  - contrat de l'organe scan_md_table_syntax : il re-exporte les noms deplaces
    et ne redefinit aucune fonction deplacee.
"""

import ast
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from prose import md_table_syntax_detect as detect  # noqa: E402
import scan_md_table_syntax as organ  # noqa: E402


MODULE_PATH = Path(detect.__file__)
ORGAN_PATH = Path(organ.__file__)

FONCTIONS_DEPLACEES = (
    "detect_md_table_syntax",
    "_find_table_blocks",
    "_build_fence_state",
    "_has_delimiter_pipe",
    "_column_count",
    "_is_out_of_scope",
    "_has_bare_pipe_in_math_span",
    "_math_span_filler",
    "_has_bare_pipe_in_code_span",
    "_is_padded_delimiter",
    "_is_blank",
)


# ---------------------------------------------------------------------------
# Purete : controle statique sur l'arbre syntaxique du module
# ---------------------------------------------------------------------------

IMPORTS_AUTORISES = {"__future__", "pathlib", "re"}

APPELS_INTERDITS = {
    "open", "print", "input", "exec", "eval", "compile", "breakpoint",
    "__import__", "exit", "quit",
}

ATTRIBUTS_INTERDITS = {
    "read_text", "write_text", "read_bytes", "write_bytes", "open",
    "mkdir", "unlink", "rename", "replace", "rmdir", "touch", "glob",
    "rglob", "iterdir", "exists", "is_file", "is_dir", "stat", "read",
    "write", "connect", "urlopen", "now", "today", "utcnow", "sleep",
    "getLogger", "debug", "info", "warning", "error", "critical",
}


def _arbre_module():
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


def test_le_module_n_importe_que_des_modules_purs():
    arbre = _arbre_module()
    noms = set()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            noms.update(alias.name.split(".")[0] for alias in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            assert noeud.module is not None
            noms.add(noeud.module.split(".")[0])
    assert noms <= IMPORTS_AUTORISES, sorted(noms - IMPORTS_AUTORISES)


def test_le_module_n_appelle_aucune_primitive_d_entree_sortie():
    arbre = _arbre_module()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            if isinstance(noeud.func, ast.Name):
                assert noeud.func.id not in APPELS_INTERDITS, noeud.func.id
            if isinstance(noeud.func, ast.Attribute):
                assert noeud.func.attr not in ATTRIBUTS_INTERDITS, noeud.func.attr


def test_le_module_ne_lit_pas_d_horloge_ni_ne_journalise():
    arbre = _arbre_module()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in {
                    "os", "sys", "time", "datetime", "logging", "socket",
                    "subprocess", "urllib", "requests", "random",
                }
        if isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in {
                "os", "sys", "time", "datetime", "logging", "socket",
                "subprocess", "urllib", "requests", "random",
            }


def test_le_module_ne_pose_aucun_etat_global_mutable():
    # Seules les constantes de regex et entiers de reglage sont admises ;
    # aucune liste, dictee ou ensemble global ne doit porter d'etat.
    arbre = _arbre_module()
    for noeud in arbre.body:
        if not isinstance(noeud, ast.Assign):
            continue
        assert isinstance(noeud.value, (ast.Call, ast.Constant)), ast.dump(noeud)
        if isinstance(noeud.value, ast.Call):
            assert isinstance(noeud.value.func, ast.Attribute)
            assert noeud.value.func.attr == "compile"
        for cible in noeud.targets:
            assert isinstance(cible, ast.Name)


# ---------------------------------------------------------------------------
# Contrat de l'organe : re-export sans redefinition
# ---------------------------------------------------------------------------

def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    arbre = ast.parse(ORGAN_PATH.read_text(encoding="utf-8"))
    definies = {
        noeud.name for noeud in arbre.body
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
    }
    redefinies = sorted(definies & set(FONCTIONS_DEPLACEES))
    assert redefinies == [], f"fonctions deplacees encore definies : {redefinies}"


def test_l_organe_expose_tous_les_noms_deplaces():
    for nom in FONCTIONS_DEPLACEES:
        assert hasattr(organ, nom), f"l'organe n'expose plus {nom}"
        assert getattr(organ, nom) is getattr(detect, nom), (
            f"l'organe n'expose pas la meme fonction que le module pour {nom}")


def test_l_organe_reexporte_les_regexes_attendues_par_ses_tests():
    for nom in ("SEP_ROW_RE", "HEADING_RE", "PIPE_LINE_RE", "FENCE_OPEN_RE",
                "FENCE_CLOSE_RE", "ORPHAN_LOOKAHEAD"):
        assert getattr(organ, nom) is getattr(detect, nom)


# ---------------------------------------------------------------------------
# Comportement : comptage de colonnes et predicats de pipes
# ---------------------------------------------------------------------------

class TestColumnCount:
    def test_ligne_bordee_et_non_bordee(self):
        assert detect._column_count("| a | b | c |") == 3
        assert detect._column_count("a | b | c") == 3

    def test_pipe_dans_code_span_exclu(self):
        assert detect._column_count("| Scope | `Crossover | Mutation` | x |") == 3

    def test_pipe_echappe_exclu(self):
        assert detect._column_count("| S | P(T\\|C) | note |") == 3

    def test_pipe_dans_math_exclu(self):
        assert detect._column_count("| $|x|$ | description |") == 2

    def test_devises_ne_bridgint_pas_le_delimiteur(self):
        assert detect._column_count("| OpenAI tts-1 | $15.00 | ~$0.75 |") == 3

    def test_span_de_devise_unitaire_garde_le_delimiteur(self):
        assert detect._column_count(
            "| Modèle | Input ($/1M tokens) | Output ($/1M tokens) |"
        ) == 3


class TestPredicatsPipes:
    def test_ligne_de_table_reelle(self):
        assert detect._has_delimiter_pipe("| a | b |") is True
        assert detect._has_delimiter_pipe("a | b | c") is True

    def test_notation_conditionnelle_exclue(self):
        assert detect._has_delimiter_pipe("- P(Cloudy | Rain=True) = 0.8") is False
        assert detect._has_delimiter_pipe("calculez P(Sprinkler | Rain=True)") is False

    def test_element_de_liste_exclu(self):
        assert detect._has_delimiter_pipe("- |r| > 0.7 : Forte correlation") is False
        assert detect._has_delimiter_pipe("1. |z-score| < 2 : regime normal") is False

    def test_bande_navigation_et_metadonnees_exclues(self):
        assert detect._has_delimiter_pipe(
            "**Navigation** : [Index](README.md) | [Suivant](x.ipynb)") is False
        assert detect._has_delimiter_pipe(
            "**Durée estimée** : ~2h | **Prérequis** : PyTorch") is False

    def test_ligne_de_navigation_sans_libelle_exclue(self):
        assert detect._has_delimiter_pipe(
            "[< Retour au sommaire](../README.md) | [Suivant : X >](./x.ipynb)"
        ) is False

    def test_ligne_de_table_avec_libelle_navigation_reste_detectee(self):
        assert detect._has_delimiter_pipe("| **Navigation** : x | y |") is True

    def test_pipe_dans_code_span_brut(self):
        assert detect._has_bare_pipe_in_code_span("| a | `x|y` | b |") is True
        assert detect._has_bare_pipe_in_code_span("| a | `x\\|y` | b |") is False

    def test_pipe_dans_math_span_brut(self):
        assert detect._has_bare_pipe_in_math_span("| $|F_B| / |A|$ | x |") is True
        assert detect._has_bare_pipe_in_math_span("| $\\mid$ | x |") is False

    def test_pipe_espace_dans_span_math_n_est_pas_brut(self):
        # Le pipe entre deux espaces est le delimiteur de cellule, pas du math.
        assert detect._has_bare_pipe_in_math_span(
            "| Input ($/1M tokens) | Output ($/1M tokens) |") is False

    def test_is_padded_delimiter(self):
        assert detect._is_padded_delimiter("a | b", 2) is True
        assert detect._is_padded_delimiter("a|b", 1) is False
        assert detect._is_padded_delimiter("|", 0) is False


class TestFenceState:
    def test_fence_simple(self):
        lignes = ["avant", "```", "dedans", "```", "apres"]
        assert detect._build_fence_state(lignes) == [
            False, False, True, True, False]

    def test_tilde_et_info_string(self):
        lignes = ["~~~python", "x", "~~~", "", "y"]
        assert detect._build_fence_state(lignes) == [
            False, True, True, False, False]

    def test_fence_indente_dans_une_liste(self):
        lignes = ["- item", "    ```", "    code", "    ```", ""]
        assert detect._build_fence_state(lignes) == [
            False, False, True, True, False]


class TestFindTableBlocks:
    def test_pipes_dans_fence_ignores(self):
        lignes = ["```", "| a | b |", "|---|---|", "| 1 | 2 |", "```"]
        assert detect._find_table_blocks(lignes) == []

    def test_table_reelle_trouvee(self):
        lignes = ["", "| a | b |", "|---|---|", "| 1 | 2 |"]
        blocs = detect._find_table_blocks(lignes)
        assert len(blocs) == 1
        assert blocs[0]["has_sep"] is True
        assert blocs[0]["start"] == 2 and blocs[0]["end"] == 4


class TestIsBlankEtOutOfScope:
    def test_ligne_vide_et_blockquote_seul(self):
        assert detect._is_blank("") is True
        assert detect._is_blank("   ") is True
        assert detect._is_blank(">") is True
        assert detect._is_blank("> texte") is False

    def test_zones_hors_scope(self):
        p = "MyIA.AI.Notebooks/GenAI/Vibe-Coding/Roo-Code/Corrections/roo_task.md"
        assert detect._is_out_of_scope(p)[0] is True
        p2 = "Argumentum/Documentation/Git_Archeology_Report.md"
        assert detect._is_out_of_scope(p2)[0] is True
        assert detect._is_out_of_scope("Search/03_output.ipynb")[0] is True
        assert detect._is_out_of_scope("Search/03_reelle.ipynb") == (False, None)


# ---------------------------------------------------------------------------
# Comportement : pathologies et documents realistes
# ---------------------------------------------------------------------------

class TestPathologies:
    def test_col_mismatch(self):
        lignes = ["| a | b | c |", "|---|---|---|", "| 1 | x | y z | extra |"]
        f = detect.detect_md_table_syntax(lignes)
        assert [x["pathology"] for x in f] == ["COL_MISMATCH"]

    def test_code_span_pipe(self):
        lignes = [
            "| Triptyque | Borne | Concentration |",
            "|-----------|-------|---------------|",
            "| Hoeffding | `P[|emp-true|>eps] <= 2e` | `O(1/sqrt(n))` |",
        ]
        f = detect.detect_md_table_syntax(lignes)
        assert [x["pathology"] for x in f] == ["CODE_SPAN_PIPE"]

    def test_math_span_pipe_notebook_et_markdown(self):
        lignes = [
            "| Objet | Definition | Mesure |",
            "|---|---|---|",
            "| $r$ | rapport $|F_B| / |A|$ | ratio |",
        ]
        f_nb = detect.detect_md_table_syntax(lignes, detect_math_span_pipes=True)
        assert [x["pathology"] for x in f_nb] == ["MATH_SPAN_PIPE"]
        assert detect.detect_md_table_syntax(lignes) == []

    def test_no_sep_trois_lignes(self):
        lignes = ["Texte.", "", "| a | b |", "| 1 | 2 |", "| 3 | 4 |"]
        f = detect.detect_md_table_syntax(lignes)
        assert [x["pathology"] for x in f] == ["NO_SEP"]

    def test_no_blank_before_et_after(self):
        lignes = [
            "Paragraphe colle.",
            "| a | b |",
            "|---|---|",
            "| 1 | 2 |",
            "Suite collee.",
        ]
        pathologies = [x["pathology"] for x in detect.detect_md_table_syntax(lignes)]
        assert pathologies == ["NO_BLANK_BEFORE", "NO_BLANK_AFTER"]

    def test_orphelin_apres_une_image(self):
        lignes = [
            "| A | B |",
            "|---|---|",
            "| 1 | 2 |",
            "",
            "*Figure extraite de foo.png*",
            "",
            "| 3 | 4 |",
        ]
        f = detect.detect_md_table_syntax(lignes)
        assert any(
            x["pathology"] == "ORPHAN_TABLE_ROW" and x["line"] == 7 for x in f)

    def test_orphelin_dans_un_fence_ignore(self):
        lignes = [
            "| A | B |",
            "|---|---|",
            "| 1 | 2 |",
            "",
            "```bash",
            "cat data.txt | grep foo | wc -l",
            "```",
            "",
            "| 3 | 4 |",
        ]
        f = detect.detect_md_table_syntax(lignes)
        assert [x["line"] for x in f if x["pathology"] == "ORPHAN_TABLE_ROW"] == [9]

    def test_table_en_blockquote_reconnue(self):
        lignes = [
            "> | Pattern | Restaure |",
            "> |---|---|",
            "> | a | b |",
        ]
        assert detect.detect_md_table_syntax(lignes) == []

    def test_document_propre_sans_constat(self):
        lignes = [
            "Intro.",
            "",
            "| a | b | c |",
            "|---|---|---|",
            "| 1 | 2 | 3 |",
            "| 4 | 5 | 6 |",
            "",
            "Outro.",
        ]
        assert detect.detect_md_table_syntax(lignes) == []

    def test_les_constats_sont_tries_par_ligne_puis_pathologie(self):
        lignes = [
            "Paragraphe colle.",
            "| a | b |",
            "|---|---|",
            "| 1 | x | y |",
        ]
        f = detect.detect_md_table_syntax(lignes)
        cles = [(x["line"], x["pathology"]) for x in f]
        assert cles == sorted(cles)
