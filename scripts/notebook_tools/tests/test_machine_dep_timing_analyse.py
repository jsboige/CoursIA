"""Tests de la couche d'analyse pure du chronometrage machine-dep (#26364).

Tranche T7 : le module `machine_dep_timing_analyse.py` recoit du texte ou des
structures deja lues et rend des structures. On teste ici :

  * le COMPORTEMENT des fonctions de decision extraites de l'organe ;
  * la PURETE du module, verifiee sur l'arbre syntaxique (aucune lecture de
    fichier, aucun reseau, aucune horloge, aucun print, aucun code de sortie) ;
  * l'INTEGRITE de l'organe : il expose les noms deplaces (meme objet, l'import
    ne recree rien) et ne les redefinit pas.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import machine_dep_timing_analyse as analyse  # noqa: E402
import check_machine_dep_timing as organe  # noqa: E402

MODULE_PATH = Path(analyse.__file__)
ORGANE_PATH = Path(organe.__file__)

FONCTIONS_DEPLACEES = (
    "_categorize",
    "_is_range_bound",
    "_is_detached_approximate",
    "_is_section_number",
    "_is_unit_conversion",
    "_is_code_constant_translation",
    "_iter_markdown_lines",
    "_parse_numbers",
    "_values_close",
    "_output_values",
    "_source_values",
    "_derived_ratios",
)

CONSTANTES_DEPLACEES = (
    "WALLCLOCK_KEYWORDS",
    "DISTRIBUTION_KEYWORDS",
    "PROTOCOL_KEYWORDS",
    "CONTENT_DURATION_CONSTRAINT_RE",
    "PARAM_DURATION_RE",
    "TIMEOUT_LIMIT_RE",
    "CATEGORY_WALLCLOCK",
    "CATEGORY_DISTRIBUTION",
    "CATEGORY_AMBIGUOUS",
    "CATEGORY_DOMAIN_QUANTITY",
    "PROVENANCE_TOLERANCE",
    "PROVENANCE_SCALES",
    "PROVENANCE_ORDER",
    "PROVENANCE_UNBACKED",
    "_NUMBER_RE",
    "_OUTPUT_CHAR_BUDGET",
)


# --------------------------------------------------------------------------- #
#  Comportement : _categorize
# --------------------------------------------------------------------------- #
def test_categorize_distribution_prioritaire() -> None:
    line = "Gaussian(15.33, 1.32) -> moyenne 15.33 min, ecart type 1.32 min"
    assert analyse._categorize(line, "15.33 min") == analyse.CATEGORY_DISTRIBUTION


def test_categorize_protocole_consensus_domaine() -> None:
    line = "sur Ethereum, temps de bloc 12 blocs ~ 2 min"
    assert analyse._categorize(line, "2 min") == analyse.CATEGORY_DOMAIN_QUANTITY


def test_categorize_contrainte_de_contenu_et_controle_positif() -> None:
    video = "contraintes de duree (moins de 5 minutes pour YouTube Shorts)"
    debit = "Temps : 1M / 40 = 25,000 secondes"
    assert analyse._categorize(video, "5 minutes") == analyse.CATEGORY_DOMAIN_QUANTITY
    assert analyse._categorize(debit, "25,000 secondes") == analyse.CATEGORY_WALLCLOCK


def test_categorize_parametre_audio_et_timeout() -> None:
    audio = "Silence inter-segment: 500ms, fade in/out de 200ms"
    timeout = "Lancons le solveur CP-SAT avec un timeout de 30 secondes"
    assert analyse._categorize(audio, "500ms") == analyse.CATEGORY_DOMAIN_QUANTITY
    assert analyse._categorize(timeout, "30 secondes") == analyse.CATEGORY_DOMAIN_QUANTITY


def test_categorize_arithmetique_deterministe() -> None:
    somme = "5 + 4 = 9 min pour la livraison drone"
    produit = "13 x 500ms = 6.5s d'assemblage"
    assert analyse._categorize(somme, "9 min") == analyse.CATEGORY_DOMAIN_QUANTITY
    assert analyse._categorize(produit, "6.5s") == analyse.CATEGORY_DOMAIN_QUANTITY


def test_categorize_wallclock_et_defaut_conservateur() -> None:
    mesure = "Le build a pris 2.4 s en wall-clock time."
    sans_mot = "Le traitement dure 4.5 sec."
    assert analyse._categorize(mesure, "2.4 s") == analyse.CATEGORY_WALLCLOCK
    assert analyse._categorize(sans_mot, "4.5 sec") == analyse.CATEGORY_WALLCLOCK


# --------------------------------------------------------------------------- #
#  Comportement : exemptions positionnelles
# --------------------------------------------------------------------------- #
def test_is_range_bound_fourchettes_et_bornes() -> None:
    line = "le calcul prend 1-2 min environ"
    pos = line.index("2 min")
    assert analyse._is_range_bound(line, pos, pos + len("2 min")) is True

    borne_haute = "attendre < 30 sec"
    pos2 = borne_haute.index("30 sec")
    assert analyse._is_range_bound(borne_haute, pos2, pos2 + len("30 sec")) is True

    borne_fermee = "attendre <= 30 sec"
    pos3 = borne_fermee.index("30 sec")
    assert analyse._is_range_bound(borne_fermee, pos3, pos3 + len("30 sec")) is True

    mesure = "le run a pris 4.5 sec"
    pos4 = mesure.index("4.5 sec")
    assert analyse._is_range_bound(mesure, pos4, pos4 + len("4.5 sec")) is False


def test_is_range_bound_blockquote_nest_pas_une_borne() -> None:
    line = "> 25 s, zero barre minute chargee"
    pos = line.index("25 s")
    assert analyse._is_range_bound(line, pos, pos + len("25 s")) is False


def test_is_detached_approximate_tilde_et_forme_francaise() -> None:
    assert analyse._is_detached_approximate("foo ~ 2 min", 6) is True
    assert analyse._is_detached_approximate("foo ≈ 2 min", 6) is True
    phrase = "chaque segment prend de l'ordre de 3 s a generer"
    pos = phrase.index("3 s")
    assert analyse._is_detached_approximate(phrase, pos) is True
    assert analyse._is_detached_approximate("duree 2 min", 6) is False


def test_is_section_number_header_decimal_seulement() -> None:
    ligne = "### 2.3 MIN (FIN) -- l'independance des choix"
    assert analyse._is_section_number(ligne, ligne.index("2.3 MIN"), "2.3 MIN")
    assert not analyse._is_section_number("Le build a dure 2.3 MIN", 16, "2.3 MIN")
    assert not analyse._is_section_number("### 30 min de build", 4, "30 min")


def test_is_unit_conversion_entre_parentheses() -> None:
    ligne = "| Recherche | 500s (8.3 min) | 8000 MB |"
    assert analyse._is_unit_conversion(ligne, ligne.index("8.3 min"))
    assert not analyse._is_unit_conversion("mesure finale (8.3 min d'ecart)", 14)
    assert not analyse._is_unit_conversion("La resolution a pris 8.3 min au total.", 0)


def test_is_code_constant_translation_sleep_avant_le_match() -> None:
    ligne = "`sleep(0.1)` = polling toutes les 100ms"
    assert analyse._is_code_constant_translation(ligne, ligne.index("100ms"))
    assert not analyse._is_code_constant_translation("Le polling prend 100ms par cycle.", 0)


def test_iter_markdown_lines_formes_de_source() -> None:
    assert analyse._iter_markdown_lines({"source": ["a\n", "b\n"]}) == ["a", "b"]
    assert analyse._iter_markdown_lines({"source": "x\ny"}) == ["x", "y"]
    assert analyse._iter_markdown_lines({"source": ""}) == []
    assert analyse._iter_markdown_lines({}) == []


# --------------------------------------------------------------------------- #
#  Comportement : nombres et provenance
# --------------------------------------------------------------------------- #
def test_parse_numbers_virgule_francaise_et_entiers() -> None:
    assert analyse._parse_numbers("0,041 s") == [0.041]
    assert analyse._parse_numbers("2,97 et 2.97") == [2.97, 2.97]
    assert analyse._parse_numbers("aucun nombre ici") == []


def test_values_close_arrondi_echelle_et_rejet() -> None:
    assert analyse._values_close(2.97, 2.9682)
    assert analyse._values_close(60.0, 0.0587)
    assert not analyse._values_close(47.0, 2.9682)
    assert not analyse._values_close(47.0, 0.0410)
    assert not analyse._values_close(1.0, 0.0)


def test_output_values_couvre_textes_et_exclut_images() -> None:
    data = {"cells": [
        {"cell_type": "code", "outputs": [
            {"text": ["duree 2,97 s\n"]},
            {"data": {"image/png": "base64 42", "text/plain": ["valeur 8.5"]}},
            {"data": {"application/json": {"x": 13}}},
        ]},
    ]}
    valeurs = analyse._output_values(data)
    assert 2.97 in valeurs
    assert 8.5 in valeurs
    assert 42.0 not in valeurs
    assert analyse._output_values({}) == []


def test_source_values_ne_lit_que_les_cellules_de_code() -> None:
    data = {"cells": [
        {"cell_type": "markdown", "source": "15 minutes"},
        {"cell_type": "code", "source": ["timing = 2.4\n", "n = 30\n"]},
    ]}
    assert analyse._source_values(data) == [2.4, 30.0]
    assert analyse._source_values({}) == []


def test_derived_ratios_facteurs_et_bornes() -> None:
    ratios = analyse._derived_ratios([2.97, 0.041])
    assert any(abs(r - 2.97 / 0.041) < 1e-9 for r in ratios)
    assert all(1.0 < r < 100_000.0 for r in ratios)
    assert analyse._derived_ratios([1.0], top_n=1, cap=0) == []
    assert analyse._derived_ratios([], ) == []


def test_provenance_for_snippet_ordre_de_preference() -> None:
    # OUT prime sur DER, SRC et COMP.
    assert analyse.provenance_for_snippet("2,97 s", [2.9682], [2.97 / 0.041], [2.97], [2.97]) == "OUT"
    assert analyse.provenance_for_snippet("72x", [1.0], [72.0], [72.0], None) == "DER"
    assert analyse.provenance_for_snippet("500 ms", [1.0], [], [0.5], None) == "SRC"


def test_provenance_for_snippet_compagnon_paresseux_et_unbacked() -> None:
    # Sans compagnons fournis, la decision est suspendue (None) : l'organe charge.
    assert analyse.provenance_for_snippet("47 s", [1.0], [], [], None) is None
    # Avec compagnons, COMP ou unbacked.
    assert analyse.provenance_for_snippet("47 s", [1.0], [], [], [47.0]) == "COMP"
    assert analyse.provenance_for_snippet("47 s", [1.0], [], [], [3.0]) == "unbacked"
    # Sans nombre lisible : unbacked sans rien charger.
    assert analyse.provenance_for_snippet("rapide", [], [], [], None) == "unbacked"


# --------------------------------------------------------------------------- #
#  Purete : controle sur l'arbre syntaxique du module
# --------------------------------------------------------------------------- #
MODULES_AUTORISES = {"__future__", "re"}
APPELS_INTERDITS = {
    "open", "print", "input", "eval", "exec", "compile", "__import__",
    "breakpoint", "exit", "quit",
}
ATTRIBUTS_INTERDITS = {
    "read_text", "write_text", "read_bytes", "write_bytes", "open", "unlink",
    "mkdir", "rglob", "glob", "exists", "is_file", "is_dir", "system",
    "popen", "run", "check_output", "urlopen", "now", "today", "time",
    "monotonic", "perf_counter", "getLogger", "basicConfig",
}
RACINES_INTERDITES = {
    "os", "sys", "pathlib", "Path", "subprocess", "time", "datetime",
    "logging", "socket", "urllib", "requests", "json", "random",
}


def _arbre() -> ast.Module:
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"), filename=str(MODULE_PATH))


def test_module_n_importe_que_re_et_future() -> None:
    noms: set[str] = set()
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Import):
            noms.update(alias.name.split(".")[0] for alias in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            if noeud.module:
                noms.add(noeud.module.split(".")[0])
    assert noms <= MODULES_AUTORISES, f"imports hors purete : {noms - MODULES_AUTORISES}"


def test_module_sans_appel_ni_attribut_impur() -> None:
    fautes: list[str] = []
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Call):
            if isinstance(noeud.func, ast.Name) and noeud.func.id in APPELS_INTERDITS:
                fautes.append(f"appel interdit {noeud.func.id}")
            if isinstance(noeud.func, ast.Attribute) and noeud.func.attr in ATTRIBUTS_INTERDITS:
                fautes.append(f"attribut interdit .{noeud.func.attr}")
        elif isinstance(noeud, ast.Attribute) and noeud.attr in ATTRIBUTS_INTERDITS:
            fautes.append(f"lecture interdite .{noeud.attr}")
    assert not fautes, "; ".join(sorted(set(fautes)))


def test_module_sans_acces_aux_modules_impurs_ni_sys_exit() -> None:
    fautes: list[str] = []
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Name) and noeud.id in RACINES_INTERDITES:
            fautes.append(noeud.id)
        elif isinstance(noeud, ast.Attribute) and noeud.attr in ("exit", "_exit"):
            fautes.append(noeud.attr)
    assert not fautes, "; ".join(sorted(set(fautes)))


def test_module_sans_main_ni_bloc_d_execution() -> None:
    arbre = _arbre()
    assert not any(
        isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
        and noeud.name in ("main", "__main__")
        for noeud in arbre.body
    )
    # Aucun `if __name__ == "__main__"` en fin de module.
    assert not any(
        isinstance(noeud, ast.If)
        and isinstance(noeud.test, ast.Compare)
        and isinstance(noeud.test.left, ast.Name)
        and noeud.test.left.id == "__name__"
        for noeud in arbre.body
    )


# --------------------------------------------------------------------------- #
#  Integrite de l'organe : delegation sans redefinition
# --------------------------------------------------------------------------- #
def test_organe_ne_redefinit_aucune_fonction_deplacee() -> None:
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"), filename=str(ORGANE_PATH))
    definies = {
        noeud.name for noeud in ast.walk(arbre)
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
    }
    doublons = sorted(set(FONCTIONS_DEPLACEES) & definies)
    assert not doublons, f"l'organe redefinit : {doublons}"


def test_organe_expose_les_fonctions_deplacees_par_identite() -> None:
    for nom in FONCTIONS_DEPLACEES:
        assert getattr(organe, nom) is getattr(analyse, nom), nom
    assert organe.provenance_for_snippet is analyse.provenance_for_snippet


def test_organe_expose_les_constantes_deplacees_par_identite() -> None:
    for nom in CONSTANTES_DEPLACEES:
        assert getattr(organe, nom) is getattr(analyse, nom), nom


def test_module_porte_au_moins_150_lignes_de_decision_pure() -> None:
    """Garde de la tranche : une couche trop mince ne vaut pas la peine."""
    lignes = MODULE_PATH.read_text(encoding="utf-8").splitlines()
    code = [
        ligne for ligne in lignes
        if ligne.strip() and not ligne.lstrip().startswith("#")
    ]
    assert len(code) >= 150, f"module trop mince : {len(code)} lignes de code"
