"""Tests du module pur plan_loss_analyse.py (#26364, tranche T7).

Couvre trois volets :
  * le COMPORTEMENT des fonctions d'analyse déplacées (normalisation,
    extraction, prédicat de substance, justification par body, verdict) ;
  * la PURETÉ du module, contrôlée sur son arbre syntaxique : aucun accès
    fichier, réseau, horloge, sortie, journalisation ni code de sortie ;
  * l'ABSENCE de redéfinition dans l'organe : les fonctions déplacées sont
    importées, pas réécrites, et restent exposées dans son espace de noms.
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(RACINE))

import detect_notebook_plan_loss as dpl  # noqa: E402
import plan_loss_analyse as pla  # noqa: E402

MODULE = RACINE / "plan_loss_analyse.py"
ORGANE = RACINE / "detect_notebook_plan_loss.py"

FONCTIONS_DEPLACEES = (
    "_substance_present_heuristic",
    "_parse_pr_body_markers",
    "_normalize_heading",
    "_significant_tokens",
    "_apply_body_justifications",
    "extract_headings",
    "_normalize_for_search",
    "_extract_bold_inline",
    "_load_notebook_text",
    "_blocking_findings",
)


def _md(source, cell_id=None):
    cellule = {"cell_type": "markdown", "source": source, "metadata": {}}
    if cell_id is not None:
        cellule["id"] = cell_id
    return cellule


def _code(source):
    return {"cell_type": "code", "source": source, "outputs": [],
            "execution_count": None, "metadata": {}}


def _nb(*cellules):
    return {"cells": list(cellules), "metadata": {}, "nbformat": 4,
            "nbformat_minor": 5}


# ---------------------------------------------------------------------------
# Normalisation et tokens
# ---------------------------------------------------------------------------
class TestNormalisation:
    def test_accents_et_casse(self):
        assert pla._normalize_heading("Prérequis") == pla._normalize_heading("Prerequis")
        assert pla._normalize_heading("OBJECTIFS") == pla._normalize_heading("objectifs")

    def test_numeraux_et_ponctuation_terminale(self):
        assert pla._normalize_heading("1. Installation") == \
            pla._normalize_heading("2.3.1. Installation")
        assert pla._normalize_heading("Quand utiliser X ?") == \
            pla._normalize_heading("Quand utiliser X")
        assert pla._normalize_heading("  Foo   bar  ") == "foo bar"

    def test_entree_vide(self):
        assert pla._normalize_heading("") == ""
        assert pla._normalize_heading("   ") == ""

    def test_tokens_significatifs(self):
        tokens = pla._significant_tokens("Objectifs de la séance")
        assert tokens == {"objectifs", "seance"}
        assert pla._significant_tokens("") == set()
        assert pla._significant_tokens("abc") == set()
        assert pla._significant_tokens("Prérequis opérationnels") == \
            pla._significant_tokens("Prerequis operationnels")

    def test_normalisation_recherche(self):
        assert pla._normalize_for_search("Prérequis : SW-3.") == \
            pla._normalize_for_search("prerequis : sw-3")
        assert pla._normalize_for_search("  Objectifs   d'apprentissage  ") == \
            "objectifs d'apprentissage"
        assert pla._normalize_for_search("") == ""


# ---------------------------------------------------------------------------
# Extraction des structures du carnet
# ---------------------------------------------------------------------------
class TestExtraction:
    def test_titres_markdown_seulement(self):
        nb = _nb(
            _md("# H1 titre\n\ntexte"),
            _code("# pas un titre"),
            _md(["## H2 liste", "", "### Dernier"]),
            _md("####### pas un titre"),
            _md("#   "),
        )
        assert pla.extract_headings(nb) == [
            (0, 1, "H1 titre"),
            (2, 2, "H2 liste"),
            (2, 3, "Dernier"),
        ]

    def test_texte_markdown_joint(self):
        nb = _nb(
            _md("Premier paragraphe"),
            _code("print('code')"),
            _md(["Deuxieme", "ligne"]),
            _md("   "),
        )
        assert pla._load_notebook_text(nb) == \
            "Premier paragraphe\n\nDeuxieme\nligne"

    def test_texte_markdown_vide(self):
        assert pla._load_notebook_text(_nb()) == ""
        assert pla._load_notebook_text(_nb(_code("x"))) == ""

    def test_bold_inline_et_queue(self):
        nb = _nb(_md("**Prerequis** : SW-3 Graph Operations.\nSuite"))
        blocs = pla._extract_bold_inline(nb)
        assert "prerequis : sw-3 graph operations" in blocs
        assert "prerequis" in blocs

    def test_bold_inline_seul(self):
        nb = _nb(_md("**Objectifs d'apprentissage**\n- item"))
        assert pla._extract_bold_inline(nb) == {"objectifs d'apprentissage"}

    def test_bold_inline_absent(self):
        assert pla._extract_bold_inline(_nb(_md("Texte simple"))) == set()


# ---------------------------------------------------------------------------
# Predicat de substance (trois passes)
# ---------------------------------------------------------------------------
class TestSubstance:
    def test_section_renommee_exacte(self):
        trouve, mode = pla._substance_present_heuristic(
            "objectifs", {"objectifs"}, set(), "",
        )
        assert (trouve, mode) == (True, "SUBSTANCE_FOUND_RENAMED_SECTION")

    def test_bold_inline_direct_ou_prefixe(self):
        trouve, mode = pla._substance_present_heuristic(
            "prerequis", set(), {"prerequis : sw-3 graph operations"}, "",
        )
        assert (trouve, mode) == (True, "SUBSTANCE_FOUND_INLINE_BOLD")

    def test_token_significatif_survit(self):
        trouve, mode = pla._substance_present_heuristic(
            "quand utiliser quel endpoint", set(), set(),
            "interpretation : dbpedia vs wikidata endpoint",
        )
        assert (trouve, mode) == (True, "SUBSTANCE_FOUND_TOKEN_MATCH")

    def test_substance_introuvable(self):
        trouve, mode = pla._substance_present_heuristic(
            "duree estimee : 50 minutes", {"autre"}, set(),
            "contenu sans aucun token significatif",
        )
        assert (trouve, mode) == (False, None)

    def test_titre_vide_ne_trouve_jamais(self):
        assert pla._substance_present_heuristic("", set(), set(), "") == (False, None)


# ---------------------------------------------------------------------------
# Justification par le body de la PR
# ---------------------------------------------------------------------------
class TestBody:
    def test_marker_valide(self, tmp_path):
        body = ("plan-loss: section assumee -- carnet.ipynb section: "
                "Duree estimee : 50 minutes : section supprimee, contenu deplace")
        justified = pla._parse_pr_body_markers(body, tmp_path / "carnet.ipynb")
        assert justified == {pla._normalize_heading("Duree estimee : 50 minutes")}

    def test_marker_chemin_complet(self, tmp_path):
        body = "plan-loss: section assumee -- dossier/carnet.ipynb section: Intro : raison"
        assert pla._parse_pr_body_markers(body, tmp_path / "carnet.ipynb") == {"intro"}

    def test_marker_autre_carnet_ignore(self, tmp_path):
        body = "plan-loss: section assumee -- autre.ipynb section: Intro : raison"
        assert pla._parse_pr_body_markers(body, tmp_path / "carnet.ipynb") == set()

    def test_marker_sans_raison_inerte(self, tmp_path):
        body = "plan-loss: section assumee -- carnet.ipynb section: Intro :"
        assert pla._parse_pr_body_markers(body, tmp_path / "carnet.ipynb") == set()

    def test_body_vide(self, tmp_path):
        assert pla._parse_pr_body_markers("", tmp_path / "carnet.ipynb") == set()

    def test_apply_justifications(self):
        findings = [
            {"kind": "LOST_SECTION", "base_heading_normalized": "intro"},
            {"kind": "LOST_SECTION", "base_heading_normalized": "autre"},
            {"kind": "STRUCTURE_DRIFT"},
        ]
        out = pla._apply_body_justifications(findings, {"intro"})
        assert [f["kind"] for f in out] == [
            "LOST_SECTION_JUSTIFIED_BY_BODY", "LOST_SECTION", "STRUCTURE_DRIFT",
        ]
        assert findings[0]["kind"] == "LOST_SECTION"

    def test_apply_sans_justification_rend_la_meme_liste(self):
        findings = [{"kind": "LOST_SECTION"}]
        assert pla._apply_body_justifications(findings, set()) is findings


# ---------------------------------------------------------------------------
# Verdict bloquant
# ---------------------------------------------------------------------------
class TestVerdict:
    def test_seules_les_pertes_non_justifiees_bloquent(self):
        findings = [
            {"kind": "LOST_SECTION"},
            {"kind": "LOST_SECTION_JUSTIFIED_BY_BODY"},
            {"kind": "SUBSTANCE_FOUND"},
            {"kind": "STRUCTURE_DRIFT"},
        ]
        assert pla._blocking_findings(findings) == [{"kind": "LOST_SECTION"}]

    def test_liste_vide(self):
        assert pla._blocking_findings([]) == []


# ---------------------------------------------------------------------------
# Purete sur l'arbre syntaxique
# ---------------------------------------------------------------------------
IMPORTS_AUTORISES = {"__future__", "re", "unicodedata", "typing"}
ATTRIBUTS_INTERDITS = {
    "read_text", "write_text", "read_bytes", "write_bytes", "open",
    "mkdir", "unlink", "rename", "replace", "glob", "rglob", "iterdir",
    "exists", "is_file", "is_dir", "resolve", "stat", "cwd", "chdir",
    "system", "popen", "run", "Popen", "check_output", "check_call",
    "urlopen", "getenv", "environ", "time", "now", "utcnow", "today",
    "sleep", "log", "debug", "info", "warning", "error", "critical",
    "write", "flush", "print",
}
NOMS_INTERDITS = {
    "open", "print", "input", "eval", "exec", "__import__", "compile",
    "exit", "quit", "SystemExit",
}


def _arbre(chemin: Path) -> ast.Module:
    return ast.parse(chemin.read_text(encoding="utf-8"), filename=str(chemin))


class TestPurete:
    def test_imports_restreints(self):
        racines = set()
        for noeud in ast.walk(_arbre(MODULE)):
            if isinstance(noeud, ast.Import):
                racines.update(alias.name.split(".")[0] for alias in noeud.names)
            elif isinstance(noeud, ast.ImportFrom):
                racines.add((noeud.module or "").split(".")[0])
        assert racines <= IMPORTS_AUTORISES, \
            f"imports hors purete : {sorted(racines - IMPORTS_AUTORISES)}"

    def test_aucun_nom_ni_attribut_d_effet(self):
        fautes = []
        for noeud in ast.walk(_arbre(MODULE)):
            if isinstance(noeud, ast.Name) and noeud.id in NOMS_INTERDITS:
                fautes.append(f"nom interdit {noeud.id} ligne {noeud.lineno}")
            if isinstance(noeud, ast.Attribute) and noeud.attr in ATTRIBUTS_INTERDITS:
                fautes.append(f"attribut interdit {noeud.attr} ligne {noeud.lineno}")
        assert not fautes, "\n".join(fautes)

    def test_aucun_acces_au_systeme_ni_horloge(self):
        interdits = {"os", "sys", "subprocess", "pathlib", "time", "datetime",
                     "logging", "socket", "urllib", "requests", "io", "shutil",
                     "tempfile", "random", "uuid", "secrets"}
        trouves = set()
        for noeud in ast.walk(_arbre(MODULE)):
            if isinstance(noeud, ast.Import):
                trouves.update(alias.name.split(".")[0] for alias in noeud.names)
            elif isinstance(noeud, ast.ImportFrom):
                trouves.add((noeud.module or "").split(".")[0])
        assert not (trouves & interdits), \
            f"modules d'effet importes : {sorted(trouves & interdits)}"

    def test_aucune_ecriture_ni_sortie(self):
        for noeud in ast.walk(_arbre(MODULE)):
            if isinstance(noeud, ast.Call):
                fonction = noeud.func
                nom = fonction.id if isinstance(fonction, ast.Name) else (
                    fonction.attr if isinstance(fonction, ast.Attribute) else "")
                assert nom not in {"print", "open", "exit", "quit"}, \
                    f"appel interdit {nom} ligne {noeud.lineno}"


# ---------------------------------------------------------------------------
# L'organe importe, ne redefinit pas
# ---------------------------------------------------------------------------
class TestOrgane:
    def test_l_organe_ne_redefinit_aucune_fonction_deplacee(self):
        definies = {
            noeud.name for noeud in _arbre(ORGANE).body
            if isinstance(noeud, ast.FunctionDef)
        }
        redefinies = sorted(definies & set(FONCTIONS_DEPLACEES))
        assert not redefinies, (
            "l'organe redefinit une fonction deplacee dans plan_loss_analyse.py : "
            + ", ".join(redefinies)
        )

    def test_l_organe_expose_les_noms_du_module(self):
        for nom in FONCTIONS_DEPLACEES:
            assert hasattr(pla, nom), f"fonction absente du module : {nom}"
            assert hasattr(dpl, nom), f"nom absent de l'espace de noms de l'organe : {nom}"
            assert getattr(dpl, nom) is getattr(pla, nom), \
                f"l'organe n'expose pas la fonction du module pour {nom}"
