"""Tests de quant_value_classify.py — couche pure de classification (#26364, T7).

Couvre trois choses :
  * le COMPORTEMENT du module pur (classifieur, guard min-domaine, contexte,
    rapport texte) sur des cas realistes du corpus ;
  * la PURETE du module, verifiee sur son arbre syntaxique : aucune lecture de
    fichier, aucune ecriture, aucun reseau, aucune horloge, aucun print ;
  * l'INTEGRITE de l'organe scan_quant_classify : il expose les noms deplaces
    (meme objet) et ne les redefinit pas.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

# Permettre l'import direct des modules siblings.
ICI = Path(__file__).resolve().parent
OUTILS = ICI.parent
if str(OUTILS) not in sys.path:
    sys.path.insert(0, str(OUTILS))

import quant_value_classify as qvc
import scan_quant_classify as sqc


NOMS_DEPLACES = (
    "_classify_quant_value",
    "_is_modeled_minute",
    "_extract_context",
    "render_text_report",
)

CONSTANTES_DEPLACEES = (
    "_TIME_UNITS",
    "TIME_UNIT_RE",
    "MIN_UNIT_RE",
    "SEMVER_RE",
    "MACHINE_DEP_KEYWORDS",
    "_MACHINE_DEP_PATTERN",
    "ENV_DEP_KEYWORDS",
    "STOCH_KEYWORDS",
    "STRUCT_KEYWORDS",
    "MODELED_MINUTE_EXTRA_KEYWORDS",
    "STRUCTURAL_LOCATIONS",
    "STRUCTURAL_LOCATIONS_V4",
    "DATA_LIST_MARKERS",
    "SEED_KEYWORDS",
    "GLOBAL_SEED_CALL_RE",
    "QUANT_CLASSES",
)


def _arbre(module) -> ast.Module:
    return ast.parse(Path(module.__file__).read_text(encoding="utf-8"))


# --------------------------------------------------------------------------- #
#  Purete du module (arbre syntaxique)
# --------------------------------------------------------------------------- #


class TestPureteModule:
    """Le module ne fait que decider : il ne touche au monde qu'a travers ses
    arguments et sa valeur de retour."""

    INTERDITS_NOMS = {
        "open", "print", "input", "exec", "eval", "exit", "quit", "compile",
        "__import__", "breakpoint",
    }
    INTERDITS_ATTRS = {
        "read_text", "write_text", "read_bytes", "write_bytes", "open",
        "unlink", "mkdir", "makedirs", "rmdir", "remove", "rename", "replace",
        "system", "popen", "run", "Popen", "check_output", "call",
        "urlopen", "request", "now", "today", "utcnow", "time", "sleep",
        "debug", "info", "warning", "error", "critical", "log",
    }
    INTERDITS_MODULES = {
        "sys", "json", "datetime", "time", "logging", "subprocess", "socket",
        "requests", "urllib", "shutil", "tempfile", "pathlib", "random",
        "hashlib", "uuid", "pickle", "asyncio", "threading",
    }

    def test_imports_autorises_seulement(self):
        """Aucun module d'E/S, d'horloge, de reseau ou de journalisation."""
        modules = set()
        for noeud in ast.walk(_arbre(qvc)):
            if isinstance(noeud, ast.Import):
                modules.update(alias.name.split(".")[0] for alias in noeud.names)
            elif isinstance(noeud, ast.ImportFrom) and noeud.module:
                modules.add(noeud.module.split(".")[0])
        assert modules <= {"__future__", "os", "re", "typing"}, modules
        assert not (modules & self.INTERDITS_MODULES), modules

    def test_aucun_appel_interdit(self):
        """Ni open/print/exec, ni methode d'ecriture, ni entree/sortie."""
        fautes = []
        for noeud in ast.walk(_arbre(qvc)):
            if not isinstance(noeud, ast.Call):
                continue
            cible = noeud.func
            if isinstance(cible, ast.Name) and cible.id in self.INTERDITS_NOMS:
                fautes.append(cible.id)
            if isinstance(cible, ast.Attribute):
                if cible.attr in self.INTERDITS_ATTRS:
                    fautes.append(cible.attr)
                if (isinstance(cible.value, ast.Name)
                        and cible.value.id == "sys" and cible.attr in {"exit", "stdout", "stderr"}):
                    fautes.append("sys." + cible.attr)
        assert not fautes, f"appels impurs dans le module : {fautes}"

    def test_aucun_print_ni_journalisation(self):
        """Le mot print n'apparait meme pas comme noeud Nom."""
        noms = {n.id for n in ast.walk(_arbre(qvc)) if isinstance(n, ast.Name)}
        assert "print" not in noms
        source = Path(qvc.__file__).read_text(encoding="utf-8")
        assert "print(" not in source

    def test_corps_de_module_sans_effet_de_bord(self):
        """Au chargement : que des definitions, aucun appel libre (hors
        re.compile) ni affectation de cote."""
        arbre = _arbre(qvc)
        for noeud in arbre.body:
            assert isinstance(noeud, (
                ast.Expr, ast.Import, ast.ImportFrom, ast.Assign,
                ast.FunctionDef, ast.AnnAssign,
            )), type(noeud).__name__

    def test_signature_de_render_text_report_sans_dependance_a_l_organe(self):
        """Le module ne connait pas les dataclasses de l'organe."""
        source = Path(qvc.__file__).read_text(encoding="utf-8")
        assert "NotebookQuantClasses" not in source
        assert "QuantClassFinding" not in source


# --------------------------------------------------------------------------- #
#  L'organe expose et ne redefinit pas
# --------------------------------------------------------------------------- #


class TestIntegriteOrgane:
    """L'organe reexporte les noms deplaces, sans les redefinir."""

    @pytest.mark.parametrize("nom", NOMS_DEPLACES)
    def test_fonction_deplacee_absente_de_l_organe(self, nom):
        """Un test qui echoue si l'organe redefinit une fonction deplacee."""
        arbre = _arbre(sqc)
        redefinitions = [
            n.name for n in arbre.body
            if isinstance(n, ast.FunctionDef) and n.name == nom
        ]
        assert not redefinitions, (
            f"{nom} est redeplacee dans l'organe : la couche pure doit rester "
            "dans quant_value_classify.py")

    @pytest.mark.parametrize("nom", CONSTANTES_DEPLACEES)
    def test_constante_deplacee_non_redefinie(self, nom):
        """Les constantes de classification ne sont pas redefinies localement."""
        arbre = _arbre(sqc)
        redefinitions = []
        for n in arbre.body:
            if isinstance(n, ast.Assign):
                for cible in n.targets:
                    if isinstance(cible, ast.Name) and cible.id == nom:
                        redefinitions.append(nom)
        assert not redefinitions, f"{nom} est redefinie dans l'organe"

    @pytest.mark.parametrize("nom", NOMS_DEPLACES + CONSTANTES_DEPLACEES)
    def test_nom_expose_et_meme_objet(self, nom):
        """L'espace de noms observable de l'organe est inchange."""
        assert hasattr(sqc, nom), f"{nom} absent de scan_quant_classify"
        assert hasattr(qvc, nom), f"{nom} absent de quant_value_classify"
        assert getattr(sqc, nom) is getattr(qvc, nom)

    def test_classes_du_triage(self):
        assert qvc.QUANT_CLASSES == (
            "STRUCTUREL", "MACHINE-DEP", "ENV-DEP", "STOCHASTIQUE-NON-SEEDEE")


# --------------------------------------------------------------------------- #
#  Comportement du classifieur
# --------------------------------------------------------------------------- #


class TestClassifyQuantValue:
    """Comportement du classifieur 4-classes, cas representatifs du corpus."""

    def test_structurel_duree_estimee(self):
        cls, rationale = qvc._classify_quant_value(
            "45", 45.0, "durée estimée : ", " minutes pour cet exercice")
        assert cls == "STRUCTUREL"
        assert "durée estimée" in rationale or "structurel" in rationale

    def test_machine_dep_timing(self):
        cls, rationale = qvc._classify_quant_value(
            "42", 42.0, "l'algorithme s'exécute en ", " ms sur ce CPU")
        assert cls == "MACHINE-DEP"
        assert "machine-dep" in rationale

    def test_machine_dep_unite_temporelle_dans_le_contexte(self):
        cls, rationale = qvc._classify_quant_value(
            "12", 12.0, "contre 40 ms sur la machine, gain de ", " pour cent")
        assert cls == "MACHINE-DEP"
        assert "unite temporelle" in rationale

    def test_env_dep_semver(self):
        cls, _ = qvc._classify_quant_value(
            "3.10.12", 3.10, "sous python ", " dans le notebook")
        assert cls == "ENV-DEP"

    def test_env_dep_mot_cle(self):
        cls, rationale = qvc._classify_quant_value(
            "2.4", 2.4, "version de numpy ", " dans l'environnement")
        assert cls == "ENV-DEP"
        assert "env" in rationale or "semver" in rationale

    def test_stochastique_non_seedee(self):
        cls, rationale = qvc._classify_quant_value(
            "0.87", 0.87, "accuracy obtenue : ", " sur le jeu de test")
        assert cls == "STOCHASTIQUE-NON-SEEDEE"
        assert "stochastique" in rationale

    def test_stochastique_seedee_en_amont_devient_structurelle(self):
        cls, rationale = qvc._classify_quant_value(
            "0.87", 0.87, "accuracy obtenue : ", " sur le jeu de test",
            seeded_upstream=True)
        assert cls == "STRUCTUREL"
        assert "seede" in rationale

    def test_seed_local_devient_structurelle(self):
        cls, rationale = qvc._classify_quant_value(
            "0.87", 0.87, "accuracy avec random_state=42 : ", " sur le jeu")
        assert cls == "STRUCTUREL"
        assert "seed" in rationale

    def test_tag_machine_dep_deja_draine(self):
        cls, rationale = qvc._classify_quant_value(
            "0.5", 0.5, "runtime machine-dep : ~", " s ici")
        assert cls == "STRUCTUREL"
        assert "machine-dep" in rationale

    def test_guard_min_domaine(self):
        cls, rationale = qvc._classify_quant_value(
            "15", 15.0,
            "probabilité d'arriver en moins de ",
            " minutes, et une fenêtre de départ entre 14 et 18 min",
            wide_context=("probabilité d'arriver en moins de 15 minutes, et une "
                          "fenêtre de départ entre 14 et 18 min"))
        assert cls == "STRUCTUREL"
        assert "min" in rationale

    def test_guard_min_domaine_bloque_par_runtime(self):
        cls, _ = qvc._classify_quant_value(
            "15", 15.0, "le run complet prend ",
            " minutes, soit 3 min de plus qu'avant",
            wide_context=("le run complet prend 15 minutes, soit 3 min de plus "
                          "qu'avant, sur ce trajet de traitement"))
        assert cls == "MACHINE-DEP"

    def test_data_list_protege_de_machine_dep(self):
        cls, _ = qvc._classify_quant_value(
            "8", 8.0, "{8, 10, 11, 12} observations en ", " secondes")
        assert cls != "MACHINE-DEP"

    def test_liste_numerotee_entier_debut_de_ligne(self):
        cls, rationale = qvc._classify_quant_value(
            "3", 3.0, "", ". comprendre le algorithme")
        assert cls == "STRUCTUREL"
        assert "numerot" in rationale or "numérot" in rationale

    def test_arithmetique_horloge(self):
        cls, rationale = qvc._classify_quant_value(
            "2", 2.0, "11 h + 3 h = ", " h")
        assert cls == "STRUCTUREL"
        assert "horloge" in rationale

    def test_cross_ref_slug_notebook(self):
        cls, rationale = qvc._classify_quant_value(
            "6", 6.0, "voir pymc-", "-debugging pour le detail")
        assert cls == "STRUCTUREL"
        assert "slug" in rationale

    def test_citation_biblio_vol_issue_pages(self):
        cls, rationale = qvc._classify_quant_value(
            "195", 195.0, "Physics Letters B, ", "(2), 216-222")
        assert cls == "STRUCTUREL"
        assert "citation" in rationale

    def test_compteur_structurel(self):
        cls, rationale = qvc._classify_quant_value(
            "3", 3.0, "randomiser sur ses ", " actions du jeu")
        assert cls == "STRUCTUREL"
        assert "compteur structurel" in rationale

    def test_guard_v4_section_number(self):
        cls, rationale = qvc._classify_quant_value(
            "1.2", 1.2, "## ", " section du notebook")
        assert cls == "STRUCTUREL"
        assert "v4" in rationale

    def test_mot_cle_structurel(self):
        cls, rationale = qvc._classify_quant_value(
            "42", 42.0, "ordre de grandeur théorique : ", " combinaisons")
        assert cls == "STRUCTUREL"
        assert "structurel" in rationale

    def test_defaut_structurel(self):
        cls, rationale = qvc._classify_quant_value(
            "1000", 1000.0, "Le dataset contient ", " images")
        assert cls == "STRUCTUREL"
        assert "defaut" in rationale

    def test_localisation_structurelle_post_temps(self):
        cls, rationale = qvc._classify_quant_value(
            "1", 1.0, "rung ", " : ms sur 100 tirages")
        assert cls == "STRUCTUREL"
        assert "localisation" in rationale

    def test_mot_cle_machine_dep_borne(self):
        cls, rationale = qvc._classify_quant_value(
            "0.2", 0.2, "benchmark ", " obtenu sur la machine")
        assert cls == "MACHINE-DEP"
        assert "machine-dep" in rationale


class TestIsModeledMinute:
    """Guard min-domaine : double evidence, failure-mode safe."""

    def test_min_sans_runtime_absorbee(self):
        assert qvc._is_modeled_minute(
            "15", "fenêtre de départ ", " min",
            "fenêtre de départ entre 14 et 18 min, clusters") is True

    def test_runtime_bloque(self):
        assert qvc._is_modeled_minute(
            "15", "le run prend ", " min", "le run prend 15 min") is False

    def test_sans_kw_domaine_refuse(self):
        assert qvc._is_modeled_minute(
            "15", "la valeur vaut ", " min", "la valeur vaut 15 min") is False

    def test_unite_autre_que_min_refusee(self):
        assert qvc._is_modeled_minute(
            "2", "a pris ", " h", "a pris 2 h au cluster") is False


class TestExtractContext:
    """Contexte a la fenetre, coupe a la ligne."""

    def test_fenetre_40_autour_du_match(self):
        texte = "Le calcul prend 42 ms sur cette machine."
        debut = texte.index("42")
        prefix, suffix = qvc._extract_context(texte, debut, debut + 2)
        assert prefix == "le calcul prend "
        assert suffix == " ms sur cette machine."
        assert prefix == prefix.lower() and suffix == suffix.lower()

    def test_coupe_a_la_ligne(self):
        texte = "Ligne un 12\nLigne deux 34\nLigne trois"
        debut = texte.index("12")
        prefix, suffix = qvc._extract_context(texte, debut, debut + 2)
        assert prefix == "ligne un "
        assert suffix == ""

    def test_fenetre_large(self):
        texte = "x" * 50 + " 7 " + "y" * 50
        debut = texte.index("7")
        prefix, suffix = qvc._extract_context(texte, debut, debut + 1, window=120)
        assert len(prefix) == 51
        assert len(suffix) == 51


class TestRenderTextReport:
    """Rendu markdown du rapport : structure et compteurs."""

    def _resultat(self, nom, by_class, total=None):
        """Objet compatible avec la dataclass NotebookQuantClasses."""
        total_findings = sum(by_class.values()) if total is None else total
        if hasattr(sqc, "NotebookQuantClasses"):
            return sqc.NotebookQuantClasses(
                path=nom, total_findings=total_findings, by_class=by_class)
        return SimpleNamespace(path=nom, total_findings=total_findings,
                               by_class=by_class)

    def test_rapport_vide(self):
        texte = qvc.render_text_report([])
        assert "Total notebooks analyses : 0" in texte
        assert "Total findings : 0" in texte
        assert "  - TOTAL drainable : 0" in texte

    def test_rapport_compteurs_par_classe(self):
        r1 = self._resultat("a/Notebook-Un.ipynb", {
            "STRUCTUREL": 2, "MACHINE-DEP": 3, "ENV-DEP": 1,
            "STOCHASTIQUE-NON-SEEDEE": 0})
        r2 = self._resultat("b/Notebook-Deux.ipynb", {
            "STRUCTUREL": 0, "MACHINE-DEP": 0, "ENV-DEP": 0,
            "STOCHASTIQUE-NON-SEEDEE": 2})
        texte = qvc.render_text_report([r1, r2])
        assert "Total notebooks analyses : 2" in texte
        assert "Notebooks avec >= 1 valeur drainable (MACHINE/ENV/STOCH) : 2" in texte
        assert "Total findings : 8" in texte
        assert "  - MACHINE-DEP : 3" in texte
        assert "  - ENV-DEP : 1" in texte
        assert "  - STOCHASTIQUE-NON-SEEDEE : 2" in texte
        assert "  - TOTAL drainable : 6" in texte
        assert "| `Notebook-Un.ipynb` | 3 | 1 | 0 | 4 |" in texte
        assert "| `Notebook-Deux.ipynb` | 0 | 0 | 2 | 2 |" in texte
        assert texte.endswith("\n")

    def test_rapport_ignore_les_notebooks_propres_dans_le_top(self):
        propre = self._resultat("c/Propre.ipynb", {
            "STRUCTUREL": 4, "MACHINE-DEP": 0, "ENV-DEP": 0,
            "STOCHASTIQUE-NON-SEEDEE": 0})
        texte = qvc.render_text_report([propre])
        assert "Notebooks avec >= 1 valeur drainable (MACHINE/ENV/STOCH) : 0" in texte
        assert "Propre.ipynb" not in texte

    def test_rapport_ordre_top10_par_drainable(self):
        rs = [self._resultat(
            f"n{i}.ipynb",
            {"STRUCTUREL": 0, "MACHINE-DEP": i, "ENV-DEP": 0,
             "STOCHASTIQUE-NON-SEEDEE": 0})
            for i in range(1, 12)]
        texte = qvc.render_text_report(rs)
        lignes = [l for l in texte.splitlines() if l.startswith("| `")]
        assert len(lignes) == 10
        assert "n11.ipynb" in lignes[0]
        assert "n2.ipynb" in lignes[-1]
