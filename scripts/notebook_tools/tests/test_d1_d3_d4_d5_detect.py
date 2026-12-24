"""Tests de la couche de detection pure d1_d3_d4_d5_detect (#26364, T7).

Trois familles de garanties :
  1. comportement du module pur (D1 sur JSON deja lu, contraction des
     revisions, verdict, lecture de git log, mise en forme texte) ;
  2. purete du module verifiee sur son arbre syntaxique : aucun import
     d'effet de bord, aucune lecture/ecriture, aucun print, aucune horloge ;
  3. l'organe re-exporte les noms deplaces et ne les redefinit PAS (test
     d'arbre syntaxique), ce qui garantit que la decision n'a pas migre en
     double dans l'organe.
"""

from __future__ import annotations

import ast
import json
import os
import subprocess
import sys
from pathlib import Path

# Permettre l'import des modules du dossier parent.
_HERE = Path(__file__).resolve().parent
_TOOLS = _HERE.parent
if str(_TOOLS) not in sys.path:
    sys.path.insert(0, str(_TOOLS))

import d1_d3_d4_d5_detect as detect_mod  # noqa: E402
import scan_d1_d3_d4_d5 as organ  # noqa: E402

_MODULE_SOURCE = (_TOOLS / "d1_d3_d4_d5_detect.py").read_text(encoding="utf-8")
_ORGAN_SOURCE = (_TOOLS / "scan_d1_d3_d4_d5.py").read_text(encoding="utf-8")


# --------------------------------------------------------------------------- #
#  Comportement de la couche pure
# --------------------------------------------------------------------------- #


def _nb(cells: list[dict]) -> str:
    return json.dumps({"cells": cells})


def _md(source: str, index: int = 0) -> dict:
    return {"cell_type": "markdown", "source": source, "index": index}


def _code(outputs: list[dict]) -> dict:
    return {"cell_type": "code", "outputs": outputs}


class TestDetectD1SurJson:
    """D1 : la decision pure prend le JSON HEAD deja lu."""

    def test_prose_orpheline(self):
        nb = _nb([
            _md(["Phi = 0.69"]),
            _code([{"output_type": "stream", "text": ["0.42"]}]),
        ])
        findings = detect_mod.detect_d1_in_notebook_json(nb)
        assert len(findings) == 1
        assert findings[0].category == "D1"
        assert findings[0].sha == "HEAD"
        assert findings[0].subject == "<current>"
        assert "1/1 (100%)" in findings[0].detail

    def test_prose_proche_des_outputs_sans_finding(self):
        nb = _nb([
            _md(["Phi = 0.69"]),
            _code([{"text": "0.70"}]),
        ])
        assert detect_mod.detect_d1_in_notebook_json(nb) == []

    def test_prose_loin_des_outputs(self):
        nb = _nb([
            _md(["Phi = 0.69"]),
            _code([{"text": "0.50"}]),
        ])
        findings = detect_mod.detect_d1_in_notebook_json(nb)
        assert len(findings) == 1
        assert "cell[0]=0.69" in findings[0].detail

    def test_prose_sans_aucun_output(self):
        nb = _nb([_md(["Phi = 0.69"]), _code([])])
        findings = detect_mod.detect_d1_in_notebook_json(nb)
        assert len(findings) == 1
        assert "0 nombre dans les outputs" in findings[0].detail

    def test_prose_vide_sans_finding(self):
        nb = _nb([_md(["# Titre sans nombre"]), _code([{"text": "0.42"}])])
        assert detect_mod.detect_d1_in_notebook_json(nb) == []

    def test_ratio_orphelins_sous_le_seuil(self):
        # 1 orphelin sur 4 mesures = 25% < 30% : pas de D1.
        nb = _nb([
            _md(["10 20 30 40"]),
            _code([{"text": "10 20 30"}]),
        ])
        assert detect_mod.detect_d1_in_notebook_json(nb) == []

    def test_ratio_orphelins_au_dessus_du_seuil(self):
        # 2 orphelins sur 4 mesures = 50% >= 30% : D1.
        nb = _nb([
            _md(["10 20 30 40"]),
            _code([{"text": "10 20"}]),
        ])
        findings = detect_mod.detect_d1_in_notebook_json(nb)
        assert len(findings) == 1
        assert "2/4 (50%)" in findings[0].detail

    def test_json_invalide_sans_finding(self):
        assert detect_mod.detect_d1_in_notebook_json("pas du json") == []

    def test_sortie_html_fr_repond_a_la_prose(self):
        nb = _nb([
            _md(["moyenne 15.33 et sigma 1.32"]),
            _code([{"data": {"text/html": "<div>Gaussian(15,33, 1,32)</div>"}}]),
        ])
        assert detect_mod.detect_d1_in_notebook_json(nb) == []


class TestBuildRevisions:
    """Contraction des revisions depuis des contenus deja lus."""

    def test_entries_vides(self):
        assert detect_mod.build_revisions([]) == []

    def test_contrat_des_entrees(self):
        nb = _nb([
            _md(["Prose"]),
            _code([{"output_type": "stream", "text": ["0.5 1.5"]}]),
            _code([{"data": {"text/plain": "2.5"}}]),
        ])
        revs = detect_mod.build_revisions([
            ("sha1", "feat(ict): ajout", nb),
            ("sha2", "docs(readme): typo", None),
        ])
        assert len(revs) == 2
        assert revs[0].sha == "sha1"
        assert revs[0].subject == "feat(ict): ajout"
        assert revs[0].is_non_substantial is False
        assert revs[0].cells_count == 2
        assert revs[0].numbers_in_outputs == [0.5, 1.5, 2.5]
        assert revs[1].sha == "sha2"
        assert revs[1].is_non_substantial is True
        assert revs[1].cells_count == 0
        assert revs[1].numbers_in_outputs == []

    def test_ordre_des_entrees_preserve(self):
        revs = detect_mod.build_revisions([
            ("a", "feat: ancien", None),
            ("b", "feat: recent", None),
        ])
        assert [r.sha for r in revs] == ["a", "b"]


class TestForensicVerdict:
    """Contraction pure du verdict a partir des findings."""

    def test_aucune_revision(self):
        out = detect_mod.forensic_verdict("x.ipynb", 0, [])
        assert out.verdict == "INDETERMINE"
        assert out.notes == "Aucune revision accessible"
        assert out.is_pathological is False

    def test_une_seule_revision(self):
        out = detect_mod.forensic_verdict("x.ipynb", 1, [])
        assert out.verdict == "INDETERMINE"
        assert out.notes == "Une seule revision -- comparaison impossible"

    def test_sain(self):
        out = detect_mod.forensic_verdict("x.ipynb", 3, [])
        assert out.verdict == "SAIN"
        assert "3 revision(s)" in out.notes
        assert out.total_revisions == 3

    def test_categorie_unique(self):
        f = detect_mod.ForensicFinding("D4", "abc", "rename", "detail")
        out = detect_mod.forensic_verdict("x.ipynb", 2, [f])
        assert out.verdict == "D4+"
        assert out.findings == [f]
        assert "1 finding(s) sur categorie(s) D4" == out.notes

    def test_categories_melangees(self):
        fs = [
            detect_mod.ForensicFinding("D1", "HEAD", "<current>", "d1"),
            detect_mod.ForensicFinding("D5", "abc", "docs: typo", "d5"),
        ]
        out = detect_mod.forensic_verdict("x.ipynb", 2, fs)
        assert out.verdict == "MIXED"
        assert out.is_pathological is True

    def test_d5_exec_seul_non_pathologique(self):
        f = detect_mod.ForensicFinding("D5-EXEC", "abc", "chore: reexec", "d")
        out = detect_mod.forensic_verdict("x.ipynb", 2, [f])
        assert out.verdict == "D5-EXEC+"
        assert out.is_pathological is False

    def test_d5_exec_avec_vrai_d5_pathologique(self):
        fs = [
            detect_mod.ForensicFinding("D5-EXEC", "a", "chore: reexec", "d"),
            detect_mod.ForensicFinding("D5", "b", "docs: typo", "d"),
        ]
        out = detect_mod.forensic_verdict("x.ipynb", 3, fs)
        assert out.verdict == "MIXED"
        assert out.is_pathological is True


class TestParseGitLog:
    """Lecture de la sortie de git log --format=%H%x1f%s."""

    def test_lignes_normales(self):
        out = "abc123\x1ffeat(ict): ajout\n\ndef456\x1fSubject avec espaces\n"
        assert detect_mod.parse_git_log(out) == [
            ("abc123", "feat(ict): ajout"),
            ("def456", "Subject avec espaces"),
        ]

    def test_ligne_malformee_ignoree(self):
        out = "sans separateur\nabc\x1fbien forme\n"
        assert detect_mod.parse_git_log(out) == [("abc", "bien forme")]

    def test_sortie_vide(self):
        assert detect_mod.parse_git_log("") == []

    def test_subject_contenant_le_separateur(self):
        out = "abc\x1fprefixe\x1fsuite\n"
        assert detect_mod.parse_git_log(out) == [("abc", "prefixe\x1fsuite")]


class TestRenderText:
    """Mise en forme texte pure."""

    def test_tableau_et_detail(self):
        nb = detect_mod.NotebookForensic(
            path="dossier/foo.ipynb",
            total_revisions=2,
            verdict="D4+",
            findings=[detect_mod.ForensicFinding(
                "D4", "abcdef1234", "rename(dir): move", "Relocate numerique")],
            notes="1 finding(s) sur categorie(s) D4",
        )
        out = detect_mod.render_text([nb])
        ligne = f"| `foo.ipynb` | 2 | **D4+** | 1 (D4) | 1 finding(s) sur categorie(s) D4 |"
        assert ligne in out
        assert f"### `foo.ipynb` -- verdict **D4+**" in out
        assert f"- **D4** `abcdef12` rename(dir): move" in out

    def test_resultat_sans_finding(self):
        nb = detect_mod.NotebookForensic("x.ipynb", 5, "SAIN", [], "note")
        out = detect_mod.render_text([nb])
        assert f"| `x.ipynb` | 5 | **SAIN** | 0 (-) | note |" in out
        assert "## Detail" in out


# --------------------------------------------------------------------------- #
#  Purete du module (arbre syntaxique)
# --------------------------------------------------------------------------- #

_IMPORTS_AUTORISES = {"__future__", "json", "re", "dataclasses", "pathlib", "typing"}
_NOMS_INTERDITS = {
    "open", "print", "input", "eval", "exec", "compile", "__import__",
    "exit", "quit", "breakpoint",
}
_MODULES_A_NE_JAMAIS_IMPORTER = {
    "os", "sys", "subprocess", "time", "datetime", "logging", "argparse",
    "socket", "urllib", "http", "requests", "shutil", "tempfile",
}
_METHODES_IO = {
    "read_text", "write_text", "read_bytes", "write_bytes", "readline",
    "write", "flush", "rglob", "glob", "mkdir", "unlink", "touch", "exists",
    "is_file", "is_dir", "iterdir", "open", "rename",
}


def _module_ast() -> ast.Module:
    return ast.parse(_MODULE_SOURCE)


class TestPureteDuModule:
    """Le module de detection ne doit avoir aucun effet de bord."""

    def test_imports_strictement_autorises(self):
        for node in ast.walk(_module_ast()):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    racine = alias.name.split(".")[0]
                    assert racine in _IMPORTS_AUTORISES, alias.name
            elif isinstance(node, ast.ImportFrom):
                racine = (node.module or "").split(".")[0]
                assert racine in _IMPORTS_AUTORISES, node.module

    def test_aucun_module_a_effet_de_bord_importe(self):
        importes: set[str] = set()
        for node in ast.walk(_module_ast()):
            if isinstance(node, ast.Import):
                importes.update(alias.name.split(".")[0] for alias in node.names)
            elif isinstance(node, ast.ImportFrom):
                importes.add((node.module or "").split(".")[0])
        assert importes.isdisjoint(_MODULES_A_NE_JAMAIS_IMPORTER), importes

    def test_aucun_nom_d_effet_de_bord(self):
        for node in ast.walk(_module_ast()):
            if isinstance(node, ast.Name):
                assert node.id not in _NOMS_INTERDITS, node.id

    def test_aucun_appel_d_entree_sortie(self):
        for node in ast.walk(_module_ast()):
            if not isinstance(node, ast.Call):
                continue
            func = node.func
            if isinstance(func, ast.Name):
                assert func.id not in _NOMS_INTERDITS, func.id
            elif isinstance(func, ast.Attribute):
                assert func.attr not in _METHODES_IO, func.attr

    def test_aucun_acces_a_horloge_ni_a_environnement(self):
        for node in ast.walk(_module_ast()):
            if isinstance(node, ast.Attribute):
                assert node.attr not in {"environ", "getenv"}, node.attr
                if isinstance(node.value, ast.Name):
                    assert node.value.id not in {
                        "os", "sys", "time", "datetime", "logging", "subprocess",
                    }, node.value.id

    def test_corps_de_module_sans_instruction_executable(self):
        autorises = (
            ast.Expr, ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign,
            ast.FunctionDef, ast.ClassDef,
        )
        for node in _module_ast().body:
            assert isinstance(node, autorises), type(node).__name__
            if isinstance(node, ast.Expr):
                assert isinstance(node.value, ast.Constant), "expression executable"


# --------------------------------------------------------------------------- #
#  L'organe expose les noms deplaces sans les redefinir
# --------------------------------------------------------------------------- #


NOMS_DEPLACES = (
    # Configuration
    "NON_SUBSTANTIAL_PREFIXES",
    "RESTORE_VERBS",
    "RENAME_VERBS",
    "REEXEC_MARKERS",
    "RELATIVE_JUMP_THRESHOLD",
    "SIGNATURE_CHANGE_THRESHOLD",
    "MIN_NUMBER_VALUE",
    "MAX_NUMBER_VALUE",
    "D1_PROSE_MIN",
    "D1_PROSE_MAX",
    "D1_PROXIMITY_REL",
    "D1_PROXIMITY_ABS",
    "D1_ORPHAN_RATIO_THRESHOLD",
    "MEDIAN_FLOOR_FOR_JUMP",
    # Motifs compiles
    "_NUMBER_RE",
    "_FR_NUMBER_RE",
    "_HTML_TAG_RE",
    # Dataclasses
    "NotebookRevision",
    "NumericSignature",
    "ForensicFinding",
    "NotebookForensic",
    # Extraction et classification
    "_extract_numbers_from_text",
    "_extract_numbers_from_html",
    "extract_output_numbers",
    "extract_prose_numbers",
    "_is_non_substantial",
    "_has_restore_verb",
    "_has_rename_verb",
    "_documents_reexecution",
    # Detecteurs et noyaux purs
    "detect_d1_in_notebook_json",
    "detect_d3",
    "detect_d4",
    "detect_d5",
    "parse_git_log",
    "build_revisions",
    "forensic_verdict",
    "render_text",
)

_ENVELOPPES_ORGANE = (
    "_run_git", "get_revisions", "BlobReader", "read_notebook_at_revision",
    "get_current_outputs", "detect_d1", "_build_revisions", "forensic_scan",
    "forensic_scan_paths", "forensic_scan_directory", "_build_arg_parser",
    "main",
)


def _definitions_top_niveau(source: str) -> set[str]:
    noms: set[str] = set()
    for node in ast.parse(source).body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            noms.add(node.name)
    return noms


def _noms_du_module() -> set[str]:
    noms: set[str] = set()
    for node in _module_ast().body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            noms.add(node.name)
    return noms


class TestOrganeReexporteSansRedefinir:
    """L'organe expose les noms deplaces et ne les redefinit jamais."""

    def test_le_module_et_l_organe_partagent_les_memes_objets(self):
        for nom in NOMS_DEPLACES:
            assert hasattr(detect_mod, nom), nom
            assert hasattr(organ, nom), nom
            assert getattr(organ, nom) is getattr(detect_mod, nom), nom

    def test_l_organe_ne_redefinit_aucune_fonction_deplacee(self):
        definis = _definitions_top_niveau(_ORGAN_SOURCE)
        redefinis = sorted(definis.intersection(NOMS_DEPLACES))
        assert not redefinis, (
            "l'organe redefinit des noms deplaces (la decision doit rester "
            "dans d1_d3_d4_d5_detect.py) : " + ", ".join(redefinis)
        )

    def test_toute_definition_du_module_est_declaree_deplacee(self):
        assert _noms_du_module() <= set(NOMS_DEPLACES), (
            _noms_du_module() - set(NOMS_DEPLACES)
        )

    def test_l_organe_garde_ses_enveloppes_de_lecture_et_cli(self):
        definis = _definitions_top_niveau(_ORGAN_SOURCE)
        manquantes = sorted(set(_ENVELOPPES_ORGANE) - definis)
        assert not manquantes, "enveloppes absentes de l'organe : " + ", ".join(manquantes)

    def test_les_enveloppes_sont_bien_definies_par_l_organe(self):
        for nom in _ENVELOPPES_ORGANE:
            objet = getattr(organ, nom)
            assert getattr(objet, "__module__", None) == "scan_d1_d3_d4_d5", nom


# --------------------------------------------------------------------------- #
#  Lancement isole : le dossier du script retire de `sys.path`
# --------------------------------------------------------------------------- #


class TestLancementIsole:
    """L'organe demarre quand son dossier n'est plus dans `sys.path`.

    `python -I` (implies `-P` depuis 3.11) et `PYTHONSAFEPATH=1` retirent
    le dossier du script de `sys.path` : l'import du module voisin doit
    alors etre rendu explicite, sinon l'organe meurt sur un
    `ModuleNotFoundError` avant meme d'analyser quoi que ce soit.
    """

    @staticmethod
    def _lancer(
        *options: str, env: dict[str, str] | None = None
    ) -> subprocess.CompletedProcess:
        commande = [
            sys.executable,
            *options,
            str(_TOOLS / "scan_d1_d3_d4_d5.py"),
            "--help",
        ]
        return subprocess.run(
            commande,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=env,
            check=False,
        )

    def test_l_organe_demarre_sous_python_I(self):
        resultat = self._lancer("-I")
        assert resultat.returncode == 0, resultat.stderr
        assert "ModuleNotFoundError" not in resultat.stderr

    def test_l_organe_demarre_sans_safe_path(self):
        env = dict(os.environ)
        env["PYTHONSAFEPATH"] = "1"
        resultat = self._lancer(env=env)
        assert resultat.returncode == 0, resultat.stderr
        assert "ModuleNotFoundError" not in resultat.stderr
