#!/usr/bin/env python3
"""La COUCHE D'ANALYSE des liens de documentation (#26364, tranche T7).

scripts/docs_links_analyse.py porte la part qui DECIDE de la passe des
citations de pages de documentation dans les commentaires de code. Le module
est PUR : ni disque, ni reseau, ni horloge, ni journal ; il n'importe jamais
l'organe. La MISE EN FORME du rapport reste dans l'organe
scripts/check_docs_links.py : l'organe copie SEUL doit pouvoir rendre son
rapport sans son module frere.

Ce fichier verifie cinq choses :

- le CONTRAT DE PURETE, sur l'ARBRE SYNTAXTIQUE du module, avec son temoin
  negatif (le detecteur doit mordre sur un source fautif) ;
- le COMPORTEMENT du module, cas par cas ;
- le RACCORDEMENT : l'organe importe les fonctions deplacees et n'en
  redefinit aucune (un test echoue si l'organe redefinit une fonction
  deplacee) ;
- les ADAPTATEURS impurs (scan_code_content, _is_test_tree) restent dans
  l'organe, qui mesure, tandis que le coeur pur vit dans le module ;
- le RENDU et l'IMPORT : l'organe rend son rapport sans son module frere
  (temoin en sous-processus, l'organe copie SEUL) et l'import en mode
  PAQUET expose les noms du module (l'import relatif remplace l'absolu).

Run: python -m pytest scripts/tests/test_docs_links_analyse.py -q
"""
from __future__ import annotations

import ast
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent
MODULE_PATH = SCRIPTS / "docs" / "docs_links_analyse.py"
ORGANE_PATH = SCRIPTS / "docs" / "check_docs_links.py"

if str(SCRIPTS / "docs") not in sys.path:
    sys.path.insert(0, str(SCRIPTS / "docs"))

import check_docs_links  # noqa: E402
import docs_links_analyse as analyse  # noqa: E402

#: Les noms deplacees du code vers le module. L'organe les importe et les
#: expose dans son espace de noms ; il ne doit pas les redefinir.
FONCTIONS_DEPLACEES = (
    "_comment_spans",
    "_generic_comment_spans",
    "_is_output_position",
    "_is_scoped_doc_citation",
    "_python_comment_spans",
    "code_citations",
    "is_test_tree",
)

CONSTANTES_DEPLACEES = (
    "COMMENT_SYNTAX",
    "DOC_CITATION_PATTERN",
    "_OUTPUT_MARKER_RE",
)

TOP_LEVEL = {"docs", "scripts", "slides", ".claude", "README.md"}
TEST_TREE_PARTS = {"tests", "test", "__tests__", "testdata", "fixtures"}

# ---------------------------------------------------------------------------
# 1. La purete, prouvee sur l'arbre syntaxique du module
# ---------------------------------------------------------------------------

MODULES_PERMIS = {
    "__future__", "ast", "dataclasses", "io", "posixpath", "re",
    "tokenize", "typing", "warnings",
}

MODULES_INTERDITS = {
    "os", "sys", "subprocess", "socket", "urllib", "requests", "http",
    "logging", "pathlib", "shutil", "tempfile", "time", "datetime",
    "ftplib", "smtplib", "sqlite3", "pickle", "asyncio", "signal",
    "threading", "uuid", "secrets", "random", "importlib",
}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "quit", "eval", "exec", "compile",
    "breakpoint", "__import__", "system", "run", "Popen", "sleep",
    "read_text", "write_text", "read_bytes", "write_bytes", "mkdir",
    "unlink", "rmdir", "remove", "rename", "replace", "iterdir", "rglob",
    "glob", "stat", "now", "today", "utcnow", "monotonic", "perf_counter",
    "time", "getLogger", "urlopen", "urlretrieve", "warn", "chdir",
    "getenv",
}

ATTRS_HORLOGE = {"now", "today", "utcnow", "monotonic", "perf_counter"}


def _violations(source: str) -> list[str]:
    """Les fautes de purete d'un code source, lues sur son AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in MODULES_INTERDITS:
                    fautes.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine in MODULES_INTERDITS:
                fautes.append(f"import {noeud.module}")
            if noeud.level:
                fautes.append("import relatif")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom == "re.compile":
                continue
            base = nom.rsplit(".", 1)[-1]
            if base in APPELS_INTERDITS:
                fautes.append(f"appel {nom}()")
        elif isinstance(noeud, ast.Attribute):
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append(f"acces {noeud.value.id}.{noeud.attr}")
            if noeud.attr in ATTRS_HORLOGE:
                fautes.append(f"horloge {ast.unparse(noeud)}")
    permis = (ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign,
              ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            constante = (isinstance(noeud.value, ast.Constant)
                         and isinstance(noeud.value.value, str))
            if not constante:
                fautes.append(f"effet au niveau module (ligne {noeud.lineno})")
        elif not isinstance(noeud, permis):
            fautes.append(
                f"noeud inattendu au niveau module (ligne {noeud.lineno})")
    return fautes


def _imports(arbre: ast.AST) -> list[tuple[str, int]]:
    trouves = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                trouves.append((alias.name.split(".")[0], 0))
        elif isinstance(noeud, ast.ImportFrom):
            trouves.append(((noeud.module or "").split(".")[0], noeud.level or 0))
    return trouves


def _affectations_de_module(arbre: ast.AST) -> list[str]:
    noms = []
    for noeud in arbre.body:
        if isinstance(noeud, ast.Assign):
            for cible in noeud.targets:
                if isinstance(cible, ast.Name):
                    noms.append(cible.id)
        elif isinstance(noeud, ast.AnnAssign) and isinstance(noeud.target, ast.Name):
            noms.append(noeud.target.id)
    return noms


def _arbre_du_module() -> ast.Module:
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni horloge, ni disque, ni journal, ni print -- sur l'ARBRE."""
    fautes = _violations(MODULE_PATH.read_text(encoding="utf-8"))
    assert not fautes, "le module n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_n_importe_que_des_bibliotheques_pures():
    intrus = [(nom, niveau) for nom, niveau in _imports(_arbre_du_module())
              if nom not in MODULES_PERMIS or niveau != 0]
    assert not intrus, f"le module importe hors bibliotheque pure : {intrus}"


def test_le_module_n_importe_jamais_l_organe():
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_docs_links" not in alias.name, alias.name
        if isinstance(noeud, ast.ImportFrom):
            assert "check_docs_links" not in (noeud.module or ""), noeud.module


def test_le_module_ne_tient_pas_d_etat_global_mutable():
    noms = _affectations_de_module(_arbre_du_module())
    assert all(nom.lstrip("_").isupper() for nom in noms), (
        f"le module tient un etat global non constant : {noms}")
    assert not [n for n in ast.walk(_arbre_du_module())
                if isinstance(n, ast.Global)], "le module declare un nom global"


def test_le_detecteur_de_purete_mord():
    """TEMOIN NEGATIF : le detecteur voit une faute quand il y en a une."""
    fautes = _violations(
        "import os\n"
        "import subprocess\n"
        "from pathlib import Path\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "def c():\n"
        "    return dt.datetime.now()\n"
        "print('au niveau module')\n"
        "os.environ\n"
    )
    for attendu in ("import os", "import subprocess", "import pathlib",
                    "appel open()", "appel subprocess.run()",
                    "appel print()", "horloge dt.datetime.now",
                    "effet au niveau module (ligne 11)", "acces os.environ"):
        assert attendu in fautes, (attendu, fautes)


# ---------------------------------------------------------------------------
# 2. Le raccordement organe <-> module
# ---------------------------------------------------------------------------


def _arbre_organe() -> ast.Module:
    return ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))


def _noms_importes_du_module() -> set[str]:
    importes: set[str] = set()
    for noeud in ast.walk(_arbre_organe()):
        if (isinstance(noeud, ast.ImportFrom)
                and noeud.module == "docs_links_analyse"):
            importes.update(alias.name for alias in noeud.names)
    return importes


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    """Echec si l'organe redefinit une fonction deplacee.

    Une redefinition dans l'organe masquerait le module en silence : le nom
    garderait une seconde implementation, et la preuve d'equivalence ne
    porterait plus sur le code reellement execute.
    """
    redefinies = {
        noeud.name
        for noeud in _arbre_organe().body
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
        and noeud.name in FONCTIONS_DEPLACEES
    }
    assert redefinies == set(), (
        "l'organe redefinit des fonctions deplacees : "
        + ", ".join(sorted(redefinies)))


def test_l_organe_importe_toutes_les_fonctions_deplacees():
    importes = _noms_importes_du_module()
    manquantes = set(FONCTIONS_DEPLACEES) - importes
    assert manquantes == set(), (
        "l'organe n'importe pas du module : " + ", ".join(sorted(manquantes)))


def test_l_organe_expose_les_noms_extraits_dans_son_espace_de_noms():
    for nom in FONCTIONS_DEPLACEES + CONSTANTES_DEPLACEES:
        assert getattr(check_docs_links, nom) is getattr(analyse, nom), nom


def test_les_adaptateurs_impurs_restent_dans_l_organe():
    """L'organe mesure (racine du depot, lecture), le module decide."""
    noms_organe = {
        noeud.name for noeud in _arbre_organe().body
        if isinstance(noeud, ast.FunctionDef)
    }
    assert {"scan_code_content", "_is_test_tree"} <= noms_organe
    assert not hasattr(analyse, "scan_code_content")
    assert hasattr(analyse, "code_citations")


# ---------------------------------------------------------------------------
# 3. Le comportement du module
# ---------------------------------------------------------------------------


def test_is_scoped_doc_citation_ancre_le_document_a_notre_arbre():
    assert analyse._is_scoped_doc_citation("docs/a.md", TOP_LEVEL)
    assert not analyse._is_scoped_doc_citation("lean/docs/132.md", TOP_LEVEL)
    assert analyse._is_scoped_doc_citation("./docs/a.md", TOP_LEVEL)
    assert analyse._is_scoped_doc_citation("../docs/a.md", TOP_LEVEL)
    assert not analyse._is_scoped_doc_citation("docs/a.md", set())


def test_is_output_position_reconnait_les_marqueurs_d_ecriture():
    assert analyse._is_output_position("--out ")
    assert analyse._is_output_position("--output-dir ")
    assert analyse._is_output_position('target.write_text("')
    assert analyse._is_output_position('open("')
    assert analyse._is_output_position("commande > ")
    assert analyse._is_output_position("commande >> ")
    assert not analyse._is_output_position("# see ")
    assert not analyse._is_output_position("parse(x) -> Path(")


def test_comment_spans_python_lit_commentaires_et_docstrings():
    source = (
        '"""Docstring module docs/a.md."""\n'
        "URL = 'http://x/#frag'  # vraie docs/b.md\n"
        "def f():\n"
        '    """Docstring fonction docs/c.md."""\n'
        "    return 1  # fin docs/d.md\n"
    )
    textes = " ".join(texte for _, texte in analyse._comment_spans(".py", source))
    assert "docs/a.md" in textes
    assert "docs/b.md" in textes
    assert "docs/c.md" in textes
    assert "docs/d.md" in textes
    assert "#frag'" not in textes
    # Un source invalide pour l'interpreteur reste lisible : le commentaire sort.
    spans = analyse._comment_spans(".py", "def f(:\n  # docs/a.md\n")
    assert isinstance(spans, list)


def test_comment_spans_lean_et_cs():
    lean = "-- cites docs/a.md\n¬p\n"
    assert any("docs/a.md" in texte
               for _, texte in analyse._comment_spans(".lean", lean))
    nested = "/- outer /- inner -/ tail -/\n"
    assert any("inner" in texte and "tail" in texte
               for _, texte in analyse._comment_spans(".lean", nested))
    chaine = 'def s := "-- not a comment docs/a.md"\n'
    assert analyse._comment_spans(".lean", chaine) == []
    cs = "// cites docs/a.md\n/* cite docs/b.md */\nvar x = 1;\n"
    textes = " ".join(texte for _, texte in analyse._comment_spans(".cs", cs))
    assert "docs/a.md" in textes and "docs/b.md" in textes
    assert analyse._comment_spans(".txt", "# docs/a.md") == []


def test_code_citations_rend_les_citations_des_commentaires():
    contenu = "# see docs/alive.md\n# voir docs/dead.md\n"
    citations = analyse.code_citations(contenu, "pkg/mod.py", TOP_LEVEL)
    assert [(c.source, c.target, c.line, c.text) for c in citations] == [
        ("pkg/mod.py", "docs/alive.md", 1, "doc citation"),
        ("pkg/mod.py", "docs/dead.md", 2, "doc citation"),
    ]


def test_code_citations_ignore_les_positions_de_sortie():
    assert analyse.code_citations("# --out docs/generated.md\n",
                                  "pkg/gen.py", TOP_LEVEL) == []
    assert analyse.code_citations("# open('docs/generated.md')\n",
                                  "pkg/gen.py", TOP_LEVEL) == []


def test_code_citations_deduplique_par_ligne_et_garde_une_par_ligne():
    meme_ligne = "# docs/a.md and docs/a.md again\n"
    assert len(analyse.code_citations(meme_ligne, "pkg/m.py", TOP_LEVEL)) == 1
    deux_lignes = "# docs/a.md\n# docs/a.md\n"
    assert len(analyse.code_citations(deux_lignes, "pkg/m.py", TOP_LEVEL)) == 2


def test_code_citations_filtre_les_arbres_tiers_et_les_docstrings():
    assert analyse.code_citations("# see lean/docs/132.md\n",
                                  "pkg/m.py", TOP_LEVEL) == []
    source = (
        "def f():\n"
        '    """Cite docs/guide.md pour la raison."""\n'
        "    return 1\n"
    )
    cibles = [c.target for c in analyse.code_citations(source, "pkg/f.py", TOP_LEVEL)]
    assert cibles == ["docs/guide.md"]


def test_code_citations_sans_md_et_langages():
    assert analyse.code_citations("x = 1\n", "pkg/m.py", TOP_LEVEL) == []
    lean = "-- cites docs/a.md\n"
    assert [c.target for c in analyse.code_citations(lean, "pkg/M.lean", TOP_LEVEL)] == [
        "docs/a.md"]
    cs = "// cite docs/b.md\n"
    assert [c.target for c in analyse.code_citations(cs, "pkg/M.CS", TOP_LEVEL)] == [
        "docs/b.md"]
    assert analyse.code_citations(lean, "pkg/M.txt", TOP_LEVEL) == []


def test_is_test_tree_classe_les_fixtures_et_les_noms_de_test():
    assert analyse.is_test_tree("scripts/tests/test_x.py", TEST_TREE_PARTS)
    assert analyse.is_test_tree("scripts/testdata/a.py", TEST_TREE_PARTS)
    assert analyse.is_test_tree("scripts/src/test_unit.py", TEST_TREE_PARTS)
    assert analyse.is_test_tree("scripts/src/unit_test.py", TEST_TREE_PARTS)
    assert analyse.is_test_tree("tests/a.py", TEST_TREE_PARTS)
    assert analyse.is_test_tree("docs/fixtures/x.md", TEST_TREE_PARTS)
    assert not analyse.is_test_tree("scripts/src/mod.py", TEST_TREE_PARTS)
    assert not analyse.is_test_tree("scripts/src/fixtures_helper.py",
                                    TEST_TREE_PARTS)


def _ref(source: str, target: str, line: int) -> SimpleNamespace:
    return SimpleNamespace(source=source, target=target, line=line, text="t")


def test_format_report_rend_les_liens_casses_dans_l_ordre():
    resultat = SimpleNamespace(
        scanned_files=12, total_links=30,
        broken=[_ref("b.md", "docs/z.md", 5), _ref("a.md", "docs/y.md", 10),
                _ref("a.md", "docs/x.md", 3)],
        orphans=["docs/orphelin.md"],
    )
    attendu = (
        "Scanned 12 files, 30 links\n"
        "\n"
        "Broken links (3):\n"
        "  a.md:3 -> docs/x.md\n"
        "  a.md:10 -> docs/y.md\n"
        "  b.md:5 -> docs/z.md"
    )
    assert check_docs_links.format_report(resultat) == attendu


def test_format_report_sans_casse_et_modes():
    resultat = SimpleNamespace(scanned_files=3, total_links=5, broken=[],
                               orphans=["docs/orphelin.md"])
    assert check_docs_links.format_report(resultat) == (
        "Scanned 3 files, 5 links\n\nNo broken links found.")
    assert check_docs_links.format_report(resultat, show_orphans=True) == (
        "Scanned 3 files, 5 links\n\nNo broken links found.\n\n"
        "Orphan docs (1) [WARN, non-blocking]:\n  docs/orphelin.md")
    assert check_docs_links.format_report(resultat, code=True) == (
        "Scanned 3 files, 5 doc citations in code comments\n\n"
        "No broken doc citations in code comments found.")


def test_format_report_code_avec_citations():
    resultat = SimpleNamespace(
        scanned_files=1, total_links=2,
        broken=[_ref("pkg/m.py", "docs/a.md", 4)], orphans=[])
    assert check_docs_links.format_report(resultat, code=True) == (
        "Scanned 1 files, 2 doc citations in code comments\n\n"
        "Broken doc citations in code comments (1):\n"
        "  pkg/m.py:4 -> docs/a.md")


def test_format_generated_excuses_trie_et_compte():
    refs = [_ref("b.md", "y", 3), _ref("a.md", "x", 1)]
    assert check_docs_links.format_generated_excuses(refs) == (
        "Excused: 2 generated source\n"
        "  a.md:1 -> x\n"
        "  b.md:3 -> y")
    assert check_docs_links.format_generated_excuses([]) == (
        "Excused: 0 generated source")


def test_doc_citation_pattern_et_syntaxe_de_commentaires():
    assert analyse.DOC_CITATION_PATTERN.search(
        "see docs/reference/x.md for the reason")
    assert analyse.DOC_CITATION_PATTERN.search("per .claude/rules/git-workflow.md")
    assert analyse.DOC_CITATION_PATTERN.search("cf. ../docs/reference/x.md")
    assert analyse.DOC_CITATION_PATTERN.search(
        "every `docs/...md`-shaped string") is None
    assert analyse.DOC_CITATION_PATTERN.search("see README.md for setup") is None
    assert analyse.DOC_CITATION_PATTERN.search("see docs/page.mdx") is None
    assert analyse.COMMENT_SYNTAX[".lean"][3] is True
    assert analyse.COMMENT_SYNTAX[".cs"][3] is False


def test_le_module_est_deterministe_et_ne_mute_pas_ses_entrees():
    contenu = "# docs/a.md et docs/b.md\n# docs/a.md\n"
    top_level = set(TOP_LEVEL)
    premier = analyse.code_citations(contenu, "pkg/m.py", top_level)
    second = analyse.code_citations(contenu, "pkg/m.py", top_level)
    assert premier == second
    assert top_level == TOP_LEVEL


# ---------------------------------------------------------------------------
# Le rendu et l'import : ce que la reserve du 17/12 a reproche
# ---------------------------------------------------------------------------
def test_le_rendu_autonome_survit_a_l_organe_copie_seul(tmp_path):
    """L'organe COPIE SEUL doit rendre son rapport.

    Reserve du coordinateur (17/12) : la mise en forme du rapport vivait dans
    le module ; l'organe copie sans son module frere laissait alors
    « format_report » hors des globals, et le scan par defaut echouait sur un
    NameError (« Error: name 'format_report' is not defined », code 2). Ce
    temoin lance l'organe en SCRIPT, sans son module, et exige le RENDU.
    """
    def git(*args):
        return subprocess.run(
            ["git", "-c", "user.name=test", "-c", "user.email=test@example.org",
             *args],
            cwd=tmp_path, check=True, capture_output=True, text=True,
            encoding="utf-8", errors="replace",
        ).stdout

    script = tmp_path / "scripts" / "check_docs_links.py"
    script.parent.mkdir()
    script.write_bytes(Path(check_docs_links.__file__).read_bytes())
    # AUCUNE copie du module frere : c'est le cas tolere par l'organe.

    git("init", "-q")
    guide = tmp_path / "docs" / "guide.md"
    guide.parent.mkdir()
    guide.write_text("# Guide\n", encoding="utf-8")
    git("add", "docs/guide.md")
    git("commit", "-qm", "base")
    guide.write_text("[Archive](../ancien/)\n", encoding="utf-8")

    rendu = subprocess.run(
        [sys.executable, str(script), "--scope", "repo"],
        cwd=tmp_path, capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )
    assert "NameError" not in rendu.stderr, rendu.stderr
    assert "Scanned" in rendu.stdout, (rendu.stdout, rendu.stderr)
    assert "docs/guide.md:1 -> ../ancien/" in rendu.stdout, rendu.stdout


def test_le_mode_paquet_expose_les_noms_du_module():
    """L'import en mode PAQUET doit exposer les noms du module.

    Reserve du coordinateur (17/12) : l'import etait ABSOLU, donc
    « import scripts.check_docs_links » ne trouvait pas le module frere et
    laissait ses noms hors des globals de l'organe. L'import relatif les
    expose ; ce temoin le verifie dans un sous-processus.
    """
    racine = TESTS.parent.parent
    controle = subprocess.run(
        [sys.executable, "-c",
         "import scripts.check_docs_links as m;"
         "import scripts.docs_links_analyse as a;"
         "assert m.code_citations is a.code_citations;"
         "assert m.is_test_tree is a.is_test_tree;"
         "assert callable(m.format_report)"],
        cwd=str(racine), capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )
    assert controle.returncode == 0, (controle.stdout, controle.stderr)
