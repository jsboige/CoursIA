"""Tests du module pur de correction des accents canoniques (#26364, tranche T7).

`scripts/notebook_tools/accents_canonical_cure.py` est la COUCHE DE CORRECTION
de l'organe `scripts/notebook_tools/prose/restore_accents_canonical.py` : elle recoit
du texte ou des structures deja lues et rend des structures. Le module ne parle
a PERSONNE -- ni disque, ni reseau, ni horloge, ni journal, ni code de sortie ;
un test le verifie sur son ARBRE SYNTAXTIQUE, avec son temoin negatif.

Les series suivantes pinnent le contrat du module : les masques (cibles de
liens, code inline, URLs nues, identifiants, titres, gloses, citations), la
preuve de contexte francais, la cure d'une ligne et d'une source nbformat, puis
le CONTRAT avec l'organe -- les noms extraits restent accessibles et l'organe
ne les redefinit pas.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = Path(__file__).resolve().parents[3]
MODULE_PATH = TOOLS_DIR / "accents_canonical_cure.py"
ORGANE_PATH = TOOLS_DIR / "prose" / "restore_accents_canonical.py"

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import accents_canonical_cure as acc  # noqa: E402
from prose import restore_accents_canonical as rac  # noqa: E402


# ---------------------------------------------------------------------------
# 0. Les noms extraits (mesures du brief)
# ---------------------------------------------------------------------------
FONCTIONS_DEPLACEES = (
    "_cure_line",
    "_cure_source",
    "_frontmatter_and_fence_mask",
    "_cure_markdown_line",
    "_mask_en_colliding",
    "_in_name_run",
    "_fence_mask",
    "_fr_context_cell",
    "_preserve_case",
    "_is_name_span",
    "_build_context_re",
    "_fr_context_line",
    "_deaccent",
    "_is_english_quote",
    "_fr_markers",
)


# ---------------------------------------------------------------------------
# 1. La PURETE du module, sur son ARBRE SYNTAXIQUE
# ---------------------------------------------------------------------------
#: Les SEULS imports que le module a le droit de faire. `detect_accent_stripping`
#: est la source unique de la PAIRE (`ACCENT_PAIRS`, regex de detection) : le
#: module n'en lit que ces constantes, comme l'organe le faisait deja.
IMPORTS_AUTORISES = {
    "__future__", "re", "unicodedata", "detect_accent_stripping",
}

#: Les racines d'import qui introduiraient un effet de bord.
RACINES_INTERDITES = {
    "os", "sys", "time", "datetime", "subprocess", "socket", "urllib",
    "requests", "shutil", "pathlib", "logging", "random", "importlib",
    "http", "tempfile", "pickle", "sqlite3", "glob",
}

#: Les appels interdits, NOMS COMPLETS : `print(...)`, `open(...)`...
#: `re.compile` (un motif) n'est pas `compile` (un effet).
APPELS_INTERDITS = {
    "open", "print", "exit", "quit", "eval", "exec", "compile", "input",
    "__import__", "system", "popen", "urlopen", "sleep", "now", "utcnow",
    "today", "remove", "rmdir", "getLogger", "breakpoint",
}

#: Les METHODES interdites : le DERNIER composant suffit (`Path.read_text`).
METHODES_INTERDITES = {
    "read_text", "read_bytes", "write_text", "write_bytes", "mkdir",
    "unlink", "touch", "rmdir",
}


def _source_module() -> str:
    """Le SOURCE du module, lu sur le disque."""
    return MODULE_PATH.read_text(encoding="utf-8")


def _violations(source: str) -> list[str]:
    """Les fautes de PURETE d'un source de module (liste vide si pur).

    La lecture se fait sur l'ARBRE SYNTAXIQUE, pas sur le texte : la docstring
    du module parle de fichier, de reseau et d'horloge pour dire ce que le
    module ne fait PAS, et une recherche par motif confondrait la
    documentation avec un effet reel.
    """
    arbre = ast.parse(source)
    fautes: list[str] = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine not in IMPORTS_AUTORISES:
                    fautes.append("import " + alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine not in IMPORTS_AUTORISES:
                fautes.append("from " + str(noeud.module))
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            racine = nom.split(".")[0]
            if racine in RACINES_INTERDITES:
                fautes.append("appel " + nom)
            elif nom in APPELS_INTERDITS:
                fautes.append("appel " + nom)
            elif (racine not in IMPORTS_AUTORISES
                  and nom.split(".")[-1] in METHODES_INTERDITES):
                fautes.append("methode " + nom)
    # Aucun effet de bord AU NIVEAU MODULE : le corps ne porte que des
    # definitions, des imports, des affectations et sa docstring.
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            if not (isinstance(noeud.value, ast.Constant)
                    and isinstance(noeud.value.value, str)):
                fautes.append("effet au niveau module (ligne %d)" % noeud.lineno)
        elif not isinstance(noeud, (ast.Import, ast.ImportFrom, ast.Assign,
                                    ast.AnnAssign, ast.FunctionDef,
                                    ast.AsyncFunctionDef, ast.ClassDef)):
            fautes.append("noeud inattendu au niveau module (ligne %d)"
                          % noeud.lineno)
    return fautes


def test_le_module_ne_viole_pas_la_purete():
    """Le module de correction ne fait AUCUN effet : ni lecture, ni ecriture,
    ni reseau, ni horloge, ni journal, ni code de sortie."""
    fautes = _violations(_source_module())
    assert fautes == [], "le module n'est pas pur : " + ", ".join(fautes)


def test_le_module_n_importe_jamais_l_organe():
    """La fleche est a sens unique : l'organe importe le module, jamais
    l'inverse -- ce serait une boucle."""
    arbre = ast.parse(_source_module())
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] != "restore_accents_canonical", (
                    "le module importe l'organe : " + alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine != "restore_accents_canonical", (
                "le module importe l'organe : " + str(noeud.module))


def test_le_module_ne_rend_aucun_code_de_sortie():
    """Un module propose, il ne fait pas autorite : aucun appel a sys.exit ni
    a lever SystemExit dans le source."""
    arbre = ast.parse(_source_module())
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in {"sys.exit", "exit", "quit"}, (
                "le module rend un code de sortie : " + nom)
        if isinstance(noeud, ast.Raise):
            assert not (isinstance(noeud.exc, ast.Name)
                        and noeud.exc.id == "SystemExit"), (
                "le module leve SystemExit")


def test_le_detecteur_de_purete_mord():
    """TEMOIN NEGATIF : le detecteur doit voir une faute quand il y en a une.

    Sans ce temoin, le test de purete ne distingue pas « une seule
    occurrence » d'un « detecteur aveugle ».
    """
    source = (
        "import subprocess\n"
        "import pathlib\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    print('bonjour')\n"
        "    subprocess.run([])\n"
        "    return pathlib.Path('y').read_text()\n"
        "print('au niveau module')\n"
    )
    fautes = _violations(source)
    assert "import subprocess" in fautes, fautes
    assert "import pathlib" in fautes, fautes
    assert "appel open" in fautes, fautes
    assert "appel print" in fautes, fautes
    assert "appel subprocess.run" in fautes, fautes
    assert any("read_text" in faute for faute in fautes), fautes
    assert any(f.startswith("effet au niveau module") for f in fautes), fautes


# ---------------------------------------------------------------------------
# 2. Le CONTRAT avec l'organe
# ---------------------------------------------------------------------------
def test_l_organe_expose_les_noms_extraits():
    """L'organe re-expose ses noms : comportement observable inchange."""
    for nom in FONCTIONS_DEPLACEES:
        assert hasattr(rac, nom), "l'organe n'expose plus " + nom
        assert getattr(rac, nom) is getattr(acc, nom), (
            nom + " n'est plus la fonction du module pur")


def test_l_organe_expose_les_tables_du_module():
    """Les tables restent accessibles sur l'organe (tests existants et
    appelants historiques) et ne sont qu'UNE copie, celle du module."""
    assert rac.ACCENT_PAIRS is acc.ACCENT_PAIRS
    assert rac.CONTEXTUAL_PAIRS is acc.CONTEXTUAL_PAIRS
    assert rac._CURE_RE is acc._CURE_RE


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    """Si l'organe redefinit une fonction deplacee, les deux copies peuvent
    diverger en silence : le test doit echouer."""
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    definies = {
        noeud.name for noeud in arbre.body
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
    }
    redefinies = sorted(definies & set(FONCTIONS_DEPLACEES))
    assert redefinies == [], (
        "l'organe redefinit des fonctions deplacees dans le module pur : "
        + ", ".join(redefinies))


def test_le_module_ne_redefinit_pas_les_fonctions_restantes():
    """Contre-temoin du contrat : les fonctions qui restent dans l'organe
    (lecture/ecriture, CLI) ne vivent PAS dans le module."""
    for nom in ("cure_markdown", "cure_notebook", "main"):
        assert not hasattr(acc, nom), "le module pur porte " + nom


# ---------------------------------------------------------------------------
# 3. _cure_line : la cure d'une ligne de prose
# ---------------------------------------------------------------------------
class TestCureLine:
    def test_accentue_la_prose(self):
        cured, n = acc._cure_line("Le parametre est important.", False)
        assert cured == "Le paramètre est important."
        assert n == 1

    def test_preserve_la_casse(self):
        cured, _ = acc._cure_line("Parametre general", False)
        assert cured == "Paramètre general"

    def test_cible_de_lien_intacte(self):
        line = "Voir [le modele de selection](Infer-09-Model-Selection-CSharp.ipynb)."
        cured, _ = acc._cure_line(line, False)
        assert "](Infer-09-Model-Selection-CSharp.ipynb)" in cured
        assert "sélection.ipynb" not in cured
        assert "modèle" in cured

    def test_libelle_qui_nomme_le_fichier_intact(self):
        line = "[PyMC-09-Model-Selection-Python](PyMC-09-Model-Selection-Python.ipynb)"
        cured, n = acc._cure_line(line, False)
        assert cured == line
        assert n == 0

    def test_breadcrumb_nom_de_fichier_intact(self):
        line = ("Voir [Precedent : QC-Py-05-Universe-Selection <<]"
                "(./QC-Py-05-Universe-Selection.ipynb).")
        cured, n = acc._cure_line(line, False)
        assert cured == line
        assert n == 0

    def test_span_de_code_inline_intact(self):
        line = "Le span `parametre` et https://x.org/parametre puis parametre."
        cured, n = acc._cure_line(line, False)
        assert "`parametre`" in cured
        assert "https://x.org/parametre" in cured
        assert cured.endswith("puis paramètre.")
        assert n == 1

    def test_citation_anglaise_non_curee(self):
        cured, n = acc._cure_line("> The element defined by de Finetti", True)
        assert cured == "> The element defined by de Finetti"
        assert n == 0

    def test_citation_francaise_curee(self):
        cured, n = acc._cure_line("> Le parametre de la methode", False)
        assert cured == "> Le paramètre de la méthode"
        assert n == 2

    def test_guillemets_anglais_masques(self):
        line = "Un modele \"Portfolio Selection\" de reference."
        cured, n = acc._cure_line(line, False)
        assert "\"Portfolio Selection\"" in cured
        assert "modèle" in cured
        assert n == 1

    def test_forme_en_collision_sans_preuve_fr(self):
        line = "The strategies of execution and role"
        cured, n = acc._cure_line(line, False)
        assert cured == line
        assert n == 0

    def test_forme_en_collision_avec_preuve_fr(self):
        line = "Les strategies d execution du modele"
        cured, n = acc._cure_line(line, True)
        assert "stratégies" in cured
        assert "exécution" in cured
        assert "modèle" in cured
        assert n == 3

    def test_forme_contextuelle_exige_le_contexte(self):
        line = "- Representation : PDDL 2.1+"
        cured_sans, n_sans = acc._cure_line(line, False)
        cured_avec, n_avec = acc._cure_line(line, True)
        assert cured_sans == line and n_sans == 0
        assert cured_avec == "- Représentation : PDDL 2.1+" and n_avec == 1

    def test_identifiant_pointe_ou_souligne_masque(self):
        line = "Resolution.Daily et nouvelles_donnees du modele"
        cured, n = acc._cure_line(line, True)
        assert "Resolution.Daily" in cured
        assert "nouvelles_donnees" in cured
        assert cured.endswith("du modèle")
        assert n == 1

    def test_titre_italique_masque(self):
        line = ("Le titre *The Evaluation and Optimization of Trading "
                "Strategies* est cite.")
        cured, n = acc._cure_line(line, False)
        assert "Evaluation" in cured
        assert "Optimization" in cured
        assert n == 0

    def test_glose_de_traduction_ne_masque_que_le_terme(self):
        cured, n = acc._cure_line("crypto (Crypto) et le modele", True)
        assert "crypto (Crypto)" in cured
        assert "modèle" in cured
        assert n == 1

    def test_terme_protege_all_different(self):
        cured, n = acc._cure_line("La contrainte all-different du modele", True)
        assert "all-different" in cured
        assert cured.endswith("du modèle")
        assert n == 1

    def test_tete_de_titre_termine_par_deux_points(self):
        line = "### Piège classique : Resolution mismatch"
        cured, n = acc._cure_line(line, True)
        assert cured == line
        assert n == 0


# ---------------------------------------------------------------------------
# 4. _cure_source : str et list nbformat
# ---------------------------------------------------------------------------
class TestCureSource:
    def test_source_str_reste_str(self):
        out, n = acc._cure_source("Le parametre est pret.")
        assert isinstance(out, str)
        assert out == "Le paramètre est pret."
        assert n == 1

    def test_source_liste_preserve_les_chunks(self):
        source = ["Le parametre ", "est pret", "\n"]
        out, n = acc._cure_source(source)
        assert isinstance(out, list)
        assert out == ["Le paramètre ", "est pret", "\n"]
        assert n == 1
        assert source[0] == "Le parametre "

    def test_une_ligne_de_fence_n_est_jamais_curee(self):
        source = "Le parametre\n```\nLe parametre = 1\n```\nLe parametre"
        out, n = acc._cure_source(source)
        lignes = out.split("\n")
        assert lignes[2] == "Le parametre = 1"
        assert lignes[0] == "Le paramètre"
        assert lignes[4] == "Le paramètre"
        assert n == 2

    def test_source_inchangee_rend_zero(self):
        source = ["rien a curer", "\n"]
        out, n = acc._cure_source(source)
        assert out == source
        assert n == 0


# ---------------------------------------------------------------------------
# 5. Les masques de l'adaptateur markdown
# ---------------------------------------------------------------------------
class TestMasquesMarkdown:
    def test_fence_mask_delimiteurs_inclus(self):
        lines = ["```python", "print(\"---\")", "```", "texte"]
        assert acc._fence_mask(lines) == [True, True, True, False]

    def test_frontmatter_yaml_protege_la_prose_ne_l_est_pas(self):
        lines = ["---", "layout: cover",
                 'title: "Intelligence Artificielle"', "---", "", "- puce", "Texte."]
        assert acc._frontmatter_and_fence_mask(lines) == [
            False, True, True, False, False, False, False]

    def test_slide_de_puces_n_est_pas_un_frontmatter(self):
        lines = ["---", "- un", "- deux", "---"]
        assert acc._frontmatter_and_fence_mask(lines) == [False] * 4

    def test_separateur_dans_une_fence_n_est_pas_un_separateur(self):
        lines = ["~~~", "---", "~~~"]
        assert acc._frontmatter_and_fence_mask(lines) == [True, True, True]

    def test_cure_markdown_line_masque_code_inline_et_attribut_html(self):
        line = 'Le parametre est dans src="parametres.png".'
        cured, n = acc._cure_markdown_line(line)
        assert cured == 'Le paramètre est dans src="parametres.png".'
        assert n == 1


# ---------------------------------------------------------------------------
# 6. La preuve de contexte francais et les aides pures
# ---------------------------------------------------------------------------
class TestContexteEtAides:
    def test_fr_context_line_un_seul_marqueur_suffit(self):
        assert acc._fr_context_line("le modele") is True
        assert acc._fr_context_line("the modele") is False

    def test_fr_context_cell_exige_deux_marqueurs_distincts(self):
        assert acc._fr_context_cell("Le modele de la methode") is True
        assert acc._fr_context_cell("Le modele le") is False

    def test_fr_markers_rend_les_marqueurs_distincts(self):
        assert acc._fr_markers("le modele de la methode") == {"le", "de", "la"}

    def test_is_english_quote(self):
        assert acc._is_english_quote("The element") is True
        assert acc._is_english_quote("Un probleme de methode") is False

    def test_is_name_span_deux_capitalises_sans_mot_outil_fr(self):
        assert acc._is_name_span("*Portfolio Selection*") is True
        assert acc._is_name_span("*Boucle temporelle*") is False

    def test_deaccent(self):
        assert acc._deaccent("Sélection") == "Selection"

    def test_preserve_case(self):
        assert acc._preserve_case("Parametre", "paramètre") == "Paramètre"
        assert acc._preserve_case("PARAMETRE", "paramètre") == "PARAMÈTRE"
        assert acc._preserve_case("parametre", "paramètre") == "paramètre"

    def test_in_name_run(self):
        assert acc._in_name_run(
            "Markowitz, H. (1952). Portfolio Selection", 32, "Selection") is True
        assert acc._in_name_run("Le Modele General", 3, "Modele") is False

    def test_build_context_re_frontieres_et_ordre(self):
        motif = acc._build_context_re({"etat": "état", "etats": "états"})
        assert motif.pattern == r"\b(?:etats|etat)\b"
        assert motif.search("les ETATS") is not None
        assert motif.search("etatique") is None

    def test_mask_en_colliding_masque_et_rend_les_spans(self):
        spans: list[str] = []
        out = acc._mask_en_colliding("The selection of role", spans, False)
        assert out == "The \x00MS0\x00 of \x00MS1\x00"
        assert spans == ["selection", "role"]

    def test_mask_en_colliding_ne_touche_pas_avec_preuve_fr(self):
        spans: list[str] = []
        line = "The strategies of execution"
        assert acc._mask_en_colliding(line, spans, True) == line
        assert spans == []
