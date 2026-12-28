"""Tests du module pur de detection des theoremes en double (#26364, tranche T7).

`scripts/lean/theorem_duplicates_detect.py` est la COUCHE DE DETECTION de
l'organe `scripts/lean/lean_theorem_duplicates.py` : elle recoit des textes
et des structures DEJA lues et rend des structures. Ce module ne parle a
PERSONNE — ni disque, ni reseau, ni horloge, ni journal, ni code de sortie ;
un test le verifie sur son ARBRE SYNTAXTIQUE, avec son temoin negatif.

Les tests ci-dessous pinnent le contrat du module (extraction des
declarations, tokens, contenance, frequences, selection des paires,
attribution de lac, derive d'arbre, mise en forme) et le CONTRAT avec
l'organe, qui doit exposer les memes objets sans les redefinir.
"""

from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
LEAN_DIR = REPO_ROOT / "scripts" / "lean"
sys.path.insert(0, str(LEAN_DIR))

import theorem_duplicates_detect as detect  # noqa: E402

MODULE_PATH = LEAN_DIR / "theorem_duplicates_detect.py"
ORGAN_PATH = LEAN_DIR / "lean_theorem_duplicates.py"

# Les noms extraits que l'organe doit continuer d'exposer.
NOMS_DEPLACES = (
    "render_section",
    "find_duplicates",
    "render_page",
    "parse_file",
    "_pair_record",
    "_is_transparent",
    "_doc_blocks",
    "name_frequency",
    "raw_name_tokens",
    "doc_words",
    "containment",
    "drift_between",
    "jaccard",
    "owner",
    "document_frequency",
    "_deaccent",
    "stmt_tokens",
    "doc_tokens",
    "_words",
)


def _charger_organe():
    """Charge l'organe par son chemin (le script vit hors du paquet)."""
    spec = importlib.util.spec_from_file_location("lean_theorem_duplicates", ORGAN_PATH)
    module = importlib.util.module_from_spec(spec)
    sys.modules["lean_theorem_duplicates"] = module
    spec.loader.exec_module(module)
    return module


organ = _charger_organe()


# --------------------------------------------------------------------------
# Echantillons Lean realistes
# --------------------------------------------------------------------------
SOURCE_ARROW = '''/- En-tete de fichier ignore. -/
namespace SocialChoice

/-- Arrow's impossibility theorem: no social welfare function satisfies
both unanimity and independence of irrelevant alternatives. -/
@[simp]
theorem arrow (F : SWF) : (unanimous F ∧ iia F) → False := by
  intro h
  exact arrow_proof h

end SocialChoice
'''

SOURCE_AUTRE_LAC = '''namespace GameDefs

/-- Another statement of Arrow's impossibility theorem for social welfare. -/
theorem arrow_impossibility (F : SWF) : ¬ (unanimous F ∧ iia F) := by
  exact arrow F

end GameDefs
'''


def _decl(path: str, lake: str, name: str, doc: str = "", stmt: str = "x = x",
          line: int = 1):
    """Fabrique une Declaration complete comme le ferait `parse_file`."""
    d = detect.Declaration(
        path=path,
        lake=lake,
        name=name,
        kind="theorem",
        line=line,
        statement=stmt,
        doc=doc,
    )
    d.name_tokens = detect.raw_name_tokens(d.name)
    d.doc_tokens = detect.doc_tokens(d.doc)
    d.doc_words = detect.doc_words(d.doc)
    d.stmt_tokens = detect.stmt_tokens(d.statement)
    d.signature = frozenset(t for t in d.name_tokens if t in d.doc_words)
    return d


# --------------------------------------------------------------------------
# Tokens et mesures de proximite
# --------------------------------------------------------------------------
def test_deaccent_et_mots():
    assert detect._deaccent("Théorème d'Arrow") == "Theoreme d'Arrow"
    assert detect._words("Théorème d'Arrow, 42") == ["theoreme", "d", "arrow"]
    assert detect._words("") == []


def test_tokens_de_nom_retirent_le_namespace_et_decoupent_le_camel_case():
    assert detect.raw_name_tokens("Arrow.arrow") == frozenset({"arrow"})
    assert detect.raw_name_tokens("arrow_impossibility") == frozenset(
        {"arrow", "impossibility"}
    )
    assert detect.raw_name_tokens("Redraws.wf") == frozenset({"wf"})
    assert detect.raw_name_tokens("camelCaseWord") == frozenset(
        {"camel", "case", "word"}
    )


def test_doc_tokens_filtre_longueur_et_mots_vides():
    doc = "La fleche de Theil est une fleche"
    assert detect.doc_tokens(doc) == frozenset({"fleche", "theil"})
    assert detect.doc_words(doc) == frozenset(
        {"la", "fleche", "de", "theil", "est", "une"}
    )


def test_stmt_tokens_garde_les_identifiants_et_ecarte_les_mots_vides():
    assert detect.stmt_tokens("unanimous F ∧ iia F") == frozenset(
        {"unanimous", "iia"}
    )


def test_jaccard_et_contenance():
    a = detect.raw_name_tokens("arrow")
    b = detect.raw_name_tokens("arrow_impossibility")
    assert detect.jaccard(a, b) == 0.5
    assert detect.containment(a, b) == 1.0
    assert detect.jaccard(a, frozenset()) == 0.0
    assert detect.containment(frozenset(), b) == 0.0


# --------------------------------------------------------------------------
# Lecture d'un fichier Lean (texte deja lu, aucune E/S)
# --------------------------------------------------------------------------
def test_parse_file_attache_la_docstring_derriere_un_attribut():
    decls = detect.parse_file("Arrow.lean", SOURCE_ARROW, "lake_a")
    assert [d.name for d in decls] == ["arrow"]
    decl = decls[0]
    assert decl.path == "Arrow.lean"
    assert decl.lake == "lake_a"
    assert decl.line == 7
    assert "Arrow's impossibility theorem" in decl.doc
    assert decl.statement.startswith("(F : SWF) :")
    assert ":=" not in decl.statement
    assert decl.name_tokens == frozenset({"arrow"})
    assert "arrow" in decl.signature


def test_parse_file_enonce_multiligne_s_arrete_au_premier_retour_a_la_ligne():
    source = (
        "theorem foo (n : Nat)\n"
        "    : n = n := by\n"
        "  rfl\n"
    )
    decls = detect.parse_file("a.lean", source, "lake_a")
    assert len(decls) == 1
    assert "n = n" in decls[0].statement
    assert "rfl" not in decls[0].statement


def test_parse_file_n_attache_pas_une_docstring_a_travers_une_definition():
    source = (
        "/-- Doc de foo. -/\n"
        "def foo : Nat := 1\n"
        "theorem bar : True := by trivial\n"
    )
    decls = detect.parse_file("a.lean", source, "lake_a")
    assert [d.name for d in decls] == ["bar"]
    assert decls[0].doc == ""


def test_parse_file_attache_la_docstring_derriere_une_ligne_transparente():
    source = (
        "/-- Doc de foo. -/\n"
        "-- un commentaire\n"
        "\n"
        "@[simp]\n"
        "noncomputable\n"
        "theorem foo : True := by trivial\n"
    )
    decls = detect.parse_file("a.lean", source, "lake_a")
    assert len(decls) == 1
    assert "Doc de foo" in decls[0].doc


def test_parse_file_respecte_les_kinds_et_le_namespace():
    source = (
        "namespace N\n"
        "@[simp]\n"
        "private theorem A.t : True := by trivial\n"
        "lemma lem : True := by trivial\n"
    )
    decls = detect.parse_file("a.lean", source, "lake_a")
    assert [(d.kind, d.name) for d in decls] == [
        ("theorem", "A.t"),
        ("lemma", "lem"),
    ]


def test_doc_blocks_rendent_la_ligne_de_fin_et_le_texte():
    lines = ["x", "/-- un doc", "sur deux lignes -/", "y"]
    blocs = detect._doc_blocks(lines)
    assert len(blocs) == 1
    fin, texte = blocs[0]
    assert fin == 2
    assert "un doc" in texte and "-/" not in texte


def test_is_transparent_est_stricte():
    for ligne in ("", "   ", "-- commentaire", "set_option maxHeartbeats 0",
                  "@[simp]", "noncomputable", "partial"):
        assert detect._is_transparent(ligne), repr(ligne)
    for ligne in ("def x := 1", "theorem foo : True := by trivial",
                  "@[reducible] def scaleW := 1", "amalgamates : forall x"):
        assert not detect._is_transparent(ligne), repr(ligne)


# --------------------------------------------------------------------------
# Frequences, paires, attribution et derive
# --------------------------------------------------------------------------
def test_frequences_de_docstring_et_de_nom():
    decls = [
        _decl("a.lean", "la", "arrow", doc="widget arrow"),
        _decl("b.lean", "lb", "arrow_impossibility", doc="widget arrow"),
        _decl("c.lean", "lc", "widget", doc="widget"),
    ]
    df = detect.document_frequency(decls)
    ndf = detect.name_frequency(decls)
    assert df["widget"] == 3
    assert df["arrow"] == 2
    assert ndf["arrow"] == 2
    assert ndf["impossibility"] == 1
    assert ndf["widget"] == 1


def test_find_duplicates_trouve_la_paire_arrow_entre_deux_lacs():
    decls = detect.parse_file("a/Arrow.lean", SOURCE_ARROW, "lake_a")
    decls += detect.parse_file("b/Social.lean", SOURCE_AUTRE_LAC, "lake_b")
    pairs = detect.find_duplicates(
        decls, detect.DEFAULT_DF_MAX, detect.DEFAULT_CONTAINMENT
    )
    assert len(pairs) == 1
    p = pairs[0]
    assert {p["name"], p["other_name"]} == {"arrow", "arrow_impossibility"}
    assert p["strength"] == "forte"
    assert p["shared_terms"] == ["arrow"]
    assert p["rare_terms"] == ["arrow"]
    assert p["name_containment"] == 1.0
    assert p["a"]["lake"] != p["b"]["lake"]
    assert set(p) >= {
        "score", "name", "other_name", "a", "b", "name_containment",
        "doc_sim", "stmt_sim", "shared_terms", "rare_terms", "strength",
    }


def test_find_duplicates_exclut_une_paire_interne_a_un_meme_lac():
    decls = [
        _decl("a.lean", "lake_a", "arrow", doc="arrow impossibility theorem"),
        _decl("b.lean", "lake_a", "arrow_impossibility",
              doc="arrow impossibility theorem"),
    ]
    assert detect.find_duplicates(decls) == []


def test_find_duplicates_distribue_forte_et_faible_en_tete():
    forte = [
        _decl("a.lean", "la", "arrow", doc="arrow impossibility theorem"),
        _decl("b.lean", "lb", "arrow_impossibility",
              doc="arrow impossibility theorem"),
    ]
    faible = [
        _decl("c.lean", "lc", "frobenius", doc="frobenius"),
        _decl("d.lean", "ld", "frobenius_theorem",
              doc="frobenius alpha bravo charlie delta echo foxtrot golf hotel"),
    ]
    pairs = detect.find_duplicates(faible + forte)
    assert [p["strength"] for p in pairs] == ["forte", "faible"]
    assert pairs[0]["doc_sim"] >= detect.DEFAULT_DOC_SIM
    assert pairs[1]["doc_sim"] < detect.DEFAULT_DOC_SIM


def test_find_duplicates_ecarte_un_terme_porte_par_plus_de_df_max_declarations():
    decls = []
    for i in range(9):
        nom = "widget" if i == 0 else "widget_%s" % chr(ord("a") + i)
        decls.append(_decl("%s.lean" % nom, "lake_%d" % i, nom, doc="widget"))
    assert detect.find_duplicates(decls, df_max=8) == []
    assert detect.find_duplicates(decls, df_max=9)


def test_find_duplicates_respecte_le_seuil_de_contenance():
    decls = [
        _decl("a.lean", "la", "sigma_alpha", doc="sigma theorem"),
        _decl("b.lean", "lb", "sigma_beta_gamma_delta_epsilon",
              doc="sigma theorem"),
    ]
    assert detect.find_duplicates(decls) == []
    assert detect.find_duplicates(decls, min_containment=0.4)


def test_pair_record_porte_les_coordonnees_des_deux_declarations():
    a = _decl("a.lean", "la", "arrow", doc="arrow theorem", line=3)
    b = _decl("b.lean", "lb", "arrow_impossibility",
              doc="arrow theorem", line=7)
    rec = detect._pair_record(a, b)
    assert rec["a"] == {"path": "a.lean", "line": 3, "lake": "la",
                        "kind": "theorem"}
    assert rec["b"]["line"] == 7
    assert rec["shared_terms"] == ["arrow"]
    assert 0.0 <= rec["score"] <= 1.0


def test_declaration_short_et_champs_par_defaut():
    d = detect.Declaration(path="a.lean", lake="l", name="n", kind="theorem",
                           line=12)
    assert d.short == "a.lean:12"
    assert d.statement == "" and d.doc == ""
    assert d.name_tokens == frozenset()


def test_owner_retient_le_lac_le_plus_long_qui_contient():
    dirs = sorted(["a", "a/b", "a/b/c"], key=len, reverse=True)
    assert detect.owner("a/b/c/X.lean", dirs) == "a/b/c"
    assert detect.owner("a/b/Y.lean", dirs) == "a/b"
    assert detect.owner("ab/X.lean", dirs) == "(hors lac)"
    assert detect.owner("x.lean", dirs) == "(hors lac)"


def test_drift_between_est_un_ensemble_trie():
    mesures = ["a.lean", "fantome/G.lean", "b.lean"]
    amont = ["a.lean", "b.lean", "neuf_sur_main.lean"]
    assert detect.drift_between(mesures, amont) == ["fantome/G.lean"]
    assert detect.drift_between(mesures, mesures) == []
    assert detect.drift_between(["b.lean", "a.lean", "a.lean"], []) == [
        "a.lean", "b.lean"
    ]


# --------------------------------------------------------------------------
# Mise en forme (pure : rien n'est ecrit)
# --------------------------------------------------------------------------
def test_render_section_distingue_fortes_et_faibles_et_n_ecrit_rien():
    decls = detect.parse_file("a/Arrow.lean", SOURCE_ARROW, "lake_a")
    decls += detect.parse_file("b/Social.lean", SOURCE_AUTRE_LAC, "lake_b")
    pairs = detect.find_duplicates(decls)
    lignes = detect.render_section(
        pairs, detect.DEFAULT_DF_MAX, detect.DEFAULT_CONTAINMENT
    )
    assert lignes[0] == "## Theoremes en double entre lacs"
    texte = "\n".join(lignes)
    assert "### Paires fortes" in texte
    assert "`arrow`" in texte
    assert "Aucune paire faible." in texte
    vide = "\n".join(detect.render_section([], 8, 0.8))
    assert "Aucune paire forte." in vide
    assert "Aucune paire faible." in vide


def test_render_page_nomme_le_script_et_reste_independante_des_lignes():
    page = detect.render_page([], detect.DEFAULT_DF_MAX,
                              detect.DEFAULT_CONTAINMENT)
    entete = page.splitlines()[2]
    assert "scripts/lean/lean_theorem_duplicates.py" in entete
    assert "## Theoremes en double entre lacs" in page
    assert "## Methode" in page
    assert ".lean:" not in page
    autre = detect.render_page([], 8, 0.8, script_name="outil.py")
    assert "scripts/lean/outil.py" in autre.splitlines()[2]


def test_le_module_est_deterministe_et_sans_etat():
    decls = detect.parse_file("Arrow.lean", SOURCE_ARROW, "lake_a")
    premier = detect.parse_file("Arrow.lean", SOURCE_ARROW, "lake_a")
    assert [(d.name, d.doc, d.statement) for d in decls] == [
        (d.name, d.doc, d.statement) for d in premier
    ]
    p1 = detect.find_duplicates(decls)
    p2 = detect.find_duplicates(decls)
    assert p1 == p2


# --------------------------------------------------------------------------
# La PURETE du module (verifiee sur son ARBRE SYNTAXTIQUE)
# --------------------------------------------------------------------------
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "time", "socket", "urllib", "requests",
    "pathlib", "shutil", "logging", "io", "tempfile", "threading",
    "concurrent", "importlib", "pickle", "http", "ftplib",
}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "quit", "eval", "exec", "compile",
    "breakpoint", "__import__", "system", "run", "Popen", "sleep",
    "read_text", "write_text", "read_bytes", "write_bytes",
    "resolve", "exists", "is_file", "is_dir", "mkdir", "unlink", "rmdir",
    "rename", "replace", "iterdir", "rglob", "glob", "stat",
    "now", "today", "utcnow", "monotonic", "perf_counter", "time",
    "getLogger", "urlopen", "request", "evaluate", "send", "apply",
}


def _violations(source: str) -> list[str]:
    """Les fautes de purete d'un code source, lues sur son AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine in MODULES_INTERDITS:
                    fautes.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine in MODULES_INTERDITS:
                fautes.append(f"import {noeud.module}")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                fautes.append(f"appel {nom}()")
        elif isinstance(noeud, ast.Attribute):
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append(f"acces {noeud.value.id}.{noeud.attr}")
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            if not (
                isinstance(noeud.value, ast.Constant)
                and isinstance(noeud.value.value, str)
            ):
                fautes.append(f"effet au niveau module (ligne {noeud.lineno})")
        elif not isinstance(
            noeud,
            (ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign,
             ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef),
        ):
            fautes.append(f"noeud inattendu au niveau module (ligne {noeud.lineno})")
    return fautes


def test_le_module_ne_parle_a_personne():
    fautes = _violations(MODULE_PATH.read_text(encoding="utf-8"))
    assert not fautes, "le module n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_n_importe_jamais_l_organe():
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "lean_theorem_duplicates" not in alias.name, alias.name
        if isinstance(noeud, ast.ImportFrom):
            assert "lean_theorem_duplicates" not in (noeud.module or "")


def test_le_detecteur_de_purete_mord():
    source = (
        "import subprocess\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "print('au niveau module')\n"
    )
    fautes = _violations(source)
    assert "import subprocess" in fautes
    assert "appel open()" in fautes
    assert "acces subprocess.run" in fautes
    assert "effet au niveau module (ligne 7)" in fautes


# --------------------------------------------------------------------------
# Le CONTRAT avec l'organe
# --------------------------------------------------------------------------
def test_l_organe_expose_les_noms_et_les_memes_objets():
    for nom in NOMS_DEPLACES:
        assert hasattr(organ, nom), nom
        assert getattr(organ, nom) is getattr(detect, nom), nom
    assert organ.Declaration is detect.Declaration
    assert organ.DEFAULT_DF_MAX == detect.DEFAULT_DF_MAX
    assert organ.DEFAULT_CONTAINMENT == detect.DEFAULT_CONTAINMENT
    assert organ.DEFAULT_DOC_SIM == detect.DEFAULT_DOC_SIM
    assert organ.STOPWORDS is detect.STOPWORDS
    assert organ.DECL_RE is detect.DECL_RE


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    arbre = ast.parse(ORGAN_PATH.read_text(encoding="utf-8"))
    definies = {
        noeud.name for noeud in ast.walk(arbre)
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
    }
    for nom in NOMS_DEPLACES:
        assert nom not in definies, (
            "%s est encore defini dans l'organe : c'est une copie inline, "
            "elle se deriverait du module" % nom
        )


def test_l_organe_ne_redefinit_plus_la_classe_declaration():
    arbre = ast.parse(ORGAN_PATH.read_text(encoding="utf-8"))
    classes = {noeud.name for noeud in ast.walk(arbre)
               if isinstance(noeud, ast.ClassDef)}
    assert "Declaration" not in classes
