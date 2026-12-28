#!/usr/bin/env python3
"""Tests du module pur d'analyse de la fidélité des jetons i18n (#26364, T7).

`scripts/lean/i18n_token_fidelity_analyse.py` est la COUCHE D'ANALYSE de
l'organe `scripts/lean/check_i18n_token_fidelity.py` : elle reçoit des textes
ou des structures déjà lus et rend des structures. Ce module ne parle à
personne — ni disque, ni réseau, ni horloge, ni journal, ni code de sortie ;
un test le vérifie sur son ARBRE SYNTAXTIQUE, avec son témoin négatif.

Les tests ci-dessous pinnent le contrat du module (découpage des
commentaires, extraction des jetons, prédicats de fidélité, appariement par
ancre, exemptions de métadonnées, mise en forme du rapport) et le CONTRAT
avec l'organe, qui doit continuer d'exposer les noms déplacés sans les
redéfinir.
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
LEAN_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts" / "lean"))
sys.stdout.reconfigure(encoding="utf-8", errors="replace")

import check_i18n_token_fidelity as organe  # noqa: E402
import i18n_token_fidelity_analyse as analyse  # noqa: E402

MODULE_PATH = LEAN_DIR / "i18n_token_fidelity_analyse.py"
ORGANE_PATH = LEAN_DIR / "check_i18n_token_fidelity.py"

# Les noms que la tranche a extraits de l'organe vers le module.
NOMS_DEPLACES = (
    "scan_comments",
    "pair_comments",
    "format_report",
    "compare_bodies",
    "number_is_carried_elsewhere",
    "number_parts",
    "_skip_string",
    "is_mirror_metadata_header",
    "_skip_char",
    "designation_exemptions",
    "date_groups",
    "_best_shift",
    "is_technical",
    "code_spans",
    "_file_stem",
    "span_severity",
    "technical_identifiers",
    "is_i18n_convention_block",
    "declares_sibling_mirror",
    "span_is_decl_ref",
    "declaration_names",
    "drops_fr_token",
    "prose_only",
    "collapse_en",
)


# --------------------------------------------------------------------------
# Contrôle de pureté sur l'arbre syntaxique
# --------------------------------------------------------------------------
IMPORTS_AUTORISES = {"__future__", "re", "collections"}
NOMS_AUTORISES_COLLECTIONS = {"Counter"}
APPELS_INTERDITS = {
    "open", "print", "input", "eval", "exec", "compile", "__import__",
    "breakpoint", "exit", "quit",
}
MODULES_INTERDITS = {
    "os", "sys", "time", "datetime", "pathlib", "subprocess", "logging",
    "socket", "random", "io", "tempfile", "shutil", "urllib", "http",
}


def _violations_purete(source: str) -> list[str]:
    """Rend la liste des indices d'impureté trouvés dans un source Python.

    Le module doit être PUR : aucun import hors `re`/collections, aucun
    appel d'entrée-sortie, aucun accès à l'horloge, au réseau ou au système.
    """
    tree = ast.parse(source)
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in IMPORTS_AUTORISES:
                    violations.append("import interdit : %s" % alias.name)
        elif isinstance(node, ast.ImportFrom):
            racine = (node.module or "").split(".")[0]
            if racine not in IMPORTS_AUTORISES:
                violations.append("import interdit : %s" % (node.module or "."))
            if racine == "collections":
                for alias in node.names:
                    if alias.name not in NOMS_AUTORISES_COLLECTIONS:
                        violations.append(
                            "import collections interdit : %s" % alias.name)
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in APPELS_INTERDITS:
                violations.append("appel interdit : %s" % fn.id)
            if isinstance(fn, ast.Attribute) and isinstance(fn.value, ast.Name):
                if fn.value.id in MODULES_INTERDITS:
                    violations.append(
                        "accès interdit : %s.%s" % (fn.value.id, fn.attr))
        elif isinstance(node, ast.Name) and node.id in MODULES_INTERDITS:
            violations.append("nom de module interdit : %s" % node.id)
        elif isinstance(node, (ast.AsyncFunctionDef, ast.Await)):
            violations.append("asynchronisme interdit")
        elif isinstance(node, ast.Global):
            violations.append("état global mutable")
    return sorted(set(violations))


def test_le_module_est_pur_sur_son_arbre_syntaxique():
    source = MODULE_PATH.read_text(encoding="utf-8")
    assert _violations_purete(source) == []


def test_le_controle_de_purete_detecte_un_module_impur():
    # Témoin négatif : le contrôle doit rougir sur un source impur, sinon il
    # ne prouve rien.
    impur = (
        "import os\n"
        "import sys\n"
        "def f():\n"
        "    print(os.environ)\n"
        "    return open('x').read()\n"
        "def g():\n"
        "    return sys.exit(1)\n"
    )
    violations = _violations_purete(impur)
    assert any("import interdit : os" in v for v in violations)
    assert any("appel interdit : print" in v for v in violations)
    assert any("appel interdit : open" in v for v in violations)


def test_le_module_n_importe_jamais_l_organe():
    tree = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name != "check_i18n_token_fidelity"
        elif isinstance(node, ast.ImportFrom):
            assert node.module != "check_i18n_token_fidelity"
        elif isinstance(node, ast.Name):
            assert node.id != "check_i18n_token_fidelity"


# --------------------------------------------------------------------------
# Contrat avec l'organe : les noms déplacés restent exposés, pas redéfinis
# --------------------------------------------------------------------------
def test_l_organe_expose_les_noms_deplaces_depuis_le_module():
    for nom in NOMS_DEPLACES:
        assert hasattr(organe, nom), "nom manquant dans l'organe : " + nom
        assert getattr(organe, nom) is getattr(analyse, nom), (
            "l'organe n'expose pas l'objet du module : " + nom)


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    tree = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    definis = {
        node.name for node in tree.body
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef,
                             ast.ClassDef))
    }
    redefinis = [nom for nom in NOMS_DEPLACES if nom in definis]
    assert redefinis == [], "l'organe redéfinit : %s" % redefinis
    assert "_CodeCounter" not in definis


def test_l_organe_importe_le_module_d_analyse():
    tree = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    modules = {
        node.module for node in tree.body
        if isinstance(node, ast.ImportFrom) and node.module
    }
    assert "i18n_token_fidelity_analyse" in modules


# --------------------------------------------------------------------------
# Découpage des commentaires
# --------------------------------------------------------------------------
def test_scan_comments_trouve_ligne_bloc_et_doc():
    src = (
        "/-! doc -/\n"
        "def a := 1 -- ligne\n"
        "/- bloc\nsur deux lignes -/\n"
    )
    kinds = [c[1] for c in analyse.scan_comments(src)]
    assert kinds == ["doc", "line", "block"]


def test_scan_comments_ignore_le_contenu_des_chaines():
    src = 'def s := "un -- deux"\ndef t := 2 -- vrai commentaire\n'
    bodies = [c[2].strip() for c in analyse.scan_comments(src)]
    assert bodies == ["vrai commentaire"]


def test_scan_comments_ignore_le_literal_de_caractere_et_le_prime():
    src = "def x := 'a' -- apres caractere\ndef y' := 1 -- apres prime\n"
    bodies = [c[2].strip() for c in analyse.scan_comments(src)]
    assert bodies == ["apres caractere", "apres prime"]


def test_scan_comments_ancre_insensible_a_l_indentation():
    plat = analyse.scan_comments("def a := 1\n-- c\n")
    replie = analyse.scan_comments("def a :=\n    1\n-- c\n")
    assert plat[0][3] == replie[0][3]


def test_scan_comments_imbrication_de_bloc():
    src = "/- outer /- inner -/ still outer -/\n"
    bodies = [c[2] for c in analyse.scan_comments(src)]
    assert len(bodies) == 1
    assert "inner" in bodies[0] and "still outer" in bodies[0]


def test_scan_comments_bloc_non_ferme_leve_une_erreur():
    try:
        analyse.scan_comments("/- jamais ferme\n")
    except ValueError as exc:
        assert "unterminated" in str(exc)
    else:
        raise AssertionError("un bloc non ferme doit lever ValueError")


def test_skip_string_et_skip_char():
    assert analyse._skip_string('"ab\\"cd" reste', 0, 1) == (8, 1)
    assert analyse._skip_char("'a' x", 0) == (3, 0)
    assert analyse._skip_char("foo'", 3) is None


def test_skip_char_gere_l_echappement():
    assert analyse._skip_char("'\\n'", 0) == (4, 0)


# --------------------------------------------------------------------------
# Extraction des jetons
# --------------------------------------------------------------------------
def test_prose_only_retire_les_blocs_entre_balises():
    body = "avant\n```\ncode\n```\napres"
    assert "code" not in analyse.prose_only(body)
    assert "avant" in analyse.prose_only(body)
    assert "apres" in analyse.prose_only(body)


def test_code_spans_normalise_et_ignore_les_blocs_entre_balises():
    body = (
        "voir `(20*100 - 25*100)\n    = -6000` et `arcPartition`\n"
        "```\ntheorem x : True := trivial\n```\n"
    )
    assert analyse.code_spans(body) == ["(20*100 - 25*100) = -6000",
                                        "arcPartition"]


def test_number_parts_date_decimal_et_ratio():
    assert sorted(analyse.number_parts("le 2026-10-27 et 1.5")) == sorted(
        ["2026", "10", "27", "1.5"])
    assert sorted(analyse.number_parts("le 27/10/2026")) == sorted(
        ["2026", "10", "27"])
    assert analyse.number_parts("pi 1,5") == ["1.5"]
    assert sorted(analyse.number_parts("la trame 0/1")) == ["0", "1"]
    assert sorted(analyse.number_parts("lignes 65-979")) == ["65", "979"]
    assert analyse.number_parts("valeur `(20*100)`") == []


def test_date_groups_exige_une_date_complete():
    groupes = analyse.date_groups(
        "le 2026-10-27, le 27/10/2026, et 2026 seul")
    assert ["2026", "10", "27"] in groupes
    assert ["27", "10", "2026"] in groupes
    assert ["2026"] not in groupes


def test_is_technical_et_collapse_en():
    assert analyse.is_technical("arcPartition")
    assert analyse.is_technical("augCone_dual_iff")
    assert analyse.is_technical("JSON")
    assert not analyse.is_technical("Lean")
    assert not analyse.is_technical("FR")
    assert analyse.collapse_en("Knots_en") == "Knots"
    assert analyse.collapse_en("Knots") == "Knots"


def test_file_stem_ne_retient_que_les_fichiers_connus():
    assert analyse._file_stem("Knots/Conway_en.lean") == "Conway"
    assert analyse._file_stem("arcPartition") is None
    assert analyse._file_stem("x.unknown") is None


def test_declaration_names_avec_modificateurs_et_noms_pointes():
    src = (
        "@[simp] private noncomputable def Foo.bar_baz : Nat := 0\n"
        "theorem qux : True := by trivial\n"
    )
    assert analyse.declaration_names(src) == {"bar_baz", "qux"}


def test_technical_identifiers_dans_le_prose():
    ids = analyse.technical_identifiers(
        "le champ arcPartition et `code` et `ident_ignore`")
    assert "arcPartition" in ids
    assert "ident_ignore" not in ids


def test_number_is_carried_elsewhere_mots_et_dates():
    assert analyse.number_is_carried_elsewhere("1", "the 0/one/several")
    assert analyse.number_is_carried_elsewhere("0", "un nim-sum nul")
    assert analyse.number_is_carried_elsewhere("2", "deux aretes")
    assert not analyse.number_is_carried_elsewhere("1", "un arete")
    assert analyse.number_is_carried_elsewhere("7", "April 7, 2026")
    assert analyse.number_is_carried_elsewhere("04", "April 7, 2026",
                                               "le 2026-04-07")
    assert not analyse.number_is_carried_elsewhere("04", "plain text")


# --------------------------------------------------------------------------
# Prédicats de fidélité et exemptions
# --------------------------------------------------------------------------
def test_designation_exemptions():
    drop_fr, drop_en = analyse.designation_exemptions(
        "voir `Knots/Conway.lean`", "see `Conway_en.lean`")
    assert drop_fr == {"Knots/Conway.lean"}
    assert drop_en == {"Conway_en.lean"}
    assert analyse.designation_exemptions("rien", "nothing") == (set(), set())


def test_span_is_decl_ref_et_span_severity():
    decls = {"arcPartition"}
    assert analyse.span_is_decl_ref("arcPartition x", decls)
    assert not analyse.span_is_decl_ref("x", decls)
    assert analyse.span_severity("arcPartition", decls) == "HARD"
    assert analyse.span_severity("autre", decls) == "ADVISORY"
    assert analyse.span_severity("arcPartition", decls,
                                 is_module=True) == "ADVISORY"


def test_compare_bodies_declaration_perdue_est_hard():
    findings = analyse.compare_bodies(
        "le lemme `arcPartition` fait le lien",
        "the lemma makes the link", {"arcPartition"})
    hard = [f for f in findings if f["severity"] == "HARD"]
    assert [f["token"] for f in hard] == ["arcPartition"]


def test_compare_bodies_span_generique_est_advisory():
    findings = analyse.compare_bodies(
        "voir `-- ...` pour la syntaxe", "see the syntax", set())
    assert findings
    assert all(f["severity"] == "ADVISORY" for f in findings)


def test_compare_bodies_nombre_perdu_et_nombre_en_mots():
    perdu = analyse.compare_bodies(
        "l'ensemble compte 22 aretes", "the set has edges", set())
    assert [f["token"] for f in perdu if f["severity"] == "HARD"] == ["22"]
    porte = analyse.compare_bodies(
        "la trame 0/1/plusieurs", "the 0/one/several frame", set())
    assert not [f for f in porte if f["severity"] == "HARD"]


def test_compare_bodies_docstring_de_module_est_advisory():
    findings = analyse.compare_bodies(
        "le pont vers `relA1_iff_generated`",
        "the bridge: `termA2` and `relA1_iff_generated`",
        {"termA2", "relA1_iff_generated"}, is_module=True)
    assert findings
    assert all(f["severity"] == "ADVISORY" for f in findings)


def test_compare_bodies_decimal_n_est_pas_son_miroir():
    findings = analyse.compare_bodies("pi=1.5", "pi=5.1", set())
    hard = [f["token"] for f in findings if f["severity"] == "HARD"]
    assert "1.5" in hard and "5.1" in hard


def test_compare_bodies_bloc_entre_balises_ne_blinde_pas():
    findings = analyse.compare_bodies(
        "```\ntheorem bar : True := trivial\n```\nle compte est 22",
        "```\ntheorem bar : True := trivial\n```\nthe set has edges",
        set())
    assert [f["token"] for f in findings
            if f["severity"] == "HARD"] == ["22"]


def test_drops_fr_token():
    assert analyse.drops_fr_token([
        {"severity": "HARD", "side": "FR", "token": "x"}])
    assert not analyse.drops_fr_token([
        {"severity": "ADVISORY", "side": "FR", "token": "x"},
        {"severity": "HARD", "side": "EN", "token": "y"}])
    assert not analyse.drops_fr_token([])


def test_is_mirror_metadata_header_et_declares_sibling():
    assert analyse.is_mirror_metadata_header(
        "le lemme `arcPartition`",
        "English mirror of `Foo.lean` (EPIC #4980)")
    assert not analyse.is_mirror_metadata_header(
        "ce fichier est le miroir de `Foo.lean`",
        "English mirror of `Foo.lean`")
    assert not analyse.is_mirror_metadata_header(
        "le lemme", "Lean Examples (EN sibling)")
    assert analyse.declares_sibling_mirror(
        "resume", "EN sibling of `Sensitivity/VectorSpace.lean`")
    assert not analyse.declares_sibling_mirror(
        "EN sibling of `X.lean`", "EN sibling of `X.lean`")


def test_is_i18n_convention_block_position_et_citation():
    assert analyse.is_i18n_convention_block(
        "### i18n -- convention #4980 ratifiee 2026-07-04")
    assert analyse.is_i18n_convention_block(
        "Convention i18n : fichier EN sibling")
    assert analyse.is_i18n_convention_block(
        "corps byte-identique (convention i18n EPIC #4980).")
    assert not analyse.is_i18n_convention_block(
        "Aucun sorry. Ce fichier suit la convention i18n du depot.")
    assert not analyse.is_i18n_convention_block("le lemme `arc`")


# --------------------------------------------------------------------------
# Appariement par ancre
# --------------------------------------------------------------------------
def test_best_shift_alignement_constant():
    assert analyse._best_shift({0, 10, 20}, {2, 12, 22}) == 2
    assert analyse._best_shift({0, 10, 20}, {0, 10, 20}) == 0


def test_pair_comments_appariement_exact_reparation_et_orphelins():
    fr = [(1, "line", "fr0", 0), (2, "line", "fr5", 5),
          (3, "line", "fr10", 10), (4, "line", "fr50", 50)]
    en = [(1, "line", "en0", 0), (2, "line", "en5", 5),
          (3, "line", "en10", 10)]
    paires, orph_fr, orph_en, repares = analyse.pair_comments(fr, en, 0)
    assert len(paires) == 3
    assert repares == 0
    assert [c[2] for c in orph_fr] == ["fr50"]
    assert orph_en == []
    # Décalage constant : l'appariement exact absorbe le shift.
    paires2, orph2, _, _ = analyse.pair_comments(fr, en, -1)
    assert len(paires2) == 3


def test_pair_comments_reparation_dans_la_tolerance():
    fr = [(1, "line", "fr", 10)]
    en = [(1, "line", "en", 12)]
    paires, orph_fr, orph_en, repares = analyse.pair_comments(fr, en, 0)
    assert len(paires) == 1 and repares == 1
    assert orph_fr == [] and orph_en == []
    # Hors tolérance : reste orphelin.
    en_loin = [(1, "line", "en", 20)]
    paires3, orph_fr3, orph_en3, repares3 = analyse.pair_comments(
        fr, en_loin, 0)
    assert paires3 == [] and repares3 == 0
    assert len(orph_fr3) == 1 and len(orph_en3) == 1


# --------------------------------------------------------------------------
# Mise en forme du rapport
# --------------------------------------------------------------------------
def _rapport(en="Foo_en.lean", findings=None, pairs=None, unpaired=None,
             compared=1, excluded=0, repaired=0, mismatch=None):
    return {
        "en": en,
        "fr_comments": 1,
        "en_comments": 1,
        "anchor_shift": 0,
        "pairs_repaired": repaired,
        "pairs_compared": compared,
        "pairs_excluded": excluded,
        "pairs": pairs if pairs is not None else [],
        "unpaired": unpaired if unpaired is not None else [],
        "findings": findings if findings is not None else [],
        "count_mismatch": mismatch,
    }


def test_format_report_resume_et_compteurs():
    rep = _rapport(findings=[
        {"severity": "HARD", "kind": "number", "side": "FR", "token": "22"}])
    sortie = analyse.format_report([rep])
    assert "TOKEN-FIDELITY  Foo_en.lean" in sortie
    assert "totals: 1 hard, 0 advisory" in sortie
    assert "SUMMARY  1 file(s) | 1 comment pair(s) compared" in sortie
    assert "1 hard | 0 advisory" in sortie


def test_format_report_ignore_un_fichier_propre():
    propre = _rapport(compared=2)
    sortie = analyse.format_report([propre])
    assert "TOKEN-FIDELITY" not in sortie
    assert "SUMMARY  1 file(s) | 2 comment pair(s) compared" in sortie


def test_format_report_signale_qu_aucune_paire_n_est_alignee():
    rep = _rapport(compared=0, excluded=1)
    sortie = analyse.format_report([rep])
    assert "NOTHING COMPARED" in sortie


def test_format_report_plafonne_les_findings_par_fichier():
    paires = [
        {"index": i, "fr_line": i, "en_line": i, "fr_kind": "line",
         "en_kind": "line", "excluded": False,
         "findings": [{"severity": "ADVISORY", "kind": "number",
                       "side": "FR", "token": str(i)}]}
        for i in range(1, 5)
    ]
    rep = _rapport(pairs=paires, findings=[
        f for p in paires for f in p["findings"]])
    sortie = analyse.format_report([rep], max_per_file=2)
    assert sortie.count("pair ") == 2
    assert "totals: 0 hard, 4 advisory" in sortie


def test_format_report_compte_le_mismatch_et_les_orphelins():
    rep = _rapport(
        unpaired=[{"severity": "ADVISORY", "kind": "unpaired-comment",
                   "side": "EN", "line": 4, "anchor": 1, "body": "note"}],
        mismatch={"severity": "ADVISORY", "kind": "comment-count",
                  "fr": 2, "en": 1})
    sortie = analyse.format_report([rep])
    assert "ADVISORY comment-count: FR 2 comments / EN 1 comments" in sortie
    assert "unpaired-comment en" in sortie
    assert "totals: 0 hard, 1 advisory" in sortie
    assert "0 hard | 2 advisory" in sortie


if __name__ == "__main__":
    failures = 0
    for name, fn in sorted(globals().items()):
        if not name.startswith("test_") or not callable(fn):
            continue
        try:
            fn()
            print("ok   %s" % name)
        except AssertionError as exc:
            failures += 1
            print("FAIL %s : %s" % (name, exc))
    raise SystemExit(1 if failures else 0)
