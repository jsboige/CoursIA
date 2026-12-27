"""Tests de la couche d'ANALYSE d'AIMA (scripts/research/aima_mapping_analyse.py, #26364 T7).

L'organe scripts/research/aima_mapping.py mesure (PDF, CSV, fichiers) et
re-expose les noms extraits ; le module neuf porte la DECISION pure :
identifier une entree de table des matieres, apparier les sections et les
chapitres des deux editions, construire la couverture du parcours.

Ce que ces tests prouvent :
  * le module ne parle a PERSONNE : controle sur l'arbre syntaxique, pas sur
    le texte (une docstring peut citer un nom sans l'appeler) ;
  * la decision est JUSTE : identite, renommage declare, regroupement,
    reformulation floue, absence declaree, vote de chapitres, couverture ;
  * la surface de l'organe ne change pas : chaque nom deplace y reste expose
    et pointe sur l'objet du module ; l'organe ne redefinit aucune fonction
    ni aucune classe deplacee ;
  * les enveloppes impures de l'organe (extract_3e, parse_4e_toc) confient
    leur coeur pur au module.

Run: python -m pytest scripts/tests/test_aima_mapping_analyse.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "research"))

import aima_mapping as organe  # noqa: E402
import aima_mapping_analyse as analyse  # noqa: E402

MODULE_PATH = REPO_ROOT / "scripts" / "research" / "aima_mapping_analyse.py"
ORGANE_PATH = REPO_ROOT / "scripts" / "research" / "aima_mapping.py"

#: Les 23 fonctions et classes effectivement sorties de l'organe.
NOMS_DEPLACES = (
    "match_sections", "match_chapters", "build_coverage", "_title_score",
    "_title_on_page", "_sentence_end", "_appariement_flou_possible", "_rows_of",
    "_extract_marker", "Entry", "_match_forms", "_hors_livre_in", "Step",
    "Phase", "_notebooks_in", "_norm", "_jonction_in", "_chapter_of", "_tokens",
)
#: Les constantes qui les accompagnent et restent exposees par l'organe.
CONSTANTES_DEPLACEES = (
    "RE_CHAPTER", "RE_PART", "RE_APPENDIX_SECTION", "RE_APPENDIX",
    "RE_FRONT", "RE_BACKMATTER", "RE_INDEX_ENTRY", "RE_LINK",
    "FRONT_MATTER", "STOPWORDS", "BEYOND_MARKERS", "JONCTION_MARKERS",
    "TOC_FIELDS", "ABREVIATIONS", "TITRES_GENERIQUES",
    "RENOMMAGES_DECLARES", "CORRESPONDANCE_CHAPITRES_DECLAREE",
)


# --- 1. le module est PUR : controle sur l'arbre syntaxique -----------------
IMPORTS_AUTORISES = {"__future__", "dataclasses", "difflib", "re"}
APPELS_INTERDITS = {
    "open", "print", "eval", "exec", "input", "__import__",
    "exit", "quit", "system", "popen", "run", "sleep",
    "read_text", "write_text", "read_bytes", "write_bytes", "mkdir",
    "unlink", "exists", "is_file", "is_dir", "glob", "rglob",
    "now", "utcnow", "strftime", "debug", "info", "warning", "error",
}


def _arbre(path: Path) -> ast.Module:
    return ast.parse(path.read_text(encoding="utf-8"))


def test_le_module_n_importe_rien_qui_parle_au_monde_exterieur():
    for node in ast.walk(_arbre(MODULE_PATH)):
        if isinstance(node, ast.Import):
            for alias in node.names:
                racine = alias.name.split(".")[0]
                assert racine in IMPORTS_AUTORISES, f"import interdit : {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            racine = (node.module or "").split(".")[0]
            assert racine in IMPORTS_AUTORISES, f"import interdit : {node.module}"


def test_le_module_n_appelle_aucune_entree_sortie_ni_effet_de_bord():
    vus: list[str] = []
    for node in ast.walk(_arbre(MODULE_PATH)):
        if isinstance(node, ast.Call):
            fn = node.func
            nom = fn.id if isinstance(fn, ast.Name) else (
                fn.attr if isinstance(fn, ast.Attribute) else None)
            if nom in APPELS_INTERDITS:
                vus.append(nom)
            # re.compile construit un motif : c'est une valeur, pas une
            # compilation de code ni une entree-sortie.
            if isinstance(fn, ast.Name) and fn.id == "compile":
                vus.append("compile")
        elif isinstance(node, ast.Name) and node.id == "SystemExit":
            vus.append("SystemExit")
    assert not vus, f"appels impurs dans le module : {sorted(set(vus))}"


def test_le_module_n_a_pas_de_bloc_d_execution_ni_de_garde_main():
    arbre = _arbre(MODULE_PATH)
    for node in arbre.body:
        if isinstance(node, ast.If):
            test = ast.dump(node.test)
            assert "__name__" not in test, "le module ne porte pas de garde __main__"


# --- 2. la surface de l'organe ne change pas --------------------------------
def test_l_organe_re_expose_les_noms_du_module():
    for nom in NOMS_DEPLACES + CONSTANTES_DEPLACEES:
        assert hasattr(organe, nom), f"l'organe n'expose plus {nom}"
        assert getattr(organe, nom) is getattr(analyse, nom), (
            f"{nom} de l'organe n'est pas l'objet du module")


def test_l_organe_ne_redefinit_aucune_fonction_ni_classe_deplacee():
    definis = set()
    for node in _arbre(ORGANE_PATH).body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            definis.add(node.name)
    redefinis = definis & set(NOMS_DEPLACES)
    assert not redefinis, (
        f"l'organe redefinit des noms deplaces : {sorted(redefinis)}")


def test_l_organe_garde_les_fonctions_impures_du_pdf_et_la_lecture():
    for nom in ("extract_3e", "parse_4e_toc", "verify_3e", "anchor_4e",
                "verify_4e", "_find_part_in_printed_toc", "_read_toc",
                "_require_pymupdf", "_write_csv", "parse_walk",
                "parse_competences", "cmd_toc", "cmd_map", "cmd_check", "main"):
        assert hasattr(organe, nom), f"l'organe doit garder {nom}"


# --- 3. les primitives de normalisation et d'appariement --------------------
def test_norm_plie_ligatures_guillemets_tirets_et_espaces():
    assert analyse._norm("ﬁche — l’exemple\u00a0?") == "fiche - l'exemple ?"
    assert analyse._norm("A\x00  B\n\tC") == "a b c"


def test_tokens_ecarte_les_mots_courts_et_les_stopwords():
    assert analyse._tokens("The State of the Art and its Applications") == [
        "state", "art", "its", "applications"]


def test_title_on_page_reconnait_titre_exact_espaces_et_jetons():
    page = "Chapter 3\nSearch Algorithms\nSolving problems by searching"
    assert analyse._title_on_page(page, "Search Algorithms")
    assert analyse._title_on_page(page, "SearchAlgorithms")
    assert analyse._title_on_page(page, "Algorithms Search")
    assert analyse._title_on_page("3.1 Agents and environments", "Agents and environments")
    assert not analyse._title_on_page("Chapter 4\nKnowledge", "Search Algorithms")


def test_title_score_et_appariement_flou():
    assert analyse._title_score("Search Algorithms", "Search Algorithms") == 1.0
    assert analyse._title_score("Search Algorithms", "") == 0.0
    score = analyse._title_score("Local Search Algorithms and Optimization Problems",
                                 "Local Search and Optimization Problems")
    assert score >= 0.75
    assert analyse._appariement_flou_possible(
        "Local Search Algorithms and Optimization Problems",
        "Local Search and Optimization Problems")
    assert not analyse._appariement_flou_possible("Applications", "Applications")
    assert not analyse._appariement_flou_possible("Learning Agents", "Learning")


def test_rows_of_rend_les_colonnes_attendues_et_les_notes():
    entries = [
        analyse.Entry(kind="chapter", number="2", title="Intelligent Agents",
                      pdf_page="33", verified=True, notes=["note A", "note B"]),
        analyse.Entry(kind="section", number="2.1", title="Agents", verified=False),
    ]
    rows = analyse._rows_of("4e", entries)
    assert list(rows[0]) == analyse.TOC_FIELDS
    assert rows[0]["verified"] == "oui" and rows[0]["notes"] == "note A; note B"
    assert rows[1]["verified"] == "non" and rows[1]["notes"] == ""
    assert list(rows[1]) == analyse.TOC_FIELDS


# --- 4. les entrees de table des matieres -----------------------------------
def test_extract_3e_entries_classe_chapitres_sections_renvois_et_parties():
    outline = [
        (1, "Cover", 1),
        (1, "1 Introduction", 20),
        (2, "1.1 What Is AI?", 21),
        (2, "1.2 Summary, Bibliographical and Historical Notes, and Exercises", 30),
        (1, "2 Intelligent Agents", 35),
        (2, "2.1  Agents\x00 and   Environments", 36),
        (1, "I: Artificial Intelligence", 10),
        (1, "A", 500),
        (2, "", 10),
        (1, "   ", 10),
        (2, "Orphan subsection", 60),
    ]
    entries = analyse.extract_3e_entries(outline)
    assert [(e.kind, e.number, e.title, e.pdf_page, e.chapter) for e in entries] == [
        ("chapter", "1", "Introduction", "20", "1"),
        ("section", "1.1", "What Is AI?", "21", "1"),
        ("backmatter", "1.2", "Summary, Bibliographical and Historical Notes, and Exercises", "30", "1"),
        ("chapter", "2", "Intelligent Agents", "35", "2"),
        ("section", "2.1", "Agents and Environments", "36", "2"),
        ("part", "I", "Artificial Intelligence", "10", ""),
    ]


def test_parse_4e_toc_lines_reconnait_toutes_les_formes():
    lines = [
        "Contents", "Preface",
        "1 Introduction 1",
        "1.1 What Is AI? 1",
        "1.2 The Foundations of Artificial Intelligence 5",
        "2 Intelligent Agents 33",
        "Summary 55",
        "Bibliographical and Historical Notes 57",
        "References", "Index",
        "A Algorithms 111",
        "A.1 Notation 111",
        "I Artificial Intelligence",
        "IV Uncertainty and Probabilistic Reasoning",
        "ligne quelconque sans forme",
    ]
    entries = analyse.parse_4e_toc_lines(lines)
    assert [(e.kind, e.number, e.title, e.printed_page, e.chapter) for e in entries] == [
        ("chapter", "1", "Introduction", "1", "1"),
        ("section", "1.1", "What Is AI?", "1", "1"),
        ("section", "1.2", "The Foundations of Artificial Intelligence", "5", "1"),
        ("chapter", "2", "Intelligent Agents", "33", "2"),
        ("backmatter", "", "Summary", "55", ""),
        ("backmatter", "", "Bibliographical and Historical Notes", "57", ""),
        ("appendix", "A", "Algorithms", "111", ""),
        ("appendix_section", "A.1", "Notation", "111", ""),
        ("part", "I", "Artificial Intelligence", "", ""),
        ("part", "IV", "Uncertainty and Probabilistic Reasoning", "", ""),
    ]


def test_match_forms_ajoute_le_numero_et_la_partie():
    assert analyse._match_forms(analyse.Entry(kind="chapter", number="1",
                                              title="Introduction")) == {
        "introduction", "1 introduction"}
    assert analyse._match_forms(analyse.Entry(kind="part", number="I",
                                              title="Artificial Intelligence")) == {
        "artificial intelligence", "i artificial intelligence",
        "part i artificial intelligence"}


# --- 5. les marqueurs du parcours -------------------------------------------
def test_notebooks_in_ne_garde_que_les_liens_vers_un_carnet():
    texte = (
        "Voir [\u0060Search-01.ipynb\u0060](notebooks/Search-01.ipynb) et "
        "[un lien](../foo/bar.py) et [icone](image.png) et "
        "[\u0060GameTheory/README\u0060](README.md).")
    assert analyse._notebooks_in(texte) == ["Search-01.ipynb", "GameTheory/README"]


def test_hors_livre_et_jonction_extrayent_la_phrase_du_marqueur():
    hors = ("Préambule. Cette étape sort du cadre — métaheuristiques composées, "
            "au-delà d'AIMA. Retour au livre.")
    jonction = "Cette étape relit le texte — la jonction moderne avec les LLM. Suite."
    assert analyse._hors_livre_in(hors) == "métaheuristiques composées, au-delà d'AIMA."
    assert analyse._jonction_in(jonction) == "la jonction moderne avec les LLM."
    assert analyse._hors_livre_in("Aucun marqueur ici.") == ""
    assert analyse._jonction_in("Aucun marqueur ici.") == ""


def test_extract_marker_respecte_l_ordre_des_marqueurs():
    texte = "Une phrase au-delà d'AIMA puis hors AIMA, terminée."
    assert analyse._extract_marker(texte, ("hors AIMA", "au-delà d'AIMA")) == (
        "Une phrase au-delà d'AIMA puis hors AIMA, terminée.")
    assert analyse._extract_marker(texte, ("absent",)) == ""


def test_sentence_end_ne_coupe_pas_sur_une_abreviation():
    plat = "Voir AIMA ch. 16 pour le détail. Suite après."
    fin = analyse._sentence_end(plat, plat.find("16"))
    assert fin == plat.index("détail.") + len("détail.")
    assert analyse._sentence_end("Phrase sans point", 0) == len("Phrase sans point")


# --- 6. appariement des sections --------------------------------------------
def _section(number: str, title: str) -> dict:
    return {"kind": "section", "number": number, "title": title,
            "pdf_page": "100", "printed_page": ""}


def test_match_sections_identite_renommage_regroupement_flou_et_absence():
    sections_3e = [
        _section("1.1", "What Is AI?"),
        _section("4.4", "Searching with Partial Observations"),
        _section("5.1", "Games"),
        _section("22.2", "Text Classification"),
        _section("22.3", "Information Retrieval"),
        _section("22.4", "Information Extraction"),
        _section("99.1", "Local Search Algorithms and Optimization Problems"),
    ]
    sections_4e = [
        _section("1.1", "What Is AI?"),
        _section("4.4", "Search in Partially Observable Environments"),
        _section("5.1", "Game Theory"),
        _section("23.6", "Natural Language Tasks"),
        _section("99.2", "Local Search and Optimization Problems"),
        _section("50.1", "Deep Learning"),
    ]
    rows = analyse.match_sections(sections_3e, sections_4e)
    par_section_4e: dict[str, list[dict]] = {}
    for row in rows:
        par_section_4e.setdefault(row["section_4e"], []).append(row)

    assert par_section_4e["1.1"][0]["statut"] == "commun"
    assert par_section_4e["1.1"][0]["similarite"] == "1.00"
    assert par_section_4e["4.4"][0]["statut"] == "renomme"
    assert par_section_4e["4.4"][0]["titre_3e"] == "Searching with Partial Observations"
    assert par_section_4e["4.4"][0]["similarite"] == "declare"
    regroupes = par_section_4e["23.6"]
    assert [r["statut"] for r in regroupes] == ["regroupe"] * 3
    assert sorted(r["section_3e"] for r in regroupes) == ["22.2", "22.3", "22.4"]
    flou = par_section_4e["99.2"][0]
    assert flou["statut"] == "commun" and flou["section_3e"] == "99.1"
    assert flou["similarite"] != "declare"
    assert par_section_4e["50.1"][0]["statut"] == "absent_de_la_3e"
    assert par_section_4e["50.1"][0]["titre_3e"] == ""
    assert len(rows) == 8


def test_match_sections_reste_injectif():
    sections_3e = [_section("1.1", "What Is AI?"), _section("1.2", "Agents")]
    sections_4e = [_section("1.1", "What Is AI?"), _section("1.2", "What Is AI?")]
    rows = analyse.match_sections(sections_3e, sections_4e)
    pris_3e = [r["section_3e"] for r in rows if r["section_3e"]]
    assert len(pris_3e) == len(set(pris_3e)) == 1
    assert sum(r["statut"] == "absent_de_la_3e" for r in rows) == 1


# --- 7. appariement des chapitres -------------------------------------------
def test_match_chapters_vote_declare_et_seuil():
    toc_4e = [
        _section("2.1", "A"), _section("2.2", "B"), _section("2.3", "C"),
        _section("2.4", "D"), _section("3.1", "E"), _section("3.2", "F"),
        _section("3.3", "G"), _section("3.4", "H"),
        _section("28.1", "I"), _section("28.2", "J"),
    ]
    correspondance = [
        {"chapitre_4e": "2", "chapitre_3e": "2", "statut": "commun"},
        {"chapitre_4e": "2", "chapitre_3e": "2", "statut": "commun"},
        {"chapitre_4e": "2", "chapitre_3e": "2", "statut": "renomme"},
        {"chapitre_4e": "2", "chapitre_3e": "2", "statut": "absent_de_la_3e"},
        {"chapitre_4e": "3", "chapitre_3e": "3", "statut": "commun"},
        {"chapitre_4e": "28", "chapitre_3e": "27", "statut": "commun"},
    ]
    mapping = analyse.match_chapters(correspondance, [], toc_4e)
    assert mapping["2"] == {
        "chapitre_3e": "2", "chapitres_3e": ["2"], "sections_communes": 3,
        "ratio": 0.75, "origine": "vote", "motif": ""}
    assert "3" not in mapping  # une seule section commune : sous le seuil de 2
    assert mapping["28"]["origine"] == "declare"
    assert mapping["28"]["chapitres_3e"] == ["27"]
    assert mapping["28"]["sections_communes"] == 1


def test_chapter_of_deduit_le_chapitre_parent():
    assert analyse._chapter_of({"number": "3.1"}) == "3"
    assert analyse._chapter_of({"number": "12"}) == "12"


# --- 8. la couverture du parcours -------------------------------------------
def _phase(label: str, number: str, chapters: list[str], steps: list) -> analyse.Phase:
    return analyse.Phase(label=label, number=number, title="Titre " + label,
                         aima_ref="", chapters=chapters, beyond="", steps=steps)


def test_build_coverage_4e_3e_carnets_et_competences():
    etape1 = analyse.Step(number=1, phase="Phase 1", notebooks=["a.ipynb", "b.ipynb"],
                          text="", competences=[])
    etape2 = analyse.Step(number=2, phase="Phase 2", notebooks=["b.ipynb", "c.ipynb"],
                          text="", competences=[])
    phases = [_phase("Phase 1", "1", ["2"], [etape1]),
              _phase("Phase 2", "2", ["2"], [etape2])]
    comps = {1: {"phase": "Phase 1", "notebooks": "", "competences": ["C1", "C2"]},
             2: {"phase": "Phase 2", "notebooks": "", "competences": ["C2", "C3"]}}
    chapter_map = {
        "2": {"chapitre_3e": "2", "chapitres_3e": ["2"], "sections_communes": 3,
              "ratio": 0.75, "origine": "vote", "motif": ""},
        "11": {"chapitre_3e": "10", "chapitres_3e": ["10", "11"], "sections_communes": 0,
               "ratio": 0.0, "origine": "declare", "motif": "fusion"},
    }
    cite_to_phase = {"2": phases, "11": [phases[0]]}
    toc_4e = [
        {"kind": "part", "number": "I", "title": "Partie", "pdf_page": "1"},
        {"kind": "chapter", "number": "2", "title": "Intelligent Agents", "pdf_page": "33"},
        _section("2.1", "Agents and Environments"),
        {"kind": "section", "number": "11.1", "title": "Planning", "pdf_page": "200"},
    ]
    toc_3e = [
        {"kind": "chapter", "number": "2", "title": "Intelligent Agents", "pdf_page": "35"},
        _section("2.1", "Agents and Environments"),
        {"kind": "chapter", "number": "10", "title": "Classical Planning", "pdf_page": "180"},
        _section("10.1", "Definition of Classical Planning"),
        {"kind": "chapter", "number": "11", "title": "Planning", "pdf_page": "200"},
        {"kind": "section", "number": "11.1", "title": "Planning", "pdf_page": "200"},
    ]
    couverture_4e = analyse.build_coverage("4e", toc_4e, phases, comps,
                                           chapter_map, cite_to_phase)
    assert [r["numero"] for r in couverture_4e] == ["2", "2.1", "11.1"]
    ligne_chapitre = couverture_4e[0]
    assert ligne_chapitre["niveau"] == "chapter"
    assert ligne_chapitre["phases"] == "Phase 1; Phase 2"
    assert ligne_chapitre["carnets"] == "a.ipynb; b.ipynb; c.ipynb"
    assert ligne_chapitre["competences"] == "C1; C2; C3"
    assert ligne_chapitre["couvert"] == "oui"
    assert couverture_4e[2]["phases"] == "Phase 1"

    couverture_3e = analyse.build_coverage("3e", toc_3e, phases, comps,
                                           chapter_map, cite_to_phase)
    par_numero = {(r["niveau"], r["numero"]): r for r in couverture_3e}
    assert par_numero[("chapter", "2")]["couvert"] == "oui"
    assert par_numero[("section", "2.1")]["couvert"] == "oui"
    # le chapitre 11 de la 4e couvre les chapitres 3e 10 et 11 (fusion declaree)
    assert par_numero[("chapter", "10")]["couvert"] == "oui"
    assert par_numero[("chapter", "11")]["couvert"] == "oui"
    assert par_numero[("chapter", "10")]["phases"] == "Phase 1"
    assert par_numero[("section", "11.1")]["phases"] == "Phase 1"


def test_build_coverage_laisse_non_couvert_ce_que_le_parcours_ne_cite_pas():
    phases = [_phase("Phase 1", "1", ["1"], [])]
    chapter_map = {"1": {"chapitre_3e": "1", "chapitres_3e": ["1"], "sections_communes": 0,
                         "ratio": 0.0, "origine": "declare", "motif": ""}}
    toc = [_section("9.1", "Orpheline")]
    rows = analyse.build_coverage("4e", toc, phases, {}, chapter_map,
                                  {"1": phases})
    assert rows == [{
        "edition": "4e", "niveau": "section", "numero": "9.1",
        "titre": "Orpheline", "chapitre": "9", "page_pdf": "100",
        "phases": "", "carnets": "", "competences": "", "couvert": "non"}]


# --- 9. les enveloppes impures de l'organe delegent leur coeur pur ---------
class _FauxDocument:
    def __init__(self, pages: list[str], toc=None):
        self.pages = pages
        self._toc = toc or []
        self.page_count = len(pages)
        self.closed = False

    def get_toc(self):
        return self._toc

    def __getitem__(self, index):
        return SimpleNamespace(get_text=lambda: self.pages[index])

    def close(self):
        self.closed = True


def test_parse_4e_toc_delegue_au_module_pur(monkeypatch):
    pages = ["page " + str(i) for i in range(30)]
    pages[16] = "1 Introduction 1\n1.1 What Is AI? 1"
    doc = _FauxDocument(pages)
    monkeypatch.setattr(organe, "_require_pymupdf", lambda: None)
    monkeypatch.setattr(organe, "pymupdf", SimpleNamespace(open=lambda path: doc),
                        raising=False)

    entries = organe.parse_4e_toc(Path("faux.pdf"))

    assert [(e.kind, e.number, e.title) for e in entries] == [
        ("chapter", "1", "Introduction"), ("section", "1.1", "What Is AI?")]
    assert doc.closed


def test_extract_3e_delegue_au_module_pur(monkeypatch):
    doc = _FauxDocument([], toc=[[1, "1 Introduction", 20], [2, "1.1 What Is AI?", 21]])
    monkeypatch.setattr(organe, "_require_pymupdf", lambda: None)
    monkeypatch.setattr(organe, "pymupdf", SimpleNamespace(open=lambda path: doc),
                        raising=False)

    entries = organe.extract_3e(Path("faux.pdf"))

    assert [(e.kind, e.number, e.title, e.pdf_page) for e in entries] == [
        ("chapter", "1", "Introduction", "20"),
        ("section", "1.1", "What Is AI?", "21")]
    assert doc.closed
