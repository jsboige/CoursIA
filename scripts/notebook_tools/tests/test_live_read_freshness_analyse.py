"""Tests for scripts/notebook_tools/live_read_freshness_analyse.py -- #26364 (T7).

La fraîcheur des lectures en direct porte deux couches mêlées dans un seul
organe : la LECTURE (le registre, les carnets, les fichiers lus, git) et le
JUGEMENT (les invariants extraits de la sortie commitée, la comparaison à la
ligne source, le verdict d'une déclaration). Le module
``live_read_freshness_analyse.py`` porte le JUGEMENT, et rien que lui : il
ne lit aucun fichier, ne lance aucun processus, n'écrit rien, ne rend aucun
code de sortie, ne lit pas l'horloge, ne journalise rien et n'imprime rien.

Ce fichier vérifie les TROIS propriétés :

* le module fait ce qu'il doit faire (comportement des fonctions déplacées,
  dont le témoin négatif de l'empreinte et de la signature) ;
* il ne fait pas ce qu'il ne doit pas faire -- la pureté est vérifiée sur son
  ARBRE SYNTAXTIQUE, avec un TÉMOIN NÉGATIF : des sources impures
  synthétiques que le même contrôle doit condamner ;
* l'organe ne redéfinit aucune fonction déplacée : une seule définition,
  et l'organe expose les mêmes noms qu'avant par import.
"""
import ast
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import live_read_freshness_analyse as analyse  # noqa: E402
import check_live_read_freshness as organe  # noqa: E402
from execution_signature import stamp  # noqa: E402

MODULE_PATH = Path(analyse.__file__)
ORGANE_PATH = Path(organe.__file__)

# Modules dont l'import suffit à signaler une sortie du module pur : réseau,
# horloge, effet de bord système.
MODULES_INTERDITS = {
    "time", "datetime", "subprocess", "socket", "urllib", "requests", "http",
    "logging", "tempfile", "shutil", "os", "sys", "argparse", "multiprocessing",
    "importlib", "glob",
}
# Noms de fonction/méthode (appelés ou référencés) qui sortent du module pur :
# disque, journal, horloge, réseau, sortie.
NOMS_INTERDITS = {
    "open", "print", "input", "exit", "eval", "exec", "compile", "__import__",
    "SystemExit",
    "sleep", "system", "popen", "run", "check_output", "read_text",
    "write_text", "read_bytes", "write_bytes", "getlogger", "urlopen",
    "request", "connect", "socket", "now", "today", "utcnow", "monotonic",
    "perf_counter", "time", "mkdir", "unlink", "rmdir", "rename", "touch",
    "remove", "rmtree",
}

# Les fonctions sorties de l'organe vers le module (celles du brief, moins
# ``run`` et ``_declaration_verdict`` dont le noyau pur a été extrait sous
# ``analyse_declaration`` / ``partager_declarations``).
FONCTIONS_DEPLACEES = (
    "_norm", "cell_output_text", "count_claims", "file_sections", "citations",
    "citation_matches", "audit_cell", "signature_findings", "content_digest",
    "digest_findings", "_live_read_candidates",
)


def _violations(source: str) -> list:
    """Les manquements de pureté d'une SOURCE : la liste des familles.

    La lecture se fait sur l'ARBRE et non sur le texte : la docstring du
    module parle de ``open`` et de ``print`` pour dire ce qu'il ne fait PAS.
    """
    manquements = []
    for noeud in ast.walk(ast.parse(source)):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in MODULES_INTERDITS:
                    manquements.append(f"import:{alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            if (noeud.module or "").split(".")[0] in MODULES_INTERDITS:
                manquements.append(f"import:{noeud.module}")
            if (noeud.module or "") == "check_live_read_freshness":
                manquements.append("import:l'organe")
        elif isinstance(noeud, ast.Name) and noeud.id in NOMS_INTERDITS:
            manquements.append(f"nom:{noeud.id}")
        elif isinstance(noeud, ast.Attribute) and noeud.attr in NOMS_INTERDITS:
            # ``re.compile`` construit un motif : c'est du texte, pas une sortie.
            if isinstance(noeud.value, ast.Name) and noeud.value.id == "re":
                continue
            manquements.append(f"attribut:{noeud.attr}")
    return manquements


def _fonctions_definies(source: str) -> set:
    """Noms des fonctions définies au PREMIER niveau d'une source."""
    return {n.name for n in ast.parse(source).body
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}


# ---------------------------------------------------------------------------
# 1. La pureté du module
# ---------------------------------------------------------------------------
def test_le_module_est_pur():
    """Aucune lecture, écriture, horloge, sortie, journalisation dans le module."""
    assert _violations(MODULE_PATH.read_text(encoding="utf-8")) == []


def test_le_module_ne_depend_pas_de_l_organe():
    """La flèche est à sens unique : le module n'importe jamais l'organe."""
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            assert all(a.name.split(".")[0] != "check_live_read_freshness"
                       for a in noeud.names)
        if isinstance(noeud, ast.ImportFrom):
            assert (noeud.module or "") != "check_live_read_freshness"


@pytest.mark.parametrize("source", [
    "import time\n",
    "import subprocess\n",
    "import os\n",
    "import sys\n",
    "import logging\n",
    "from urllib.request import urlopen\n",
    "from check_live_read_freshness import run\n",
    "def f():\n    return open('x').read()\n",
    "def f():\n    print('x')\n",
    "def f(p):\n    return p.read_text(encoding='utf-8')\n",
    "def f(p):\n    p.write_text('x', encoding='utf-8')\n",
    "def f():\n    import datetime\n    return datetime.datetime.now()\n",
    "def f():\n    return __import__('os')\n",
    "def f():\n    raise SystemExit(1)\n",
])
def test_un_module_impur_est_condamne(source):
    """TEMOIN NEGATIF : le même contrôle doit condamner une source impure."""
    assert _violations(source), f"source impure non condamnee : {source!r}"


def test_le_module_s_importe_seul_sans_l_organe():
    """Le module s'importe seul dans un sous-processus où seul son dossier est
    sur le chemin, et n'entraîne pas l'organe dans sys.modules."""
    code = (
        "import json, sys\n"
        f"sys.path.insert(0, {str(MODULE_PATH.parent)!r})\n"
        "import live_read_freshness_analyse\n"
        "print(json.dumps({'organe': 'check_live_read_freshness' in sys.modules}))\n"
    )
    proc = subprocess.run([sys.executable, "-c", code],
                          capture_output=True, text=True, encoding="utf-8")
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout.strip() == '{"organe": false}', proc.stdout


# ---------------------------------------------------------------------------
# 2. L'organe ne redéfinit plus ce qu'il a délégué
# ---------------------------------------------------------------------------
def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    """Une fonction déplacée redéfinie dans l'organe ferait DEUX définitions à
    faire diverger : le test échoue si l'organe en redéfinit une."""
    definies_module = _fonctions_definies(MODULE_PATH.read_text(encoding="utf-8"))
    definies_organe = _fonctions_definies(ORGANE_PATH.read_text(encoding="utf-8"))
    doublons = definies_module & definies_organe
    assert not doublons, f"fonction(s) redefinie(s) dans l'organe : {sorted(doublons)}"
    for nom in FONCTIONS_DEPLACEES:
        assert nom in definies_module, f"{nom} n'est pas definie dans le module"
        assert nom not in definies_organe, f"{nom} est encore definie dans l'organe"


def test_l_organe_expose_les_memes_noms_par_import():
    """L'organe garde les noms extraits dans son espace de noms, et ce sont
    les MÊMES objets que dans le module : une seule définition."""
    for nom in FONCTIONS_DEPLACEES + ("analyse_declaration", "partager_declarations",
                                      "source_requise", "_norm"):
        assert getattr(organe, nom) is getattr(analyse, nom), nom


# ---------------------------------------------------------------------------
# 3. Comportement : extraction des invariants et comparaison
# ---------------------------------------------------------------------------
def test_norm_retire_ansi_et_normalise_les_espaces():
    assert analyse._norm("\x1b[31ma   b\x1b[0m\n c") == "a b c"


def test_count_claims_tolere_le_repli_sur_la_ligne_voisine():
    text = "Fichier lu : Conway/Life/Pillars.lean\ncompte : 348 lignes\n"
    assert analyse.count_claims(text, "Pillars.lean") == [
        (348, "compte : 348 lignes")]


def test_count_claims_borne_au_basename_et_au_decimal():
    assert analyse.count_claims("Life.lean 253 lignes", "Pillars.lean") == []
    text = "Pillars.lean\nR^2 = 0.9326, soit 348 lignes\n"
    assert analyse.count_claims(text, "Pillars.lean") == [
        (348, "R^2 = 0.9326, soit 348 lignes")]


def test_count_claims_lit_les_espaces_insecables():
    text = "Pillars.lean (1\u00a0234 lignes)\n"
    assert analyse.count_claims(text, "Pillars.lean") == [
        (1234, "Pillars.lean (1 234 lignes)")]


DEUX_FICHIERS = (
    "CHSH.lean : 2 lignes\n  L 1: a\n  L 2: b\n"
    "\n"
    "CHSHRandomized.lean : 3 lignes\n  L 1: x\n  L 2: y\n  L 3: z\n"
)


def test_citations_sont_scopees_a_la_section_de_leur_fichier():
    assert analyse.citations(DEUX_FICHIERS, "CHSH.lean") == [(1, "a"), (2, "b")]
    assert analyse.citations(DEUX_FICHIERS, "CHSHRandomized.lean") == [
        (1, "x"), (2, "y"), (3, "z")]


def test_file_sections_une_mention_en_prose_ne_reouvre_pas():
    text = ("Fichier : Modele.lean (2 lignes)\n  L 1: a\n"
            "Note : voir Autre.lean pour le detail.\n  L 2: b\n")
    assert analyse.citations(text, "Modele.lean") == [(1, "a"), (2, "b")]
    assert analyse.file_sections(text)[3] == "Modele.lean"


def test_citation_matches_frontiere_de_mot_et_ellipse():
    assert analyse.citation_matches("theorem foo : True", "theorem foo")
    assert not analyse.citation_matches("theorem foobar : True", "theorem foo")
    assert analyse.citation_matches(
        "evolveHashlifeFastMemo otcaGens otcaInitial := by",
        "evolveHashlifeFastMemo otcaGens ...")
    assert analyse.citation_matches("| `x.rle`   | 2058 |", "| `x.rle` | 2058 |")


SRC = ["alpha", "def unitcellInitial : Grid := ([] : Grid)", "| x | y |"]


@pytest.mark.parametrize("text", [
    "fichier (3 lignes)", "L2: def unitcellInitial", "L1: alpha ..."])
def test_audit_cell_fraiche(text):
    assert analyse.audit_cell(SRC, text, "fichier") == []


@pytest.mark.parametrize("text", [
    "fichier (4 lignes)", "L2: def otcaInitial", "L9: alpha"])
def test_audit_cell_perimee(text):
    assert len(analyse.audit_cell(SRC, text, "fichier")) == 1


def test_audit_cell_controle_positif_forme_du_cas_fondateur():
    src = ["x"] * 348
    text = ("Fichier : Conway/Life/Pillars.lean (246 lignes)\n"
            "  L88: def unitcellInitial : Grid := ([] : Grid)")
    findings = analyse.audit_cell(src, text, "Pillars.lean")
    assert len(findings) == 2
    assert any(f.startswith("LINE_COUNT") for f in findings)
    assert any(f.startswith("LINE_CITATION") for f in findings)


def test_cell_output_text_concatene_stream_et_execute_result():
    cell = {"outputs": [
        {"output_type": "stream", "text": ["ligne 1\n"]},
        {"output_type": "execute_result", "data": {"text/plain": ["ligne 2"]}},
    ]}
    assert analyse.cell_output_text(cell) == "ligne 1\n\nligne 2"


# ---------------------------------------------------------------------------
# 4. Empreinte et signature
# ---------------------------------------------------------------------------
def test_content_digest_est_deterministe_et_sha256():
    assert analyse.content_digest("abc") == (
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")


def test_digest_findings_opt_in_et_ses_deux_predicats():
    src = "ligne 1\nligne 2\nligne 3\n"
    digest = analyse.content_digest(src)
    assert analyse.digest_findings(src, "3 lignes", "") == []
    assert analyse.digest_findings(src, f"sha256: {digest}", digest) == []
    assert analyse.digest_findings(
        "ligne 1\nligne DEUX\nligne 3\n", f"sha256: {digest}",
        digest)[0].startswith("CONTENT_DIGEST:")
    assert analyse.digest_findings(
        src, "3 lignes", digest)[0].startswith("DIGEST_ABSENT:")


def _carnet_signe(source="x = 1\n"):
    nb = {"cells": [{"cell_type": "code", "id": "c1", "execution_count": 1,
                     "source": [source], "outputs": []}],
          "metadata": {"kernelspec": {"name": "python3",
                                      "display_name": "Python 3"}}}
    stamp(nb, {}, "2026-01-01T00:00:00Z")
    return nb


def test_signature_findings_opt_in_et_temoin_negatif():
    assert analyse.signature_findings({"cells": [], "metadata": {}}) == []
    assert analyse.signature_findings(_carnet_signe()) == []
    nb = _carnet_signe()
    nb["cells"][0]["source"] = ["x = 2\n"]
    findings = analyse.signature_findings(nb)
    assert len(findings) == 1
    assert findings[0].startswith("SIGNATURE_PERIMEE:")


# ---------------------------------------------------------------------------
# 5. Signature textuelle d'une lecture live-read
# ---------------------------------------------------------------------------
def test_live_read_candidates_exige_lecture_litteral_connu_et_invariant():
    source = "p = Path('src/Modele.lean').read_text()\nprint(p)\n"
    assert analyse._live_read_candidates(
        source, "Modele.lean : 3 lignes\n", {"Modele.lean"}) == ["src/Modele.lean"]
    assert analyse._live_read_candidates(
        "print('Modele.lean')\n", "Modele.lean : 3 lignes\n", {"Modele.lean"}) == []
    assert analyse._live_read_candidates(
        source, "Resultats : 12 lignes\n", {"Modele.lean"}) == []
    assert analyse._live_read_candidates(
        source, "Modele.lean : 3 lignes\n", {"Autre.lean"}) == []


# ---------------------------------------------------------------------------
# 6. La décision d'une déclaration (le verdict de ``run``)
# ---------------------------------------------------------------------------
def _cellule(cell_id="c1", sortie="Modele.lean (3 lignes)\nL1: a\n"):
    return {"cell_type": "code", "id": cell_id, "source": ["x = 1\n"],
            "outputs": [{"output_type": "stream", "text": [sortie]}]}


def _carnet(*cellules):
    return {"cells": list(cellules), "metadata": {}}


ENTREE = {"notebook": "Serie/Carnet.ipynb", "cell_id": "c1",
          "source": "src/Modele.lean"}
SOURCE = "a\nb\nc\n"


def test_analyse_declaration_fraiche():
    row = analyse.analyse_declaration(ENTREE, _carnet(_cellule()), SOURCE)
    assert row == {"notebook": "Serie/Carnet.ipynb", "cell_id": "c1",
                   "source": "src/Modele.lean", "verdict": "FRESH",
                   "findings": [], "signature_findings": []}


def test_analyse_declaration_compte_faux_est_perime_et_porte_la_signature():
    nb = _carnet_signe()
    nb["cells"][0]["id"] = "c1"
    nb["cells"][0]["outputs"] = [{"output_type": "stream",
                                  "text": ["Modele.lean (9 lignes)\n"]}]
    nb["cells"][0]["source"] = ["x = 2\n"]
    sig = analyse.signature_findings(nb)
    row = analyse.analyse_declaration(ENTREE, nb, SOURCE, sig=sig)
    assert row["verdict"] == "STALE"
    assert row["findings"][0].startswith("LINE_COUNT:")
    assert any(f.startswith("SIGNATURE_PERIMEE:") for f in row["findings"])
    assert row["signature_findings"] == sig


def test_analyse_declaration_carnet_illisible():
    row = analyse.analyse_declaration(ENTREE, None, None,
                                      notebook_error="boom")
    assert row["verdict"] == "NOTEBOOK_UNREADABLE"
    assert row["findings"] == ["boom"]
    assert row["signature_findings"] == []


def test_analyse_declaration_cellule_absente_porte_la_signature_sans_la_melanger():
    sig = ["SIGNATURE_PERIMEE: source attestee != actuelle"]
    row = analyse.analyse_declaration(ENTREE, _carnet(), SOURCE, sig=sig)
    assert row["verdict"] == "CELL_NOT_FOUND"
    assert len(row["findings"]) == 1
    assert row["findings"][0].startswith("aucune cellule d'id 'c1'")
    assert row["signature_findings"] == sig
    assert not any("SIGNATURE" in f for f in row["findings"])


def test_analyse_declaration_source_introuvable_et_sortie_vide():
    row = analyse.analyse_declaration(ENTREE, _carnet(_cellule()), None)
    assert row["verdict"] == "SOURCE_MISSING"
    assert row["findings"] == ["fichier lu introuvable : src/Modele.lean"]
    vide = analyse.analyse_declaration(
        ENTREE, _carnet(_cellule(sortie="")), SOURCE)
    assert vide["verdict"] == "NO_OUTPUT"


def test_analyse_declaration_sans_invariant():
    row = analyse.analyse_declaration(
        ENTREE, _carnet(_cellule(sortie="une phrase sans invariant\n")), SOURCE)
    assert row["verdict"] == "NO_INVARIANT"


def test_analyse_declaration_empreinte_juste_edition_et_absence():
    digest = analyse.content_digest(SOURCE)
    entree = dict(ENTREE, sha256=digest)
    juste = analyse.analyse_declaration(
        entree, _carnet(_cellule(
            sortie=f"Modele.lean (3 lignes)\nL1: a\nsha256: {digest}\n")),
        SOURCE)
    assert juste["verdict"] == "FRESH"
    edite = analyse.analyse_declaration(
        entree, _carnet(_cellule(sortie=f"sha256: {digest}\n")),
        "a\nDEUX\nc\n")
    assert edite["verdict"] == "CONTENT_DIGEST"
    absent = analyse.analyse_declaration(
        entree, _carnet(_cellule(sortie="Modele.lean (3 lignes)\n")), SOURCE)
    assert absent["verdict"] == "DIGEST_ABSENT"


SHA = "a" * 64
PIN = "qinz1yang/differential-geometry@v0.1.3"
ENTREE_EXTERNE = {"notebook": "Serie/Carnet.ipynb", "cell_id": "c1",
                  "source": "DifferentialGeometry/Poincare.lean",
                  "source_kind": "external", "pin": PIN, "sha256": SHA}


def test_analyse_declaration_source_externe():
    fraiche = analyse.analyse_declaration(
        ENTREE_EXTERNE, _carnet(_cellule(sortie=f"sha256: {SHA}\n")), None)
    assert fraiche["verdict"] == "FRESH"
    perimee = analyse.analyse_declaration(
        ENTREE_EXTERNE, _carnet(_cellule(sortie=f"sha256: {SHA}\n")), None,
        sig=["SIGNATURE_PERIMEE: x"])
    assert perimee["verdict"] == "STALE"
    assert perimee["findings"] == ["SIGNATURE_PERIMEE: x"]
    sans_pin = dict(ENTREE_EXTERNE)
    sans_pin.pop("pin")
    assert analyse.analyse_declaration(
        sans_pin, _carnet(_cellule(sortie=f"sha256: {SHA}\n")), None
    )["verdict"] == "EXTERNAL_NON_ECINGLE"
    sans_sha = dict(ENTREE_EXTERNE)
    sans_sha.pop("sha256")
    assert analyse.analyse_declaration(
        sans_sha, _carnet(_cellule(sortie=f"sha256: {SHA}\n")), None
    )["verdict"] == "EXTERNAL_SANS_EMPREINTE"
    absente = analyse.analyse_declaration(
        ENTREE_EXTERNE, _carnet(_cellule(sortie="Poincare.lean -- 23 lignes\n")),
        None)
    assert absente["verdict"] == "EXTERNAL_EMPREINTE_ABSENTE"


def test_source_requise_selon_la_cellule_et_le_kind():
    nb = _carnet(_cellule())
    assert analyse.source_requise(ENTREE, nb) is True
    assert analyse.source_requise(ENTREE, _carnet()) is False
    assert analyse.source_requise(ENTREE_EXTERNE, nb) is False


def test_partager_declarations_separe_le_hors_socle_et_le_socle_resolu():
    findings = [
        {"notebook": "A.ipynb", "cell_id": "a1", "literals": ["x.lean"]},
        {"notebook": "A.ipynb", "cell_id": "a2", "literals": ["x.lean"]},
    ]
    baseline = {("A.ipynb", "a1"), ("A.ipynb", "ancienne")}
    new, resolved = analyse.partager_declarations(findings, baseline)
    assert [(f["notebook"], f["cell_id"]) for f in new] == [("A.ipynb", "a2")]
    assert resolved == [("A.ipynb", "ancienne")]
