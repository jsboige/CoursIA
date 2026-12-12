#!/usr/bin/env python3
"""T7 (#26364) -- la DECISION du lint des marqueurs de claim, en module pur.

Le lint des marqueurs de claim emettait ses WARN/INFO depuis l'organe
(`scripts/coordination/claim_grammar.py`). La tranche T7 sort cette DECISION
-- quels avertissements, dans quel ORDRE, avec quel TEXTE EXACT -- dans un
module NEUF et PUR (`scripts/coordination/claim_lint.py`), et ne laisse a
l'organe que les EFFETS : la marche de l'arbre suivi et l'ecriture sur
stderr.

Ce fichier prouve deux choses :

  1. la PURETE du module, sur son ARBRE SYNTAXTIQUE : aucun import hors
     `re`/`typing`, aucun appel d'I/O, aucun module interdit, aucun effet
     de bord au niveau module, et -- surtout -- AUCUN import de l'organe ;
  2. le TEXTE et l'ORDRE des lignes decidees, cas par cas, avec un temoin
     negatif : le detecteur de purete doit voir une faute quand il y en a
     une.

Run: python -m pytest scripts/tests/test_claim_lint.py -q
"""
from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

import pytest

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent
REPO = SCRIPTS.parent
MODULE_PUR = SCRIPTS / "coordination" / "claim_lint.py"
ORGANE = SCRIPTS / "coordination" / "claim_grammar.py"

# Le module pur est charge EN PREMIER : l'organe fait
# `from claim_lint import plan_claim_lint`, et il doit trouver CETTE
# instance (une seule pour les deux).
_SPEC_PUR = importlib.util.spec_from_file_location("claim_lint", MODULE_PUR)
cl = importlib.util.module_from_spec(_SPEC_PUR)
sys.modules.setdefault("claim_lint", cl)
_SPEC_PUR.loader.exec_module(cl)

_SPEC_ORGANE = importlib.util.spec_from_file_location("claim_grammar", ORGANE)
cg = importlib.util.module_from_spec(_SPEC_ORGANE)
sys.modules.setdefault("claim_grammar", cg)
_SPEC_ORGANE.loader.exec_module(cg)

LANE = "myia-po-2024:CoursIA"
AUTRE = "myia-po-2028:claudish"
MOI = "myia-ai-01:CoursIA-2"

VIVANT = "scripts/check_lane_claim.py"
MORT = "MyIA.AI.Notebooks/Compression/absent.ipynb"
UNIQUE = "src/unique_target.py"


# --- le double de mesure (l'organe, hors module pur) -----------------------

class Mesures:
    """Le double des mesures de l'organe : ce que le module peut demander."""

    def __init__(self, morts=(), corrections=None, jetons=None):
        self.morts = set(morts)
        self.corrections = dict(corrections or {})
        self.jetons = dict(jetons or {})
        self.demandes: list[tuple[str, str]] = []

    def is_dead(self, glob):
        self.demandes.append(("is_dead", glob))
        return glob in self.morts

    def correction(self, glob):
        self.demandes.append(("correction", glob))
        return self.corrections.get(glob)

    def missing_comma_tokens(self, glob):
        self.demandes.append(("missing_comma_tokens", glob))
        return self.jetons.get(glob)


def evenement(**champs):
    """Un evenement de claim sous forme de dict : le module n'exige pas la
    classe `ClaimEvent` de l'organe, il lit un mapping."""
    base = {"marker": "CLAIMED", "lane": LANE, "action": "open",
            "created_at": "2026-11-20T10:00:00Z"}
    base.update(champs)
    return base


# --- la PURETE, verifiee sur l'arbre syntaxique ---------------------------

IMPORTS_AUTORISES = {"__future__", "re", "typing"}
MODULES_INTERDITS = {
    "os", "subprocess", "sys", "time", "datetime", "socket", "requests",
    "urllib", "http", "logging", "pathlib", "shutil", "tempfile", "json",
    "sqlite3", "pickle", "ctypes", "multiprocessing",
}
APPELS_INTERDITS = {
    "print", "open", "input", "exec", "eval", "compile", "__import__",
    "breakpoint", "exit", "quit",
}


def _violations(source: str) -> list[str]:
    """Tout ce qui romprait la purete du module, lu sur l'AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine not in IMPORTS_AUTORISES:
                    fautes.append("import %s" % alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine not in IMPORTS_AUTORISES:
                fautes.append("import %s" % (noeud.module or "."))
        elif isinstance(noeud, ast.Call):
            called = noeud.func
            if isinstance(called, ast.Name) and called.id in APPELS_INTERDITS:
                fautes.append("appel %s()" % called.id)
        elif isinstance(noeud, ast.Attribute):
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append("acces %s.%s" % (noeud.value.id, noeud.attr))
    # Aucun effet de bord AU NIVEAU MODULE : le corps du module ne peut
    # porter que des definitions, des imports et des affectations.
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


def test_le_module_pur_n_importe_que_re_et_typing():
    """La frontiere tient par les IMPORTS : le module ne peut pas lire le
    disque sans importer un module de systeme de fichiers."""
    fautes = _violations(MODULE_PUR.read_text(encoding="utf-8"))
    assert not fautes, "le module pur n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_pur_n_importe_jamais_l_organe():
    """L'organe ne peut pas etre une dependance du module pur : ce serait
    une boucle (l'organe importe le module, le module importe l'organe).

    La regle porte sur les IMPORTS, lus sur l'AST : une mention de l'organe
    dans la prose du module est legitime (elle dit qui l'appelle), une
    importation ne l'est pas.
    """
    arbre = ast.parse(MODULE_PUR.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "claim_grammar" not in alias.name, (
                    "le module pur importe %s" % alias.name)
        if isinstance(noeud, ast.ImportFrom):
            assert "claim_grammar" not in (noeud.module or ""), (
                "le module pur importe %s" % noeud.module)


def test_le_detecteur_de_purete_mord():
    """TEMoin NEGATIF : le detecteur doit voir une faute quand il y en a une.
    Sans ce temoin, le test precedent ne distingue pas « une seule occurrence »
    de « detecteur aveugle »."""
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
    assert len(fautes) == 5, fautes
    assert "import subprocess" in fautes
    assert "appel open()" in fautes
    assert "appel print()" in fautes
    assert "acces subprocess.run" in fautes
    assert "effet au niveau module (ligne 7)" in fautes


def test_le_module_pur_ne_tient_aucun_etat():
    """Un module pur ne garde pas d'etat entre deux appels : la meme entree
    rend la meme sortie, et deux appels ne se contaminent pas."""
    mesures = Mesures(morts=[MORT])
    evenements = [evenement(paths=[MORT])]
    premier = cl.plan_claim_lint(evenements, 1, mesures)
    second = cl.plan_claim_lint(evenements, 1, mesures)
    assert premier == second
    assert len(premier) == 1


# --- la DECISION : le texte exact, cas par cas -----------------------------

def test_epic_wide_heritage_le_texte_exact():
    """Appelant qui n'a pas reduit : le comportement herite."""
    lignes = cl.plan_claim_lint([evenement()], 11112, Mesures())
    assert lignes == [
        "INFO: marqueur CLAIMED epic-wide (pas de clause paths:) -- il bloque "
        "toutes les autres lanes sur #11112 (lane myia-po-2024:CoursIA). "
        "Forme attendue : `[CLAIMED] lane <machine:workspace> -- paths: "
        "<g1>, <g2>` (cf. #11755)."
    ]


def test_epic_wide_avec_chemins_inferes_du_body():
    """#11755 : le chemin annonce en prose est SUGGERE, jamais re-classe."""
    corps = "Path : MyIA.AI.Notebooks/x.ipynb"
    lignes = cl.plan_claim_lint(
        [evenement(_body=corps)], 11114, Mesures())
    assert lignes == [
        "INFO: marqueur CLAIMED epic-wide (pas de clause paths:) -- il bloque "
        "toutes les autres lanes sur #11114 (lane myia-po-2024:CoursIA). ; "
        "chemin(s) inféré(s) du body : MyIA.AI.Notebooks/x.ipynb Forme attendue "
        ": `[CLAIMED] lane <machine:workspace> -- paths: <g1>, <g2>` "
        "(cf. #11755)."
    ]


def test_scope_hors_ligne_de_marqueur_le_warn_passe_en_tete():
    """#12072 : le signal ouvre la liste, l'INFO epic-wide la suit."""
    evenements = [evenement(scope_declared_off_marker=["Paths: scripts/x.py"])]
    lignes = cl.plan_claim_lint(evenements, 11140, Mesures())
    assert len(lignes) == 2
    assert lignes[0] == (
        "WARN: scope declare hors ligne de marqueur -- cette declaration "
        "n'est PAS lue (#12072) : 'Paths: scripts/x.py' "
        "(lane myia-po-2024:CoursIA). La clause paths: doit etre SUR la ligne "
        "du marqueur : `[CLAIMED] lane <machine:workspace> -- paths: <g1>, "
        "<g2>`."
    )
    assert lignes[1].startswith("INFO: marqueur CLAIMED epic-wide")


def test_epic_wide_supersede_le_texte_exact():
    """#12327 : un marqueur ecrase par un claim actif de la meme lane est
    une dette d'hygiene, pas un blocage."""
    legacy = evenement()
    actif = evenement(paths=[VIVANT])
    lignes = cl.plan_claim_lint(
        [legacy], 11120, Mesures(), active_claims={LANE: actif})
    assert lignes == [
        "INFO: marqueur CLAIMED epic-wide SUPERSEDED (lane "
        "myia-po-2024:CoursIA) -- un claim actif ulterieur de la meme lane "
        "tient le verrou (scope: ['scripts/check_lane_claim.py']). Sans effet "
        "sur le verdict. Hygiene: `[RELEASED]` l'ancien marqueur "
        "(cf. #12327)."
    ]


def test_epic_wide_hors_scope_ne_dit_pas_il_bloque():
    """#12327 : une lane absente du verdict ne bloque pas l'appelant."""
    lignes = cl.plan_claim_lint(
        [evenement()], 11130, Mesures(), others_verdict={}, my_lane=MOI)
    assert lignes == [
        "INFO: marqueur CLAIMED epic-wide (lane myia-po-2024:CoursIA) -- SANS "
        "effet sur #11130 (claim de la lane filtre par scope ou re-poste "
        "depuis). Forme attendue : `[CLAIMED] lane <machine:workspace> -- "
        "paths: <g1>, <g2>` (cf. #11755)."
    ]


def test_epic_wide_lane_egale_a_la_mienne_ne_dit_pas_sans_effet():
    """La lane de l'appelant n'est pas qualifiee par le verdict des autres."""
    lignes = cl.plan_claim_lint(
        [evenement()], 11131, Mesures(), others_verdict={}, my_lane=LANE)
    assert len(lignes) == 1
    assert "il bloque toutes les autres lanes" in lignes[0]


def test_glob_implausible_le_texte_exact():
    """Un glob qui n'est pas un chemin (prose) est signale comme suspect."""
    glob = "MonIA.AI.Notebooks/x.ipynb\u2014prose"
    lignes = cl.plan_claim_lint(
        [evenement(paths=[glob])], 11150, Mesures(morts=[glob]))
    assert lignes[0] == (
        "WARN: glob suspect (prose avalée ?) : "
        "\"MonIA.AI.Notebooks/x.ipynb\u2014prose\" (lane "
        "myia-po-2024:CoursIA)"
    )


def test_glob_resolu_le_texte_exact():
    """#26657 : un glob resolu n'est pas un glob mort -- le WARN desornerait
    une lane dont le perimetre est correct."""
    resolution = {"glob": MORT, "resolved_to": [VIVANT], "how": "PR #4242"}
    lignes = cl.plan_claim_lint(
        [evenement(paths=[MORT], scope_resolution=[resolution])],
        11160, Mesures(morts=[MORT]))
    assert lignes[0] == (
        "INFO: glob resolu : \"MyIA.AI.Notebooks/Compression/absent.ipynb\" -> "
        "scripts/check_lane_claim.py (lane myia-po-2024:CoursIA, PR #4242) -- "
        "l'organe resout ce perimetre ; le WARN porte sur le glob DECLARE, qui "
        "ne matche toujours rien (#26657)."
    )


def test_glob_mort_le_texte_exact():
    """Le glob mort, sur un marqueur VIVANT : le WARN parle."""
    lignes = cl.plan_claim_lint(
        [evenement(paths=[MORT])], 11170, Mesures(morts=[MORT]))
    assert lignes == [
        "WARN: glob sans correspondance : "
        "\"MyIA.AI.Notebooks/Compression/absent.ipynb\" (lane "
        "myia-po-2024:CoursIA)"
    ]


def test_glob_mort_virgule_manquante_le_warn_suit():
    """#13129 motif B : le glob qui ressemble a plusieurs chemins."""
    glob = "scripts/a.py scripts/b.py"
    mesures = Mesures(morts=[glob],
                      jetons={glob: ["scripts/a.py", "scripts/b.py"]})
    lignes = cl.plan_claim_lint([evenement(paths=[glob])], 11171, mesures)
    assert lignes == [
        "WARN: glob sans correspondance : \"scripts/a.py scripts/b.py\" (lane "
        "myia-po-2024:CoursIA)",
        "WARN: glob ressemble a plusieurs chemins separes par ESPACE au lieu "
        "d'une virgule : 'scripts/a.py', 'scripts/b.py'. Le parser n'a vu "
        "qu'un seul glob (motif B, #13129).",
    ]


def test_glob_mort_correction_proposee():
    """#13129 motifs A/C : le basename unique dans l'arbre propose le vrai
    chemin."""
    mesures = Mesures(morts=[UNIQUE],
                      corrections={UNIQUE: "lib/unique_target.py"})
    lignes = cl.plan_claim_lint([evenement(paths=[UNIQUE])], 11172, mesures)
    assert lignes == [
        "WARN: glob sans correspondance : \"src/unique_target.py\" (lane "
        "myia-po-2024:CoursIA)",
        "WARN: glob sans correspondance : \"src/unique_target.py\" -- did you "
        "mean 'lib/unique_target.py' ? (basename unique, #13129 motif A/C)",
    ]


def test_glob_mort_sur_marqueur_non_vivant_est_ride():
    """#28669 : le marqueur perime ne parle plus, mais l'organe DIT ce qu'il a
    tu -- une seule ligne, en fin de lint."""
    legacy = evenement(paths=[MORT])
    actif = evenement(paths=[VIVANT])
    lignes = cl.plan_claim_lint(
        [legacy], 11180, Mesures(morts=[MORT]), active_claims={LANE: actif})
    assert lignes == [
        "INFO: 1 glob(s) mort(s) porte(s) par des marqueurs NON ACTIFS, non "
        "signale(s) (1 superseded, 0 sans claim actif) -- le WARN ne parle que "
        "sur le claim actif de sa lane (#28669). Par lane : "
        "myia-po-2024:CoursIA: 1."
    ]


def test_marqueur_sans_lane_garde_son_warn():
    """Un marqueur sans lane ne peut pas etre prouve non actif : il garde son
    WARN."""
    lignes = cl.plan_claim_lint(
        [evenement(lane=None, paths=[MORT])], 11182,
        Mesures(morts=[MORT]),
        active_claims={AUTRE: evenement(paths=[VIVANT])})
    assert len(lignes) == 1
    assert lignes[0].startswith("WARN: glob sans correspondance")


def test_le_marqueur_de_fermeture_ne_parle_pas():
    """Un marqueur de fermeture porte une scope informative (#10419) : rien a
    dire."""
    lignes = cl.plan_claim_lint(
        [evenement(action="close", marker="RELEASED")], 11116, Mesures())
    assert lignes == []


def test_l_ordre_des_lignes_est_celui_des_evenements():
    """Deux evenements : les lignes suivent l'ordre des evenements, chaque
    evenement livrant ses lignes dans l'ordre de ses globs."""
    glob_prose = "MonIA.AI.Notebooks/x.ipynb\u2014prose"
    lignes = cl.plan_claim_lint(
        [evenement(paths=[glob_prose, MORT]),
         evenement(marker="OVERRIDE", lane=AUTRE, paths=[MORT])],
        11200, Mesures(morts=[glob_prose, MORT]))
    assert [ligne.split(":")[0] for ligne in lignes] == [
        "WARN", "WARN", "WARN", "WARN"]
    assert "glob suspect" in lignes[0]
    assert glob_prose in lignes[1]
    assert MORT in lignes[2]
    assert MORT in lignes[3]


def test_les_mesures_ne_sont_demandees_que_si_le_module_en_a_besoin():
    """Les mesures sont demandees A LA DEMANDE : l'organe ne calcule une
    correction que si le module la reclame (le contrat de la frontiere)."""
    mesures = Mesures(morts=[MORT])
    cl.plan_claim_lint([evenement(paths=[MORT])], 1, mesures)
    demandes = [nom for nom, _ in mesures.demandes]
    assert "is_dead" in demandes
    assert "correction" in demandes
    # Un glob VIVANT : on ne demande ni correction ni jetons.
    mesures2 = Mesures(morts=[])
    cl.plan_claim_lint([evenement(paths=[VIVANT])], 1, mesures2)
    assert [nom for nom, _ in mesures2.demandes] == ["is_dead"]


# --- le raccordement de l'organe ------------------------------------------

def test_l_organe_delegue_la_decision_au_module_pur(monkeypatch):
    """L'organe ne decide plus : il appelle le module pur."""
    vues = []

    def spy(*args, **kwargs):
        vues.append((args, kwargs))
        return []

    monkeypatch.setattr(cg, "plan_claim_lint", spy)
    cg._lint_claim_events([evenement()], 11112, tracked=[VIVANT])
    assert len(vues) == 1
    args, _ = vues[0]
    assert args[1] == 11112
    assert len(args) == 3


def test_l_organe_et_le_module_donnent_le_meme_texte(capsys):
    """Le raccordement : ce que l'organe ecrit sur stderr vient bien du
    module pur, mot pour mot."""
    evenements = [evenement(paths=[MORT])]
    mesures = Mesures(morts=[MORT])
    attendu = cl.plan_claim_lint(evenements, 11170, mesures)
    cg._lint_claim_events(evenements, 11170, tracked=[VIVANT])
    assert capsys.readouterr().err == "".join(ligne + "\n" for ligne in attendu)


def test_l_organe_n_emit_sur_stderr_que_les_lignes_decidees(capsys):
    """Rien d'autre sur stderr : le module decide, l'organe emet."""
    cg._lint_claim_events([evenement()], 11112, tracked=[VIVANT])
    capture = capsys.readouterr()
    assert capture.out == ""
    assert capture.err.count("\n") == 1
    assert capture.err.startswith("INFO: marqueur CLAIMED epic-wide")


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
