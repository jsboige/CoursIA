"""Tests de la couche pure de verdict d'archivage (#26364, tranche T7).

Le module ``scripts/audit/distillation_archival_verdict.py`` sort de l'organe
``check_distillation_archival_order.py`` la decision mecanique : normalisation,
appariement des sources, dates, classement et tableau de rapport. Ces tests
verifient trois choses :

  - le COMPORTEMENT du module, branche par branche (tolerance de 180 s,
    priorite de la source absente, refus du fuseau implicite, repli par titre
    declare, plusieurs sources dont la plus tardive fait foi) ;
  - la PURETE de son arbre syntaxique : aucune lecture de fichier, aucun appel
    reseau, aucune ecriture, aucune lecture de l'horloge, aucune journalisation,
    aucun ``print`` ;
  - le fait que l'ORGANE ne redefinit pas une fonction deplacee : il la reexporte
    depuis le module, sans copie locale qui pourrait diverger.
"""
from __future__ import annotations

import ast
import importlib.util
import sys
from datetime import datetime
from pathlib import Path

import pytest

ICI = Path(__file__).resolve().parent
AUDIT_DIR = ICI.parent
SCRIPT = AUDIT_DIR / "check_distillation_archival_order.py"
MODULE = AUDIT_DIR / "distillation_archival_verdict.py"

if str(AUDIT_DIR) not in sys.path:
    sys.path.insert(0, str(AUDIT_DIR))

import distillation_archival_verdict as verdict  # noqa: E402


def _charger_organe():
    spec = importlib.util.spec_from_file_location("check_distillation_archival_order_t7", SCRIPT)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


org = _charger_organe()

FONCTIONS_DEPLACEES = (
    "normaliser",
    "jetons",
    "score_titre",
    "extraire_chemins_pdf",
    "_sans_suffixe",
    "_couverture",
    "resoudre_sources",
    "resoudre_source",
    "date_iso",
    "classer",
    "classer_sources",
    "_iso",
    "rendre_rapport",
)


# --------------------------------------------------------------------------
# Normalisation et appariement de titres
# --------------------------------------------------------------------------

def test_normaliser_retire_accents_et_unifie_les_separateurs():
    assert verdict.normaliser("Trèfle knots in algebraic geometry") == "trefle knots in algebraic geometry"
    assert verdict.normaliser("a-b_c.d") == "a b c d"
    assert verdict.normaliser("") == ""


def test_jetons_ignore_les_mots_trop_courts_et_les_connecteurs():
    jetons = verdict.jetons("The trefoil knots and a to of pdf")
    assert {"trefoil", "knots"} <= jetons
    assert not jetons & {"the", "and", "to", "of", "pdf", "a"}


def test_score_titre_est_asymetrique_et_borne():
    nom = "2026 - Michael and Kenta - Trefoil knots in algebraic geometry"
    assert verdict.score_titre(nom, "Trefoil knots in algebraic geometry") >= verdict.SEUIL_TITRE
    autre = "2026 - Sona Team et al - Sona Technical Report - arXiv 2608.11015"
    assert verdict.score_titre(autre, "Trefoil knots in algebraic geometry") < verdict.SEUIL_TITRE
    assert verdict.score_titre("n importe quoi", "") == 0.0


# --------------------------------------------------------------------------
# Chemins cites et resolution
# --------------------------------------------------------------------------

def test_extraire_chemins_pdf_garde_les_espaces_et_le_basename():
    chemins = verdict.extraire_chemins_pdf([
        "PDF archive `Hidden-Phenomena/2026 - Michael and Kenta - Trefoil knots.pdf` (31 p.)",
        "seconde mention `2026 - Michael and Kenta - Trefoil knots.pdf`",
        "chemin Windows `C:\\Users\\x\\Bibliographie IA\\Autre Papier.pdf`",
    ])
    assert chemins == [
        "2026 - Michael and Kenta - Trefoil knots.pdf",
        "Autre Papier.pdf",
    ]


def test_extraire_chemins_pdf_citation_nue_et_sans_pdf():
    nu = verdict.extraire_chemins_pdf(["voir Sona Technical Report - arXiv 2608.11015.pdf"])
    assert len(nu) == 1 and nu[0].endswith("2608.11015.pdf")
    assert verdict.extraire_chemins_pdf(["aucun fichier ici", ""]) == []
    assert verdict.extraire_chemins_pdf(["`.pdf` seule"]) == []


def test_sans_suffixe_et_couverture():
    assert verdict._sans_suffixe("Sona Technical Report.pdf") == "sona technical report"
    assert verdict._couverture(["a", "b"], {"a"}) == 0.5
    assert verdict._couverture([], {"a"}) == 0.0


def test_indexer_chemins_normalise_et_garde_le_premier():
    index = verdict.indexer_chemins([
        "MachineLearning/2026 - Sona Team et al - Sona Technical Report.pdf",
        "Autre/2026 - Sona Team et al - Sona Technical Report.pdf",
        Path("Hidden-Phenomena/2026 - Michael and Kenta - Trefoil knots.pdf"),
    ])
    assert len(index) == 2
    assert all(isinstance(chemin, Path) for chemin in index.values())
    assert "MachineLearning" in index["2026 sona team et al sona technical report"].parts


def _index():
    return {
        "2026 sona team et al sona technical report arxiv 2608 11015": Path(
            "MachineLearning/2026 - Sona Team et al - Sona Technical Report - arXiv 2608.11015.pdf"
        ),
        "2026 michael and kenta trefoil knots in algebraic geometry": Path(
            "Hidden-Phenomena/2026 - Michael and Kenta - Trefoil knots in algebraic geometry.pdf"
        ),
    }


def test_resoudre_sources_nom_cite_exact_puis_elide_puis_titre():
    index = _index()
    exact = verdict.resoudre_sources(
        index, ["MachineLearning/2026 - Sona Team et al - Sona Technical Report - arXiv 2608.11015.pdf"]
    )
    assert [s["methode"] for s in exact] == ["nom_cite"]
    assert exact[0]["score"] == 1.0

    elide = verdict.resoudre_sources(index, ["Sona Technical Report - arXiv 2608.11015.pdf"])
    assert elide and elide[0]["methode"] == "nom_cite"
    assert "Sona" in elide[0]["chemin"]

    titre = verdict.resoudre_sources(index, [], titre="Trefoil knots in algebraic geometry")
    assert titre and titre[0]["methode"] == "titre"
    assert titre[0]["score"] >= verdict.SEUIL_TITRE


def test_resoudre_sources_refuse_une_citation_trop_courte_et_rend_vide():
    index = _index()
    assert verdict.resoudre_sources(index, ["report.pdf"]) == []
    assert verdict.resoudre_sources(index, [], titre="Titre sans aucun rapport") == []


def test_resoudre_sources_rend_plusieurs_exactes_et_respecte_la_limite():
    index = _index()
    cites = [
        "MachineLearning/2026 - Sona Team et al - Sona Technical Report - arXiv 2608.11015.pdf",
        "Hidden-Phenomena/2026 - Michael and Kenta - Trefoil knots in algebraic geometry.pdf",
    ]
    assert len(verdict.resoudre_sources(index, cites)) == 2
    assert len(verdict.resoudre_sources(index, cites, limite=1)) == 1


def test_resoudre_source_declare_la_methode_d_absence():
    index = _index()
    trouvee = verdict.resoudre_source(index, ["Sona Technical Report - arXiv 2608.11015.pdf"])
    assert trouvee["trouvee"] is True and trouvee["methode"] == "nom_cite"

    par_titre = verdict.resoudre_source(index, [], titre="Trefoil knots in algebraic geometry")
    assert par_titre["trouvee"] is True and par_titre["methode"] == "titre"

    absente = verdict.resoudre_source(index, ["papier jamais depose.pdf"], titre="Titre sans rapport")
    assert absente["trouvee"] is False and absente["methode"] == "titre"
    assert absente["chemin"] is None and absente["score"] >= 0.0

    sans_rien = verdict.resoudre_source(index, [])
    assert sans_rien["trouvee"] is False and sans_rien["methode"] == "aucune"


# --------------------------------------------------------------------------
# Dates
# --------------------------------------------------------------------------

def test_date_iso_normalise_en_utc_et_refuse_le_fuseau_implicite():
    a = verdict.date_iso("2026-10-14T06:08Z")
    b = verdict.date_iso("2026-10-14T08:08+02:00")
    assert a == b
    assert verdict._iso(a) == "2026-10-14T06:08:00Z"
    assert verdict.date_iso("2026-10-14 06:08") is None
    assert verdict.date_iso("2026-10-14T06:08:00") is None
    assert verdict.date_iso("") is None
    assert verdict.date_iso("pas une date") is None
    assert verdict.date_iso("2026-13-45T99:99Z") is None


def test_iso_rend_none_pour_une_date_absente():
    assert verdict._iso(None) is None


# --------------------------------------------------------------------------
# Classement
# --------------------------------------------------------------------------

def _d(texte: str) -> datetime:
    return verdict.date_iso(texte)


def test_classer_les_branches_et_la_priorite_de_la_source_absente():
    t0 = _d("2026-10-14T05:46:00Z")
    assert verdict.classer(t0, _d("2026-10-14T06:08:00Z"), True) == verdict.ECART_ORDRE
    assert verdict.classer(_d("2026-10-18T17:08:00Z"), _d("2026-10-18T13:55:00Z"), True) == verdict.CONFORME
    assert verdict.classer(t0, _d("2026-10-14T06:08:00Z"), False) == verdict.SOURCE_ABSENTE
    assert verdict.classer(None, _d("2026-10-14T06:08:00Z"), True) == verdict.INDETERMINE
    assert verdict.classer(t0, None, True) == verdict.INDETERMINE


def test_classer_tolerance_borne_incluse_puis_depassee_et_configurable():
    assert verdict.classer(_d("2026-10-14T06:07:58Z"), _d("2026-10-14T06:08:10Z"), True) == verdict.CONFORME
    assert verdict.classer(_d("2026-10-14T06:05:00Z"), _d("2026-10-14T06:08:00Z"), True) == verdict.CONFORME
    assert verdict.classer(_d("2026-10-14T06:04:59Z"), _d("2026-10-14T06:08:00Z"), True) == verdict.ECART_ORDRE
    assert verdict.classer(
        _d("2026-10-14T05:46:00Z"), _d("2026-10-14T06:08:00Z"), True, tolerance_s=3600
    ) == verdict.CONFORME
    naive = datetime(2026, 10, 14, 5, 46)
    assert verdict.classer(naive, _d("2026-10-14T06:08:00Z"), True) == verdict.ECART_ORDRE


def test_classer_sources_la_plus_tardive_fait_foi():
    commit = _d("2026-10-14T12:00:00Z")
    assert verdict.classer_sources(commit, []) == verdict.SOURCE_ABSENTE
    assert verdict.classer_sources(commit, [
        (_d("2026-10-13T10:00:00Z"), "commentaire"),
        (_d("2026-10-14T09:00:00Z"), "ctime"),
    ]) == verdict.CONFORME
    assert verdict.classer_sources(commit, [
        (_d("2026-10-13T10:00:00Z"), "commentaire"),
        (_d("2026-10-15T09:00:00Z"), "ctime"),
    ]) == verdict.ECART_ORDRE
    assert verdict.classer_sources(commit, [
        (_d("2026-10-13T10:00:00Z"), "commentaire"),
        (None, "aucune"),
    ]) == verdict.INDETERMINE
    assert verdict.classer_sources(commit, [
        (_d("2026-10-15T09:00:00Z"), "ctime"),
        (None, "aucune"),
    ]) == verdict.ECART_ORDRE
    assert verdict.classer_sources(commit, [(None, "aucune")]) == verdict.INDETERMINE


# --------------------------------------------------------------------------
# Rapport
# --------------------------------------------------------------------------

class _Source:
    def __init__(self, sources):
        self.sources = sources

    @property
    def source(self):
        if self.sources:
            return {"trouvee": True, **self.sources[0]}
        return {"trouvee": False, "methode": "aucune", "chemin": None, "score": 0.0}


def test_rendre_rapport_compte_trie_et_nomme_les_sources():
    classe = type("M", (_Source,), {})
    m_absente = classe([])
    m_absente.pr, m_absente.issue = 1, 1
    m_absente.verdict = verdict.SOURCE_ABSENTE
    m_absente.premier_commit = None
    m_absente.archivage = None
    m_absente.archivage_provenance = "aucune"
    m_absente.origine_source = "aucune"
    m_deux = classe([
        {"chemin": "dossier/Un Papier.pdf"},
        {"chemin": "dossier/Deux Papier.pdf"},
    ])
    m_deux.pr, m_deux.issue = 2, 2
    m_deux.verdict = verdict.ECART_ORDRE
    m_deux.premier_commit = _d("2026-10-14T05:46:00Z")
    m_deux.archivage = _d("2026-10-14T06:08:00Z")
    m_deux.archivage_provenance = "commentaire"
    m_deux.origine_source = "livrable"
    rapport = verdict.rendre_rapport([m_deux, m_absente])
    assert "paires mesurees : 2" in rapport
    assert "SOURCE_ABSENTE 1" in rapport and "ECART_ORDRE 1" in rapport
    assert rapport.index("#1") < rapport.index("#2")
    assert "2 papiers : Un Papier.pdf ; Deux Papier.pdf" in rapport
    assert "— (aucune, score 0.0)" in rapport
    assert "paires mesurees : 0" in verdict.rendre_rapport([])


# --------------------------------------------------------------------------
# Purete du module (controle sur l'arbre syntaxique)
# --------------------------------------------------------------------------

IMPORTS_INTERDITS = {
    "os", "sys", "subprocess", "socket", "urllib", "http", "requests",
    "logging", "time", "shutil", "tempfile", "glob", "io",
}

APPELS_INTERDITS = {"open", "print", "input", "eval", "exec", "compile", "__import__"}

ATTRIBUTS_INTERDITS = {
    "read_text", "read_bytes", "write_text", "write_bytes", "rglob", "glob",
    "iterdir", "walk", "listdir", "is_dir", "is_file", "exists", "stat",
    "mkdir", "unlink", "touch", "rename", "resolve", "open",
}


def test_le_module_ne_contient_aucun_acces_au_systeme_ni_a_l_horloge():
    arbre = ast.parse(MODULE.read_text(encoding="utf-8"))
    problemes: list[str] = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in IMPORTS_INTERDITS:
                    problemes.append(f"import interdit : {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            module = (noeud.module or "").split(".")[0]
            if module in IMPORTS_INTERDITS:
                problemes.append(f"import interdit : {noeud.module}")
        elif isinstance(noeud, ast.Call):
            if isinstance(noeud.func, ast.Name) and noeud.func.id in APPELS_INTERDITS:
                problemes.append(f"appel interdit : {noeud.func.id}")
            if isinstance(noeud.func, ast.Attribute):
                nom = noeud.func.attr
                if nom in ATTRIBUTS_INTERDITS:
                    problemes.append(f"attribut interdit : .{nom}")
                if nom in {"now", "today", "utcnow"}:
                    problemes.append(f"lecture d'horloge interdite : .{nom}")
    assert not problemes, "\n".join(sorted(set(problemes)))


def test_le_module_n_a_pas_de_point_d_entree_ni_de_sortie():
    arbre = ast.parse(MODULE.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call) and isinstance(noeud.func, ast.Attribute):
            if noeud.func.attr in {"exit", "argv"}:
                raise AssertionError("le module ne doit pas lire argv ni sortir")
    assert not any(
        isinstance(noeud, ast.If)
        and isinstance(noeud.test, ast.Compare)
        and isinstance(noeud.test.left, ast.Name)
        and noeud.test.left.id == "__name__"
        for noeud in ast.walk(arbre)
    )


# --------------------------------------------------------------------------
# L'organe reexporte sans redefinir
# --------------------------------------------------------------------------

def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    arbre = ast.parse(SCRIPT.read_text(encoding="utf-8"))
    definies = {
        noeud.name
        for noeud in ast.walk(arbre)
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
    }
    redefinies = sorted(definies & set(FONCTIONS_DEPLACEES))
    assert not redefinies, (
        "l'organe redefinit des fonctions deplacees dans le module pur : "
        + ", ".join(redefinies)
    )


def test_l_organe_expose_les_memes_objets_que_le_module():
    for nom in FONCTIONS_DEPLACEES:
        assert getattr(org, nom) is getattr(verdict, nom), nom
    for nom in ("TOLERANCE_S", "SEUIL_TITRE", "CONFORME", "ECART_ORDRE",
                "SOURCE_ABSENTE", "INDETERMINE", "UMBRELLE", "MAX_SOURCES_LIVRABLE"):
        assert getattr(org, nom) == getattr(verdict, nom), nom


def test_l_organe_garde_indexer_gisement_comme_adaptateur_disque():
    # La fonction impure reste dans l'organe, et son coeur pur est dans le module.
    assert callable(org.indexer_gisement)
    assert org.indexer_gisement.__module__ == org.__name__
    assert callable(verdict.indexer_chemins)
