"""Le grand tapis des portages Rust (#32251) -- ce que ses tests prouvent.

L'organe (`scripts/coordination/rust_tapis.py`) rend une table par page. Les
tests ci-dessous sont **purs** : aucun appel reseau, aucun `gh`, aucun
`git ls-files` sur le depot pour les cas de fond -- les entrees sont
construites a la main. Le seul test qui lit le depot verifie un
**invariant** (pas un compte fige) : une page du pool a son jumeau C# et n'a
pas de jumeau Rust.

Ce qui est prouve :

- le pool ne garde que les jumeaux C# **sans** jumeau Rust, et trouve le
  carnet Python de la meme cle ;
- la station d'une page vient du trace (#26510, commentaire 7727130907) et
  une serie **non nommee** n'est pas classee d'office ;
- une clause `paths:` couvre la page qu'elle nomme, et rien d'autre ;
- le reducteur de claims reproduit le protocole : `[CLAIMED]` et
  `[CLAIMED-AMEND]` ouvrent, les autres marqueurs ferment ;
- les trois signaux de claim (perime, absent, double) se calculent ;
- les colonnes de contenu valent « a qualifier » tant que #32250 n'a pas
  livre : aucune crate n'est devinee.
"""
from __future__ import annotations

import datetime
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from coordination import rust_tapis as rt  # noqa: E402

RACINE = "MyIA.AI.Notebooks/"

MAINTENANT = datetime.datetime(2026, 12, 15, 10, 0, tzinfo=datetime.timezone.utc)


def _tracked(*noms: str) -> list[str]:
    """Une liste de fichiers suivis, avec la racine des carnets."""
    return [RACINE + nom for nom in noms]


# --------------------------------------------------------------------------
# Le pool
# --------------------------------------------------------------------------

def test_le_pool_ne_garde_que_les_c_sans_rust() -> None:
    suivis = _tracked(
        "Sudoku/Sudoku-01-Backtracking-CSharp.ipynb",
        "Sudoku/Sudoku-01-Backtracking-Rust.ipynb",
        "Sudoku/Sudoku-02-DancingLinks-CSharp.ipynb",
        "Sudoku/Sudoku-02-DancingLinks-Python.ipynb",
        "Sudoku/Sudoku-03-Genetic-Python.ipynb",
    )
    pages = rt.pool_pages(suivis)
    noms = sorted(p.nom for p in pages)
    # Sudoku-01 a deja son jumeau Rust : il est exclu du pool.
    assert noms == ["Sudoku-02-DancingLinks"]
    # Le carnet Python de la meme cle est trouve ; sa page n'a pas de jumeau
    # C# et n'entre donc pas dans le pool.
    danse = next(p for p in pages if p.nom == "Sudoku-02-DancingLinks")
    assert danse.chemin_python.endswith("Sudoku-02-DancingLinks-Python.ipynb")
    assert danse.chemin_rust.endswith("Sudoku-02-DancingLinks-Rust.ipynb")
    assert danse.chemin_csharp.endswith("Sudoku-02-DancingLinks-CSharp.ipynb")
    assert rt.pool_pages(_tracked("X/Y-CSharp.ipynb"))[0].chemin_python is None


def test_le_pool_du_depot_est_coherent() -> None:
    """Invariant sur l'arbre reel : le pool est une partition des C#.

    Le compte n'est pas fige (le depot evolue) : ce qui est verifie, c'est
    que chaque page du pool porte un jumeau C# et **pas** de jumeau Rust.
    """
    racine = Path(__file__).resolve().parents[3]
    suivis = rt._fichiers_tracked(str(racine))
    pages = rt.pool_pages(suivis)
    assert pages, "le depot porte des jumeaux C#"
    for page in pages:
        assert page.chemin_csharp.endswith("-CSharp.ipynb")
        assert page.chemin_csharp in suivis
        assert page.chemin_rust not in suivis
        assert page.chemin_csharp.replace("-CSharp.ipynb", "-Rust.ipynb") \
            == page.chemin_rust


# --------------------------------------------------------------------------
# Le chemin des stations
# --------------------------------------------------------------------------

@pytest.mark.parametrize("chemin, station", [
    ("Sudoku/Sudoku-01-Backtracking-CSharp.ipynb", 1),
    ("Search/Part1-Foundations/Search-01-CSharp.ipynb", 2),
    ("Search/Part2-CSP/CSP-01-CSharp.ipynb", 2),
    ("Search/Part3-Cas-pratiques/X-CSharp.ipynb", 5),
    ("Search/Part5-Frontieres/X-CSharp.ipynb", 5),
    ("GameTheory/GameTheory-04-NashEquilibrium-CSharp.ipynb", 3),
    ("GameTheory/SocialChoice/ChoixSocial-01-CSharp.ipynb", 3),
    ("SymbolicAI/SolveursSMT/SMT-01-CSharp.ipynb", 4),
    ("SymbolicAI/Tweety/Tweety-01-CSharp.ipynb", 4),
    ("ML/DataScienceWithAgents/02-ML-Cours/X-CSharp.ipynb", 6),
    ("ML/ApprentissageParRenforcement/RL-01-X-CSharp.ipynb", 6),
    ("Probas/DecisionTheory/X-CSharp.ipynb", 6),
    ("SciencesCalcul/Informatique/Cryptography/X-CSharp.ipynb", 7),
    ("SciencesCalcul/Physique/X-CSharp.ipynb", 7),
    # trace precise le 15/12 10:00Z : les trois series qui n'etaient pas
    # nommees sont ecrites dans leur station (7, 5, 4).
    ("SciencesCalcul/Droit/X-CSharp.ipynb", 7),
    ("Search/Part4-Metaheuristics/X-CSharp.ipynb", 5),
    ("SymbolicAI/SymPy/X-CSharp.ipynb", 4),
])
def test_la_station_vient_du_trace(chemin: str, station: int) -> None:
    assert rt._station_de(chemin) == station


@pytest.mark.parametrize("chemin", [
    "IIT/ICT-Series/X-CSharp.ipynb",
    "SymbolicAI/Lean/Analyse/X-CSharp.ipynb",
    "GenAI/Texte/X-CSharp.ipynb",
    "ML/ML.Net/X-CSharp.ipynb",
    "NLP/01-X-CSharp.ipynb",
    "QuantConnect/CSharp/X-CSharp.ipynb",
])
def test_une_serie_non_nommee_n_est_pas_classee(chemin: str) -> None:
    assert rt._station_de(chemin) is None


def test_la_serie_prend_deux_segments() -> None:
    assert rt._serie_de("GameTheory/SocialChoice/X-CSharp.ipynb") \
        == "GameTheory/SocialChoice"
    assert rt._serie_de("GameTheory/GameTheory-04-CSharp.ipynb") == "GameTheory"
    assert rt._serie_de("Sudoku/Sudoku-01-CSharp.ipynb") == "Sudoku"


# --------------------------------------------------------------------------
# Les claims
# --------------------------------------------------------------------------

def _page(nom: str, serie: str = "Sudoku") -> rt.Page:
    return rt.Page(
        station=1, serie=serie, nom=nom,
        chemin_csharp=f"{RACINE}{serie}/{nom}-CSharp.ipynb",
        chemin_python=f"{RACINE}{serie}/{nom}-Python.ipynb",
        chemin_rust=f"{RACINE}{serie}/{nom}-Rust.ipynb",
    )


def test_une_clause_paths_couvre_la_page_nommee() -> None:
    page = _page("Sudoku-01-Backtracking")
    claim = rt.Claim(
        lane="myia-ai-01:CoursIA-2", issue=32244, marker="CLAIMED",
        created_at="2026-12-15T08:00:00Z",
        paths=(f"{RACINE}Sudoku/Sudoku-01-Backtracking-Rust.ipynb",),
    )
    assert rt._couvre(claim, page)
    assert not rt._couvre(claim, _page("Sudoku-02-DancingLinks"))


def test_un_glob_de_dossier_couvre_son_contenu() -> None:
    page = _page("Sudoku-01-Backtracking")
    claim = rt.Claim(
        lane="lane", issue=32244, marker="CLAIMED", created_at="2026-12-15T08:00:00Z",
        paths=(f"{RACINE}Sudoku/**",),
    )
    assert rt._couvre(claim, page)


def test_le_reducteur_ferme_une_claim() -> None:
    claims = [
        rt.Claim(lane="lane-a", issue=1, marker="CLAIMED",
                 created_at="2026-12-15T08:00:00Z", paths=("a",)),
        rt.Claim(lane="lane-a", issue=1, marker="RELEASED",
                 created_at="2026-12-15T09:00:00Z", paths=None, action="close"),
    ]
    assert rt.claims_actifs(claims) == {}


def test_le_reducteur_remplace_le_perimetre_par_un_amend() -> None:
    claims = [
        rt.Claim(lane="lane-a", issue=1, marker="CLAIMED",
                 created_at="2026-12-15T08:00:00Z", paths=("a",)),
        rt.Claim(lane="lane-a", issue=1, marker="CLAIMED-AMEND",
                 created_at="2026-12-15T09:00:00Z", paths=("b",)),
    ]
    actifs = rt.claims_actifs(claims)
    assert list(actifs) == ["lane-a"]
    assert actifs["lane-a"].paths == ("b",)


def test_une_lane_sans_nom_de_lane_n_est_pas_devinee() -> None:
    claims = [rt.Claim(lane="(non attribuee)", issue=1, marker="CLAIMED",
                       created_at="2026-12-15T08:00:00Z", paths=("a",))]
    assert "(non attribuee)" in rt.claims_actifs(claims)


def test_le_lecteur_de_claim_est_celui_du_protocole() -> None:
    """Le claim est lu par le parseur officiel, clause `paths:` comprise."""
    from check_lane_claim import _parse_claim_events  # noqa: PLC0415

    commentaire = {
        "body": "[CLAIMED] lane myia-ai-01:CoursIA-2 -- paths: "
                "MyIA.AI.Notebooks/Sudoku/Sudoku-08-Rust.ipynb",
        "author": {"login": "jsboige"},
        "createdAt": "2026-12-15T08:00:00Z",
        "url": "https://example.invalid/c/1",
    }
    ev = _parse_claim_events(commentaire)[0]
    assert ev.lane == "myia-ai-01:CoursIA-2"
    assert ev.paths == ["MyIA.AI.Notebooks/Sudoku/Sudoku-08-Rust.ipynb"]
    assert ev.is_open


# --------------------------------------------------------------------------
# L'etat d'une page et les signaux
# --------------------------------------------------------------------------

def test_un_claim_perime_sans_pr_est_signale() -> None:
    page = _page("Sudoku-08-HumanStrategies")
    claims = {"lane-a": rt.Claim(
        lane="lane-a", issue=32244, marker="CLAIMED",
        created_at="2026-12-10T08:00:00Z",  # 5 jours
        paths=(page.chemin_rust,),
    )}
    ligne = rt.etat_de_page(page, [], claims, {}, MAINTENANT, {})
    assert ligne.etat == "claim perime"
    assert any("claim sans PR depuis" in note for note in ligne.notes)


def test_un_claim_recent_sans_pr_ne_perime_pas() -> None:
    page = _page("Sudoku-08-HumanStrategies")
    claims = {"lane-a": rt.Claim(
        lane="lane-a", issue=32244, marker="CLAIMED",
        created_at="2026-12-15T06:00:00Z",
        paths=(page.chemin_rust,),
    )}
    ligne = rt.etat_de_page(page, [], claims, {}, MAINTENANT, {})
    assert ligne.etat != "claim perime"


def test_une_page_portee_sans_claim_est_signalee() -> None:
    page = _page("Sudoku-08-HumanStrategies")
    prs = {page.chemin_rust: [{"number": 32260, "title": "Add Rust", "head": {}}]}
    ligne = rt.etat_de_page(page, [], {}, prs, MAINTENANT, {})
    assert ligne.etat == "portee sans claim"
    assert ligne.pr == "#32260"


def test_deux_lanes_sur_une_meme_page_sont_un_double() -> None:
    page = _page("Sudoku-08-HumanStrategies")
    claims = {
        "lane-a": rt.Claim(lane="lane-a", issue=32244, marker="CLAIMED",
                           created_at="2026-12-15T06:00:00Z", paths=(page.chemin_rust,)),
        "lane-b": rt.Claim(lane="lane-b", issue=32244, marker="CLAIMED",
                           created_at="2026-12-15T07:00:00Z", paths=(page.chemin_rust,)),
    }
    ligne = rt.etat_de_page(page, [], claims, {}, MAINTENANT, {})
    doubles = rt.detecter_doubles([ligne], claims)
    assert doubles and doubles[0]["page"] == page.chemin_rust
    assert doubles[0]["lanes"] == ["lane-a", "lane-b"]


def test_la_spec_et_le_specifieur_sortent_du_corps_de_l_issue() -> None:
    issue = {
        "number": 32252,
        "title": "Spec portage Rust -- Complexity-06c ClassicalAtHeart (lot Rust std · Informatique)",
        "body": ("**Statut : [SPEC-DRAFT]**\n"
                 "Grain: portage-rust/Informatique -- lane myia-ai-01:vllm\n"
                 "amorce compilee sous evcxr 1.100.0\n"),
    }
    assert rt._specifieur(issue) == "myia-ai-01:vllm"
    statut = rt._statut_spec(issue)
    assert "SPEC-DRAFT" in statut
    assert rt._amorce(issue) == "oui"


def test_l_amorce_executee_est_une_colonne_a_trois_valeurs() -> None:
    """`oui` / `non` / `a qualifier` : jamais deux etats pour la meme porte."""
    executee = {"body": "amorce compilee sous evcxr 1.100.0\n"}
    ecrite = {"body": "amorce ecrite, pas encore executee\n"}
    silencieuse = {"body": "**Statut : [SPEC-DRAFT]**\n"}
    assert rt._amorce(executee) == "oui"
    assert rt._amorce(ecrite) == "non"
    assert rt._amorce(silencieuse) == rt.A_QUALIFIER


def test_le_tableau_a_la_colonne_amorce_executee() -> None:
    page = _page("Sudoku-08-HumanStrategies")
    ligne = rt.Ligne(page=page, amorce="oui")
    tableau = rt.table_station(1, [ligne])
    entete = tableau.splitlines()[2]
    assert "Amorce executee" in entete
    assert "| oui |" in tableau


def test_une_issue_de_spec_est_rattachee_a_sa_page() -> None:
    issues = [{
        "number": 32252,
        "title": "Spec portage Rust -- Complexity-06c ClassicalAtHeart (lot Rust std · Informatique)",
        "body": "",
    }]
    page = rt.Page(
        station=7, serie="SciencesCalcul/Informatique", nom="Complexity-06c-ClassicalAtHeart",
        chemin_csharp=f"{RACINE}SciencesCalcul/Informatique/Complexity/Complexity-06c-ClassicalAtHeart-CSharp.ipynb",
        chemin_python=None,
        chemin_rust=f"{RACINE}SciencesCalcul/Informatique/Complexity/Complexity-06c-ClassicalAtHeart-Rust.ipynb",
    )
    assert rt._issue_de_page(issues, page) is not None
    # Une page dont le titre ne correspond pas a aucun titre d'issue reste
    # « a specifier » plutot que rattachee au hasard.
    autre = rt.Page(
        station=1, serie="Sudoku", nom="Sudoku-22-SymmetryDistribution",
        chemin_csharp=f"{RACINE}Sudoku/Sudoku-22-SymmetryDistribution-CSharp.ipynb",
        chemin_python=None,
        chemin_rust=f"{RACINE}Sudoku/Sudoku-22-SymmetryDistribution-Rust.ipynb",
    )
    assert rt._issue_de_page(issues, autre) is None


# --------------------------------------------------------------------------
# Le rendu
# --------------------------------------------------------------------------

def test_le_tableau_a_une_ligne_par_page() -> None:
    page = _page("Sudoku-08-HumanStrategies")
    ligne = rt.etat_de_page(page, [], {}, {}, MAINTENANT, {})
    table = rt.table_station(1, [ligne])
    lignes = [ligne for ligne in table.splitlines() if ligne.startswith("|")]
    assert len(lignes) == 3  # entete, separateur, une page
    assert "Sudoku-08-HumanStrategies" in table
    assert rt.A_QUALIFIER in table


def test_les_colonnes_de_contenu_valent_a_qualifier() -> None:
    """Aucune crate devinee tant que #32250 n'a pas livre."""
    page = _page("Sudoku-08-HumanStrategies")
    ligne = rt.etat_de_page(page, [], {}, {}, MAINTENANT, {})
    assert ligne.cible == rt.A_QUALIFIER
    corps = rt.corps_station(1, [ligne], 32244)
    assert rt.A_QUALIFIER in corps
    assert rt.MARQUEUR_STATION.format(numero=1) in corps
    assert rt.FIN_STATION.format(numero=1) in corps
    assert "32244" in corps


def test_le_commentaire_de_synthese_publie_les_signaux() -> None:
    page = _page("Sudoku-08-HumanStrategies")
    ligne = rt.etat_de_page(page, [], {}, {}, MAINTENANT, {})
    corps = rt.corps_synthese({1: [ligne]}, rt.signaux([ligne], MAINTENANT),
                               [ligne], MAINTENANT)
    assert rt.MARQUEUR_SYNTHESE in corps
    assert rt.FIN_SYNTHESE in corps
    assert "Signaux de claim" in corps
    assert str(rt.ISSUE_QUALIFICATION) in corps


def test_une_cellule_ne_casse_pas_le_tableau() -> None:
    assert "|" not in rt._cellule("a | b")
    assert rt._cellule("") == "-"
