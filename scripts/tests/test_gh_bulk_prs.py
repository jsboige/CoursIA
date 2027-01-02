"""Tests de `coordination/gh_bulk_prs.py` (extrait de `gh_bulk`, T1 #26364).

Projection pure d'une page REST de PRs : champs de texte par defaut vide,
brouillon, fusion, branche et auteur -- meme forme que l'ancienne voie.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import gh_bulk, gh_bulk_prs as bp


def test_pr_complete():
    pr = {"number": 12, "title": "Titre", "body": "Corps", "created_at": "2026-12-01T00:00:00Z",
          "updated_at": "2026-12-02T00:00:00Z", "draft": True, "merged_at": "2026-12-03T00:00:00Z",
          "head": {"ref": "feature/x"}, "user": {"login": "lane"}}
    assert bp._pr_ligne(pr) == {
        "title": "Titre", "body": "Corps", "created_at": "2026-12-01T00:00:00Z",
        "updated_at": "2026-12-02T00:00:00Z", "number": 12, "draft": True,
        "merged_at": "2026-12-03T00:00:00Z", "head": "feature/x", "author": "lane"}


def test_pr_minimale_defauts_vides():
    assert bp._pr_ligne({"number": 1}) == {
        "title": "", "body": "", "created_at": "", "updated_at": "", "number": 1,
        "draft": False, "merged_at": None, "head": "", "author": ""}


def test_pr_champs_null_nuls():
    ligne = bp._pr_ligne({"number": 2, "title": None, "head": None, "user": None})
    assert ligne["title"] == "" and ligne["head"] == "" and ligne["author"] == ""


def test_normaliser_preserve_l_ordre():
    lignes = bp._normaliser_prs([{"number": 3}, {"number": 1}])
    assert [l["number"] for l in lignes] == [3, 1]


def test_adresse_historique_gh_bulk():
    assert gh_bulk._normaliser_prs is bp._normaliser_prs
