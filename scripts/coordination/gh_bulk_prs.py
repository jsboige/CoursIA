"""Normalisation des lignes de PR ouvertes pour `gh_bulk` (T1 de #26364).

Projection pure d'une page REST de PRs sur la forme interne du tapis :
champs de texte, numero, brouillon, fusion, branche et auteur. `gh_bulk`
la re-exporte ; la pagination et les lectures reseau restent dans `gh_bulk`.
"""
from __future__ import annotations

_PR_TEXTE = ("title", "body", "created_at", "updated_at")


def _pr_ligne(pr: dict) -> dict:
    """Une PR brute vers sa ligne interne (mêmes champs que l'ancienne voie)."""
    return {**{k: pr.get(k) or "" for k in _PR_TEXTE}, "number": pr["number"],
            "draft": bool(pr.get("draft")), "merged_at": pr.get("merged_at"),
            "head": (pr.get("head") or {}).get("ref") or "",
            "author": (pr.get("user") or {}).get("login") or ""}


def _normaliser_prs(chunk: list[dict]) -> list[dict]:
    """Une page brute vers ses lignes internes, dans l'ordre d'arrivee."""
    return [_pr_ligne(pr) for pr in chunk]
