#!/usr/bin/env python3
"""Perimetre du scan des jumeaux i18n (#4980) — extrait de la garde (#24143).

``check_i18n_siblings.py`` portait ce filtre dans son propre fichier et
franchissait le plafond de 800 lignes des scripts neufs (817 sur #31199). La
politique de perimetre est autonome : elle se lit et se teste seule, ici, et la
garde l'importe. Le sens de dependance est unique -- ce module ne connait pas la
garde, il n'en importe rien (aucun cycle, et un test de couture le verifie).
"""
from __future__ import annotations

from pathlib import Path

# Trees out of scope for the #4980 convention (vendored Mathlib, external lakes,
# third-party fixtures) — cf lean-i18n.md §Lean i18n "Hors scope".
EXCLUDE_PARTS = frozenset(
    {".lake", "_peters", "reference_docs", "agent_tests", ".git", ".claude",
     "node_modules", "foundry-lib"}
)

# Agent scratch (``<repo>/.tmp/``, gitignored by ``*.tmp``): never tracked, so
# never part of the repository that ``--all`` measures (#24143). A stray
# ``*_en.lean`` copy there counted as an ORPHAN and flipped ``--all`` to exit 1
# on a healthy ``main`` checkout. Skipped by the repo-wide scan ONLY, and only
# BELOW the scanned root: an explicit PATH argument stays literal (a scratch
# copy can still be measured on purpose), and a checkout itself stored under a
# ``.tmp`` component is not scratch.
SCRATCH_PARTS = frozenset({".tmp"})


def in_scratch(path: Path, root: Path) -> bool:
    """``path`` sits under a scratch directory INSIDE ``root``. Only the
    components below ``root`` count; a path that cannot be made relative to
    ``root`` is NOT scratch (the file stays in scope, i.e. the gate errs
    strict, never lax)."""
    try:
        rel = path.relative_to(root)
    except ValueError:
        return False
    return any(part in SCRATCH_PARTS for part in rel.parts)


def is_excluded(
    path: Path, repo_wide: bool = False, root: Path | None = None
) -> bool:
    """``path`` is out of the scan's scope. Vendored / third-party trees are
    always excluded; agent scratch is excluded on the repo-wide scan only
    (``repo_wide``), and only below the scanned ``root``."""
    if any(part in EXCLUDE_PARTS for part in path.parts):
        return True
    return repo_wide and root is not None and in_scratch(path, root)
