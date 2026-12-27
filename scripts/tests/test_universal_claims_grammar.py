#!/usr/bin/env python3
"""Témoins de grammaire de `universal_claims` (#32488, tranche 2).

Ces deux témoins vivent dans un fichier distinct de
`test_check_universal_claims_output.py` : ce dernier est au plus juste
sous le plafond des scripts neufs (800 lignes, `scripts/ci/script_size_ceilings.d/`),
et l'ajout des temoins ici l'aurait fait passer au-dessus.

Chaque temoin est DISCRIMINANT : il ne peut pas tomber que si la
GRAMMAIRE qu'il surveille est enfreinte. Les deux mutants concerns
(retrait de l'exclusion des lignes `|` dans `_md_sentences`, acceptation
de deux polarites identiques dans `extract_comparison_rows`) sont
rejoues a chaque changement de la grammaire.
"""
from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))
sys.path.insert(0, str(REPO_ROOT / "scripts"))

from universal_claims import (  # noqa: E402
    extract_comparison_rows,
    extract_quantifier_claims,
)


def test_une_ligne_de_table_quantifiee_ne_devient_pas_une_phrase() -> None:
    """Une ligne de table ne doit pas devenir une phrase.

    Le temoin precedent portait `| Evaluation | 0 erreurs |` : aucun
    quantificateur, donc le mutant (retrait de l'exclusion des lignes
    `|`) ne pouvait pas tomber. Ici la ligne porte un quantificateur.
    """
    table = (
        "| Aspect | Verdict | Note |\n"
        "|---|---|---|\n"
        "| Evaluation | aucune erreur | conforme |\n"
    )
    assert extract_quantifier_claims(table, 0) == []


def test_une_ligne_aux_poles_identiques_nest_pas_une_comparaison() -> None:
    """Deux poles identiques ne sont pas une comparaison.

    Aucune ligne aux poles egaux n'etait epinglee : le mutant
    (acceptation de deux polarites identiques) ne pouvait pas tomber.
    """
    table = (
        "| Critere | CBH | Version Space |\n"
        "|---------|-----|---------------|\n"
        "| Bruit | Robuste | Fiable |\n"
    )
    assert extract_comparison_rows(table, 0) == []


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
