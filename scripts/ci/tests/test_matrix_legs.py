#!/usr/bin/env python3
"""Tests de `scripts/ci/matrix_legs.py` (#29389).

Le suffixe de matrice est le mecanisme qui permet aux organes de lire le
plafond declare d'une jambe de matrice (`Scripts Tests (CPU) (1)`). Ces
tests verrouillent les deux discrimination qui comptent :

- un groupe **non numerique** (`(CPU)`, `(ubuntu-latest)`) fait partie du
  nom du job, pas de la matrice ;
- un nom observe qui ne correspond a aucun job declare ne recoit **aucun**
  plafond (fail-CLOSED).
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]

_spec = importlib.util.spec_from_file_location(
    "matrix_legs", REPO_ROOT / "scripts" / "ci" / "matrix_legs.py"
)
assert _spec and _spec.loader
mod = importlib.util.module_from_spec(_spec)
sys.modules["matrix_legs"] = mod
_spec.loader.exec_module(mod)

base_leg_name = mod.base_leg_name
leg_matches = mod.leg_matches
resolve_declared_limit = mod.resolve_declared_limit


def test_base_leg_name_strips_numeric_suffix():
    assert base_leg_name("Scripts Tests (CPU) (1)") == "Scripts Tests (CPU)"
    assert base_leg_name("Scripts Tests (CPU) (2)") == "Scripts Tests (CPU)"
    assert base_leg_name("Scripts Tests (CPU) (1, 2)") == "Scripts Tests (CPU)"


def test_base_leg_name_keeps_non_numeric_group():
    # `(CPU)` n'est PAS un suffixe de matrice : c'est une partie du nom.
    assert base_leg_name("Scripts Tests (CPU)") == "Scripts Tests (CPU)"
    assert base_leg_name("build (ubuntu-latest)") == "build (ubuntu-latest)"


def test_base_leg_name_of_empty():
    assert base_leg_name(None) == ""
    assert base_leg_name("") == ""


def test_leg_matches_exact_and_matrix():
    assert leg_matches("Scripts Tests (CPU)", "Scripts Tests (CPU)")
    assert leg_matches("Scripts Tests (CPU) (1)", "Scripts Tests (CPU)")
    assert leg_matches("Scripts Tests (CPU) (2)", "Scripts Tests (CPU)")


def test_leg_matches_rejects_other_job():
    assert not leg_matches("ADK runtime contracts (18)", "Scripts Tests (CPU)")
    assert not leg_matches(None, "Scripts Tests (CPU)")
    assert not leg_matches("Scripts Tests (CPU)", None)


def test_resolve_declared_limit_prefers_the_exact_name():
    limits = {"Scripts Tests (CPU)": 44, "Scripts Tests (CPU) (1)": 20}
    assert resolve_declared_limit("Scripts Tests (CPU) (1)", limits) == 20
    assert resolve_declared_limit("Scripts Tests (CPU)", limits) == 44


def test_resolve_declared_limit_falls_back_to_the_base():
    limits = {"Scripts Tests (CPU)": 44}
    assert resolve_declared_limit("Scripts Tests (CPU) (2)", limits) == 44


def test_resolve_declared_limit_is_fail_closed():
    # Aucun plafond devine : un nom inconnu ne recoit rien.
    assert resolve_declared_limit("ADK runtime contracts (18)", {"Scripts Tests (CPU)": 44}) is None
    assert resolve_declared_limit(None, {"Scripts Tests (CPU)": 44}) is None


# --- jambes jugees par un lot (#25510) --------------------------------------------------

_JAMAIS_CONCLU = {"cancelled", "timed_out"}
_LOT_VERT = {"name": mod.CONTEXTE_DU_LOT, "conclusion": "success", "auteur": mod.COORDINATEUR}
_ANNULEE = {"name": "Scripts Tests (CPU) (2)", "conclusion": "cancelled"}


def _filtrer(*checks: dict) -> list[dict]:
    return mod.sans_jambes_jugees_par_le_lot(list(checks), _JAMAIS_CONCLU, lambda _: None)


def test_un_lot_vert_remplace_la_jambe_annulee():
    autre = {"name": "PR gate", "conclusion": "failure"}
    assert _filtrer(_LOT_VERT, _ANNULEE, autre) == [_LOT_VERT, autre]


def test_sans_lot_vert_la_jambe_annulee_reste():
    for lot in ([], [{**_LOT_VERT, "conclusion": "failure"}], [{**_LOT_VERT, "conclusion": None}]):
        assert _filtrer(*lot, _ANNULEE) == [*lot, _ANNULEE]


def test_le_lot_ne_blanchit_ni_un_rouge_ni_une_attente_ni_un_autre_job():
    gardes = [{"name": "Scripts Tests (CPU) (1)", "conclusion": "failure"},
              {"name": "qc-mcp-lite suite (113)", "conclusion": None},
              {"name": "Always-on guards", "conclusion": "cancelled"}]
    assert _filtrer(_LOT_VERT, *gardes) == [_LOT_VERT, *gardes]


# --- #33864 (point 2) : le statut du lot n'est cru que s'il est du coordinateur ----

def test_un_lot_pose_par_un_autre_auteur_ne_blanchit_pas_la_jambe():
    """Un statut du contexte du lot pose par un tiers ne vaut rien.

    Le controle est celui de `lot_reel.statut_du_lot` : seul le COORDINATEUR
    fait foi. Sans ce controle, une jambe annulee -- une suite lourde qui
    n'a rien mesure -- passait la porte sur un statut forge.
    """
    forge = {"name": mod.CONTEXTE_DU_LOT, "conclusion": "success", "auteur": "autre-lane"}
    assert _filtrer(forge, _ANNULEE) == [forge, _ANNULEE]


def test_un_lot_sans_auteur_attribue_ne_blanchit_pas_la_jambe():
    """Fail-CLOSED : un check dont l'auteur n'a pas pu etre lu n'est pas cru."""
    sans_auteur = {"name": mod.CONTEXTE_DU_LOT, "conclusion": "success"}
    assert _filtrer(sans_auteur, _ANNULEE) == [sans_auteur, _ANNULEE]


def test_le_coordinateur_est_une_source_unique():
    """`lot_reel` importe la constante, il ne la recopie pas."""
    assert mod.COORDINATEUR == "myia-ai-01"
    source = (REPO_ROOT / "scripts" / "ci" / "lot_reel.py").read_text(encoding="utf-8")
    assert "COORDINATEUR = matrix_legs.COORDINATEUR" in source
    assert 'COORDINATEUR = "myia-ai-01"' not in source
