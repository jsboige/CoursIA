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
