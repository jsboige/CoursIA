"""Tests de l'organe `sk_surface_census.py` (surface Semantic Kernel par carnet).

Les tests n'exigent **ni** `agent_framework` ni un acces reseau : la presence
du paquet Agent Framework n'est pas un prealable au comportement de l'organe.
Ce qui est verifie ici, c'est la **regle d'extraction** (litterale, sans
jugement) et la **forme** des correspondances annoncees.
"""

from __future__ import annotations

import importlib.util
import pathlib
import sys

import pytest

ORGON_PATH = pathlib.Path(__file__).resolve().parents[1] / "sk_surface_census.py"
SPEC = importlib.util.spec_from_file_location("sk_surface_census", ORGON_PATH)
assert SPEC and SPEC.loader
sk_surface_census = importlib.util.module_from_spec(SPEC)
sys.modules["sk_surface_census"] = sk_surface_census
SPEC.loader.exec_module(sk_surface_census)


def _notebook(*sources: str) -> dict:
    """Carnet minimal : une cellule de code par source fournie."""
    return {
        "cells": [
            {"cell_type": "code", "source": [source]} for source in sources
        ]
    }


def test_extraction_ne_recense_que_les_symboles_semantic_kernel():
    notebook = _notebook(
        "from semantic_kernel.contents import ChatMessageContent, AuthorRole\n"
        "from pathlib import Path\n"
        "msg = ChatMessageContent(role=AuthorRole.USER, content='x')\n",
        "import semantic_kernel\n"
        "from semantic_kernel.agents import ChatCompletionAgent\n"
        "agent = ChatCompletionAgent(service=service)\n",
    )
    entry = sk_surface_census.extract_symbols(notebook)
    symbols = set(entry["usages"])
    assert "ChatMessageContent" in symbols
    assert "AuthorRole" in symbols
    assert "ChatCompletionAgent" in symbols
    # `Path` vient d'un autre module : il n'est pas de la surface SK.
    assert "Path" not in symbols


def test_extraction_marque_le_client_llm_et_le_decorateur():
    notebook = _notebook(
        "from semantic_kernel.connectors.ai.open_ai import OpenAIChatCompletion\n"
        "from semantic_kernel.functions import kernel_function\n"
        "service = OpenAIChatCompletion()\n"
        "@kernel_function\n"
        "def hello() -> str:\n"
        "    return 'hi'\n",
    )
    entry = sk_surface_census.extract_symbols(notebook)
    assert entry["llm_client"] is True
    assert "@kernel_function" in entry["usages"]
    assert "OpenAIChatCompletion" in entry["usages"]


def test_kernel_n_a_pas_d_equivalent_annonce():
    rows = sk_surface_census.counterpart("Kernel")
    assert rows
    assert all(row["etat"] == "SANS_EQUIVALENT" for row in rows)


def test_chaque_symbole_connu_rend_une_correspondance():
    for symbol in sk_surface_census.SK_TO_MAF:
        rows = sk_surface_census.counterpart(symbol)
        assert rows, symbol
        for row in rows:
            assert row["etat"] in {"PRESENT", "ABSENT", "SANS_EQUIVALENT"}


def test_symbole_hors_table_reste_non_cartographie():
    """Un symbole absent de la table n'est PAS « sans equivalent »."""
    rows = sk_surface_census.counterpart("SymboleJamaisCartographie")
    assert [row["etat"] for row in rows] == ["NON_CARTOGRAPHIÉ"]


def test_commentaire_de_fin_de_ligne_n_est_pas_une_importation():
    notebook = _notebook(
        "from semantic_kernel.agents import Agent  # Pour l'illustration du role\n"
        "agent = Agent()\n",
    )
    entry = sk_surface_census.extract_symbols(notebook)
    assert "Agent" in entry["usages"]
    assert "Pour" not in entry["usages"]
    assert "hint" not in entry["usages"]


def test_resolve_target_ne_leve_pas_une_module_absente():
    etat = sk_surface_census.resolve_target("module_qui_nexiste_pas:Symbol")
    assert etat == "ABSENT"


def test_resolve_target_absorbe_un_module_a_chargement_paresseux(monkeypatch):
    """Un module dont `__getattr__` leve `ModuleNotFoundError` se lit `ABSENT`.

    Cas mesure : `agent_framework.anthropic` sans `agent-framework-anthropic`
    installe leve exactement cela depuis son `__getattr__`. `hasattr` ne
    propage que `AttributeError`, donc l'organe **s'arretait** au lieu de
    repondre `ABSENT`.
    """

    class _ModuleParesseux:
        def __getattr__(self, name):
            raise ModuleNotFoundError(f"le paquet '{name}' manque")

    import importlib

    vrai = importlib.import_module

    def _fake(name):
        if name == "agent_framework.anthropic":
            return _ModuleParesseux()
        return vrai(name)

    monkeypatch.setattr(sk_surface_census.importlib, "import_module", _fake)
    assert (
        sk_surface_census.resolve_target("agent_framework.anthropic:AnthropicClient")
        == "ABSENT"
    )
    # L'organe complet repond au lieu de s'arreter.
    rows = sk_surface_census.counterpart("AnthropicChatCompletion")
    assert [row["etat"] for row in rows] == ["ABSENT"]


def test_markdown_porte_les_deux_tableaux():
    data = {
        "Serie/Carnet-Python.ipynb": {
            "code_cells": 3,
            "symbols": ["Kernel"],
            "counterparts": {"Kernel": sk_surface_census.counterpart("Kernel")},
        }
    }
    rendu = sk_surface_census.markdown(data)
    assert "| Symbole Semantic Kernel | Correspondance Agent Framework | Etat mesure |" in rendu
    assert "| Carnet | Cellules de code | Symboles Semantic Kernel |" in rendu
    assert "Serie/Carnet-Python.ipynb" in rendu


def test_census_ignore_un_carnet_sans_semantic_kernel(tmp_path):
    carnet = tmp_path / "Sans.ipynb"
    carnet.write_text(
        '{"cells": [{"cell_type": "code", "source": ["print(1)\\n"]}], "metadata": {}}',
        encoding="utf-8",
    )
    assert sk_surface_census.census(tmp_path) == {}
