"""Le temoin de `check_notebook_masked_failures.py`.

Le trou que l'organe ferme est MESURE : la leg DS-STAR d'OA-11 renvoie
`'Max iterations atteint'` comme un VERDICT (une valeur), l'affiche dans une
sortie `stream`, et le rejeu se termine avec `rc=0` -- la CI voit du vert, la
leg a echoue.

Le temoin doit donc montrer les DEUX etats :

- **RED** : un carnet dont les sorties portent le marqueur d'echec alors
  qu'aucune sortie n'est de type `error` -> l'organe trouve le masque ;
- **GREEN** : le meme carnet, dont l'echec est LEVE (sortie `error`) -> plus
  rien a signaler, parce qu'un echec leve n'est jamais un masque.

Les cas OA-11 sont figés dans une fixture de test : elle garde les deux
extraits de source des cellules 24 et 34, ainsi que les deux sorties masquees
de la cellule 40. Le test ne lit pas le carnet vivant ; sa correction future
ne change donc pas les donnees de ce temoin.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
ORGANE = REPO_ROOT / "scripts" / "ci" / "check_notebook_masked_failures.py"

sys.path.insert(0, str(ORGANE.parent))

from check_notebook_masked_failures import (  # noqa: E402
    MARQUEURS_DEFAUT,
    PanneInstrument,
    constats_diagnostiques,
    constats_masques,
    main,
)


def _carnet(sorties: list[dict], code: str = "print('ok')") -> dict:
    return {
        "cells": [
            {"cell_type": "code", "source": [code], "execution_count": 1,
             "outputs": sorties},
        ],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }


def _ecrire(tmp_path: Path, nom: str, carnet: dict) -> Path:
    chemin = tmp_path / nom
    chemin.write_text(json.dumps(carnet), encoding="utf-8")
    return chemin


def _oa11_fixture() -> dict:
    """Extrait stable des cellules OA-11 24, 34 et 40, sans lire le carnet."""
    cellules = [
        {"cell_type": "markdown", "source": [], "outputs": []}
        for _ in range(41)
    ]
    cellules[24] = {
        "cell_type": "code",
        "source": [
            "class DSStarAgent:\n"
            "    def analyze(self, question):\n"
            "        return {'success': False, "
            "'error': 'Max iterations atteint'}\n"
        ],
        "outputs": [],
    }
    cellules[34] = {
        "cell_type": "code",
        "source": [
            "async def adk_analyze(question):\n"
            "    return {'success': False, "
            "'error': last_result.error or 'Max iterations atteint'}\n"
        ],
        "outputs": [],
    }
    cellules[40] = {
        "cell_type": "code",
        "source": ["# Deux verdicts affiches par la cellule guidee.\\n"],
        "outputs": [
            {
                "output_type": "stream",
                "text": [
                    "Question 2 : {'success': False, "
                    "'error': 'Max iterations atteint'}\\n"
                ],
            },
            {
                "output_type": "stream",
                "text": [
                    "Question 3 : {'success': False, "
                    "'error': 'Max iterations atteint'}\\n"
                ],
            },
        ],
    }
    return {
        "cells": cellules,
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }


def test_le_marqueur_d_echec_dans_une_sortie_est_un_echec_masque(tmp_path):
    """RED : le verdict rendu en TEXTE, sans sortie `error`, est un masque."""
    chemin = _ecrire(tmp_path, "masque.ipynb", _carnet([
        {"output_type": "stream", "text": ["Erreur: Max iterations atteint\n"]},
    ]))
    constats = constats_masques(chemin)
    assert len(constats) == 1, constats
    assert constats[0].regle == "R1-MASQUE"
    assert "Max iterations atteint" in constats[0].detail


def test_un_echec_leve_n_est_pas_un_echec_masque(tmp_path):
    """GREEN : le meme echec, LEVE, produit une sortie `error`."""
    chemin = _ecrire(tmp_path, "visible.ipynb", _carnet([
        {"output_type": "stream", "text": ["Erreur: Max iterations atteint\n"]},
        {"output_type": "error", "ename": "RuntimeError",
         "evalue": "Max iterations atteint", "traceback": ["Max iterations atteint"]},
    ]))
    assert constats_masques(chemin) == []


def test_un_carnet_sain_ne_signale_rien(tmp_path):
    """GREEN : aucune trace d'echec dans les sorties."""
    chemin = _ecrire(tmp_path, "sain.ipynb", _carnet([
        {"output_type": "stream", "text": ["RESULTAT FINAL:\nOuest\n"]},
    ]))
    assert constats_masques(chemin) == []
    assert constats_diagnostiques(chemin) == []


def test_le_verdict_rendu_en_valeur_est_un_diagnostic(tmp_path):
    """R2 : un `return {'success': False, ...}` nomme la cellule."""
    chemin = _ecrire(tmp_path, "verdict.ipynb", _carnet([], code=(
        "def analyze():\n"
        "    return {'success': False, 'error': 'Max iterations atteint'}\n"
    )))
    constats = constats_diagnostiques(chemin)
    assert len(constats) == 1, constats
    assert constats[0].regle == "R2-VERDICT-EN-VALEUR"
    assert constats[0].cellule == 0


def test_le_echec_leve_n_est_pas_un_verdict_rendu_en_valeur(tmp_path):
    """R2 ne vise pas une fonction qui leve."""
    chemin = _ecrire(tmp_path, "leve.ipynb", _carnet([], code=(
        "def analyze():\n"
        "    raise RuntimeError('Max iterations atteint')\n"
    )))
    assert constats_diagnostiques(chemin) == []


def test_la_fixture_oa11_copie_les_deux_sorties_masquees(tmp_path):
    """Les deux sorties en cellule 40 donnent deux constats R1 stables."""
    chemin = _ecrire(tmp_path, "oa11_excerpt.ipynb", _oa11_fixture())
    constats = constats_masques(chemin)
    assert len(constats) == 2, constats
    assert {c.regle for c in constats} == {"R1-MASQUE"}
    assert {c.cellule for c in constats} == {40}


def test_la_fixture_oa11_copie_les_deux_cellules_de_source(tmp_path):
    """Les cellules 24 et 34 rendent toutes deux le verdict en valeur."""
    chemin = _ecrire(tmp_path, "oa11_excerpt.ipynb", _oa11_fixture())
    constats = constats_diagnostiques(chemin)
    assert len(constats) == 2, constats
    assert {c.regle for c in constats} == {"R2-VERDICT-EN-VALEUR"}
    assert {c.cellule for c in constats} == {24, 34}


def test_un_carnet_illisible_arrete_l_organe(tmp_path):
    """Une panne d'instrument est distincte d'un constat (rc=2)."""
    chemin = tmp_path / "casse.ipynb"
    chemin.write_text("{pas du json", encoding="utf-8")
    with pytest.raises(PanneInstrument):
        constats_masques(chemin)


def test_l_organe_rend_1_sur_un_masque_et_0_sur_un_carnet_sain(tmp_path):
    """Le code de sortie de l'organe : 1 = constat bloquant, 0 = rien."""
    masque = _ecrire(tmp_path, "masque.ipynb", _carnet([
        {"output_type": "stream", "text": ["Erreur: Max iterations atteint\n"]},
    ]))
    sain = _ecrire(tmp_path, "sain.ipynb", _carnet([
        {"output_type": "stream", "text": ["OK\n"]},
    ]))
    assert main([str(masque)]) == 1
    assert main([str(sain)]) == 0


def test_le_marqueur_se_configure(tmp_path):
    """Un marqueur propre a une serie se ajoute sans toucher au code."""
    chemin = _ecrire(tmp_path, "autre.ipynb", _carnet([
        {"output_type": "stream", "text": ["ECHEC PROPRE A LA SERIE\n"]},
    ]))
    assert constats_masques(chemin) == []
    constats = constats_masques(chemin, ("ECHEC PROPRE A LA SERIE",))
    assert len(constats) == 1


def test_l_organe_se_lance_en_ligne_de_commande(tmp_path):
    """L'organe est utilisable tel quel (exit 1 sur un masque)."""
    masque = _ecrire(tmp_path, "masque.ipynb", _carnet([
        {"output_type": "stream", "text": ["Erreur: Max iterations atteint\n"]},
    ]))
    resultat = subprocess.run(
        [sys.executable, str(ORGANE), str(masque)],
        capture_output=True, encoding="utf-8", errors="replace", check=False,
    )
    assert resultat.returncode == 1, resultat.stdout + resultat.stderr
    assert "BLOQUANT" in resultat.stdout
    assert "Max iterations atteint" in resultat.stdout


def test_les_marqueurs_par_defaut_sont_documents():
    """Les marqueurs sont une donnee lisible, pas une regex opaque."""
    assert "Max iterations atteint" in MARQUEURS_DEFAUT
    assert "Traceback (most recent call last)" in MARQUEURS_DEFAUT
