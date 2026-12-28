"""Tests du canon de nommage `naming_canon.parse_name` (#5081).

Volet #31801 / c0337 : `SERIES_NUM_RE` refusait les prefixe de serie a TIRET
(`QC-Py`, `QC-Py-Cloud`, `Argumentation-Obs`/`-Onto`, `Evaluation-Livraison` :
79 carnets) -- `parse_name` rendait `series=None`, si bien que le mode strict
les comptait hors canon alors qu'ils peuvent etre conformes, et les cibles
QC-Py de #31813 ne se validaient pas. Les cinq tests ci-dessous sont ROUGES
sans le correctif (le prefixe multi-tokens n'etait pas reconnu).

Non-regression : les prefixe a un seul token (`GameTheory`, `MGS`, `Audio`)
et les noms a index en tete de chiffre (`3D-01`, `2.3b`, `22_Evaluating`,
`07-Shapley_en`) restent inchanges -- ce sont des portees differentes
(`INDEX_RE`), pas des series a prefixe alphabetique.
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "notebook_tools"))

from nommage.naming_canon import parse_name  # noqa: E402


# --- #31801 / c0337 : prefixe de serie a tiret (79 carnets) ----------------

def test_prefixe_simple_a_tiret():
    name = parse_name("QC-Py-04-Foo-Python.ipynb")
    assert name.series == "QC-Py"
    assert name.number == "04"


def test_prefixe_multi_tokens_a_tiret():
    name = parse_name("QC-Py-Cloud-03-Bar-Python.ipynb")
    assert name.series == "QC-Py-Cloud"
    assert name.number == "03"


def test_prefixe_argumentation_obs():
    name = parse_name("Argumentation-Obs-05-X.ipynb")
    assert name.series == "Argumentation-Obs"
    assert name.number == "05"


def test_prefixe_argumentation_onto():
    name = parse_name("Argumentation-Onto-02-Y.ipynb")
    assert name.series == "Argumentation-Onto"
    assert name.number == "02"


def test_prefixe_evaluation_livraison():
    name = parse_name("Evaluation-Livraison-02-Z.ipynb")
    assert name.series == "Evaluation-Livraison"
    assert name.number == "02"


# --- Non-regression : prefixe a un seul token -----------------------------

def test_prefixe_un_seul_token_unchanged():
    name = parse_name("GameTheory-04-Nash-CSharp.ipynb")
    assert name.series == "GameTheory"
    assert name.number == "04"


def test_prefixe_mgs_unchanged():
    name = parse_name("MGS-26-EquilibriumOptimizer.ipynb")
    assert name.series == "MGS"
    assert name.number == "26"


def test_prefixe_audio_index_deux_niveaux_unchanged():
    # `Audio-04-01` : le `04`/`01` sont des niveaux d'index, PAS des tokens
    # de prefixe (ils commencent par un chiffre) -- le prefixe reste `Audio`.
    name = parse_name("Audio-04-01-Educational-Audio-Python.ipynb")
    assert name.series == "Audio"
    assert name.number == "04"


# --- Non-regression : index en tete de chiffre (portee INDEX_RE) -----------

def test_index_en_tete_de_chiffre_hors_portee():
    for stem in ("3D-01-X", "2.3b-Naive", "22_Evaluating", "07-Shapley_en"):
        assert parse_name(stem + ".ipynb").series is None, stem
