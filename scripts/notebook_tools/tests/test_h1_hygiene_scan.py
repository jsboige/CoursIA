"""Tests de `scripts/notebook_tools/prose/h1_hygiene_scan.py` (#29469).

L'organe est branche en CI en mode advisory (code de sortie toujours 0,
`.github/workflows/h1-hygiene-advisory.yml`) : une regression de sa detection
ne rougit nulle part. Ces tests pinnent les deux fonctions pures qu'il expose :

- `classify_defects(titre)` : les trois classes de defauts qu'il signale
  (`inline-markdown`, `emoji`, `notebook-prefix`) ;
- `first_heading(chemin)` : le premier titre markdown d'un carnet, avec les
  cas degrade (carnet vide, JSON casse, chemin absent).

Les cas sont ceux mesures sur `main` (`9d2e7ff7fdd`) par la lane qui a redige
l'issue ; aucune lecture du depot de production n'est faite ici : les carnets
sont ecrits dans `tmp_path`.
"""

import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from prose import h1_hygiene_scan  # noqa: E402


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _ecrire_carnet(chemin: Path, cellules: list) -> Path:
    """Ecrit un carnet minimal (schema notebook) et rend son chemin."""
    chemin.write_text(
        json.dumps({"cells": cellules, "metadata": {}, "nbformat": 4,
                    "nbformat_minor": 5}),
        encoding="utf-8",
    )
    return chemin


def _cellule_code(source: str) -> dict:
    return {"cell_type": "code", "source": [source], "metadata": {},
            "outputs": [], "execution_count": None}


def _cellule_markdown(source: str) -> dict:
    return {"cell_type": "markdown", "source": [source], "metadata": {}}


# ---------------------------------------------------------------------------
# classify_defects
# ---------------------------------------------------------------------------

CAS_TITRES = [
    # (titre, defauts attendus) -- cas mesures sur `main` (9d2e7ff7fdd)
    ("Introduction a la theorie des jeux", []),
    ("  Espaces autour  ", []),
    ("# Hasard interne", []),
    ("**Titre en gras** et suite", ["inline-markdown"]),
    ("Un titre `avec code` ", ["inline-markdown"]),
    ("Notebook : Regression logistique", ["notebook-prefix"]),
    ("Notebook: Regression logistique", ["notebook-prefix"]),
    ("**Gras** `code` Notebook : prefixe", ["inline-markdown"]),
]


@pytest.mark.parametrize("titre,attendus", CAS_TITRES)
def test_classify_defects_sur_les_cas_mesures(titre, attendus):
    """Chaque cas mesure du 30/11 rend exactement la liste de defauts attendue."""
    assert h1_hygiene_scan.classify_defects(titre) == attendus


@pytest.mark.parametrize("titre", [
    "Introduction a la theorie des jeux",
    "  Espaces autour  ",
    "# Hasard interne",
])
def test_une_classe_sans_defaut_ne_rend_rien(titre):
    """Controle negatif : un titre propre ne produit aucune classe."""
    assert h1_hygiene_scan.classify_defects(titre) == []


def test_le_prefixe_de_notebook_ne_se_voit_qu_en_tete():
    """Le prefixe n'est lu qu'en tete de titre : au milieu, il n'est pas vu."""
    assert h1_hygiene_scan.classify_defects(
        "Recherche : Regression logistique") == []
    assert h1_hygiene_scan.classify_defects(
        "Notebook : Regression logistique") == ["notebook-prefix"]


def test_le_prefixe_est_insensible_a_la_casse():
    """Le prefixe est reconnu quelle que soit sa casse (`re.IGNORECASE`)."""
    assert h1_hygiene_scan.classify_defects(
        "notebook : Regression logistique") == ["notebook-prefix"]


def test_emoji_est_signale_par_une_sequence_d_echappement():
    """Controle positif de la classe `emoji` (jamais un emoji litteral)."""
    assert h1_hygiene_scan.classify_defects(
        "Analyse \U0001F600 du modele") == ["emoji"]


def test_un_titre_sans_emoji_ne_declenche_pas_la_classe():
    """Controle negatif de la classe `emoji` : un titre proche sans emoji."""
    assert h1_hygiene_scan.classify_defects("Analyse du modele") == []
    assert h1_hygiene_scan.classify_defects(
        "Resume de l'optique et des surfaces") == []


def test_le_marquage_inline_est_signale_sur_les_deux_grammaires():
    """Controle positif de la classe `inline-markdown` (gras et code)."""
    assert h1_hygiene_scan.classify_defects(
        "**Titre en gras** et suite") == ["inline-markdown"]
    assert h1_hygiene_scan.classify_defects("Un titre `avec code` ") == [
        "inline-markdown"]


def test_les_trois_classes_peuvent_coexister():
    """Un titre qui cumule les trois classes rend les trois codes.

    Le prefixe n'est vu qu'en tete de titre : c'est donc le titre qui doit
    commencer par `Notebook` pour que les trois classes coexistent.
    """
    defauts = h1_hygiene_scan.classify_defects(
        "Notebook : **gras** \U0001F600 `prefixe`")
    assert defauts == ["inline-markdown", "emoji", "notebook-prefix"]


# ---------------------------------------------------------------------------
# first_heading
# ---------------------------------------------------------------------------

def test_le_premier_titre_markdown_est_lu(tmp_path):
    """Une cellule code ne compte pas : le premier titre markdown gagne."""
    carnet = _ecrire_carnet(tmp_path / "carnet.ipynb", [
        _cellule_code("# non un titre"),
        _cellule_markdown("## Sous-titre d'abord"),
    ])
    assert h1_hygiene_scan.first_heading(carnet) == "Sous-titre d'abord"


def test_un_carnet_sans_titre_markdown_rend_none(tmp_path):
    """Une cellule markdown sans titre ne rend rien."""
    carnet = _ecrire_carnet(tmp_path / "carnet.ipynb", [
        _cellule_markdown("Une simple introduction sans titre."),
    ])
    assert h1_hygiene_scan.first_heading(carnet) is None


def test_le_titre_est_lu_tel_quel_sans_sanitisation(tmp_path):
    """Le titre rendu est brut : la sanitisation est faite par le catalogue."""
    carnet = _ecrire_carnet(tmp_path / "carnet.ipynb", [
        _cellule_markdown("Un texte sans titre"),
        _cellule_markdown("# Titre **marque**"),
    ])
    assert h1_hygiene_scan.first_heading(carnet) == "Titre **marque**"


def test_un_carnet_vide_rend_none(tmp_path):
    """Un carnet sans cellule rend `None` (et non une exception)."""
    carnet = _ecrire_carnet(tmp_path / "carnet.ipynb", [])
    assert h1_hygiene_scan.first_heading(carnet) is None


def test_un_json_casse_rend_none(tmp_path):
    """Un carnet illisible rend `None` : l'organe est advisory, il ne leve pas."""
    carnet = tmp_path / "casse.ipynb"
    carnet.write_text("{ pas du json", encoding="utf-8")
    assert h1_hygiene_scan.first_heading(carnet) is None


def test_un_chemin_absent_rend_none(tmp_path):
    """Un carnet absent rend `None` : aucune erreur sur une cible manquante."""
    assert h1_hygiene_scan.first_heading(tmp_path / "absent.ipynb") is None


# ---------------------------------------------------------------------------
# --self-test (#32037 P3, jambe PR de tranche50)
# ---------------------------------------------------------------------------

def test_le_self_test_de_l_organe_passe_en_ligne_de_commande():
    """`--self-test` execute l'organe complet sur des cas synthetiques sans
    lire le depot : il doit rendre 0 et imprimer son compteur. Cable en
    `pre_argv` du garde de `tranche50.yaml` (un detecteur qui ne peut pas
    prouver qu'il tire est indiscernable d'un detecteur debranche, #11685).
    """
    proc = subprocess.run(
        [sys.executable, str(Path(h1_hygiene_scan.__file__).resolve()), "--self-test"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        check=False)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "self-test" in proc.stdout
    assert "ECHEC" not in proc.stdout
