#!/usr/bin/env python3
"""Tests de l'organe de mesure du profil d'apprenant (EPIC #31402, fille 2).

L'organe mesure ce que fait reellement une serie de carnets ; le document de
profil declare des plafonds, et l'organe sort en non nul si la serie les
depasse. Ces tests pinnent :

- le decoupage par etape (le numero porte par le nom de fichier) ;
- la detection des jumeaux (le parcours de l'apprenant est le cote Python) ;
- la plus longue suite **consecutive** de cellules de code (la serie est
  mesuree sur l'ordre des cellules, pas sur un recomptage par type) ;
- la lecture des durees declarees ;
- la lecture des plafonds d'un document de profil et la detection d'un
  depassement (y compris le code de sortie non nul du point d'entree).

Execution : python -m pytest scripts/tests/test_measure_apprenant_profile.py
"""

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "notebook_tools"))

import measure_apprenant_profile as mapa  # noqa: E402


def _carnet(cellules: list[dict]) -> dict:
    """Construit un carnet minimal."""
    return {"cells": cellules, "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


def _markdown(texte: str) -> dict:
    """Cellule markdown dont la source est une liste de chaines."""
    return {"cell_type": "markdown", "source": texte.splitlines(keepends=True)}


def _code(texte: str = "x = 1\n") -> dict:
    """Cellule de code."""
    return {"cell_type": "code", "source": texte, "metadata": {}, "outputs": [], "execution_count": None}


def _ecrire(serie: Path, nom: str, cellules: list[dict]) -> Path:
    """Ecrit un carnet dans la serie et rend son chemin."""
    chemin = serie / nom
    chemin.write_text(json.dumps(_carnet(cellules)), encoding="utf-8")
    return chemin


# --- decoupage par etape ------------------------------------------------------


@pytest.mark.parametrize(
    ("nom", "attendu"),
    [
        ("GameTheory-01-Setup-Python.ipynb", "01"),
        ("GameTheory-07b-Chambres-Python.ipynb", "07b"),
        ("GameTheory-17f-Market-to-Balance-Sheet-CSharp.ipynb", "17f"),
        ("Sans-Numero-Python.ipynb", "(sans numero)"),
    ],
)
def test_numero_etape(nom: str, attendu: str) -> None:
    """Le numero d'etape vient du nom de fichier, lettre d'approfondissement comprise."""
    assert mapa._numero_etape(nom) == attendu


def test_est_gemellot() -> None:
    """Les jumeaux C#, Rust et Lean ne sont pas le parcours Python."""
    assert mapa._est_gemellot("GameTheory-02-NormalForm-CSharp")
    assert mapa._est_gemellot("GameTheory-02-NormalForm-Rust")
    assert mapa._est_gemellot("GameTheory-02b-Lean-Definitions-Lean")
    assert not mapa._est_gemellot("GameTheory-02-NormalForm-Python")


# --- mesures d'un carnet ------------------------------------------------------


def test_plus_longue_serie_code_suit_lordre() -> None:
    """La suite consecutive est mesuree sur l'ordre des cellules."""
    cellules = [_code(), _code(), _markdown("texte\n"), _code()]
    assert mapa._plus_longue_serie_code(cellules) == 2
    assert mapa._plus_longue_serie_code([_code(), _code(), _code()]) == 3
    assert mapa._plus_longue_serie_code([_markdown("texte\n")]) == 0


@pytest.mark.parametrize(
    ("texte", "attendu"),
    [
        ("Duree estimee : 45 min\n", 45),
        ("Duree : 1 h\n", 60),
        ("duree de seance: 90 minutes\n", 90),
        ("Aucun horaire ici.\n", None),
    ],
)
def test_duree_declaree(texte: str, attendu: int | None) -> None:
    """La duree declaree est lue en minutes ; une heure vaut 60 minutes."""
    assert mapa._duree_declaree(texte) == attendu


def test_mesurer_une_serie(tmp_path: Path) -> None:
    """Les mesures d'une serie regroupent les carnets par etape."""
    serie = tmp_path / "Serie"
    serie.mkdir()
    _ecrire(
        serie,
        "Serie-01-Setup-Python.ipynb",
        [_markdown("# Setup\n\nPrerequis : aucun\n\nDuree : 30 min\n"), _code(), _code()],
    )
    _ecrire(
        serie,
        "Serie-01-Setup-CSharp.ipynb",
        [_markdown("# Setup\n\nPrerequis : aucun\n"), _code()],
    )
    _ecrire(
        serie,
        "Serie-02b-Approfondissement-Python.ipynb",
        [_markdown("# Approfondissement\n"), _code(), _code(), _code()],
    )
    _ecrire(serie, "Sans-Numero-Python.ipynb", [_code()])

    mesures = mapa.mesurer(serie)

    assert mesures["carnets"] == 4
    etapes = {e["etape"]: e for e in mesures["etapes"]}
    assert set(etapes) == {"01", "02b", "(sans numero)"}
    assert etapes["01"]["carnets"] == 2
    assert etapes["01"]["carnets_python"] == 1
    assert etapes["01"]["prerequis_declares"] == 2
    assert etapes["01"]["navigation"] == 0
    assert etapes["02b"]["prerequis_declares"] == 0
    # L'approfondissement sans socle est signale ; l'etape sans numero est exclue.
    assert mesures["etapes_sans_prerequis"] == ["Serie-02b"]
    assert mesures["familles"] == ["(sans famille)", "Serie"]
    assert mesures["declarations"] == {
        "prerequis": 2,
        "duree": 1,
        "objectifs": 0,
        "navigation": 0,
    }
    assert mesures["max_cellules_code_carnet"]["valeur"] == 3
    assert mesures["max_cellules_code_carnet"]["carnets"] == [
        "Serie-02b-Approfondissement-Python"
    ]
    assert mesures["max_serie_code"]["valeur"] == 3


def test_familles_separent_les_sous_series(tmp_path: Path) -> None:
    """Les sous-series ne sont pas melangees au parcours principal.

    Regression : sans la famille, ``Coalitions-01-...`` et ``GameTheory-01-...``
    atterrissaient dans la meme etape, et le tableau du profil etait faux.
    """
    serie = tmp_path / "Serie"
    serie.mkdir()
    _ecrire(serie, "GameTheory-01-Setup-Python.ipynb", [_code()])
    _ecrire(serie, "Coalitions-01-Pouvoir-Coalitionnel-Python.ipynb", [_code()])
    mesures = mapa.mesurer(serie)
    cles = {e["cle"] for e in mesures["etapes"]}
    assert cles == {"GameTheory-01", "Coalitions-01"}
    assert mesures["familles"] == ["Coalitions", "GameTheory"]


def test_mesurer_ignore_les_checkpoints(tmp_path: Path) -> None:
    """Les carnets de sauvegarde (``.ipynb_checkpoints``) ne sont pas mesures."""
    serie = tmp_path / "Serie"
    (serie / ".ipynb_checkpoints").mkdir(parents=True)
    _ecrire(serie, "Serie-01-Setup-Python.ipynb", [_code()])
    _ecrire(serie / ".ipynb_checkpoints", "Serie-01-Setup-Python-checkpoint.ipynb", [_code()] * 5)
    assert mapa.mesurer(serie)["carnets"] == 1


# --- plafonds du document de profil -------------------------------------------


def test_lire_plafonds(tmp_path: Path) -> None:
    """Seules les cles connues, sur des lignes ``cle = valeur``, sont lues."""
    document = tmp_path / "PROFIL.md"
    document.write_text(
        "# titre\n"
        "cellules_code_par_carnet = 40\n"
        "plus_longue_serie_code = 5\n"
        "notions_neuves_par_etape = 3\n"
        "serie = GameTheory\n"
        "cellules_code_par_carnet = abc\n",
        encoding="utf-8",
    )
    plafonds = mapa._lire_plafonds(document)
    assert plafonds["cellules_code_par_carnet"] == 40
    assert plafonds["plus_longue_serie_code"] == 5
    assert plafonds["notions_neuves_par_etape"] == 3
    assert "serie" not in plafonds


def test_verifier_signale_le_depassement(tmp_path: Path) -> None:
    """Un plafond depasse est signale, avec le carnet et la valeur mesures."""
    serie = tmp_path / "Serie"
    serie.mkdir()
    _ecrire(serie, "Serie-01-Setup-Python.ipynb", [_code(), _code(), _code()])
    mesures = mapa.mesurer(serie)

    depassements = mapa._verifier(mesures, {"cellules_code_par_carnet": 2})
    assert len(depassements) == 1
    assert depassements[0]["plafond"] == "cellules_code_par_carnet"
    assert depassements[0]["mesure"] == 3
    assert depassements[0]["valeur"] == 2
    assert depassements[0]["carnets"] == ["Serie-01-Setup-Python"]

    assert mapa._verifier(mesures, {"cellules_code_par_carnet": 3}) == []


def test_verifier_signale_la_duree_declaree(tmp_path: Path) -> None:
    """Le plafond de duree de seance est mesure sur les durees declarees."""
    serie = tmp_path / "Serie"
    serie.mkdir()
    _ecrire(
        serie,
        "Serie-01-Setup-Python.ipynb",
        [_markdown("# Setup\n\nDuree estimee : 90 min\n"), _code()],
    )
    mesures = mapa.mesurer(serie)

    assert mesures["max_duree_declaree"]["valeur"] == 90
    depassements = mapa._verifier(mesures, {"duree_seance_max": 60})
    assert len(depassements) == 1
    assert depassements[0]["plafond"] == "duree_seance_max"
    assert depassements[0]["mesure"] == 90
    assert depassements[0]["carnets"] == ["Serie-01-Setup-Python"]

    assert mapa._verifier(mesures, {"duree_seance_max": 90}) == []


def test_point_d_entree_sort_non_nul_si_depassement(tmp_path: Path, capsys) -> None:
    """Le point d'entree sort en non nul quand un plafond est depasse."""
    serie = tmp_path / "Serie"
    serie.mkdir()
    _ecrire(serie, "Serie-01-Setup-Python.ipynb", [_code(), _code(), _code()])
    document = tmp_path / "PROFIL.md"
    document.write_text("cellules_code_par_carnet = 2\n", encoding="utf-8")

    code = mapa.main(["--series", str(serie), "--profile", str(document)])
    assert code == 1
    assert "depassement" in capsys.readouterr().out.lower()


# --- declarations epinglees (revue Hermes du 21/12, PR #33406) -----------------
#
# Ces quatre tests pinnent les chiffres que le profil publie (179/122/125/38 sur
# la serie GameTheory). Sans eux, quatre mutations de l'organe passaient la
# suite : chacune changeait un nombre publie sans qu'aucun test ne bronche.


def test_socle_seul_compte_comme_un_prerequis(tmp_path: Path) -> None:
    """« socle » seul, sans le mot « prerequis », compte comme un socle declare.

    Mutation tuee : un motif de prerequis ampute de « socle » faisait perdre
    quatre carnets de la serie reelle (179 -> 175).
    """
    serie = tmp_path / "Serie"
    serie.mkdir()
    _ecrire(serie, "Serie-01-Setup-Python.ipynb", [_markdown("# Setup\n\nSocle : matrices\n")])

    assert mapa.mesurer(serie)["declarations"]["prerequis"] == 1


def test_precedent_seul_compte_comme_une_navigation(tmp_path: Path) -> None:
    """Une cellule qui ne dit que « precedent » porte une navigation.

    Mutation tuee : un motif de navigation ampute de « precedent » faisait
    perdre seize carnets de la serie reelle (38 -> 22).
    """
    serie = tmp_path / "Serie"
    serie.mkdir()
    _ecrire(
        serie,
        "Serie-01-Setup-Python.ipynb",
        [_markdown("# Setup\n\nNavigation : [<< carnet precedent](a.ipynb)\n")],
    )

    assert mapa.mesurer(serie)["declarations"]["navigation"] == 1


def test_objectifs_compte_independant_de_la_casse(tmp_path: Path) -> None:
    """« Objectifs » capitalise compte comme des objectifs declares.

    Mutation tuee : une recherche sans IGNORECASE faisait tomber la serie
    reelle de 125 a 10 objectifs.
    """
    serie = tmp_path / "Serie"
    serie.mkdir()
    _ecrire(
        serie,
        "Serie-01-Setup-Python.ipynb",
        [_markdown("# Setup\n\n### Objectifs d'apprentissage\n- un\n")],
    )

    assert mapa.mesurer(serie)["declarations"]["objectifs"] == 1


def test_duree_maximale_est_la_plus_grande(tmp_path: Path) -> None:
    """La duree maximale declaree est la plus grande, pas la derniere de la liste.

    Mutation tuee : prendre le dernier element de la liste triee au lieu du
    premier faisait tomber la duree max de la serie reelle de 120 a 15 minutes.
    """
    serie = tmp_path / "Serie"
    serie.mkdir()
    _ecrire(serie, "Serie-01-A-Python.ipynb", [_markdown("# A\n\nDuree : 30 min\n")])
    _ecrire(serie, "Serie-02-B-Python.ipynb", [_markdown("# B\n\nDuree : 90 min\n")])

    mesures = mapa.mesurer(serie)
    assert mesures["max_duree_declaree"]["valeur"] == 90
    assert mesures["max_duree_declaree"]["carnets"] == ["Serie-02-B-Python"]


def test_point_d_entree_sort_zero_si_conforme(tmp_path: Path) -> None:
    """Le point d'entree sort en zero quand la serie respecte les plafonds."""
    serie = tmp_path / "Serie"
    serie.mkdir()
    _ecrire(serie, "Serie-01-Setup-Python.ipynb", [_code(), _code()])
    document = tmp_path / "PROFIL.md"
    document.write_text("cellules_code_par_carnet = 40\n", encoding="utf-8")

    assert mapa.main(["--series", str(serie), "--profile", str(document)]) == 0


# --- mesure non concluante (faux vert releve sur la PR #33406) -----------------
#
# Un carnet illisible comptait zero cellule et un plafond non numerique etait
# ignore : dans les deux cas l'organe rendait 0 et « Aucun depassement ».


def _profil(tmp_path: Path, texte: str) -> str:
    """Ecrit un document de profil et rend son chemin."""
    document = tmp_path / "PROFIL.md"
    document.write_text(texte, encoding="utf-8")
    return str(document)


@pytest.mark.parametrize(
    "contenu",
    [b"{ceci n'est pas du JSON", b"\xff\xfe\x00", b"[]", b"{}", b'{"cells": null}', b'{"cells": [1]}'],
)
def test_cli_carnet_illisible_non_concluant(tmp_path: Path, capsys, contenu: bytes) -> None:
    """Un carnet illisible rend 2, pas « Aucun depassement »."""
    serie = tmp_path / "Serie"
    serie.mkdir()
    _ecrire(serie, "Serie-01-Setup-Python.ipynb", [_code()])
    (serie / "Serie-02-Casse-Python.ipynb").write_bytes(contenu)
    profil = _profil(tmp_path, "cellules_code_par_carnet = 40\n")

    assert mapa.main(["--series", str(serie), "--profile", profil]) == mapa.NON_CONCLUANT
    sortie = capsys.readouterr().out
    assert "Aucun depassement" not in sortie
    assert "Serie-02-Casse-Python.ipynb" in sortie


@pytest.mark.parametrize("valeur", ["abc", "nan", "inf", ""])
def test_cli_plafond_illisible_non_concluant(tmp_path: Path, capsys, valeur: str) -> None:
    """Un plafond declare sans nombre fini rend 2, pas « Aucun depassement »."""
    serie = tmp_path / "Serie"
    serie.mkdir()
    _ecrire(serie, "Serie-01-Setup-Python.ipynb", [_code(), _code()])
    profil = _profil(tmp_path, f"cellules_code_par_carnet = {valeur}\n")

    assert mapa.main(["--series", str(serie), "--profile", profil]) == mapa.NON_CONCLUANT
    sortie = capsys.readouterr().out
    assert "Aucun depassement" not in sortie
    assert "plafond illisible : cellules_code_par_carnet" in sortie


def test_cli_depassement_prime_sur_la_lacune(tmp_path: Path, capsys) -> None:
    """Un depassement constate reste un depassement, et la lacune est dite aussi."""
    serie = tmp_path / "Serie"
    serie.mkdir()
    _ecrire(serie, "Serie-01-Setup-Python.ipynb", [_code(), _code()])
    (serie / "Serie-02-Casse-Python.ipynb").write_text("{", encoding="utf-8")
    profil = _profil(tmp_path, "cellules_code_par_carnet = 1\n")

    assert mapa.main(["--series", str(serie), "--profile", profil]) == mapa.DEPASSEMENT
    sortie = capsys.readouterr().out
    assert "1 depassement(s)" in sortie
    assert "Mesure non concluante, 1 lacune(s)" in sortie


@pytest.mark.parametrize(
    ("carnet", "texte"),
    [(True, "# profil sans bloc D\n"), (False, "cellules_code_par_carnet = 40\n")],
)
def test_cli_rien_a_comparer_non_concluant(tmp_path: Path, carnet: bool, texte: str) -> None:
    """Un profil sans plafond, ou une serie vide, ne prouve aucune conformite."""
    serie = tmp_path / "Serie"
    serie.mkdir()
    if carnet:
        _ecrire(serie, "Serie-01-Setup-Python.ipynb", [_code()])

    code = mapa.main(["--series", str(serie), "--profile", _profil(tmp_path, texte)])
    assert code == mapa.NON_CONCLUANT


def test_cli_json_porte_les_lacunes(tmp_path: Path, capsys) -> None:
    """La sortie JSON rend le meme code et nomme le carnet illisible."""
    serie = tmp_path / "Serie"
    serie.mkdir()
    (serie / "Serie-01-Casse-Python.ipynb").write_text("{", encoding="utf-8")

    assert mapa.main(["--series", str(serie), "--json"]) == mapa.NON_CONCLUANT
    rendu = json.loads(capsys.readouterr().out)
    assert rendu["mesures"]["carnets"] == 1
    assert len(rendu["mesures"]["carnets_illisibles"]) == 1
    assert "Serie-01-Casse-Python.ipynb" in rendu["lacunes"][0]
