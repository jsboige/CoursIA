"""Journal Gource colore par noyau : couleurs, portees, horodatages, vie privee."""

from __future__ import annotations

import importlib.util
import json
import subprocess
from pathlib import Path

import pytest

SCRIPT = Path(__file__).resolve().parents[1] / "gource" / "journal_par_noyau.py"
_spec = importlib.util.spec_from_file_location("journal_par_noyau", SCRIPT)
journal = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(journal)

AUTEUR = "Prenom Nomdefamille"
CATALOGUE = [
    {"path": "Search/Search-1-Python.ipynb", "technology": "Python"},
    {"path": "Search/Search-1-CSharp.ipynb", "technology": ".NET (C#)"},
    {"path": "Search/Search-1-Rust.ipynb", "technology": "Rust"},
    {"path": "SymbolicAI/Lean/Lean-2.ipynb", "technology": "Lean 4"},
    {"path": "GenAI/Intro.ipynb", "technology": "Python"},
    {"path": "Probas/Intro.ipynb", "technology": ".NET (C#)"},
]


@pytest.fixture
def familles():
    return journal.Familles(CATALOGUE)


@pytest.mark.parametrize(
    ("chemin", "attendu"),
    [
        ("Search/Search-1-CSharp.ipynb", "C#"),
        ("SymbolicAI/Lean/Lean-2.ipynb", "Lean"),
        ("Ancien/Dossier/Search-1-Rust.ipynb", "Rust"),
        ("Ancien/Lean-3-Python-Interop.ipynb", "Python"),
        ("Ancien/Lean-9-Tactiques.ipynb", "Lean"),
        ("Ailleurs/Intro.ipynb", "Autre"),
    ],
    ids=["catalogue", "catalogue-lean", "deplace", "repli-langage", "repli-serie", "nom-ambigu"],
)
def test_famille(familles, chemin, attendu):
    assert familles.de(journal.PREFIXE + chemin) == attendu


def test_carnet_hors_catalogue_lu_sur_le_disque(tmp_path):
    chemin = journal.PREFIXE + "QuantConnect/projects/Alpha/quantbook.ipynb"
    fichier = tmp_path / chemin
    fichier.parent.mkdir(parents=True)
    fichier.write_text(json.dumps({"metadata": {"kernelspec": {"name": "python3"}}}), encoding="utf-8")
    assert journal.Familles(CATALOGUE).de(chemin) == "Autre"
    assert journal.Familles(CATALOGUE, tmp_path).de(chemin) == "Python"
    fichier.write_text("{illisible", encoding="utf-8")
    assert journal.Familles(CATALOGUE, tmp_path).de(chemin) == "Autre"


def test_horodatages_jamais_decroissants():
    evts = list(journal.evenements("@200\nA\ta.txt\n\n@150\nM\ta.txt\n\n@300\nT\ta.txt\n"))
    assert evts == [(200, "A", "a.txt"), (200, "M", "a.txt"), (300, "M", "a.txt")]


def _git(depot: Path, *arguments: str) -> None:
    identite = ["-c", f"user.name={AUTEUR}", "-c", "user.email=p@example.org", "-c", "commit.gpgsign=false"]
    subprocess.run(["git", *identite, *arguments], cwd=depot, check=True, capture_output=True)


@pytest.fixture
def depot(tmp_path):
    racine = tmp_path / "depot"
    serie = racine / "MyIA.AI.Notebooks" / "Search"
    serie.mkdir(parents=True)
    _git(racine, "init", "-q", "-b", "main")
    (serie / "Search-1-Python.ipynb").write_text("{}", encoding="utf-8")
    (serie / "Search-1-Rust.ipynb").write_text("{}", encoding="utf-8")
    (racine / "README.md").write_text("bonjour", encoding="utf-8")
    _git(racine, "add", "-A")
    _git(racine, "commit", "-q", "-m", "un")
    _git(racine, "rm", "-q", "MyIA.AI.Notebooks/Search/Search-1-Rust.ipynb")
    _git(racine, "commit", "-q", "-m", "deux")
    catalogue = tmp_path / "catalogue.json"
    catalogue.write_text(json.dumps(CATALOGUE), encoding="utf-8")
    return racine, catalogue, tmp_path / "sortie.log"


def _lance(depot, *options: str) -> list[list[str]]:
    racine, catalogue, sortie = depot
    code = journal.main(
        ["--depot", str(racine), "--reference", "main", "--catalogue", str(catalogue), "--out", str(sortie), *options]
    )
    assert code == 0
    return [ligne.split("|") for ligne in sortie.read_text(encoding="utf-8").splitlines()]


def test_portee_carnets(depot, capsys):
    lignes = _lance(depot)
    assert [(action, chemin, couleur) for _, _, action, chemin, couleur in lignes] == [
        ("A", "Search/Search-1-Python.ipynb", journal.COULEURS["Python"]),
        ("A", "Search/Search-1-Rust.ipynb", journal.COULEURS["Rust"]),
        ("D", "Search/Search-1-Rust.ipynb", journal.COULEURS["Rust"]),
    ]
    assert "1 carnets vivants : Python 1" in capsys.readouterr().out


def test_portee_depot_grise_le_reste(depot):
    couleurs = {chemin: couleur for _, _, _, chemin, couleur in _lance(depot, "--portee", "depot")}
    assert couleurs["README.md"] == journal.GRIS_HORS_CARNET
    assert couleurs["MyIA.AI.Notebooks/Search/Search-1-Python.ipynb"] == journal.COULEURS["Python"]


def test_aucun_nom_d_auteur(depot):
    _lance(depot, "--portee", "depot")
    texte = depot[2].read_text(encoding="utf-8")
    assert AUTEUR not in texte and "example.org" not in texte


def test_historique_sans_carnet_est_un_echec(depot, capsys):
    racine, catalogue, sortie = depot
    vide = racine / "vide"
    vide.mkdir()
    _git(vide, "init", "-q", "-b", "main")
    (vide / "x.txt").write_text("x", encoding="utf-8")
    _git(vide, "add", "-A")
    _git(vide, "commit", "-q", "-m", "x")
    code = journal.main(
        ["--depot", str(vide), "--reference", "main", "--catalogue", str(catalogue), "--out", str(sortie)]
    )
    assert code == 1
    assert not sortie.exists()
    assert "aucun evenement" in capsys.readouterr().err


def test_le_catalogue_reel_ne_laisse_aucune_technologie_inconnue():
    entrees = json.loads(journal.CATALOGUE.read_text(encoding="utf-8"))
    inconnues = {entree.get("technology") for entree in entrees} - set(journal.FAMILLES)
    assert not inconnues, f"technologies a ajouter a FAMILLES : {sorted(map(str, inconnues))}"
