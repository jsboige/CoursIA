"""Le CLI compare les liens du Markdown décodé entre deux révisions Git."""
import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest


SCRIPT = Path(__file__).resolve().parents[1] / "check_gametheory_cs_sibling_links.py"
SERIE = Path("MyIA.AI.Notebooks/GameTheory")
CARNET = "GameTheory-01-Lecture-CSharp.ipynb"
CIBLE = "GameTheory-02-Mesure-Python.ipynb"


def _git(depot, *args):
    return subprocess.run(
        ["git", *args], cwd=depot, text=True, capture_output=True, check=True,
    ).stdout.strip()


def _ecrire(depot, nom, source, *, compact=False, metadata=None):
    cellule = {"cell_type": "markdown", "metadata": metadata or {}, "source": source}
    carnet = {"cells": [cellule], "metadata": {}, "nbformat": 4, "nbformat_minor": 4}
    contenu = (json.dumps(carnet, separators=(",", ":")) if compact
               else json.dumps(carnet, ensure_ascii=False, indent=2))
    chemin = depot / SERIE / nom
    chemin.parent.mkdir(parents=True, exist_ok=True)
    chemin.write_text(contenu, encoding="utf-8")


def _commit(depot, message):
    _git(depot, "add", str(SERIE))
    _git(depot, "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
         "-c", "commit.gpgsign=false", "commit", "-qm", message)
    return _git(depot, "rev-parse", "HEAD")


def _cli(depot, *args, code=0):
    commande = depot / "scripts/notebook_tools" / SCRIPT.name
    resultat = subprocess.run(
        [sys.executable, str(commande), *args], cwd=depot, capture_output=True, text=True,
    )
    assert resultat.returncode == code, (resultat.stdout, resultat.stderr)
    return resultat.stdout


@pytest.fixture
def depot(tmp_path):
    _git(tmp_path, "init", "-q")
    outils = tmp_path / "scripts/notebook_tools"
    outils.mkdir(parents=True)
    shutil.copyfile(SCRIPT, outils / SCRIPT.name)
    (tmp_path / "scripts/tests").mkdir()
    _ecrire(tmp_path, CIBLE, "Mesure")
    _ecrire(tmp_path, CIBLE.replace("-Python.", "-CSharp."), "Mesure")
    return tmp_path


@pytest.mark.parametrize(
    ("source_tableau", "metadata"),
    [(False, {}), (True, {"version": "1"})],
    ids=["chaine", "tableau-metadonnee-version"],
)
@pytest.mark.parametrize("depuis_compact", [False, True], ids=["vers-compact", "vers-indente"])
def test_format_json_et_metadonnees_sont_sans_effet(depot, source_tableau, metadata, depuis_compact):
    libelle = 'Détail de la "mesure"'
    lien = f"[{libelle}]({CIBLE})"
    source = [lien] if source_tableau else lien
    _ecrire(depot, CARNET, source, metadata=metadata)
    indente = _commit(depot, "indenté")
    _ecrire(depot, CARNET, source, compact=True, metadata=metadata)
    compact = _commit(depot, "compact")
    # Le ref doit rester la seule autorité, même avec un carnet de travail vide.
    _ecrire(depot, CARNET, "")

    avant, apres = (compact, indente) if depuis_compact else (indente, compact)
    _cli(depot, "--ref", avant, "--baseline")
    diagnostic = _cli(depot, "--ref", apres, "--check")
    assert "1 connus, 0 resolu(s)" in diagnostic
    rapport = json.loads(_cli(depot, "--ref", apres, "--json", code=1))
    assert [(f["notebook"], f["target"], f["label"]) for f in rapport["findings"]] == [
        ((SERIE / CARNET).as_posix(), (SERIE / CIBLE).as_posix(), libelle)
    ]


def test_un_nouveau_libelle_bloque_et_sa_disparition_est_resolue(depot):
    ancien = f"[règle]({CIBLE})"
    nouveau = f"[exemple]({CIBLE})"
    _ecrire(depot, CARNET, [ancien])
    base = _commit(depot, "un lien")
    _ecrire(depot, CARNET, [ancien + "\n", nouveau + "\n", nouveau])
    tete = _commit(depot, "nouveau libellé répété")
    _cli(depot, "--ref", base, "--baseline")
    diagnostic = _cli(depot, "--ref", tete, "--check", code=1)
    assert "1 NEW finding" in diagnostic and "«exemple»" in diagnostic
    _cli(depot, "--ref", tete, "--baseline")
    assert "1 connus, 1 resolu(s)" in _cli(depot, "--ref", base, "--check")


def test_liens_hors_perimetre_et_metadonnees_sont_exclus(depot):
    propre = CARNET.replace("-CSharp.", "-Python.")
    _ecrire(depot, propre, "")
    sans_jumeau = "GameTheory-03-Seul-Python.ipynb"
    _ecrire(depot, sans_jumeau, "")
    source = [
        f"[Version Python]({CIBLE})\n", f"[propre jumeau]({propre})\n",
        f"[sans jumeau]({sans_jumeau})\n", f"[autre dossier](GameTheory-archive/{CIBLE})",
    ]
    _ecrire(depot, CARNET, source, metadata={"note": f"[trace]({CIBLE})"})
    ref = _commit(depot, "exclusions")
    rapport = json.loads(_cli(depot, "--ref", ref, "--json"))
    assert rapport["findings"] == []
    assert rapport["stats"]["occurrences"] == 4
    assert rapport["stats"]["dropped"] == {
        "version_label": 1, "own_twin": 1, "no_csharp_twin": 1, "target_not_same_folder": 1,
    }
