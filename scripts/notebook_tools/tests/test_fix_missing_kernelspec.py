#!/usr/bin/env python3
"""Tests pour fix_missing_kernelspec.py (#16231).

Ce que l'organe promet, et rien de plus : poser `metadata.kernelspec` sur
un carnet qui n'en a pas, en changeant OCTET POUR OCTET tout le reste.

Chaque test passe par la vraie ligne de commande, en sous-process : aucun
module n'est charge dans `sys.modules` du processus de collecte (le defaut
de #29306 ne peut pas se rejouer ici).
"""
import json
import subprocess
import sys
from pathlib import Path

import pytest

TOOL = Path(__file__).resolve().parents[1] / "fix_missing_kernelspec.py"
REPO_ROOT = Path(__file__).resolve().parents[3]

PYTHON3 = {"display_name": "Python 3", "language": "python", "name": "python3"}


def _run(args):
    """Lance l'organe en sous-process, depuis la racine du depot."""
    return subprocess.run([sys.executable, str(TOOL)] + args,
                          cwd=str(REPO_ROOT), capture_output=True, text=True,
                          encoding="utf-8", errors="replace")


def _notebook(language="python", kernelspec=None):
    """Un carnet miniature : un markdown, un code AVEC sortie et compteur."""
    meta = {}
    if kernelspec is not None:
        meta["kernelspec"] = kernelspec
    if language is not None:
        meta["language_info"] = {"name": language}
    return {
        "cells": [
            {"cell_type": "markdown", "metadata": {}, "source": ["# Titre\n"]},
            {"cell_type": "code", "execution_count": 1, "metadata": {},
             "outputs": [{"name": "stdout", "output_type": "stream", "text": ["3\n"]}],
             "source": ["print(1 + 2)\n"]},
        ],
        "metadata": meta,
        "nbformat": 4,
        "nbformat_minor": 5,
    }


def _write(path, notebook, indent=1, trailing_newline=True):
    text = json.dumps(notebook, ensure_ascii=False, indent=indent)
    if trailing_newline:
        text += "\n"
    path.write_bytes(text.encode("utf-8"))
    return path.read_bytes()


def _load(path):
    return json.loads(path.read_text(encoding="utf-8"))


def _reasons(result):
    return [v["reason"] for v in json.loads(result.stdout)]


# --- la pose -----------------------------------------------------------------

def test_apply_pose_le_noyau_et_rien_d_autre(tmp_path):
    """Le noyau est pose en tete de metadata ; le reste est octet pour octet."""
    nb = tmp_path / "Serie-01-Titre-Python.ipynb"
    original = _notebook()
    _write(nb, original)

    result = _run(["--apply", str(nb), "--json"])

    assert result.returncode == 0, result.stderr
    attendu = dict(original, metadata={"kernelspec": PYTHON3,
                                       "language_info": {"name": "python"}})
    assert nb.read_bytes() == (json.dumps(attendu, ensure_ascii=False, indent=1) + "\n").encode("utf-8")


def test_les_sorties_et_les_compteurs_sont_preserves(tmp_path):
    """Un carnet execute garde ses outputs et son execution_count (C.2, H.3)."""
    nb = tmp_path / "Serie-01-Titre-Python.ipynb"
    original = _notebook()
    _write(nb, original)

    _run(["--apply", str(nb)])

    relu = _load(nb)
    assert relu["cells"] == original["cells"]
    code = relu["cells"][1]
    assert code["execution_count"] == 1
    assert code["outputs"][0]["text"] == ["3\n"]


def test_la_fin_de_fichier_est_preservee(tmp_path):
    """Sans newline final avant, sans newline final apres."""
    nb = tmp_path / "Serie-01-Titre-Python.ipynb"
    _write(nb, _notebook(), trailing_newline=False)

    _run(["--apply", str(nb)])

    raw = nb.read_bytes()
    assert not raw.endswith(b"\n")
    assert _load(nb)["metadata"]["kernelspec"] == PYTHON3


@pytest.mark.parametrize("language,attendu", [
    ("python", PYTHON3),
    ("lean4", {"display_name": "Lean 4 (WSL)", "language": "lean4", "name": "lean4-wsl"}),
    ("rust", {"display_name": "Rust", "language": "rust", "name": "rust"}),
    ("C#", {"display_name": ".NET (C#)", "language": "C#", "name": ".net-csharp"}),
])
def test_chaque_technologie_prend_son_noyau_mesure(tmp_path, language, attendu):
    """La table est celle du mode mesure par technologie, pas un noyau devine."""
    nb = tmp_path / "Serie-01-Titre.ipynb"
    _write(nb, _notebook(language=language))

    result = _run(["--apply", str(nb), "--json"])

    assert result.returncode == 0, result.stderr
    assert _load(nb)["metadata"]["kernelspec"] == attendu


def test_un_kernelspec_vide_est_remplace(tmp_path):
    """`kernelspec: {}` compte pour absent : la pose l'emporte, il n'est pas recopie."""
    nb = tmp_path / "Serie-01-Titre-Python.ipynb"
    _write(nb, _notebook(kernelspec={}))

    result = _run(["--apply", str(nb), "--json"])

    assert result.returncode == 0, result.stderr
    assert _load(nb)["metadata"]["kernelspec"] == PYTHON3


# --- les refus, tous fail-closed ---------------------------------------------

def test_un_noyau_deja_present_n_est_jamais_remplace(tmp_path):
    """L'organe ajoute, il ne corrige pas : un noyau d'environnement survit."""
    nb = tmp_path / "Serie-01-Titre-Python.ipynb"
    dedie = {"display_name": "Python 3 (PyPhi/IIT)", "language": "python", "name": "pyphi"}
    avant = _write(nb, _notebook(kernelspec=dedie))

    result = _run(["--apply", str(nb), "--json"])

    assert result.returncode == 2
    assert _reasons(result) == ["kernelspec-deja-present"]
    assert nb.read_bytes() == avant


def test_une_technologie_non_resolue_est_refusee(tmp_path):
    """Ni kernelspec ni language_info : rien ne tranche, rien n'est ecrit."""
    nb = tmp_path / "Serie-01-Titre.ipynb"
    avant = _write(nb, _notebook(language=None))

    result = _run(["--apply", str(nb), "--json"])

    assert result.returncode == 2
    assert _reasons(result) == ["technologie-non-resolue"]
    assert nb.read_bytes() == avant


def test_un_round_trip_non_fidele_est_refuse(tmp_path):
    """Reecrire un carnet d'un autre style ferait un diff de tout le fichier."""
    nb = tmp_path / "Serie-01-Titre-Python.ipynb"
    avant = _write(nb, _notebook(), indent=2)

    result = _run(["--apply", str(nb), "--json"])

    assert result.returncode == 2
    assert _reasons(result) == ["round-trip-non-fidele"]
    assert nb.read_bytes() == avant


def test_un_fichier_illisible_est_refuse(tmp_path):
    """Un `.ipynb` qui n'est pas du JSON ne leve pas : il est refuse et nomme."""
    nb = tmp_path / "Serie-01-Titre-Python.ipynb"
    nb.write_bytes(b"{pas du json")

    result = _run(["--apply", str(nb), "--json"])

    assert result.returncode == 2
    assert _reasons(result) == ["carnet-illisible"]
    assert nb.read_bytes() == b"{pas du json"


def test_un_noyau_dedie_dans_le_dossier_refuse(tmp_path):
    """Un voisin de la meme technologie porte un noyau d'environnement : rien n'est devine."""
    dossier = tmp_path / "Serie"
    dossier.mkdir()
    dedie = {"display_name": "ICT (py313)", "language": "python", "name": "ict-py313"}
    _write(dossier / "Serie-02-Autre-Python.ipynb", _notebook(kernelspec=dedie))
    cible = dossier / "Serie-01-Titre-Python.ipynb"
    avant = _write(cible, _notebook())

    result = _run(["--apply", str(cible), "--json"])

    assert result.returncode == 2
    assert _reasons(result) == ["noyau-dedie-dans-la-serie"]
    assert "ict-py313" in json.loads(result.stdout)[0]["detail"]
    assert cible.read_bytes() == avant


def test_un_noyau_dedie_d_une_autre_technologie_ne_bloque_pas(tmp_path):
    """Un `.net-csharp-r10` voisin n'a rien a dire du noyau d'un carnet Python."""
    dossier = tmp_path / "Serie"
    dossier.mkdir()
    csharp = {"display_name": ".NET (C#) r10", "language": "C#", "name": ".net-csharp-r10"}
    _write(dossier / "Serie-02-Autre-CSharp.ipynb", _notebook(kernelspec=csharp, language="C#"))
    cible = dossier / "Serie-01-Titre-Python.ipynb"
    _write(cible, _notebook())

    result = _run(["--apply", str(cible), "--json"])

    assert result.returncode == 0, result.stderr
    assert _load(cible)["metadata"]["kernelspec"] == PYTHON3


def test_une_version_hors_de_la_ligne_canonique_est_refusee(tmp_path):
    """Un carnet produit sous 3.10 ne l'a pas ete par le `python3` de la flotte."""
    nb = tmp_path / "Serie-01-Titre-Python.ipynb"
    carnet = _notebook()
    carnet["metadata"]["language_info"]["version"] = "3.10.22"
    avant = _write(nb, carnet)

    result = _run(["--apply", str(nb), "--json"])

    assert result.returncode == 2
    assert _reasons(result) == ["version-incompatible-avec-le-noyau-canonique"]
    assert nb.read_bytes() == avant


def test_une_version_sur_la_ligne_canonique_est_acceptee(tmp_path):
    """Meme ligne majeur.mineur, patch different : c'est le meme interpréteur."""
    nb = tmp_path / "Serie-01-Titre-Python.ipynb"
    carnet = _notebook()
    carnet["metadata"]["language_info"]["version"] = "3.13.3"
    _write(nb, carnet)

    result = _run(["--apply", str(nb), "--json"])

    assert result.returncode == 0, result.stderr
    assert _load(nb)["metadata"]["kernelspec"] == PYTHON3


def test_apply_est_idempotent(tmp_path):
    """Un second passage ne reecrit rien : le noyau pose est deja present."""
    nb = tmp_path / "Serie-01-Titre-Python.ipynb"
    _write(nb, _notebook())
    _run(["--apply", str(nb)])
    pose = nb.read_bytes()

    result = _run(["--apply", str(nb), "--json"])

    assert result.returncode == 2
    assert _reasons(result) == ["kernelspec-deja-present"]
    assert nb.read_bytes() == pose


def test_un_refus_parmi_plusieurs_n_empeche_pas_les_autres(tmp_path):
    """Sur plusieurs chemins, chacun a son verdict ; le code de sortie dit le refus."""
    bon = tmp_path / "Serie-01-Titre-Python.ipynb"
    mauvais = tmp_path / "Serie-02-Titre.ipynb"
    _write(bon, _notebook())
    _write(mauvais, _notebook(language=None))

    result = _run(["--apply", str(bon), str(mauvais), "--json"])

    assert result.returncode == 2
    assert sorted(_reasons(result)) == ["", "technologie-non-resolue"]
    assert _load(bon)["metadata"]["kernelspec"] == PYTHON3
    assert "kernelspec" not in _load(mauvais)["metadata"]


# --- le recensement ----------------------------------------------------------

def test_le_recensement_rend_1_tant_qu_un_carnet_manque(tmp_path):
    """Sans `--apply`, l'organe est une garde : 1 tant qu'un carnet est a poser, 0 apres."""
    corpus = tmp_path / "corpus"
    (corpus / "Serie").mkdir(parents=True)
    nb = corpus / "Serie" / "Serie-01-Titre-Python.ipynb"
    _write(nb, _notebook())
    _write(corpus / "Serie" / "Serie-02-Autre-Python.ipynb", _notebook(kernelspec=PYTHON3))

    avant = _run(["--root", str(corpus), "--json"])

    assert avant.returncode == 1
    assert [v["action"] for v in json.loads(avant.stdout)] == ["a-poser"]
    assert "1 carnet(s) sans kernelspec" in avant.stderr

    _run(["--apply", str(nb)])

    apres = _run(["--root", str(corpus), "--json"])
    assert apres.returncode == 0
    assert json.loads(apres.stdout) == []


def test_le_recensement_nomme_les_carnets_a_trancher_hors_organe(tmp_path):
    """Un carnet sans technologie resolvable est compte, pas passe sous silence."""
    corpus = tmp_path / "corpus"
    corpus.mkdir()
    _write(corpus / "Serie-01-Titre.ipynb", _notebook(language=None))

    result = _run(["--root", str(corpus), "--json"])

    assert result.returncode == 1
    assert _reasons(result) == ["technologie-non-resolue"]
    assert "a tranche hors organe (technologie-non-resolue)" in result.stderr


# --- temoin sur le depot -----------------------------------------------------

POSES = [
    "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-15-IntegratedComplexity/"
    "ICT-15i-Bridge1bis-2DLandscape-Python.ipynb",
]

REFUSES = {
    "MyIA.AI.Notebooks/IIT/ICT-Series/lentilles": "noyau-dedie-dans-la-serie",
    "MyIA.AI.Notebooks/GenAI/Image/02-Advanced":
        "version-incompatible-avec-le-noyau-canonique",
}


def test_le_carnet_pose_par_la_tranche_porte_son_noyau():
    """Le carnet doté par la tranche #16231 le garde : cliquet.

    Lecture seule (`--root` sur son dossier, sans `--apply`) : un test
    rouge ne doit jamais ecrire dans le depot.
    """
    for chemin in POSES:
        dossier = chemin.rsplit("/", 1)[0]
        result = _run(["--root", dossier, "--json"])
        assert result.returncode in (0, 1), result.stdout + result.stderr
        poses = [v["path"] for v in json.loads(result.stdout) if v["path"] == chemin]
        assert poses == [], chemin
        assert _load(REPO_ROOT / chemin)["metadata"]["kernelspec"] == PYTHON3


def test_les_carnets_a_trancher_hors_organe_ne_sont_jamais_proposes():
    """Un carnet dont l'environnement n'est pas devinable reste un refus nomme.

    Lecture seule. Dans `lentilles`, les voisins portent un noyau d'environnement
    dedie ; dans `GenAI/Image/02-Advanced`, le carnet a ete produit sous 3.10.
    Aucun des deux ne doit sortir `a-poser` : la pose revient au proprietaire
    de la serie. Quand il l'a tranchee, le recensement ne le rend plus.
    """
    for dossier, motif in REFUSES.items():
        result = _run(["--root", dossier, "--json"])
        verdicts = json.loads(result.stdout)
        assert result.returncode == (1 if verdicts else 0), result.stdout + result.stderr
        assert all(v["action"] == "refus" and v["reason"] == motif for v in verdicts), verdicts
