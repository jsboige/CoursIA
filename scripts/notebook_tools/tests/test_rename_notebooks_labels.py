#!/usr/bin/env python3
"""Libellé d'un lien vers le jumeau C# ou Rust (#32047, point 5).

Cas d'origine : au renommage de 02-ML-Cours, un lien dont le libellé portait le
nom nu ``2.5b-Calibration-Probabilites`` menait au carnet C# ; l'outil donnait
au libellé le nouveau nom du carnet Python.
"""
from __future__ import annotations

import csv
import io
import json
import sys
from pathlib import Path
from unittest import mock

import pytest

_TOOLS = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(_TOOLS))
sys.path.insert(0, str(_TOOLS.parent / "translation"))

import check_translation_sync as t2  # noqa: E402
import extract_cells_to_csv as t1  # noqa: E402
import rename_notebooks as rn  # noqa: E402

D = "MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/"
NU = "2.5b-Calibration-Probabilites"
NEUF = "MLC-05b-Calibration-Probabilites"


def _formes(*suffixes: str) -> list[rn.RefForms]:
    """Table de renommage : `""` est le carnet Python au nom nu."""
    formes = [rn.ref_forms(f"{D}{NU}{s}.ipynb", f"{D}{NEUF}{s or '-Python'}.ipynb")
              for s in suffixes]
    for f in formes:
        f.unique_name = True     # posé par le scan pour un nom unique dans l'arbre
    return formes


def _reecrit(tmp_path: Path, texte: str, formes: list[rn.RefForms],
             nom: str = "notes.md") -> tuple[str, int]:
    p = tmp_path / nom
    p.write_text(texte, encoding="utf-8", newline="")
    n = rn.rewrite_file(p, formes)
    return p.read_text(encoding="utf-8"), n


@pytest.mark.parametrize("suffixe", ["-CSharp", "-Rust"])
def test_bare_label_takes_the_name_of_its_target(tmp_path, suffixe):
    texte, n = _reecrit(tmp_path, f"[<< {NU}]({NU}{suffixe}.ipynb) | suite\n",
                        _formes("", suffixe))
    assert texte == f"[<< {NEUF}{suffixe}]({NEUF}{suffixe}.ipynb) | suite\n"
    assert n == 2


def test_label_of_the_python_notebook_keeps_the_python_name(tmp_path):
    texte, n = _reecrit(tmp_path, f"[{NU}]({NU}.ipynb), voir aussi {NU}.\n",
                        _formes("", "-CSharp"))
    assert texte == (f"[{NEUF}-Python]({NEUF}-Python.ipynb), "
                     f"voir aussi {NEUF}-Python.\n")
    assert n == 3


def test_two_links_on_one_line_each_follow_their_own_target(tmp_path):
    texte, _ = _reecrit(
        tmp_path,
        f"[{NU}]({NU}.ipynb) / [{NU}](../C/{NU}-CSharp.ipynb#suite) / "
        f'[{NU}]({NU}-Rust.ipynb "titre")\n',
        _formes("", "-CSharp", "-Rust"))
    assert texte == (
        f"[{NEUF}-Python]({NEUF}-Python.ipynb) / "
        f"[{NEUF}-CSharp](../C/{NEUF}-CSharp.ipynb#suite) / "
        f'[{NEUF}-Rust]({NEUF}-Rust.ipynb "titre")\n')


def test_only_the_twin_is_renamed(tmp_path):
    """Le carnet Python garde son nom : le libellé suit quand même la cible,
    et la prose qui cite le carnet Python ne bouge pas."""
    texte, n = _reecrit(tmp_path, f"[{NU}]({NU}-CSharp.ipynb), et {NU}.\n",
                        _formes("-CSharp"))
    assert texte == f"[{NEUF}-CSharp]({NEUF}-CSharp.ipynb), et {NU}.\n"
    assert n == 2


def test_the_twin_was_renamed_in_an_earlier_batch(tmp_path):
    """La cible porte déjà son nouveau nom : seul le libellé restait à suivre."""
    texte, n = _reecrit(tmp_path, f"[{NU}]({NEUF}-CSharp.ipynb)\n", _formes(""))
    assert texte == f"[{NEUF}-CSharp]({NEUF}-CSharp.ipynb)\n"
    assert n == 1


@pytest.mark.parametrize("texte", [
    # Titre rédigé : le nom de carnet n'y figure pas, rien à changer.
    f"[Calibration des probabilités]({NEUF}-CSharp.ipynb)\n",
    # Lien vers un autre carnet.
    "[2.5b](3.1-Autre-CSharp.ipynb)\n",
])
def test_labels_without_the_bare_name_do_not_move(tmp_path, texte):
    assert _reecrit(tmp_path, texte, _formes("", "-CSharp")) == (texte, 0)


def test_a_generic_name_is_never_spread_in_a_label(tmp_path):
    """`Introduction` sans numéro n'identifie aucun carnet : le mot du libellé
    reste un mot (même règle que `build_patterns`)."""
    formes = [rn.ref_forms("S/Introduction-CSharp.ipynb",
                           "S/Demo-01-Introduction-CSharp.ipynb")]
    formes[0].unique_name = True
    texte = "[Introduction](Introduction-CSharp.ipynb)\n"
    assert _reecrit(tmp_path, texte, formes) == (texte, 0)


def test_two_notebooks_with_the_same_name_stay_undecided():
    """Deux homonymes renommés différemment : le lien seul ne dit pas lequel."""
    formes = [rn.ref_forms(f"A/{NU}-CSharp.ipynb", f"A/{NEUF}-CSharp.ipynb"),
              rn.ref_forms(f"B/{NU}-CSharp.ipynb", "B/ZZ-01-Autre-CSharp.ipynb")]
    for f in formes:
        f.unique_name = True
    texte = f"[{NU}]({NU}-CSharp.ipynb)"
    assert rn.relabel_twin_links(texte, rn.build_patterns(formes)) == (texte, 0)


def test_a_documented_renaming_in_a_label_is_kept(tmp_path):
    texte, _ = _reecrit(tmp_path, f"[{NU} -> nouveau nom]({NU}-CSharp.ipynb)\n",
                        _formes("", "-CSharp"))
    assert texte == f"[{NU} -> nouveau nom]({NEUF}-CSharp.ipynb)\n"


def test_notebook_markdown_moves_and_code_does_not(tmp_path):
    nb = {"cells": [
        {"cell_type": "markdown", "id": "nav", "metadata": {},
         "source": [f"[<< {NU}]({NU}-CSharp.ipynb) \"suite\"\n", "fin"]},
        {"cell_type": "code", "id": "c", "metadata": {}, "execution_count": 1,
         "outputs": [], "source": ["1 + 1"]}],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
    texte, n = _reecrit(tmp_path, json.dumps(nb, ensure_ascii=False, indent=1) + "\n",
                        _formes("", "-CSharp"), "voisin.ipynb")
    nb["cells"][0]["source"][0] = (
        f"[<< {NEUF}-CSharp]({NEUF}-CSharp.ipynb) \"suite\"\n")
    assert json.loads(texte) == nb
    assert n == 2


def test_a_link_in_a_code_cell_still_stops_the_rewrite(tmp_path):
    nb = {"cells": [
        {"cell_type": "code", "id": "c", "metadata": {}, "execution_count": 1,
         "outputs": [], "source": [f"# [{NU}]({NU}-CSharp.ipynb)"]}],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
    p = tmp_path / "code.ipynb"
    avant = json.dumps(nb, ensure_ascii=False)
    p.write_text(avant, encoding="utf-8")
    with pytest.raises(SystemExit):
        rn.rewrite_file(p, _formes("", "-CSharp"))
    assert p.read_text(encoding="utf-8") == avant


def test_translation_mirror_follows_and_its_hash_too(tmp_path):
    """Le miroir de traduction porte le même libellé : texte et hash bougent."""
    champs = list(t1.COLUMNS)
    texte_fr = f"[<< {NU}]({NU}-CSharp.ipynb)"
    ligne = dict.fromkeys(champs, "")
    ligne.update(notebook=f"{D}voisin.ipynb", text_fr=texte_fr,
                 hash_fr=t2.cell_hash(texte_fr), src_hash=t2.cell_hash(texte_fr))
    tampon = io.StringIO()
    w = csv.DictWriter(tampon, champs, lineterminator="\n")
    w.writeheader()
    w.writerow(ligne)
    with mock.patch("sys.stdout", new_callable=io.StringIO):
        texte, _ = _reecrit(tmp_path, tampon.getvalue(), _formes("", "-CSharp"),
                            "ml.csv")
    lu = next(csv.DictReader(io.StringIO(texte)))
    assert lu["text_fr"] == f"[<< {NEUF}-CSharp]({NEUF}-CSharp.ipynb)"
    assert lu["hash_fr"] == lu["src_hash"] == t2.cell_hash(lu["text_fr"])
