"""Charge d'un carnet : mots des cellules markdown + 8 x lignes de code non vides.

La charge est la grandeur que la carte de ventilation d'une serie mesure pour
decider si un carnet doit etre decoupe (#29160). Elle se calcule de deux facons :

- sur un carnet entier ;
- par destination, sur un groupe de cellules d'origine : chaque groupe est une
  liste d'intervalles d'indices de cellules, fermes aux deux bornes.

Les deux nombres de la carte de `Search-05` (#29163) se reproduisent ici a
partir du carnet mere ; aucun seuil n'est encode dans ce script -- un seuil se
lit dans la carte de la serie, il ne se recopie pas dans un outil.

Usage :

    python scripts/notebook_tools/measure_notebook_charge.py <carnet.ipynb> [<carnet.ipynb> ...]
    python scripts/notebook_tools/measure_notebook_charge.py <carnet.ipynb> \
        --group "capstone:0-35,50-56,66-68,71-78" --group "05c:36-49,79"

Un mot est une suite non vide de caracteres d'espacement au sens de `str.split()`.
Une ligne de code non vide est une ligne de cellule de code dont le depouillage
(`str.strip()`) n'est pas vide. Les cellules autres que markdown et code ne
comptent pas.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

POIDS_LIGNE_CODE = 8


def _texte(source: object) -> str:
    if isinstance(source, list):
        return "".join(str(fragment) for fragment in source)
    return str(source or "")


def _source(cellule: dict) -> str:
    """Source d'une cellule : `source` en nbformat v4, `src` en v3."""
    if "source" in cellule:
        return _texte(cellule.get("source"))
    return _texte(cellule.get("src"))


def charge_cellule(cellule: dict) -> tuple[int, int]:
    """Renvoie (mots markdown, lignes de code non vides) d'une cellule."""
    texte = _source(cellule)
    nature = cellule.get("cell_type")
    if nature == "markdown":
        return len(texte.split()), 0
    if nature == "code":
        return 0, sum(1 for ligne in texte.splitlines() if ligne.strip())
    return 0, 0


def _intervalles(spec: str) -> list[tuple[int, int]]:
    bornes: list[tuple[int, int]] = []
    for morceau in spec.split(","):
        morceau = morceau.strip()
        if "-" in morceau:
            bas, haut = morceau.split("-", 1)
            bornes.append((int(bas), int(haut)))
        else:
            bornes.append((int(morceau), int(morceau)))
    return bornes


def _indices(spec: str) -> list[int]:
    indices: list[int] = []
    for bas, haut in _intervalles(spec):
        indices.extend(range(bas, haut + 1))
    return indices


def charge(nb: dict, indices: list[int] | None = None) -> dict:
    cellules = nb.get("cells", [])
    if indices is None:
        choisi = list(range(len(cellules)))
    else:
        choisi = indices
    hors_champ = [i for i in choisi if i < 0 or i >= len(cellules)]
    if hors_champ:
        raise ValueError(f"cellules hors du carnet ({len(cellules)} cellules) : {hors_champ[:5]}")
    mots = sum(charge_cellule(cellules[i])[0] for i in choisi)
    lignes = sum(charge_cellule(cellules[i])[1] for i in choisi)
    return {
        "cellules": len(choisi),
        "mots_markdown": mots,
        "lignes_code": lignes,
        "charge": mots + POIDS_LIGNE_CODE * lignes,
    }


def _charger(path: Path) -> dict:
    with open(path, "rb") as fh:
        return json.loads(fh.read().decode("utf-8"))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("carnets", nargs="+", type=Path)
    parser.add_argument(
        "--group",
        action="append",
        default=[],
        metavar="NOM:INTERVALLES",
        help="groupe de cellules d'origine, p. ex. \"capstone:0-35,50-56\" ; repeatable",
    )
    args = parser.parse_args(argv)

    for path in args.carnets:
        nb = _charger(path)
        rapport: dict = {"carnet": path.name, "total": charge(nb)}
        groupes: dict = {}
        for spec in args.group:
            nom, _, intervalles = spec.partition(":")
            if not intervalles:
                parser.error(f"groupe mal forme (NOM:INTERVALLES attendu) : {spec}")
            groupes[nom] = charge(nb, _indices(intervalles))
        rapport["groupes"] = groupes
        print(json.dumps(rapport, ensure_ascii=False, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
