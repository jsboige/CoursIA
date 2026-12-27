"""Qualification des bibliotheques du tapis Rust (#32251) -- ce que ses tests prouvent.

Le module (`scripts/notebook_tools/rust_tapis_bibliotheques.py`) repond a une
question par page du tapis : quelles bibliotheques le carnet Python de cette
page (et son jumeau C#) utilisent-elles ? La reponse vient du corpus local,
jamais du reseau.

Les tests ci-dessous sont **purs** : aucun appel reseau, aucun `gh`, aucun
`git ls-files` sur le depot pour les cas de fond -- les carnets sont
ecrits dans un dossier temporaire. Le seul test qui lit le depot verifie un
**invariant** (pas un compte fige) : la qualification du module et le
census publie de #32250 decrivent le meme corpus.

Ce qui est prouve :

- une dependance importee par le carnet Python est notee `python` ;
- une dependance NuGet du carnet C# est notee `csharp` ;
- une dependance presente dans les deux est notee `pont` (le C# appelle le
  Python) ;
- un carnet C# qui **lui-meme** importe un module Python le declare -- c'est
  la seule source de dependances d'une page sans carnet Python ;
- les ponts (pythonnet, IKVM/Java, HTTP) sont releves sur **chaque** carnet,
  pas seulement sur le carnet C# ;
- une page sans carnet Python garde « a qualifier » : une liste vide
  dirait « aucune dependance », ce qui est une autre affirmation ;
- aucune crate n'est devinee : le module ne choisit pas de cible Rust ;
- la qualification du module et le census de #32250 decrivent le meme
  corpus, carnet par carnet (invariant, pas compte fige).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(RACINE / "scripts"))

# `scripts/notebook_tools/notebook_tools.py` (un FICHIER) masque le paquet
# `notebook_tools` : un `from notebook_tools import ...` trouve le fichier et
# non le dossier. On importe donc le module par son chemin de fichier.
# L'enregistrement dans `sys.modules` precede l'execution : `@dataclass`
# cherche la classe par `cls.__module__` dans `sys.modules`.
import importlib.util  # noqa: E402

_SPEC = importlib.util.spec_from_file_location(
    "_rust_tapis_bibliotheques",
    RACINE / "scripts" / "notebook_tools" / "rust_tapis_bibliotheques.py",
)
assert _SPEC is not None and _SPEC.loader is not None
rtb = importlib.util.module_from_spec(_SPEC)
sys.modules["_rust_tapis_bibliotheques"] = rtb
_SPEC.loader.exec_module(rtb)


def _ecrire_carnet(racine: Path, nom: str, sources: list[str]) -> str:
    """Ecrit un carnet minimal dans `racine` et rend son chemin relatif."""
    chemin = racine / "MyIA.AI.Notebooks" / nom
    chemin.parent.mkdir(parents=True, exist_ok=True)
    doc = {
        "cells": [
            {"cell_type": "code", "source": [s], "metadata": {}, "outputs": [],
             "execution_count": 1}
            for s in sources
        ],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    chemin.write_text(json.dumps(doc), encoding="utf-8")
    return f"MyIA.AI.Notebooks/{nom}"


# --------------------------------------------------------------------------
# Le cote d'une dependance
# --------------------------------------------------------------------------

def test_une_dependance_du_carnet_python_est_notee_python(tmp_path: Path) -> None:
    py = _ecrire_carnet(tmp_path, "Page-Python.ipynb", ["import numpy\n"])
    qual = rtb.qualifier_page("Page", py, None, set(), racine=tmp_path)
    assert [d.cote for d in qual.dependances] == ["python"]
    assert qual.dependances[0].nom == "numpy"


def test_un_paquet_nuget_du_carnet_csharp_est_note_csharp(tmp_path: Path) -> None:
    cs = _ecrire_carnet(tmp_path, "Page-CSharp.ipynb",
                        ['#r "nuget: Microsoft.Z3"\n'])
    qual = rtb.qualifier_page("Page", None, cs, set(), racine=tmp_path)
    assert [(d.nom, d.cote, d.nature) for d in qual.dependances] == [
        ("Microsoft.Z3", "csharp", "nuget")
    ]


def test_une_dependance_dans_les_deux_carnets_est_un_pont(tmp_path: Path) -> None:
    py = _ecrire_carnet(tmp_path, "Page-Python.ipynb", ["import z3\n"])
    cs = _ecrire_carnet(tmp_path, "Page-CSharp.ipynb", ["import z3\n"])
    qual = rtb.qualifier_page("Page", py, cs, set(), racine=tmp_path)
    assert [(d.nom, d.cote) for d in qual.dependances] == [("z3", "pont")]


def test_un_carnet_csharp_peut_lui_meme_importer_un_module_python(
        tmp_path: Path) -> None:
    """Le C# importe Python : c'est la seule source d'une page sans Python."""
    cs = _ecrire_carnet(tmp_path, "Page-CSharp.ipynb", ["import numpy\n"])
    qual = rtb.qualifier_page("Page", None, cs, set(), racine=tmp_path)
    assert [(d.nom, d.cote) for d in qual.dependances] == [("numpy", "csharp")]


def test_les_ponts_sont_releves_sur_le_carnet_python_aussi(
        tmp_path: Path) -> None:
    """Un carnet Python peut appeler un service HTTP : c'est une dependance."""
    py = _ecrire_carnet(
        tmp_path, "Page-Python.ipynb",
        ["import requests\nrequests.get('https://api.exemple.fr/v1')\n"])
    qual = rtb.qualifier_page("Page", py, None, set(), racine=tmp_path)
    noms = {(d.nom, d.nature) for d in qual.dependances}
    assert ("api.exemple.fr/v1", "http") in noms


def test_le_carnet_python_ajoute_ses_dependances_au_carnet_csharp(
        tmp_path: Path) -> None:
    py = _ecrire_carnet(tmp_path, "Page-Python.ipynb", ["import z3\n"])
    cs = _ecrire_carnet(tmp_path, "Page-CSharp.ipynb",
                        ['#r "nuget: Microsoft.Z3"\n'])
    qual = rtb.qualifier_page("Page", py, cs, set(), racine=tmp_path)
    assert {d.nom for d in qual.dependances} == {"z3", "Microsoft.Z3"}


# --------------------------------------------------------------------------
# Ce que le module ne dit pas
# --------------------------------------------------------------------------

def test_une_page_sans_carnet_python_garde_a_qualifier(tmp_path: Path) -> None:
    """Une liste vide dirait « aucune dependance » : c'est une autre chose."""
    cs = _ecrire_carnet(tmp_path, "Page-CSharp.ipynb", ["#r nuget: X\n"])
    qual = rtb.qualifier_page("Page", None, cs, set(), racine=tmp_path)
    assert qual.rendu() == "a qualifier"
    assert qual.notes, "la page sans carnet Python doit porter une note"


def test_une_page_sans_dependance_garde_a_qualifier(tmp_path: Path) -> None:
    py = _ecrire_carnet(tmp_path, "Page-Python.ipynb", ["x = 1\n"])
    qual = rtb.qualifier_page("Page", py, None, set(), racine=tmp_path)
    assert qual.rendu() == "a qualifier"


def test_le_module_ne_choisit_aucune_cible_rust(tmp_path: Path) -> None:
    """Aucune crate n'est devinee : la cible reste au registre de la tranche 2."""
    py = _ecrire_carnet(tmp_path, "Page-Python.ipynb", ["import z3\n"])
    qual = rtb.qualifier_page("Page", py, None, set(), racine=tmp_path)
    assert qual.rendu() == "z3"
    assert not hasattr(qual, "cible_rust")


def test_les_modules_du_depot_ne_sont_pas_des_bibliotheques(
        tmp_path: Path) -> None:
    py = _ecrire_carnet(tmp_path, "Page-Python.ipynb",
                        ["import mon_helper_local\n"])
    qual = rtb.qualifier_page("Page", py, None, {"mon_helper_local"},
                              racine=tmp_path)
    assert qual.dependances == []


def test_la_bibliotheque_rendue_est_triee_et_sans_doublon(tmp_path: Path) -> None:
    py = _ecrire_carnet(tmp_path, "Page-Python.ipynb",
                        ["import numpy\nimport scipy\n"])
    qual = rtb.qualifier_page("Page", py, None, set(), racine=tmp_path)
    assert qual.rendu() == "numpy, scipy"


# --------------------------------------------------------------------------
# L'invariant sur le depot reel
# --------------------------------------------------------------------------

def test_la_qualification_reproduit_le_census_de_32250() -> None:
    """INVARIANT : le module et le census decrivent le meme corpus.

    Le census (#32250) agrege par sous-serie, le module par carnet. On
    compare donc **carnet par carnet** : pour chaque page du tapis, on
    rejoue le code du census sur ses deux carnets, et on exige le meme
    ensemble de dependances.

    Ce test est un invariant, pas un compte fige : il échoue si le module
    perd une dependance (comme il en perdait 43 avant le correctif) ou
    s'il en invente une.
    """
    import importlib.util

    spec = importlib.util.spec_from_file_location(
        "_census", RACINE / "scripts" / "notebook_tools" / "rust_ecosystem_census.py")
    assert spec is not None and spec.loader is not None
    census = importlib.util.module_from_spec(spec)
    sys.modules["_census"] = census
    spec.loader.exec_module(census)

    pages = rtb._pages_du_tapis(RACINE)
    assert pages, "le tapis doit exposer des pages"

    locaux = census.local_module_names()
    ecarts: list[str] = []
    for entree in pages:
        attendu: set[str] = set()
        for role in ("python", "csharp"):
            chemin = entree.get(role)
            if not chemin:
                continue
            sources = rtb._sources(chemin, RACINE)
            for module in census.python_imports("\n".join(sources)):
                if (module in sys.stdlib_module_names
                        or module in census._KERNEL_PROVIDED
                        or module in locaux):
                    continue
                attendu.add(module)
            attendu |= census.nuget_packages("\n".join(sources))
            complet = "\n".join(sources)
            _, modules = census.pythonnet_bridge(complet)
            _, java = census.ikvm_bridge(complet)
            _, http = census.http_bridge(complet)
            for module in modules:
                if (module in sys.stdlib_module_names
                        or module in census._KERNEL_PROVIDED
                        or module in locaux):
                    continue
                attendu.add(module)
            attendu |= java | http

        qual = rtb.qualifier_page(
            entree["page"], entree.get("python"), entree.get("csharp"),
            locaux, racine=RACINE)
        obtenu = {d.nom for d in qual.dependances}
        if attendu != obtenu:
            ecarts.append(
                f"{entree['page']} : manque {sorted(attendu - obtenu)} / "
                f"en trop {sorted(obtenu - attendu)}")
    assert not ecarts, "\n".join(ecarts[:10])


def test_la_qualification_couvre_toutes_les_pages_du_tapis() -> None:
    """INVARIANT : aucune page du tapis n'est oubliee par la qualification."""
    pages = rtb._pages_du_tapis(RACINE)
    assert pages
    qualifications = rtb.qualifier_pages(pages)
    assert len(qualifications) == len(pages)
    assert {q.page for q in qualifications} == {p["page"] for p in pages}
