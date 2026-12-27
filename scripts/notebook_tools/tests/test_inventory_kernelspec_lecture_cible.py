#!/usr/bin/env python3
"""Temoin de la LECTURE CIBLEE du kernelspec (#22938).

L'inventaire des noms de carnets lisait le contenu COMPLET de chaque carnet
dans la revision mesuree pour en extraire le seul `kernelspec` : 915,6 Mo
transites pour 2 644 carnets sur `main` (mesure du 2026-12-18). Ce
fichier temoin dit deux choses :

  * les DEUX lectures rendent le MEME noyau (la mesure ne bouge pas) ;
  * la lecture exhaustive ne transite plus que les carnets que la
    recherche ciblee n'a pas rendus (le contenu des autres ne passe plus
    par le tube).

Le second point est le temoin qui ECHOIT AVANT (l'organe d'avant n'a pas
de lecture ciblee du tout) et PASSE APRES.
"""
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile

import pytest

REPO_ROOT = subprocess.check_output(
    ["git", "rev-parse", "--show-toplevel"],
    cwd=os.path.dirname(os.path.abspath(__file__)) + "/../..",
    text=True,
    encoding="utf-8",
).strip()


def _load_organe():
    """Charge l'organe comme module (test unitaire direct)."""
    script = os.path.join(REPO_ROOT,
                          "scripts/notebook_tools/inventory_notebook_names.py")
    spec = importlib.util.spec_from_file_location(
        "inventory_notebook_names_cible_under_test", script)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _git(repo, *args):
    """git dans un depot temporaire (cwd=repo)."""
    return subprocess.run(["git"] + list(args), cwd=repo, capture_output=True,
                          text=True, encoding="utf-8", errors="replace")


def _carnet(noyau="python3", cellules=None, compact=False):
    """Carnet minimal : le kernelspec est ce que l'inventaire mesure."""
    doc = {
        "cells": cellules or [],
        "metadata": {"kernelspec": {"name": noyau,
                                    "display_name": "Python 3",
                                    "language": "python"}},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    if compact:
        return json.dumps(doc, ensure_ascii=False)
    return json.dumps(doc, ensure_ascii=False, indent=1)


def _carnet_sans_noyau(cellules=None):
    """Carnet SANS kernelspec : la mesure doit dire `None`, pas un noyau."""
    doc = {
        "cells": cellules or [],
        "metadata": {"auteur": "test"},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    return json.dumps(doc, ensure_ascii=False, indent=1)


def _depot_temporaire(carnets):
    """Depot git temporaire portant les carnets donnes (nom -> contenu)."""
    repo = tempfile.mkdtemp(prefix="inv-lecture-cible-")
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.invalid")
    _git(repo, "config", "user.name", "test")
    for nom, contenu in carnets.items():
        chemin = os.path.join(repo, nom)
        os.makedirs(os.path.dirname(chemin), exist_ok=True)
        with open(chemin, "w", encoding="utf-8") as f:
            f.write(contenu)
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "carnets")
    return repo


def test_la_lecture_ciblee_et_la_lecture_exhaustive_rendent_le_meme_noyau():
    """Les deux lectures rendent le MEME noyau, sur un corpus a pieges.

    Le corpus melange les formes reelles : kernelspec ecrit par nbformat,
    carnet compact sur une seule ligne, carnet SANS kernelspec, et une
    cellule qui CITE la cle (une cellule qui parle de kernelspec ne doit
    pas passer pour le noyau du carnet).
    """
    mod = _load_organe()
    mention = {"cell_type": "markdown", "metadata": {},
               "source": ["Un carnet porte un \"kernelspec\" sous metadata."]}
    carnets = {
        "Serie-00-Intro-Python.ipynb": _carnet("python3"),
        "Serie-01-Compact-Python.ipynb": _carnet("python3", compact=True),
        "Serie-02-SansNoyau-Python.ipynb": _carnet_sans_noyau(),
        "Serie-03-ParleDuNoyau-Python.ipynb": _carnet_sans_noyau([mention]),
    }
    repo = _depot_temporaire(carnets)
    old = os.getcwd()
    try:
        os.chdir(repo)
        paths = ["Serie-00-Intro-Python.ipynb",
                 "Serie-01-Compact-Python.ipynb",
                 "Serie-02-SansNoyau-Python.ipynb",
                 "Serie-03-ParleDuNoyau-Python.ipynb"]
        cible = mod._kernelspecs_par_grep("HEAD", paths)
        exhaustif, lus = mod._kernelspecs_lus_par_blobs("HEAD", paths)
        assert cible is not None, "la lecture ciblee doit aboutir"
        # Ce que la lecture exhaustive rend, la lecture ciblee le rend aussi.
        for chemin in paths:
            assert cible.get(chemin) == exhaustif.get(chemin), (
                "divergence sur %s : cible=%r exhaustif=%r"
                % (chemin, cible.get(chemin), exhaustif.get(chemin)))
        assert cible["Serie-00-Intro-Python.ipynb"] == "python3"
        assert cible["Serie-01-Compact-Python.ipynb"] == "python3"
        # La lecture ciblee ne rend QUE les noyaux trouves : l'absence
        # porte sur le carnet sans kernelspec.
        assert cible.get("Serie-02-SansNoyau-Python.ipynb") is None
        # La cellule qui cite la cle ne fait pas de noyau.
        assert cible.get("Serie-03-ParleDuNoyau-Python.ipynb") is None, (
            "une cellule qui parle du kernelspec ne peut pas le publier")
        # Et l'organe lui-meme rend la meme chose.
        specs, lus_organe = mod._kernelspecs_lus_at("HEAD", paths)
        assert specs == exhaustif, "l'organe doit rendre la lecture exhaustive"
        assert lus_organe == lus, "l'ensemble des carnets lus doit etre le meme"
    finally:
        os.chdir(old)
        shutil.rmtree(repo, ignore_errors=True)


def test_la_lecture_exhaustive_ne_lit_plus_que_les_carnets_non_rendus():
    """Le contenu des carnets rends n'est PLUS transite par le tube.

    C'est le temoin du gain : la lecture exhaustive ne recoit plus que les
    carnets que la recherche ciblee n'a pas rendus (ceux-la n'ont pas de
    kernelspec, ou leur lecture n'a pas abouti).
    """
    mod = _load_organe()
    carnets = {
        "Serie-00-Intro-Python.ipynb": _carnet("python3"),
        "Serie-01-Autre-Python.ipynb": _carnet("python3"),
        "Serie-02-SansNoyau-Python.ipynb": _carnet_sans_noyau(),
    }
    repo = _depot_temporaire(carnets)
    old = os.getcwd()
    lus_par_blobs = []
    original = mod._kernelspecs_lus_par_blobs

    def _espion(ref, paths):
        lus_par_blobs.append(list(paths))
        return original(ref, paths)

    try:
        os.chdir(repo)
        mod._kernelspecs_lus_par_blobs = _espion
        paths = list(carnets)
        specs, lus = mod._kernelspecs_lus_at("HEAD", paths)
        assert len(lus_par_blobs) == 1, (
            "la lecture exhaustive ne doit etre appelee qu'une fois")
        transites = lus_par_blobs[0]
        assert transites == ["Serie-02-SansNoyau-Python.ipynb"], (
            "seul le carnet sans kernelspec doit etre transite, lu : %r"
            % (transites,))
        assert specs["Serie-00-Intro-Python.ipynb"] == "python3"
        assert specs["Serie-01-Autre-Python.ipynb"] == "python3"
        assert specs["Serie-02-SansNoyau-Python.ipynb"] is None
        assert lus == set(paths), "tous les carnets restent lus"
    finally:
        mod._kernelspecs_lus_par_blobs = original
        os.chdir(old)
        shutil.rmtree(repo, ignore_errors=True)


def test_le_controle_d_absence_dit_ce_qui_manque_vraiment():
    """Le controle d absence repond JUSTE : absent, ou deja la.

    C'est ce controle qui evite d'interroger le distant quand il n'a rien
    a donner (mesure du 2026-12-18 : `git fetch --stdin` sur 2 667 OIDs
    deja presents = 57 s de negociation pour zero octet). Sans lui, le
    prefetch partirait chercher des objets que le magasin local possede
    deja.
    """
    mod = _load_organe()
    carnets = {"Serie-00-Intro-Python.ipynb": _carnet("python3")}
    repo = _depot_temporaire(carnets)
    old = os.getcwd()
    try:
        os.chdir(repo)
        oids = mod._oids_at("HEAD", list(carnets))
        assert len(oids) == 1, "un OID par carnet, obtenu : %r" % (oids,)
        presents = mod._oids_manquants(oids)
        assert presents == [], (
            "un objet deja la n'est pas manquant, obtenu : %r" % (presents,))
        absent = "0" * 40
        manquants = mod._oids_manquants(oids + [absent])
        assert manquants == [absent], (
            "l'objet absent doit etre signale, obtenu : %r" % (manquants,))
    finally:
        os.chdir(old)
        shutil.rmtree(repo, ignore_errors=True)


def test_une_recherche_qui_echoue_laisse_la_place_a_la_lecture_exhaustive():
    """Une lecture ciblee impossible NE PUBLIE RIEN : l'exhaustive prend le relais.

    L'organe doit PUBLIER une mesure, jamais une mesure absente : si la
    recherche ciblee echoue, la lecture exhaustive rend le resultat.
    """
    mod = _load_organe()
    carnets = {"Serie-00-Intro-Python.ipynb": _carnet("python3")}
    repo = _depot_temporaire(carnets)
    old = os.getcwd()
    original = mod._kernelspecs_par_grep
    try:
        os.chdir(repo)
        mod._kernelspecs_par_grep = lambda ref, paths: None
        specs, lus = mod._kernelspecs_lus_at("HEAD", list(carnets))
        assert specs["Serie-00-Intro-Python.ipynb"] == "python3", (
            "la lecture exhaustive doit prendre le relais")
        assert lus == set(carnets)
    finally:
        mod._kernelspecs_par_grep = original
        os.chdir(old)
        shutil.rmtree(repo, ignore_errors=True)


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
