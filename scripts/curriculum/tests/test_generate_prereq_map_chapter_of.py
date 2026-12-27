#!/usr/bin/env python3
"""Temoins de `chapter_of` -- la plage d'un carnet dans sa serie (#31812).

`chapter_of` lit la plage (A, B, C...) d'un carnet a partir de son RANG. Deux
formes de nom coexistent : l'ancienne, ou le rang prefixe le nom
(`01_Titre_Ancien.ipynb`), et celle du canon #16231, ou le prefixe de serie
precede le rang (`Linq2Z3-01-Intro-CSharp.ipynb`). Lire le debut du nom ne
reconnait plus qu'un jeton entier : les carnets renommes n'etaient dans aucune
plage, donc absents de la carte des prerequis.

Ce module est SEPARE de `test_generate_prereq_map.py` : celui-ci a franchi le
plafond de 800 lignes des scripts neufs (cliquet #26364), et la lecture d'un
rang ne doit pas lui faire perdre ce plafond.

Les temoins citent un chemin ILLUSTRATIF : la lecture ne depend que du nom de
fichier, et un chemin retire par une PR laisserait un consommateur orphelin
(#13902). Les deux formes en utilisent un -- le nom seul suffit, et un chemin
qui EXISTE serait lu comme une lecture hors filtre par le cliquet
`census_test_reads_outside_filter` (#31204 volet b), alors que le temoin ne lit
que le NOM.

Run: python -m pytest scripts/curriculum/tests/test_generate_prereq_map_chapter_of.py -q
"""
from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts" / "curriculum"))

import generate_prereq_map as gpm  # noqa: E402


class TestChapterOf:
    """La plage d'un carnet se lit dans son rang, quelle que soit la forme du nom.

    Deux formes coexistent : l'ancienne, ou le rang prefixe le nom
    (`01_Titre_Ancien.ipynb`), et celle du canon #16231, ou le prefixe de
    serie precede le rang (`Linq2Z3-01-Intro-CSharp.ipynb`). Lire le debut du
    nom ne reconnait plus qu'un jeton entier : les carnets renommes n'etaient
    dans aucune plage, donc absents de la carte (#31812).

    Les temoins citent un chemin ILLUSTRATIF : la lecture ne depend que du nom
    de fichier, et un chemin retire par la PR en cours laisserait un
    consommateur orphelin (#13902).
    """

    def test_nom_ancien_le_rang_prefixe(self):
        assert gpm.chapter_of(
            "MyIA.AI.Notebooks/Exemple/01_Titre_Ancien.ipynb"
        ) == "A"

    def test_nom_canonique_le_prefixe_de_serie_precede_le_rang(self):
        assert gpm.chapter_of(
            "MyIA.AI.Notebooks/Exemple/Linq2Z3-01-Intro-CSharp.ipynb"
        ) == "A"

    def test_les_plages_suivent_le_rang(self):
        base = "MyIA.AI.Notebooks/Exemple/Linq2Z3-{}-X-CSharp.ipynb"
        assert gpm.chapter_of(base.format("04")) == "A"
        assert gpm.chapter_of(base.format("05")) == "B"
        assert gpm.chapter_of(base.format("09")) == "B"
        assert gpm.chapter_of(base.format("10")) == "C"
        assert gpm.chapter_of(base.format("20")) == "C"

    def test_un_nom_sans_rang_entier_ne_vaut_pas_plage(self):
        assert gpm.chapter_of(
            "MyIA.AI.Notebooks/ML/DataScienceWithAgents/04-Vision/CV-05c-YOLOv5-Bench.ipynb"
        ) == ""
