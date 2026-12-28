#!/usr/bin/env python3
"""Témoins de la macro `$curriculum_covered_notebook_paths` (#31419).

Le critere de sortie de #31419 est que le check advisory tourne sur les PRs
qui touchent un carnet couvert par une taxonomie. La liste des carnets
couverts est donc DERIVEE de la taxonomie, jamais recopiée dans le registre :
une taxonomie ajoutée plus tard couvre ses carnets sans réédition du
registre.

Ce que les témoins protègent :
- la macro rend les carnets DÉCLARÉS et les carnets CITÉS par les concepts,
  sans doublon, triés ;
- une panne (dossier absent, JSON illisible) retombe sur le motif large
  `MyIA.AI.Notebooks/**/*.ipynb` — SUPERSET des chemins déclarés, donc le
  garde reste sélectionné au lieu de s'éteindre en silence (patron #22041) ;
- le garde du registre porte bien ces chemins : le macro est résolu au
  CHARGEMENT, pas au filtrage.

Run: python -m pytest scripts/tests/test_curriculum_covered_notebook_paths.py -q
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
ROOT = CI_DIR.parents[1]
sys.path.insert(0, str(CI_DIR))

import fast_lane_registry as reg  # noqa: E402

TAXONOMY_DIR = ROOT / "docs" / "curriculum" / "taxonomy"
WILDCARD = "MyIA.AI.Notebooks/**/*.ipynb"


def test_la_macro_rend_les_carnets_couverts_par_la_taxonomie():
    chemins = reg.curriculum_covered_notebook_paths()
    assert chemins, "la taxonomie committee doit couvrir des carnets"
    assert chemins == sorted(chemins)
    assert len(chemins) == len(set(chemins))
    assert all("/" in c and c.endswith(".ipynb") for c in chemins)
    # Un carnet reellement couvert : il est cite par un concept de la
    # taxonomie du depot.
    cites = set()
    for fichier in sorted(TAXONOMY_DIR.glob("*.json")):
        if fichier.name == "schema.json":
            continue
        data = json.loads(fichier.read_text(encoding="utf-8"))
        for concept in data.get("concepts") or []:
            for citation in concept.get("citations") or []:
                nb = (citation.get("notebook") or "").replace("\\", "/")
                if nb:
                    cites.add(nb)
    assert cites
    assert cites <= set(chemins)


def test_une_panne_retombe_sur_le_motif_large():
    absent = TAXONOMY_DIR / "dossier-qui-n-existe-pas"
    assert reg.curriculum_covered_notebook_paths(absent) == [WILDCARD]


def test_un_json_illisible_retombe_sur_le_motif_large(tmp_path):
    (tmp_path / "cassee.json").write_text("{ pas du json", encoding="utf-8")
    assert reg.curriculum_covered_notebook_paths(tmp_path) == [WILDCARD]


def test_le_garde_du_registre_resout_la_macro_au_chargement():
    gardes = [
        g
        for g in reg.CURRICULUM_PREREQ_GUARDS
        if g.name == "curriculum-prereq-gaps-advisory"
    ]
    assert len(gardes) == 1
    chemins = gardes[0].paths
    couverts = reg.curriculum_covered_notebook_paths()
    assert couverts
    assert set(couverts) <= set(chemins)
    assert "docs/curriculum/taxonomy/**" in chemins
