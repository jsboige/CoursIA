#!/usr/bin/env python
"""Technologies du catalogue : consolidation des alias de noyau (#29416).

Les lignes de fixture ne sont pas inventees : chacune est un triplet
`(kernelspec.language, kernelspec.name, language_info.name)` releve sur un
carnet reel du depot, avec la technologie que l'echelle doit lui donner. La
liste complete (79 combinaisons distinctes, 2114 carnets) a ete mesuree sur
l'arbre du catalogue `cf07c1f5a0b78` (28/11). Une seule ligne a ete remesuree
depuis : la source du signal, quand le nom du noyau est entre dans une table
miroir (#35198, `py310-gpu`) ; le triplet releve sur le carnet est inchange.
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from catalog_technologies import (  # noqa: E402
    TECHNOLOGY_ORDER,
    UNKNOWN_TECHNOLOGY,
    alias_counts,
    resolve_technology,
    technology_counts,
    technology_for,
    technology_summary_lines,
)

# (display_name, language, name, language_info.name, source, technologie)
FIXTURE_ROWS = [
    ("Python 3", "python", "python3", "python", "kernelspec.language", "Python"),
    (".NET (C#)", "C#", ".net-csharp", "C#", "kernelspec.language", ".NET (C#)"),
    ("Rust", "rust", "rust", "Rust", "kernelspec.language", "Rust"),
    ("Python 3 (ipykernel)", "python", "python3", "python", "kernelspec.language", "Python"),
    ("Lean 4 (WSL)", "lean4", "lean4-wsl", "lean4", "kernelspec.language", "Lean 4"),
    ("Python3", "python", "python3", "python", "kernelspec.language", "Python"),
    ("Python (coursia-ml-training)", "python", "coursia-ml-training", "python", "kernelspec.language", "Python"),
    ("Python 3 (coursia-ml-training)", "python", "coursia-ml-training", "python", "kernelspec.language", "Python"),
    ("coursia-ml-training", "python", "coursia-ml-training", "python", "kernelspec.language", "Python"),
    ("unknown", None, None, "python", "language_info.name", "Python"),
    (".Net-Csharp", ".net-csharp", ".net-csharp", "C#", "kernelspec.language", ".NET (C#)"),
    ("Lean 4 (WSL)", "lean", "lean4-wsl", "lean4", "kernelspec.language", "Lean 4"),
    ("Python 3 (WSL)", "python", "python3-wsl", "python", "kernelspec.language", "Python"),
    ("Python 3 (PyPhi/IIT)", "python", "pyphi", "python", "kernelspec.language", "Python"),
    ("Python 3 (venv projet)", "python", "python3", "python", "kernelspec.language", "Python"),
    ("Python 3.13.x (CPython canonique serie Lean)", "python", "python3-lean", "python", "kernelspec.language", "Python"),
    (".NET (C#)", "csharp", ".net-csharp", "C#", "kernelspec.language", ".NET (C#)"),
    ("Python 3.9 (PyPhi/IIT)", "python", "pyphi-iit", "python", "kernelspec.language", "Python"),
    ("Coursia ML Training", "python", "coursia-ml-training", "python", "kernelspec.language", "Python"),
    ("Lean 4 (WSL, linear-build)", "lean4", "lean4-wsl-linear", "lean4", "kernelspec.language", "Lean 4"),
    ("Python 3.13 (ict)", "python", "ict-py313", "python", "kernelspec.language", "Python"),
    ("Python 3.13.15 (CPython canonique serie Lean)", "python", "python3-lean", "python", "kernelspec.language", "Python"),
    ("Python 3.13.x (CPython canonique série Lean)", "python", "python3-lean", "python", "kernelspec.language", "Python"),
    (".NET C#", "C#", ".net-csharp", "C#", "kernelspec.language", ".NET (C#)"),
    (".venv", "python", "python3", "python", "kernelspec.language", "Python"),
    ("Lean 4 (WSL, percolation)", "lean4", "lean4-wsl-perc", "lean4", "kernelspec.language", "Lean 4"),
    ("Lean 4", "lean4", "lean4-wsl", "lean4", "kernelspec.language", "Lean 4"),
    ("Python (GameTheory WSL + OpenSpiel)", "python", "gametheory-wsl", "python", "kernelspec.language", "Python"),
    ("Python 3 (coursia2)", "python", "python3-coursia2", "python", "kernelspec.language", "Python"),
    ("Python 3 (pyphi)", "python", "python3", "python", "kernelspec.language", "Python"),
    ("Python 3.10 (gsplat)", "python", "gsplat310", "python", "kernelspec.language", "Python"),
    ("Rust", "rust", "rust", None, "kernelspec.language", "Rust"),
    ("base", "python", "python3", "python", "kernelspec.language", "Python"),
    (".NET (C#)", "C#", ".net-csharp", "polyglot-notebook", "kernelspec.language", ".NET (C#)"),
    (".NET (C#)", "C#", ".net-csharp", None, "kernelspec.language", ".NET (C#)"),
    (".NET(C#)", "C#", ".net-csharp", "C#", "kernelspec.language", ".NET (C#)"),
    (".Net-Csharp", ".net-csharp", ".net-csharp", None, "kernelspec.language", ".NET (C#)"),
    (".venv (3.12.3)", "python", "python3", "python", "kernelspec.language", "Python"),
    (".venv (3.14.3)", "python", "python3", "python", "kernelspec.language", "Python"),
    ("Coursia-Genai-Audio", "coursia-genai-audio", "coursia-genai-audio", "python", "language_info.name", "Python"),
    ("Coursia-Ml-Training", "coursia-ml-training", "coursia-ml-training", "python", "kernelspec.language", "Python"),
    ("Foundation-Py-Default", "python", "python3", "python", "kernelspec.language", "Python"),
    ("Ict-Py313", "ict-py313", "ict-py313", "python", "kernelspec.language", "Python"),
    ("Lean (WSL)", "lean4", "lean4-wsl", "lean4", "kernelspec.language", "Lean 4"),
    ("Lean 4 (WSL)", None, "lean4-wsl", "lean4", "kernelspec.name", "Lean 4"),
    ("Lean 4 (WSL, conway-build)", "lean4", "lean4-wsl-conway", "lean4", "kernelspec.language", "Lean 4"),
    ("Lean 4 (WSL, grothendieck-16200)", "lean4", "lean4-wsl-groth16200", "lean4", "kernelspec.language", "Lean 4"),
    # Remeasure : le carnet `ML/Vision/4.6c` (kernelspec inchange) porte le
    # nom de noyau `py310-gpu`, entre dans la table miroir des noyaux Python
    # par #35198 ; la resolution tranche donc sur `kernelspec.name` et non plus
    # sur `language_info.name`. La technologie attendue reste "Python".
    ("Py310-Gpu", "py310-gpu", "py310-gpu", "python", "kernelspec.name", "Python"),
    ("Python (basicpitch-t4)", "python", "basicpitch-t4", "python", "kernelspec.language", "Python"),
    ("Python (dia-tts)", "python", "dia-tts", "python", "kernelspec.language", "Python"),
    ("Python (difflogic-sl12)", "python", "difflogic-sl12", "python", "kernelspec.language", "Python"),
    ("Python (sheetsage2-gpu)", "python", "sheetsage2-gpu", "python", "kernelspec.language", "Python"),
    ("Python 3 (CoursIA venv)", "python", "python3", "python", "kernelspec.language", "Python"),
    ("Python 3 (CoursIA-2)", "python", "python3-coursia2", "python", "kernelspec.language", "Python"),
    ("Python 3 (PyMC 3.11)", "python", "python3", "python", "kernelspec.language", "Python"),
    ("Python 3 (PyTorch)", "python", "python3", "python", "kernelspec.language", "Python"),
    ("Python 3 (SC-16 Concrete, WSL)", "python", "python3-sc16-concrete-wsl", "python", "kernelspec.language", "Python"),
    ("Python 3 (WSL + RVC)", "python", "rvc-wsl", "python", "kernelspec.language", "Python"),
    ("Python 3 (c820)", "python", "python3", "python", "kernelspec.language", "Python"),
    ("Python 3 (coursia-canonical)", "python", "coursia-py313-argu", "python", "kernelspec.language", "Python"),
    ("Python 3 (coursia-canonical)", "python", "python3", "python", "kernelspec.language", "Python"),
    ("Python 3 (coursia-sae)", "python", "python3", "python", "kernelspec.language", "Python"),
    ("Python 3 (leandojo-v2)", "python", "leandojo-v2", "python", "kernelspec.language", "Python"),
    ("Python 3 (mert2-gpu)", "python", "mert2-gpu", "python", "kernelspec.language", "Python"),
    ("Python 3 (py310-gpu)", "python", "py310-gpu", "python", "kernelspec.language", "Python"),
    ("Python 3 (smartcontracts)", "python", "smartcontracts", "python", "kernelspec.language", "Python"),
    ("Python 3 (venv)", "python", "python3", "python", "kernelspec.language", "Python"),
    ("Python 3", "python", "conda-torch", "python", "kernelspec.language", "Python"),
    ("Python 3", "python", "global-3.13", "python", "kernelspec.language", "Python"),
    ("Python 3", None, "python3", "python", "kernelspec.name", "Python"),
    ("Python 3.11 (coursia-drift)", "python", "coursia-drift", "python", "kernelspec.language", "Python"),
    ("Python 3.11 (po-2028)", "python", "py311-po2028", "python", "kernelspec.language", "Python"),
    ("Python 3.13 (coursia-py313)", "python", "coursia-py313", "python", "kernelspec.language", "Python"),
    ("Python 3.13 (coursia-py313, argumentation)", "python", "coursia-py313-argu", "python", "kernelspec.language", "Python"),
    ("cours-ia", "python", "python3", "python", "kernelspec.language", "Python"),
    ("coursia-genai-audio", "python", "coursia-genai-audio", "python", "kernelspec.language", "Python"),
    ("pipecat-kokoro", "python", "pipecat-kokoro", "python", "kernelspec.language", "Python"),
    ("pyphi", "python", "pyphi", "python", "kernelspec.language", "Python"),
    ("rust", "rust", "rust", "Rust", "kernelspec.language", "Rust"),
]


def _notebook(language=None, name=None, language_info=None, display_name=None):
    """Carnet minimal portant les trois signaux de l'echelle."""
    kernelspec = {}
    if display_name is not None:
        kernelspec["display_name"] = display_name
    if language is not None:
        kernelspec["language"] = language
    if name is not None:
        kernelspec["name"] = name
    metadata = {}
    if kernelspec:
        metadata["kernelspec"] = kernelspec
    if language_info is not None:
        metadata["language_info"] = {"name": language_info}
    return {"metadata": metadata}


@pytest.mark.parametrize(
    "display,language,name,language_info,source,technology",
    FIXTURE_ROWS,
    ids=[row[0] for row in FIXTURE_ROWS],
)
def test_chaque_alias_reel_resout_sur_sa_technologie(
    display, language, name, language_info, source, technology
):
    """Les 79 alias mesures sur l'arbre du catalogue tombent juste."""
    notebook = _notebook(
        language=language, name=name, language_info=language_info, display_name=display
    )
    assert resolve_technology(notebook) == (technology, source)
    assert technology_for(notebook) == technology


def test_le_nom_affiche_ne_decide_pas_de_la_technologie():
    """Un `display_name` trompeur ne doit rien changer au verdict.

    Cas reel du depot : un carnet Lean affiche `Lean 4` sur un noyau
    `python3` (famille `Lean-Python` du canon de nommage).
    """
    notebook = _notebook(language="python", name="python3", language_info="python",
                         display_name="Lean 4")
    assert technology_for(notebook) == "Python"


def test_un_carnet_sans_signal_est_connu_inconnu():
    """Aucun signal : l'etat visible `unknown`, jamais un silence."""
    assert technology_for({"metadata": {}}) == UNKNOWN_TECHNOLOGY
    assert technology_for({"metadata": {"kernelspec": {}, "language_info": {}}}) == (
        UNKNOWN_TECHNOLOGY
    )


def test_les_technologies_publiees_sont_une_liste_fermee():
    """Aucune technologie hors liste fermee ne peut sortir."""
    for row in FIXTURE_ROWS:
        assert row[5] in TECHNOLOGY_ORDER or row[5] == UNKNOWN_TECHNOLOGY


def test_le_resume_partitionne_la_population():
    """Le compte par technologie somme au total, et la table des alias est
    la preuve du repli (les alias restent lisibles par carnet)."""
    entries = [
        {"kernel": row[0], "technology": row[5]}
        for row in FIXTURE_ROWS
    ]
    counts = technology_counts(entries)
    assert sum(counts.values()) == len(entries)
    assert set(counts) <= set(TECHNOLOGY_ORDER) | {UNKNOWN_TECHNOLOGY}
    aliases = alias_counts(entries)
    assert sum(aliases.values()) == len({row[0] for row in FIXTURE_ROWS})
    assert all(value >= 1 for value in aliases.values())


def test_le_resume_publie_les_technologies_et_le_total():
    """La section publiee annonce les technologies, le total et le repli."""
    entries = [
        {"kernel": "Python 3", "technology": "Python"},
        {"kernel": "Python 3 (ipykernel)", "technology": "Python"},
        {"kernel": ".NET (C#)", "technology": ".NET (C#)"},
    ]
    lines = technology_summary_lines(entries)
    assert lines[0] == ""
    assert lines[1] == "## Technology Summary"
    assert "- **Python**: 2" in lines
    assert "- **.NET (C#)**: 1" in lines
    assert "- **TOTAL**: 3" in lines
    assert "| Technology | Kernel aliases |" in lines
    assert "| Python | 2 |" in lines
    assert "| .NET (C#) | 1 |" in lines
