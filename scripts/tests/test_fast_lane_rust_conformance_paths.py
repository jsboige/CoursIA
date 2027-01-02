"""Declencheur du garde « Rust conformance » : tous les cotes d'un triplet (#29269).

Avant #29269, les `paths` du garde TRANCHE57 ne portaient que
``MyIA.AI.Notebooks/**/*-Rust.ipynb``. #29055 -- qui ne touchait que le jumeau
Python de Z3-13-UnsatCores -- a donc ete mergee verte sans que le garde soit
meme selectionne, alors qu'une revision du cote Python peut casser une
grandeur-pivot comparee au cote Rust.

Ces tests verrouillent le declencheur elargi par la macro
``$rust_conformance_twin_paths`` (lecture des cles `python:`/`csharp:`/`rust:`
de `rust_conformance.d/` par l'organe, `check_rust_conformance.twin_paths`),
son repli localise quand l'organe ou le registre est inexploitable (patron
#22041), et le controle negatif : une sortie du jumeau Python alteree
est a la fois DANS le declencheur et DETECTEE par l'organe.
"""
from __future__ import annotations

import dataclasses
import json
import shutil
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "ci"))
sys.path.insert(0, str(ROOT / "scripts" / "notebook_tools"))

import check_rust_conformance as crc  # noqa: E402
import fast_lane  # noqa: E402
from fast_lane_registry import (  # noqa: E402
    LIVE_READ_WILDCARD,
    TRANCHE57,
    Guard,
    rust_conformance_guard_paths,
)

rust_conformance_twin_paths = crc.twin_paths

GUARD_NAME = "Rust conformance (grandeurs-pivots vs jumeaux)"
Z3_13_PY = "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-13-UnsatCores-Python.ipynb"
Z3_13_RS = "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-13-UnsatCores-Rust.ipynb"
Z3_13_SPEC = (ROOT / "scripts" / "notebook_tools" / "rust_conformance.d"
              / "z3-13-unsat-cores.yaml")

# Fichiers modifies par #29055 (commit 0b677fa90e4, `git show --stat`) : un
# seul, le jumeau Python. Fige ici pour que le rejeu ne depende pas de
# l'historique local du clone.
FILES_29055 = [Z3_13_PY]


def _guard() -> Guard:
    matches = [g for g in TRANCHE57 if g.name == GUARD_NAME]
    assert len(matches) == 1, f"garde {GUARD_NAME!r} introuvable dans TRANCHE57"
    return matches[0]


# --- rejeu de l'incident ----------------------------------------------------


def test_le_diff_de_29055_selectionne_desormais_le_garde():
    """Le diff de #29055 (jumeau Python seul) selectionne le garde."""
    assert fast_lane.guard_applies(_guard(), FILES_29055)


def test_l_ancien_declencheur_ne_le_selectionnait_pas():
    """Temoin du trou : avec les seuls `paths` d'avant #29269, le meme diff
    ne selectionnait pas le garde. Si ce test casse, le scenario de
    l'incident n'est plus reproduit et le rejeu ci-dessus ne prouve rien."""
    old = _guard()
    twins = set(rust_conformance_twin_paths())
    old_paths = tuple(p for p in old.paths if p not in twins)
    assert "MyIA.AI.Notebooks/**/*-Rust.ipynb" in old_paths
    legacy = dataclasses.replace(old, paths=old_paths)
    assert not fast_lane.guard_applies(legacy, FILES_29055)


# --- couverture du registre -------------------------------------------------


def test_chaque_cote_declare_selectionne_le_garde():
    """Tout carnet declare dans `rust_conformance.d/`, quel que soit son cote,
    selectionne le garde a lui seul."""
    paths = rust_conformance_twin_paths()
    assert Z3_13_PY in paths and Z3_13_RS in paths
    assert any(not p.endswith("-Rust.ipynb") for p in paths), (
        "aucun jumeau non-Rust lu : la macro n'elargit rien")
    guard = _guard()
    missed = [p for p in paths if not fast_lane.guard_applies(guard, [p])]
    assert missed == []


def test_un_carnet_hors_registre_ne_selectionne_pas_le_garde():
    """La macro elargit au registre, pas a tous les carnets : un carnet
    Python que le registre ne declare pas laisse le garde au repos."""
    outsider = "MyIA.AI.Notebooks/Probas/Infer/Infer-01-Setup-CSharp.ipynb"
    assert outsider not in rust_conformance_twin_paths()
    assert not fast_lane.guard_applies(_guard(), [outsider])


# --- lecture fail-closed et repli localise ---------------------------------


def test_registre_absent_leve(tmp_path):
    with pytest.raises(RuntimeError, match="absent"):
        rust_conformance_twin_paths(tmp_path / "nulle-part")


def test_registre_sans_chemin_leve(tmp_path):
    (tmp_path / "vide.yaml").write_text("- name: sans-carnet\n", encoding="utf-8")
    (tmp_path / "_ignore.yaml").write_text(
        f"- python: {Z3_13_PY}\n", encoding="utf-8")
    with pytest.raises(RuntimeError, match="sans aucun chemin"):
        rust_conformance_twin_paths(tmp_path)


def test_registre_malforme_leve(tmp_path):
    (tmp_path / "casse.yaml").write_text("- python: [non ferme\n", encoding="utf-8")
    with pytest.raises(RuntimeError, match="illisible"):
        rust_conformance_twin_paths(tmp_path)


def test_organe_introuvable_retombe_sur_le_motif_large(tmp_path, capsys):
    """Panne localisee (#22041) : l'organe absent ne rend pas tout le
    registre de la voie rapide inimportable ; le garde reste selectionne sur
    tous les carnets, et la panne est dite sur stderr."""
    assert rust_conformance_guard_paths(tmp_path / "nulle-part.py") == [
        LIVE_READ_WILDCARD]
    assert "#29269" in capsys.readouterr().err


def test_registre_illisible_retombe_sur_le_motif_large(tmp_path, capsys):
    """Meme repli quand l'organe se charge mais que son registre est casse :
    copie de l'organe a cote d'un `rust_conformance.d/` malforme."""
    tool = tmp_path / "check_rust_conformance.py"
    shutil.copyfile(crc.__file__, tool)
    (tmp_path / "rust_conformance.d").mkdir()
    (tmp_path / "rust_conformance.d" / "casse.yaml").write_text(
        "- python: [non ferme\n", encoding="utf-8")
    assert rust_conformance_guard_paths(tool) == [LIVE_READ_WILDCARD]
    assert "illisible" in capsys.readouterr().err


# --- controle NEGATIF : le cote Python altere est garde ET detecte ---------


def test_une_sortie_python_alteree_est_dans_le_declencheur_et_detectee(tmp_path):
    """Scenario #29055 inverse : on altere une grandeur-pivot du SEUL jumeau
    Python (le nombre de contraintes en conflit, 2 -> 3). La macro lue sur ce
    registre porte le chemin du jumeau Python, le garde reel le selectionne,
    et l'organe rend la divergence (rc=1)."""
    root = tmp_path / "repo"
    for rel in (Z3_13_PY, Z3_13_RS):
        target = root / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / rel, target)
    registry = tmp_path / "registry"
    registry.mkdir()
    shutil.copyfile(Z3_13_SPEC, registry / Z3_13_SPEC.name)

    rc, report = crc.run(registry, root)
    assert rc == 0, "temoin positif : le triplet commite doit etre conforme"

    target = root / Z3_13_PY
    nb = json.loads(target.read_text(encoding="utf-8"))
    cell = nb["cells"][13]
    before = "Sur 5 contraintes, 2 seulement sont en conflit"
    text = "".join("".join(o.get("text", [])) for o in cell["outputs"])
    assert before in text, "la cellule 13 Python ne porte pas la phrase attendue"
    cell["outputs"] = [{"name": "stdout", "output_type": "stream",
                        "text": [text.replace(before, before.replace("2", "3"))]}]
    target.write_text(json.dumps(nb, ensure_ascii=False, indent=1), encoding="utf-8")

    assert Z3_13_PY in rust_conformance_twin_paths(registry)
    assert fast_lane.guard_applies(_guard(), [Z3_13_PY])
    rc, report = crc.run(registry, root)
    assert rc == 1, "la divergence du cote Python doit etre detectee (rc=1)"
    measure = next(m for m in report["entries"][0]["measures"]
                   if m["id"] == "nb_contraintes_en_conflit")
    assert measure["status"] == "DIVERGENCE"
