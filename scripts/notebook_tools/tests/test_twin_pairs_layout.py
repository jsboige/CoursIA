"""Tests du résolveur de chemins du registre des jumeaux."""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import jumeaux.twin_parity_base as twin_parity_base  # noqa: E402
from jumeaux.twin_pairs_layout import (  # noqa: E402
    audit_dirs_for,
    descriptor_map,
    discover_fiches,
    resolve_pair_paths,
)


def test_resolves_flat_descriptor_and_audits_in_both_layouts(tmp_path: Path) -> None:
    registry = tmp_path / "twin_pairs.d"
    flat_descriptor = registry / "pair-one.yaml"
    flat_descriptor.parent.mkdir(parents=True)
    flat_descriptor.write_text("name: Pair One\n", encoding="utf-8")
    flat_audit = registry / "pair-one" / "0001-2026-08-04-flat.yaml"
    flat_audit.parent.mkdir()
    flat_audit.write_text("date: flat\n", encoding="utf-8")
    mirrored_audit = (
        registry / "Search" / "Part1" / "pair-one" / "0002-2026-08-04-mirror.yaml"
    )
    mirrored_audit.parent.mkdir(parents=True)
    mirrored_audit.write_text("date: mirror\n", encoding="utf-8")

    paths = twin_parity_base.resolve_pair_paths(
        registry, "pair-one", "Search/Part1"
    )

    assert paths.descriptor == flat_descriptor
    assert paths.audit_dirs == (
        registry / "pair-one",
        registry / "Search" / "Part1" / "pair-one",
    )
    assert paths.audit_files() == (flat_audit, mirrored_audit)


def test_resolves_mirrored_descriptor(tmp_path: Path) -> None:
    registry = tmp_path / "twin_pairs.d"
    mirrored_descriptor = registry / "Search" / "Part1" / "pair-one.yaml"
    mirrored_descriptor.parent.mkdir(parents=True)
    mirrored_descriptor.write_text("name: Pair One\n", encoding="utf-8")

    paths = resolve_pair_paths(registry, "pair-one", "Search/Part1")

    assert paths.descriptor == mirrored_descriptor


def test_refuses_duplicate_flat_and_mirrored_descriptors(tmp_path: Path) -> None:
    registry = tmp_path / "twin_pairs.d"
    flat_descriptor = registry / "pair-one.yaml"
    mirrored_descriptor = registry / "Search" / "Part1" / "pair-one.yaml"
    flat_descriptor.parent.mkdir(parents=True)
    mirrored_descriptor.parent.mkdir(parents=True)
    flat_descriptor.write_text("name: Pair One\n", encoding="utf-8")
    mirrored_descriptor.write_text("name: Pair One\n", encoding="utf-8")

    with pytest.raises(ValueError) as error:
        resolve_pair_paths(registry, "pair-one", "Search/Part1")

    assert "pair-one" in str(error.value)
    assert str(flat_descriptor) in str(error.value)
    assert str(mirrored_descriptor) in str(error.value)


def test_refuses_missing_family(tmp_path: Path) -> None:
    with pytest.raises(ValueError, match="family.*absent"):
        resolve_pair_paths(tmp_path / "twin_pairs.d", "pair-one", None)


def test_refuses_family_path_traversal(tmp_path: Path) -> None:
    with pytest.raises(ValueError, match="family invalide"):
        resolve_pair_paths(tmp_path / "twin_pairs.d", "pair-one", "../outside")


def test_nested_fiche_in_audit_dir_is_a_fiche_not_an_audit(
    tmp_path: Path,
) -> None:
    """Collision de la disposition miroir (#31742) : un dossier d'audits peut
    héberger des fiches imbriquées. Le discriminant est le NOM du fichier
    (`NNNN-20YY-`), pas l'identité du dossier parent : `audit_files()` écarte
    la fiche imbriquée, `discover_fiches()` la rend comme fiche."""
    registry = tmp_path / "twin_pairs.d"
    descriptor_a = registry / "GameTheory" / "pair-a.yaml"
    descriptor_a.parent.mkdir(parents=True)
    descriptor_a.write_text("name: Pair A\n", encoding="utf-8")
    audit_dir = registry / "GameTheory" / "pair-a"
    audit_dir.mkdir()
    audit = audit_dir / "0001-2026-08-04-lane.yaml"
    audit.write_text("date: audit\n", encoding="utf-8")
    nested_fiche = audit_dir / "pair-b.yaml"
    nested_fiche.write_text("name: Pair B\n", encoding="utf-8")

    paths = resolve_pair_paths(registry, "pair-a", "GameTheory")
    assert paths.audit_files() == (audit,)
    fiches = discover_fiches(registry)
    assert nested_fiche in fiches
    assert audit not in fiches


def test_resolves_fiche_placed_at_the_notebook_parent(tmp_path: Path) -> None:
    """Etage 2 de la regle de placement (#31742) : la fiche est au repertoire
    du carnet, son `family` n'est pas un repertoire reel. Le resolveur doit
    rendre l'emplacement reel, pas un chemin calcule depuis `family`."""
    registry = tmp_path / "twin_pairs.d"
    descriptor = registry / "Probas" / "DecisionTheory" / "DecPyMC" / "dt-7.yaml"
    descriptor.parent.mkdir(parents=True)
    descriptor.write_text("name: DT-7\n", encoding="utf-8")
    audit_dir = descriptor.parent / "dt-7"
    audit_dir.mkdir()
    audit = audit_dir / "0001-2026-12-14-lane.yaml"
    audit.write_text("date: audit\n", encoding="utf-8")

    paths = resolve_pair_paths(
        registry, "dt-7", "Probas/DecisionTheory-Infer.NET-PyMC"
    )

    assert paths.descriptor == descriptor
    assert paths.audit_files() == (audit,)


def test_new_pair_target_follows_the_notebook_parent(tmp_path: Path) -> None:
    """Paire absente du registre : la cible des nouvelles ecritures suit la
    regle a deux etages — le repertoire parent du carnet quand `family` ne
    designe aucun repertoire reel."""
    registry = tmp_path / "twin_pairs.d"
    registry.mkdir(parents=True)

    paths = resolve_pair_paths(
        registry,
        "dt-9",
        "Probas/DecisionTheory-Infer.NET-PyMC",
        notebooks=["MyIA.AI.Notebooks/Probas/DecisionTheory/DecPyMC/DecPyMC-09-X-Python.ipynb"],
    )

    assert paths.descriptor == (
        registry / "Probas" / "DecisionTheory" / "DecPyMC" / "dt-9.yaml"
    )


def test_descriptor_map_refuses_mixed_flat_and_mirrored_registry(tmp_path: Path) -> None:
    """Registre mixte p.yaml + family/p.yaml : la table de descripteurs ne
    doit pas choisir silencieusement la fiche miroir (tri alphabetique) —
    elle refuse comme le résolveur, les deux chemins nommes."""
    registry = tmp_path / "twin_pairs.d"
    flat_descriptor = registry / "p.yaml"
    mirrored_descriptor = registry / "family" / "p.yaml"
    flat_descriptor.parent.mkdir(parents=True)
    mirrored_descriptor.parent.mkdir(parents=True)
    flat_descriptor.write_text("name: P\n", encoding="utf-8")
    mirrored_descriptor.write_text("name: P\n", encoding="utf-8")

    with pytest.raises(ValueError) as error:
        descriptor_map(registry)

    assert "p" in str(error.value)
    assert str(flat_descriptor) in str(error.value)
    assert str(mirrored_descriptor) in str(error.value)

    with pytest.raises(ValueError):
        audit_dirs_for(registry, "p")


def test_descriptor_map_maps_a_single_flat_fiche(tmp_path: Path) -> None:
    registry = tmp_path / "twin_pairs.d"
    flat_descriptor = registry / "p.yaml"
    flat_descriptor.parent.mkdir(parents=True)
    flat_descriptor.write_text("name: P\n", encoding="utf-8")

    assert descriptor_map(registry) == {"p": flat_descriptor}
