"""Tests du résolveur de chemins du registre des jumeaux."""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from jumeaux import twin_parity_base  # noqa: E402
from jumeaux.twin_pairs_layout import resolve_pair_paths  # noqa: E402


def test_resolves_flat_descriptor_and_audits_in_both_layouts(tmp_path: Path) -> None:
    registry = tmp_path / "twin_pairs.d"
    flat_descriptor = registry / "pair-one.yaml"
    flat_descriptor.parent.mkdir(parents=True)
    flat_descriptor.write_text("name: Pair One\n", encoding="utf-8")
    flat_audit = registry / "pair-one" / "0001-flat.yaml"
    flat_audit.parent.mkdir()
    flat_audit.write_text("date: flat\n", encoding="utf-8")
    mirrored_audit = registry / "Search" / "Part1" / "pair-one" / "0002-mirror.yaml"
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
