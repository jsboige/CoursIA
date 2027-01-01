"""Tests sans archive du producteur de l'artefact Poincaré."""

from __future__ import annotations

import hashlib
import json
import shutil
import subprocess
from pathlib import Path

import pytest

from scripts.lean import publish_differential_poincare_artifact as publisher
from scripts.lean import restore_differential_poincare_artifact as organ


def _fake_lake(tmp_path: Path) -> Path:
    """Arbre minimal d'un lac dont le paquet amont est compile."""
    lake = tmp_path / "differential_poincare_lean"
    root = lake.joinpath(*organ.PACKAGE_RELATIVE.parts, ".lake", "build", "lib",
                         "lean", "DifferentialGeometry", "Topology")
    root.mkdir(parents=True)
    (root / "Poincare.olean").write_bytes(b"olean")
    (root / "Poincare.olean.hash").write_bytes(b"hash")
    (root / "Poincare.ilean").write_bytes(b"ilean")
    (root / "Poincare.trace").write_bytes(b"trace")
    (root / "Poincare.sig").write_bytes(b"sig")
    (root / "Poincare.private").write_bytes(b"private")
    return lake


def test_only_the_reconstruction_artifacts_are_collected(tmp_path):
    lake = _fake_lake(tmp_path)
    files = publisher.collect_files(lake)
    names = sorted(relative.name for relative, _path in files)
    assert names == [
        "Poincare.ilean", "Poincare.olean", "Poincare.olean.hash", "Poincare.trace",
    ]
    for relative, _path in files:
        assert relative.as_posix().startswith(organ.ARTIFACT_ROOT.as_posix())


def test_the_manifest_pins_every_file_with_its_digest(tmp_path):
    lake = _fake_lake(tmp_path)
    files = publisher.collect_files(lake)
    manifest = publisher.build_manifest(
        files, [{"name": publisher.PART_NAME_TEMPLATE.format(number=0),
                 "size": 7, "sha256": "0" * 64}], 7, "1" * 64)
    assert manifest["schema"] == "coursia-lean-artifact/1"
    assert manifest["repository"] == organ.REPOSITORY
    assert manifest["release_tag"] == organ.RELEASE_TAG
    assert manifest["dependency_rev"] == organ.DEPENDENCY_REV
    assert manifest["artifact_root"] == organ.ARTIFACT_ROOT.as_posix()
    assert len(manifest["files"]) == 4
    for entry in manifest["files"]:
        assert entry["sha256"] == hashlib.sha256(
            lake.joinpath(*Path(entry["path"]).parts).read_bytes()).hexdigest()
    # Le manifeste produit est accepte par le restaurateur.
    organ.validate_manifest(manifest)


def test_the_manifest_refuses_a_foreign_artifact_root(tmp_path):
    lake = _fake_lake(tmp_path)
    files = publisher.collect_files(lake)
    manifest = publisher.build_manifest(
        files, [{"name": publisher.PART_NAME_TEMPLATE.format(number=0),
                 "size": 7, "sha256": "0" * 64}], 7, "1" * 64)
    manifest["artifact_root"] = ".lake/build/lib/lean/DifferentialGeometry"
    with pytest.raises(organ.ArtifactError, match="racine d'artefact"):
        organ.validate_manifest(manifest)


def test_a_lake_without_a_built_package_is_a_tool_error(tmp_path):
    lake = tmp_path / "vide"
    lake.mkdir()
    with pytest.raises(publisher.PublishToolError, match="racine d'artefacts absente"):
        publisher.collect_files(lake)


def test_the_tar_command_succeeds_and_lists_exactly_the_collected_files(tmp_path):
    """La commande tar doit aboutir : l'ordre des options est fragile.

    GNU tar traite tout ce qui suit `-T <liste>` comme positionnel : une
    option placée après est refusée (« These options are positional… ») et
    tar sort en erreur. Ce test rejoue la commande sur un lac de synthèse.
    """
    if shutil.which("tar") is None:
        pytest.skip("tar absent")
    lake = _fake_lake(tmp_path)
    files = publisher.collect_files(lake)
    listing = tmp_path / "files.list"
    publisher.write_listing(files, listing)
    raw = tmp_path / "archive.tar"
    with raw.open("wb") as stream:
        result = subprocess.run(
            publisher.tar_command(lake, listing),
            stdout=stream, stderr=subprocess.PIPE, text=True, check=False,
            encoding="utf-8", errors="replace",
        )
    assert result.returncode == 0, result.stderr
    members = subprocess.run(
        ["tar", "-tf", str(raw)], capture_output=True, text=True, check=True,
        encoding="utf-8", errors="replace",
    ).stdout.split()
    assert sorted(members) == sorted(relative.as_posix() for relative, _ in files)


def test_release_publication_never_takes_the_latest_banner(monkeypatch, tmp_path):
    """La commande de publication inscrite dans le script porte `--latest=false`.

    Une release d'artefact ne doit pas prendre la bannière « Latest » du
    dépôt, qui appartient au programme de cours : l'argument est dans la
    commande, pas dans une correction manuelle après coup.
    """
    captured: dict[str, list[str]] = {}

    def fake_run(command, **_kwargs):
        captured["command"] = list(command)
        return subprocess.CompletedProcess(command, 0, stdout="", stderr="")

    monkeypatch.setattr(publisher.subprocess, "run", fake_run)
    parts = [{"name": "part0001.tar.zst", "size": 10, "sha256": "0" * 64}]
    manifest = tmp_path / "manifest.json"
    manifest.write_text("{}", encoding="utf-8")
    (tmp_path / "part0001.tar.zst").write_bytes(b"x" * 10)

    publisher.publish_release("tag-test", "jsboige/CoursIA", tmp_path, parts, manifest)

    command = captured["command"]
    assert command[:3] == ["gh", "release", "create"]
    assert "tag-test" in command
    assert "--latest=false" in command
    assert str(manifest) in command
    assert str(tmp_path / "part0001.tar.zst") in command
