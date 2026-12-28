"""Tests de résolution du pivot de cache pour les attestations Lean.

Fixtures synthétiques : aucun Lake, réseau, toolchain ou cache réel n'est
utilisé. Ces témoins couvrent lacs sans dépendance et caches par toolchain.
"""

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import attest_local_build as attest  # noqa: E402


def _lake(root: Path, name: str, toolchain: str, manifest: dict) -> Path:
    path = root / name
    path.mkdir(parents=True)
    (path / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    (path / "lake-manifest.json").write_text(
        json.dumps(manifest), encoding="utf-8"
    )
    return path


def _resolved_package(packages: Path, name: str) -> None:
    package = packages / name
    package.mkdir(parents=True)
    (package / "lakefile.toml").write_text("", encoding="utf-8")


def test_lac_sans_paquet_ne_demande_pas_de_pivot_ni_jonction(tmp_path, monkeypatch):
    lake = _lake(
        tmp_path,
        "lean_game_defs",
        "leanprover/lean4:v4.35.0",
        {"packages": []},
    )
    (lake / "lakefile.toml").write_text("", encoding="utf-8")
    packages = lake / attest.WARM_PACKAGES
    packages.mkdir(parents=True)
    monkeypatch.setattr(attest, "run_lake_build", lambda *a, **k: {
        "ok": True, "lake": "lean_game_defs", "exit_code": 0, "jobs": 14,
        "errors": [],
    })

    pivot = attest.resolve_cache_pivot(lake, candidates=[])
    prepared = attest.prepare_lake(lake, tmp_path / "missing-cache")
    built = attest.build_lake(
        {"lake": "lean_game_defs", "project-path": lake.name},
        tmp_path,
        tmp_path / "missing-cache",
        timeout=1,
        project_cache_dir=tmp_path / "project-cache",
    )

    assert pivot == {
        "ok": True,
        "pivot": None,
        "toolchain": "leanprover/lean4:v4.35.0",
        "cache": "not-needed",
        "pivots": [],
        "rejects": [],
    }
    assert prepared["ok"] is True
    assert prepared["junction"] is False
    assert prepared["cache"] == "not-needed"
    assert built["ok"] is True
    assert built["cache"] == "not-needed"
    assert built["junction"] is False
    assert built["cache_state"]["reason"] == "cache non requis : lac sans dependance"
    assert not packages.is_symlink()


def test_pivot_de_toolchain_435_est_selectionne(tmp_path):
    packages = {"packages": [{"name": "mathlib", "type": "git"}]}
    lake = _lake(
        tmp_path, "target", "leanprover/lean4:v4.35.0", packages
    )
    pivot = _lake(
        tmp_path, "pivot-435", "leanprover/lean4:v4.35.0", packages
    )
    warm_packages = pivot / attest.WARM_PACKAGES
    _resolved_package(warm_packages, "mathlib")
    (warm_packages / "mathlib" / ".lake" / "build").mkdir(parents=True)
    _resolved_package(warm_packages, "batteries")
    _resolved_package(warm_packages, "Qq")
    # Le lake demande ces trois paquets ; le pivot en sert exactement le graphe.
    (lake / attest.WARM_PACKAGES).mkdir(parents=True)

    result = attest.resolve_cache_pivot(lake, [pivot])

    assert result["ok"] is True
    assert result["toolchain"] == "leanprover/lean4:v4.35.0"
    assert result["pivot"] == str(pivot)


def test_pivot_mathlib_au_manifeste_divergent_est_refuse(tmp_path):
    target_manifest = {
        "packages": [{
            "name": "mathlib", "type": "git", "url": "https://example/mathlib",
            "rev": "wanted",
        }]
    }
    pivot_manifest = {
        "packages": [{
            "name": "mathlib", "type": "git", "url": "https://example/mathlib",
            "rev": "other",
        }]
    }
    lake = _lake(
        tmp_path, "target", "leanprover/lean4:v4.35.0", target_manifest
    )
    pivot = _lake(
        tmp_path, "pivot", "leanprover/lean4:v4.35.0", pivot_manifest
    )
    warm_packages = pivot / attest.WARM_PACKAGES
    _resolved_package(warm_packages, "mathlib")
    (warm_packages / "mathlib" / ".lake" / "build").mkdir(parents=True)
    (lake / attest.WARM_PACKAGES).mkdir(parents=True)

    result = attest.resolve_cache_pivot(lake, [pivot])

    compatibility = attest.check_cache_compatibility(lake, pivot)

    assert compatibility["ok"] is False
    assert "rev different" in compatibility["reason"]
    assert result["ok"] is False
    assert result["reason"] == "no-compatible-warm-cache"
    assert result["toolchain"] == "leanprover/lean4:v4.35.0"
    assert "rev different" in result["detail"]
    assert result["rejects"] == [
        "pivot ecarte : {}".format(compatibility["reason"])
    ]
