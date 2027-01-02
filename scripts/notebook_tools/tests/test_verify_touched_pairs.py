"""Tests de verify_touched_pairs.py (#32027 F3) : bornage PR-scopé de
`--verify-recorded-sha`.

Contrats épinglés :
- build_indexes lit les fichiers d'entrée de premier niveau, ignore les
  fichiers de méta (`_schema.yaml`) et les sous-dossiers d'audits ;
- touched_pairs rattache un chemin déclaré (python/csharp/rust) et un
  fichier du registre (entrée ou audit) à la bonne paire, et ignore les
  chemins hors registre ;
- _verify_one propage l'exit code de l'organe et rend None quand le
  rapport JSON est illisible (panne d'outil, jamais un constat) ;
- main rend 0 sans paire touchée, 1 sur MISMATCH, 2 sur panne d'outil.
"""

from __future__ import annotations

import json
import os
import sys
import textwrap
from pathlib import Path

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "jumeaux"))

import verify_touched_pairs as vtp  # noqa: E402


def _write_entry(registry: Path, slug: str, name: str, **sides: str) -> None:
    lines = [f'- name: "{name}"', "  family: Fam/Test"]
    for side, path in sides.items():
        lines.append(f"  {side}: {path}")
    (registry / f"{slug}.yaml").write_text(
        "\n".join(lines) + "\n", encoding="utf-8"
    )


@pytest.fixture()
def registry(tmp_path: Path) -> Path:
    reg = tmp_path / "twin_pairs.d"
    reg.mkdir()
    _write_entry(
        reg,
        "alpha",
        "Alpha-01",
        python="nb/Alpha-01-Python.ipynb",
        csharp="nb/Alpha-01-CSharp.ipynb",
    )
    _write_entry(
        reg,
        "beta",
        "Beta-02",
        python="nb/Beta-02-Python.ipynb",
        rust="nb/Beta-02-Rust.ipynb",
    )
    (reg / "_schema.yaml").write_text("- name: 'SCHEMA'\n", encoding="utf-8")
    audit_dir = reg / "alpha"
    audit_dir.mkdir()
    (audit_dir / "0001-2026-01-01-lane.yaml").write_text(
        "date: 2026-01-01\n", encoding="utf-8"
    )
    return reg


def test_build_indexes_maps_all_sides_and_ignores_meta(registry: Path) -> None:
    path_to_name, slug_to_names = vtp.build_indexes(registry)
    assert path_to_name["nb/Alpha-01-Python.ipynb"] == "Alpha-01"
    assert path_to_name["nb/Alpha-01-CSharp.ipynb"] == "Alpha-01"
    assert path_to_name["nb/Beta-02-Rust.ipynb"] == "Beta-02"
    assert "SCHEMA" not in slug_to_names.values()
    assert slug_to_names == {"alpha": ["Alpha-01"], "beta": ["Beta-02"]}


def test_touched_pairs_by_declared_path(registry: Path) -> None:
    indexes = vtp.build_indexes(registry)
    touched = vtp.touched_pairs(
        ["nb/Beta-02-Rust.ipynb", "README.md"], registry, registry.parent, *indexes
    )
    assert touched == {"Beta-02"}


def test_build_indexes_finds_fiche_in_mirror_subfolder(tmp_path: Path) -> None:
    """Disposition miroir (#31742) : une fiche déplacée sous
    `twin_pairs.d/<famille>/<slug>.yaml` reste lue par `build_indexes`.

    Controle negatif : avec la lecture plate d'avant (`glob("*.yaml")`), la
    paire n'entre pas dans les index et le controle reste vert sans la voir.
    """
    reg = tmp_path / "twin_pairs.d"
    sub = reg / "GenAI" / "FallacyDetection"
    sub.mkdir(parents=True)
    _write_entry(
        sub,
        "fallacy-03",
        "Fallacy-03",
        python="nb/Fallacy-03-Python.ipynb",
        csharp="nb/Fallacy-03-CSharp.ipynb",
    )
    audit_dir = sub / "fallacy-03"
    audit_dir.mkdir()
    (audit_dir / "0001-2026-12-31-lane.yaml").write_text(
        "date: 2026-12-31\n", encoding="utf-8"
    )
    path_to_name, slug_to_names = vtp.build_indexes(reg)
    assert path_to_name["nb/Fallacy-03-Python.ipynb"] == "Fallacy-03"
    assert path_to_name["nb/Fallacy-03-CSharp.ipynb"] == "Fallacy-03"
    assert slug_to_names == {"fallacy-03": ["Fallacy-03"]}
    touched = vtp.touched_pairs(
        ["nb/Fallacy-03-CSharp.ipynb"], reg, reg.parent, path_to_name, slug_to_names
    )
    assert touched == {"Fallacy-03"}


@pytest.mark.parametrize(
    "changed",
    [
        # Attestation déplacée sous la disposition miroir.
        "twin_pairs.d/GameTheory/MultiAgentRL/gametheory-17g/0004-2026-12-31-lane.yaml",
        # Fiche déplacée sous la disposition miroir.
        "twin_pairs.d/GameTheory/MultiAgentRL/gametheory-17g.yaml",
        # Attestation à plat (forme historique).
        "twin_pairs.d/gametheory-17g/0004-2026-12-31-lane.yaml",
        # Fiche à plat : le nom de fichier est `<slug>.yaml`, jamais
        # `<slug>.yaml` pris comme segment (avant : aucun match).
        "twin_pairs.d/gametheory-17g.yaml",
    ],
)
def test_touched_pairs_mirror_and_flat_registry_paths(
    tmp_path: Path, changed: str
) -> None:
    """Le slug vient du dossier parent d'une attestation et du nom sans
    extension d'une fiche, à n'importe quelle profondeur (#31742, revue
    de #36199). Avant : le premier segment servait de slug — pour une
    paire déplacée, c'était le nom de la famille, aucune paire trouvée.
    """
    reg = tmp_path / "twin_pairs.d"
    sub = reg / "GameTheory" / "MultiAgentRL"
    sub.mkdir(parents=True)
    _write_entry(
        sub,
        "gametheory-17g",
        "GameTheory-17g",
        python="nb/GameTheory-17g-Python.ipynb",
        csharp="nb/GameTheory-17g-CSharp.ipynb",
    )
    audit_dir = sub / "gametheory-17g"
    audit_dir.mkdir()
    (audit_dir / "0004-2026-12-31-lane.yaml").write_text(
        "date: 2026-12-31\n", encoding="utf-8"
    )
    indexes = vtp.build_indexes(reg)
    assert vtp.touched_pairs(
        [changed], reg, reg.parent, *indexes
    ) == {"GameTheory-17g"}


def test_touched_pairs_by_registry_entry_and_audit(registry: Path) -> None:
    # Chemins relatifs à la racine, comme `git diff --name-only` les rend :
    # un préfixe de registre absolu ne matcherait jamais (bug corrigé).
    indexes = vtp.build_indexes(registry)
    touched = vtp.touched_pairs(
        [
            "twin_pairs.d/alpha.yaml",
            "twin_pairs.d/alpha/0001-2026-01-01-lane.yaml",
        ],
        registry,
        registry.parent,
        *indexes,
    )
    assert touched == {"Alpha-01"}


def _stub_tool(tmp_path: Path, *, report: dict | None, exit_code: int) -> Path:
    tool = tmp_path / "stub_tool.py"
    body = textwrap.dedent(
        f"""
        import json, sys
        if {report is not None}:
            print(json.dumps({report!r}))
        sys.exit({exit_code})
        """
    )
    tool.write_text(body, encoding="utf-8")
    return tool


def test_verify_one_propagates_exit_and_report(tmp_path: Path) -> None:
    report = {
        "mode": "verify_recorded_sha",
        "pairs": [{"name": "Alpha-01", "status": "MISMATCH"}],
    }
    tool = _stub_tool(tmp_path, report=report, exit_code=1)
    exit_code, parsed = vtp._verify_one(tmp_path, tool, "Alpha-01")
    assert exit_code == 1
    assert parsed == report


def test_verify_one_unreadable_report_is_none(tmp_path: Path) -> None:
    tool = _stub_tool(tmp_path, report=None, exit_code=3)
    exit_code, parsed = vtp._verify_one(tmp_path, tool, "Alpha-01")
    assert exit_code == 3
    assert parsed is None


def _run_main(
    monkeypatch: pytest.MonkeyPatch,
    registry: Path,
    changed: list[str],
    verify_results: dict[str, tuple[int, dict | None]],
    capsys: pytest.CaptureFixture[str],
) -> int:
    # main() exige l'organe canonique sous <repo>/scripts/notebook_tools/ :
    # un fichier factice suffit, _verify_one est monkeypatché.
    tool_dir = registry.parent / "scripts" / "notebook_tools"
    tool_dir.mkdir(parents=True, exist_ok=True)
    (tool_dir / "check_twin_parity.py").write_text("# stub\n", encoding="utf-8")
    monkeypatch.setattr(vtp, "_changed_files", lambda root, base: list(changed))
    monkeypatch.setattr(
        vtp,
        "_verify_one",
        lambda root, tool, name: verify_results[name],
    )
    rc = vtp.main(
        ["--base", "abc123", "--repo-root", str(registry.parent), "--registry", str(registry)]
    )
    return rc


def test_main_no_touched_pair_is_green(
    monkeypatch: pytest.MonkeyPatch,
    registry: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    # tool/registry checks in main() need a real check_twin_parity.py path :
    # monkeypatch the is_file guard by pointing repo-root at a fixture tree.
    rc = _run_main(monkeypatch, registry, ["README.md"], {}, capsys)
    out = json.loads(capsys.readouterr().out)
    assert out["total"] == 0 and out["touched"] == []


def test_main_mismatch_is_red(
    monkeypatch: pytest.MonkeyPatch,
    registry: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    report = {
        "mode": "verify_recorded_sha",
        "pairs": [{"name": "Alpha-01", "status": "MISMATCH"}],
    }
    rc = _run_main(
        monkeypatch,
        registry,
        ["nb/Alpha-01-Python.ipynb"],
        {"Alpha-01": (1, report)},
        capsys,
    )
    assert rc == 1
    out = json.loads(capsys.readouterr().out)
    assert out["mismatch"] == 1 and out["ok"] == 0


def test_main_tool_failure_is_distinct_exit_2(
    monkeypatch: pytest.MonkeyPatch,
    registry: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    rc = _run_main(
        monkeypatch,
        registry,
        ["nb/Alpha-01-Python.ipynb"],
        {"Alpha-01": (2, None)},
        capsys,
    )
    assert rc == 2
    out = json.loads(capsys.readouterr().out)
    assert out["tool_failure"] == 1 and out["mismatch"] == 0
