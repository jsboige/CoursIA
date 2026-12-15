"""Tests de la racine des pivots de scripts/lean/attest_local_build.py (#32239).

Sur Windows, `lean.exe` (elan) n'est **pas** `longPathAware` : un chemin
absolu de plus de 260 caracteres echoue en `failed to write` (#32239). La
racine des pivots -- ou le cache chaud est pose -- est donc un levier
reel, d'ou la surcharge exposee (`--pivots-root`, variable
`COURSIA_LEAN_PIVOT_ROOT`) et la mesure de profondeur (`--measure-paths`).

Couvre :
- `pivot_root()` : defaut inchange, surcharge par la variable ;
- `measure_pivot_depth` : chemin le plus long, fichier concerne, compte,
  exclusion de `.git` ;
- le cablage de la CLI : `--pivots-root` ecrit la variable, `--measure-paths`
  rend la mesure dans la sortie JSON et avertit au-dela de 260 caracteres.

Fixtures synthetiques sous ``tmp_path``. Aucun lake, aucun reseau.
"""

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import attest_local_build as organ  # noqa: E402


def _arborescence(root: Path) -> Path:
    """Petit arbre factice : un fichier long et un fichier court."""
    deep = root / "differential" / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean" / "lake"
    deep.mkdir(parents=True)
    (deep / "Court.lean").write_text("x", encoding="utf-8")
    (deep / "UnModuleAuNomTresLong.lean").write_text("x", encoding="utf-8")
    git_dir = root / "differential" / ".git"
    git_dir.mkdir(parents=True)
    (git_dir / "index").write_text("x" * 500, encoding="utf-8")
    return deep


def test_le_defaut_de_la_racine_des_pivots_est_unchange(monkeypatch):
    monkeypatch.delenv(organ.PIVOT_ROOT_ENV, raising=False)
    assert organ.pivot_root() == organ.REPO_ROOT.parent / "coursia-lean-pivots"


def test_la_variable_d_environnement_surcharge_la_racine(monkeypatch, tmp_path):
    monkeypatch.setenv(organ.PIVOT_ROOT_ENV, str(tmp_path))
    assert organ.pivot_root() == tmp_path


def test_la_mesure_nomme_le_chemin_le_plus_long(tmp_path):
    _arborescence(tmp_path)
    mesure = organ.measure_pivot_depth(tmp_path)
    attendu = max(
        len(str(p))
        for p in tmp_path.rglob("*")
        if p.is_file() and ".git" not in p.parts
    )
    assert mesure["longest"] == attendu
    assert mesure["path"].endswith("UnModuleAuNomTresLong.lean")
    assert mesure["files"] == 2  # `.git` est exclu
    assert mesure["truncated"] is False


def test_la_mesure_sur_une_racine_absente_ne_leve_pas(tmp_path):
    mesure = organ.measure_pivot_depth(tmp_path / "absent")
    assert mesure["longest"] == 0
    assert mesure["files"] == 0


def test_la_cli_surcharge_la_racine_et_rend_la_mesure(monkeypatch, tmp_path, capsys):
    monkeypatch.setenv(organ.PIVOT_ROOT_ENV, "valeur-avant")
    _arborescence(tmp_path)

    def _attest_faux(pr, repo, timeout, dry_run, **kwargs):
        return {"pr": pr, "ok": True, "dry_run": True, "reason": "stub"}

    monkeypatch.setattr(organ, "attest", _attest_faux)
    code = organ.main(
        [
            "32167",
            "--dry-run",
            "--json",
            "--pivots-root",
            str(tmp_path),
            "--measure-paths",
        ]
    )
    assert code == 0
    # La variable porte la surcharge : `pivot_root()` la lit a chaque appel.
    assert organ.os.environ[organ.PIVOT_ROOT_ENV] == str(tmp_path)
    charge = json.loads(capsys.readouterr().out)
    assert charge["pivot_depth"]["files"] == 2


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(pytest.main([__file__, "-v"]))
