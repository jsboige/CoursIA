"""Phase 1 de la voie rapide a plusieurs gardes de front (#25510).

Le contrat : executer de front ne change ni les verdicts, ni leur ordre dans le
journal, ni le cache, ni le code de sortie. Le harnais est celui de
`test_fast_lane_paths_cache.py` : registre vide par enumeration, `run_argv` /
`run_iter` / `git` / `emit_check_run` neutralises, `RUNNER_TEMP` sous
`tmp_path`.
"""
import json
import sys
import threading
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))

from test_fast_lane_paths_cache import (  # noqa: E402
    _F_MAIN, _F_REGISTRY, _MAIN_ARGS, _arm, _g, fast_lane)


def _organ(table):
    """`run_argv` factice : rc et journal pris dans `table` par argv[-1]."""
    def run_argv(argv, ctx):
        return table[argv[-1]]
    return run_argv


def _guards():
    return [
        _g("lent", argv=("scan", "lent")),
        _g("rouge", argv=("scan", "rouge"), blocking=True),
        _g("pre-ko", argv=("scan", "jamais"), pre_argv=["pre", "ko"]),
        _g("iter", ["scripts/ci/*.py"], argv=("iter", "{path}"),
           iterates_paths=True),
        _g("vert", argv=("scan", "vert")),
    ]


_TABLE = {"lent": (0, "lent ok"), "rouge": (1, "rouge ko"),
          "ko": (3, "pre ko"), "vert": (0, "vert ok")}


def _passage(monkeypatch, tmp_path, capsys, jobs):
    tmp_path.mkdir()
    env = _arm(monkeypatch, tmp_path, _guards(), [_F_MAIN, _F_REGISTRY])
    monkeypatch.setattr(fast_lane, "run_argv", _organ(_TABLE))
    monkeypatch.setenv("FAST_LANE_JOBS", str(jobs))
    # Sans --dry-run, pour voir passer les check-runs (emission neutralisee).
    rc = fast_lane.main(["--base-ref", "origin/main", "--repo", "o/r",
                         "--head-sha", "a" * 40, "--no-cache", "--no-shadow"])
    lignes = [li for li in capsys.readouterr().out.splitlines()
              if li.startswith("[fast-lane] ph") or "pre-contr" in li]
    return rc, lignes, [p[2:4] for p in env["published"]]


def test_de_front_ou_en_serie_memes_verdicts_meme_ordre(
        monkeypatch, tmp_path, capsys):
    serie = _passage(monkeypatch, tmp_path / "s", capsys, 1)
    front = _passage(monkeypatch, tmp_path / "f", capsys, 3)
    assert front == serie
    rc, lignes, _ = front
    assert rc == 1  # le garde rouge bloque dans les deux cas
    assert [li.split(" : ")[0] for li in lignes] == [
        "[fast-lane] phase 1 lent",
        "[fast-lane] phase 1 rouge",
        "[fast-lane] pre-contrôle pre-ko",
        "[fast-lane] phase 1 iter (iter sur 2 fichier(s))",
        "[fast-lane] phase 1 vert",
    ]


def test_les_gardes_tournent_reellement_de_front(monkeypatch, tmp_path):
    """Temoin : trois gardes s'attendent mutuellement a une barriere.

    En serie, la barriere ne serait jamais franchie et le delai la casserait ;
    le test ne depend donc d'aucune mesure de duree.
    """
    _arm(monkeypatch, tmp_path,
         [_g(f"g{i}", argv=("scan", str(i))) for i in range(3)], [_F_MAIN])
    barriere = threading.Barrier(3, timeout=20)

    def run_argv(argv, ctx):
        barriere.wait()
        return 0, "ok"

    monkeypatch.setattr(fast_lane, "run_argv", run_argv)
    monkeypatch.setenv("FAST_LANE_JOBS", "3")
    assert fast_lane.main(_MAIN_ARGS) == 0


def test_en_serie_un_seul_garde_a_la_fois(monkeypatch, tmp_path):
    _arm(monkeypatch, tmp_path,
         [_g(f"g{i}", argv=("scan", str(i))) for i in range(4)], [_F_MAIN])
    fils = set()

    def run_argv(argv, ctx):
        fils.add(threading.get_ident())
        return 0, "ok"

    monkeypatch.setattr(fast_lane, "run_argv", run_argv)
    monkeypatch.setenv("FAST_LANE_JOBS", "1")
    assert fast_lane.main(_MAIN_ARGS) == 0
    assert fils == {threading.get_ident()}


def test_le_cache_est_ecrit_et_relu_de_front(monkeypatch, tmp_path):
    env = _arm(monkeypatch, tmp_path, _guards(), [_F_MAIN, _F_REGISTRY])
    vus = []

    def run_argv(argv, ctx):
        vus.append(argv[-1])
        return _TABLE[argv[-1]]

    monkeypatch.setattr(fast_lane, "run_argv", run_argv)
    monkeypatch.setenv("FAST_LANE_JOBS", "3")
    assert fast_lane.main(_MAIN_ARGS + ["--no-shadow"]) == 1
    memorises = json.loads((tmp_path / "verdict_cache.json").read_text("utf-8"))
    assert len(memorises) == 3  # lent, iter, vert : jamais un rouge
    vus.clear()
    env["calls"].clear()
    assert fast_lane.main(_MAIN_ARGS + ["--no-shadow"]) == 1
    assert sorted(vus) == ["ko", "rouge"]  # seuls les echecs sont rejoues
    assert env["calls"] == []


def test_une_exception_dans_un_garde_remonte(monkeypatch, tmp_path):
    """Un plantage du moteur ne devient ni un vert ni un silence."""
    _arm(monkeypatch, tmp_path, _guards(), [_F_MAIN])

    def run_argv(argv, ctx):
        raise RuntimeError("moteur casse")

    monkeypatch.setattr(fast_lane, "run_argv", run_argv)
    monkeypatch.setenv("FAST_LANE_JOBS", "3")
    with pytest.raises(RuntimeError, match="moteur casse"):
        fast_lane.main(_MAIN_ARGS)


@pytest.mark.parametrize("valeur, coeurs, attendu", [
    ("1", 8, 1), ("6", 2, 6), ("", 2, 2), ("", 16, fast_lane.MAX_PHASE1_JOBS),
    ("0", 2, 2), ("abc", 1, 1), ("", None, 1),
])
def test_nombre_de_gardes_de_front(monkeypatch, valeur, coeurs, attendu):
    monkeypatch.setenv("FAST_LANE_JOBS", valeur)
    monkeypatch.setattr(fast_lane.os, "cpu_count", lambda: coeurs)
    assert fast_lane.phase1_jobs() == attendu
