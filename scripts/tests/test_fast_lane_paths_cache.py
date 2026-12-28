"""Tests de `--paths` et du cache de verdicts (#27012 point 2b).

Le cache ne reutilise que des verdicts PASS (rc == 0) pour un couple
(tree-hash de HEAD, sha resolu de la base) identique : un echec est toujours
rejoue, un arbre modifie ne hit jamais, et les gardes delta (verdict issu
d'une bascule d'arbre) ne sont jamais caches.

Le harnais suit la forme de `test_fast_lane.py` : toutes les tranches du
moteur sont videes par enumeration (jamais par liste apprise), `run_argv` /
`run_iter` / `git` / `emit_check_run` sont neutralises, et `RUNNER_TEMP`
pointe vers `tmp_path` -- le cache vit donc dans le repertoire du test.

Les gardes iteratifs exigent que les fichiers modifies EXISTENT reellement
sur disque (`(REPO_ROOT / f).is_file()`, fidelite aux boucles d'origine) :
les tests iteratifs utilisent donc de vrais fichiers du depot (scripts/ci/).
"""
import json
import subprocess
import sys
from pathlib import Path

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CI_DIR))

import fast_lane  # noqa: E402
from fast_lane_registry import Guard  # noqa: E402

# Fichiers REELS du depot (worktree), pour les gardes iteratifs :
# le moteur ne les itere que s'ils existent sur disque.
_F_MAIN = "scripts/ci/fast_lane.py"
_F_REGISTRY = "scripts/ci/fast_lane_registry.py"
_F_SCOPE = "scripts/ci/fast_lane_scope.py"


def _g(name, paths=(), argv=("true",), **kw):
    return Guard(name=name, argv=list(argv), source="test-27012",
                 paths=list(paths), **kw)


def _arm(monkeypatch, tmp_path, guards, changed,
         run_rc=0, run_log="ok", tree="tree0001", base="base0001"):
    """Amene `main()` jusqu'a un passage complet, sans depot reel.

    Rend un dict avec `calls` (chaque execution de garde), `published`
    (check-runs emis) et `state` (tree / base / changed mutables entre deux
    passages -- c'est ce qui permet de tester la cle du cache).
    """
    calls: list = []
    published: list = []
    state = {"tree": tree, "base": base, "changed": list(changed)}

    def run_argv(argv, ctx):
        calls.append(("argv", tuple(argv)))
        return run_rc, run_log

    def run_iter(argv, paths, ctx, warn_rc=(), fail_on_all_warn=False):
        calls.append(("iter", tuple(argv), tuple(paths)))
        return run_rc, run_log

    for _name in sorted(n for n in vars(fast_lane)
                        if n.startswith("TRANCHE") or n.endswith("GUARDS")
                        or n == "PILOT"):
        monkeypatch.setattr(fast_lane, _name, [])
    monkeypatch.setattr(fast_lane, "PILOT", list(guards))
    monkeypatch.setattr(fast_lane, "changed_files",
                        lambda _ref: list(state["changed"]))
    monkeypatch.setattr(fast_lane, "run_argv", run_argv)
    monkeypatch.setattr(fast_lane, "run_iter", run_iter)

    def fake_git(*args):
        if args[:1] == ("rev-parse",) and len(args) > 1:
            if "HEAD^{tree}" in args[1]:
                return subprocess.CompletedProcess(args, 0, state["tree"], "")
            return subprocess.CompletedProcess(args, 0, state["base"], "")
        return subprocess.CompletedProcess(args, 0, "", "")

    monkeypatch.setattr(fast_lane, "git", fake_git)
    monkeypatch.setattr(fast_lane, "emit_check_run",
                        lambda *a, **k: published.append(a))
    monkeypatch.setenv("RUNNER_TEMP", str(tmp_path))
    return {"calls": calls, "published": published, "state": state}


_MAIN_ARGS = ["--base-ref", "origin/main", "--dry-run"]


# ---------------------------------------------------------------------------
# 1. --paths : restriction du perimetre
# ---------------------------------------------------------------------------

def test_paths_restreint_le_perimetre(monkeypatch, tmp_path):
    guards = [_g("g-scripts", ["scripts/**"], argv=("echo", "scripts")),
              _g("g-notebooks", ["MyIA.AI.Notebooks/**"],
                 argv=("echo", "notebooks")),
              _g("g-global", argv=("echo", "global"))]
    env = _arm(monkeypatch, tmp_path, guards,
               [_F_MAIN, "MyIA.AI.Notebooks/x.ipynb"])
    rc = fast_lane.main(_MAIN_ARGS + ["--paths", _F_MAIN])
    assert rc == 0
    executed = {c[1] for c in env["calls"]}
    assert ("echo", "scripts") in executed
    assert ("echo", "global") in executed  # un garde sans paths tourne toujours
    assert ("echo", "notebooks") not in executed


def test_sans_paths_tous_les_gardes_tournent(monkeypatch, tmp_path):
    guards = [_g("g-scripts", ["scripts/**"], argv=("echo", "scripts")),
              _g("g-notebooks", ["MyIA.AI.Notebooks/**"],
                 argv=("echo", "notebooks"))]
    env = _arm(monkeypatch, tmp_path, guards,
               [_F_MAIN, "MyIA.AI.Notebooks/x.ipynb"])
    rc = fast_lane.main(_MAIN_ARGS)
    assert rc == 0
    executed = {c[1] for c in env["calls"]}
    assert executed == {("echo", "scripts"), ("echo", "notebooks")}


def test_paths_sans_correspondance_ne_laisse_que_les_gardes_generaux(
        monkeypatch, tmp_path):
    guards = [_g("g-notebooks", ["MyIA.AI.Notebooks/**"],
                 argv=("echo", "notebooks")),
              _g("g-global", argv=("echo", "global"))]
    env = _arm(monkeypatch, tmp_path, guards, ["README.md"])
    rc = fast_lane.main(_MAIN_ARGS + ["--paths", "scripts/**"])
    assert rc == 0
    executed = {c[1] for c in env["calls"]}
    assert executed == {("echo", "global")}


# ---------------------------------------------------------------------------
# 2. Cache de verdicts : hit sur (tree, base) identique, PASS seulement
# ---------------------------------------------------------------------------

def test_cache_reutilise_un_verdict_pass(monkeypatch, tmp_path):
    guards = [_g("g1", argv=("echo", "one"))]
    env = _arm(monkeypatch, tmp_path, guards, [_F_MAIN])
    assert fast_lane.main(_MAIN_ARGS) == 0
    assert len(env["calls"]) == 1
    assert (tmp_path / "verdict_cache.json").exists()
    env["calls"].clear()
    assert fast_lane.main(_MAIN_ARGS) == 0
    assert env["calls"] == []  # rien n'est re-execute : verdict reutilise


def test_un_echec_est_toujours_rejoue(monkeypatch, tmp_path):
    guards = [_g("g1", argv=("echo", "one"))]
    env = _arm(monkeypatch, tmp_path, guards, [_F_MAIN],
               run_rc=1, run_log="boom")
    fast_lane.main(_MAIN_ARGS)
    assert len(env["calls"]) == 1
    env["calls"].clear()
    fast_lane.main(_MAIN_ARGS)
    assert len(env["calls"]) == 1  # rejoue : un echec n'est jamais mis en cache


def test_un_arbre_different_ne_hit_jamais(monkeypatch, tmp_path):
    guards = [_g("g1", argv=("echo", "one"))]
    env = _arm(monkeypatch, tmp_path, guards, [_F_MAIN], tree="treeA")
    fast_lane.main(_MAIN_ARGS)
    assert len(env["calls"]) == 1
    env["state"]["tree"] = "treeB"
    env["calls"].clear()
    fast_lane.main(_MAIN_ARGS)
    assert len(env["calls"]) == 1  # tree-hash different : miss, re-execute


def test_une_base_differente_ne_hit_jamais(monkeypatch, tmp_path):
    guards = [_g("g1", argv=("echo", "one"))]
    env = _arm(monkeypatch, tmp_path, guards, [_F_MAIN], base="baseA")
    fast_lane.main(_MAIN_ARGS)
    assert len(env["calls"]) == 1
    env["state"]["base"] = "baseB"
    env["calls"].clear()
    fast_lane.main(_MAIN_ARGS)
    assert len(env["calls"]) == 1


def test_no_cache_desactive_le_cache(monkeypatch, tmp_path):
    guards = [_g("g1", argv=("echo", "one"))]
    env = _arm(monkeypatch, tmp_path, guards, [_F_MAIN])
    fast_lane.main(_MAIN_ARGS + ["--no-cache"])
    assert not (tmp_path / "verdict_cache.json").exists()
    env["calls"].clear()
    fast_lane.main(_MAIN_ARGS + ["--no-cache"])
    assert len(env["calls"]) == 1  # pas de cache : re-execute


def test_cache_desactive_si_tree_hash_illisible(monkeypatch, tmp_path):
    guards = [_g("g1", argv=("echo", "one"))]
    env = _arm(monkeypatch, tmp_path, guards, [_F_MAIN])
    env["state"]["tree"] = ""  # git rev-parse rend un vide : cle partielle
    fast_lane.main(_MAIN_ARGS)
    assert len(env["calls"]) == 1
    env["calls"].clear()
    fast_lane.main(_MAIN_ARGS)
    assert len(env["calls"]) == 1  # cache desactive : re-execute


# ---------------------------------------------------------------------------
# 3. Gardes iteratifs : la cle inclut les fichiers iteres
# ---------------------------------------------------------------------------

def test_iter_guard_cache_sur_les_memes_fichiers(monkeypatch, tmp_path):
    g = _g("giter", ["scripts/**/*.py"], iterates_paths=True,
           argv=("echo", "iter"))
    env = _arm(monkeypatch, tmp_path, [g], [_F_MAIN, _F_REGISTRY])
    assert fast_lane.main(_MAIN_ARGS) == 0
    assert len(env["calls"]) == 1
    assert env["calls"][0][2] == (_F_MAIN, _F_REGISTRY)  # tries
    env["calls"].clear()
    assert fast_lane.main(_MAIN_ARGS) == 0
    assert env["calls"] == []  # memes fichiers : verdict reutilise


def test_iter_guard_miss_si_le_differente_change(monkeypatch, tmp_path):
    g = _g("giter", ["scripts/**/*.py"], iterates_paths=True,
           argv=("echo", "iter"))
    env = _arm(monkeypatch, tmp_path, [g], [_F_MAIN, _F_REGISTRY])
    fast_lane.main(_MAIN_ARGS)
    assert len(env["calls"]) == 1
    env["state"]["changed"] = [_F_MAIN, _F_REGISTRY, _F_SCOPE]
    env["calls"].clear()
    fast_lane.main(_MAIN_ARGS)
    assert len(env["calls"]) == 1  # fichier ajoute : les cles different


# ---------------------------------------------------------------------------
# 4. Gardes delta : jamais caches
# ---------------------------------------------------------------------------

def test_garde_delta_jamais_cache(monkeypatch, tmp_path):
    g = Guard(name="gdelta", argv=("echo", "head"), source="test-27012",
              delta_argv=["echo", "delta"], swap_paths=["x"])
    env = _arm(monkeypatch, tmp_path, [g], [_F_MAIN])
    args = ["--base-ref", "origin/main", "--dry-run",
            "--base-sha", "dead" * 10, "--head-sha", "beef" * 10]
    assert fast_lane.main(args) == 0
    # un passage complet : scan HEAD (phase 1) + scan base (phase 2)
    # + comparaison delta (phase 3). Le garde delta n'entre nulle part
    # dans la chaine de cache.
    head_scans = [c for c in env["calls"] if c[1] == ("echo", "head")]
    delta_scans = [c for c in env["calls"] if c[1] == ("echo", "delta")]
    assert len(head_scans) == 2
    assert len(delta_scans) == 1
    cache_file = tmp_path / "verdict_cache.json"
    assert cache_file.exists()
    data = json.loads(cache_file.read_text(encoding="utf-8"))
    assert not any("gdelta" in k for k in data), (
        "un garde delta ne doit jamais entrer dans le cache")
    env["calls"].clear()
    assert fast_lane.main(args) == 0
    # second passage : meme compte, aucun verdict reutilise
    assert len([c for c in env["calls"] if c[1] == ("echo", "head")]) == 2
    assert len([c for c in env["calls"] if c[1] == ("echo", "delta")]) == 1