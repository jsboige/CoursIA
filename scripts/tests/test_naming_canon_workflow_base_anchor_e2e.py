"""Temoin de bout en bout du naming-canon advisory, avec les outils reels."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from scripts.tests.test_naming_canon_workflow_base_anchor import (
    _FakeGitHubAPI,
    _commit,
    _github_context,
    _git,
    _has_commit,
    _isolated_git_env,
    _repo_root,
    _run_steps,
    _sandbox_env,
    _steps,
    _text,
)


# --- temoin de bout en bout : les quatre blocs, les vrais outils ----------------


_TOOLCHAIN = (
    "check_naming_canon_ratchet.py",
    "inventory_notebook_names.py",
    "inventory_names_classify.py",
    "inventory_names_strict.py",
    "naming_canon.py",
    "check_kernel_suffix_canon.py",
)
_SERIES = Path("MyIA.AI.Notebooks") / "SeriesA"
# Canon strict (#31801) : prefixe de serie, numero paddle, suffixe de noyau.
_CANON = _SERIES / "Demo-01-Alpha-Python.ipynb"
_OFF_CANON_PADDING = _SERIES / "Demo-2-Beta-Python.ipynb"  # numero non paddle
_OFF_CANON_PADDING_RENAMED = _SERIES / "Demo-02-Beta-Python.ipynb"
_OFF_CANON_NEW = _SERIES / "mon_carnet.ipynb"  # ni prefixe, ni suffixe

# (PR, code de sortie du cliquet, comptages `base=N tete=M`, delta, base de fusion attendue)
_ACCEPTANCE = [
    (1, 0, "base=1 tete=1", "+0", "fork_point"),
    (2, 1, "base=1 tete=2", "+1", "fork_point"),
    (3, 0, "base=0 tete=0", "+0", "event_base"),
]


@pytest.fixture
def fake_api_factory():
    """Ouvre des API locales et les ferme a la fin du test."""
    servers: list[_FakeGitHubAPI] = []

    def _open(
        table: dict[str, str | int | None],
        failures: list[int] | None = None,
        failure_headers: list[dict[str, str]] | None = None,
    ) -> _FakeGitHubAPI:
        api = _FakeGitHubAPI(table, failures, failure_headers)
        servers.append(api)
        return api

    yield _open
    for api in servers:
        api.close()


def _notebook() -> str:
    return json.dumps(
        {
            "cells": [],
            "metadata": {
                "kernelspec": {"display_name": "Python 3", "language": "python", "name": "python3"}
            },
            "nbformat": 4,
            "nbformat_minor": 5,
        }
    )


class _Sandbox:
    """Le depot nu qui joue `origin`, et les revisions du scenario."""

    def __init__(
        self, origin: Path, env: dict[str, str], fork_point: str, event_base: str,
        heads: dict[int, str],
    ) -> None:
        self.origin = origin
        self.env = env
        self.fork_point = fork_point
        self.event_base = event_base
        self.heads = heads

    def merge_base(self, pr_number: int) -> str:
        """Ce que `git merge-base` dit sur l'historique complet : la reponse de l'API."""
        return _git(
            self.origin, self.env, "merge-base", self.event_base, self.heads[pr_number]
        )


@pytest.fixture(scope="module")
def sandbox(tmp_path_factory) -> _Sandbox:
    """Un `origin` nu ou `main` a renomme APRES le point d'embranchement de la PR.

    Les VRAIS outils de nommage sont commites des la racine (le cliquet, la
    chaine d'inventaire) : le checkout sparse du workflow les voit, et le
    cliquet mesure le canon strict avec l'organe reel. Trois PR :

      1. en retard d'un renommage, un fichier texte de plus -- aucun changement
         de nommage ;
      2. depuis le meme point, ajoute un carnet hors canon ;
      3. comme la 1, apres `gh pr update-branch` (la pointe de `main` est
         ancetre de sa tete).
    """
    root = tmp_path_factory.mktemp("naming-canon-sandbox")
    env = _sandbox_env(root)
    origin = root / "origin.git"
    _git(root, env, "init", "-q", "--bare", "-b", "main", str(origin))
    # Ce que GitHub accepte : filtre de clone partiel, fetch d'un SHA hors ref.
    _git(origin, env, "config", "uploadpack.allowFilter", "true")
    _git(origin, env, "config", "uploadpack.allowAnySHA1InWant", "true")

    build = root / "build"
    build.mkdir()
    _git(build, env, "init", "-q", "-b", "main")
    _git(build, env, "config", "user.email", "t@t")
    _git(build, env, "config", "user.name", "t")
    tools = build / "scripts" / "notebook_tools"
    tools.mkdir(parents=True)
    real_tools = _repo_root() / "scripts" / "notebook_tools"
    for name in _TOOLCHAIN:
        (tools / name).write_bytes((real_tools / name).read_bytes())
    # Un registre d'exemptions VIDE : la mesure du bac a sable ne depend pas du
    # registre reel (un glob large pourrait exempter un carnet du scenario).
    (tools / "naming_canon_exceptions.json").write_text('{"exceptions": []}\n', encoding="utf-8")
    (build / _SERIES).mkdir(parents=True)
    (build / _CANON).write_text(_notebook(), encoding="utf-8")
    (build / _OFF_CANON_PADDING).write_text(_notebook(), encoding="utf-8")
    _commit(build, env, "racine")
    fork_point = _commit(build, env, "point d'embranchement")

    _git(build, env, "checkout", "-q", "-b", "pr1")
    (build / "notes.txt").write_text("PR en retard\n", encoding="utf-8")
    pr_stale = _commit(build, env, "PR en retard d'un renommage")
    _git(build, env, "checkout", "-q", "main")
    _git(build, env, "mv", str(_OFF_CANON_PADDING), str(_OFF_CANON_PADDING_RENAMED))
    event_base = _commit(build, env, "renommage vers le canon sur main")
    _git(build, env, "checkout", "-q", "-b", "pr2", fork_point)
    (build / _OFF_CANON_NEW).write_text(_notebook(), encoding="utf-8")
    pr_off_canon = _commit(build, env, "PR qui ajoute un carnet hors canon")
    _git(build, env, "checkout", "-q", "-b", "pr3", pr_stale)
    _git(build, env, "merge", "-q", "--no-edit", event_base)
    pr_updated = _commit(build, env, "PR a jour")
    _git(build, env, "remote", "add", "origin", str(origin))
    _git(
        build, env, "push", "-q", "origin", "main",
        "pr1:refs/pull/1/head", "pr2:refs/pull/2/head", "pr3:refs/pull/3/head",
    )
    return _Sandbox(
        origin, env, fork_point, event_base,
        {1: pr_stale, 2: pr_off_canon, 3: pr_updated},
    )


def _chain_steps() -> list[dict]:
    """Les etapes `run:` jouees par un evenement applicable, dans l'ordre du job.

    Les deux gardes (applicabilite, test du cliquet) ne portent pas sur la
    base : elles ne font pas partie du scenario.
    """
    steps = [s for s in _steps(_text()) if "run" in s]
    return [
        s for s in steps
        if s.get("id") != "applicability" and s.get("name") != "Test du cliquet"
    ]


def _play_pr(
    bash, tmp_path: Path, sandbox: _Sandbox, api: _FakeGitHubAPI,
    pr_number: int, env: dict[str, str],
) -> tuple[dict[str, str], list]:
    values = _github_context(api.url, pr_number, sandbox.event_base)
    results = _run_steps(bash, tmp_path, _chain_steps(), values, env)
    return values, results


@pytest.mark.parametrize(
    ("pr_number", "exit_code", "counts", "delta", "expected_base"),
    _ACCEPTANCE,
    ids=["pr-en-retard-sans-renommage", "pr-qui-ajoute-un-hors-canon", "pr-a-jour-apres-update-branch"],
)
def test_bout_en_bout_le_cliquet_jauge_la_pr_contre_sa_base_de_fusion(
    bash, tmp_path, fake_api_factory, sandbox, pr_number, exit_code, counts, delta, expected_base
) -> None:
    """Le controle d'acceptation de l'issue, rejoue avec les blocs reels.

    Une PR en retard d'un renommage et qui ne touche aucun carnet : delta +0,
    code de sortie 0. Une PR qui ajoute un carnet hors canon : delta +1, code
    de sortie 1. Seul le commit de la base de fusion est recupere.
    """
    table = {
        "%s...%s" % (sandbox.event_base, head): sandbox.merge_base(number)
        for number, head in sandbox.heads.items()
    }
    api = fake_api_factory(table)
    rules = '[url "%s"]\n\tinsteadOf = https://github.com/o/r.git\n' % sandbox.origin.as_posix()
    env = _isolated_git_env(tmp_path, rules)
    runner_temp = tmp_path / "rt"
    runner_temp.mkdir()
    env["RUNNER_TEMP"] = runner_temp.as_posix()
    env["GITHUB_REPOSITORY"] = "o/r"
    values, results = _play_pr(bash, tmp_path, sandbox, api, pr_number, env)
    assert [r.returncode for r in results] == [0] * (len(results) - 1) + [exit_code], [
        (r.returncode, r.stderr[-600:]) for r in results
    ]
    last = results[-1]
    assert "Canon strict hors-canon: %s delta=%s" % (counts, delta) in last.stdout, last.stdout
    assert len(results) == len(_chain_steps()), "la chaine s'est arretee avant le cliquet"

    merge_base = sandbox.fork_point if expected_base == "fork_point" else sandbox.event_base
    assert values["steps.merge_base.outputs.sha"] == merge_base
    assert api.requests == [
        (
            "/repos/o/r/compare/%s...%s" % (sandbox.event_base, sandbox.heads[pr_number]),
            "Bearer fake-token",
        )
    ], api.requests
    # Seul le commit de la base de fusion est recupere : l'autre candidat
    # (la pointe de la base, ou le point d'embranchement) n'est pas dans le
    # checkout -- le cliquet n'a pas pu le lire.
    checkout = Path(values["steps.checkout.outputs.path"])
    other = sandbox.event_base if expected_base == "fork_point" else sandbox.fork_point
    assert _has_commit(checkout, merge_base), "la base de fusion n'a pas ete recuperee"
    assert not _has_commit(checkout, other), "un commit qui n'est pas la base de fusion a ete recupere"


def test_bout_en_bout_la_base_de_l_evenement_reproduit_le_faux_rouge(
    bash, tmp_path, fake_api_factory, sandbox
) -> None:
    """CONTROLE NEGATIF de bout en bout : le scenario discrimine.

    La MEME PR en retard, jaugee contre la base de l'evenement -- l'etat
    d'avant #32232 --, rougit d'un delta qui est le renommage de `main`. Sans
    ce temoin, un bac a sable ou les deux bases donnent le meme verdict ne
    prouverait rien.
    """
    api = fake_api_factory(
        {"%s...%s" % (sandbox.event_base, sandbox.heads[1]): sandbox.merge_base(1)}
    )
    rules = '[url "%s"]\n\tinsteadOf = https://github.com/o/r.git\n' % sandbox.origin.as_posix()
    env = _isolated_git_env(tmp_path, rules)
    runner_temp = tmp_path / "rt"
    runner_temp.mkdir()
    env["RUNNER_TEMP"] = runner_temp.as_posix()
    env["GITHUB_REPOSITORY"] = "o/r"
    checkout, resolve, fetch, ratchet = _chain_steps()
    values = _github_context(api.url, 1, sandbox.event_base)
    first = _run_steps(bash, tmp_path, [checkout, resolve], values, env)
    assert [r.returncode for r in first] == [0, 0], [r.stderr[-600:] for r in first]
    assert values["steps.merge_base.outputs.sha"] == sandbox.fork_point
    # L'etat d'avant : la base de l'evenement prend la place de la base de fusion.
    values["steps.merge_base.outputs.sha"] = sandbox.event_base
    last = _run_steps(bash, tmp_path, [fetch, ratchet], values, env)[-1]
    assert last.returncode == 1, last.stdout + last.stderr
    assert "Canon strict hors-canon: base=0 tete=1 delta=+1" in last.stdout, last.stdout
