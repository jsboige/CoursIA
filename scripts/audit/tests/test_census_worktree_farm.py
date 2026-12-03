#!/usr/bin/env python3
"""Tests de l'organe d'inventaire de la ferme de worktrees.

Ce que ces tests tiennent :
1. l'attribution de lane lit le tag `Grain:` du body et **rien d'autre** ;
2. un body sans tag ne donne **aucune** lane (pas de deduction) ;
3. le parseur de `git worktree list --porcelain` rend chemin, branche et
   detachement ;
4. `.lane-owner` est lu quand il existe, ignore quand il n'existe pas ;
5. le census compte les worktrees de la ferme et laisse `unattributed` quand
   l'attribution est indisponible (`--no-gh`).

Run : python -m pytest scripts/audit/tests/test_census_worktree_farm.py
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import census_worktree_farm  # noqa: E402
from census_worktree_farm import (  # noqa: E402
    census,
    dir_size,
    fetch_prs,
    fetch_remote_refs,
    gh_slug,
    is_recyclable,
    lane_from_body,
    parse_worktree_list,
    pr_status_for,
    read_lane_owner,
    render,
    verdict_retrait,
    worktree_state,
)


def test_lane_from_body_lit_le_tag_grain():
    body = ("Grain: MED/notebook-python — lane myia-ai-01:CoursIA-2 — "
            "prev: MED/training #27402\n\nCorps de PR.")
    assert lane_from_body(body) == "myia-ai-01:CoursIA-2"


def test_lane_from_body_ignore_un_body_sans_tag():
    assert lane_from_body("Une PR qui ne porte pas de tag de grain.") is None
    assert lane_from_body("") is None


def test_lane_from_body_ne_confond_pas_les_deux_lanes():
    """Le tag nomme UNE lane : celle du porteur. Une mention d'une autre lane
    dans le corps ne doit pas la prendre."""
    body = ("Grain: MED/guard — lane myia-po-2025:CoursIA-2 — prev: MED/guard #1\n"
            "\nSuite a la demande de myia-ai-01:CoursIA (coordinateur).")
    assert lane_from_body(body) == "myia-po-2025:CoursIA-2"


def test_lane_from_body_est_ancree_sur_la_premiere_ligne():
    """La lecture est ancree sur la premiere ligne non vide : une citation de
    lane en tete de corps, avant le tag, ne donne rien."""
    body = ("Sur la demande de myia-ai-01:CoursIA (coordinateur).\n"
            "Grain: MED/guard — lane myia-po-2025:CoursIA-2 — prev: MED/guard #1\n")
    assert lane_from_body(body) is None


def test_parse_worktree_list_rend_chemin_branche_et_detachement():
    text = ("worktree D:/wt/a\n"
            "HEAD abc123\n"
            "branch refs/heads/feature/x\n\n"
            "worktree D:/wt/b\n"
            "HEAD def456\n"
            "detached\n")
    entries = parse_worktree_list(text)
    assert len(entries) == 2
    assert entries[0]["path"] == "D:/wt/a"
    assert entries[0]["branch"] == "feature/x"
    assert entries[1].get("detached") is True
    assert "branch" not in entries[1]


def test_read_lane_owner(tmp_path):
    assert read_lane_owner(str(tmp_path)) is None
    (tmp_path / ".lane-owner").write_text(
        "myia-ai-01:CoursIA-2\n", encoding="utf-8")
    assert read_lane_owner(str(tmp_path)) == "myia-ai-01:CoursIA-2"


def test_dir_size_compte_les_fichiers(tmp_path):
    (tmp_path / "a.txt").write_text("x" * 10, encoding="utf-8")
    (tmp_path / "sub").mkdir()
    (tmp_path / "sub" / "b.txt").write_text("y" * 5, encoding="utf-8")
    assert dir_size(str(tmp_path)) == 15


def test_census_compte_les_worktrees_sans_attribution(tmp_path):
    """Un worktree sans PR reste `unattributed` : l'inventaire ne devine pas."""
    repo = tmp_path / "repo"
    farm = tmp_path / "wt"
    farm.mkdir()
    repo.mkdir()
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t",
               GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t")
    subprocess.run(["git", "init", "-q", "-b", "main", str(repo)], check=True,
                   env=env)
    (repo / "f.txt").write_text("x", encoding="utf-8")
    subprocess.run(["git", "-C", str(repo), "add", "f.txt"], check=True, env=env)
    subprocess.run(["git", "-C", str(repo), "commit", "-qm", "init"], check=True,
                   env=env)
    subprocess.run(["git", "-C", str(repo), "worktree", "add", "-q",
                    str(farm / "wt1"), "-b", "feature/x"], check=True, env=env)
    report = census(str(farm), str(repo), use_gh=False)
    assert report["count"] == 1
    assert report["rows"][0]["name"] == "wt1"
    assert report["rows"][0]["branch"] == "feature/x"
    assert report["rows"][0]["lane"] is None
    assert "(unattributed)" in report["by_lane"]


def test_census_exclut_le_clone_principal(tmp_path):
    """Le clone principal ne fait pas partie de la ferme : il est exclu."""
    repo = tmp_path / "repo"
    farm = tmp_path / "wt"
    farm.mkdir()
    repo.mkdir()
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t",
               GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t")
    subprocess.run(["git", "init", "-q", "-b", "main", str(repo)], check=True,
                   env=env)
    (repo / "f.txt").write_text("x", encoding="utf-8")
    subprocess.run(["git", "-C", str(repo), "add", "f.txt"], check=True, env=env)
    subprocess.run(["git", "-C", str(repo), "commit", "-qm", "init"], check=True,
                   env=env)
    subprocess.run(["git", "-C", str(repo), "worktree", "add", "-q",
                    str(farm / "wt1"), "-b", "feature/x"], check=True, env=env)
    report = census(str(farm), str(repo), use_gh=False)
    assert all(row["path"] != str(repo) for row in report["rows"])


def test_gh_slug_lit_le_remote(tmp_path):
    """Le slug GitHub vient du remote origin, pas du chemin local."""
    repo = tmp_path / "repo"
    repo.mkdir()
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t",
               GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t")
    subprocess.run(["git", "init", "-q", "-b", "main", str(repo)], check=True,
                   env=env)
    assert gh_slug(str(repo)) is None
    subprocess.run(["git", "-C", str(repo), "remote", "add", "origin",
                    "https://github.com/jsboige/CoursIA.git"], check=True, env=env)
    assert gh_slug(str(repo)) == "jsboige/CoursIA"
    subprocess.run(["git", "-C", str(repo), "remote", "set-url", "origin",
                    "git@github.com:jsboige/CoursIA.git"], check=True, env=env)
    assert gh_slug(str(repo)) == "jsboige/CoursIA"


def test_pr_status_for_distingue_hors_index_d_aucune_pr():
    """Ask 2 #28685 : un index Borne ne lit pas une branche absente comme
    « sans PR » — c'est un etat distinct (`hors_index`), pas un zero verifie.
    Un index COMPLET (sous le plafond) peut, lui, affirmer `aucune_pr`."""
    assert pr_status_for({"state": "OPEN"}, True) == "vue"
    assert pr_status_for(None, True) == "hors_index"
    assert pr_status_for(None, False) == "aucune_pr"
    assert pr_status_for({"state": "MERGED"}, False) == "vue"


def test_pr_fermee_hors_index_nest_pas_lue_sans_pr():
    """Cas minimum #28685 : PR hors de l'index borne -> `hors_index`, jamais
    « aucune PR » (le faux zero de l'organe)."""
    assert pr_status_for(None, truncated=True) == "hors_index"
    assert pr_status_for(None, truncated=True) != "aucune_pr"


PROPRE = {"modified": 0, "untracked": 0}


def test_is_recyclable_pr_fermee_propre_preserve():
    """Les trois conditions tiennent a la fois -> recyclable."""
    pr = {"state": "MERGED"}
    assert is_recyclable(pr, {**PROPRE, "preserved": True}) is True


def test_is_recyclable_arbre_sale_pas_recyclable():
    """Cas minimum #28685 : PR fermee mais arbre sale (contenu non committe)
    -> pas recyclable. La PR fermee seule n'est pas un verdict de
    retirabilite (ask 3)."""
    pr = {"state": "MERGED"}
    assert is_recyclable(pr, {"modified": 1, "untracked": 0, "preserved": True}) is False
    assert is_recyclable(pr, {"modified": 0, "untracked": 1, "preserved": True}) is False


def test_is_recyclable_head_non_preserve_pas_retirable():
    """Cas minimum #28685 : PR fermee, arbre propre, mais HEAD absent de
    toutes les refs distantes -> pas retirable. Un etat illisible
    (`preserved` absent ou None : distant injoignable) n'est jamais une
    preservation (fail-safe)."""
    pr = {"state": "CLOSED"}
    assert is_recyclable(pr, {**PROPRE, "preserved": False}) is False
    assert is_recyclable(pr, {**PROPRE, "preserved": None}) is False
    assert is_recyclable(pr, dict(PROPRE)) is False


def test_is_recyclable_head_preserve_par_un_tag_distrait_est_preserve():
    """Cas minimum #28685 : HEAD en avance sur origin/<br> (ahead > 0) mais
    pointe par un tag distant `preserve/stale-*` -> conserve. La conservation
    se lit sur l'existence d'une ref, pas sur le comptage d'historique."""
    pr = {"state": "CLOSED"}
    assert is_recyclable(pr, {**PROPRE, "ahead": 3, "preserved": True}) is True


def test_is_recyclable_pr_open_nest_pas_recyclable():
    """Sans PR fermee, aucun recyclage : PR ouverte ou absente."""
    state = {**PROPRE, "preserved": True}
    assert is_recyclable({"state": "OPEN"}, state) is False
    assert is_recyclable(None, state) is False


def test_verdict_retrait_trois_etats_exclusifs():
    """Cas minimum #28685 (demande 5) : le verdict separe le contenu du refus
    de git. Un worktree propre et preserve mais refuse par git n'est pas
    `retirable`."""
    pr = {"state": "MERGED"}
    assert verdict_retrait(pr, {**PROPRE, "preserved": True}, False) == "retirable"
    assert verdict_retrait(pr, {**PROPRE, "preserved": True}, True) == "bloque_par_git"
    # Un arbre sale l'emporte sur le refus de git : le contenu est a garder.
    assert verdict_retrait(pr, {"modified": 2, "untracked": 0, "preserved": True},
                           True) == "contenu_a_preserver"
    assert verdict_retrait(pr, {**PROPRE, "preserved": False},
                           False) == "contenu_a_preserver"
    assert verdict_retrait({"state": "OPEN"}, {**PROPRE, "preserved": True},
                           False) is None
    assert verdict_retrait(None, {**PROPRE, "preserved": True}, False) is None


def test_fetch_remote_refs_lit_branches_et_tags(monkeypatch):
    """Cas minimum #28685 : un seul `ls-remote --refs`, branches et tags
    confondus, par existence de ref."""

    class _R:
        returncode = 0
        stdout = ("aaaa\trefs/heads/main\n"
                  "bbbb\trefs/heads/feature/x\n"
                  "cccc\trefs/tags/preserve/stale-20261126T0245Z/wt\n")

    calls = []

    def fake_run(cmd, **_kw):
        calls.append(cmd)
        return _R()

    monkeypatch.setattr(census_worktree_farm.subprocess, "run", fake_run)
    assert fetch_remote_refs("D:/repo") == {"aaaa", "bbbb", "cccc"}
    assert calls == [["git", "-C", "D:/repo", "ls-remote", "--refs", "origin"]]


def test_fetch_remote_refs_distant_illisible_rend_none(monkeypatch):
    """Distant injoignable : rien n'est affirme preserve."""

    class _R:
        returncode = 128
        stdout = ""

    monkeypatch.setattr(census_worktree_farm.subprocess, "run",
                        lambda *_a, **_k: _R())
    assert fetch_remote_refs("D:/repo") is None


def test_worktree_state_preserve_se_lit_sur_head(monkeypatch):
    """`preserved` vaut True ssi HEAD figure parmi les commits pointes par le
    distant ; sans jeu de refs, il vaut None (non mesure)."""
    out = {"status --porcelain": (0, ""),
           "rev-list --left-right --count origin/feature/x...HEAD": (0, "0 4"),
           "rev-parse HEAD": (0, "cccc")}

    def fake_git(path, *args):
        return out[" ".join(args)]

    monkeypatch.setattr(census_worktree_farm, "git", fake_git)
    st = worktree_state("D:/wt", "feature/x", {"cccc"})
    assert st["preserved"] is True and st["ahead"] == 4 and st["behind"] == 0
    assert worktree_state("D:/wt", "feature/x", {"dddd"})["preserved"] is False
    assert worktree_state("D:/wt", "feature/x", None)["preserved"] is None


def test_census_verdict_de_retrait_par_ligne(monkeypatch, tmp_path):
    """Bout en bout sur une ferme de trois worktrees a PR fermee : l'un
    retirable, l'un bloque par git, l'un a conserver ; le compte `retrait`
    du rapport et la ligne de restitution les separent."""
    farm = tmp_path / "farm"
    repo = tmp_path / "repo"
    farm.mkdir()
    for name in ("a-retirable", "b-bloque", "c-sale"):
        (farm / name).mkdir()
    listing = ("worktree %s\nHEAD ffff\nbranch refs/heads/main\n\n" % repo
               + "".join("worktree %s\nHEAD %s\nbranch refs/heads/feature/%s\n\n"
                         % (farm / n, sha, n[0])
                         for n, sha in (("a-retirable", "1111"),
                                        ("b-bloque", "2222"),
                                        ("c-sale", "3333"))))
    (farm / "c-sale" / "brouillon.txt").write_text("wip", encoding="utf-8")
    outs = {"worktree list --porcelain": (0, listing),
            "rev-parse --show-toplevel": (0, str(repo))}

    def fake_git(path, *args):
        key = " ".join(args)
        if key == "status --porcelain":
            return (0, "?? brouillon.txt" if path.endswith("c-sale") else "")
        if key == "rev-list --left-right --count origin/feature/%s...HEAD" % os.path.basename(path)[0]:
            return (0, "0 0")
        if key == "rev-parse HEAD":
            return (0, {"a-retirable": "1111", "b-bloque": "2222",
                        "c-sale": "3333"}[os.path.basename(path)])
        return outs[key]

    monkeypatch.setattr(census_worktree_farm, "git", fake_git)
    monkeypatch.setattr(census_worktree_farm, "dir_size", lambda _p: 1024)
    monkeypatch.setattr(census_worktree_farm, "fetch_remote_refs",
                        lambda _r: {"1111", "2222", "ffff"})
    monkeypatch.setattr(census_worktree_farm, "worktree_blocks_removal_for_submodules",
                        lambda p: p.endswith("b-bloque"))
    prs = {"feature/a": [{"number": 1, "state": "MERGED", "lane": "l:x"}],
           "feature/b": [{"number": 2, "state": "CLOSED", "lane": "l:x"}],
           "feature/c": [{"number": 3, "state": "CLOSED", "lane": "l:x"}]}
    monkeypatch.setattr(census_worktree_farm, "fetch_prs",
                        lambda *_a, **_k: (prs, None, False))
    monkeypatch.setattr(census_worktree_farm, "gh_slug", lambda _r: "o/r")
    report = census(str(farm), str(repo))
    rows = {r["name"]: r for r in report["rows"]}
    assert rows["a-retirable"]["retrait"] == "retirable"
    assert rows["b-bloque"]["retrait"] == "bloque_par_git"
    assert rows["c-sale"]["retrait"] == "contenu_a_preserver"
    assert report["refs_distantes_lues"] is True
    assert report["retrait"] == {"retirable": 1, "bloque_par_git": 1,
                                 "contenu_a_preserver": 1}
    text = render(report)
    assert "1 retirable, 1 bloque par git" in text
    assert "aucune ref distante" not in text


def test_census_distant_illisible_annonce_qu_rien_n_est_preserve(monkeypatch, tmp_path):
    """Distant injoignable : le rapport le dit, et aucun worktree n'est
    annonce retirable (aucun zero forge, ni aucune preservation forgee)."""
    farm = tmp_path / "farm"
    (farm / "wt").mkdir(parents=True)
    listing = "worktree %s\nHEAD 1111\nbranch refs/heads/feature/x\n\n" % (farm / "wt")
    monkeypatch.setattr(census_worktree_farm, "git",
                        lambda _p, *a: {"worktree list --porcelain": (0, listing),
                                        "rev-parse --show-toplevel": (0, str(tmp_path)),
                                        "rev-parse HEAD": (0, "1111")}.get(" ".join(a), (0, "")))
    monkeypatch.setattr(census_worktree_farm, "fetch_remote_refs", lambda _r: None)
    monkeypatch.setattr(census_worktree_farm, "dir_size", lambda _p: 0)
    monkeypatch.setattr(census_worktree_farm, "fetch_prs",
                        lambda *_a, **_k: ({"feature/x": [{"number": 1, "state": "MERGED"}]}, None, False))
    monkeypatch.setattr(census_worktree_farm, "gh_slug", lambda _r: "o/r")
    monkeypatch.setattr(census_worktree_farm, "worktree_blocks_removal_for_submodules",
                        lambda _p: False)
    report = census(str(farm), str(tmp_path))
    assert report["refs_distantes_lues"] is False
    assert report["retrait"] == {"retirable": 0, "bloque_par_git": 0,
                                 "contenu_a_preserver": 1}
    assert "distant illisible" in render(report)


def test_census_reutilise_le_predicat_de_refus_de_git():
    """Demande 5 : le census importe le predicat de l'organe de retrait, il
    ne le redefinit pas (un sous-module ENREGISTRE suffit au refus, #21710)."""
    import prune_merged_worktrees
    assert (census_worktree_farm.worktree_blocks_removal_for_submodules
            is prune_merged_worktrees.worktree_blocks_removal_for_submodules)


def _fake_gh(prs):
    """Fabrique un objet de sortie `gh pr list` porte de la liste donnee."""
    class R:
        returncode = 0
        stdout = json.dumps(prs)
        stderr = ""
    return R()


def _pr(n, br, state):
    return {"number": n, "headRefName": br, "state": state, "body": "",
            "title": "", "mergedAt": None}


def test_fetch_prs_signale_la_troncature_au_plafond(monkeypatch):
    """Le nombre de PRs remises ATTEIGNANT `limit` -> `tronque=True`. C'est ce
    drapeau qui interdit de lire une branche absente comme « sans PR »."""
    monkeypatch.setattr(
        census_worktree_farm.subprocess, "run",
        lambda cmd, **kw: _fake_gh([_pr(1, "b1", "OPEN"),
                                    _pr(2, "b2", "MERGED"),
                                    _pr(3, "b3", "OPEN")]))
    index, err, truncated = fetch_prs("jsboige/CoursIA", limit=3)
    assert err is None
    assert truncated is True
    assert set(index) == {"b1", "b2", "b3"}


def test_fetch_prs_complet_sous_le_plafond(monkeypatch):
    """Sous le plafond, l'index est complet -> `tronque=False` : on peut
    affirmer `aucune_pr` pour une branche absente."""
    monkeypatch.setattr(
        census_worktree_farm.subprocess, "run",
        lambda cmd, **kw: _fake_gh([_pr(1, "b1", "OPEN")]))
    index, err, truncated = fetch_prs("jsboige/CoursIA", limit=600)
    assert err is None
    assert truncated is False
    assert set(index) == {"b1"}


def test_fetch_prs_gh_indisponible_pas_tronque(monkeypatch):
    """`gh` absent -> index vide + erreur, et PAS tronque (pas de faux
    `hors_index` sur un echec de mesure)."""
    def boom(cmd, **kw):
        raise OSError("gh not found")
    monkeypatch.setattr(census_worktree_farm.subprocess, "run", boom)
    index, err, truncated = fetch_prs("jsboige/CoursIA", limit=600)
    assert index == {}
    assert err is not None
    assert truncated is False


if __name__ == "__main__":
    sys.exit(pytest.main([__file__, "-q"]))
