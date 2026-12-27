#!/usr/bin/env python3
"""Unit tests for the pure core of base_not_main.py (#10918 part a).

``build_comment`` is network-free; the gh wiring is exercised end-to-end in CI
on real PRs. The two comment variants encode the acceptance behaviour: a base
with an open PR towards main is a legitimate stack (noted), a base with none is
an orphan in formation (remedy named).
"""

import sys
import os

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# base_not_main.py vit dans scripts/ci/ (#13737, tranche 9).
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "ci"))

from base_not_main import build_comment, MARKER_START, MARKER_END  # noqa: E402


def test_comment_stack_when_open_pr_exists():
    body = build_comment("feature/c8266-sendov-theoremes", 1, "Lean-20 notebook")
    assert MARKER_START in body and MARKER_END in body
    assert "stack legitime" in body
    assert "1 PR ouverte" in body
    assert "aucune PR ouverte" not in body


def test_comment_orphan_risk_when_no_open_pr():
    body = build_comment("fix/gitleaks-pin-8243", 0, "Z3-Python-13 enrichment")
    assert "Aucune PR ouverte" in body
    assert "orphelin" in body
    assert "rebaser cette PR sur `main`" in body


# ---------------------------------------------------------------------------
# Couverture CI perdue sur une base empilee (#16194)
# ---------------------------------------------------------------------------
#
# L'advisory disait la cible de livraison, jamais la couverture perdue : un
# reviewer a lu le premier et en a conclu l'inverse sur #15940. Ces tests
# tiennent la mesure qui rend le trou visible.

from base_not_main import (  # noqa: E402
    _branch_filter_matches,
    _glob_to_regex,
    _paths_filter_matches,
    build_comment as _bc,
    fetch_changed_files,
    workflows_skipped_by_base,
)


def test_glob_star_does_not_cross_a_slash():
    """`scripts/*` ne doit PAS matcher `scripts/a/b.py` : fnmatch dirait oui,
    GitHub dit non, et le workflow serait compte comme declenche a tort."""
    assert _glob_to_regex("scripts/*").match("scripts/a.py")
    assert not _glob_to_regex("scripts/*").match("scripts/a/b.py")


def test_glob_doublestar_crosses_slashes():
    assert _glob_to_regex("scripts/**").match("scripts/a/b.py")
    assert _glob_to_regex("scripts/**").match("scripts/a.py")
    assert _glob_to_regex("**/*.py").match("a/b/c.py")


def test_glob_question_mark_is_one_non_slash_char():
    assert _glob_to_regex("a?c.py").match("abc.py")
    assert not _glob_to_regex("a?c.py").match("a/c.py")


def test_branch_filter_gated_on_main_excludes_an_embedded_base():
    cfg = {"branches": ["main"]}
    assert _branch_filter_matches(cfg, "main")
    assert not _branch_filter_matches(cfg, "fix/15398-slidev-overlay")


def test_no_branch_filter_matches_every_base():
    assert _branch_filter_matches({"types": ["opened"]}, "fix/whatever")
    assert _branch_filter_matches(None, "fix/whatever")


def test_branches_ignore_main_runs_on_every_base_but_main():
    cfg = {"branches-ignore": ["main"]}
    assert not _branch_filter_matches(cfg, "main")
    assert _branch_filter_matches(cfg, "feature/x")


def test_paths_filter_is_satisfied_by_the_changed_files():
    cfg = {"paths": ["scripts/**", "tests/**"]}
    assert _paths_filter_matches(cfg, ["scripts/post_bake_slides.py"])
    assert not _paths_filter_matches(cfg, ["README.md"])


def test_paths_ignore_alone_runs_unless_all_files_are_ignored():
    cfg = {"paths-ignore": ["docs/**"]}
    assert _paths_filter_matches(cfg, ["docs/a.md", "scripts/b.py"])
    assert not _paths_filter_matches(cfg, ["docs/a.md", "docs/b.md"])


def _write_wf(directory, name, body):
    (directory / name).write_text(body, encoding="utf-8")


def test_skipped_needs_both_the_branch_gate_and_a_satisfied_paths_filter(tmp_path):
    """Le coeur de la mesure : un workflow n'est compte que si sa conjonction
    est satisfaite pour `main` ET pas pour la base. Sinon on annoncerait au
    reviewer une perte qui n'en est pas une."""
    _write_wf(tmp_path, "gated.yml", """
on:
  pull_request:
    branches: [main]
    paths: ['scripts/**']
""")
    _write_wf(tmp_path, "unfiltered.yml", """
on:
  pull_request:
    types: [opened]
""")
    _write_wf(tmp_path, "gated_but_offtopic.yml", """
on:
  pull_request:
    branches: [main]
    paths: ['lean/**']
""")
    skipped = workflows_skipped_by_base(
        tmp_path, "fix/stacked-base", ["scripts/a.py"])
    assert skipped == ["gated.yml"]


def test_skipped_is_empty_when_the_base_is_main(tmp_path):
    _write_wf(tmp_path, "gated.yml", """
on:
  pull_request:
    branches: [main]
""")
    assert workflows_skipped_by_base(tmp_path, "main", ["scripts/a.py"]) == []


def test_founding_instance_scripts_tests_is_lost_on_a_stacked_base():
    """Temoin #15751, ETAT AVANT/APRES l'option (b) de #19426 : la PR empilee
    modifiait l'outil ET sa propre suite, et `Scripts Tests (CPU)` n'a jamais
    tourne -- les deux fichiers matchaient `paths: scripts/**` terme a terme ;
    c'est le filtre de branche qui a tout eteint. Depuis #19426 option (b)
    (precedent #19381), scripts-tests.yml n'a plus de `branches:` sur son
    `pull_request` : il tourne sur toute base, l'instance fondatrice est
    REPAREE. pr-gate.yml garde son filtre par design (#16624 -- `edited`
    deliberement non ecoute) : lui reste compte. Teste sur l'arbre reel,
    comme le lock test de l'umbrella."""
    from pathlib import Path
    wfdir = Path(__file__).resolve().parents[2] / ".github" / "workflows"
    skipped = workflows_skipped_by_base(
        wfdir, "fix/15398-slidev-overlay",
        ["scripts/post_bake_slides.py", "scripts/tests/test_post_bake_slides.py"])
    # Repare : sans filtre de branche, le workflow n'est plus jamais compte
    # comme skippe par la base (cf docstring de workflows_skipped_by_base).
    assert "scripts-tests.yml" not in skipped
    # Toujours skippe par design (#16624) : le temoin du mecanisme reste.
    assert "pr-gate.yml" in skipped


def test_comment_names_the_missing_workflows():
    body = _bc("feature/x", 1, "t", ["scripts-tests.yml", "pr-gate.yml"])
    assert "Couverture CI perdue" in body
    assert "**2 workflow(s)**" in body
    assert "`scripts-tests.yml`" in body
    assert "Un check absent n'est pas un check vert" in body
    assert "stack legitime" in body  # la section d'origine survit


def test_comment_is_unchanged_when_nothing_is_skipped():
    """Retro-compatibilite : le corps sans mesure reste byte-identique."""
    assert _bc("feature/x", 1, "t") == _bc("feature/x", 1, "t", [])
    assert "Couverture CI perdue" not in _bc("feature/x", 1, "t")


# ---------------------------------------------------------------------------
# Repli pagine de fetch_changed_files (#16194)
# ---------------------------------------------------------------------------
#
# La forme `--paginate --slurp ... --jq` ecrite d'abord etait REFUSEE par gh
# (2.81.0 : « the --slurp option is not supported with --jq »). La branche
# etait donc morte, et la troncature a 100 fichiers qu'elle devait reparer
# revenait en silence -- mesuree par aucun test, puisque le repli ne s'arme
# que sur les PRs de plus de 100 fichiers.


def test_paginated_fallback_flattens_the_page_array(monkeypatch):
    """`--slurp` rend un tableau de PAGES : sans aplatissement, le repli ne
    rendait rien et la premiere page tronquee repartait telle quelle."""
    import base_not_main as m

    calls = []

    def fake_gh(args):
        calls.append(args)
        if args[:2] == ["pr", "view"]:
            return {"files": [{"path": "a.py"}], "changedFiles": 3}
        return [[{"filename": "a.py"}, {"filename": "b.py"}],
                [{"filename": "c.py"}]]

    monkeypatch.setattr(m, "_gh_json", fake_gh)
    assert fetch_changed_files("o/r", 1) == ["a.py", "b.py", "c.py"]
    # Et la commande ne repasse jamais a `--jq` : c'est ce couplage qui tuait
    # la branche.
    api_calls = [c for c in calls if c and c[0] == "api"]
    assert api_calls and all("--jq" not in c for c in api_calls)
    assert all("--slurp" in c for c in api_calls)


def test_paginated_fallback_never_returns_less_than_the_first_page(monkeypatch):
    """Un repli qui rend MOINS que ce qu'on avait deja degrade la mesure."""
    import base_not_main as m

    def fake_gh(args):
        if args[:2] == ["pr", "view"]:
            return {"files": [{"path": "a.py"}, {"path": "b.py"}],
                    "changedFiles": 9}
        return []

    monkeypatch.setattr(m, "_gh_json", fake_gh)
    assert fetch_changed_files("o/r", 1) == ["a.py", "b.py"]


def test_changed_files_are_not_paginated_when_the_first_page_is_complete(
        monkeypatch):
    """Aucun appel API supplementaire quand `files` couvre deja `changedFiles`
    (le cas de ~toutes les PRs du depot)."""
    import base_not_main as m

    calls = []

    def fake_gh(args):
        calls.append(args)
        return {"files": [{"path": "a.py"}], "changedFiles": 1}

    monkeypatch.setattr(m, "_gh_json", fake_gh)
    assert fetch_changed_files("o/r", 1) == ["a.py"]
    assert len(calls) == 1


def test_fetch_changed_files_rend_none_quand_pr_view_indisponible(monkeypatch):
    """CR #16281 -- acquisistion indisponible = None, jamais [] (faux 0)."""
    import base_not_main as m

    monkeypatch.setattr(m, "_gh_json", lambda args: None)
    assert fetch_changed_files("o/r", 1) is None


def test_main_refuse_le_verdict_quand_pr_view_indisponible(monkeypatch, capsys):
    """CR #16281 -- `gh pr view` indisponible : rc != 0, UNMEASURED, et jamais
    de ligne `ci_skipped=<int> files=<int>` qui ressemblerait a un 0 de mesure."""
    import base_not_main as m

    monkeypatch.setattr(m, "_gh_json", lambda args: None)
    assert m.main(["--pr", "1", "--repo", "o/r"]) != 0
    out = capsys.readouterr().out
    assert "UNMEASURED" in out
    assert "ci_skipped=" not in out


def test_main_refuse_le_verdict_quand_files_indisponible(monkeypatch, capsys):
    """CR #16281 -- `pr view` pose la base mais la liste des fichiers est
    indisponible : fail-closed aussi, jamais `files=0`."""
    import base_not_main as m

    calls = []

    def fake_gh(args):
        calls.append(args)
        if len(calls) == 1:  # pr view (baseRefName,title) de main()
            return {"baseRefName": "feature/x", "title": "t"}
        return None  # fetch_changed_files -> None

    monkeypatch.setattr(m, "_gh_json", fake_gh)
    assert m.main(["--pr", "1", "--repo", "o/r"]) != 0
    out = capsys.readouterr().out
    assert "UNMEASURED" in out
    assert "files=" not in out


# ---------------------------------------------------------------------------
# Reduction de l'advisory quand la base redevient `main`
# (#31202, residue de #10918)
# ---------------------------------------------------------------------------

from base_not_main import build_reduction_comment  # noqa: E402


def test_reduction_comment_is_an_outdated_note_with_the_marker():
    """Le corps reduit garde le marqueur (idempotence) mais ni le titre
    d'advisory ni la liste de workflows : un avis perime ne doit plus etre
    VISIBLE sur une PR dont la base est main."""
    body = build_reduction_comment()
    assert MARKER_START in body and MARKER_END in body
    assert "OUTDATED" in body
    assert "desormais `main`" in body
    assert "Base != main (advisory" not in body
    assert "Couverture CI perdue" not in body


def test_main_reduces_the_stale_advisory_when_base_is_main(monkeypatch):
    """base `main` + advisory BASE-NOT-MAIN deja poste -> PATCH reduit en
    OUTDATED (acceptation #31202 : l'avis est reduit ou reecrit)."""
    import base_not_main as m

    def fake_gh(args):
        joined = " ".join(args)
        if "--json comments" in joined:
            return {"comments": [{"id": 99,
                                   "body": "<!-- BASE-NOT-MAIN:START --> old"}]}
        if "baseRefName" in joined:
            return {"baseRefName": "main", "title": "t"}
        return None

    updates = []
    monkeypatch.setattr(m, "update_comment",
                        lambda r, c, b: updates.append((c, b)))
    monkeypatch.setattr(m, "_gh_json", fake_gh)
    assert m.main(["--pr", "1", "--repo", "o/r"]) == 0
    assert len(updates) == 1
    cid, body = updates[0]
    assert cid == 99
    assert body == m.build_reduction_comment()
    assert "OUTDATED" in body


def test_main_does_nothing_when_base_is_main_and_no_advisory(monkeypatch):
    """base `main` sans advisory BASE-NOT-MAIN poste -> aucun PATCH."""
    import base_not_main as m

    def fake_gh(args):
        joined = " ".join(args)
        if "--json comments" in joined:
            return {"comments": [{"id": 5, "body": "un autre commentaire"}]}
        if "baseRefName" in joined:
            return {"baseRefName": "main", "title": "t"}
        return None

    updates = []
    monkeypatch.setattr(m, "update_comment",
                        lambda r, c, b: updates.append((c, b)))
    monkeypatch.setattr(m, "_gh_json", fake_gh)
    assert m.main(["--pr", "1", "--repo", "o/r"]) == 0
    assert updates == []


def test_main_behavior_unchanged_when_base_is_not_main(monkeypatch):
    """base != main -> comportement inchange : PATCH de l'advisory COMPLET
    (PAS la reduction) sur le meme commentaire marque."""
    import base_not_main as m

    def fake_gh(args):
        joined = " ".join(args)
        if "--json comments" in joined:
            return {"comments": [{"id": 77,
                                   "body": "<!-- BASE-NOT-MAIN:START --> old"}]}
        if "baseRefName" in joined:
            return {"baseRefName": "feature/x", "title": "t"}
        if args[:2] == ["pr", "list"]:
            return [{"number": 5}]
        if "--json files" in joined:
            return {"files": [{"path": "scripts/a.py"}], "changedFiles": 1}
        return None

    updates = []
    monkeypatch.setattr(m, "ensure_label", lambda r, d: None)
    monkeypatch.setattr(m, "update_comment",
                        lambda r, c, b: updates.append((c, b)))
    monkeypatch.setattr(m, "_gh_json", fake_gh)
    assert m.main(["--pr", "1", "--repo", "o/r"]) == 0
    assert len(updates) == 1
    cid, body = updates[0]
    assert cid == 77
    assert MARKER_START in body
    assert "stack legitime" in body  # 1 PR ouverte sur la base
    assert "OUTDATED" not in body


def test_default_workflows_dir_exists():
    """La valeur par defaut de REPO_ROOT designe la racine du depot (#13737).

    Depuis scripts/ci/, parents[1] visait scripts/ et WORKFLOWS_DIR devenait
    scripts/.github/workflows (inexistant) : l'avis perdait en silence la
    liste des workflows. parents[2] designe la racine.
    """
    import base_not_main as m

    assert m.WORKFLOWS_DIR.is_dir()
    assert m.WORKFLOWS_DIR.name == "workflows"
    assert (m.REPO_ROOT / ".git").exists() or (m.REPO_ROOT / ".github").is_dir()
