#!/usr/bin/env python3
"""#24883 -- un `See #N` (reference faible) n'est PAS une resolution de l'issue.

Defaut mesure le 23/12/2026 (siege myia-ai-01) : sur l'issue #24883, encore
OUVERTE, la lane `myia-po-2026:CoursIA` avait livre la rangee po-2026 du
releve par la PR #33867 (MERGEE, body termine par `See #24883`, marqueur
`[DELIVERED] ... -- paths: docs/reference/kernels-runtime.md`). L'organe
rendait `LOCKED (v2)` (« the issue is resolved on main by a MERGED PR ») :
la lane `myia-po-2025:CoursIA`, seule habilitee a mesurer la rangee qui
manque, restait bloquee sur le meme fichier.

Regle epinglee ici : une PR mergee ne verrouille l'issue que si son body la
FERME (`Closes #N` / `Fixes #N` / `Resolves #N`). Une reference faible
(`See #N`, `Part of #N`, `#N` nu) est une tranche partielle : a la fusion,
le `[DELIVERED]` libere la lane (action `"close"`, aucun `locked`) --
semantique v2 de #22445. Un body ILLISIBLE conserve le verrou (fail-CLOSED
#13336) : on ne libere pas un verrou sur une lecture impossible.

Tous les temoins sont HORS RESEAU : `pr_states` ET `pr_bodies` sont injectes.

Run: python -m pytest scripts/tests/test_lane_claim_locked_requires_closing_ref.py -q
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_lane_claim as clc  # noqa: E402
from coordination import lane_claim_closing_ref as lcr  # noqa: E402

ISSUE = 24883
PR = 33867
LIVREUSE = "myia-po-2026:CoursIA"
MESUREUSE = "myia-po-2025:CoursIA"
FICHIER = "docs/reference/kernels-runtime.md"


def payload() -> dict:
    """Le fil de #24883 reduit a la livraison de la rangee po-2026."""
    return {
        "number": ISSUE,
        "title": "[infra][kernels] Releve (python, numpy) par kernelspec",
        "labels": [{"name": "infra"}],
        "comments": [{
            "body": (f"[DELIVERED] lane {LIVREUSE} -- PR #{PR} "
                     f"-- paths: {FICHIER}"),
            "createdAt": "2026-12-21T10:00:00Z",
            "author": {"login": "jsboige"},
            "url": "https://github.com/jsboige/CoursIA/issues/24883#issuecomment-1",
        }],
    }


def run(capsys, body: str | None, *, inject: bool = True,
        my_paths: list[str] | None = None):
    """`_run_check` avec etat et body injectes (aucun appel reseau)."""
    kwargs: dict = {"pr_states": {PR: "MERGED"}}
    if inject:
        kwargs["pr_bodies"] = {PR: body}
    rc = clc._run_check(payload(), MESUREUSE, my_paths=my_paths, **kwargs)
    captured = capsys.readouterr()
    data, _ = json.JSONDecoder().raw_decode(
        captured.out[captured.out.index("{"):])
    return rc, data, captured.err


# --- le scenario fondateur : `See #N` libere, `Closes #N` verrouille --------

def test_merged_pr_with_see_reference_releases_the_lane(capsys):
    """LE defaut : `See #24883` est une tranche partielle, pas une resolution.

    Avant le fix, ce temoin rendait exit 2, `blocking_lanes` = livreuse,
    `locked: true`. Apres : la lane sort des claims actifs (action "close").
    """
    rc, data, err = run(capsys, f"Rangee po-2026 du releve.\n\nSee #{ISSUE}\n")
    assert rc == 0, err
    assert data["blocking_lanes"] == []
    assert LIVREUSE not in data["active_claims"]
    assert "LOCKED (v2)" not in err
    # La livraison reste visible dans le rapport (trace forensique).
    assert data["delivered_claims_pr_states"] == {str(PR): "MERGED"}


def test_merged_pr_with_see_reference_releases_the_file_lock(capsys):
    """Meme scenario, appelant scope sur le FICHIER livre : CLEAR, pas BLOCKED."""
    rc, data, err = run(capsys, f"See #{ISSUE}\n", my_paths=[FICHIER])
    assert rc == 0, err
    assert data["blocking_lanes"] == []
    assert "LOCKED (v2)" not in err


@pytest.mark.parametrize("body", [
    f"Rangee po-2026.\n\nSee #{ISSUE}\n",
    f"Part of #{ISSUE}\n",
    f"Tranche partielle de #{ISSUE}, la rangee po-2025 reste a mesurer.\n",
    f"Closes #99999\n\nSee #{ISSUE}\n",  # ferme une AUTRE issue seulement
    "Aucune reference a l'issue dans ce body.\n",
])
def test_weak_or_absent_references_never_lock(capsys, body):
    """Toute forme faible libere la lane : le verrou n'est pas pose."""
    rc, data, err = run(capsys, body)
    assert rc == 0, err
    assert data["blocking_lanes"] == []
    assert LIVREUSE not in data["active_claims"]
    assert "LOCKED (v2)" not in err


@pytest.mark.parametrize("body", [
    f"La rangee complete.\n\nCloses #{ISSUE}\n",
    f"Fixes #{ISSUE}\n",
    f"Resolves #{ISSUE}\n",
    f"close #{ISSUE}\n",  # casse insensible, comme la grammaire de l'organe
])
def test_closing_reference_keeps_the_lock(capsys, body):
    """CONTROLE POSITIF : une reference de fermeture garde `LOCKED (v2)`."""
    rc, data, err = run(capsys, body, my_paths=[FICHIER])
    assert rc == 1
    assert data["blocking_lanes"] == [LIVREUSE]
    active = data["active_claims"][LIVREUSE]
    assert active["locked"] is True
    assert active["pr_state"] == "MERGED"
    assert "LOCKED (v2)" in err
    assert f"PR #{PR} MERGED" in err


# --- posture fail-CLOSED : un body illisible ne libere jamais ---------------

def test_unreadable_body_keeps_the_lock_fail_closed(capsys):
    """Body injecte a None (echec de `gh`) : le verrou est CONSERVE."""
    rc, data, err = run(capsys, None, my_paths=[FICHIER])
    assert rc == 1
    assert data["blocking_lanes"] == [LIVREUSE]
    assert data["active_claims"][LIVREUSE]["locked"] is True
    assert "LOCKED (v2)" in err


def test_pr_absent_from_injected_bodies_keeps_the_lock(capsys):
    """Map injectee sans la PR : lecture impossible, fail-CLOSED (#13336)."""
    rc = clc._run_check(payload(), MESUREUSE, pr_states={PR: "MERGED"},
                        pr_bodies={})
    assert rc == 2  # epic-wide (aucun --paths), toujours bloquant
    out = capsys.readouterr().out
    data, _ = json.JSONDecoder().raw_decode(out[out.index("{"):])
    assert data["blocking_lanes"] == [LIVREUSE]
    assert data["active_claims"][LIVREUSE]["locked"] is True


def test_injected_open_pr_needs_no_body_and_still_blocks(capsys):
    """PR OPEN : inchange (la lane reste bloquee), et AUCUN body n'est requis."""
    rc = clc._run_check(payload(), MESUREUSE, pr_states={PR: "OPEN"},
                        pr_bodies={}, my_paths=[FICHIER])
    data = capsys.readouterr().out
    assert rc == 1
    payload_out, _ = json.JSONDecoder().raw_decode(data[data.index("{"):])
    assert payload_out["active_claims"][LIVREUSE]["locked"] is False


def test_closed_without_merge_still_lifts_without_body(capsys):
    """PR CLOSED sans merge : liberation historique, aucun body necessaire."""
    rc = clc._run_check(payload(), MESUREUSE, pr_states={PR: "CLOSED"},
                        pr_bodies={})
    data = capsys.readouterr().out
    assert rc == 0
    payload_out, _ = json.JSONDecoder().raw_decode(data[data.index("{"):])
    assert payload_out["blocking_lanes"] == []


# --- l'action du reducteur et le predicat du module pur ---------------------

def _event():
    return clc.ClaimEvent(marker="DELIVERED", lane=LIVREUSE, pr_ref=PR,
                          created_at="2026-12-21T10:00:00Z")


def test_resolver_action_close_on_weak_reference():
    """Action `"close"` : la lane sort des claims actifs, aucun `locked`."""
    ev = _event()
    action = clc._resolve_delivered_v2(
        ev, {PR: "MERGED"}, {PR: f"See #{ISSUE}\n"}, ISSUE)
    assert action == "close"
    assert ev.get("locked") is not True
    assert ev["pr_body_read"] is True


def test_resolver_action_open_locked_on_closing_reference():
    ev = _event()
    action = clc._resolve_delivered_v2(
        ev, {PR: "MERGED"}, {PR: f"Closes #{ISSUE}\n"}, ISSUE)
    assert action == "open_locked"
    assert ev["pr_body_read"] is True


def test_resolver_action_open_locked_on_unreadable_body():
    ev = _event()
    action = clc._resolve_delivered_v2(ev, {PR: "MERGED"}, {PR: None}, ISSUE)
    assert action == "open_locked"
    assert ev["pr_body_read"] is False
    assert "illisible" in ev["pr_state_error"]


def test_unreadable_body_is_not_reported_as_unresolved_pr_state(capsys):
    """Le WARN #13336 (« etat de PR non resolu ») ne vaut que pour l'ETAT.

    Ici l'etat EST resolu (MERGED) ; seul le body est illisible. Le WARN ne
    doit pas affirmer le contraire -- la cause reste dans l'evenement.
    """
    rc, data, err = run(capsys, None, my_paths=[FICHIER])
    assert rc == 1
    assert "etat de PR NON RESOLU" not in err


def test_pr_closes_issue_predicate_matches_the_organ_grammar():
    """Le predicat du module reconnait EXACTEMENT la grammaire de l'organe."""
    cases = [
        f"Closes #{ISSUE}", f"closes #{ISSUE}", f"Fix #{ISSUE}",
        f"Fixes #{ISSUE}", f"Fixed #{ISSUE}", f"Resolve #{ISSUE}",
        f"Resolves #{ISSUE}", f"Resolved #{ISSUE}", f"close  #{ISSUE}",
        f"Closes\t#{ISSUE}",
    ]
    for text in cases:
        assert lcr.pr_closes_issue(text, ISSUE) is True, text
        assert clc._STRONG_DELIVERY_REF_RE.search(text) is not None, text
    faibles = [
        f"See #{ISSUE}", f"Part of #{ISSUE}", f"Refs #{ISSUE}",
        f"#{ISSUE}", f"Closes#{ISSUE}", f"Closes\n#{ISSUE}",
        f"Closes #99999", f"Enclosed #{ISSUE}",
    ]
    for text in faibles:
        assert lcr.pr_closes_issue(text, ISSUE) is False, text
    assert lcr.pr_closes_issue(None, ISSUE) is False
    assert lcr.pr_closes_issue(f"Closes #{ISSUE}", None) is False


def test_regex_form_is_identical_to_the_organ_one():
    """Une seule grammaire de fermeture : la forme est celle de l'organe."""
    assert lcr.CLOSING_REF_RE.pattern == clc._STRONG_DELIVERY_REF_RE.pattern


# --- le chemin de LECTURE : le body est lu, et son echec verrouille --------

class _Proc:
    def __init__(self, returncode=0, stdout="", stderr=""):
        self.returncode = returncode
        self.stdout = stdout
        self.stderr = stderr


def _fake_gh(monkeypatch, responses):
    """Simule `gh pr view` : le body ET l'etat sont servis, aucun reseau."""
    import subprocess as sp
    real_run = sp.run
    calls = []

    def fake_run(args, **kwargs):
        if not (len(args) > 1 and args[0] == "gh"):
            return real_run(args, **kwargs)
        calls.append(list(args))
        if args[1:3] == ["pr", "list"]:
            return _Proc(0, "[]", "")
        pr = int(args[args.index("view") + 1])
        fields = args[args.index("--json") + 1]
        return responses.get((pr, fields), _Proc(1, "", "no pull requests found"))

    monkeypatch.setattr(clc.subprocess, "run", fake_run)
    monkeypatch.setattr(clc, "_PR_STATE_CACHE", {})
    lcr._PR_BODY_CACHE.clear()
    return calls


def test_live_read_merged_pr_with_see_body_releases(monkeypatch, capsys):
    """Chemin NON injecte : le body est LU (meme requete que l'etat), libere."""
    calls = _fake_gh(monkeypatch, {
        (PR, "state,mergedAt,body"): _Proc(
            0, json.dumps({"state": "MERGED",
                           "mergedAt": "2026-12-22T10:00:00Z",
                           "body": f"See #{ISSUE}\n"}), ""),
    })
    rc = clc._run_check(payload(), MESUREUSE, pr_states=None,
                        my_paths=[FICHIER])
    captured = capsys.readouterr()
    assert rc == 0, captured.err
    assert ["gh", "pr", "view", str(PR),
            "--json", "state,mergedAt,body"] in calls
    assert not any(c[-1] == "body" for c in calls)  # aucun appel en plus
    assert "LOCKED (v2)" not in captured.err


def test_live_read_unreadable_body_keeps_the_lock(monkeypatch, capsys):
    """Body illisible (absent du JSON) sur le chemin vivant : verrou CONSERVE."""
    _fake_gh(monkeypatch, {
        (PR, "state,mergedAt,body"): _Proc(
            0, '{"state":"MERGED","mergedAt":"2026-12-22T10:00:00Z",'
               '"body":null}', ""),
    })
    rc = clc._run_check(payload(), MESUREUSE, pr_states=None,
                        my_paths=[FICHIER])
    captured = capsys.readouterr()
    assert rc == 1
    assert "LOCKED (v2)" in captured.err
    # Un echec de body n'est pas un etat de PR non resolu.
    assert "etat de PR NON RESOLU" not in captured.err


def test_body_read_failure_does_not_mask_a_pr_state_failure(monkeypatch, capsys):
    """L'etat reste autoritaire : un etat illisible permanent garde son WARN."""
    _fake_gh(monkeypatch, {
        (PR, "state,mergedAt,body"): _Proc(
            1, "", 'Unknown JSON field: "merged". Available fields:'),
    })
    rc = clc._run_check(payload(), MESUREUSE, pr_states=None,
                        my_paths=[FICHIER])
    captured = capsys.readouterr()
    assert rc == 1
    assert "etat de PR NON RESOLU" in captured.err


def test_grouped_prefetch_serves_bodies_with_states(monkeypatch):
    """Le prefetch groupe demande `body` dans la MEME requete que l'etat."""
    monkeypatch.setattr(clc, "_repo_slug", lambda: "org/repo")
    queries = []

    def graphql(query, variables):
        queries.append(query)
        return {"data": {"repository": {
            "p0": {"number": PR, "state": "MERGED",
                   "mergedAt": "2026-12-22T10:00:00Z", "body": f"See #{ISSUE}"},
            "p1": {"number": 999, "state": "OPEN", "mergedAt": None},
        }}}

    monkeypatch.setattr(clc, "_gh_graphql", graphql)
    lcr._PR_BODY_CACHE.clear()
    states = clc._prefetch_pr_states([PR, 999])
    assert states == {PR: "MERGED", 999: "OPEN"}
    assert "body" in queries[0]
    assert lcr._PR_BODY_CACHE[PR] == f"See #{ISSUE}"


def test_snapshot_serves_pr_bodies(monkeypatch, capsys):
    """L'instantane local sert le body : aucune lecture reseau necessaire."""
    monkeypatch.setattr(clc, "_SNAPSHOT", None)
    clc.set_snapshot({"issues": {}, "prs": {
        str(PR): {"state": "MERGED", "body": f"See #{ISSUE}\n"}}})
    try:
        assert lcr._PR_BODY_CACHE.get(PR) == f"See #{ISSUE}\n"
        rc, data, err = run(capsys, None, inject=False)
        # Sans `pr_states` injecte, l'instantane sert AUSSI l'etat : le
        # body servi libere le verrou (aucun appel `gh` n'a lieu).
        assert rc == 0, err
        assert data["blocking_lanes"] == []
    finally:
        clc.set_snapshot(None)
        lcr._PR_BODY_CACHE.clear()


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__, "-q"]))
