#!/usr/bin/env python3
"""Unit tests for pr_gate.py -- the single requerrable check of #9819.

What these pin, in order of how much damage getting them wrong would do:

1. **Bias to fail.** Timeout, unreadable API, or an unrecognised conclusion must
   exit 1. A gate that passes when it does not know is not a gate, and this is
   the property the whole file exists to guarantee.
2. **De-duplication by check name.** GitHub's concurrency groups cancel
   superseded runs and leave them visible on the SHA. Observed on `main`:
   `Quarto Pages Deploy` cancelled on 401a68cd8 while that same SHA was
   otherwise fully green. Without de-duplication the gate would have blocked a
   healthy commit -- and a gate that cries wolf gets disabled, which is worse
   than not having one.
3. **Self-exclusion**, or the gate waits for itself until timeout, i.e. blocks
   100% of PRs.

Run: python -m pytest scripts/tests/test_pr_gate.py
"""
import itertools
import sys
import types
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import pr_gate  # noqa: E402


@pytest.fixture(autouse=True)
def _clear_jobs_cache():
    """#30383 -- `pr_gate._JOBS_BY_RUN` is a process-level cache keyed by run
    id. Two tests that fake the SAME run id with different payloads would
    otherwise read each other's listing (measured: the unresolved-job test
    saw the previous test's job and attempted a PATCH). Hermeticity is the
    test's job here; the cache itself is the feature under test."""
    pr_gate._JOBS_BY_RUN.clear()
    yield
    pr_gate._JOBS_BY_RUN.clear()


@pytest.fixture(autouse=True)
def _no_publication_env(monkeypatch):
    """Keep unit-test runs of main() from publishing into the pytest job's own
    surfaces.

    Actions sets GITHUB_STEP_SUMMARY and GITHUB_RUN_ID for EVERY step, so
    without this the #15693 publication would append "PR gate: FAIL" sections
    to the test workflow's own summary page -- and, worse, the check-run
    PATCH would call the real Jobs API on the pytest job's own run. Tests
    that exercise either surface set the variables explicitly.
    """
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    monkeypatch.delenv("GITHUB_RUN_ID", raising=False)
    monkeypatch.delenv("GITHUB_RUN_ATTEMPT", raising=False)


# --- helpers -----------------------------------------------------------------


def run(name, conclusion, status="completed", started_at="2026-08-07T00:00:00Z", rid=1):
    return {
        "name": name,
        "status": status,
        "conclusion": conclusion,
        "started_at": started_at,
        "id": rid,
    }


def decide(checks, self_name=pr_gate.DEFAULT_SELF_NAME, settled=True):
    pending, bad, ok, _adv = pr_gate.classify(checks, self_name)
    # #30481 (C3) : l'agregat ne porte que des jobs SAUTES -> le verdict
    # le dit (la note vient du module de decision, pas du test).
    return pr_gate.verdict(
        pending,
        bad,
        settled=settled,
        note=pr_gate.pr_gate_verdict.skipped_only_note(checks, ok),
    )


# --- 1. bias to fail ---------------------------------------------------------


def test_timeout_is_a_failure_even_with_zero_bad_checks():
    """Unsettled means we do not know. Refusing is the whole point."""
    code, msg = pr_gate.verdict(pending=["Lean CI"], bad=[], settled=False)
    assert code == 1
    assert "timed out" in msg
    assert "Lean CI" in msg


def test_unknown_conclusion_counts_as_failure():
    """A conclusion GitHub adds later must not silently become a pass."""
    code, msg = decide([run("Future CI", "quantum_superposition")])
    assert code == 1
    assert "Future CI" in msg


def test_unreadable_api_exits_one(monkeypatch):
    def boom(*_args, **_kwargs):
        raise pr_gate.GateError("gh api exploded")

    monkeypatch.setattr(pr_gate, "wait_and_decide", boom)
    assert pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"]) == 1


def test_unreadable_api_carries_annotation(capsys, monkeypatch):
    """#15472 repair 1: the `cannot establish check state` early return is
    the most opaque failure mode (the API cannot be read at all); it must
    reach the same ::error:: emission point as any other red, not exit
    before it."""
    def boom(*_args, **_kwargs):
        raise pr_gate.GateError("gh api exploded")

    monkeypatch.setattr(pr_gate, "wait_and_decide", boom)
    assert pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"]) == 1
    captured = capsys.readouterr()
    assert (
        "::error::[pr-gate] FAIL -- cannot establish check state: gh api exploded"
        in captured.err
    )
    # One log line, one annotation -- the same verdict never printed twice
    # on the same surface.
    assert captured.out.count("cannot establish check state") == 1
    assert captured.err.count("cannot establish check state") == 1


def test_annotation_escapes_workflow_command_metacharacters(capsys, monkeypatch):
    """#15472 repair 2: an exception message can be multi-line and carry `%`
    (raw gh stderr). A raw CR/LF splits or truncates the ::error::
    annotation; a raw `%` eats the following bytes as a bogus escape.
    Escape per the workflow-command protocol, `%` FIRST."""
    def boom(*_args, **_kwargs):
        raise pr_gate.GateError(
            "gh api o/r failed (exit 1): HTTP 502\r\n100% of requests failed\ntrace end"
        )

    monkeypatch.setattr(pr_gate, "wait_and_decide", boom)
    assert pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"]) == 1
    annotation = next(
        ln for ln in capsys.readouterr().err.splitlines()
        if ln.startswith("::error::")
    )
    assert "HTTP 502%0D%0A100%25 of requests failed" in annotation
    assert "failed%0Atrace end" in annotation
    # Order proof: `%` escaped before CR/LF, so %0D/%0A are never re-escaped.
    assert "%250D" not in annotation and "%250A" not in annotation


def test_workflow_command_escape_percent_first():
    """Unit pin of the helper: the substitution order is load-bearing."""
    assert (
        pr_gate._workflow_command_escape("100% done\r\nnext")
        == "100%25 done%0D%0Anext"
    )


def test_posted_check_run_message_is_not_escaped(monkeypatch):
    """Escaping belongs to the workflow-command surface ONLY; the Checks-API
    check-run (the PR's mergeState surface) carries the message verbatim."""
    posted = {}

    def fake_post(repo, sha, name, code, message):
        posted["message"] = message
        return {}

    def boom(*_args, **_kwargs):
        raise pr_gate.GateError("gh api failed (exit 1): 50%\r\nline2")

    monkeypatch.setattr(pr_gate, "post_check_run", fake_post)
    monkeypatch.setattr(pr_gate, "wait_and_decide", boom)
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef", "--post-check-run"])
    assert code == 1
    assert posted["message"] == (
        "FAIL -- cannot establish check state: gh api failed (exit 1): 50%\r\nline2"
    )


# --- #15825 -- toute conclusion non-success porte un titre non vide -----------
#
# Mesure 2026-09-12 : 9 echecs `PR gate` sur 43 rendent output.title = null.
# Deux classes : (a) le snapshot de script fige par le rerun d'un event
# payload stale -- le head de #15440 est derriere main de 175 commits, ses
# 8 tentatives rejouent l'ancien script depourvu de publication (classe
# irreparable cote gate, d'ou le repli lecteur, critere 2 de l'issue) ;
# (b) le crash non rattrape dans le script ACTUEL : une exception hors
# GateError sous main() court-circuitait la queue d'emission. Ces tests
# epinglent (b) : le contrat est « toute conclusion non-success porte un
# titre non vide » (critere 3).


def test_crashed_gate_publishes_nonempty_title(monkeypatch, capsys):
    """Critere 1 : un crash sous main() publie quand meme un titre."""
    def crash(*_args, **_kwargs):
        raise ValueError("pollution du rollup par un dict inattendu")

    seen = {}

    def fake_publish(repo, run_id, job_name, code, message, *_a, **_k):
        seen.update(repo=repo, run_id=run_id, job_name=job_name, code=code,
                    title=message.splitlines()[0] if message else "")
        return True

    monkeypatch.setenv("GITHUB_REPOSITORY", "jsboige/CoursIA")
    monkeypatch.setenv("GITHUB_RUN_ID", "34608518559")
    monkeypatch.setattr(pr_gate, "wait_and_decide", crash)
    monkeypatch.setattr(pr_gate, "publish_check_run_output", fake_publish)
    assert pr_gate._entry(["--repo", "o/r", "--sha", "deadbeef"]) == 1
    assert seen["code"] == 1
    assert seen["title"], "un titre vide est exactement le defaut #15825"
    assert "internal error" in seen["title"]
    assert "ValueError" in seen["title"]
    assert seen["job_name"] == pr_gate.DEFAULT_SELF_NAME
    out = capsys.readouterr()
    assert "[pr-gate] FAIL -- internal error" in out.out
    assert "::error::" in out.err


def test_crashed_gate_without_publish_context_still_fails_one(
    monkeypatch, capsys
):
    """Hors Actions (ni GITHUB_REPOSITORY ni GITHUB_RUN_ID) : la publication
    n'est pas possible, mais l'exit code 1 et le motif FAIL restent -- un
    contexte de publication absent ne doit jamais transformer un crash en
    silence (ou pire, en 0)."""
    def crash(*_args, **_kwargs):
        raise ValueError("boom local")

    monkeypatch.delenv("GITHUB_REPOSITORY", raising=False)
    monkeypatch.delenv("GITHUB_RUN_ID", raising=False)
    monkeypatch.setattr(pr_gate, "wait_and_decide", crash)

    def must_not_publish(*_a, **_k):
        raise AssertionError("ne doit pas publier sans contexte Actions")

    monkeypatch.setattr(pr_gate, "publish_check_run_output", must_not_publish)
    assert pr_gate._entry(["--repo", "o/r", "--sha", "deadbeef"]) == 1
    out = capsys.readouterr()
    assert "[pr-gate] FAIL -- internal error" in out.out


def test_crash_fallback_publish_failure_does_not_mask_the_crash(
    monkeypatch, capsys
):
    """La publication de repli ne doit JAMAIS masquer le crash d'origine :
    si le PATCH plante aussi, le motif FAIL interne reste emis et l'exit
    reste 1."""
    def crash(*_args, **_kwargs):
        raise ValueError("crash d'origine")

    def exploding_publish(*_a, **_k):
        raise RuntimeError("PATCH explose aussi")

    monkeypatch.setenv("GITHUB_REPOSITORY", "jsboige/CoursIA")
    monkeypatch.setenv("GITHUB_RUN_ID", "123")
    monkeypatch.setattr(pr_gate, "wait_and_decide", crash)
    monkeypatch.setattr(pr_gate, "publish_check_run_output", exploding_publish)
    assert pr_gate._entry(["--repo", "o/r", "--sha", "deadbeef"]) == 1
    out = capsys.readouterr()
    assert "[pr-gate] FAIL -- internal error" in out.out
    assert "crash fallback not published" in out.out


def test_crash_fallback_propagates_the_current_run_attempt(
    monkeypatch, capsys
):
    """Le repli de crash doit viser le check-run de la tentative COURANTE.

    Mesure de l'adjudant (head `1c7f57119a`) : sur un `run_attempt=2` qui
    porte encore les jobs des tentatives 1 et 2, la voie normale filtre par
    `GITHUB_RUN_ATTEMPT` mais le repli ne le transmettait pas -- il resolvait
    alors le titre de crash sur le check-run SUPERSEDE de la tentative 1, et
    la tentative courante gardait `output.title = null` : le defaut meme que
    #15825 elimine, sur le chemin qui doit justement le couvrir.
    """
    def crash(*_args, **_kwargs):
        raise ValueError("boom au run_attempt 2")

    seen = {}

    def fake_publish(repo, run_id, job_name, code, message,
                     advisory=(), run_attempt=None, **_k):
        seen["run_attempt"] = run_attempt
        return True

    monkeypatch.setenv("GITHUB_REPOSITORY", "jsboige/CoursIA")
    monkeypatch.setenv("GITHUB_RUN_ID", "34608518559")
    monkeypatch.setenv("GITHUB_RUN_ATTEMPT", "2")
    monkeypatch.setattr(pr_gate, "wait_and_decide", crash)
    monkeypatch.setattr(pr_gate, "publish_check_run_output", fake_publish)
    assert pr_gate._entry(["--repo", "o/r", "--sha", "deadbeef"]) == 1
    assert seen["run_attempt"] == "2", (
        "sans la tentative courante, le repli PATCH le check-run supersede et "
        "le defaut #15825 survit sur le run_attempt > 1"
    )
    capsys.readouterr()


def test_crash_fallback_preserves_the_traceback(monkeypatch, capsys):
    """Le titre du check-run tient sur une ligne, donc le repli ne garde que
    `repr(exc)` ; la trame causale doit rester lisible dans le log."""
    def crash(*_args, **_kwargs):
        raise ValueError("cause racine a diagnostiquer")

    monkeypatch.setenv("GITHUB_REPOSITORY", "jsboige/CoursIA")
    monkeypatch.setenv("GITHUB_RUN_ID", "123")
    monkeypatch.setattr(pr_gate, "wait_and_decide", crash)
    monkeypatch.setattr(pr_gate, "publish_check_run_output",
                        lambda *_a, **_k: True)
    assert pr_gate._entry(["--repo", "o/r", "--sha", "deadbeef"]) == 1
    captured = capsys.readouterr()
    assert "Traceback (most recent call last)" in captured.err
    assert "cause racine a diagnostiquer" in captured.err


def test_argparse_failure_publishes_title_and_propagates_exit_code(
    monkeypatch, capsys
):
    """Un echec d'argparse leve SystemExit(2) AVANT tout parsing : comme
    SystemExit derive de BaseException, le `except Exception` de `_entry`
    ne le voyait pas -- la gate sortait en code 2 sans jamais publier de
    titre, exactement #15825 par une autre porte (reserve ai-01 : un
    `--flag ${{ inputs.x }}` ajoute demain au workflow suffit a rouvrir
    le defaut en silence)."""
    seen = {}

    def fake_publish(repo, run_id, job_name, code, message, *_a, **_k):
        seen.update(code=code, title=message.splitlines()[0] if message else "")
        return True

    monkeypatch.setenv("GITHUB_REPOSITORY", "jsboige/CoursIA")
    monkeypatch.setenv("GITHUB_RUN_ID", "34608518559")
    monkeypatch.setattr(pr_gate, "publish_check_run_output", fake_publish)
    assert pr_gate._entry(["--repo", "o/r", "--sha", "deadbeef",
                           "--timeout-min", "abc"]) == 2
    assert seen["code"] == 1
    assert seen["title"], "un titre vide est exactement le defaut #15825"
    assert "SystemExit" in seen["title"]
    out = capsys.readouterr()
    assert "[pr-gate] FAIL -- exit 2 before verdict" in out.out
    assert "invalid float value" in out.err  # le diagnostic argparse reste le sien


def test_argparse_help_exit_zero_propagates_without_publishing(monkeypatch):
    """`--help` sort en SystemExit(0) : un exit NUL n'est pas un echec, il se
    propage intact et ne publie RIEN -- le branchement sur `.code` ne doit
    pas avaler --help (ni le transformer en rouge de gate)."""
    def must_not_publish(*_a, **_k):
        raise AssertionError("--help n'est pas un echec, rien a publier")

    monkeypatch.setattr(pr_gate, "publish_check_run_output", must_not_publish)
    with pytest.raises(SystemExit) as caught:
        pr_gate._entry(["--help"])
    assert caught.value.code == 0


def test_completed_without_conclusion_is_pending_not_pass():
    """`status=completed, conclusion=null` is a transient GitHub state."""
    pending, bad, ok, _adv = pr_gate.classify([run("Odd", None)])
    assert pending == ["Odd [completed/none]"] and not bad and not ok


# --- #14976 -- frozen check-runs: conclusion is authoritative -----------------
#
# Measured on #14967 (2026-09-06): `Detect notebook changes` (check-run
# 101568709885) sat at `status=in_progress` with `conclusion=success` for
# 90 min past its own job's completed_at, confirmed on two independent
# endpoints. The status-first test (status pending OR no conclusion) polled
# that green job until the 45-min budget burned and the verdict came back
# STARVED on a PR where nothing was red. Conclusion is authoritative; status
# only speaks when conclusion is null.


def test_frozen_check_with_terminal_conclusion_settles_14976():
    """Positive control (#14976 acceptance 2): RED on the pre-fix classify,
    GREEN after. The frozen shape -- `status=in_progress` carrying
    `conclusion=success` -- must land in `ok`, not `pending`."""
    checks = [
        run("Detect notebook changes", "success", status="in_progress", rid=1),
        run("Lean CI", "success", rid=2),
    ]
    pending, bad, ok, _adv = pr_gate.classify(checks, "PR gate")
    assert pending == [] and bad == []
    assert ok == ["Detect notebook changes", "Lean CI"]


def test_frozen_check_with_failure_conclusion_is_bad_14976():
    """The frozen shape with a red conclusion must fail fast, not STARVE: a
    wedged record carrying `failure` is a real red the operator must see.
    #15693: the bad entry carries its conclusion so the verdict can tell a
    real red from a check that never concluded."""
    checks = [run("Detect notebook changes", "failure", status="in_progress")]
    pending, bad, _ok, _adv = pr_gate.classify(checks, "PR gate")
    assert bad == ["Detect notebook changes (failure)"] and pending == []


def test_pending_labels_carry_the_observed_couple_14976():
    """Acceptance 3: a pending constituent renders with the status/conclusion
    actually observed, else a green-but-wedged check is indistinguishable
    from a slow-but-alive one (the 90-minute #14967 diagnosis)."""
    checks = [run("Slow CI", None, status="in_progress")]
    pending, _bad, _ok, _adv = pr_gate.classify(checks, "PR gate")
    assert pending == ["Slow CI [in_progress/none]"]


def test_starved_message_documents_the_child_rerun_repair_14976():
    """Acceptance 4: the repair gesture -- rerun the CHILD run carrying the
    frozen check-run, never the aggregator -- lives in the starvation message
    the operator actually reads."""
    code, msg = pr_gate.verdict(
        pending=["Slow CI [in_progress/success]"], bad=[], settled=False
    )
    assert code == 1
    assert msg.startswith("STARVED")
    assert "child" in msg.lower()


# --- 2. de-duplication by check name ----------------------------------------


def test_superseded_cancelled_run_does_not_block_a_green_sha():
    """The 401a68cd8 case: cancelled by concurrency, then re-run green."""
    checks = [
        run("Quarto Pages Deploy", "cancelled", started_at="2026-08-07T05:25:00Z", rid=1),
        run("Quarto Pages Deploy", "success", started_at="2026-08-07T05:26:00Z", rid=2),
    ]
    code, msg = decide(checks)
    assert code == 0, msg


def test_input_order_does_not_change_the_verdict():
    """The API does not promise ordering; the timestamp must decide, not luck."""
    newest = run("Build", "success", started_at="2026-08-07T05:26:00Z", rid=2)
    oldest = run("Build", "cancelled", started_at="2026-08-07T05:25:00Z", rid=1)
    assert decide([newest, oldest])[0] == 0
    assert decide([oldest, newest])[0] == 0


def test_cancelled_on_the_newest_run_still_fails():
    """After de-duplication, cancelled can only mean 'no verdict' -- rule 1."""
    checks = [
        run("Build", "success", started_at="2026-08-07T05:25:00Z", rid=1),
        run("Build", "cancelled", started_at="2026-08-07T05:26:00Z", rid=2),
    ]
    code, msg = decide(checks)
    assert code == 1
    assert "Build" in msg


def test_distinct_names_are_never_merged():
    checks = [run("A", "success", rid=1), run("B", "failure", rid=2)]
    code, msg = decide(checks)
    assert code == 1 and "B" in msg and "A" not in msg.split("failing checks: ")[1]


# --- #25510 (T-C) : le repli sur le skip ------------------------------------
#
# Un job SAUTE (garde job-level, filtre `paths:`) mesure RIEN du code, et
# `skipped` compte comme VERT (`CONCLUSION_OK`). Sous un repli latest-wins
# simple, une edition de titre emettrait un `skipped` plus RECENT que le
# verdict reel -- et la PR ROUGE se debloquerait d'elle-meme. Le defaut etait
# deja documente de l'autre cote dans
# `scripts/tests/test_pr_gate_edited_trigger.py` (#16624) : un garde job-level
# sur `edited` emet un check-run en forme de verdict, et sous latest-wins c'est
# le verdict le plus recent du nom.


def test_un_skipped_plus_recent_ne_remplace_pas_un_verdict_reel():
    """Le repli : `failure`@t1 puis `skipped`@t2 doit rendre `failure`."""
    checks = [
        run("Lean CI", "failure", started_at="2026-11-12T10:00:00Z", rid=1),
        run("Lean CI", "skipped", started_at="2026-11-12T10:05:00Z", rid=2),
    ]
    folded = pr_gate.dedupe_latest(checks)
    assert len(folded) == 1
    assert folded[0]["conclusion"] == "failure"
    code, msg = decide(checks)
    assert code == 1
    assert "Lean CI" in msg


def test_un_verdict_reel_remplace_un_skipped_anterieur():
    """Le repli joue dans un seul sens : un VERDIT reel remplace toujours un
    skip anterieur (le skip n'a rien mesure, il ne peut pas masquer un
    verdict), et l'ordre de la liste ne decide de rien."""
    checks = [
        run("Lean CI", "skipped", started_at="2026-11-12T10:00:00Z", rid=1),
        run("Lean CI", "failure", started_at="2026-11-12T10:05:00Z", rid=2),
    ]
    assert pr_gate.dedupe_latest(checks)[0]["conclusion"] == "failure"
    assert decide(checks)[0] == 1
    assert decide(list(reversed(checks)))[0] == 1


def test_un_skipped_seul_reste_vert():
    """Le cas ordinaire n'est pas casse : un job saute SANS verdict anterieur
    (filtre `paths:` qui ne matche pas) reste VERT. Le geste inverse serait
    pire que le defaut : #9819 -- un check requis qui ne demarre jamais reste
    PENDING pour toujours, il ne peut pas etre `skipped`.

    #30481 (C3) : le VERT reste vert, mais il n'est plus MUET. Un agregat
    compose uniquement de sauts ne dit rien du code -- le verdict le dit au
    lieu de se lire comme une mesure.
    """
    code, msg = decide([run("Lean CI", "skipped", rid=1)])
    assert code == 0, msg
    assert "-- 1 skipped, 0 measured" in msg, msg


def test_un_agregat_avec_un_vrai_vert_ident_ne_porte_pas_de_note():
    """Le contre-pied du cas precedent : des qu'un check a REELLEMENT mesure
    (un `success` execute), le verdict reste exactement ce qu'il etait. La
    note ne s'applique qu'a un agregat entierement saute -- sinon elle
    noierait le verdict sous une precision inutile."""
    code, msg = decide(
        [
            run("Lean CI", "skipped", rid=1),
            run("Scripts & Notebook-Tools Tests", "success", rid=2),
        ]
    )
    assert code == 0, msg
    assert "skipped, 0 measured" not in msg, msg
    assert msg.endswith("no failing checks"), msg


def test_le_repli_tient_dans_l_ordre_reel_de_l_api():
    """L'ORDRE REEL : `commits/<sha>/check-runs` rend du PLUS RECENT au PLUS
    ANCIEN (mesure sur 3 tetes : 31, 53 et 70 runs, ids decroissants), et
    aucun appelant ne retrie. Le repli doit donc tenir dans cet ordre-la :
    `skipped`@t2 d'abord, `failure`@t1 ensuite -- c'est exactement le couple
    que le premier jet du repli laissait passer (il gardait la premiere entree
    vue, donc le `skipped`)."""
    checks = [
        run("Lean CI", "skipped", started_at="2026-11-12T10:05:00Z", rid=2),
        run("Lean CI", "failure", started_at="2026-11-12T10:00:00Z", rid=1),
    ]
    folded = pr_gate.dedupe_latest(checks)
    assert len(folded) == 1
    assert folded[0]["conclusion"] == "failure"
    code, msg = decide(checks)
    assert code == 1
    assert "Lean CI" in msg


def test_le_repli_est_independant_de_l_ordre():
    """PROPRIETE : le repli ne doit dependre d'aucun ordre d'arrivee. Toutes
    les permutations d'un meme lot rendent le meme verdict."""
    lot = [
        run("Lean CI", "failure", started_at="2026-11-12T10:00:00Z", rid=1),
        run("Lean CI", "skipped", started_at="2026-11-12T10:05:00Z", rid=2),
    ]
    for permutation in itertools.permutations(lot):
        folded = pr_gate.dedupe_latest(list(permutation))
        assert len(folded) == 1, permutation
        assert folded[0]["conclusion"] == "failure", permutation
        assert decide(list(permutation))[0] == 1, permutation


def test_le_repli_est_independant_de_l_ordre_avec_trois_entrees():
    """Meme propriete sur un lot de trois : le skip ne gagne jamais, et le
    verdict reel le plus recent reste le verdict rendu."""
    lot = [
        run("Lean CI", "failure", started_at="2026-11-12T10:00:00Z", rid=1),
        run("Lean CI", "skipped", started_at="2026-11-12T10:05:00Z", rid=2),
        run("Lean CI", "success", started_at="2026-11-12T10:10:00Z", rid=3),
    ]
    for permutation in itertools.permutations(lot):
        folded = pr_gate.dedupe_latest(list(permutation))
        assert len(folded) == 1, permutation
        assert folded[0]["conclusion"] == "success", permutation


# --- 3. self-exclusion -------------------------------------------------------


def test_gate_does_not_wait_for_itself():
    checks = [run("PR gate", None, status="in_progress"), run("Lean CI", "success")]
    pending, bad, ok, _adv = pr_gate.classify(checks, "PR gate")
    assert pending == [] and bad == [] and ok == ["Lean CI"]


def test_self_exclusion_matches_workflow_slash_job_rendering():
    checks = [run("PR gate / gate", None, status="queued")]
    pending, _bad, _ok, _adv = pr_gate.classify(checks, "PR gate")
    assert pending == []


def test_self_exclusion_is_not_a_loose_prefix():
    """"PR gateway" is a different check and must still be judged."""
    checks = [run("PR gateway", "failure")]
    _pending, bad, _ok, _adv = pr_gate.classify(checks, "PR gate")
    assert bad == ["PR gateway (failure)"]


# --- decision table ----------------------------------------------------------


def test_skipped_and_neutral_are_green():
    checks = [run("A", "skipped", rid=1), run("B", "neutral", rid=2)]
    assert decide(checks)[0] == 0


def test_skipped_and_neutral_are_green():
    checks = [run("A", "skipped", rid=1), run("B", "neutral", rid=2)]
    assert decide(checks)[0] == 0


def test_failure_is_reported_by_name():
    code, msg = decide([run("ci / Lean CI (grothendieck_lean)", "failure")])
    assert code == 1
    assert "ci / Lean CI (grothendieck_lean)" in msg


def test_the_9762_shape_fails():
    """Exactly what was merged on 2026-08-07 and made `main` red for ~5 h."""
    checks = [
        run("ci / Lean CI (grothendieck_lean)", "failure", rid=1),
        run("proof-integrity / Proof integrity (grothendieck_lean)", "failure", rid=2),
        run("Secret Scan", "success", rid=3),
        run("banner-guard", "success", rid=4),
    ]
    code, msg = decide(checks)
    assert code == 1
    assert "Lean CI" in msg and "Proof integrity" in msg


def test_the_9858_outage_shape_fails():
    """Replay of the #9858 outage (Actions 2026-08-06): 175 PRs merged while
    the per-PR gates never ran -- check-runs sat at `queued`/`in_progress` with
    no conclusion, or reported `completed` with a null conclusion (runner died).

    A gate that verdicts PASS on this shape is the exact failure mode that let
    175 PRs through unpoliced. Both sub-cases must land in `pending` (classify:
    no conclusion) and the verdict must FAIL --
    the bias-to-fail rule (rule 1) applied to the outage, parallel to the #9762
    replay above (which pins the failure-side, this pins the no-verdict-side).
    """
    # Sub-case 1: runner never picked the check up (queued / in_progress, null).
    queued = [
        run("ci / Lean CI (grothendieck_lean)", None, status="queued", rid=1),
        run("proof-integrity / Proof integrity", None, status="in_progress", rid=2),
        run("CodeQL", "success", rid=3),
    ]
    code, msg = decide(queued)
    assert code == 1, "queued/null checks (outage) must block, not pass"
    assert "Lean CI" in msg

    # Sub-case 2: runner died mid-run -- `completed` with a null conclusion.
    died = [
        run("ci / Lean CI (grothendieck_lean)", None, status="completed", rid=4),
        run("proof-integrity / Proof integrity", "success", rid=5),
    ]
    code, msg = decide(died)
    assert code == 1, "completed/null-conclusion (runner died) must block"
    assert "Lean CI" in msg


# --- wait loop ---------------------------------------------------------------


def _clock(step=10):
    counter = itertools.count(0, step)
    return lambda: next(counter)


def test_settle_requires_two_consecutive_quiet_polls():
    """One quiet poll is not enough: a just-queued workflow has not surfaced."""
    polls = []

    def fetch(_repo, _sha):
        polls.append(1)
        # Quiet, then a late arrival, then quiet twice.
        return {1: [], 2: [run("Late", None, status="queued")], 3: [], 4: []}[len(polls)]

    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=10, poll_sec=0,
        settle_polls=2, sleep=lambda _s: None, fetch=fetch, now=_clock(),
    )
    assert code == 0, msg
    assert len(polls) == 4, "the late arrival must reset the streak"


def test_wait_loop_fails_fast_on_a_failure():
    """Waiting cannot un-fail a check; do not burn 90 minutes to learn that."""
    polls = []

    def fetch(_repo, _sha):
        polls.append(1)
        return [run("Lean CI", "failure")]

    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=90, poll_sec=0,
        settle_polls=2, sleep=lambda _s: None, fetch=fetch, now=_clock(),
    )
    assert code == 1 and "Lean CI" in msg
    assert len(polls) == 1


def test_wait_loop_times_out_into_a_starved_failure():
    """#13510: the wait loop's timeout verdict carries the STARVED marker the
    driver keys on for the self-cancel; the exit code stays 1 (rule 1)."""
    def fetch(_repo, _sha):
        return [run("Slow CI", None, status="in_progress")]

    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=0, poll_sec=0,
        settle_polls=2, sleep=lambda _s: None, fetch=fetch, now=_clock(),
    )
    assert code == 1
    assert msg.startswith("STARVED")
    assert "timed out" in msg and "Slow CI" in msg


# --- #13363 -- pool-saturation early STARVED (all-queued constituents) -------
#
# The defect: under self-hosted pool saturation the gate waiter polls
# constituents that sit `queued` with NO runner assigned -- the verdict cannot
# change until a constituent STARTS, so the waiter burns its full hosted budget
# polling a parked queue. The fix: when every pending constituent is queued
# for `all_queued_polls` consecutive polls PAST the settle_polls floor, the
# loop returns a STARVED verdict immediately. The message keeps the STARVED
# prefix so main()'s self-cancel (#13510) and the stale sweep's cancelled-leg
# remedy apply unchanged.


def test_pending_all_queued_predicate():
    """The predicate judges the SAME entries classify judges: self and advisory
    excluded, conclusion-authoritative, False when nothing is pending."""
    all_queued = [
        run("ci / Lean CI (grothendieck_lean)", None, status="queued", rid=1),
        run("CodeQL", "success", rid=2),
        run("guard-advisory / Probe", None, status="queued", rid=3),
    ]
    assert pr_gate.pending_all_queued(
        all_queued, "PR gate", frozenset({"guard-advisory / Probe"})
    ) is True
    # One runner picked a job up: waiting CAN change the verdict.
    mixed = [
        run("ci / Lean CI (grothendieck_lean)", None, status="queued", rid=4),
        run("proof-integrity / Proof integrity", None, status="in_progress", rid=5),
    ]
    assert pr_gate.pending_all_queued(mixed) is False
    # Nothing pending: the ordinary settle path owns this case.
    settled = [run("CodeQL", "success", rid=6)]
    assert pr_gate.pending_all_queued(settled) is False


def test_all_queued_streak_fires_early_starved():
    """Positive: an all-queued wait set exits at settle_polls + all_queued_polls
    polls -- not at the deadline -- with the self-cancel STARVED marker."""
    polls = []

    def fetch(_repo, _sha):
        polls.append(1)
        return [
            run("ci / Lean CI (grothendieck_lean)", None, status="queued", rid=1),
            run("proof-integrity / Proof integrity", None, status="queued", rid=2),
        ]

    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=10, poll_sec=0,
        settle_polls=2, all_queued_polls=3,
        sleep=lambda _s: None, fetch=fetch, now=_clock(),
    )
    assert code == 1, "rule 1: starvation never passes"
    assert msg.startswith("STARVED"), "must inherit the self-cancel path (#13510)"
    assert "no runner" in msg and "Lean CI" in msg
    assert "timed out" not in msg, "this is the early exit, not the deadline"
    # Poll 1 sits below the settle_polls=2 floor (grace for check-runs to
    # surface); polls 2-4 build the 3-streak -- the floor poll counts toward
    # it, since a surfaced all-queued pending set is already evidence. Exit at
    # poll 4, deadline at 60.
    assert len(polls) == 4, "the settle floor must gate the streak"


def test_all_queued_streak_reset_by_in_progress_constituent():
    """Fail-closed toward waiting: a single constituent flipping to
    in_progress resets the streak -- the verdict CAN now change by waiting."""
    polls = []

    def fetch(_repo, _sha):
        polls.append(1)
        if len(polls) <= 2:
            return [run("Lean CI", None, status="queued")]
        return [run("Lean CI", None, status="in_progress")]

    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=10, poll_sec=0,
        settle_polls=2, all_queued_polls=3,
        sleep=lambda _s: None, fetch=fetch, now=_clock(),
    )
    assert code == 1
    assert "timed out" in msg, "without the reset this exits early at poll 5"
    assert "no runner" not in msg, "the early exit must not fire post-reset"


def test_all_queued_early_exit_disabled_by_default():
    """all_queued_polls=0 keeps the historical behaviour: an all-queued wait
    set polls to the deadline and verdicts the #13510 timeout STARVED."""
    polls = []

    def fetch(_repo, _sha):
        polls.append(1)
        return [run("Lean CI", None, status="queued")]

    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=10, poll_sec=0,
        settle_polls=2,  # all_queued_polls defaults to 0 (disabled)
        sleep=lambda _s: None, fetch=fetch, now=_clock(),
    )
    assert code == 1
    assert msg.startswith("STARVED") and "timed out" in msg
    assert "no runner" not in msg
    # 60 loop polls to the deadline + 1 re-read on the deadline path (#11751).
    assert len(polls) == 61, "legacy budget consumed to the deadline"


# --- #13510 -- starvation renders CANCELLED, not FAILURE ---------------------
#
# The defect: a starved gate (deadline fired, constituents still pending,
# nothing red) concluded FAILURE -- a red leg on a PR with no red check,
# unmergeable until the hourly sweep repaired it. The fix: such a verdict is
# marked STARVED and the driver cancels its own run, so the leg concludes
# CANCELLED (grey, still blocking) and the existing stale-sweep re-drives it
# (#11862: `cancelled` is in the sweep's gate-side RED set by design). Rule 1
# is about never PASSING on unknown -- every exit code below stays 1.


def test_starved_verdict_is_marked_and_names_constituents():
    """Acceptance #13510: the timeout-with-pending verdict carries the marker
    the driver keys on -- without it the self-cancel never fires."""
    code, msg = pr_gate.verdict(pending=["Slow CI"], bad=[], settled=False)
    assert code == 1, "rule 1: starvation never passes"
    assert msg.startswith("STARVED")
    assert "Slow CI" in msg


def test_red_verdict_is_not_marked_starved():
    """Positive control: a genuine red is a FAIL, never STARVED -- the gate
    must keep failing loudly on real failures."""
    code, msg = pr_gate.verdict(pending=[], bad=["Lean CI"], settled=True)
    assert code == 1
    assert msg.startswith("FAIL")
    assert "Lean CI" in msg


def test_empty_wait_set_guard_is_not_starved():
    """The #11751 empty-unsettled sentinel reports a gate BUG -- it must not
    route into the self-cancel path."""
    code, msg = pr_gate.verdict(pending=[], bad=[], settled=False)
    assert code == 1
    assert msg.startswith("FAIL") and "gate bug" in msg


def test_cancel_own_run_true_on_accepted(monkeypatch):
    calls = {}

    class _Proc:
        returncode = 0
        stderr = ""

    def fake_run(cmd, **_kw):
        calls["cmd"] = cmd
        return _Proc()

    monkeypatch.setattr(pr_gate.subprocess, "run", fake_run)
    assert pr_gate.cancel_own_run("o/r", "424242") is True
    assert "repos/o/r/actions/runs/424242/cancel" in " ".join(calls["cmd"])


def test_cancel_own_run_false_on_refusal(monkeypatch):
    class _Proc:
        returncode = 1
        stderr = "409 Conflict"

    monkeypatch.setattr(pr_gate.subprocess, "run", lambda *_a, **_k: _Proc())
    assert pr_gate.cancel_own_run("o/r", "1") is False


def _drive_starved(monkeypatch, extra_args, cancel_result=True):
    """Run main() over a starved wait loop; return (exit, cancels, sleeps)."""
    cancels = []
    sleeps = []

    def fake_wait(*_a, **_k):
        return 1, "STARVED -- timed out waiting for: Slow CI"

    def fake_cancel(repo, run_id):
        cancels.append((repo, run_id))
        return cancel_result

    monkeypatch.setattr(pr_gate, "wait_and_decide", fake_wait)
    monkeypatch.setattr(pr_gate, "cancel_own_run", fake_cancel)
    monkeypatch.setattr(pr_gate.time, "sleep", lambda s: sleeps.append(s))
    monkeypatch.delenv("GITHUB_RUN_ID", raising=False)
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef", *extra_args])
    return code, cancels, sleeps


def test_main_starved_cancels_own_run_then_exits_one(monkeypatch):
    """Acceptance #13510: workflow-run mode renders starvation as a self-
    cancel with a grace wait; the exit code stays 1 (never pass on unknown)."""
    code, cancels, sleeps = _drive_starved(monkeypatch, ["--run-id", "424242"])
    assert code == 1
    assert cancels == [("o/r", "424242")]
    assert sleeps and sleeps[0] == pr_gate.CANCEL_GRACE_SEC


def test_main_starved_without_run_id_stays_plain_fail(monkeypatch):
    """Local run (no run id resolvable): no cancel, plain FAIL, no grace."""
    code, cancels, sleeps = _drive_starved(monkeypatch, [])
    assert code == 1
    assert cancels == [] and sleeps == []


def test_main_starved_no_self_cancel_flag_disables(monkeypatch):
    code, cancels, _ = _drive_starved(
        monkeypatch, ["--run-id", "424242", "--no-self-cancel"])
    assert code == 1 and cancels == []


def test_main_starved_post_mode_does_not_self_cancel(monkeypatch):
    """--post-check-run is the default-branch operator harness (#10433):
    its own run is not the PR's gate leg, so cancelling it would kill the
    POST. It keeps posting the verdict instead."""
    code, cancels, _ = _drive_starved(
        monkeypatch, ["--run-id", "424242", "--post-check-run"])
    assert code == 1 and cancels == []


def test_main_starved_refused_cancel_still_exits_one(monkeypatch):
    """A refused cancel (API hiccup) degrades to the pre-#13510 FAIL, never
    to a pass."""
    code, cancels, sleeps = _drive_starved(
        monkeypatch, ["--run-id", "424242"], cancel_result=False)
    assert code == 1
    assert cancels == [("o/r", "424242")]
    assert sleeps == [], "no grace wait when the cancel never landed"


# --- #27768 -- the INCONCLUSIVE quota verdict renders CANCELLED ------------
#
# The quota verdict (exit 3) means "unknown, replay me", not "false". It used
# to exit 3 with nothing else, so the job leg concluded FAILURE -- a failure
# that never happened, in the very class the stale sweep does NOT re-drive
# (it re-drives cancelled legs). `neutral` cannot be the answer on the required
# leg: the job check-run takes its conclusion from the step's exit status (any
# non-zero exit is FAILURE; `continue-on-error` renders SUCCESS, a false
# green), and `check_run_state.GREEN` counts `neutral` as green -- a neutral
# gate leg would merge PRs whose checks were never read. The rendering is
# therefore the #13510 self-cancel: CANCELLED, replayable by the sweep.

def _drive_inconclusive(monkeypatch, extra_args, cancel_result=True):
    """Run main() over an INCONCLUSIVE quota verdict; return (exit, cancels,
    sleeps)."""
    cancels = []
    sleeps = []

    def fake_wait(*_a, **_k):
        raise pr_gate.QuotaInconclusive("installation quota exhausted")

    def fake_cancel(repo, run_id):
        cancels.append((repo, run_id))
        return cancel_result

    monkeypatch.setattr(pr_gate, "wait_and_decide", fake_wait)
    monkeypatch.setattr(pr_gate, "cancel_own_run", fake_cancel)
    monkeypatch.setattr(pr_gate, "publish_check_run_output",
                        lambda *_a, **_k: True)
    monkeypatch.setattr(pr_gate.time, "sleep", lambda s: sleeps.append(s))
    monkeypatch.delenv("GITHUB_RUN_ID", raising=False)
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef", *extra_args])
    return code, cancels, sleeps


def test_main_inconclusive_cancels_own_run_then_exits_three(monkeypatch):
    """Acceptance #27768: workflow-run mode renders the quota verdict as a
    self-cancel with the grace wait; exit stays 3 (the chainer's replayable
    contract, unchanged)."""
    code, cancels, sleeps = _drive_inconclusive(
        monkeypatch, ["--run-id", "515151"])
    assert code == pr_gate.QUOTA_INCONCLUSIVE_CODE
    assert cancels == [("o/r", "515151")]
    assert sleeps and sleeps[0] == pr_gate.CANCEL_GRACE_SEC


def test_main_inconclusive_without_run_id_stays_plain(monkeypatch):
    """Local run (no run id resolvable): no cancel, no grace, exit 3."""
    code, cancels, sleeps = _drive_inconclusive(monkeypatch, [])
    assert code == pr_gate.QUOTA_INCONCLUSIVE_CODE
    assert cancels == [] and sleeps == []


def test_main_inconclusive_no_self_cancel_flag_disables(monkeypatch):
    code, cancels, _ = _drive_inconclusive(
        monkeypatch, ["--run-id", "515151", "--no-self-cancel"])
    assert code == pr_gate.QUOTA_INCONCLUSIVE_CODE and cancels == []


def test_main_inconclusive_post_mode_does_not_self_cancel(monkeypatch):
    """--post-check-run runs on the default branch; its own run is not the
    PR's gate leg, so it never cancels itself."""
    code, cancels, _ = _drive_inconclusive(
        monkeypatch, ["--run-id", "515151", "--post-check-run"])
    assert code == pr_gate.QUOTA_INCONCLUSIVE_CODE and cancels == []


def test_main_inconclusive_refused_cancel_still_exits_three(monkeypatch):
    """A refused cancel degrades to the status-quo FAILURE leg, never to a
    pass: exit 3 and no grace wait."""
    code, cancels, sleeps = _drive_inconclusive(
        monkeypatch, ["--run-id", "515151"], cancel_result=False)
    assert code == pr_gate.QUOTA_INCONCLUSIVE_CODE
    assert cancels == [("o/r", "515151")]
    assert sleeps == []


def test_main_genuine_fail_never_self_cancels(monkeypatch):
    """Negative control: a real red is a FAIL and keeps the FAILURE leg --
    only verdicts with no answer (STARVED, INCONCLUSIVE) render CANCELLED."""
    cancels = []

    def fake_wait(*_a, **_k):
        return 1, "FAIL -- failing checks: Slow CI (failure)"

    monkeypatch.setattr(pr_gate, "wait_and_decide", fake_wait)
    monkeypatch.setattr(pr_gate, "cancel_own_run",
                        lambda repo, run_id: cancels.append((repo, run_id)))
    monkeypatch.setattr(pr_gate, "publish_check_run_output",
                        lambda *_a, **_k: True)
    monkeypatch.delenv("GITHUB_RUN_ID", raising=False)
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef",
                         "--run-id", "515151"])
    assert code == 1 and cancels == []


# --- #11751 -- phantom FAIL when the deadline fires between polls ------------
#
# The defect: the wait loop's last poll reports `pending=[X]`; the deadline
# fires before the next poll; `X` finishes in the gap; the gate announces
# `FAIL -- timed out waiting for: (none listed)` even though the set is fully
# green. The fix is a final re-read at the deadline: an empty `pending` AND
# empty `bad` after the re-read is treated as a clean settle (after the rule-8
# canary). Acceptance tests below pin the cases listed in #11751 (the four
# originally enumerated by the issue, plus the red-only-at-reread control
# added by #11793 to exercise the `if final_bad:` deadline branch).


def test_11751_phantom_fail_recovers_when_constituent_settles_in_gap():
    """Last poll sees 1 pending, re-read at deadline sees 0 -> PASS.

    Mirrors PR #11746 / run 32242324342: poll N reported `Analyze (actions)`
    pending, the deadline fired, and `Analyze (actions)` completed in the 31s
    gap. Before the fix the gate reported FAIL with an empty list. After the
    fix the re-read at the deadline catches the freshly-settled constituent
    and the verdict is PASS.
    """
    polls = []

    def fetch(_repo, _sha):
        polls.append(1)
        # First poll: 1 pending (Analyze). Re-read at deadline: 0 pending.
        return {1: [run("Analyze (actions)", None, status="in_progress")]}.get(
            len(polls),
            [run("Analyze (actions)", "success", status="completed")],
        )

    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=0, poll_sec=0,
        settle_polls=2, sleep=lambda _s: None, fetch=fetch, now=_clock(),
    )
    assert code == 0, msg
    assert len(polls) == 2, "the deadline path must trigger exactly one re-read"


def test_11751_genuine_still_pending_named_after_reread():
    """A constituent that is STILL pending after the re-read is named in FAIL.

    Non-regression: the re-read does not swallow a real timeout. The verdict
    names the constituent, so a reader can act on it (rerun, investigate).
    """
    def fetch(_repo, _sha):
        return [run("Slow CI", None, status="in_progress")]

    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=0, poll_sec=0,
        settle_polls=2, sleep=lambda _s: None, fetch=fetch, now=_clock(),
    )
    assert code == 1
    assert "Slow CI" in msg, (
        "a still-pending constituent must be named, not hidden"
    )


def test_11751_red_constituent_observed_in_reread_is_not_a_pass():
    """A red observed in the LOOP (fail-fast path) is reported by name.

    Negative control for the recovery path: an all-green gate would be
    indistinguishable from a gate that lost track of a red. The fail-fast
    branch `if bad:` at the top of the loop reports a red observed at any
    poll by name -- this test pins that path (a red seen at poll 1, before
    the deadline re-read ever runs).
    """
    def fetch(_repo, _sha):
        return [run("Broken CI", "failure", status="completed")]

    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=0, poll_sec=0,
        settle_polls=2, sleep=lambda _s: None, fetch=fetch, now=_clock(),
    )
    assert code == 1
    assert "Broken CI" in msg


def test_11751_red_appearing_only_at_reread_is_reported_by_name():
    """A red observed ONLY at the deadline re-read is reported by name.

    Companion to the previous test (#11793 N1). The fail-fast `if bad:` at the
    top of the loop covers a red seen at any poll; this test pins the
    deadline re-read branch `if final_bad:` -- the one that protects against
    a constituent flipping red in the gap between the last poll and the
    re-read. Without it, the recovery path (`if not final_pending and not
    final_bad`) could mask a fresh red by routing it through the
    already-settled happy path. The fetch mock yields:

      poll 1: 1 pending  (constituent still in flight at last poll)
      re-read: 1 failure (constituent completes red in the gap)

    Verdict must be FAIL with the constituent named -- not the `(none listed)`
    placeholder the pre-#11751 code emitted.
    """
    polls = []

    def fetch(_repo, _sha):
        polls.append(1)
        return {1: [run("Slow CI", None, status="in_progress")]}.get(
            len(polls),
            [run("Slow CI", "failure", status="completed")],
        )

    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=0, poll_sec=0,
        settle_polls=2, sleep=lambda _s: None, fetch=fetch, now=_clock(),
    )
    assert code == 1, msg
    assert "Slow CI" in msg, (
        "a red appearing at the deadline re-read must be named, not hidden"
    )
    assert len(polls) == 2, "the deadline path must trigger exactly one re-read"


def test_11751_no_path_emits_none_listed_placeholder():
    """`(none listed)` is unreachable after the fix.

    Two scenarios used to print it: (a) the wait-loop path with an empty
    re-read pending, now recovered to PASS; (b) `verdict()` itself when called
    with `pending=[]` and `settled=False`, now guarded. We exercise both at
    the verdict layer (the wait-loop layer is covered by the tests above).
    """
    code, msg = pr_gate.verdict(pending=[], bad=[], settled=False)
    assert code == 1
    assert "none listed" not in msg, (
        "(none listed) placeholder is unreachable after #11751"
    )
    assert "gate bug" in msg, (
        "an empty unsettled verdict must declare itself a gate bug, "
        "not look like a benign display"
    )


# --- legacy commit statuses --------------------------------------------------


def test_legacy_status_error_maps_to_failure():
    """Some integrations post `error`, which has no check-run equivalent."""
    checks = [
        {"name": "legacy/lint", "status": "completed", "conclusion": "failure",
         "started_at": "2026-08-07T00:00:00Z", "id": 9},
    ]
    assert decide(checks)[0] == 1


def test_pending_legacy_status_blocks_settling():
    checks = [
        {"name": "legacy/lint", "status": "in_progress", "conclusion": "",
         "started_at": "2026-08-07T00:00:00Z", "id": 9},
    ]
    pending, _bad, _ok, _adv = pr_gate.classify(checks)
    assert pending == ["legacy/lint [in_progress/none]"]


# --- fork exemption (issue #10072) -------------------------------------------
#
# A student PR from a fork is not subject to internal CI conventions
# (cf. .claude/rules/student-pr-reviews.md). The workflow passes --is-fork
# when head.repo.fork == true; the script must short-circuit to exit 0
# without polling, while still NOT changing the verdict for non-fork PRs
# whose CI is red. These two tests pin both halves of the contract.


def test_fork_short_circuits_to_pass_without_polling(monkeypatch):
    """`--is-fork` returns 0 and never POLLS.

    #30481 (C1): the fork path now makes AT MOST ONE read -- the workflow
    runs of the head, to COUNT what was skipped. It still never calls
    `wait_and_decide`, never fetches the check state, and never judges a
    check: the fork verdict is an admission, not a measurement.
    """

    def explode_on_poll(*_args, **_kwargs):
        raise AssertionError("fork path must not poll")

    monkeypatch.setattr(pr_gate, "wait_and_decide", explode_on_poll)
    monkeypatch.setattr(
        pr_gate,
        "_fetch_workflow_runs",
        lambda *_a, **_k: [
            {"name": "Lean CI", "conclusion": "skipped"},
            {"name": "Secret Scan", "conclusion": "success"},
        ],
    )
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef", "--is-fork"])
    assert code == 0


def test_le_court_circuit_de_fork_nombre_les_workflows_sautes(monkeypatch, capsys):
    """#30481 (C1): the fork message COUNTS what the gate did not run.

    Before the fix the message read "no workflows counted" -- exact, and
    mute: the reader could not tell "nothing was counted" from "everything
    was skipped". The measured shape of a fork head (#30460, 2026-12-04):
    most workflows are skipped because a fork PR does not get the internal
    CI conventions.
    """
    monkeypatch.setattr(
        pr_gate,
        "_fetch_workflow_runs",
        lambda *_a, **_k: [
            {"name": "Lean CI", "conclusion": "skipped"},
            {"name": "Notebook Exec Sequence Ratchet", "conclusion": "skipped"},
            {"name": "Secret Scan", "conclusion": "success"},
            # le run de la porte elle-meme est en cours : `conclusion` est
            # nul, il ne compte pas dans les workflows CONCLUS.
            {"name": "PR gate", "conclusion": None},
        ],
    )
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef", "--is-fork"])
    assert code == 0
    out = capsys.readouterr().out
    assert "2 of 3 concluded workflows on this head were skipped" in out, out
    # The admission is still an admission: the message says it did not measure.
    assert "CI not measured" in out, out


def test_le_compte_de_fork_attribue_les_runs_du_fork(monkeypatch, capsys):
    """L'ATTRIBUTION : un run dont le depot d'origine n'est pas le depot qui
    l'execute appartient au fork. Mesure sur #30460 (2026-12-04) : 14 runs du
    fork a 18:42, puis 14 runs de l'amont a 19:15 sur la MEME tete de commit
    (le commit avait ete pousse sur l'amont). Sans cette attribution, le
    compte melee deux PRs et le nombre du fork devient faux.
    """
    fork_runs = [
        {"name": "Lean CI", "conclusion": "skipped",
         "head_repository": {"id": 999}, "repository": {"id": 526622110}},
        {"name": "Secret Scan", "conclusion": "success",
         "head_repository": {"id": 999}, "repository": {"id": 526622110}},
    ]
    upstream_runs = [
        {"name": "Lean CI", "conclusion": "success",
         "head_repository": {"id": 526622110}, "repository": {"id": 526622110}},
    ]
    monkeypatch.setattr(
        pr_gate, "_fetch_workflow_runs",
        lambda *_a, **_k: fork_runs + upstream_runs,
    )
    code = pr_gate.main(["--repo", "jsboige/CoursIA", "--sha", "deadbeef", "--is-fork"])
    assert code == 0
    out = capsys.readouterr().out
    assert "1 of 2 concluded workflows of this fork were skipped" in out, out


def test_le_compte_sans_attribution_porte_sur_la_tete(monkeypatch, capsys):
    """Sans bloc `repository`, le compte porte sur LA TETE -- et le message le
    dit, pour ne pas faire passer un compte melange pour le compte du fork."""
    monkeypatch.setattr(
        pr_gate, "_fetch_workflow_runs",
        lambda *_a, **_k: [
            {"name": "Lean CI", "conclusion": "skipped"},
            {"name": "Secret Scan", "conclusion": "success"},
        ],
    )
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef", "--is-fork"])
    assert code == 0
    out = capsys.readouterr().out
    assert "1 of 2 concluded workflows on this head were skipped" in out, out


def test_le_court_circuit_de_fork_dit_que_le_compte_est_illisible(monkeypatch, capsys):
    """A read that fails does NOT fabricate a number, and does NOT turn the
    fork red: #10072 (a fork PR stays mergeable) comes before the measure.
    """
    def boom(*_args, **_kwargs):
        raise pr_gate.GateError("gh api exploded")

    monkeypatch.setattr(pr_gate, "_fetch_workflow_runs", boom)
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef", "--is-fork"])
    assert code == 0
    out = capsys.readouterr().out
    assert "skipped-workflow count unreadable" in out, out


def test_fork_pass_holds_even_if_other_checks_would_have_failed(monkeypatch):
    """`--is-fork` does not consult the CI state. The bypass is unconditional.

    Hooks the same way the previous test does, but adds a hypothetical
    failing check that, in the non-fork path, would have produced exit 1.
    Useful regression: protects against a future refactor that "helpfully"
    inspects the check state before deciding to bypass.
    """
    monkeypatch.setattr(
        pr_gate,
        "wait_and_decide",
        lambda *_a, **_kw: (1, "FAIL -- failing checks: Lean CI"),
    )
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef", "--is-fork"])
    assert code == 0


def test_non_fork_path_is_unchanged(monkeypatch):
    """Without `--is-fork`, the script still aggregates normally.

    Regression guard: confirms the fork bypass only fires when the flag is
    present. The fake below is a passing aggregate, so the exit code is 0;
    the assertion that matters is that the bypass branch was NOT taken.
    """
    calls = []

    def fake_wait(*args, **kwargs):
        calls.append((args, kwargs))
        return 0, "PASS -- no failing checks"

    monkeypatch.setattr(pr_gate, "wait_and_decide", fake_wait)
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"])
    assert code == 0
    assert len(calls) == 1, "non-fork path must still call wait_and_decide"


# --- advisory decoupling (rule 6, PRs #10063 / #10080) ----------------------


def test_advisory_failure_does_not_block():
    """The regression this file exists for: a red advisory left the gate red.

    Shape taken from #10063 measured on 2026-08-08 -- the advisory job crashed
    on an unbound shell variable, and `PR gate` went FAILURE with it.
    """
    checks = [
        run("G-VAR-2/3 GENRE signals (advisory, non-blocking)", "failure"),
        run("Lean CI", "success"),
    ]
    pending, bad, ok, advisory = pr_gate.classify(checks, "PR gate")
    assert bad == [], "an advisory failure must never reach the blocking list"
    assert pending == []
    assert ok == ["Lean CI"]
    assert advisory == ["G-VAR-2/3 GENRE signals (advisory, non-blocking) (failure)"]
    assert pr_gate.verdict(pending, bad, settled=True)[0] == 0


def test_advisory_pending_does_not_hold_the_gate():
    """A hung advisory must not keep the repository waiting."""
    checks = [
        run("CJK residue advisory (label, non-blocking)", None, status="in_progress"),
        run("Lean CI", "success"),
    ]
    pending, bad, _ok, advisory = pr_gate.classify(checks, "PR gate")
    assert pending == [] and bad == []
    assert advisory == ["CJK residue advisory (label, non-blocking) (in_progress)"]


# --- le check Copilot : le verdict vit dans la review, pas dans le check-run ---
#
# Mesure du 2026-12-15, 4 PRs nb_coder (#32186, #32207, #32256, #32259) :
# le check `copilot-pull-request-reviewer` est en `failure` alors que son job
# n'a jamais demarre (annotation du job 152383184204 : "This Copilot code
# review job could not start because its review request is no longer valid.").
# Le gate renduait FAIL sur ce seul motif, et la PR ne pouvait pas etre
# corrigee (`gh run rerun` : "This workflow run cannot be retried").

def test_le_check_copilot_ne_bloque_pas_le_gate():
    """Un job Copilot qui n'a pas demarre n'est pas un verdict de code."""
    checks = [
        run("copilot-pull-request-reviewer", "failure"),
        run("Lean CI", "success"),
    ]
    pending, bad, ok, advisory = pr_gate.classify(checks, "PR gate")
    assert bad == [], "un check de revue sans job started ne bloque pas"
    assert pending == []
    assert ok == ["Lean CI"]
    assert advisory == ["copilot-pull-request-reviewer (failure)"]
    assert pr_gate.verdict(pending, bad, settled=True)[0] == 0


def test_un_check_copilot_en_vol_ne_tient_pas_le_gate():
    """Meme en vol : le check de revue ne fait pas attendre le gate."""
    checks = [
        run("copilot-pull-request-reviewer", None, status="in_progress"),
        run("Lean CI", "success"),
    ]
    pending, bad, _ok, advisory = pr_gate.classify(checks, "PR gate")
    assert pending == [] and bad == []
    assert advisory == ["copilot-pull-request-reviewer (in_progress)"]


def test_un_autre_check_rouge_bloque_toujours():
    """Controle negatif : l'exemption est nommee, pas generale."""
    checks = [
        run("copilot-pull-request-reviewer", "failure"),
        run("Lean CI", "failure"),
    ]
    _pending, bad, _ok, _advisory = pr_gate.classify(checks, "PR gate")
    assert bad == ["Lean CI (failure)"]


def test_le_check_copilot_est_toujours_imprime():
    """Regle 6 : un signal consultatif ne disparaît pas du log du gate."""
    pr_gate._report_advisory(["copilot-pull-request-reviewer (failure)"])


def test_advisory_marker_is_case_insensitive():
    checks = [run("Slidev Build ADVISORY", "failure")]
    _pending, bad, _ok, advisory = pr_gate.classify(checks, "PR gate")
    assert bad == [] and len(advisory) == 1


def test_short_header_trio_job_was_retired_by_c10330():
    """Incident #10104 -- the short-header trio job was advisory by design
    (exit 0, label-only, see variation-tag-guard.yml comment) but its job name
    originally lacked the `advisory` marker. A lingering in_progress check-run
    then made pr_gate.py wait on it until the 90-min timeout, blocking every PR
    whose body lacked the Quoi/Preuve/Perimetre trio (e.g. #10104 itself).

    c.10330 / PR retired the job entirely: the convention was voluntarily not
    promulgated (cf. issue title "pas une nouvelle regle"), so the label
    `variation-short-header-missing` flagged 69 % of PRs without ever
    discriminating anything. The marker invariant from #10104 is no longer
    load-bearing (no job means no risk of a stuck gate), but the contract on
    `is_advisory` is preserved: if someone re-cables a job with the same name
    pattern, the marker MUST come back with it, otherwise #10104 resurrects.
    """
    # The retired job name still routes through is_advisory() if ever seen on a
    # check-run (e.g. from a stale in-progress hung-run). Pin the marker:
    job_name = "Check short-header trio (advisory, label, non-blocking, #9861)"
    assert pr_gate.is_advisory(job_name), (
        "if the short-header job is ever re-cabled, its name MUST carry the "
        "advisory marker to prevent a recurrence of the #10104 stuck-gate"
    )


# --- workflow-name advisory recovery (PRs #12524, #12783, measured 2026-08-25)


def test_advisory_by_workflow_name_recovers_machine_dep_timing():
    """Incident: `machine-dep-timing` is the job name; the parent workflow is
    `machine-dep-timing-advisory`. Without the workflow-name roster, the gate
    misclassified the cancelled check as blocking -- leaving PRs #12524 (44h)
    and #12783 (9h) stuck open. The fix lets `derive_advisory_jobs` carry the
    job into the advisory bucket via the parent workflow's name.
    """
    checks = [run("machine-dep-timing", "cancelled")]
    pending, bad, ok, advisory = pr_gate.classify(
        checks, "PR gate", frozenset({"machine-dep-timing"})
    )
    assert bad == [], (
        "machine-dep-timing must be advisory when its parent workflow "
        "is machine-dep-timing-advisory, even though the job name itself "
        "does not carry the marker"
    )
    assert pending == []
    assert ok == []
    assert advisory == ["machine-dep-timing (cancelled)"]


def test_advisory_jobs_roster_only_advisory_workflows():
    """The workflow-name roster must be tight: a non-advisory workflow with a
    job name that happens to overlap an advisory one must NOT be pulled in
    by accident. Pin the contract via a synthetic non-advisory workflow that
    would otherwise pollute the set.
    """
    roster = pr_gate.derive_advisory_jobs()
    assert "PR gate" not in roster, "the gate itself must never be advisory"
    assert "Lean CI" not in roster, "non-advisory workflow jobs must not leak"
    assert roster, "an empty roster would silently disable the workflow-name path"
    # `machine-dep-timing` is the workflow the 2026-08-25 incident was about,
    # so it must stay covered -- but NOT under a pinned spelling. #12860
    # (a81c5842c) gave its job an explicit `name: machine-dep-timing
    # (advisory)`, which fixed the incident AT THE SOURCE: the marker now
    # lives in the job name, so `is_advisory` catches it by substring and the
    # roster is merely a second line of defence. Pinning the bare job key
    # asserted the SYMPTOM (a nameless job recovered via the roster), so
    # repairing the cause read as a regression and turned `main` red for 3
    # consecutive runs (2026-08-25T12:35Z, 2026-08-26T00:26Z, 05:02Z).
    # Assert coverage; let the spelling drift.
    assert any(j.startswith("machine-dep-timing") for j in roster), (
        "the workflow behind the 2026-08-25 incident must stay covered"
    )


ADVISORY_WORKFLOW_FIXTURE = "name: synthetic (advisory)\non:\n  pull_request:\njobs:\n  nameless-job:\n    runs-on: ubuntu-latest\n    steps:\n      - run: 'true'\n"

BLOCKING_WORKFLOW_FIXTURE = "name: synthetic blocking\non:\n  pull_request:\njobs:\n  nameless-job-blocking:\n    runs-on: ubuntu-latest\n    steps:\n      - run: 'true'\n"


def test_advisory_jobs_roster_recovers_a_nameless_job(tmp_path):
    """The contract the 2026-08-25 incident actually exposed: a job whose
    WORKFLOW name carries the marker but whose JOB name does not must still
    be routed as advisory. Held on a synthetic fixture rather than on a live
    workflow, so that repairing a real workflow's job name -- which is the
    better fix, and what #12860 did -- can never read as a regression again.
    """
    (tmp_path / "synthetic-advisory.yml").write_text(
        ADVISORY_WORKFLOW_FIXTURE, encoding="utf-8"
    )
    (tmp_path / "synthetic-blocking.yml").write_text(
        BLOCKING_WORKFLOW_FIXTURE, encoding="utf-8"
    )
    roster = pr_gate.derive_advisory_jobs(workflows_dir=str(tmp_path))
    assert "nameless-job" in roster, (
        "a job with no `name:` must be recovered by its key"
    )
    assert "nameless-job-blocking" not in roster, (
        "a non-advisory workflow must not leak its jobs into the roster"
    )
    # And the routing the roster exists to enable:
    checks = [run("nameless-job", "failure")]
    _pending, bad, _ok, advisory = pr_gate.classify(checks, "PR gate", roster)
    assert bad == [] and len(advisory) == 1


def test_advisory_jobs_roster_handles_missing_directory(tmp_path):
    """An unreadable roster must not weaponise the gate against every PR
    (same contract as derive_always_on_jobs). The empty frozenset disables
    the workflow-name path and `classify` falls back to the historical
    behaviour (job-name match only).
    """
    roster = pr_gate.derive_advisory_jobs(workflows_dir=str(tmp_path / "nope"))
    assert roster == frozenset()
    # Even with an empty roster, a job-name advisory still routes correctly.
    checks = [run("CJK residue advisory (label, non-blocking)", "failure")]
    _pending, bad, _ok, advisory = pr_gate.classify(checks, "PR gate", roster)
    assert bad == [] and len(advisory) == 1
    # And a hung advisory must not hold the gate:
    job_name = "CJK residue advisory (label, non-blocking)"
    checks = [run(job_name, None, status="in_progress"), run("Lean CI", "success")]
    pending, bad, _ok, advisory = pr_gate.classify(checks, "PR gate")
    assert pending == [] and bad == [], "a hung advisory must not hold the gate"
    assert advisory == [f"{job_name} (in_progress)"]


def test_green_advisory_counts_as_a_normal_pass():
    """Only non-green advisory checks are singled out for reporting."""
    checks = [run("Large blob advisory (>= 10 MiB)", "success")]
    _pending, bad, ok, advisory = pr_gate.classify(checks, "PR gate")
    assert bad == [] and advisory == []
    assert ok == ["Large blob advisory (>= 10 MiB)"]


def test_catalog_drift_job_name_carries_the_advisory_marker():
    """#15998 -- the catalog-drift job declared itself NON-BLOCKING twice in its
    own header (and in catalog-pr-hygiene / ci-aggregator docs), but
    `pr_gate.py` classifies advisory by NAME (rule 6, ADVISORY_MARKER) and never
    reads `fast_lane_registry.py`. Named "Notebook catalog drift (read-only)",
    the job carried no marker, so any infrastructure failure (runner, pip
    install, `generate_catalog` exit 2 on missing git metadata, cf #14831) was
    counted as a REQUIRED check and reddened every notebook/README PR --
    observed firsthand on #15996: "PR gate: FAIL -- failing checks: Notebook
    catalog drift (read-only) (failure)" while every other check passed.

    The repair is the marker in the job name, not a registry entry: the
    registry is consumed by the fast lane (which would then also RUN the
    catalog generation on every PR), whereas `is_advisory` reads the emitted
    check-run name. Asserted over whatever the job is called today -- so a
    future rename that keeps the marker passes, and one that drops it fails.
    """
    if pr_gate.yaml is None:  # pragma: no cover - PyYAML is a CI dependency
        pytest.skip("PyYAML unavailable: cannot read the workflow")
    wf_path = Path(pr_gate.DEFAULT_WORKFLOWS_DIR) / "catalog-drift.yml"
    data = pr_gate.yaml.safe_load(wf_path.read_text(encoding="utf-8"))
    job_names = pr_gate._workflow_job_names(data)
    assert job_names, "catalog-drift.yml must declare at least one job"
    for name in job_names:
        assert pr_gate.is_advisory(name), (
            "the catalog-drift job name must carry the `advisory` marker "
            "(#15998): pr_gate.py reads the check-run name, not the header "
            "comment, so dropping the marker silently re-arms a hard gate "
            "against every PR touching a notebook or a series README"
        )
    # The defect the marker fixes must stay measurable: with the workflow name
    # as it stands, the historical spelling is still classified BLOCKING. If
    # this ever flips, the workflow name has absorbed the marker and the
    # job-name invariant above stopped being the load-bearing surface.
    wf_name = data.get("name") or ""
    assert not pr_gate.is_advisory("Notebook catalog drift (read-only)", wf_name)


def test_translation_drift_job_name_carries_the_advisory_marker():
    """Meme defaut que #15998, sur le job translation-drift.

    Le workflow `translation-drift.yml` annonce « non-blocking, read-only »
    depuis son en-tete (#4957), et son job se nommait « Translation drift
    (read-only) » -- sans le marqueur. `pr_gate.py` classant par NOM
    (`ADVISORY_MARKER`, regle 6), un echec d'infrastructure de ce job comptait
    comme un check REQUIS : le gate rougissait alors que le job lui-meme
    n'avait rien signale. Mesure sur #22216 le 2026-10-26 : « PR gate: FAIL
    -- failing checks: Translation drift (read-only) (failure) », sur un job
    mort au checkout (fetch promisor), tous les autres checks verts.

    Le correctif est le marqueur dans le NOM du job -- comme pour catalog-drift
    (#15998) -- et non une entree de registre : pr_gate.py lit le nom du
    check-run emis, pas l'en-tete du workflow.
    """
    if pr_gate.yaml is None:  # pragma: no cover - PyYAML is a CI dependency
        pytest.skip("PyYAML unavailable: cannot read the workflow")
    wf_path = Path(pr_gate.DEFAULT_WORKFLOWS_DIR) / "translation-drift.yml"
    data = pr_gate.yaml.safe_load(wf_path.read_text(encoding="utf-8"))
    job_names = pr_gate._workflow_job_names(data)
    assert job_names, "translation-drift.yml must declare at least one job"
    for name in job_names:
        assert pr_gate.is_advisory(name), (
            "the translation-drift job name must carry the `advisory` marker "
            "(#15998): pr_gate.py reads the check-run name, not the header "
            "comment, so dropping the marker silently re-arms a hard gate "
            "against every PR whose merge ref triggers the read-only check"
        )
    # The defect the marker fixes must stay measurable: with the workflow name
    # as it stands, the historical spelling is still classified BLOCKING. If
    # this ever flips, the workflow name has absorbed the marker and the
    # job-name invariant above stopped being the load-bearing surface.
    wf_name = data.get("name") or ""
    assert not pr_gate.is_advisory("Translation drift (read-only)", wf_name)


def test_non_advisory_failure_still_blocks():
    """Guard against the fix becoming a blanket amnesty."""
    checks = [
        run("Lean CI (grothendieck_lean)", "failure"),
        run("Exercises >= 3 advisory (label, non-blocking)", "failure"),
    ]
    _pending, bad, _ok, advisory = pr_gate.classify(checks, "PR gate")
    assert bad == ["Lean CI (grothendieck_lean) (failure)"]
    assert len(advisory) == 1
    assert pr_gate.verdict([], bad, settled=True)[0] == 1


def test_advisory_is_printed_not_swallowed(capsys):
    """The gate must not be the reason an advisory signal disappears."""
    pr_gate._report_advisory(["Twin parity SHA mismatch (advisory) (failure)"])
    out = capsys.readouterr().out
    assert "not blocking" in out
    assert "Twin parity SHA mismatch (advisory) (failure)" in out


def test_advisory_failure_alone_settles_green_end_to_end():
    """Whole-loop check: the #10063 shape now reaches exit 0."""
    checks = [
        run("G-VAR-2/3 GENRE signals (advisory, non-blocking)", "failure"),
        run("Lean CI", "success"),
    ]
    code, msg = pr_gate.wait_and_decide(
        repo="o/r",
        sha="deadbeef",
        timeout_min=1,
        poll_sec=0,
        self_name=pr_gate.DEFAULT_SELF_NAME,
        settle_polls=2,
        sleep=lambda _s: None,
        fetch=lambda _r, _s: checks,
        now=lambda: 0.0,
    )
    assert code == 0, msg


# --- delivery canary (rule 8, PR #10036 / #9858) -----------------------------
#
# A settled set containing NONE of the always-on workflows means CI was never
# created for the PR -- the 2026-08-06 (#9858) partial-delivery failure mode,
# where pr-gate ran and stabilised on a near-empty bouquet while the rest of CI
# sat uncreated (175 PRs merged unpoliced). The canary refuses to pass on that
# shape. The always-on roster is DERIVED from .github/workflows (jobs whose
# workflow fires on pull_request with no paths: filter); judging on observed
# NAMES (not the ok bucket) so advisory always-on jobs still count as delivered.

# A small, stable roster for the pure-logic tests (independent of the live
# workflows dir, which drifts as workflows are added -- exactly why the real
# gate derives it rather than baking it in).
_CANARY = frozenset(
    {"No notebook health regression", "Gitleaks secret scanner"}
)


def test_empty_set_means_platform_did_not_deliver():
    """Replaces the old `test_no_checks_at_all_passes`.

    An empty settled set is indistinguishable from a partial delivery, so rule 1
    (bias to fail) says refuse rather than pass. The pure `verdict`/`decide`
    layer still returns PASS on empty (delivery is a wait-loop concern), but the
    armed canary makes the *gate* exit 1 -- which is what closes the #9858 hole.
    """
    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=1, poll_sec=0, settle_polls=1,
        always_on_jobs=_CANARY,
        sleep=lambda _s: None, fetch=lambda _r, _s: [], now=lambda: 0.0,
    )
    assert code == 1, msg
    assert "did not deliver" in msg


def test_canary_passes_when_an_always_on_is_present():
    """A healthy PR surfaces at least one always-on check -> delivered."""
    checks = [
        run("No notebook health regression", "success", rid=1),
        run("Lean CI", "success", rid=2),
    ]
    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=1, poll_sec=0, settle_polls=1,
        always_on_jobs=_CANARY,
        sleep=lambda _s: None, fetch=lambda _r, _s: checks, now=lambda: 0.0,
    )
    assert code == 0, msg


def test_canary_counts_a_red_advisory_always_on_as_delivered():
    """The trap (acceptance criterion 2): an advisory always-on diverted out of
    `ok` by rule 6 must STILL count as delivered. Judging on `ok` would falsely
    flag a healthy PR whose only always-on happened to be a red advisory.
    """
    assert pr_gate.platform_delivered(
        [run("Gitleaks secret scanner", "success")], _CANARY
    ) is True
    # Same job, failing -- still present by NAME, so still delivered.
    assert pr_gate.platform_delivered(
        [run("Gitleaks secret scanner", "failure")], _CANARY
    ) is True


def test_canary_fires_on_partial_delivery_pr_gate_only():
    """The #9858 partial-delivery hole: pr-gate ran, nothing else did.

    pr-gate is excluded from the roster (the gate never canaries itself), so a
    bouquet of only the gate's own check is an undelivered PR.
    """
    checks = [run("PR gate", "success", rid=1)]
    assert pr_gate.platform_delivered(checks, _CANARY) is False
    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=1, poll_sec=0, settle_polls=1,
        always_on_jobs=_CANARY,
        sleep=lambda _s: None, fetch=lambda _r, _s: checks, now=lambda: 0.0,
    )
    assert code == 1 and "did not deliver" in msg


def test_canary_fires_when_only_non_always_on_checks_ran():
    """Path-filtered checks ran but no always-on did -> platform degraded."""
    checks = [run("ci / Lean CI (grothendieck_lean)", "success", rid=1)]
    assert pr_gate.platform_delivered(checks, _CANARY) is False


# --- #32688 : le canary NOMME la cause quand le message de tete la porte ---
#
# GitHub n'a cree AUCUN workflow pour la PR #32498 parce que le marqueur de
# saut de CI etait cite en clair dans le CORPS du message du commit de tete
# (mesure du 2026-12-17 : 0 run sur la tete fautive, 16 runs sur la tete
# precedente de la meme branche, dont le message ne portait pas le marqueur).
# Sans cause nommee, ce rouge de PLATE-FORME se lit comme un defaut de fond de
# la PR -- et le lecteur va chercher un defaut de code qui n'existe pas.


def test_canary_names_the_skip_token_cause_found_in_the_head_body():
    """Le marqueur dans le CORPS du message de tete : le verdict le nomme."""
    message = (
        "fix(ci,#32498): le temoin de la promesse quotidienne\n\n"
        "la forme ` on main [skip ci]` est mesuree sur origin/main"
    )
    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=1, poll_sec=0, settle_polls=1,
        always_on_jobs=_CANARY,
        sleep=lambda _s: None, fetch=lambda _r, _s: [], now=lambda: 0.0,
        fetch_message=lambda _r, _s: message,
    )
    assert code == 1, msg
    assert "did not deliver" in msg
    assert "CAUSE ETABLIE" in msg
    assert "corps" in msg


def test_canary_keeps_its_text_when_no_cause_is_read():
    """Pas de message lu -> pas de cause deduite : le texte reste celui d'avant."""
    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=1, poll_sec=0, settle_polls=1,
        always_on_jobs=_CANARY,
        sleep=lambda _s: None, fetch=lambda _r, _s: [], now=lambda: 0.0,
        fetch_message=lambda _r, _s: "",
    )
    assert code == 1, msg
    assert "did not deliver" in msg
    assert "CAUSE ETABLIE" not in msg


def test_an_unreadable_head_message_does_not_change_the_verdict():
    """Une lecture impossible laisse le verdict intact (la cause est un bonus)."""

    def boom(_repo, _sha):
        raise OSError("reseau indisponible")

    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=1, poll_sec=0, settle_polls=1,
        always_on_jobs=_CANARY,
        sleep=lambda _s: None, fetch=lambda _r, _s: [], now=lambda: 0.0,
        fetch_message=boom,
    )
    assert code == 1, msg
    assert "CAUSE ETABLIE" not in msg


def test_the_head_message_is_not_read_while_the_canary_does_not_fire():
    """Le chemin nominal ne paie aucune lecture supplementaire."""
    calls = []

    def spy(_repo, _sha):
        calls.append(1)
        return "sujet\n\ncorps [skip ci]"

    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=1, poll_sec=0, settle_polls=1,
        always_on_jobs=_CANARY,
        sleep=lambda _s: None,
        fetch=lambda _r, _s: [run("No notebook health regression", "success", rid=1)],
        now=lambda: 0.0,
        fetch_message=spy,
    )
    assert code == 0, msg
    assert calls == []


def test_canary_is_disabled_when_roster_is_empty():
    """An unreadable/empty roster must not block every PR (safe-open).

    derive_always_on_jobs returns empty when the dir is missing or YAML fails;
    the gate then behaves exactly as before rule 8. Confirming that contract
    here, against the real repo so the derivation itself is exercised.
    """
    jobs = pr_gate.derive_always_on_jobs(
        "this/does/not/exist", pr_gate.DEFAULT_SELF_NAME
    )
    assert jobs == frozenset()
    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=1, poll_sec=0, settle_polls=1,
        always_on_jobs=None,
        sleep=lambda _s: None, fetch=lambda _r, _s: [], now=lambda: 0.0,
    )
    assert code == 0, "disabled canary must not turn an empty set into a failure"


def test_derive_always_on_reads_real_workflows_and_excludes_self():
    """Acceptance criterion 1: the roster is derived, not hardcoded, and never
    includes the gate's own job. Run against the live .github/workflows.
    """
    jobs = pr_gate.derive_always_on_jobs()
    # #12773 tranche 2b made Source-Output Ratchet path-filtered, dropping the
    # roster from 6 to 5.  5 is the floor for THIS roster; the assertion exists
    # to trip on decay to "no always-on jobs at all" (partial delivery, #9858),
    # so a future tranche shrinking it further must update this number too.
    assert len(jobs) >= 5, "expected at least the catalog/secret/regression/" \
        "stale-base/variation always-on jobs from the real repo"
    assert all(pr_gate.DEFAULT_SELF_NAME not in j for j in jobs), \
        "the gate must never canary itself"
    # A job known to be always-on (secret-scan, no paths filter) is present.
    # Was the catalog-guard job until #11012 removed that workflow; anchoring on
    # a job whose workflow can be deleted makes this test a hostage to unrelated
    # CI churn, so prefer a gate the repo cannot ship without.
    assert "Gitleaks secret scanner" in jobs


def test_pr_gate_waits_on_the_named_perimeter_owner():
    """The dedicated perimeter check remains a blocking PR-gate constituent.

    Since #25510 the check-run is published by the fast lane inside the job
    below: the gate waits on that JOB (in the canary), then reads the named
    verdict."""
    host = "Always-on guards -- metadata + body"
    jobs = pr_gate.derive_always_on_jobs()
    assert host in jobs, "PR gate canary no longer sees the perimeter host job"
    pending, _bad, _ok, _advisory = pr_gate.classify(
        [run(host, None, status="in_progress")], "PR gate"
    )
    assert pending == [f"{host} [in_progress/none]"]

    owner = "perimeter review guard (#11268)"

    pending, bad, _ok, advisory = pr_gate.classify(
        [run(owner, None, status="in_progress")], "PR gate"
    )
    assert pending == [f"{owner} [in_progress/none]"]
    assert bad == [] and advisory == []

    _pending, bad, _ok, advisory = pr_gate.classify([run(owner, "failure")], "PR gate")
    assert bad == [f"{owner} (failure)"]
    assert advisory == []


def test_fork_short_circuit_skips_the_canary(monkeypatch):
    """Acceptance criterion 4: a fork PR never reaches the canary.

    Forks short-circuit in main() before wait_and_decide is ever called, so even
    a would-be-firing canary cannot touch a student PR.
    """
    def explode(*_a, **_kw):
        raise AssertionError("fork path must not poll or canary")
    monkeypatch.setattr(pr_gate, "wait_and_decide", explode)
    monkeypatch.setattr(pr_gate, "derive_always_on_jobs", explode)
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef", "--is-fork"])
    assert code == 0


# --- stale rollup recovery (issue #10435, acceptance 3) ----------------------
#
# The defect #10435 documents is structural at the *workflow trigger* level
# (pr-gate.yml never re-aggregates after a guard it depends on flips green, so
# a PR stays BLOCKED until a manual `gh run rerun`). But the recovery mechanism
# a rerun exploits is a PROPERTY of classify/verdict that must not silently
# change: a required check that was in flight (pending) on the first rollup
# must, on the re-rollup, be seen as settled-green and flip the verdict from
# FAIL (timed out) to PASS -- WITHOUT a new commit push. This pins exactly that
# scenario, which is what makes the manual rerun (and any future workflow_run
# trigger) sufficient to unblock the PR.


def test_inflight_required_check_settles_to_pass_on_reroll():
    """A required check pending on rollup 1 settles green on rollup 2 -> PASS.

    Mirrors the #10435 scenario: `Require Grain tag` (a required, non-advisory
    guard) was IN_PROGRESS when the first PR-gate run aggregated, so the run
    either timed out on it or (more commonly, since the tag was genuinely
    missing) saw it fail. After the tag is edited into the body, the guard
    re-runs and completes `success`. A `gh run rerun` of PR gate re-aggregates
    the CURRENT check set: the same guard name now reports conclusion=success,
    and classify must route it to `ok`, yielding verdict PASS -- no commit push
    intervening.
    """
    name = "Require Grain tag (block on absent, ..."
    inflight = run(name, conclusion=None, status="in_progress", rid=10)
    settled_green = run(name, conclusion="success", status="completed", rid=11)

    # Rollup 1: guard still in flight -> pending -> verdict timed out (FAIL).
    pending1, bad1, ok1, _adv = pr_gate.classify([inflight], pr_gate.DEFAULT_SELF_NAME)
    assert pending1 == [name + " [in_progress/none]"] and not bad1 and not ok1
    code1, _msg1 = pr_gate.verdict(pending1, bad1, settled=False)
    assert code1 == 1

    # Rollup 2 (rerun, no new commit): same guard now completed+success -> ok.
    pending2, bad2, ok2, _adv = pr_gate.classify([settled_green], pr_gate.DEFAULT_SELF_NAME)
    assert not pending2 and not bad2 and ok2 == [name]
    code2, _msg2 = pr_gate.verdict(pending2, bad2, settled=True)
    assert code2 == 0


# --- workflow_run re-aggregation: post the verdict onto the PR head (#10433) -
#
# item-1 of #10433: the workflow_run trigger re-runs the verdict but its auto
# check-run lands on the default-branch commit (GITHUB_SHA), invisible to the
# PR head's mergeState. The fix is to POST a fresh check-run onto the PR head
# SHA. These tests pin (a) the payload shape, (b) that --post-check-run fires
# on every verdict path, and (c) that a POST failure never flips the exit code.


def test_post_check_run_payload_on_pass():
    """A success verdict POSTs conclusion=success onto the head SHA."""
    captured = {}

    def fake_poster(path, fields):
        captured["path"] = path
        captured["fields"] = fields
        return {"id": 42}

    out = pr_gate.post_check_run(
        "o/r", "abc1234", "PR gate", 0, "PASS -- 3 checks green", poster=fake_poster
    )
    assert out == {"id": 42}
    assert captured["path"] == "repos/o/r/check-runs"
    f = captured["fields"]
    assert f["name"] == "PR gate"
    assert f["head_sha"] == "abc1234"
    assert f["status"] == "completed"
    assert f["conclusion"] == "success"
    assert f["output[title]"].startswith("PR gate: PASS")
    assert f["output[summary]"] == "PASS -- 3 checks green"


def test_post_check_run_payload_on_fail():
    """A failure verdict POSTs conclusion=failure, not silently success."""
    captured = {}

    def fake_poster(_path, fields):
        captured["fields"] = fields
        return {}

    pr_gate.post_check_run("o/r", "abc1234", "PR gate", 1, "FAIL -- Lean CI", poster=fake_poster)
    assert captured["fields"]["conclusion"] == "failure"


def test_post_check_run_warns_on_foreign_suite(capsys):
    """#21505 : une `details_url` qui ne pointe PAS vers `/actions/runs/`
    signifie une suite ETRANGERE (run non relancable, classe #18985) :
    `post_check_run` emet un avertissement qui NOMME la suite (`check_suite.id`)."""
    def foreign_poster(_path, _fields):
        return {
            "id": 111294508181,
            "name": "PR gate",
            "details_url": "https://github.com/o/r/runs/37144908600",
            "check_suite": {"id": 100614928346},
        }

    pr_gate.post_check_run("o/r", "abc1234", "PR gate", 1, "FAIL",
                           poster=foreign_poster)
    out = capsys.readouterr().out
    assert "suite ETRANGERE" in out
    assert "100614928346" in out


def test_post_check_run_no_warning_in_actions_suite(capsys):
    """#21505 controle : une `details_url` NORMALE (porte `/actions/runs/`)
    ne declenche AUCUN avertissement -- la suite d'origine est relancable."""
    def actions_poster(_path, _fields):
        return {
            "id": 42,
            "name": "PR gate",
            "details_url": "https://github.com/o/r/actions/runs/999/job/1",
            "check_suite": {"id": 555},
        }

    pr_gate.post_check_run("o/r", "abc1234", "PR gate", 0, "PASS",
                           poster=actions_poster)
    out = capsys.readouterr().out
    assert "suite ETRANGERE" not in out


def test_main_posts_on_pass_when_flag_set(monkeypatch):
    """--post-check-run POSTs the success verdict onto the head SHA."""
    monkeypatch.setattr(
        pr_gate,
        "wait_and_decide",
        lambda *_a, **_kw: (0, "PASS -- no failing checks"),
    )
    posted = {}
    monkeypatch.setattr(pr_gate, "_gh_api_post", lambda path, fields: posted.update({"path": path, "fields": fields}) or {})
    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--post-check-run"]
    )
    assert code == 0
    assert posted["fields"]["head_sha"] == "deadbeef"
    assert posted["fields"]["conclusion"] == "success"


def test_main_posts_on_fail_when_flag_set(monkeypatch):
    """--post-check-run POSTs the failure verdict too (not a silent skip)."""
    monkeypatch.setattr(
        pr_gate,
        "wait_and_decide",
        lambda *_a, **_kw: (1, "FAIL -- failing checks: Lean CI"),
    )
    posted = {}
    monkeypatch.setattr(pr_gate, "_gh_api_post", lambda path, fields: posted.update({"conclusion": fields["conclusion"]}) or {})
    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--post-check-run"]
    )
    assert code == 1
    assert posted["conclusion"] == "failure"


def test_main_posts_success_on_fork_with_flag(monkeypatch):
    """Fork + --post-check-run surfaces success on the head SHA (#10072).

    The workflow_run job runs on the default branch and cannot read the fork
    flag from the pull_request payload; it still POSTs, and the fork path must
    POST success (matching the --is-fork short-circuit), not a stale FAIL.
    """
    monkeypatch.setattr(
        pr_gate,
        "wait_and_decide",
        lambda *_a, **_kw: (_ for _ in ()).throw(AssertionError("fork must not poll")),
    )
    posted = {}
    monkeypatch.setattr(
        pr_gate,
        "_gh_api_post",
        lambda path, fields: posted.update(fields) or {},
    )
    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--is-fork", "--post-check-run"]
    )
    assert code == 0
    assert posted["conclusion"] == "success"
    assert "OUT OF SCOPE" in posted["output[summary]"]
    assert "CI not measured" in posted["output[summary]"]


def test_post_failure_is_non_fatal(monkeypatch, capsys):
    """A failed POST leaves the stale check (status quo), never flips the code."""
    monkeypatch.setattr(
        pr_gate,
        "wait_and_decide",
        lambda *_a, **_kw: (0, "PASS -- no failing checks"),
    )

    def failing_poster(_path, _fields):
        raise pr_gate.GateError("403 forbidden")

    monkeypatch.setattr(pr_gate, "_gh_api_post", failing_poster)
    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--post-check-run"]
    )
    # The verdict is still PASS (exit 0); only the POST failed.
    assert code == 0
    err = capsys.readouterr().err
    assert "check-run POST failed" in err
    assert "stale check stays" in err


# --- fetch_checks pagination (#11416 annexe) ---------------------------------


def _fake_paginated_api(responses):
    """Return a _gh_api stand-in yielding canned pages in order."""
    calls = {"n": 0}

    def fake(path):
        # Only check-runs paths paginate here; the statuses call returns empty.
        if "/check-runs" not in path:
            return {"statuses": []}
        idx = calls["n"]
        calls["n"] += 1
        return responses[min(idx, len(responses) - 1)]

    return fake


def test_fetch_checks_paginates_beyond_100(monkeypatch):
    """Runs past the per_page=100 cap must not be judged on a subset."""
    page1 = {"total_count": 150, "check_runs": [run(f"c{i}", "success", rid=i) for i in range(100)]}
    page2 = {"total_count": 150, "check_runs": [run(f"c{i}", "success", rid=i) for i in range(100, 150)]}
    monkeypatch.setattr(pr_gate, "_gh_api", _fake_paginated_api([page1, page2]))

    checks = pr_gate.fetch_checks("o/r", "deadbeef")
    assert len(checks) == 150
    assert {c["name"] for c in checks} == {f"c{i}" for i in range(150)}


def test_fetch_checks_stops_on_empty_page(monkeypatch):
    """An empty page terminates the loop even if total_count is missing."""
    page1 = {"check_runs": [run("a", "success")]}  # no total_count key
    monkeypatch.setattr(pr_gate, "_gh_api", _fake_paginated_api([page1, {"check_runs": []}]))

    checks = pr_gate.fetch_checks("o/r", "deadbeef")
    assert len(checks) == 1
    assert checks[0]["name"] == "a"


# --- _gh_api conditional reads (#25510 T-I) ----------------------------------
#
# These exercise the REAL `_gh_api` (mocking only `subprocess.run`, the one
# lower seam) so the two invariants the mission pins are covered: a 304
# re-uses the last readable body, and an unreadable read is a failure -- never
# a silent reuse of a stale body.


def _gh_process(returncode: int, stdout: str, stderr: str = ""):
    """A `subprocess.run` stand-in: a canned `gh api -i` payload."""
    return types.SimpleNamespace(
        returncode=returncode, stdout=stdout, stderr=stderr
    )


def test_gh_api_304_reuses_last_readable_body(monkeypatch):
    """A 304 returns the last body we read for that path (0-quota re-read)."""
    import json as _json
    path = "repos/o/r/commits/deadbeef/check-runs?per_page=100&page=1"
    body = {"total_count": 1, "check_runs": [{"id": 1}]}
    etag = '"w/1"'
    ok = f'HTTP/2.0 200 OK\nEtag: {etag}\n\n{_json.dumps(body)}\n'
    # A 304 comes back from `gh api` as exit 1 (measured) with `gh: HTTP 304`
    # on stderr -- the mock mirrors the real rc, it does not assume 0.
    not_modified = f'HTTP/2.0 304 Not Modified\nEtag: {etag}\n'

    def fake_run(cmd, **_kw):
        # First call has no If-None-Match (200); the second sends the stored
        # etag back and is answered 304 (rc 1, as `gh api` really does).
        if f"If-None-Match: {etag}" in cmd:
            return _gh_process(1, not_modified, "gh: HTTP 304")
        return _gh_process(0, ok)

    monkeypatch.setattr(pr_gate.subprocess, "run", fake_run)
    pr_gate._GITHUB_READ_CACHE.clear()
    pr_gate._GH_API_304 = 0

    first = pr_gate._gh_api(path)
    second = pr_gate._gh_api(path)
    assert first == body
    assert second == body  # 304 -> re-uses the last readable body
    assert pr_gate._GH_API_304 == 1


def test_gh_api_endpoint_tally_counts_no_free_read(monkeypatch):
    """#30383 (revue du 05/12, R4) : la ligne s'appelle « api-quota by
    endpoint ». Une lecture servie par un 304 ne coute AUCUN quota ; elle ne
    doit pas peser dans le releve par famille -- sinon un lecteur cherche le
    poste qui brule le quota dans une famille dont tous les appels etaient
    gratuits."""
    import json as _json
    path = "repos/o/r/actions/runs/55/jobs?per_page=100&page=1"
    etag = '"w/2"'
    ok = f'HTTP/2.0 200 OK\nEtag: {etag}\n\n{_json.dumps({"total_count": 0, "jobs": []})}\n'
    not_modified = f'HTTP/2.0 304 Not Modified\nEtag: {etag}\n'

    def fake_run(cmd, **_kw):
        if f"If-None-Match: {etag}" in cmd:
            return _gh_process(1, not_modified, "gh: HTTP 304")
        return _gh_process(0, ok)

    monkeypatch.setattr(pr_gate.subprocess, "run", fake_run)
    pr_gate._GITHUB_READ_CACHE.clear()
    pr_gate._GH_API_304 = 0
    monkeypatch.setattr(pr_gate, "_GH_API_CALLS_BY_ENDPOINT", {})

    pr_gate._gh_api(path)  # 200 : une lecture qui peut consommer du quota
    pr_gate._gh_api(path)  # 304 : gratuite
    pr_gate._gh_api(path)  # 304 : gratuite

    assert pr_gate._GH_API_304 == 2
    assert pr_gate._GH_API_CALLS_BY_ENDPOINT == {"actions/runs/jobs": 1}


def test_gh_api_endpoint_tally_counts_a_failed_read(monkeypatch):
    """Contrepartie : une lecture en echec a bien consomme un appel (un 403
    de quota est exactement ce cas) -- elle reste comptee, sinon le releve
    masquerait le poste qu'il sert a montrer."""
    forbidden = (
        'HTTP/2.0 403 Forbidden\n\n'
        '{"message": "API rate limit exceeded for installation"}'
    )
    monkeypatch.setattr(
        pr_gate.subprocess, "run",
        lambda *_a, **_k: _gh_process(1, forbidden, "gh: rate limit"),
    )
    pr_gate._GITHUB_READ_CACHE.clear()
    monkeypatch.setattr(pr_gate, "_GH_API_CALLS_BY_ENDPOINT", {})

    with pytest.raises(pr_gate.GateError):
        pr_gate._gh_api("repos/o/r/actions/jobs/999")

    assert pr_gate._GH_API_CALLS_BY_ENDPOINT == {"actions/jobs (one per id)": 1}


def test_gh_api_unreadable_read_is_a_failure_not_a_reuse(monkeypatch):
    """A non-zero exit raises, even when a readable body is cached."""
    import json as _json
    path = "repos/o/r/commits/deadbeef/status"
    ok = f'HTTP/2.0 200 OK\nEtag: "e1"\n\n{_json.dumps({"statuses": []})}\n'

    def ok_run(cmd, **_kw):
        return _gh_process(0, ok)

    monkeypatch.setattr(pr_gate.subprocess, "run", ok_run)
    pr_gate._GITHUB_READ_CACHE.clear()
    pr_gate._gh_api(path)
    assert path in pr_gate._GITHUB_READ_CACHE  # a readable body is cached

    def fail_run(cmd, **_kw):
        return _gh_process(1, "", "API rate limit exceeded for installation")

    monkeypatch.setattr(pr_gate.subprocess, "run", fail_run)
    with pytest.raises(pr_gate.GateError):
        pr_gate._gh_api(path)


def test_gh_api_200_non_json_is_a_failure(monkeypatch):
    """A 200 whose body is not JSON is an unreadable read -> GateError."""

    def bad_run(cmd, **_kw):
        return _gh_process(
            0, 'HTTP/2.0 200 OK\nEtag: "e1"\n\n<html>not json</html>'
        )

    monkeypatch.setattr(pr_gate.subprocess, "run", bad_run)
    pr_gate._GITHUB_READ_CACHE.clear()
    with pytest.raises(pr_gate.GateError):
        pr_gate._gh_api(
            "repos/o/r/commits/deadbeef/check-runs?per_page=100&page=1"
        )


def test_gh_api_502_with_cached_body_is_a_failure(monkeypatch):
    """A non-304 non-zero exit stays a GateError even with a body cached.

    The 304 must be resolved from the header status BEFORE the returncode is
    judged: a 502 (or rate-limit) carrying a cached body is a failure, not a
    silent reuse. Negative control for the 304-is-success path.
    """
    import json as _json
    path = "repos/o/r/commits/deadbeef/check-runs?per_page=100&page=1"
    ok = f'HTTP/2.0 200 OK\nEtag: "e1"\n\n{_json.dumps({"total_count": 1})}\n'

    def ok_run(cmd, **_kw):
        return _gh_process(0, ok)

    monkeypatch.setattr(pr_gate.subprocess, "run", ok_run)
    pr_gate._GITHUB_READ_CACHE.clear()
    pr_gate._gh_api(path)
    assert path in pr_gate._GITHUB_READ_CACHE  # a readable body is cached

    def bad_gateway_run(cmd, **_kw):
        # rc 1 with a 502 status (not a 304) -- must NOT be treated as a reuse.
        return _gh_process(1, "HTTP/2.0 502 Bad Gateway\n", "gh: HTTP 502")

    monkeypatch.setattr(pr_gate.subprocess, "run", bad_gateway_run)
    with pytest.raises(pr_gate.GateError):
        pr_gate._gh_api(path)


# --- plancher de merge (--dwell-min, mandat user 2026-09-07) ------------------
#
# Le plancher lui-meme est teste dans test_merge_dwell.py (logique pure +
# lecture d'API). Ce qui suit epingle son CABLAGE dans le gate, c'est-a-dire
# les quatre facons dont il pourrait mal se brancher :
#
#   1. gater une PR etudiante de fork -- la politique bienveillante de
#      student-pr-reviews.md l'interdit, et aujourd'hui c'est l'ORDRE des
#      lignes qui l'empeche (le `return 0` du fork precede le bloc dwell).
#      Un invariant qui ne tient que par un ordre de lignes se casse au
#      premier refactor sans que rien ne rougisse ;
#   2. masquer un rouge de CI derriere un rouge de plancher ;
#   3. exploser sur `--pr ""` (un `workflow_dispatch` rend la chaine vide) ;
#   4. rendre vert quand l'etat du plancher est ILLISIBLE.


def _no_dwell_module(monkeypatch):
    monkeypatch.setattr(pr_gate, "_merge_dwell", None, raising=False)


class _FakeDwell:
    """Double de `scripts/ci/merge_dwell` : compte ses appels et rend un verdict."""

    DwellError = RuntimeError

    def __init__(self, verdict=(True, "dwell ecoule"), raises=None):
        self.verdict = verdict
        self.raises = raises
        self.calls = []

    def check(self, repo, sha, pr, dwell_min):
        self.calls.append((repo, sha, pr, dwell_min))
        if self.raises is not None:
            raise self.raises
        return self.verdict

    @staticmethod
    def parse_pending_message(message):
        """L'INVERSE du message, delegates au vrai module.

        Le double stands in for `scripts/ci/merge_dwell.py` : il doit donc
        repondre comme lui sur la surface que l'organe relit pour l'heure
        de levee (#35729). Le parseur est pur et sans reseau : le prendre
        tel quel ne rend pas le double moins double, il le rend fidele.
        """
        from merge_dwell_decision import parse_pending_message

        return parse_pending_message(message)


def test_fork_pr_is_never_held_by_the_dwell_floor(monkeypatch):
    """Une PR de fork sort avant le plancher, meme avec --dwell-min actif."""
    fake = _FakeDwell(verdict=(False, "tete du ..., reste 119 min"))
    monkeypatch.setattr(pr_gate, "_merge_dwell", fake, raising=False)
    monkeypatch.setattr(
        pr_gate, "wait_and_decide", lambda *_a, **_kw: (0, "PASS")
    )

    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--is-fork",
         "--pr", "42", "--dwell-min", "120"]
    )
    assert code == 0
    assert fake.calls == [], "le plancher ne doit pas etre consulte sur un fork"

    # Controle positif : le MEME plancher, la MEME PR jeune, sans --is-fork,
    # rend bien 1. Sans cette moitie, le test ci-dessus serait aussi vert si
    # le plancher etait globalement inerte.
    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef",
         "--pr", "42", "--dwell-min", "120"]
    )
    assert code == 1
    assert fake.calls == [("o/r", "deadbeef", 42, 120.0)]


def test_dwell_does_not_run_when_ci_is_red(monkeypatch):
    """Un rouge de CI garde son message : le plancher ne le recouvre pas.

    Deux axes partagent un seul rouge (sante CI, age de la tete) ; c'est le
    compromis assume de loger le plancher dans le gate. Le minimum est que le
    message dise LEQUEL des deux a parle -- sinon une lane repare un plancher
    la ou sa CI est cassee.
    """
    fake = _FakeDwell(verdict=(False, "reste 119 min"))
    monkeypatch.setattr(pr_gate, "_merge_dwell", fake, raising=False)
    monkeypatch.setattr(
        pr_gate,
        "wait_and_decide",
        lambda *_a, **_kw: (1, "FAIL -- failing checks: Lean CI"),
    )

    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef",
         "--pr", "42", "--dwell-min", "120", "--no-self-cancel"]
    )
    assert code == 1
    assert fake.calls == [], "plancher consulte alors que la CI est rouge"


def test_dwell_red_is_prefixed_so_the_cause_is_readable(capsys, monkeypatch):
    fake = _FakeDwell(verdict=(False, (
        "tete du 2026-09-07T11:55:00Z, 5 min -- plancher 120 min, reste "
        "115 min ; ecoule a 2026-09-07T13:55:00Z."
    )))
    monkeypatch.setattr(pr_gate, "_merge_dwell", fake, raising=False)
    monkeypatch.setattr(pr_gate, "wait_and_decide", lambda *_a, **_kw: (0, "PASS"))

    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--pr", "7", "--dwell-min", "120"]
    )
    assert code == 1
    captured = capsys.readouterr()
    # #35729 : le rouge d'un plancher est une ATTENTE, pas une panne. Elle
    # est nommee EN PREMIER, avec l'heure de levee.
    assert "DWELL -- EN ATTENTE jusqu'a 2026-09-07T13:55:00Z" in captured.out
    assert "rien a corriger" in captured.out
    # la cause du plancher reste dans le message
    assert "tete du 2026-09-07T11:55:00Z" in captured.out
    # #15472 : le check-run derive du job ne montre que « exit code 1 » sans
    # annotation — la RAISON du rouge doit etre portee par une annotation mot
    # pour mot (c'est la surface que lisent humains et balayages). Elle est un
    # AVERTISSEMENT : une attente n'est pas une panne (#35729).
    assert "::warning::[pr-gate] DWELL -- EN ATTENTE jusqu'a 2026-09-07T13:55:00Z" in captured.err
    assert "tete du 2026-09-07T11:55:00Z" in captured.err
    assert "::error::[pr-gate] DWELL" not in captured.err


def test_red_ci_verdict_carries_annotation(capsys, monkeypatch):
    """Un rouge de CI porte aussi l'annotation -- pas seulement le plancher."""
    monkeypatch.setattr(
        pr_gate, "wait_and_decide",
        lambda *_a, **_kw: (1, "FAIL -- failing checks: Lean CI"),
    )

    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--no-self-cancel"]
    )
    assert code == 1
    err = capsys.readouterr().err
    assert "::error::[pr-gate] FAIL -- failing checks: Lean CI" in err


def test_empty_pr_argument_means_no_pr(monkeypatch):
    """`--pr ""` (workflow_dispatch) ne doit pas faire exploser argparse.

    `${{ github.event.pull_request.number }}` rend la chaine vide hors
    contexte de PR. Un `type=int` y leverait SystemExit et rendrait le gate
    rouge pour une raison etrangere a la PR.
    """
    fake = _FakeDwell()
    monkeypatch.setattr(pr_gate, "_merge_dwell", fake, raising=False)
    monkeypatch.setattr(pr_gate, "wait_and_decide", lambda *_a, **_kw: (0, "PASS"))

    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--pr", "", "--dwell-min", "120"]
    )
    assert code == 0
    assert fake.calls == [("o/r", "deadbeef", None, 120.0)]


def test_unreadable_dwell_state_fails_closed(monkeypatch):
    """Rule 1 du gate : un etat illisible refuse, il ne passe pas."""
    fake = _FakeDwell(raises=RuntimeError("gh api a echoue (exit 1)"))
    fake.DwellError = RuntimeError
    monkeypatch.setattr(pr_gate, "_merge_dwell", fake, raising=False)
    monkeypatch.setattr(pr_gate, "wait_and_decide", lambda *_a, **_kw: (0, "PASS"))

    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--pr", "7", "--dwell-min", "120"]
    )
    assert code == 1


def test_missing_dwell_module_says_so_instead_of_passing_silently(capsys, monkeypatch):
    """Module absent = defaut de deploiement, dit a voix haute, pas un vert muet.

    L'import de `merge_dwell` est defensif a dessein : `pr_gate.py` est le seul
    check requis de `main`, et une ImportError y bloquerait 100 % des PRs. Le
    prix de ce choix est qu'un deploiement incomplet n'applique plus le
    plancher -- ce test garantit que le log le DIT, pour qu'un vert ne se lise
    jamais comme un plancher tenu.
    """
    _no_dwell_module(monkeypatch)
    monkeypatch.setattr(pr_gate, "wait_and_decide", lambda *_a, **_kw: (0, "PASS"))

    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--pr", "7", "--dwell-min", "120"]
    )
    assert code == 0
    assert "plancher NON applique" in capsys.readouterr().out


def test_dwell_disabled_by_default(monkeypatch):
    """Sans --dwell-min, aucun plancher : le defaut reste le gate d'avant."""
    fake = _FakeDwell(verdict=(False, "reste 119 min"))
    monkeypatch.setattr(pr_gate, "_merge_dwell", fake, raising=False)
    monkeypatch.setattr(pr_gate, "wait_and_decide", lambda *_a, **_kw: (0, "PASS"))

    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef", "--pr", "7"])
    assert code == 0
    assert fake.calls == []


# --- #15693 -- publish the verdict motif (three states + step summary) --------
#
# Measured 2026-09-12 on 5/5 red PRs: the required check reported FAILURE
# with `output.summary: null` while the cause lived only in the job log --
# every red gate became an investigation (#15548 burned cycles on an infra
# famine while the real blocker was already repaired 18 min earlier).
#
# The issue's stated remedy -- "$GITHUB_STEP_SUMMARY feeds the AUTO
# check-run's output.summary" -- is FALSE, and the tests below pin what was
# measured instead: the step summary renders on the run page but the
# check-run summary stays null (1098 `github-actions` check-runs over 40
# main commits, all null; this file's own red gate renders the summary while
# its `output.summary` returns null). The check-run surface is therefore
# PATCHed in place -- the only write that reaches a required leg, since a
# POSTed twin lands in a foreign suite and GitHub ANDs the two (#11519).
#
# The FAIL message splits into states with OPPOSITE repairs: real reds vs
# checks that never concluded. The fail-closed rules stay untouched.


def test_bad_entries_carry_their_conclusion():
    """The conclusion travels with the name -- `verdict` must be able to
    tell a cancelled check (nothing measured, rerun) from a failed one
    (code work) without re-reading the check set."""
    checks = [run("ICT tests/ (55)", "cancelled", rid=1),
              run("Lean CI", "failure", rid=2)]
    _pending, bad, _ok, _adv = pr_gate.classify(checks, "PR gate")
    assert bad == ["ICT tests/ (55) (cancelled)", "Lean CI (failure)"]


def test_unconcluded_check_is_not_called_failing():
    """#15693 refinement state 2: `failing checks: X` on a cancelled X
    asserts something false about the code (#15548 -- the runner famine ate
    the verdict, the lane investigated its own code). The gate still FAILS
    (rule 1/3, fail-closed untouched); only the repair gesture changes."""
    code, msg = decide([run("ICT tests/ (55)", "cancelled")])
    assert code == 1, "rule 1: unconcluded still blocks"
    assert "failing checks" not in msg, msg
    assert "never concluded" in msg
    assert "rerun" in msg
    assert "ICT tests/ (55) (cancelled)" in msg


def test_real_failure_keeps_the_historical_failing_checks_phrase():
    """State 3: a genuine red keeps the exact `failing checks: ` phrase the
    log annotation has carried since #15472 (greppable surface)."""
    code, msg = decide([run("Lean CI", "failure")])
    assert code == 1
    assert msg == "FAIL -- failing checks: Lean CI (failure)"


def test_mixed_bad_renders_both_clauses():
    """A red and a cancelled check in one verdict: each lands under its own
    clause with its own repair."""
    checks = [run("Lean CI", "failure", rid=1),
              run("ICT tests/ (55)", "cancelled", rid=2)]
    code, msg = decide(checks)
    assert code == 1
    assert "failing checks: Lean CI (failure)" in msg
    assert "checks that never concluded" in msg
    assert "ICT tests/ (55) (cancelled)" in msg
    # order: the real red comes first (it is the one with code work).
    assert msg.index("failing checks") < msg.index("never concluded")


def test_step_summary_written_from_the_emission_tail(tmp_path, monkeypatch):
    """Acceptance 1: the summary carries the exact verdict string -- the
    same text as the log, not a paraphrase."""
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    monkeypatch.setattr(
        pr_gate, "wait_and_decide",
        lambda *_a, **_k: (1, "FAIL -- failing checks: Lean CI (failure)"),
    )
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"])
    assert code == 1
    text = summary.read_text(encoding="utf-8")
    assert "## PR gate: FAIL" in text
    assert "FAIL -- failing checks: Lean CI (failure)" in text


def test_step_summary_is_a_noop_without_the_env(tmp_path, monkeypatch):
    """Local runs have no GITHUB_STEP_SUMMARY: publication degrades to a
    no-op, never a crash, and the verdict stays in the exit code."""
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    monkeypatch.setattr(
        pr_gate, "wait_and_decide",
        lambda *_a, **_k: (1, "FAIL -- failing checks: Lean CI (failure)"),
    )
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"])
    assert code == 1
    assert not (tmp_path / "summary.md").exists()


def test_step_summary_carries_the_advisory_section(tmp_path, monkeypatch):
    """Acceptance 3: advisory checks are listed as NOT blocking. #15548's
    cost: a cancelled advisory (ICT) read as the blocker while the real
    red went unread. The advisory list must reach the summary through the
    real wait_and_decide, not a paraphrase."""
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    checks = [
        run("Always-on guards", "failure", rid=1),
        run("CJK residue advisory (label, non-blocking)", "cancelled", rid=2),
    ]

    # `fetch` is a default argument of wait_and_decide (bound at def time),
    # so a module-attribute monkeypatch would not reach it -- wrap and inject.
    real_wait = pr_gate.wait_and_decide

    def wait_with_fixed_fetch(*a, **kw):
        kw["fetch"] = lambda *_f: checks
        return real_wait(*a, **kw)

    monkeypatch.setattr(pr_gate, "wait_and_decide", wait_with_fixed_fetch)
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"])
    assert code == 1
    text = summary.read_text(encoding="utf-8")
    assert "FAIL -- failing checks: Always-on guards (failure)" in text
    assert "Advisory (not blocking):" in text
    assert "CJK residue advisory (label, non-blocking) (cancelled)" in text


def test_wait_and_decide_fills_detail_with_the_last_advisory():
    """The detail dict carries the LAST classification's advisory list (the
    deadline re-read overwrites an earlier poll's), keeping the 2-tuple
    return intact for every existing caller."""
    checks = [
        run("Always-on guards", "failure", rid=1),
        run("CJK residue advisory (label, non-blocking)", "failure", rid=2),
    ]
    detail: dict = {}
    code, _msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=1, poll_sec=0, settle_polls=2,
        sleep=lambda _s: None, fetch=lambda _r, _s: checks, now=lambda: 0.0,
        detail=detail,
    )
    assert code == 1
    assert detail["advisory"] == [
        "CJK residue advisory (label, non-blocking) (failure)"
    ]


def test_step_summary_dwell_guides_against_repush(tmp_path, monkeypatch):
    """Acceptance 2: a DWELL red is a mechanical floor. The summary carries
    the head timestamp AND the lift time, plus the do-not-repush guidance --
    a reaction push resets the 120-min floor from the new head (the defect
    multiplied the wait instead of measuring it)."""
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    dwell_msg = (
        "tete du 2026-09-07T11:55:00Z, 5 min -- plancher 120 min, reste "
        "115 min ; ecoule a 2026-09-07T13:55:00Z. "
        "Le balayage horaire re-agrege cette jambe."
    )
    fake = _FakeDwell(verdict=(False, dwell_msg))
    monkeypatch.setattr(pr_gate, "_merge_dwell", fake, raising=False)
    monkeypatch.setattr(pr_gate, "wait_and_decide", lambda *_a, **_k: (0, "PASS"))

    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--pr", "7", "--dwell-min", "120"]
    )
    assert code == 1
    text = summary.read_text(encoding="utf-8")
    # #35729 : l'ATTENTE et son heure de levee en tete du resume.
    assert "DWELL -- EN ATTENTE jusqu'a 2026-09-07T13:55:00Z" in text
    assert "2026-09-07T13:55:00Z" in text, "the LIFT time, not just minutes"
    assert "Ne pas re-pusher" in text


def test_verdict_body_dwell_ne_prescrit_pas_l_attente():
    """#15726 : la consigne DWELL publiee ne doit pas fabriquer de l'attente.

    Cette assertion porte sur des ABSENCES, et c'est voulu -- la regression
    qu'elle attrape n'est pas un calcul faux mais une PHRASE. Le verdict
    etait juste (`False`) tandis que le corps publie disait « le balayage
    horaire leve seul » : faux sur la cadence (mesuree 2 h 33 - 5 h 18 entre
    tirs, #15197) et, surtout, une instruction d'attente machine-emise sur
    chaque gate rouge. Depuis #15693 ce corps est aussi le `summary` du
    check-run : il est lu dans l'UI par chaque lane, pas seulement en log.
    """
    body = pr_gate.verdict_body("DWELL -- tete du 2026-09-07T11:55:00Z")
    assert "balayage horaire" not in body
    assert "leve seul" not in body
    # Ce que le retrait laisse ouvert, et rien de plus : que fait la lane.
    assert "enchainer un autre grain" in body
    assert "rerun" in body
    # La garde anti-re-push de #15693 survit au retrait.
    assert "Ne pas re-pusher" in body
    # Controle negatif : hors DWELL, aucune de ces consignes n'est ajoutee.
    assert "enchainer un autre grain" not in pr_gate.verdict_body("FAIL -- x")


def test_step_summary_fork_short_circuit(tmp_path, monkeypatch):
    """The fork PASS publishes too (#10072) -- a student PR's check-run
    should not be the only one whose summary stays null."""
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    monkeypatch.setattr(
        pr_gate, "wait_and_decide",
        lambda *_a, **_k: (_ for _ in ()).throw(AssertionError("fork must not poll")),
    )
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef", "--is-fork"])
    assert code == 0
    text = summary.read_text(encoding="utf-8")
    assert "## PR gate: PASS" in text
    assert "OUT OF SCOPE" in text
    assert "CI not measured" in text
    # #30481 (C1): le message nomme ce que la porte n'a pas execute.
    assert "skipped-workflow count unreadable" in text


def test_step_summary_and_posted_check_run_coexist(tmp_path, monkeypatch):
    """Acceptance 5: on the sweep path (--post-check-run) the explicit
    Checks-API POST keeps its own output fields verbatim AND the step
    summary is written -- the two publication surfaces do not replace each
    other."""
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    monkeypatch.setattr(
        pr_gate, "wait_and_decide",
        lambda *_a, **_k: (1, "FAIL -- failing checks: Lean CI (failure)"),
    )
    posted = {}
    monkeypatch.setattr(
        pr_gate, "_gh_api_post",
        lambda path, fields: posted.update({"fields": fields}) or {},
    )
    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--post-check-run"]
    )
    assert code == 1
    assert posted["fields"]["output[summary]"] == (
        "FAIL -- failing checks: Lean CI (failure)"
    )
    assert "FAIL -- failing checks: Lean CI (failure)" in summary.read_text(
        encoding="utf-8"
    )


# --- #15693 -- the check-run surface: PATCH our own check-run ----------------
#
# Why these tests exist at all: the step summary above does NOT reach the
# check-run, so without the PATCH the required leg still reports "Process
# completed with exit code 1" with a null summary. The PATCH is the only
# write that reaches it, and it is a fragile call (App-only auth, a job-id
# lookup, a fork token that cannot write) -- so each failure mode is pinned
# as a degradation that leaves the verdict alone.


def _jobs_two_attempts(name=None):
    name = name or pr_gate.DEFAULT_SELF_NAME
    return {"jobs": [
        {"id": 1111, "name": name, "run_attempt": "1"},
        {"id": 4242, "name": name, "run_attempt": "2"},
    ]}


def test_own_job_id_picks_the_current_attempt():
    """A re-run leaves the superseded attempt in the same listing. Matching
    it would publish the verdict into a check-run nothing reads again."""
    got = pr_gate.own_job_id("o/r", "99", pr_gate.DEFAULT_SELF_NAME, "2",
                             fetch=lambda _p: _jobs_two_attempts())
    assert got == 4242


def test_own_job_id_is_none_when_the_name_is_absent():
    assert pr_gate.own_job_id(
        "o/r", "99", pr_gate.DEFAULT_SELF_NAME, "2",
        fetch=lambda _p: _jobs_two_attempts(name="un autre job"),
    ) is None


def test_own_job_id_paginates_past_the_first_hundred_jobs():
    """#15749: the jobs listing caps at per_page=100 and own_job_id did NOT
    page through. A run carrying more than 100 jobs leaves OUR job off page
    1, the lookup degrades to None, and the verdict motif silently goes
    unpublished again -- the exact repair #15693 made, disarmed. fetch_checks
    paginates correctly in this same file; own_job_id now reuses the motif."""
    from urllib.parse import parse_qs, urlparse

    target = {"id": 777, "name": pr_gate.DEFAULT_SELF_NAME, "run_attempt": "3"}
    filler = [{"id": i, "name": f"matrix {i}", "run_attempt": "3"}
              for i in range(100)]
    fetched = []

    def paged(path):
        q = parse_qs(urlparse(path).query)
        page = int(q.get("page", ["1"])[0])
        assert q.get("per_page") == ["100"], path
        fetched.append(page)
        if page == 1:
            return {"jobs": list(filler), "total_count": 101}
        assert page == 2, f"unexpected page {page}"
        return {"jobs": [target], "total_count": 101}

    got = pr_gate.own_job_id("o/r", "99", pr_gate.DEFAULT_SELF_NAME, "3",
                             fetch=paged)
    assert got == 777
    assert fetched == [1, 2], fetched


def test_check_run_output_is_patched_with_the_verdict(monkeypatch):
    """Acceptance 1 on the surface it names: the REQUIRED check carries the
    motive, as the exact verdict string (log == summary). PATCH, not POST --
    a POSTed twin bearing this required name lands in a foreign suite and is
    ANDed with the original by GitHub (#11519)."""
    monkeypatch.setenv("GITHUB_RUN_ID", "424242")
    monkeypatch.setenv("GITHUB_RUN_ATTEMPT", "2")
    monkeypatch.setattr(pr_gate, "_gh_api", lambda _p: _jobs_two_attempts())
    seen = {}
    monkeypatch.setattr(
        pr_gate, "_gh_api_patch",
        lambda path, fields: seen.update({"path": path, "fields": fields}) or {},
    )
    ok = pr_gate.publish_check_run_output(
        "o/r", "424242", pr_gate.DEFAULT_SELF_NAME, 1,
        "FAIL -- failing checks: Lean CI (failure)",
        ["ICT tests/ (55) (cancelled)"],
        "2",
    )
    assert ok is True
    assert seen["path"] == "repos/o/r/check-runs/4242", "in place, own suite"
    assert seen["fields"]["output[summary]"] == (
        "FAIL -- failing checks: Lean CI (failure)\n"
        "\n"
        "Advisory (not blocking):\n"
        "- ICT tests/ (55) (cancelled)"
    )
    assert seen["fields"]["output[title]"].startswith(
        "PR gate: FAIL -- failing checks"
    )


def test_check_run_output_titles_a_dwell_red_as_a_floor_not_a_defect(monkeypatch):
    """#15859 acceptance 1, 2 and 4 at the decision surface.

    A DWELL red's check-run TITLE names the floor and its ABSOLUTE lift
    time. The message is built by the real merge_dwell.evaluate() (as
    main() wires it at the dwell block), not a fixture string, so the pin
    covers the whole chain: evaluate -> "DWELL -- " prefix -> first line
    -> title. The lift asserted in the title IS head + dwell minutes --
    the unit-level form of the update-branch positive control: whatever
    the last commit is (a fresh push, or the merge commit an update-branch
    creates), the title announces the floor re-armed from THAT commit.
    """
    monkeypatch.setenv("GITHUB_RUN_ID", "424242")
    monkeypatch.setenv("GITHUB_RUN_ATTEMPT", "2")
    monkeypatch.setattr(pr_gate, "_gh_api", lambda _p: _jobs_two_attempts())
    seen = {}
    monkeypatch.setattr(
        pr_gate, "_gh_api_patch",
        lambda path, fields: seen.update({"path": path, "fields": fields}) or {},
    )
    committed = datetime(2026, 9, 13, 10, 0, 0, tzinfo=timezone.utc)
    _ok, _remaining, dwell_msg = pr_gate._merge_dwell.evaluate(
        committed, committed + timedelta(minutes=45), 120.0
    )
    ok = pr_gate.publish_check_run_output(
        "o/r", "424242", pr_gate.DEFAULT_SELF_NAME, 1,
        "DWELL -- {}".format(dwell_msg),
    )
    assert ok is True
    title = seen["fields"]["output[title]"]
    assert title.startswith("PR gate: DWELL -- tete du 2026-09-13T10:00:00Z")
    assert "plancher 120 min" in title
    # L'instant que le titre annonce est le premier SWEEP_MINUTE:00:00Z (=:07)
    # strictement posterieur au plancher brut (tete + 120 min = 12:00:00Z ->
    # sweep suivant = 12:07:00Z). #16092 : c'est l'heure GARANTIE d'un
    # sweep nominal post-plancher, pas l'heure du plancher brut (qui tait
    # qu'un sweep vient de passer). Re-arme depuis le commit le plus recent
    # apres tout push ou update-branch (acceptance 4). #15726 : le titre
    # DATE l'instant garanti, il ne promet plus un balayage horaire --
    # l'ancienne formule « leve au premier balayage suivant » adossait la
    # levee a un balayage de cadence mesuree 2 h 33 - 5 h 18 (#15197) ;
    # cette cadence vit dans le summary, pas dans une promesse du titre.
    assert "ecoule a 2026-09-13T12:07:00Z" in title
    # Garantie « rien a reparer » au niveau du TITRE aussi : la troncature
    # [:255] peut l'y couper sans que rien ne l'annonce -- le test doit tomber.
    assert "Rien a corriger dans le code" in title
    assert "Plancher mecanique -- rien a reparer" in seen["fields"]["output[summary]"]


def test_check_run_output_is_reached_from_the_emission_tail(monkeypatch):
    """The wiring: main() publishes on the check-run surface when Actions
    gives it a run id -- not only when a test calls the helper."""
    monkeypatch.setenv("GITHUB_RUN_ID", "424242")
    monkeypatch.setenv("GITHUB_RUN_ATTEMPT", "2")
    monkeypatch.setattr(pr_gate, "_gh_api", lambda _p: _jobs_two_attempts())
    seen = {}
    monkeypatch.setattr(
        pr_gate, "_gh_api_patch",
        lambda path, fields: seen.update({"path": path}) or {},
    )
    monkeypatch.setattr(
        pr_gate, "wait_and_decide",
        lambda *_a, **_k: (1, "FAIL -- failing checks: Lean CI (failure)"),
    )
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"])
    assert code == 1
    assert seen["path"] == "repos/o/r/check-runs/4242"


def test_check_run_output_is_a_noop_without_a_run_id(monkeypatch):
    """Local runs (no GITHUB_RUN_ID) must not touch the network -- the same
    no-op contract the step summary has without GITHUB_STEP_SUMMARY."""
    def boom(_path):
        raise AssertionError("aucun appel reseau attendu hors Actions")

    monkeypatch.setattr(pr_gate, "_gh_api", boom)
    monkeypatch.setattr(
        pr_gate, "_gh_api_patch",
        lambda *_a, **_k: (_ for _ in ()).throw(AssertionError("pas de PATCH")),
    )
    monkeypatch.setattr(
        pr_gate, "wait_and_decide",
        lambda *_a, **_k: (1, "FAIL -- failing checks: Lean CI (failure)"),
    )
    assert pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"]) == 1


def test_check_run_output_patch_failure_never_flips_the_verdict(capsys, monkeypatch):
    """A refused PATCH (fork token is read-only, API hiccup, App auth) is a
    degraded rendering: the verdict stays FAIL and the run keeps its exit
    code. Publication must never be load-bearing on the verdict."""
    monkeypatch.setattr(pr_gate, "_gh_api", lambda _p: _jobs_two_attempts())

    def refuse(_path, _fields):
        raise pr_gate.GateError("You must authenticate via a GitHub App.")

    monkeypatch.setattr(pr_gate, "_gh_api_patch", refuse)
    ok = pr_gate.publish_check_run_output(
        "o/r", "424242", pr_gate.DEFAULT_SELF_NAME, 0, "PASS", (), "2"
    )
    assert ok is False
    assert "WARN -- check-run output not published" in capsys.readouterr().out


def test_check_run_output_unresolved_job_id_is_a_warning(capsys, monkeypatch):
    """A run whose job list is unreadable (or names a different job) must
    not raise: the caller has already computed the verdict."""
    monkeypatch.setattr(
        pr_gate, "_gh_api", lambda _p: _jobs_two_attempts(name="un autre job")
    )
    ok = pr_gate.publish_check_run_output(
        "o/r", "424242", pr_gate.DEFAULT_SELF_NAME, 1, "FAIL", (), "2"
    )
    assert ok is False
    assert "no job named" in capsys.readouterr().out


def test_no_check_run_output_flag_disables_the_patch(monkeypatch):
    """Escape hatch: a leg can keep the run-page summary and stay silent on
    the check-run surface."""
    monkeypatch.setenv("GITHUB_RUN_ID", "424242")
    monkeypatch.setattr(pr_gate, "_gh_api", lambda _p: _jobs_two_attempts())
    monkeypatch.setattr(
        pr_gate, "_gh_api_patch",
        lambda *_a, **_k: (_ for _ in ()).throw(AssertionError("pas de PATCH")),
    )
    monkeypatch.setattr(
        pr_gate, "wait_and_decide",
        lambda *_a, **_k: (1, "FAIL -- failing checks: Lean CI (failure)"),
    )
    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--no-check-run-output"]
    )
    assert code == 1


def test_post_check_run_mode_keeps_its_own_contract(monkeypatch):
    """The operator harness (`--post-check-run`) POSTs onto the PR head; its
    own auto check-run sits on the default branch and is not the PR's gate
    leg, so it must not be PATCHed."""
    monkeypatch.setenv("GITHUB_RUN_ID", "424242")
    monkeypatch.setattr(pr_gate, "_gh_api", lambda _p: _jobs_two_attempts())
    monkeypatch.setattr(
        pr_gate, "_gh_api_patch",
        lambda *_a, **_k: (_ for _ in ()).throw(AssertionError("pas de PATCH")),
    )
    monkeypatch.setattr(
        pr_gate, "wait_and_decide",
        lambda *_a, **_k: (1, "FAIL -- failing checks: Lean CI (failure)"),
    )
    monkeypatch.setattr(pr_gate, "_gh_api_post", lambda *_a, **_k: {})
    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--post-check-run"]
    )
    assert code == 1


def test_post_check_run_skipped_on_dwell_verdict(monkeypatch):
    """#21543 -- a DWELL verdict is a merge-floor timer, not a content failure.

    POSTing it as ``conclusion=failure`` lands an unliftable red on the PR
    head (foreign suite, no run behind it, GitHub ANDs same-named checks).
    The harness must skip the POST entirely when the verdict starts with
    ``DWELL``."""
    posted = []
    monkeypatch.setattr(
        pr_gate, "post_check_run",
        lambda *a, **k: posted.append((a, k)),
    )
    args = types.SimpleNamespace(
        post_check_run=True, repo="o/r", sha="deadbeef", self_name="PR gate",
    )
    pr_gate._maybe_post_check_run(args, 1, "DWELL -- plancher 120 min, reste 18 min")
    assert posted == [], "DWELL verdict must never be POSTed as a check-run"


def test_post_check_run_still_posts_on_real_failure(monkeypatch):
    """#21543 regression guard, other side: a real FAIL verdict still POSTs."""
    posted = []
    monkeypatch.setattr(
        pr_gate, "post_check_run",
        lambda *a, **k: posted.append((a, k)),
    )
    args = types.SimpleNamespace(
        post_check_run=True, repo="o/r", sha="deadbeef", self_name="PR gate",
    )
    pr_gate._maybe_post_check_run(args, 1, "FAIL -- failing checks: Lean CI")
    assert len(posted) == 1, "a real FAIL verdict must still be POSTed"


def test_post_check_run_skipped_on_platform_canary_verdict(monkeypatch):
    """#35212 -- a delivery-canary FAIL is a platform-state verdict, not a
    content failure: POSTing it writes a run-less ``PR gate`` check-run on
    the head that masks any later run-backed PASS of the same head (GitHub
    ANDs same-named checks; neither re-run nor PATCH lifts it). The harness
    must skip the POST entirely, as it does for DWELL (#21543)."""
    posted = []
    monkeypatch.setattr(
        pr_gate, "post_check_run",
        lambda *a, **k: posted.append((a, k)),
    )
    args = types.SimpleNamespace(
        post_check_run=True, repo="o/r", sha="deadbeef", self_name="PR gate",
    )
    pr_gate._maybe_post_check_run(
        args, 1,
        "FAIL -- platform did not deliver: no always-on check observed "
        "(expected one of: Always-on guards). A settled set with none of "
        "the always-on workflows means CI was never created for this PR (#9858).",
    )
    assert posted == [], "canary verdict must never be POSTed as a check-run"


def test_canary_detection_requires_the_fail_form():
    """#35212 guard, other side: only the emitter's FAIL form plus the
    ``platform did not deliver`` prefix counts -- a FAIL merely mentioning
    delivery, or a PASS carrying the phrase, is not a canary verdict."""
    assert pr_gate._is_platform_canary_message(
        "FAIL -- platform did not deliver: no always-on check observed"
    )
    assert not pr_gate._is_platform_canary_message(
        "FAIL -- failing checks: Lean CI (delivery delayed upstream)"
    )
    assert not pr_gate._is_platform_canary_message(
        "PASS -- all checks green, platform did not deliver anything extra"
    )


def test_the_two_surfaces_render_the_same_text(tmp_path, monkeypatch):
    """One builder, two surfaces: acceptance 1 asks the summary to name the
    cause "the same as the log", and the only durable way to keep that true
    is a shared body -- so a DWELL verdict's guidance lands on both."""
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    monkeypatch.setenv("GITHUB_RUN_ID", "424242")
    monkeypatch.setattr(pr_gate, "_gh_api", lambda _p: _jobs_two_attempts())
    seen = {}
    monkeypatch.setattr(
        pr_gate, "_gh_api_patch",
        lambda path, fields: seen.update(fields) or {},
    )
    dwell_msg = (
        "tete du 2026-09-07T11:55:00Z, 5 min -- plancher 120 min, reste "
        "115 min ; ecoule a 2026-09-07T13:55:00Z."
    )
    monkeypatch.setattr(
        pr_gate, "_merge_dwell", _FakeDwell(verdict=(False, dwell_msg)),
        raising=False,
    )
    monkeypatch.setattr(pr_gate, "wait_and_decide", lambda *_a, **_k: (0, "PASS"))
    code = pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--pr", "7", "--dwell-min", "120"]
    )
    assert code == 1
    body = seen["output[summary]"]
    # #35729 : l'ATTENTE et son heure de levee ouvrent le corps partage.
    assert "EN ATTENTE jusqu'a 2026-09-07T13:55:00Z" in body
    assert "2026-09-07T13:55:00Z" in body
    assert "Ne pas re-pusher" in body
    assert body in summary.read_text(encoding="utf-8"), "step summary: le meme corps"


# --- #15905 : un mur atteint n'est pas une "non-conclusion" ------------------
#
# GitHub rend un depassement de `timeout-minutes` en `conclusion: cancelled`,
# donc la conclusion seule ne distingue pas un job qui a tape son propre mur
# d'un job tue par une famine de runners. Le discriminant est le COUPLE
# (duree observee, limite declaree) -- et les deux doivent etre LUS, jamais
# supposes. Le cas fondateur : `Scripts Tests (CPU)` declare 20 min, mesure
# six fois entre 20m21s et 20m25s.
from datetime import datetime, timedelta, timezone  # noqa: E402


def _timed(name, minutes, seconds, conclusion="cancelled", rid=1):
    """Un check-run TERMINE portant ses deux horodatages.

    `run()` (le helper historique) ne pose que `started_at` : c'est ce qui rend
    toutes les assertions anterieures insensibles a ce correctif, et c'est
    aussi la raison d'etre de ce helper-ci.
    """
    start = datetime(2026, 9, 12, 14, 1, 1, tzinfo=timezone.utc)
    end = start + timedelta(minutes=minutes, seconds=seconds)
    return {
        "name": name,
        "status": "completed",
        "conclusion": conclusion,
        "started_at": start.isoformat().replace("+00:00", "Z"),
        "completed_at": end.isoformat().replace("+00:00", "Z"),
        "id": rid,
    }


def _decide_with_walls(checks, walls):
    pending, bad, _ok, _adv = pr_gate.classify(checks, pr_gate.DEFAULT_SELF_NAME)
    return pr_gate.verdict(pending, bad, settled=True, declared_timeouts=walls)


def test_declared_wall_is_read_from_the_real_workflows():
    """Le cas fondateur, lu sur le depot et non sur une fixture."""
    walls = pr_gate.derive_declared_timeouts()
    # #25968 : le mur de `Scripts Tests (CPU)` est passe de 30 a 40 min dans la
    # meme PR que l'epingle -- les runs de `main` etaient coupes au mur, et un
    # plafond releve sans son epingle rougit exactement ce test.
    # #22937 (2026-11-14) : 40 -> 44. La mesure qui le justifie est dans le
    # bloc de commentaire de `scripts-tests.yml` : la population de la
    # premiere mesure etait CENSOREE par les rejeux (26 des 40 coupes au mur
    # du segment 40 min etaient absentes du cache collecte sans `filter=all`,
    # un job coupe puis rejoue disparaissant de la population) ; sur la
    # population entiere, 38 coupes sur 582 jobs executes (6,5 %) tombent au
    # mur de 40, contre 60 sur 249 (24,1 %) sous le mur de 30. 44 est le
    # maximum coherent : l'agregateur doit rester SOUS le plafond propre de
    # Quarto (60), donc l'enfant sous 45.
    assert walls.get("Scripts Tests (CPU)") == 44
    # #16139 : le mur de `ML Pipeline Tests (CPU)` a ete atteint quatre fois a
    # 30 min, dont deux fois sur un `push main` ou `cancel-in-progress` est
    # faux (donc inannulable). Epingle en EGALITE, comme celui du dessus :
    # c'est l'egalite qui rend un changement de plafond visible et impossible a
    # glisser sous une autre PR.
    assert walls.get("ML Pipeline Tests (CPU)") == 45


def test_declared_timeouts_tolerate_an_unreadable_state(tmp_path):
    """Meme contrat de robustesse que `derive_advisory_jobs` : illisible ->
    vide, jamais une arme braquee sur toutes les PRs."""
    assert pr_gate.derive_declared_timeouts(str(tmp_path / "absent")) == {}


def test_ambiguous_limit_is_dropped_not_guessed(tmp_path):
    """Deux workflows declarent le meme nom de job avec des murs DIFFERENTS :
    le gate ne doit pas nommer une limite qu'il ne peut pas attribuer."""
    for fname, minutes in (("a.yml", 10), ("b.yml", 30)):
        (tmp_path / fname).write_text(
            f"name: {fname}\njobs:\n  j:\n    name: Same Job\n"
            f"    timeout-minutes: {minutes}\n    runs-on: ubuntu-latest\n"
            "    steps: []\n",
            encoding="utf-8",
        )
    assert "Same Job" not in pr_gate.derive_declared_timeouts(str(tmp_path))


def test_repeated_identical_limit_keeps_the_name(tmp_path):
    """Le nom se repete (`sweep`, `guard`, `ci` le font dans ce depot) : c'est
    la REPETITION qui est benigne, pas la divergence de valeur."""
    for fname in ("a.yml", "b.yml"):
        (tmp_path / fname).write_text(
            f"name: {fname}\njobs:\n  j:\n    name: Same Job\n"
            "    timeout-minutes: 15\n    runs-on: ubuntu-latest\n"
            "    steps: []\n",
            encoding="utf-8",
        )
    assert pr_gate.derive_declared_timeouts(str(tmp_path)) == {"Same Job": 15}


def test_wall_hit_is_a_timeout_not_a_non_conclusion():
    """Le fait mesure : 20m21s contre un mur declare a 20m."""
    code, msg = _decide_with_walls([_timed("Scripts Tests (CPU)", 20, 21)],
                                   {"Scripts Tests (CPU)": 20})
    assert code == 1, "fail-closed inchange : un mur atteint bloque toujours"
    assert "hit their declared timeout-minutes" in msg
    assert "20m21s" in msg, "la duree OBSERVEE est nommee"
    assert "declared timeout-minutes: 20" in msg, "la limite declaree aussi"
    assert "never concluded" not in msg, "c'est l'erreur de #15905"
    assert "this is not a code failure" not in msg


def test_matrix_leg_hits_the_declared_wall_of_its_job():
    """#29389 : une jambe de matrice (`Scripts Tests (CPU) (1)`) porte le
    plafond declare de son job (`Scripts Tests (CPU)`). Sans cette
    resolution, la jambe serait annoncee « n'a jamais conclu » -- une
    annotation fausse sur la cause de la mort du job."""
    code, msg = _decide_with_walls([_timed("Scripts Tests (CPU) (1)", 20, 21)],
                                   {"Scripts Tests (CPU)": 20})
    assert code == 1
    assert "hit their declared timeout-minutes" in msg
    assert "declared timeout-minutes: 20" in msg
    assert "never concluded" not in msg


def test_canary_counts_a_matrix_leg_as_the_declared_job():
    """#29389 : un job en matrice s'observe avec son suffixe numerique
    (`Scripts Tests (CPU) (1)`) alors que le nom DECLARE n'en porte pas.

    Le canary de livraison (regle 8) compare le nom observe au nom declare :
    sans tolerance, le job que la matrice decoupe cesserait de compter comme
    livre -- le canary resterait VERT sur une PR que la plateforme n'a pas
    livree, exactement le trou que le canary existe pour fermer.
    """
    canary = frozenset({"Scripts Tests (CPU)"})
    assert pr_gate.platform_delivered(
        [run("Scripts Tests (CPU) (1)", "success")], canary
    ) is True
    assert pr_gate.platform_delivered(
        [run("Scripts Tests (CPU) (2)", "success")], canary
    ) is True
    # Un groupe NON numerique n'est pas un suffixe de matrice : le nom garde
    # son groupe et ne doit pas matcher un job declare plus court.
    assert pr_gate.platform_delivered(
        [run("Scripts Tests (CPU)", "success")], frozenset({"Scripts Tests"})
    ) is False


def test_cancelled_under_the_wall_reports_the_duration_without_claiming_a_timeout():
    """Une annulation SOUS le mur n'est pas un timeout : le gate rapporte ce
    qu'il a lu et n'attribue aucune cause."""
    code, msg = _decide_with_walls([_timed("Scripts Tests (CPU)", 1, 2)],
                                   {"Scripts Tests (CPU)": 20})
    assert code == 1
    assert "never concluded" in msg
    assert "1m02s" in msg
    assert "hit their declared timeout-minutes" not in msg
    assert "this is not a code failure" not in msg


def test_unreadable_duration_is_not_invented():
    """La limite est connue mais la duree ne l'est pas : aucun timeout n'est
    revendique, et aucune duree n'est fabriquee dans l'annotation."""
    checks = [run("ICT tests/ (55)", "cancelled", rid=1)]
    pending, bad, _ok, _adv = pr_gate.classify(checks, pr_gate.DEFAULT_SELF_NAME)
    assert bad == ["ICT tests/ (55) (cancelled)"]
    code, msg = pr_gate.verdict(pending, bad, settled=True,
                                declared_timeouts={"ICT tests/ (55)": 1})
    assert code == 1
    assert "never concluded" in msg
    assert "hit their declared timeout-minutes" not in msg


def test_unknown_limit_keeps_the_entry_in_the_unknown_clause():
    """Le nom n'est pas resolu par les workflows : le gate ne devine pas."""
    code, msg = _decide_with_walls([_timed("Unlisted Job", 99, 0)], {})
    assert code == 1
    assert "never concluded" in msg
    assert "hit their declared timeout-minutes" not in msg
    assert "1h39m" in msg, "la duree lue reste rapportee"


def test_three_clauses_coexist_in_order():
    """Un rouge, un mur atteint et une annulation inexpliquee dans un meme
    verdict : chacun sous sa clause, le rouge en tete."""
    checks = [
        _timed("Lean CI", 0, 30, conclusion="failure", rid=1),
        _timed("Scripts Tests (CPU)", 20, 21, rid=2),
        _timed("ICT tests/ (55)", 1, 2, rid=3),
    ]
    code, msg = _decide_with_walls(checks, {"Scripts Tests (CPU)": 20})
    assert code == 1
    assert "failing checks: Lean CI (failure)" in msg
    index_fail = msg.index("failing checks")
    index_wall = msg.index("hit their declared timeout-minutes")
    index_never = msg.index("never concluded")
    assert index_fail < index_wall < index_never


def test_duration_formatting_shapes():
    assert pr_gate._format_duration(1221) == "20m21s"
    assert pr_gate._format_duration(3720) == "1h02m"
    assert pr_gate._format_duration(0) == "0m00s"
    assert pr_gate._format_duration(-5) == "0m00s"


def test_duration_round_trips_through_the_annotation():
    """Le porteur est l'annotation : `_parse_bad_entry` doit relire ce que
    `_format_duration` a ecrit."""
    name, conclusion, seconds = pr_gate._parse_bad_entry(
        "Scripts Tests (CPU) (cancelled, 20m21s)"
    )
    assert (name, conclusion, seconds) == ("Scripts Tests (CPU)", "cancelled", 1221)
    assert pr_gate._parse_bad_entry("Scripts Tests (CPU) (cancelled)") == (
        "Scripts Tests (CPU)", "cancelled", None
    )
    assert pr_gate._parse_bad_entry("Lean CI (failure)") is None


def _fake_check_api(completed_at="2026-09-12T14:21:22Z"):
    """Un `_gh_api` stand-in : un check-run annule + un statut legacy."""
    def fake(path):
        if "/check-runs" in path:
            return {"total_count": 1, "check_runs": [{
                "name": "Scripts Tests (CPU)",
                "status": "completed",
                "conclusion": "cancelled",
                "started_at": "2026-09-12T14:01:01Z",
                "completed_at": completed_at,
                "id": 7,
                # #17031: the check-run names the workflow run that owns it.
                # Without this field the successor question cannot be asked at
                # all, so the fixture carries it and the route below answers it.
                "details_url": "https://github.com/o/r/actions/runs/100/job/7",
            }]}
        if "/actions/runs" in path:
            # #17031: `fetch_checks` consults the WORKFLOW-RUN view once an
            # unconcluded record is present. Answered here so the real path
            # (fetch -> mark) stays exercised, rather than only the shapes a
            # test poses by hand.
            return {"total_count": 2, "workflow_runs": [
                {"id": 100, "workflow_id": 9,
                 "created_at": "2026-09-12T14:01:01Z"},
                {"id": 101, "workflow_id": 9,
                 "created_at": "2026-09-12T14:05:00Z"},
            ]}
        return {"statuses": [{
            "context": "legacy/check",
            "state": "failure",
            "created_at": "2026-09-12T14:00:00Z",
            "updated_at": "2026-09-12T14:00:30Z",
            "id": 8,
        }]}
    return fake


def test_fetch_checks_carries_completed_at_into_the_projection(monkeypatch):
    """#15905, le defaut qui rendait le correctif INERTE.

    L'API renvoie `completed_at` ; la projection de `fetch_checks` le jetait.
    Aucune duree n'arrivait donc a `classify` et la clause timeout etait
    inatteignable EN PRODUCTION -- alors que les fixtures synthetiques, qui
    posent le champ a la main, passaient au vert. Mesure sur
    #15778/#15836/#15877 : la sortie reelle portait
    `Scripts Tests (CPU) (cancelled)` sans duree avant ce fix.
    """
    monkeypatch.setattr(pr_gate, "_gh_api", _fake_check_api())
    checks = {c["name"]: c for c in pr_gate.fetch_checks("o/r", "deadbeef")}
    assert checks["Scripts Tests (CPU)"]["completed_at"] == "2026-09-12T14:21:22Z"
    # Les statuts legacy exposent `updated_at`, pas `completed_at` : meme duree,
    # autre nom de champ.
    assert checks["legacy/check"]["completed_at"] == "2026-09-12T14:00:30Z"


def test_timeout_clause_is_reachable_from_a_fetched_check(monkeypatch):
    """Le correctif ne vaut que si le chemin REEL l'atteint : fetch ->
    classify -> verdict, sur la forme exacte que l'API renvoie."""
    monkeypatch.setattr(pr_gate, "_gh_api", _fake_check_api())
    checks = pr_gate.fetch_checks("o/r", "deadbeef")
    pending, bad, _ok, _adv = pr_gate.classify(checks, pr_gate.DEFAULT_SELF_NAME)
    assert "Scripts Tests (CPU) (cancelled, 20m21s)" in bad
    code, msg = pr_gate.verdict(
        pending, bad, settled=True, declared_timeouts={"Scripts Tests (CPU)": 20}
    )
    assert code == 1
    assert "hit their declared timeout-minutes" in msg
    assert "never concluded" not in msg


@pytest.mark.parametrize("etat, retenue", [("success", False), ("failure", True)])
def test_le_lot_vert_remplace_une_jambe_annulee(monkeypatch, etat, retenue):
    """#25510 : le chemin reel, de la lecture au verdict.

    Le statut est pose par le COORDINATEUR (#33864, point 2) : c'est le seul
    auteur cru, comme dans `lot_reel.statut_du_lot`.
    """
    base = _fake_check_api()
    statut = {"context": "Lot (tests mutualises)", "state": etat, "id": 9,
              "creator": {"login": "myia-ai-01"},
              "created_at": "2026-09-12T15:00:00Z",
              "updated_at": "2026-09-12T15:00:00Z"}

    def fake(path):
        if "/check-runs" in path or "/actions/runs" in path:
            return base(path)
        if "/statuses" in path:
            # La LISTE des statuts nomme l'auteur ; le resume `/status` ne le
            # fait pas. C'est la surface que la porte lit pour attribuer.
            return [statut]
        return {"statuses": [statut]}
    monkeypatch.setattr(pr_gate, "_gh_api", fake)
    checks = pr_gate.fetch_checks("o/r", "deadbeef")
    _pending, bad, _ok, _adv = pr_gate.classify(checks, pr_gate.DEFAULT_SELF_NAME)
    assert any(b.startswith("Scripts Tests (CPU)") for b in bad) is retenue


def test_le_lot_vert_pose_par_un_autre_ne_blanchit_pas_la_jambe(monkeypatch):
    """#33864 (point 2) : le statut du lot n'est cru que s'il est du COORDINATEUR.

    Temoin : sur l'ancien code, ce statut forge blanchissait la jambe
    annulee (une suite lourde qui n'a rien mesure) et la porte passait. Elle
    doit rester ROUGE.
    """
    base = _fake_check_api()
    statut = {"context": "Lot (tests mutualises)", "state": "success", "id": 9,
              "creator": {"login": "autre-lane"},
              "created_at": "2026-09-12T15:00:00Z",
              "updated_at": "2026-09-12T15:00:00Z"}

    def fake(path):
        if "/check-runs" in path or "/actions/runs" in path:
            return base(path)
        if "/statuses" in path:
            return [statut]
        return {"statuses": [statut]}
    monkeypatch.setattr(pr_gate, "_gh_api", fake)
    checks = pr_gate.fetch_checks("o/r", "deadbeef")
    _pending, bad, _ok, _adv = pr_gate.classify(checks, pr_gate.DEFAULT_SELF_NAME)
    assert any(b.startswith("Scripts Tests (CPU)") for b in bad)


def test_un_statut_tiers_plus_recent_ne_masque_pas_le_lot_du_coordinateur(monkeypatch):
    """#33864 (point 2), suite : le statut du lot est lu PAR SON AUTEUR.

    Un statut du meme contexte pose par un tiers, PLUS RECENT que celui du
    coordinateur, ne doit pas ecarter le lot du coordinateur : la porte
    reste VERTE, la jambe annulee est blanchie par le lot.

    Temoin : sur l'ancien code, la porte s'arretait au statut le plus recent
    QUELCONQUE et lui attribuait son auteur (le tiers) -- donc aucun auteur
    credite, donc la jambe annulee restait bloquante.
    """
    base = _fake_check_api()
    lot_du_coordinateur = {"context": "Lot (tests mutualises)", "state": "success", "id": 9,
                           "creator": {"login": "myia-ai-01"},
                           "created_at": "2026-12-12T15:00:00Z",
                           "updated_at": "2026-12-12T15:00:00Z"}
    statut_tiers = {"context": "Lot (tests mutualises)", "state": "success", "id": 10,
                    "creator": {"login": "autre-lane"},
                    "created_at": "2026-12-12T16:00:00Z",
                    "updated_at": "2026-12-12T16:00:00Z"}

    def fake(path):
        if "/check-runs" in path or "/actions/runs" in path:
            return base(path)
        if "/statuses" in path:
            # La LISTE est rendue du plus recent au plus ancien.
            return [statut_tiers, lot_du_coordinateur]
        # Le resume ne rend qu'UN statut par contexte : le plus recent.
        return {"statuses": [statut_tiers]}
    monkeypatch.setattr(pr_gate, "_gh_api", fake)
    checks = pr_gate.fetch_checks("o/r", "deadbeef")
    _pending, bad, _ok, _adv = pr_gate.classify(checks, pr_gate.DEFAULT_SELF_NAME)
    assert not any(b.startswith("Scripts Tests (CPU)") for b in bad)


def test_un_lot_rouge_du_coordinateur_n_est_pas_blanchi_par_un_tiers(monkeypatch):
    """Un lot ROUGE du coordinateur ne peut pas devenir VERT par un tiers.

    Le resume `/status` ne rend qu'un statut par contexte, le plus recent de
    TOUS : un tiers peut y poser un statut VERT plus recent que celui du
    coordinateur. La coherence exige que l'etat du check soit celui du
    statut du coordinateur -- sinon un tiers blanchirait une jambe annulee
    sur un lot ROUGE. Fail-CLOSED : aucun auteur n'est attribue.
    """
    base = _fake_check_api()
    lot_rouge = {"context": "Lot (tests mutualises)", "state": "failure", "id": 9,
                 "creator": {"login": "myia-ai-01"},
                 "created_at": "2026-12-12T15:00:00Z",
                 "updated_at": "2026-12-12T15:00:00Z"}
    statut_tiers = {"context": "Lot (tests mutualises)", "state": "success", "id": 10,
                    "creator": {"login": "autre-lane"},
                    "created_at": "2026-12-12T16:00:00Z",
                    "updated_at": "2026-12-12T16:00:00Z"}

    def fake(path):
        if "/check-runs" in path or "/actions/runs" in path:
            return base(path)
        if "/statuses" in path:
            return [statut_tiers, lot_rouge]
        return {"statuses": [statut_tiers]}
    monkeypatch.setattr(pr_gate, "_gh_api", fake)
    checks = pr_gate.fetch_checks("o/r", "deadbeef")
    lot = next(c for c in checks if c["name"] == "Lot (tests mutualises)")
    assert lot.get("auteur") is None
    _pending, bad, _ok, _adv = pr_gate.classify(checks, pr_gate.DEFAULT_SELF_NAME)
    assert any(b.startswith("Scripts Tests (CPU)") for b in bad)


# --- #17031 : un `cancelled` de SUPERSESSION n'est pas un verdict -------------
#
# PR #17031, mesure du 2026-09-21. Deux livraisons `pull_request` a 2 s
# d'intervalle (meme tete 030ee971, meme evenement, attempt=1 des deux cotes) :
# la premiere vague est annulee par le groupe `cancel-in-progress` par-PR, la
# seconde repart. La jambe `PR gate` a conclu a 07:20:46 -- 26 s apres la
# creation de la seconde vague, et 59 s AVANT que le check-run successeur de
# `Scripts Tests (CPU)` ne demarre (07:21:45). Elle a publie un FAIL definitif
# nommant deux checks annules dont les successeurs sont tous deux passes au
# vert, et ce verdict n'a pu etre leve que par un `gh run rerun` manuel.
#
# La premisse du fail-fast -- « un echec ne se defait pas en attendant » -- est
# vraie pour un rouge REEL et fausse pour un check qui n'a jamais conclu :
# `dedupe_latest` compare des CHECK-RUNS et ne peut donc pas voir la vague de
# remplacement dont le check-run n'existe pas encore.


def _cancel(name="Scripts Tests (CPU)", details_url=None, rid=1):
    check = run(name, "cancelled", started_at="2026-09-21T07:20:18Z", rid=rid)
    check["details_url"] = details_url
    return check


def _runs(*specs):
    return [
        {"id": rid, "workflow_id": wid, "created_at": created}
        for rid, wid, created in specs
    ]


def test_mark_inflight_successors_flags_a_superseded_cancel():
    """Un `cancelled` dont le workflow a un run PLUS RECENT sur la meme tete est
    une supersession en cours, pas un verdict sur le code."""
    checks = [_cancel(details_url="https://github.com/o/r/actions/runs/100/job/7")]
    pr_gate.mark_inflight_successors(checks, _runs(
        (100, 9, "2026-09-21T07:20:18Z"),
        (101, 9, "2026-09-21T07:20:20Z"),
    ))
    assert checks[0]["successor_run_inflight"] is True


def test_mark_inflight_successors_leaves_a_famine_cancel_alone():
    """Sans run plus recent, le `cancelled` EST le dernier mot (famine de
    runners, #13510) : le garde doit continuer d'echouer vite dessus."""
    checks = [_cancel(details_url="https://github.com/o/r/actions/runs/100/job/7")]
    pr_gate.mark_inflight_successors(checks, _runs(
        (100, 9, "2026-09-21T07:20:18Z"),
    ))
    assert checks[0]["successor_run_inflight"] is False


def test_mark_inflight_successors_never_marks_a_real_red():
    """Seules les conclusions NON CONCLUES portent le marqueur : un `failure`
    est un verdict sur le code, aucune attente ne le defait."""
    checks = [_cancel()]
    checks[0]["conclusion"] = "failure"
    checks[0]["details_url"] = "https://github.com/o/r/actions/runs/100/job/7"
    pr_gate.mark_inflight_successors(checks, _runs(
        (100, 9, "2026-09-21T07:20:18Z"),
        (101, 9, "2026-09-21T07:20:20Z"),
    ))
    assert checks[0]["successor_run_inflight"] is False


def test_mark_inflight_successors_ignores_a_run_of_another_workflow():
    """Le successeur doit appartenir au MEME workflow : un run plus recent d'un
    workflow voisin ne remplace rien."""
    checks = [_cancel(details_url="https://github.com/o/r/actions/runs/100/job/7")]
    pr_gate.mark_inflight_successors(checks, _runs(
        (100, 9, "2026-09-21T07:20:18Z"),
        (101, 12, "2026-09-21T07:20:20Z"),
    ))
    assert checks[0]["successor_run_inflight"] is False


def test_mark_inflight_successors_ignores_a_legacy_status():
    """Un statut legacy n'a pas de `details_url` : comportement historique
    conserve, pas de promotion silencieuse."""
    checks = [_cancel()]
    pr_gate.mark_inflight_successors(checks, _runs(
        (100, 9, "2026-09-21T07:20:18Z"),
        (101, 9, "2026-09-21T07:20:20Z"),
    ))
    assert checks[0]["successor_run_inflight"] is False


def test_inflight_successor_excludes_self_and_advisory():
    """Le predicat ne retient que le bloquant : ni le garde lui-meme, ni un
    advisory (dont la rougeur ne bloque pas -- le garde n'a pas a l'attendre)."""
    url = "https://github.com/o/r/actions/runs/100/job/7"
    checks = [
        _cancel("PR gate", details_url=url, rid=1),
        _cancel("CJK residue advisory (label, non-blocking)", details_url=url, rid=2),
        _cancel("Scripts Tests (CPU)", details_url=url, rid=3),
    ]
    pr_gate.mark_inflight_successors(checks, _runs(
        (100, 9, "2026-09-21T07:20:18Z"),
        (101, 9, "2026-09-21T07:20:20Z"),
    ))
    assert pr_gate.unconcluded_with_inflight_successor(checks) == [
        "Scripts Tests (CPU)"
    ]


def test_fetched_check_carries_the_successor_marker(monkeypatch):
    """Le correctif ne vaut que si le chemin REEL l'atteint : fetch_checks ->
    marqueur, sur la forme que l'API renvoie (meme exigence que le test
    timeout ci-dessus)."""
    monkeypatch.setattr(pr_gate, "_gh_api", _fake_check_api())
    checks = {c["name"]: c for c in pr_gate.fetch_checks("o/r", "deadbeef")}
    assert checks["Scripts Tests (CPU)"]["successor_run_inflight"] is True


def test_wait_loop_holds_a_superseded_cancel_until_its_successor_surfaces():
    """LE test de regression #17031 : le garde doit ATTENDRE le check-run
    successeur au lieu de publier un rouge que le poll suivant dement."""
    polls = []

    def fetch(_repo, _sha):
        polls.append(1)
        cancelled = _cancel(details_url="https://github.com/o/r/actions/runs/100/job/7")
        if len(polls) == 1:
            # La vague 2 est creee, son check-run n'existe pas encore.
            cancelled["successor_run_inflight"] = True
            return [cancelled]
        # Le check-run de remplacement est apparu, vert. Les DEUX enregistrements
        # coexistent : c'est `dedupe_latest` qui tranche par le plus recent.
        return [
            cancelled,
            run("Scripts Tests (CPU)", "success",
                started_at="2026-09-21T07:21:45Z", rid=2),
        ]

    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=90, poll_sec=0,
        settle_polls=2, sleep=lambda _s: None, fetch=fetch, now=_clock(),
    )
    assert code == 0, msg
    assert len(polls) >= 2, "le `cancelled` supersede ne doit pas conclure au poll 1"


# --- #17364 -- runner lost mid-step: annotate, never re-route ----------------
#
# Measured 2026-09-22 on the 16 blocked PRs of #17364: a self-hosted runner
# that vanishes mid-step force-concludes its job `failure` with the running
# step at `conclusion: null` and no logs uploaded. From the check-runs API
# alone -- everything `classify` sees -- that red is byte-identical to a code
# failure, and twelve lanes were told their code was broken when it had never
# been measured. The annotation reads the job's steps and carries the
# observation into the FAIL line. What these tests pin, by damage if wrong:
#
# 1. **Routing is untouched** -- an annotated entry still lands in the
#    `failing checks` clause of `_split_bad` (#15693 three-state). A
#    mis-routed entry would silently change the repair gesture the clause
#    prescribes.
# 2. **The verdict is untouched** -- exit 1 before, exit 1 after.
# 3. **Enrichment failure is inert** -- a non-Actions check, a fetch error,
#    or a fully-concluded job leaves the entry byte-identical. A diagnostic
#    that could break the verdict is worse than no diagnostic.


def _death_check(name="Scripts Tests (CPU)", job_id=4242):
    return run(name, "failure", rid=job_id) | {
        "details_url": f"https://github.com/o/r/actions/runs/99/job/{job_id}",
    }


def _death_job(step="Run tests"):
    return {
        "conclusion": "failure",
        "steps": [
            {"name": "Set up job", "conclusion": "success"},
            {"name": step, "conclusion": None},
            {"name": "Post Run actions/checkout@v4", "conclusion": None},
        ],
    }


def test_runner_death_failure_is_annotated():
    """The observed signature (job failure + null-conclusion steps) appends
    the observation and the repair gesture to the real-red entry."""
    checks = [_death_check()]
    _pending, bad, _ok, _adv = pr_gate.classify(checks, "PR gate")
    annotated = pr_gate._annotate_runner_deaths(
        "o/r", bad, checks, fetch_job=lambda _p: _death_job()
    )
    (entry,) = annotated
    assert entry.startswith("Scripts Tests (CPU) (failure")
    assert 'runner lost mid-step at "Run tests"' in entry
    assert "the code was never measured" in entry
    assert "rerun the CHILD run" in entry


def test_annotated_entry_still_routes_to_failing_checks():
    """#15693 routing: the annotation must NOT turn the entry into an
    unconcluded suffix -- it stays a real red with its own clause."""
    checks = [_death_check()]
    _pending, bad, _ok, _adv = pr_gate.classify(checks, "PR gate")
    annotated = pr_gate._annotate_runner_deaths(
        "o/r", bad, checks, fetch_job=lambda _p: _death_job()
    )
    failed, unconcluded = pr_gate._split_bad(annotated)
    assert failed and not unconcluded
    code, msg = pr_gate.verdict([], annotated, settled=True)
    assert code == 1
    assert msg.startswith("FAIL -- failing checks:")
    assert "never concluded" not in msg


def test_non_actions_check_is_left_unannotated():
    """A legacy status or external check has no job to read -- the entry is
    returned unchanged and no fetch is attempted."""
    checks = [run("legacy/check", "failure", rid=1)]
    _pending, bad, _ok, _adv = pr_gate.classify(checks, "PR gate")

    def _boom(_p):
        raise AssertionError("no job fetch may happen for a non-Actions check")

    annotated = pr_gate._annotate_runner_deaths("o/r", bad, checks, fetch_job=_boom)
    assert annotated == bad


def test_fetch_error_leaves_entry_unchanged():
    """The enrichment is diagnostic-only: a failing job lookup must not
    raise and must not alter the verdict text."""
    checks = [_death_check()]
    _pending, bad, _ok, _adv = pr_gate.classify(checks, "PR gate")

    def _gate_error(_p):
        raise pr_gate.GateError("gh api exploded")

    annotated = pr_gate._annotate_runner_deaths("o/r", bad, checks, fetch_job=_gate_error)
    assert annotated == bad


def test_fully_concluded_job_is_not_annotated():
    """A normal code failure (every step concluded) must stay a plain red --
    annotating it would assert a cause the gate has not established."""
    checks = [_death_check()]
    _pending, bad, _ok, _adv = pr_gate.classify(checks, "PR gate")
    job = {
        "conclusion": "failure",
        "steps": [
            {"name": "Set up job", "conclusion": "success"},
            {"name": "Run tests", "conclusion": "failure"},
        ],
    }
    annotated = pr_gate._annotate_runner_deaths(
        "o/r", bad, checks, fetch_job=lambda _p: job
    )
    assert annotated == bad


def test_annotation_reads_the_deduped_latest_job():
    """Two same-name check-runs on the SHA: the entry carries the latest
    one's conclusion, so the steps read must come from THAT job, not the
    superseded twin (dedupe_latest parity with classify)."""
    old = _death_check(job_id=111) | {"started_at": "2026-09-21T07:50:44Z"}
    new = _death_check(job_id=222) | {"started_at": "2026-09-21T23:24:58Z"}
    checks = [old, new]
    _pending, bad, _ok, _adv = pr_gate.classify(checks, "PR gate")
    seen = []

    def fetch_job(path):
        seen.append(path)
        return _death_job(step="Audit tests collection floor (455)")

    annotated = pr_gate._annotate_runner_deaths("o/r", bad, checks, fetch_job=fetch_job)
    # #30383 -- the run's jobs listing is tried first (one read for the whole
    # run); this fake answers it with no listing shape, so the single-job
    # fallback still resolves the LATEST job id, which is what the test pins.
    assert seen[-1] == "repos/o/r/actions/jobs/222", seen
    assert 'at "Audit tests collection floor (455)"' in annotated[0]


def test_three_reds_of_one_run_cost_one_listing():
    """#30383 -- the batching premise, measured: N reds of the SAME run used
    to spend N `actions/jobs/<id>` reads. One listing now answers all of
    them, and no unit read happens at all when the listing carries the jobs.
    """
    checks = [
        _death_check(name="Scripts Tests (CPU)", job_id=11),
        _death_check(name="Notebooks Gate", job_id=12),
        _death_check(name="Lean Build", job_id=13),
    ]
    _pending, bad, _ok, _adv = pr_gate.classify(checks, "PR gate")
    seen = []

    def fetch_job(path):
        seen.append(path)
        if path.endswith("/jobs?per_page=100&page=1"):
            return {
                "total_count": 3,
                "jobs": [
                    {"id": job_id, **_death_job(step=f"Run {job_id}")}
                    for job_id in (11, 12, 13)
                ],
            }
        raise AssertionError(f"unit job read must not happen: {path}")

    annotated = pr_gate._annotate_runner_deaths(
        "o/r", bad, checks, fetch_job=fetch_job
    )
    assert seen == ["repos/o/r/actions/runs/99/jobs?per_page=100&page=1"], seen
    assert len(annotated) == 3
    # `bad` is classified in name order, not job-id order: key the expectation
    # by the entry's own name so the test pins the MATCHING, not a sort.
    expected = {
        "Scripts Tests (CPU)": "Run 11",
        "Notebooks Gate": "Run 12",
        "Lean Build": "Run 13",
    }
    for entry in annotated:
        for name, step in expected.items():
            if entry.startswith(name + " (failure"):
                assert f'runner lost mid-step at "{step}"' in entry, entry
                break
        else:
            pytest.fail(f"unexpected entry: {entry}")


def test_annotation_falls_back_to_the_unit_read_when_the_listing_misses_it():
    """A run listing that does not carry the job (pruned attempt, pagination
    edge) must degrade to the historical single read, never to a lost
    annotation."""
    checks = [_death_check()]
    _pending, bad, _ok, _adv = pr_gate.classify(checks, "PR gate")
    seen = []

    def fetch_job(path):
        seen.append(path)
        if "/jobs?" in path:
            return {"total_count": 0, "jobs": []}
        return _death_job()

    annotated = pr_gate._annotate_runner_deaths(
        "o/r", bad, checks, fetch_job=fetch_job
    )
    assert seen[-1] == "repos/o/r/actions/jobs/4242", seen
    assert 'runner lost mid-step at "Run tests"' in annotated[0]


def test_jobs_of_run_is_read_once_per_run_in_production():
    """`own_job_id` runs twice per gate (publication, re-aggregation); the
    second must hit `_JOBS_BY_RUN`, not the API."""
    pr_gate._JOBS_BY_RUN.clear()
    calls = []

    def fake_api(path):
        calls.append(path)
        return {"total_count": 1, "jobs": [
            {"id": 777, "name": pr_gate.DEFAULT_SELF_NAME, "run_attempt": 1}
        ]}

    original = pr_gate._gh_api
    pr_gate._gh_api = fake_api
    try:
        first = pr_gate.own_job_id("o/r", "123", pr_gate.DEFAULT_SELF_NAME)
        second = pr_gate.own_job_id("o/r", "123", pr_gate.DEFAULT_SELF_NAME)
    finally:
        pr_gate._gh_api = original
        pr_gate._JOBS_BY_RUN.clear()
    assert first == second == 777
    assert len(calls) == 1, calls


def test_endpoint_family_labels_the_measured_call_sites():
    """The per-endpoint counter must fold ids into families -- the point of
    #30383 is to SEE that `actions/jobs/<id>` was N calls, not N families."""
    fam = pr_gate._endpoint_family
    assert fam("repos/o/r/actions/runs/55/jobs?per_page=100&page=1") == (
        "actions/runs/jobs"
    )
    assert fam("repos/o/r/actions/jobs/999") == "actions/jobs (one per id)"
    assert fam("repos/o/r/commits/deadbeef/check-runs?per_page=100") == (
        "commits/check-runs"
    )
    assert fam("repos/o/r/check-runs/42") == "check-runs/<id> (PATCH)"
    assert fam("repos/o/r/pulls/7") == "repos/o/r/pulls/7"


def test_wait_loop_fail_fast_carries_the_annotation():
    """The production path (fetch -> classify -> verdict inside
    wait_and_decide) must surface the annotation in its FAIL message."""
    checks = [_death_check()]

    def fetch(_repo, _sha):
        return checks

    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=90, poll_sec=0,
        settle_polls=2, sleep=lambda _s: None, fetch=fetch, now=_clock(),
        fetch_job=lambda _p: _death_job(),
    )
    assert code == 1
    assert 'runner lost mid-step at "Run tests"' in msg


def test_wait_loop_still_fails_fast_on_a_cancel_with_no_successor():
    """Contrepartie, et garde-fou de la regle 3 : sans run de remplacement, le
    `cancelled` reste un rouge immediat -- on ne brule pas le budget."""
    polls = []

    def fetch(_repo, _sha):
        polls.append(1)
        return [_cancel()]

    code, msg = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=90, poll_sec=0,
        settle_polls=2, sleep=lambda _s: None, fetch=fetch, now=_clock(),
    )
    assert code == 1 and "Scripts Tests (CPU)" in msg
    assert len(polls) == 1


# --- quota d'installation : verdict INCONCLUSIVE, rejouable (2026-11-14) ----
#
# Un 403 de quota n'est pas un defaut de la PR : l'etat des checks est
# INCONNU. La porte doit le dire -- code distinct, annotation warning, geste de
# rejeu nomme -- au lieu de rendre un FAIL qui se lit comme un verdict de
# contenu et fait chasser une defaut qui n'existe pas.
#
# Trois controles : le positif (la famille quota a sa borne donne
# INCONCLUSIVE), et deux negatifs (une panne inconnue reste un FAIL, un vrai
# check rouge reste un FAIL).


def _quota_error(reset_epoch=None):
    """The measured production signature of the installation-quota 403."""
    exc = pr_gate.GateError(
        "gh api repos/o/r/commits/sha/check-runs failed (exit 1, HTTP 403): "
        "gh: API rate limit exceeded for installation."
    )
    if reset_epoch is not None:
        exc.reset_epoch = reset_epoch
    return exc


# #26869 -- the epoch scale of the `x-ratelimit-reset` header (seconds since
# 1970). It is ~1,79e9 while the gate's monotonic clock reads ~1000 s since
# the origin of the machine: subtracting one from the other measured a
# duration of ~1,79e9 s for EVERY reset (job 133062303546,
# 2026-11-16T02:57:47Z : `announced reset 1794790081s away`), which made the
# "wait for a near reset" branch unreachable.
EPOCH_NOW = 1_790_000_000.0


def test_quota_family_at_its_bound_raises_the_replayable_verdict():
    """CONTROLE POSITIF : la famille quota, a sa borne, donne INCONCLUSIVE."""
    def fetch(_repo, _sha):
        raise _quota_error()

    with pytest.raises(pr_gate.QuotaInconclusive):
        pr_gate.wait_and_decide(
            "o/r", "sha", "PR gate", timeout_min=0, poll_sec=0,
            settle_polls=2, sleep=lambda _s: None, fetch=fetch, now=_clock(),
        )


def test_quota_verdict_is_a_distinct_code_not_a_fail(monkeypatch, capsys):
    """Le code de sortie EST le contrat : 1 est un FAIL de contenu, 3 est
    INCONCLUSIVE -- la chaine relit le code pour rejouer au lieu de chasser."""
    def boom(*_args, **_kwargs):
        raise pr_gate.QuotaInconclusive(
            "rate limit exceeded for installation (3 read failures in a row)"
        )

    monkeypatch.setattr(pr_gate, "wait_and_decide", boom)
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"])
    captured = capsys.readouterr()

    assert code == pr_gate.QUOTA_INCONCLUSIVE_CODE
    assert code != 1
    assert "INCONCLUSIVE" in captured.out
    assert "REJOUABLE" in captured.out
    assert "FAIL -- cannot establish check state" not in captured.out
    # L'annotation est un WARNING : l'UI ne doit pas lire une panne
    # d'infrastructure comme un defaut de la PR.
    assert "::warning::[pr-gate] INCONCLUSIVE" in captured.err
    assert "::error::" not in captured.err


def test_the_rendered_verdict_names_the_spent_bucket(monkeypatch, capsys):
    """#30383 (revue du 05/12, R1) : le verdict que LIT l'operateur nomme le
    seau epuise. Avant, `main()` codait « quota d'installation » en dur : le
    `kind` machine disait `quota-user`, la prose disait l'autre seau."""
    def user_boom(*_args, **_kwargs):
        raise pr_gate.QuotaInconclusive(
            "rate limit exceeded for user (3 user-quota read failure(s) "
            "in a row: the check state stayed unreadable (rule 1))",
            family="user",
        )

    monkeypatch.setattr(pr_gate, "wait_and_decide", user_boom)
    # Le motif d'auto-annulation n'est imprime que si le gate a un run a
    # annuler : on lui en donne un, et on neutralise l'annulation.
    monkeypatch.setenv("GITHUB_RUN_ID", "4242")
    monkeypatch.setattr(pr_gate, "cancel_own_run", lambda *_a, **_k: False)
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"])
    captured = capsys.readouterr()

    assert code == pr_gate.QUOTA_INCONCLUSIVE_CODE
    assert ("INCONCLUSIVE -- quota utilisateur epuise (jeton du titulaire) : "
            "l'etat des checks est INCONNU, pas faux. REJOUABLE : ") in captured.out
    assert "quota d'installation" not in captured.out
    # Le motif d'auto-annulation dit le meme seau que le verdict.
    assert "user quota exhausted, check state UNKNOWN" in captured.out
    assert "installation quota exhausted" not in captured.out
    assert parse_inconclusive_kind(captured.out) == "quota-user"


def test_the_rendered_verdict_keeps_the_installation_bytes(monkeypatch, capsys):
    """TEMOIN NEGATIF du refactor : pour le seau installation, pas un octet ne
    bouge -- la chaine de rejeu (le sweep, le picker, gate_verdicts) lit ces
    octets-la, et le detail est elu par parse_inconclusive_message."""
    def installation_boom(*_args, **_kwargs):
        raise pr_gate.QuotaInconclusive(
            "rate limit exceeded for installation (3 installation-quota read "
            "failure(s) in a row: the check state stayed unreadable (rule 1))"
        )

    monkeypatch.setattr(pr_gate, "wait_and_decide", installation_boom)
    monkeypatch.setenv("GITHUB_RUN_ID", "4242")
    monkeypatch.setattr(pr_gate, "cancel_own_run", lambda *_a, **_k: False)
    pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"])
    captured = capsys.readouterr()

    assert ("INCONCLUSIVE -- quota d'installation GitHub App epuisee : "
            "l'etat des checks est INCONNU, pas faux. REJOUABLE : ") in captured.out
    assert "installation quota exhausted, check state UNKNOWN" in captured.out
    assert "quota utilisateur" not in captured.out
    assert "user quota exhausted" not in captured.out


def test_the_step_summary_names_the_bucket_of_the_verdict():
    """Le resume d'etape (deuxieme surface publiee) lit le seau DANS le
    verdict : il ne peut pas nommer un seau que le verdict n'a pas nomme."""
    user_body = pr_gate.verdict_body(
        "INCONCLUSIVE -- quota utilisateur epuise : Source : x -- 3 "
        "user-quota read failure(s) in a row"
    )
    assert "quota utilisateur epuise" in user_body
    assert "quota d'installation" not in user_body

    installation_body = pr_gate.verdict_body(
        "INCONCLUSIVE -- quota d'installation GitHub App epuisee : Source : x "
        "-- 3 installation-quota read failure(s) in a row"
    )
    assert "(quota d'installation GitHub App epuise)" in installation_body
    assert "quota utilisateur" not in installation_body


def parse_inconclusive_kind(rendered: str) -> str | None:
    """Read back the `kind` of the RENDERED VERDICT line of a capture.

    The capture also holds the self-cancel log line, which starts with
    `INCONCLUSIVE -- <reason>`; the verdict is the line that carries the
    replay gesture, and it is the one the consumers parse.
    """
    for line in rendered.splitlines():
        marker = "INCONCLUSIVE -- "
        if marker in line and "REJOUABLE" in line:
            pos = line.find(marker)
            parsed = pr_gate.parse_inconclusive_message(line[pos:])
            return parsed["kind"] if parsed else None
    raise AssertionError("no rendered INCONCLUSIVE verdict in the capture")


def test_unreadable_state_other_than_quota_stays_a_fail(monkeypatch, capsys):
    """CONTROLE NEGATIF : une panne inconnue reste un FAIL (regle 1)."""
    def boom(*_args, **_kwargs):
        raise pr_gate.GateError("gh api exploded")

    monkeypatch.setattr(pr_gate, "wait_and_decide", boom)
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"])
    captured = capsys.readouterr()

    assert code == 1
    assert "FAIL -- cannot establish check state" in captured.out
    assert "::error::[pr-gate] FAIL" in captured.err


def test_a_real_failing_check_stays_a_fail(monkeypatch):
    """CONTROLE NEGATIF : un vrai check rouge reste un FAIL, code 1."""
    def boom(*_args, **_kwargs):
        return 1, "FAIL -- Lean CI"

    monkeypatch.setattr(pr_gate, "wait_and_decide", boom)
    assert pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"]) == 1


def test_inconclusive_does_not_post_a_red_check_run(monkeypatch):
    """Un INCONCLUSIVE n'est pas un rouge : le POST d'un check-run rouge
    atterrirait sur la tete de la PR et y resterait (rouge inleverable,
    #21543). Le message suffit : la jambe du job le publie deja."""
    posted = []
    monkeypatch.setattr(pr_gate, "post_check_run", lambda *a, **k: posted.append(a))
    args = types.SimpleNamespace(
        post_check_run=True, repo="o/r", sha="s", self_name="PR gate"
    )
    pr_gate._maybe_post_check_run(
        args, pr_gate.QUOTA_INCONCLUSIVE_CODE, "INCONCLUSIVE -- quota epuise"
    )
    assert posted == []


def test_the_published_body_names_the_replay_gesture():
    """Le corps publie (resume d'etape + check-run) doit nommer le geste de
    rejeu : c'est la que le lecteur de la PR le trouve."""
    body = pr_gate.verdict_body("INCONCLUSIVE -- quota d'installation epuise")
    assert "gh run rerun" in body
    assert "pr-gate-stale-sweep" in body


def test_parse_inconclusive_message_recognizes_the_emitted_verdict():
    """L'inverse de l'emetteur : le format appartient a l'emetteur.

    Le message porte le prefixe de l'annotation (`[pr-gate] `) et le motif
    apres le separateur -- c'est ce que le lecteur (le picker) doit
    retrouver sans re-ecrire le format.
    """
    message = (
        "[pr-gate] INCONCLUSIVE -- quota d'installation GitHub App epuisee : "
        "l'etat des checks est INCONNU, pas faux. Source : HTTP 403"
    )
    parsed = pr_gate.parse_inconclusive_message(message)
    assert parsed is not None
    assert parsed["kind"] == "quota-installation"
    assert parsed["detail"].startswith("quota d'installation")


def test_parse_inconclusive_message_rejects_the_other_verdicts():
    """Controle NEGATIF : un FAIL, un DWELL ou une annotation d'organe ne
    sont pas des etats inconclusifs.

    Un detecteur trop large acquitterait la lane d'un rouge qu'elle doit
    reparer.
    """
    assert pr_gate.parse_inconclusive_message(
        "[pr-gate] FAIL -- failing checks: Scripts Tests (CPU)") is None
    assert pr_gate.parse_inconclusive_message(
        "[pr-gate] DWELL -- plancher de merge 120 min") is None
    assert pr_gate.parse_inconclusive_message("Organes bloquants : perimeter") is None
    assert pr_gate.parse_inconclusive_message("") is None
    assert pr_gate.parse_inconclusive_message(None) is None
    # Un marqueur sans motif ne porte aucun verdict : il ne doit pas
    # fabriquer une entree.
    assert pr_gate.parse_inconclusive_message("INCONCLUSIVE -- ") is None


def test_ratelimit_reset_header_is_parsed():
    block = (
        "HTTP/2.0 403 Forbidden\n"
        "x-ratelimit-limit: 15000\n"
        "x-ratelimit-reset: 1763150000\n"
        "x-ratelimit-remaining: 0\n"
    )
    assert pr_gate._gh_ratelimit_reset(block) == 1763150000.0


def test_ratelimit_reset_header_absent_is_none():
    assert pr_gate._gh_ratelimit_reset("HTTP/2.0 403 Forbidden\n") is None


def test_ratelimit_reset_header_unparsable_is_none():
    assert pr_gate._gh_ratelimit_reset("x-ratelimit-reset: demain\n") is None


def test_the_wait_sleeps_until_the_reset_it_was_told_about():
    """CONTROLE POSITIF du calage : un quota horaire ne se franchit pas en
    30 s de tentatives -- quand l'API dit quand il se reinitialise, on
    attend cet instant (borne par l'echeance absolue du job). #26739 : ce
    calage ne survit que SOUS le seuil (290 s < 300 s ici). #26869 : le
    reset est un instant EPOCH, l'echeance du gate est MONOTONE -- les
    deux horloges sont injectees separement."""
    slept = []
    clock = itertools.count(1000.0, 10)
    # L'horloge epoch est celle de GitHub : ~1,79e9 s depuis 1970. Elle est
    # TRES differente de la monotone (1000 s) -- c'est exactement la
    # confusion que #26869 corrige.
    epoch = EPOCH_NOW

    def fetch(_repo, _sha):
        raise _quota_error(reset_epoch=epoch + 290.0)

    with pytest.raises(pr_gate.QuotaInconclusive):
        pr_gate.wait_and_decide(
            "o/r", "sha", "PR gate", timeout_min=60, poll_sec=0,
            settle_polls=2, sleep=slept.append, fetch=fetch,
            now=lambda: next(clock), epoch_now=lambda: epoch,
        )
    # Le compteur d'horloge monotone avance de 10 s par lecture : l'echeance
    # consomme la premiere lecture (1000), l'erreur observe 1010 -- la
    # duree d'attente vient de l'ecart EPOCH (290 s), le budget restant de
    # l'horloge monotone (3700 - 1010 = 2690 s), jamais du melange des deux.
    assert slept and slept[0] == pytest.approx(290.0, abs=1.0)


def test_a_far_reset_renders_inconclusive_without_waiting(capsys):
    """#26739 -- un reset annonce a ~59 min ne merite pas 59 min de runner
    (mesure du 15/11 : jobs 132806296573/132806304780, 3 appels API puis
    INCONCLUSIVE). Le verdict INCONCLUSIVE -- rejouable par le balayeur --
    est rendu sur-le-champ : AUCUN sommeil, un seul appel, et le MEME
    message que l'INCONCLUSIVE de borne (cap de retries ou echeance)."""
    slept = []
    calls = []
    clock = itertools.count(1000.0, 10)

    def fetch(_repo, _sha):
        calls.append(1)
        # #26869 -- le reset annonce est un instant EPOCH ; sa distance se
        # mesure a l'horloge epoch (3529 s), jamais a l'horloge monotone du
        # gate. La distance mesuree du 15/11 (3539 s) est reprise ici.
        raise _quota_error(reset_epoch=EPOCH_NOW + 3529.0)

    with pytest.raises(pr_gate.QuotaInconclusive) as excinfo:
        pr_gate.wait_and_decide(
            "o/r", "sha", "PR gate", timeout_min=60, poll_sec=0,
            settle_polls=2, sleep=slept.append, fetch=fetch,
            now=lambda: next(clock), epoch_now=lambda: EPOCH_NOW,
        )
    # AUCUN sommeil, meme court : le runner est rendu immediatement, et le
    # budget de 60 min n'est pas entame.
    assert slept == [], (
        "un reset lointain ne doit rien couter en runner : aucun sommeil"
    )
    assert len(calls) == 1
    # Meme format que la borne : la famille est nommee et l'etat reste
    # illisible (regle 1) -- le rejeu reste le geste nomme.
    assert "installation-quota read failure" in str(excinfo.value)
    assert "stayed unreadable (rule 1)" in str(excinfo.value)
    # La sortie impute le geste : nommer la distance du reset et le rejeu
    # par le balayeur, comme la ligne de backoff nomme sa famille.
    out = capsys.readouterr().out
    assert "installation-quota 403" in out
    assert "3529s away" in out
    assert "stale-sweep" in out


def test_a_reset_at_exactly_the_threshold_still_waits():
    """La borne est STRICTE : a exactement 300 s du reset, l'attente bornee
    tient -- l'INCONCLUSIVE immediate ne vise que les resets PLUS LOINS que
    le seuil, pas le seuil lui-meme."""
    slept = []
    clock = itertools.count(1000.0, 10)

    def fetch(_repo, _sha):
        # #26869 -- distance exactement 300.0 s, mesuree sur l'horloge epoch.
        raise _quota_error(reset_epoch=EPOCH_NOW + 300.0)

    with pytest.raises(pr_gate.QuotaInconclusive):
        pr_gate.wait_and_decide(
            "o/r", "sha", "PR gate", timeout_min=60, poll_sec=0,
            settle_polls=2, sleep=slept.append, fetch=fetch,
            now=lambda: next(clock), epoch_now=lambda: EPOCH_NOW,
        )
    assert slept and slept[0] == pytest.approx(300.0, abs=1.0)


# --- #26869 : deux horloges, une par usage ---------------------------------
#
# Le reset annonce par l'API est un instant EPOCH ; l'echeance du gate est
# MONOTONE. Les soustraire l'une a l'autre mesurait ~1,79e9 s pour tout
# reset (job 133062303546, 2026-11-16T02:57:47Z : `announced reset
# 1794790081s away`) : la branche « attendre un reset proche » etait du code
# MORT, et chaque 403 de quota rendait INCONCLUSIVE immediatement -- meme
# quand le reset tombait dans la minute.


def test_a_near_reset_is_awaited_for_the_real_duration(capsys):
    """CONTROLE POSITIF : un reset a 60 s est ATTENDU (60 s), pas traite
    comme un reset lointain. Sur le code d'avant #26869, la distance
    mesurait ~1,79e9 s -> INCONCLUSIVE immediat, aucun sommeil."""
    slept = []
    clock = itertools.count(1000.0, 10)

    def fetch(_repo, _sha):
        raise _quota_error(reset_epoch=EPOCH_NOW + 60.0)

    with pytest.raises(pr_gate.QuotaInconclusive):
        pr_gate.wait_and_decide(
            "o/r", "sha", "PR gate", timeout_min=60, poll_sec=0,
            settle_polls=2, sleep=slept.append, fetch=fetch,
            now=lambda: next(clock), epoch_now=lambda: EPOCH_NOW,
        )
    assert slept, "un reset proche doit etre attendu, pas rendu INCONCLUSIVE"
    assert slept[0] == pytest.approx(60.0, abs=1.0)
    # La ligne de journal nomme la DUREE REELLE -- pas un nombre gigantic
    # venu de la soustraction de deux horloges etrangères l'une a l'autre.
    out = capsys.readouterr().out
    assert "in 60s" in out, out


def test_a_reset_one_hour_away_renders_inconclusive_immediately(capsys):
    """CONTROLE POSITIF : un reset a 1 h ne vaut pas 1 h de runner -- le
    verdict INCONCLUSIVE est rendu sur-le-champ, avec la distance REELLE
    (3600 s) dans le journal."""
    slept = []
    calls = []
    clock = itertools.count(1000.0, 10)

    def fetch(_repo, _sha):
        calls.append(1)
        raise _quota_error(reset_epoch=EPOCH_NOW + 3600.0)

    with pytest.raises(pr_gate.QuotaInconclusive):
        pr_gate.wait_and_decide(
            "o/r", "sha", "PR gate", timeout_min=60, poll_sec=0,
            settle_polls=2, sleep=slept.append, fetch=fetch,
            now=lambda: next(clock), epoch_now=lambda: EPOCH_NOW,
        )
    assert slept == [], "un reset lointain ne doit rien couter en runner"
    assert len(calls) == 1
    out = capsys.readouterr().out
    assert "3600s away" in out, out
    # Le controle qui distingue ce correctif d'un simple reformatage : le
    # nombre affiche est la distance REELLE, pas ~1,79e9.
    assert "1799" not in out, (
        "la distance affichee doit venir de l'horloge epoch, pas de la "
        "soustraction epoch - monotone"
    )


def test_the_quota_wait_falls_back_on_the_backoff_without_a_reset():
    """Sans instant de reset connu, l'ordonnance de repli (#17681) tient."""
    slept = []
    clock = itertools.count(1000.0, 10)

    def fetch(_repo, _sha):
        raise _quota_error()

    with pytest.raises(pr_gate.QuotaInconclusive):
        pr_gate.wait_and_decide(
            "o/r", "sha", "PR gate", timeout_min=600, poll_sec=0,
            settle_polls=2, sleep=slept.append, fetch=fetch,
            now=lambda: next(clock),
        )
    assert slept and slept[0] == pytest.approx(30.0, abs=0.01)
