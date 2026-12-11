#!/usr/bin/env python3
"""Unit tests for fetch_merged_prs_since.py -- the merge-window fetcher.

The G-VAR-3 adjacency guard resolves a lane's REAL predecessor from the merged
sequence. When this fetch returns nothing the guard silently degrades to the
frozen `prev:` field -- it keeps passing and blocking, just on the wrong axis.
Two mechanisms produced that degradation, and these tests pin both shut:

* **#12636** -- `--limit 100` orders by CREATION date, so a quiet lane's older
  grain fell out. Fixed by searching on `merged:>=` (merge-time).
* **2026-08-29** -- the fix for #12636 paged with `gh pr list ... --page N`, a
  flag `gh pr list` does not have. Every real call raised, so the guard ran on
  `declared` repo-wide for the script's whole life. The three tests here all
  injected a fake `run`, so the argv was never executed once --
  `test_run_gh_argv_is_accepted_by_gh` is the control that closes that hole.

Run:
    python -m pytest scripts/tests/test_fetch_merged_prs_since.py
"""
import io
import json
import math
import shutil
import subprocess
import sys
from datetime import date, timedelta
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))

import fetch_merged_prs_since as fmps  # noqa: E402


def _pr(n: int, merged_at: str) -> dict:
    return {"number": n, "body": "some body", "mergedAt": merged_at}


def test_since_date_default_and_days():
    today = date.today()
    assert fmps.since_date(0) == today.isoformat()
    assert fmps.since_date(21) == (today - timedelta(days=21)).isoformat()


def test_fetch_walks_the_window_in_date_slices_and_dedupes():
    """The window is covered by consecutive [since, until) slices, no overlap kept."""
    calls = []

    def fake_run(since, until):
        calls.append((since, until))
        # one PR per slice, plus a duplicate of the first in the last slice
        n = len(calls)
        out = [_pr(n, f"{since}T00:00:00Z")]
        if n == 3:
            out.append(_pr(1, "duplicate"))
        return out

    prs = fmps.fetch("2026-08-01", run=fake_run, slice_days=3,
                     today=date(2026, 8, 8))

    # 2026-08-01 -> 2026-08-09 (today+1), bornes interieures alignees sur
    # SLICE_ANCHOR (#19236) : la premiere tranche est partielle jusqu'a la
    # premiere borne alignee (08-03, car 08-01 n'est pas aligne), puis
    # 08-03/08-06/08-09. Couverture et compte identiques a l'ancienne grille
    # ancree a `since` -- seule la position des bornes interieures change.
    assert calls == [("2026-08-01", "2026-08-03"),
                     ("2026-08-03", "2026-08-06"),
                     ("2026-08-06", "2026-08-09")]
    nums = [p["number"] for p in prs]
    assert nums == [1, 2, 3], "le doublon inter-tranches n'a pas ete dedoublonne"


def test_fetch_covers_today_itself():
    """A PR merged today must be inside the window -- the guard's freshest signal."""
    seen = []

    def fake_run(since, until):
        seen.append((since, until))
        return []

    fmps.fetch("2026-08-28", run=fake_run, slice_days=3, today=date(2026, 8, 29))

    assert seen[-1][1] == "2026-08-30", (
        "la derniere tranche s'arrete a {} : les merges d'aujourd'hui sont hors "
        "fenetre".format(seen[-1][1]))


def test_fetch_halves_a_slice_that_comes_back_at_the_search_cap():
    """A batch AT the cap is the cap, not a measurement -- narrow and retry."""
    widths = []

    def fake_run(since, until):
        d0 = date.fromisoformat(since)
        d1 = date.fromisoformat(until)
        w = (d1 - d0).days
        widths.append(w)
        # 4-day and 2-day slices are truncated; 1-day slices are honest
        if w > 1:
            return [_pr(i, "x") for i in range(fmps.SEARCH_RESULT_CAP)]
        return [_pr(1000 + len(widths), "x")]

    prs = fmps.fetch("2026-08-01", run=fake_run, slice_days=4,
                     today=date(2026, 8, 1))

    assert widths[:3] == [1, 1, 1] or 1 in widths, (
        "la tranche saturee n'a jamais ete retrecie : {}".format(widths))
    assert all(len(p) for p in prs[:1])
    assert len(prs) >= 1


def test_fetch_raises_rather_than_truncating_when_one_day_is_still_capped():
    """Silent truncation would hand the guard a partial sequence that looks whole."""
    def fake_run(since, until):
        return [_pr(i, "x") for i in range(fmps.SEARCH_RESULT_CAP)]

    with pytest.raises(RuntimeError, match="search cap"):
        fmps.fetch("2026-08-01", run=fake_run, slice_days=1,
                   today=date(2026, 8, 1))


def test_main_returns_1_when_the_fetch_raises():
    """The caller's `|| rm -f` must see a nonzero exit, never a partial file.

    Patched on `fetch`, not on `run_gh`: `fetch` binds `run=run_gh` as a DEFAULT
    ARGUMENT, evaluated once at definition time, so rebinding the module
    attribute never reaches it. The only injection point is `fetch(run=...)`.
    """
    def boom(since):
        raise OSError("gh absent")

    original = fmps.fetch
    fmps.fetch = boom
    try:
        assert fmps.main(["--days", "3"]) == 1
    finally:
        fmps.fetch = original


def test_main_writes_utf8_on_cp1252_stdout(monkeypatch):
    """#15184: Windows stdout is cp1252 -- a PR body with a non-cp1252
    character (e.g. '→') raised UnicodeEncodeError and the whole window was
    lost, silently degrading the adjacency guard to `prev: declared`.
    main() must force UTF-8 so the window is always consumable."""
    stream = io.TextIOWrapper(io.BytesIO(), encoding="cp1252")
    monkeypatch.setattr(sys, "stdout", stream)

    original = fmps.fetch
    fmps.fetch = lambda since: [
        {"number": 1, "body": "a → b", "mergedAt": "2026-09-08T00:00:00Z"}
    ]
    try:
        assert fmps.main(["--days", "3"]) == 0
    finally:
        fmps.fetch = original

    stream.flush()
    data = stream.buffer.getvalue().decode("utf-8")
    assert "a → b" in data


@pytest.mark.skipif(shutil.which("gh") is None, reason="gh binary absent")
def test_run_gh_argv_is_accepted_by_gh():
    """THE control the `--page` regression escaped for its whole life.

    Every other test injects `run`, so the argv `run_gh` builds was never once
    executed. `gh pr list` has no `--page` flag; the call raised on every real
    invocation and the guard fell back to `declared` repo-wide, silently. This
    test asserts the shape of the command is accepted by the real binary --
    `--help` on the same subcommand, plus an assertion that every flag we pass
    is one `gh pr list` advertises.
    """
    help_out = subprocess.run(
        ["gh", "pr", "list", "--help"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    ).stdout

    # The flags run_gh passes, extracted from the function's own argv so the
    # test cannot drift away from the code it guards.
    calls = {}

    def capture(*a, **kw):
        calls["argv"] = a[0]
        raise SystemExit  # do not actually hit the network

    original = subprocess.run
    subprocess.run = capture
    try:
        try:
            fmps.run_gh("2026-08-01", "2026-08-04")
        except SystemExit:
            pass
    finally:
        subprocess.run = original

    argv = calls["argv"]
    assert argv[:3] == ["gh", "pr", "list"], argv
    flags = [tok for tok in argv if tok.startswith("--")]
    unknown = [f for f in flags if f not in help_out]
    assert not unknown, (
        "run_gh passe des options que `gh pr list` n'a pas : {} "
        "(c'est exactement la faute `--page`)".format(unknown))


def test_run_gh_raises_timeout_expired_when_gh_does_not_finish(monkeypatch):
    """#19643: a stuck `gh` (secondary rate limit, backoff silencieux) must
    raise ``TimeoutExpired`` so the picker's `fetch_visits` can render the
    vocabulary « tirage NON mesure » instead of a partial corpus labelled
    complete. The default bound is `RUN_GH_TIMEOUT_S`; it is overridable.
    """
    # 1) le default applique la borne module
    def too_slow(*a, **kw):
        raise subprocess.TimeoutExpired(cmd=kw.get("args", a[0] if a else []),
                                        timeout=kw.get("timeout"))
    monkeypatch.setattr(subprocess, "run", too_slow)
    with pytest.raises(subprocess.TimeoutExpired):
        fmps.run_gh("2026-10-01", "2026-10-02")
    # 2) l'appelant peut serrer la borne
    with pytest.raises(subprocess.TimeoutExpired):
        fmps.run_gh("2026-10-01", "2026-10-02", timeout=0.001)
    # 3) math.inf desactive -- la borne n'est pas posee, l'appelant sait ce qu'il fait
    captured = {}

    def capture(*a, **kw):
        captured["timeout"] = kw.get("timeout")
        raise SystemExit  # ne touche pas le reseau

    monkeypatch.setattr(subprocess, "run", capture)
    try:
        fmps.run_gh("2026-10-01", "2026-10-02", timeout=math.inf)
    except SystemExit:
        pass
    assert captured["timeout"] is math.inf, (
        f"timeout=inf doit etre transmis tel quel, pas coerce en {captured['timeout']!r}")


def _bounds(start, end, k=3):
    return [(a.isoformat(), b.isoformat())
            for a, b in fmps.aligned_boundaries(start, end, k)]


def test_the_grid_tiles_the_window_without_gap_or_overlap():
    """Couverture exacte : les tranches se touchent, sans trou ni recouvrement."""
    for start, end in [(date(2026, 9, 26), date(2026, 10, 6)),
                       (date(2026, 8, 1), date(2026, 8, 9)),
                       (date(2026, 10, 5), date(2026, 10, 6))]:
        bs = _bounds(start, end)
        assert bs[0][0] == start.isoformat(), bs
        assert bs[-1][1] == end.isoformat(), bs
        for (a, b), (c, d) in zip(bs, bs[1:]):
            assert b == c, (a, b, c, d)


def test_interior_slice_bounds_are_stable_from_one_day_to_the_next():
    """#19236 : la grille est ancree, donc une tranche close garde SA cle.

    Sans ancrage, `since` avance d'un jour par jour et TOUTES les tranches se
    re-calent -- un cache par tranche ne vivrait alors qu'une journee, et le
    corpus entier serait re-telecharge chaque matin.
    """
    d1 = _bounds(date(2026, 9, 26), date(2026, 10, 6))
    d2 = _bounds(date(2026, 9, 27), date(2026, 10, 7))
    assert d1 == [("2026-09-26", "2026-09-29"), ("2026-09-29", "2026-10-02"),
                  ("2026-10-02", "2026-10-05"), ("2026-10-05", "2026-10-06")], d1
    # Les tranches interieures sont IDENTIQUES au jour suivant : memes cles,
    # donc servies par le cache. Ne se re-calent que la partielle d'entree et
    # la tranche vive, qui grandit avec le jour.
    assert set(d1) & set(d2) == {("2026-09-29", "2026-10-02"),
                                 ("2026-10-02", "2026-10-05")}, (d1, d2)
    assert len(set(d2) - set(d1)) == 2, (d1, d2)


# --- Transport REST : l'API de BASE, pas l'API de recherche (#24823) -------
#
# L'API de recherche est saturee pour le compte partage (30 requetes/minute,
# 1000 resultats par jeu) ; l'API de base plafonne a 5000 requetes/heure.
# Le transport REST change deux choses, et les tests ci-dessous les
# pinnent : la PROJECTION (camelCase comme `gh pr list`, et `state` qui
# vaut `MERGED` et non `closed`), et l'ARRET DE PAGINATION sur
# `updated_at < since` -- le tri du serveur est sur `updated`, la clef de
# filtre est `merged_at`, la meme famille de faux silencieux que le tri
# par CREATION (#12636).

def _rest_item(number: int, merged_at: str | None = None,
               updated_at: str = "2026-09-01T00:00:00Z", title: str = "t",
               body: str = "b") -> dict:
    return {"number": number, "title": title, "body": body,
            "merged_at": merged_at, "updated_at": updated_at,
            "state": "closed"}


def test_rest_transport_takes_the_same_run_contract_as_the_search_one():
    """Les deux transports doivent etre injectables de la MEME facon.

    `run_gh` prend un `run` de forme `(argv, timeout) -> str` ; le
    transport REST prend le meme contrat. Un appelant qui doit tourner
    sous un budget de reseau peut donc les lancer tous les deux a
    travers le meme lanceur.
    """
    captured = {}

    def fake_run(argv, timeout):
        captured["argv"] = argv
        captured["timeout"] = timeout
        return json.dumps([_rest_item(1, "2026-09-01T00:00:00Z")])

    items = fmps.run_gh_rest(1, run=fake_run, timeout=12)

    assert captured["argv"][:2] == ["gh", "api"], captured["argv"]
    assert "repos/jsboige/CoursIA/pulls?" in captured["argv"][2], captured["argv"]
    assert "state=closed" in captured["argv"][2]
    assert "sort=updated" in captured["argv"][2] and "direction=desc" in captured["argv"][2]
    assert "per_page=100" in captured["argv"][2] and "page=1" in captured["argv"][2]
    assert captured["timeout"] == 12
    assert items[0]["number"] == 1


def test_rest_projection_keeps_the_camel_case_shape_and_marks_state_merged():
    """`gh pr list` rend `mergedAt` et `state: MERGED` ; `/pulls` rend
    `merged_at` et `state: closed`. Sans la correction, la sonde par
    candidat ecarterait TOUT le corpus REST comme « etat non merge »."""
    projeté = fmps.rest_project(
        _rest_item(7, "2026-09-01T10:00:00Z", title="T", body="B"))
    assert projeté["mergedAt"] == "2026-09-01T10:00:00Z", projeté
    assert projeté["state"] == "MERGED", projeté
    assert projeté["title"] == "T" and projeté["body"] == "B"
    assert "merged_at" not in projeté, projeté


def test_rest_walk_stops_when_the_page_is_older_than_the_window():
    """Le tri du serveur est sur `updated` : quand la page porte un item
    plus vieux que `since`, tout ce qui suit est plus vieux encore."""
    pages = {
        1: [_rest_item(n, f"2026-09-0{n}T00:00:00Z",
                       updated_at=f"2026-09-0{n}T00:00:00Z") for n in range(1, 3)],
        2: [_rest_item(99, "2026-07-01T00:00:00Z",
                       updated_at="2026-07-01T00:00:00Z")],
    }

    def fake_run(argv, timeout):
        page = int(argv[2].split("&page=")[1])
        return json.dumps(pages.get(page, []))

    prs = fmps.fetch_rest("2026-08-01", run=fake_run)
    assert [p["number"] for p in prs] == [1, 2], prs


def test_rest_walk_keeps_the_in_window_prs_of_a_page_that_ends_older():
    """Le tri du serveur est sur `updated` : une page peut contenir des PRs
    de la fenetre ET un item plus vieux que la fenetre.

    La pagination doit s'arreter APRÈS avoir traite cette page, pas avant :
    l'arreter avant ecarte les PRs de la fenetre qui sont dessus. Mesure du
    2026-12-11 : la tranche VIVE de 2 jours rendait 0 PR au lieu de 36 -- la
    page portait 36 PRs mergees les 12-10 et 12-11, plus un item plus vieux
    que le debut de la tranche, qui suffisait a faire ecarter la page
    entiere. Le tri `updated` borne la PAGINATION, pas le CONTENU.
    """
    def fake_run(argv, timeout):
        return json.dumps([
            _rest_item(11, "2026-09-02T00:00:00Z",
                       updated_at="2026-09-02T00:00:00Z"),
            _rest_item(12, "2026-09-03T00:00:00Z",
                       updated_at="2026-09-03T00:00:00Z"),
            # Item plus vieux que la fenetre : il annonce la fin de la
            # pagination, il n'annule pas les items qui le precedent.
            _rest_item(13, "2026-07-01T00:00:00Z",
                       updated_at="2026-07-01T00:00:00Z"),
        ])

    prs = fmps.fetch_rest("2026-09-01", run=fake_run)
    assert [p["number"] for p in prs] == [11, 12], prs


def test_rest_walk_keeps_a_pr_merged_in_the_window_and_edited_later():
    """`updated_at >= merged_at` toujours : une PR mergee apres `since`
    reste vue, meme si son `updated_at` est bien plus tard."""
    def fake_run(argv, timeout):
        return json.dumps([
            _rest_item(5, "2026-08-20T00:00:00Z",
                       updated_at="2026-09-30T00:00:00Z"),
        ])

    prs = fmps.fetch_rest("2026-08-01", run=fake_run)
    assert [p["number"] for p in prs] == [5], prs


def test_rest_walk_drops_a_pr_merged_before_the_window():
    """Une PR mergee avant la fenetre mais editee apres ne doit pas
    entrer dans le corpus : sa tranche est anterieure."""
    def fake_run(argv, timeout):
        return json.dumps([
            _rest_item(6, "2026-07-01T00:00:00Z",
                       updated_at="2026-09-30T00:00:00Z"),
        ])

    assert fmps.fetch_rest("2026-08-01", run=fake_run) == []


def test_rest_walk_ignores_a_closed_pr_that_was_never_merged():
    """`/pulls?state=closed` porte les PRs fermees SANS merge : elles
    n'ont pas de `merged_at`."""
    def fake_run(argv, timeout):
        return json.dumps([
            _rest_item(7, None, updated_at="2026-09-01T00:00:00Z"),
        ])

    assert fmps.fetch_rest("2026-08-01", run=fake_run) == []


def test_rest_walk_raises_rather_than_truncating_when_the_page_bound_is_hit():
    """Un corpus partiel qui dirait complet est le defaut que ce fichier
    combat depuis #12636 : la borne de pages LEVE."""
    def fake_run(argv, timeout):
        return json.dumps([
            _rest_item(n, "2026-09-01T00:00:00Z",
                       updated_at="2026-09-01T00:00:00Z")
            for n in range(fmps.REST_PAGE_SIZE)
        ])

    with pytest.raises(RuntimeError, match="borne"):
        fmps.fetch_rest("2026-08-01", run=fake_run, max_pages=2)


def test_rest_walk_deduplicates_a_pr_seen_on_two_pages():
    """Une PR qui apparait deux fois (frontiere de page) n'est comptee
    qu'une fois. Les pages sont PLEINES (100 items) sinon la marche
    s'arreterait apres la premiere -- il faut deux pages pour que le
    doublon existe."""
    def fake_run(argv, timeout):
        page = int(argv[2].split("&page=")[1])
        if page == 1:
            items = [_rest_item(42, "2026-09-01T00:00:00Z",
                                updated_at="2026-09-01T00:00:00Z")]
            items += [_rest_item(1000 + n, "2026-09-01T00:00:00Z",
                                 updated_at="2026-09-01T00:00:00Z")
                      for n in range(fmps.REST_PAGE_SIZE - 1)]
        elif page == 2:
            items = [_rest_item(42, "2026-09-01T00:00:00Z",
                                updated_at="2026-09-01T00:00:00Z")]
            items += [_rest_item(2000 + n, "2026-09-01T00:00:00Z",
                                 updated_at="2026-09-01T00:00:00Z")
                      for n in range(fmps.REST_PAGE_SIZE - 1)]
        else:
            items = []
        return json.dumps(items)

    prs = fmps.fetch_rest("2026-08-01", run=fake_run)
    nums = [p["number"] for p in prs]
    assert nums.count(42) == 1, "le doublon n'a pas ete dedoublonne"
    assert len(nums) == len(set(nums)), nums
    assert len(nums) == 2 * fmps.REST_PAGE_SIZE - 1, len(nums)
