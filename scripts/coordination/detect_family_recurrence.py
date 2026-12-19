#!/usr/bin/env python3
"""detect_family_recurrence -- read-only detector of OPEN issue families.

Why this exists
---------------
Rule Q162 b (signed by the maintainer on 2026-11-03, `.claude/rules/
pr-review-discipline.md` §A bis): *"Un constat petit et local s'écrit en une
ligne dans l'issue de sa série ou de sa famille, pas dans une issue neuve."*

The rule is only as good as its measurement. Measured on 2026-11-04 (pool
c2767): 397 issues created in 7 days, 250 still open, **66 of them on our own
tools** (organs, false positives, CI, harnais). Several of those describe the
SAME organ from different angles -- the maintainer's own wording is "une seule
issue par organe". The rule says the extra issues should have been one-liners
inside the family issue; they were opened as new issues instead.

What it does
------------
Reads the OPEN issue pool (``gh issue list --state open``) and groups the
issues by **family key**. A family key is one of:

  1. ``organ:<basename>`` -- an organ of THIS repository (a ``*.py`` file that
     exists under ``scripts/``) named in the title, else cited in the body;
  2. ``title:<skeleton>`` -- the *gabarit* of the title: issue numbers, digits,
     backticked code and quoted segments removed.

Every issue has exactly ONE key (``primary_key``): the families are a
**partition** of the pool, not a cover. Without that, an issue citing three
organs was counted in three families and its "host" was whichever group
scored highest -- on the measured pool, that made an Origami notebook issue
the host of a nav-chain family.

The series (``MyIA.AI.Notebooks/<name>/``) is deliberately NOT a family key:
it is far too coarse -- 66 open issues cite ``SymbolicAI``, and grouping them
would call the whole series a "family". The series is kept as a **supporting
signal** (it counts among the keys two issues share) and as a tie-break, never
as a family on its own.

An issue labelled ``candidate-delivered`` is **not** a family member: it is
already attested as delivered and awaits a closure. It is reported apart, as a
closure candidate.

For each family with more than one open issue, the detector names ONE **host**
(the issue of the family that keeps the family) and reports the others as
**recurrences** -- each with the one line that should be folded into the host's
body. The host is, in order:

  1. the issue whose TITLE names the family (the issue IS about that organ);
  2. the oldest issue that ``issue_containers.looks_container`` recognises as a
     container (an ``[Audit #N]`` partition, an EPIC, a task list naming other
     issues) -- a container is exactly the place where a family gathers;
  3. otherwise the oldest issue of the group.

The detector proposes; it never writes, never closes, never labels.

Organ-first
-----------
This detector does NOT re-implement the family's semantics:

  - the classification of a family/container comes from
    ``scripts/coordination/issue_containers.py`` (``looks_container``), the shared predicate
    that ``candidate_delivered.py`` and ``verifier_cleanup.py`` also use -- the
    module states its own contract: "The predicate lives in ONE module so the
    two organs cannot drift";
  - the inventory of "what is an organ of this repository" is read from the
    repository itself (``scripts/**/*.py``), not from a hand-written list;
  - the title-equality family (burst duplicates) is NOT re-implemented: it
    belongs to ``scripts/coordination/detect_duplicate_issues.py`` (exact title, 60 s
    window). What that organ deliberately does NOT do -- compare bodies, or
    catch a recurrence days later under a neighbouring title -- is what this
    detector adds.

Usage
-----
::

    # Scan the open pool (default 400 issues) and report the families:
    python scripts/coordination/detect_family_recurrence.py

    # Only the issues created in the last 7 days (default 14):
    python scripts/coordination/detect_family_recurrence.py --window-days 7

    # Offline, on a captured pool (used by the tests):
    python scripts/coordination/detect_family_recurrence.py --from-file pool.json

    # Self-test: the known positive control must be found, else exit 2:
    python scripts/coordination/detect_family_recurrence.py --self-test

Exit codes:
  0 -- no recurrence found, OR the self-test passed.
  1 -- recurrences found (non-zero count).
  2 -- self-test FAILED (the positive control is missing -- the detector is
       broken, and a broken detector must not be read as "0 recurrence").
"""


from __future__ import annotations

import argparse
import json
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

# #13737 tranche 4 : reloge d'un niveau plus bas -- la racine du depot est
# deux niveaux plus haut, et issue_containers est le voisin.
REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

# #26364 (tranche T7) : la COUCHE DE DÉTECTION des récurrences de famille sort
# dans scripts/coordination/family_recurrence_detect.py, un module NEUF et PUR :
# l'organe lit le pool (gh, fichier) et mesure l'horloge, le module décide. Les
# noms extraits restent exposés dans cet espace de noms ; detect et _parse_ts
# gardent une mince enveloppe qui fournit l'horloge lue ici.
from family_recurrence_detect import (  # noqa: E402
    Issue,
    Recurrence,
    _AUDIT_MARKER_RE,
    _DECLARED_PARENT_RE,
    _MIN_SKELETON_CHARS,
    _ORGANE_WORD_RE,
    _SCRIPT_RE,
    _SERIES_RE,
    _TITLE_NOISE_RES,
    _gathered_siblings,
    _host_rank,
    _host_score,
    _is_audit_partition,
    _is_container,
    _names_family,
    _parse_ts as _parse_ts_pur,
    _pool_status,
    declared_parent,
    delivered_candidates,
    detect as _detect_pur,
    family_keys,
    family_table,
    primary_key,
    supporting_keys,
    title_skeleton,
)


#: Positive control: a family measured on 2026-11-04 (pool c2767) and read
#: firsthand. The detector MUST find this recurrence in any healthy run,
#: otherwise it is broken and its "0 recurrence" must not be believed. If the
#: pair is closed in the future, the control goes stale -- refresh it then,
#: do not delete it silently.
#:
#: #24294 (2026-11-02T19:42Z) is a small, local finding on the organ
#: ``scan_d5_prose_outputs_alignment.py``; its own body says "Sans parent :
#: defaut d'un organe de controle, **decouvert en corrigeant #24268** (meme
#: fichier, classe differente de celle qui y est corrigee)". #24268
#: (2026-11-02T17:23Z) is the family issue -- the same organ, the same
#: false-positive class. This is exactly what rule Q162 b forbids: a small
#: local finding opened as a NEW issue instead of one line in the family
#: issue.
KNOWN_POSITIVE_CONTROL = {
    "recurrence": 24294,
    "host": 24268,
    "signal": "organ",
}


def _now() -> datetime:
    return datetime.now(timezone.utc)


def _parse_ts(value: str) -> datetime:
    """Enveloppe impure : fournit l'horloge comme repli au cœur pur."""
    return _parse_ts_pur(value, _now())


def detect(
    issues: list[Issue],
    organs: set[str],
    window_days: int = 14,
    now: datetime | None = None,
) -> list[Recurrence]:
    """Enveloppe impure : fournit l'horloge par défaut au cœur pur."""
    return _detect_pur(issues, organs, window_days=window_days,
                       now=now or _now())


def organ_inventory(root: Path = REPO_ROOT) -> set[str]:
    """Basenames of the python organs of THIS repository.

    The inventory is read from the tree: a hand-written list would drift, and
    the drift would be invisible (a cited organ that no longer exists would
    silently stop being a family key).
    """
    names: set[str] = set()
    scripts_dir = root / "scripts"
    if not scripts_dir.is_dir():
        return names
    for path in scripts_dir.rglob("*.py"):
        if path.name.startswith("__"):
            continue
        names.add(path.name)
    return names


def _open_issue_total(repo: str) -> int | None:
    """The EXACT number of open issues of the repository (None if unknown).

    ``search/issues`` gives the server-side total; it is the denominator the
    report must publish, so that a truncated pool can never be read as the
    population.
    """
    raw = subprocess.run(
        ["gh", "api", "-X", "GET", "search/issues",
         "-f", f"q=repo:{repo} is:issue is:open", "--jq", ".total_count"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if raw.returncode != 0:
        return None
    try:
        return int((raw.stdout or "").strip())
    except ValueError:
        return None


def _gh_issue_list(repo: str, limit: int) -> list[Issue]:
    raw = subprocess.run(
        ["gh", "issue", "list", "--repo", repo, "--state", "open",
         "--limit", str(limit), "--json", "number,title,body,createdAt,labels"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if raw.returncode != 0:
        raise RuntimeError(f"gh issue list a echoue : {(raw.stderr or raw.stdout)[:300]}")
    return [Issue.from_gh_dict(d) for d in json.loads(raw.stdout or "[]")]


def _gh_issue_view(repo: str, number: int) -> Issue | None:
    """One issue, whatever its state (used to pour the self-test control in)."""
    raw = subprocess.run(
        ["gh", "issue", "view", str(number), "--repo", repo,
         "--json", "number,title,body,createdAt,labels,state"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if raw.returncode != 0:
        return None
    try:
        return Issue.from_gh_dict(json.loads(raw.stdout or "{}"))
    except Exception:  # noqa: BLE001
        return None


def _pour_control(issues: list[Issue], repo: str) -> list[Issue]:
    """Add the control issues to the scanned lot, even if they left it (#18039).

    The control pair is a handful of issue numbers behind the head of the
    pool; a counted window slides with the repository's head and would drop
    it, which would turn the self-test permanently red. The pour fetches the
    real issues -- the detector still has to find the pair by itself.
    """
    lot = list(issues)
    known = {i.number for i in lot}
    for number in (KNOWN_POSITIVE_CONTROL["recurrence"], KNOWN_POSITIVE_CONTROL["host"]):
        if number in known:
            continue
        issue = _gh_issue_view(repo, number)
        if issue is not None:
            lot.append(issue)
    return lot


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--repo", default="jsboige/CoursIA")
    parser.add_argument(
        "--limit", type=int, default=None,
        help="plafond de lecture ; par defaut le pool ENTIER (compte exact "
             "des issues ouvertes). Un plafond explicite tronque le pool : "
             "il est alors imprime sur stderr et publie dans le rapport.",
    )
    parser.add_argument("--window-days", type=int, default=14)
    parser.add_argument("--from-file", default=None,
                        help="lit le pool depuis un JSON capture (mode hors-ligne)")
    parser.add_argument("--self-test", action="store_true",
                        help="le controle positif doit etre trouve, sinon exit 2")
    parser.add_argument("--json", action="store_true", help="sortie JSON seule sur stdout")
    args = parser.parse_args(argv)

    total: int | None = None
    if args.from_file:
        raw = json.loads(Path(args.from_file).read_text(encoding="utf-8"))
        issues = [Issue.from_gh_dict(d) for d in raw]
    else:
        total = _open_issue_total(args.repo)
        # §1 : the pool is read WHOLE by default ; an explicit --limit caps
        # it, and the cap is then visible in the report and on stderr.
        limit = args.limit if args.limit is not None else (total or 1000)
        issues = _gh_issue_list(args.repo, limit)
    dropped, pool_complete = _pool_status(len(issues), total)

    organs = organ_inventory()
    recurrences = detect(issues, organs, window_days=args.window_days)

    families = family_table(issues, organs)
    report = {
        "n_issues": len(issues),
        "n_open_total": total,
        "dropped": dropped,
        "pool_complete": pool_complete,
        "n_organs": len(organs),
        "window_days": args.window_days,
        "n_recurrences": len(recurrences),
        "n_recurrences_fortes": sum(1 for r in recurrences if r.confidence == "forte"),
        "n_recurrences_faibles": sum(1 for r in recurrences if r.confidence == "faible"),
        "n_recurrences_a_arbitrer": sum(1 for r in recurrences
                                        if r.confidence == "a_arbitrer"),
        "n_recurrences_filiation_confirmees": sum(
            1 for r in recurrences if r.confidence == "filiation_confirmee"),
        "n_hosts": len({r.host for r in recurrences}),
        "n_families": len(families),
        "n_covered": sum(row["n_open"] for row in families),
        "n_families_ge3": sum(1 for row in families if row["n_open"] >= 3),
        "recurrences": [r.as_dict() for r in recurrences],
        "families": families,
        "delivered_candidates": delivered_candidates(issues),
    }

    if args.self_test:
        control = KNOWN_POSITIVE_CONTROL
        # The pour is a NETWORK-mode convenience: it re-fetches the control
        # issues when the counted window has slid past them. On an explicit
        # ``--from-file`` pool, the file IS the lot -- pouring would hide a
        # broken control.
        lot = issues if args.from_file else _pour_control(issues, args.repo)
        recurrences = detect(lot, organs, window_days=args.window_days)
        found = [r for r in recurrences if r.issue == control["recurrence"]]
        ok = bool(found) and found[0].host == control["host"]
        report["self_test"] = {
            "control": control,
            "found": bool(found),
            "host": found[0].host if found else None,
            "signal": found[0].signal if found else None,
            "verdict": "OK" if ok else "MISSING",
        }
        report["n_recurrences"] = len(recurrences)
        report["n_hosts"] = len({r.host for r in recurrences})
        report["n_recurrences_fortes"] = sum(1 for r in recurrences if r.confidence == "forte")
        report["n_recurrences_faibles"] = sum(1 for r in recurrences if r.confidence == "faible")
        report["n_recurrences_a_arbitrer"] = sum(1 for r in recurrences
                                                if r.confidence == "a_arbitrer")
        report["n_recurrences_filiation_confirmees"] = sum(
            1 for r in recurrences if r.confidence == "filiation_confirmee")
        report["recurrences"] = [r.as_dict() for r in recurrences]
        print(json.dumps(report, ensure_ascii=False, indent=2))
        if not ok:
            print("SELF-TEST BROKEN : le controle positif est absent -- le detecteur est muet",
                  file=sys.stderr)
            return 2
        return 0

    print(json.dumps(report, ensure_ascii=False, indent=2))
    # §1 (review du 17:24Z) : la troncature doit se voir sur stderr a CHAQUE
    # run -- le mode --json est precisement celui dont le tableau du corps de
    # PR est recopie, donc c'est celui ou la troncature doit se voir le plus.
    if dropped:
        print(f"[WARN] pool tronque : {report['n_issues']} issue(s) lue(s) sur "
              f"{total} ouverte(s) -- {dropped} non lue(s) ; les compteurs ne sont "
              f"pas exhaustifs", file=sys.stderr)
    elif total is None and not args.from_file:
        # search/issues a echoue : le total est inconnu, donc la limite de
        # repli (1000) peut avoir tronque le pool SANS QUE RIEN LE DISE. Un
        # pool tronque muet se lit comme la population.
        print("[WARN] total des issues ouvertes INCONNU (search/issues a echoue) : "
              "le pool lu peut etre tronque sans que la limite soit signalee ; "
              "les compteurs ne sont pas fiables", file=sys.stderr)
    if not args.json:
        print(f"\n{len(recurrences)} recurrence(s) sur {report['n_issues']} issues ouvertes "
              f"({report['n_hosts']} famille(s) d'hote) — "
              f"{report['n_recurrences_fortes']} forte(s), {report['n_recurrences_faibles']} faible(s), "
              f"{report['n_recurrences_a_arbitrer']} a arbitrer, "
              f"{report['n_recurrences_filiation_confirmees']} filiation(s) confirmee(s)",
              file=sys.stderr)
        for rec in recurrences:
            print(f"  #{rec.issue} -> #{rec.host}  [{rec.signal}:{rec.detail}] "
                  f"({rec.shared} cle(s) commune(s), {rec.confidence})  {rec.title[:90]}", file=sys.stderr)
    return 1 if recurrences else 0


if __name__ == "__main__":
    raise SystemExit(main())
