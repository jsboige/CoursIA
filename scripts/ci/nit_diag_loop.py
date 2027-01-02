"""Mesure pure des séries de diagnostics sans action intermédiaire."""

from datetime import datetime
from typing import Callable


def measure(pr_data: dict, cutoff: datetime, *, author_login: Callable,
            ts: Callable, bot_logins: set, comment_tag_re) -> dict:
    """Compte les tags en conservant l'ordre fourni et les bornes du gate."""
    tagged = []
    for comment in pr_data.get("comments") or []:
        login = author_login(comment)
        if login in bot_logins:
            continue
        body = (comment.get("body") or "").strip()
        when = ts(comment.get("createdAt"))
        if not body or when is None or when > cutoff:
            continue
        first = next((line.strip() for line in body.splitlines() if line.strip()), "")
        match = comment_tag_re.match(first)
        if match:
            tagged.append((match.group(1), login, when, first))
    best_run, best_authors, best_at, best_line = 0, "", None, ""
    run, authors = 0, []
    for tag, login, when, first in tagged:
        if tag == "ACTION":
            run, authors = 0, []
            continue
        if tag != "DIAG":
            continue
        run += 1
        authors.append(login)
        if run > best_run:
            best_run, best_authors, best_at, best_line = (
                run, ", ".join(dict.fromkeys(authors)), when, first)
    return {
        "max_run": best_run,
        "authors": best_authors,
        "at": best_at.isoformat() if best_at else None,
        "line": best_line,
        "diag_count": sum(1 for tag, *_ in tagged if tag == "DIAG"),
        "action_count": sum(1 for tag, *_ in tagged if tag == "ACTION"),
    }
