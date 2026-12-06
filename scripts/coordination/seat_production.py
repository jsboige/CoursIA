#!/usr/bin/env python3
"""Production par siege sur une fenetre glissante -- la vue que le mainteneur demande.

Demande du mainteneur (2026-12-03) : « tu devrais avoir un organe qui te donne
la production de chaque siege (en PRs ouvertes et livrees pour les workers, en
reviews et audits pour les bots, en dossiers pour l'adjoint et les secretaires
etc.) ».

Les organes voisins ne couvrent chacun qu'une face :
  - ``scripts/coordination/coordination_budget.py`` compte les grains FUSIONNES par lane ;
  - ``scripts/coordination/review_coverage.py`` cherche les PRs SANS review ;
  - ``scripts/coordination/claims_sans_avancee.py`` cherche les claims immobiles.
Celui-ci met les quatre metiers dans un seul tableau, un siege par ligne :

  - **PRs ouvertes** dans la fenetre (``createdAt``), dont encore ouvertes ;
  - **PRs fusionnees** dans la fenetre (``mergedAt``, quelle que soit leur date
    d'ouverture) -- c'est la livraison ;
  - **reviews** postees dans la fenetre (APPROVED / CHANGES_REQUESTED /
    COMMENTED) ;
  - **commentaires** d'issue ou de PR postes dans la fenetre, ventiles par
    marqueur de premiere ligne : claims, dossiers (``*PREFLIGHT*``,
    ``*DOSSIER*``, ``*VERIFIED*``, ``LOT*``), verdicts ``[Hermes]``, autres.

Attribution -- jamais devinee, toujours nommee :
  - une PR va a la lane de son tag ``Grain:`` (lecteur unique
    ``grain_tag.parse_grain_tag``), sinon a la ligne ``Lane:`` du body, sinon
    au prefixe de branche (``wt/vibe-relay`` = bonus Vibe, ``codex/`` = cloud
    OpenAI, ``claude/`` = cloud Anthropic), sinon a l'auteur Copilot, sinon
    ``non-attribue:<login>`` ;
  - un commentaire ou une review va a la ligne ``Lane:`` (la derniere du corps :
    c'est le siege qui POSTE, meme quand il pose un claim au nom d'une autre
    lane), sinon ``[Hermes]`` en tete, sinon la lane de la premiere ligne, sinon
    le login (``bot:<login>`` pour un compte ``[bot]``).

Limites nommees : un siege qui ne signe ni ``Grain:`` ni ``Lane:`` tombe sous
son login partage (``login:jsboige``) ; zero dans une colonne veut dire « aucune
trace signee dans la fenetre », pas « aucun cycle execute ». L'organe MESURE :
il n'envoie rien, ne commente rien.

Usage :
    python scripts/coordination/seat_production.py                # 24 h, markdown
    python scripts/coordination/seat_production.py --hours 12 --json
    python scripts/coordination/seat_production.py --expect myia-po-2024:CoursIA,myia-po-2027:CoursIA-2
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections import Counter, defaultdict
from datetime import datetime, timedelta, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from grain_tag import extract_lane, parse_grain_tag  # noqa: E402

REPO = "jsboige/CoursIA"

# Etiquettes de role, pour la lecture seulement : un siege absent de la table
# n'est ni filtre ni ignore, il prend le role derive de sa forme.
ROLES = {
    "myia-ai-01:CoursIA": "coordinateur",
    "myia-po-2025:CoursIA-2": "adjoint",
    "myia-po-2028:CoursIA-3": "secretaire",
    "myia-ai-01:CoursIA-2": "lane soeur",
    "myia-po-2024:CoursIA-3": "trading",
    "myia-ai-01:vllm": "bonus nb_coder",
    "myia-po-2028:claudish": "bonus nb_coder",
    "astra:CoursIA": "cloud OpenAI",
}
ROLE_ORDER = ["worker", "coordinateur", "adjoint", "secretaire", "lane soeur",
              "trading", "App de machine", "bot", "bonus nb_coder", "bonus", "cloud OpenAI",
              "cloud", "autre"]

TRAILER_RE = re.compile(r"^\s*[\[*]*Lane\**\s*:?\s*\**\s*([A-Za-z0-9._-]+:[A-Za-z0-9._-]+)",
                        re.MULTILINE)
APP_RE = re.compile(r"^coursia-lane-(.+)$")
MARKER_RE = re.compile(r"^\s*\[([A-Za-z][A-Za-z0-9 _-]{1,40})\]")
BOT_LOGINS = {"copilot-pull-request-reviewer", "copilot-swe-agent", "github-actions",
              "dependabot", "chatgpt-codex-connector", "clusterManager-Myia"}
COPILOT_AUTHORS = {"copilot-swe-agent", "Copilot", "app/copilot-swe-agent"}


def role_of(seat: str) -> str:
    if seat in ROLES:
        return ROLES[seat]
    if seat.startswith("bot:"):
        return "bot"
    if seat.startswith("app:"):
        return "App de machine"
    if seat.startswith("bonus:"):
        return "bonus"
    if seat.startswith("cloud:"):
        return "cloud"
    if seat.startswith("myia-") and ":CoursIA" in seat:
        return "worker"
    return "autre"


def _trailer_lane(text: str) -> str | None:
    hits = TRAILER_RE.findall(text or "")
    return hits[-1].rstrip(".") if hits else None


def first_line(text: str) -> str:
    for line in (text or "").splitlines():
        if line.strip():
            return line.strip()
    return ""


def pr_seat(pr: dict) -> str:
    body = pr.get("body") or ""
    tag = parse_grain_tag(body)
    if tag and tag.get("lane"):
        return tag["lane"]
    lane = _trailer_lane(body)
    if lane:
        return lane
    head = pr.get("headRefName") or ""
    if head.startswith("wt/vibe-relay"):
        return "bonus:vibe"
    if head.startswith("codex/"):
        return "cloud:openai"
    if head.startswith("claude/"):
        return "cloud:claude"
    login = (pr.get("author") or {}).get("login") or "?"
    if login in COPILOT_AUTHORS or head.startswith("copilot/"):
        return "bonus:copilot"
    return f"non-attribue:{login}"


def text_seat(body: str, login: str) -> str:
    """Siege d'un commentaire ou d'une review : celui qui POSTE."""
    lane = _trailer_lane(body)
    if lane:
        return lane
    head = first_line(body)
    if head.lstrip("*").startswith("[Hermes]"):
        return "bot:hermes"
    if "NanoClaw" in head:
        return "bot:nanoclaw"
    lane = extract_lane(head, marker_line=head)
    if lane:
        return lane
    bare = login.removesuffix("[bot]")
    app = APP_RE.match(bare)
    if app:
        # App GitHub par MACHINE (coursia-lane-po-2025) : elle ne dit pas le workspace.
        return f"app:myia-{app.group(1)}"
    if login.endswith("[bot]") or login in BOT_LOGINS:
        return f"bot:{bare}"
    return f"login:{login}"


def comment_kind(body: str) -> str:
    head = first_line(body).lstrip("*")
    if head.startswith("[Hermes]"):
        return "hermes"
    m = MARKER_RE.match(head)
    if not m:
        return "autre"
    tag = m.group(1).upper()
    if tag.startswith("CLAIMED") or tag in {"RELEASED", "DELIVERED"}:
        return "claim"
    if ("PREFLIGHT" in tag or "DOSSIER" in tag or "VERIFIED" in tag
            or tag.startswith("LOT") or "DECISION PACK" in tag):
        return "dossier"
    if tag.startswith("OVERRIDE"):
        return "override"
    return "autre"


def aggregate(prs_created: list[dict], prs_merged: list[dict], reviews: list[dict],
              comments: list[dict], expect: list[str] | None = None) -> dict:
    rows: dict[str, Counter] = defaultdict(Counter)
    for seat in expect or []:
        rows[seat]  # noqa: B018 -- materialise les zeros attendus
    for pr in prs_created:
        seat = pr_seat(pr)
        rows[seat]["pr_ouvertes"] += 1
        if (pr.get("state") or "").upper() == "OPEN":
            rows[seat]["pr_encore_ouvertes"] += 1
    for pr in prs_merged:
        rows[pr_seat(pr)]["pr_fusionnees"] += 1
    for rv in reviews:
        seat = text_seat(rv.get("body") or "", rv.get("login") or "?")
        rows[seat]["reviews"] += 1
        state = (rv.get("state") or "").upper()
        if state == "APPROVED":
            rows[seat]["approve"] += 1
        elif state == "CHANGES_REQUESTED":
            rows[seat]["changes"] += 1
    for cm in comments:
        body = cm.get("body") or ""
        seat = text_seat(body, cm.get("login") or "?")
        rows[seat]["commentaires"] += 1
        rows[seat][comment_kind(body)] += 1
    out = {}
    for seat, c in rows.items():
        out[seat] = {"role": role_of(seat), **{k: c.get(k, 0) for k in (
            "pr_ouvertes", "pr_encore_ouvertes", "pr_fusionnees", "reviews", "approve",
            "changes", "commentaires", "claim", "dossier", "hermes", "override", "autre")}}
    return out


def render_markdown(table: dict, since: str, until: str) -> str:
    def key(item):
        seat, r = item
        role = r["role"]
        rank = ROLE_ORDER.index(role) if role in ROLE_ORDER else len(ROLE_ORDER)
        return (rank, -r["pr_fusionnees"], -r["pr_ouvertes"], -r["commentaires"], seat)

    lines = [f"Production par siege, fenetre [{since}, {until}) UTC", "",
             "| Siege | Role | PR ouvertes (dont ouvertes) | PR fusionnees | Reviews (A/CR) "
             "| Commentaires | Claims | Dossiers | Hermes | Override |",
             "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for seat, r in sorted(table.items(), key=key):
        lines.append(
            f"| {seat} | {r['role']} | {r['pr_ouvertes']} ({r['pr_encore_ouvertes']}) "
            f"| {r['pr_fusionnees']} | {r['reviews']} ({r['approve']}/{r['changes']}) "
            f"| {r['commentaires']} | {r['claim']} | {r['dossier']} | {r['hermes']} "
            f"| {r['override']} |")
    return "\n".join(lines)


# --- lecture GitHub -------------------------------------------------------

def _gh(args: list[str], attempts: int = 3) -> str:
    """Un appel gh ; une erreur reseau se rejoue (2 fois), jamais ne se tait."""
    err = ""
    for _ in range(attempts):
        res = subprocess.run(["gh", *args], capture_output=True, text=True, encoding="utf-8")
        if res.returncode == 0:
            return res.stdout
        err = res.stderr.strip()[:300]
    raise RuntimeError(f"gh {' '.join(args[:3])} : {err}")


PR_FIELDS = "number,body,author,createdAt,mergedAt,state,headRefName"


def fetch_prs(search: str) -> list[dict]:
    out = _gh(["pr", "list", "--repo", REPO, "--state", "all", "--search", search,
               "--limit", "1000", "--json", PR_FIELDS])
    return json.loads(out or "[]")


def fetch_comments(since: str) -> list[dict]:
    jq = ('.[] | select(.created_at >= "%s") | {login: .user.login, created_at, '
          'body: ((.body // "")[0:400] + "\\n" + (.body // "")[-400:])}' % since)
    out = _gh(["api", "--paginate", f"repos/{REPO}/issues/comments?since={since}&per_page=100",
               "--jq", jq])
    return [json.loads(line) for line in out.splitlines() if line.strip()]


REVIEWS_QUERY = """
query($q: String!, $after: String) {
  search(query: $q, type: ISSUE, first: 50, after: $after) {
    pageInfo { hasNextPage endCursor }
    nodes { ... on PullRequest { number
      reviews(last: 50) { nodes { author { login } state body submittedAt } } } }
  }
}"""


def fetch_reviews(since: str) -> list[dict]:
    q = f"repo:{REPO} is:pr updated:>={since[:19]}Z"
    after = None
    reviews: list[dict] = []
    for _ in range(40):
        args = ["api", "graphql", "-f", f"query={REVIEWS_QUERY}", "-f", f"q={q}"]
        if after:
            args += ["-f", f"after={after}"]
        data = json.loads(_gh(args))["data"]["search"]
        for node in data["nodes"]:
            for rv in (node.get("reviews") or {}).get("nodes") or []:
                if (rv.get("submittedAt") or "") >= since:
                    reviews.append({"login": (rv.get("author") or {}).get("login") or "?",
                                    "state": rv.get("state"), "body": rv.get("body") or "",
                                    "pr": node.get("number")})
        if not data["pageInfo"]["hasNextPage"]:
            break
        after = data["pageInfo"]["endCursor"]
    return reviews


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--hours", type=float, default=24.0)
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--expect", default="", help="sieges a afficher meme a zero (virgules)")
    ns = ap.parse_args(argv)
    now = datetime.now(timezone.utc).replace(microsecond=0)
    since_dt = now - timedelta(hours=ns.hours)
    since = since_dt.strftime("%Y-%m-%dT%H:%M:%SZ")
    until = now.strftime("%Y-%m-%dT%H:%M:%SZ")
    try:
        created = [p for p in fetch_prs(f"created:>={since}") if p["createdAt"] >= since]
        merged = [p for p in fetch_prs(f"merged:>={since}") if (p.get("mergedAt") or "") >= since]
        reviews = fetch_reviews(since)
        comments = fetch_comments(since)
    except RuntimeError as exc:
        print(f"seat_production: lecture incomplete -- {exc}", file=sys.stderr)
        return 2
    expect = [s.strip() for s in ns.expect.split(",") if s.strip()]
    table = aggregate(created, merged, reviews, comments, expect)
    if ns.json:
        print(json.dumps({"since": since, "until": until, "sieges": table,
                          "totaux": {"pr_ouvertes": len(created), "pr_fusionnees": len(merged),
                                     "reviews": len(reviews), "commentaires": len(comments)}},
                         ensure_ascii=False, indent=1))
    else:
        print(render_markdown(table, since, until))
        print(f"\nTotaux : {len(created)} PR ouvertes, {len(merged)} fusionnees, "
              f"{len(reviews)} reviews, {len(comments)} commentaires.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
