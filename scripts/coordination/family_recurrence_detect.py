"""La COUCHE DE DÉTECTION des récurrences de famille (#26364, tranche T7).

Ce module porte la partie PURE de l'organe
scripts/coordination/detect_family_recurrence.py : il reçoit des issues et
des noms d'organes déjà lus et rend des structures (clés de famille, hôte,
récurrences, table de consolidation). L'organe mesure (gh, disque, horloge),
ce module décide.

Le module est PUR : aucune lecture de fichier, aucun appel réseau, aucune
écriture, aucun code de sortie, aucune lecture de l'horloge, aucune
journalisation, aucun print. L'horodatage courant est TOUJOURS fourni par
l'appelant (paramètre now de detect, fallback de _parse_ts). Il n'importe
jamais l'organe : la flèche est à sens unique.
"""
from __future__ import annotations

import re
from collections import defaultdict
from dataclasses import dataclass, field
from datetime import datetime, timedelta

from issue_containers import looks_container


#: ``MyIA.AI.Notebooks/<Series>/`` -- the family path of a notebook series.
_SERIES_RE = re.compile(r"MyIA\.AI\.Notebooks/([A-Za-z0-9_.-]+)")

#: A python file cited as ``path/to/name.py`` -- the organ reference.
_SCRIPT_RE = re.compile(r"\b([A-Za-z0-9_][A-Za-z0-9_./-]*\.py)\b")

#: ``[Audit #N]`` prefix -- the marker that makes an issue a PARTITION of
#: the audit campaign. The partitions are excluded from the title families
#: **by this marker**, not by the accident of their title template: 21 of
#: the 29 open partitions share the label ``Serie X -- partition Hermes``,
#: so a template-based exclusion would one day group two living pieces of
#: the same campaign. The DECISION itself stays in ``issue_containers``
#: (shared predicate); this marker is the local reading of it.
_AUDIT_MARKER_RE = re.compile(r"^\s*\[audit\s+#\d+\]", re.IGNORECASE)

#: An issue that DECLARES its parent in its preamble ("Part of #N",
#: "parent: #N", "Recurrence de #N"). The number is the filiation the
#: author claims -- folding the issue into another host would destroy it.
_DECLARED_PARENT_RE = re.compile(
    r"(?:part\s+of|parent|r[e\u00e9]currence\s+de|filiation\s+de)\s*:?\s*\**\s*#(\d+)",
    re.IGNORECASE,
)

#: The repository's convention for "this issue is ABOUT an organ": a title
#: that OPENS with "Organe" ("Organe #22910 : ..."). It is the naming used by
#: the false-positive families themselves. The word must open the title: a
#: title that merely mentions an organ in passing is not about it.
_ORGANE_WORD_RE = re.compile(r"^\s*organe\b", re.IGNORECASE)

#: Fragments removed from a title before comparing the gabarits.
_TITLE_NOISE_RES = (
    (re.compile(r"`[^`]*`"), " "),          # backticked code / paths
    (re.compile(r"\"[^\"]*\""), " "),       # quoted segments
    (re.compile(r"'[^']*'"), " "),           # quoted segments
    (re.compile(r"#[0-9]+"), " #N "),        # issue references
    (re.compile(r"\d+"), " #"),              # bare digits (partition numbers)
    (re.compile(r"[^\w#]+", re.UNICODE), " "),  # punctuation
)

#: A title shorter than this is not a gabarit.
_MIN_SKELETON_CHARS = 12


def _parse_ts(value: str, fallback: datetime) -> datetime:
    """Analyse un horodatage ISO ; fallback est rendu si la date est illisible.

    Le module est pur : il ne lit jamais l'horloge -- l'appelant fournit le
    repli (l'organe y passe son horloge).
    """
    try:
        return datetime.fromisoformat(value.replace("Z", "+00:00"))
    except Exception:  # noqa: BLE001 -- a malformed date must not kill the scan
        return fallback


@dataclass
class Issue:
    """Minimal issue record (number, title, body, labels, creation date)."""

    number: int
    title: str
    body: str
    createdAt: str
    labels: list[str] = field(default_factory=list)

    @property
    def text(self) -> str:
        return f"{self.title}\n{self.body}"

    @classmethod
    def from_gh_dict(cls, d: dict) -> "Issue":
        labels = d.get("labels") or []
        if labels and isinstance(labels[0], dict):
            labels = [l.get("name", "") for l in labels]
        return cls(
            number=int(d["number"]),
            title=(d.get("title") or "").strip(),
            body=(d.get("body") or ""),
            createdAt=d.get("createdAt") or "",
            labels=[l for l in labels if l],
        )


@dataclass
class Recurrence:
    """One issue that belongs to an already-open family."""

    issue: int
    host: int
    signal: str            # "organ" | "title"
    detail: str            # the organ basename / title skeleton
    shared: int            # how many keys the two issues share
    host_score: int        # how much the host looks like THE issue of the family
    names_family: bool     # the recurrence's TITLE names the family (organ/audit)
    group_size: int        # how many OPEN issues share the family key
    title: str
    one_line: str
    declared_parent: int | None = None

    @property
    def confidence(self) -> str:
        """``forte`` = consolidation candidate ; ``faible`` = the organ is USED.

        ``forte`` needs BOTH: a host that is about the family (its title names
        the organ, or it gathers the family) AND a recurrence that is ABOUT
        that family (its title names it, or points at a member of it).

        Four classes, published separately in the report:

          - ``forte`` -- no declared filiation: the orphan Q162 b targets ;
          - ``faible`` -- the organ is only USED by the recurrence ;
          - ``a_arbitrer`` -- a declared filiation that DIFFERS from the
            proposed host: a human decision, not a violation ;
          - ``filiation_confirmee`` -- the declared filiation IS the proposed
            host: the filiation is confirmed, so the line is neither a
            violation nor an arbitration.

        ``faible`` is the large majority of the measured pool, and it is NOT a
        queue of fold-backs: the issue cites the organ in its body because
        the organ MEASURES its work. Every per-series finishing job cites
        ``check_series_finish.py``; every per-series kernel convergence cites
        ``check_kernel_drift.py``. Those are distinct, legitimate work items
        -- folding them into one another would destroy real work.
        """
        if self.host_score >= 4 and self.names_family:
            # §3 : une filiation DECLAREE et differente de l'hote n'est pas
            # une violation : c'est un arbitrage humain. La protection ne
            # touche que la voie forte -- une recurrence « faible » (l'organe
            # est seulement utilise) reste « faible ».
            if self.declared_parent is not None:
                if self.declared_parent != self.host:
                    return "a_arbitrer"
                # §1 (review du 17:24Z) : le parent DECLARE est l'hote
                # propose -- c'est la filiation CONFIRMEE. Ni violation, ni
                # arbitrage : un troisieme etat. Sans lui, la classe bougeait
                # quand une issue TIERCE se fermait (#22827 fermee le
                # 2026-11-04T16:51Z a fait basculer #24610 de « a arbitrer »
                # en « violation nette » alors qu'elle nomme son parent).
                # Un verdict qui depend du calendrier n'est pas un verdict
                # d'organe.
                return "filiation_confirmee"
            return "forte"
        return "faible"

    def as_dict(self) -> dict:
        return {
            "issue": self.issue,
            "host": self.host,
            "signal": self.signal,
            "detail": self.detail,
            "shared": self.shared,
            "host_score": self.host_score,
            "names_family": self.names_family,
            "group_size": self.group_size,
            "confidence": self.confidence,
            "declared_parent": self.declared_parent,
            "title": self.title,
            "one_line": self.one_line,
        }


def title_skeleton(title: str) -> str:
    """The gabarit of a title: what survives when the specifics are removed."""
    text = title or ""
    for pattern, repl in _TITLE_NOISE_RES:
        text = pattern.sub(repl, text)
    return " ".join(text.lower().split())


def family_keys(issue: Issue, organs: set[str]) -> set[str]:
    """The family keys of one issue: the organ it cites, the gabarit of its title.

    The audit-partition families (``[Audit #17073] ... partition ...``) are
    deliberately NOT keys: the partitions are the LIVING STRUCTURE of an
    audit, not duplicates of each other. The directive of the maintainer
    (2026-11-01, 22h30Z) makes ``#17073`` and its partitions the pool of the
    audit corrections -- folding them into their parent would destroy the
    backlog the campaign is made of.

    The exclusion is decided by the MARKER and applies to BOTH key routes
    (organ and title): a partition is excluded **before** any key is
    produced, so it is neither a member nor a host. Excluding only the
    ``title:`` route left the partitions as hosts of the ``organ:`` families
    they cite -- measured on the real pool, 6 recurrences proposed to fold
    real work into ``#17793`` and 2 into ``#24103``.
    """
    keys: set[str] = set()
    if _is_audit_partition(issue):
        return keys  # §2 : a partition is excluded before ANY key, on both routes
    text = issue.text
    for path in set(_SCRIPT_RE.findall(text)):
        base = path.rsplit("/", 1)[-1]
        if base in organs:
            keys.add(f"organ:{base}")
    skeleton = title_skeleton(issue.title)
    if len(skeleton) >= _MIN_SKELETON_CHARS:
        keys.add(f"title:{skeleton}")
    return keys


def primary_key(issue: Issue, organs: set[str]) -> str | None:
    """The ONE family key of an issue -- the family it belongs to.

    A family must be a **partition** of the pool, not a cover: an issue that
    cites three organs belongs to exactly ONE family, otherwise the
    consolidation table counts it three times and its "host" is whichever
    group happened to score highest -- which, on the measured pool, made an
    Origami notebook issue the host of a nav-chain family.

    The key is chosen by how strong the signal is, not by the first match:

      1. an organ named in the **title** (the issue IS about that organ);
      2. an organ cited in the body (the issue touches it);
      3. the gabarit of the title (a burst of issues with the same shape).

    An audit partition returns ``None`` **before** any route: it is neither a
    member nor a host of any family. Excluding it only on the ``title:``
    route left it as the host of the ``organ:`` families it cites, and a
    partition that enumerates its brothers could then take the host role
    away from the real carrier of the family.
    """
    if _is_audit_partition(issue):
        return None  # §2 : a partition is excluded before ANY key, on both routes
    title = issue.title or ""
    cited: list[str] = []
    for path in _SCRIPT_RE.findall(issue.text):
        base = path.rsplit("/", 1)[-1]
        if base in organs and base not in cited:
            cited.append(base)
    for base in cited:
        if base.lower() in title.lower():
            return f"organ:{base}"
    if cited:
        return f"organ:{cited[0]}"
    skeleton = title_skeleton(title)
    if len(skeleton) >= _MIN_SKELETON_CHARS:
        return f"title:{skeleton}"
    return None


def supporting_keys(issue: Issue) -> set[str]:
    """The supporting signals: the notebook series the issue names.

    They NEVER make a family on their own (a series holds dozens of unrelated
    issues); they only count among the keys two issues share.
    """
    return {f"series:{s}" for s in set(_SERIES_RE.findall(issue.text))}


def _is_container(issue: Issue) -> bool:
    return looks_container(issue.title, issue.labels, issue.body)


def _is_audit_partition(issue: Issue) -> bool:
    """True when the issue is a PARTITION of an audit campaign.

    The exclusion is by MARKER (``[Audit #N]``), never by the title template:
    the partitions of a same serie share their label (``partition Hermes``),
    and a template-based exclusion would group two living pieces of the
    same campaign.
    """
    return bool(_AUDIT_MARKER_RE.match(issue.title or ""))


def declared_parent(issue: Issue) -> int | None:
    """The parent the issue DECLARES in its preamble, if any.

    "Part of #N", "parent: #N", "Recurrence de #N" -- an explicit filiation.
    A fold-back into another host would DESTROY that filiation, so the
    recurrence is reported apart ("a_arbitrer") instead of being counted as
    a violation.
    """
    head = (issue.body or "")[:1200]
    match = _DECLARED_PARENT_RE.search(head)
    if not match:
        return None
    number = int(match.group(1))
    return None if number == issue.number else number


def _names_family(issue: Issue, kind: str, detail: str,
                  group_numbers: set[int] | None = None) -> bool:
    """True when the issue is ABOUT the family -- not merely USING it.

    This is the distinction that decides whether a fold-back is legitimate:

      - an issue **about** an organ (its title names it) is a duplicate of
        the organ's family issue -- the case Q162 b targets;
      - an issue that merely **uses** the organ as a measuring tool is
        distinct work: the finishing job of the series ``NLP`` cites
        ``check_series_finish.py`` because the organ MEASURES it, and
        folding it into another series' job would destroy real work.

    The title names the family when it carries the organ's basename (with or
    without the ``.py``), or when it points at a member of the family -- the
    repo's own convention ``Organe #22910 : ...`` is exactly that.
    """
    title = (issue.title or "").lower()
    if kind == "title":
        return True  # a title gabarit is, by construction, the same for all its members
    stem = detail[:-3] if detail.endswith(".py") else detail
    if stem.lower() in title or detail.lower() in title:
        return True
    # The repository's own convention for "this issue is ABOUT an organ":
    # a title that carries the word "Organe" (e.g. "Organe #22910 : ...").
    if _ORGANE_WORD_RE.search(issue.title or ""):
        return True
    if group_numbers:
        cited = {int(n) for n in re.findall(r"#(\d+)", issue.title or "")}
        if cited & group_numbers:
            return True
    return False


def _gathered_siblings(issue: Issue, group_numbers: set[int]) -> int:
    """How many SIBLINGS of the family this issue names in its body.

    Only the siblings count. An issue that cites the issue which happens to
    be its host is not gathering its family -- it is pointing at it. The
    measure that matters is the one that says "this issue already lists its
    family": on the measured pool, #22983 ("Tapis : refondre le tirage ...
    sept issues de rustines") names the seven issues of its family and
    promises to close them when the refonte lands. It IS the family issue,
    although its title does not name the organ.
    """
    cited = {int(n) for n in re.findall(r"#(\d+)", issue.body or "")}
    return len((cited & group_numbers) - {issue.number})


def _host_rank(issue: Issue, key: str, group_numbers: set[int]) -> tuple:
    """The ranking of the candidates to HOST a family -- most significant first.

    The order is lexicographic, not additive: an additive score let a weak
    signal (a body that happens to mention two issues) outweigh the strong
    one (the issue that enumerates its family). Measured on the pool, the
    additive score made #24516 host the tape family, while #22983 -- the
    issue that literally names the seven rustines and promises to close them
    -- was only a member.

    1. the number of SIBLINGS the candidate names (an issue that gathers its
       family IS the family issue);
    2. the candidate whose TITLE names the organ;
    3. the title gabarit match;
    4. the shared container predicate;
    5. the oldest.
    """
    kind, _, detail = key.partition(":")
    title = (issue.title or "").lower()
    names_organ = 1 if (kind == "organ" and (
        detail.lower() in title
        or (detail[:-3] if detail.endswith(".py") else detail).lower() in title
        or _ORGANE_WORD_RE.search(issue.title or "")
    )) else 0
    gabarit = 1 if (kind == "title" and title_skeleton(issue.title) == detail) else 0
    container = 1 if _is_container(issue) else 0
    # The threshold matters: an issue that names ONE sibling is pointing at
    # it, not gathering its family. Two named siblings is the signal.
    gathered = _gathered_siblings(issue, group_numbers)
    if gathered < 2:
        gathered = 0
    return (-gathered, -names_organ, -gabarit, -container,
            issue.createdAt or "", issue.number)


def _host_score(issue: Issue, key: str, group_numbers: set[int] | None = None) -> int:
    """Is this issue ABOUT the family? (the ranking itself is lexicographic)

    The score answers one question -- "does this issue look like the issue of
    its family?" -- and the confidence rule reads it. It must therefore use
    the SAME criterion as the host selection: the title names the organ (or
    opens with the repository's "Organe ..." convention, or points at a
    member of the family), or the title is the family's gabarit.
    """
    kind, _, detail = key.partition(":")
    score = 0
    if _names_family(issue, kind, detail, group_numbers):
        score += 4
    if _is_container(issue):
        score += 1
    return score


def detect(
    issues: list[Issue],
    organs: set[str],
    window_days: int = 14,
    *,
    now: datetime,
) -> list[Recurrence]:
    """Report every open issue that belongs to an already-open family.

    The grouping is a **partition**: every issue has ONE primary family key,
    so a family never overlaps another one and the host of a family is the
    host of that family, not of some other group the issue happens to touch.
    """
    horizon = now - timedelta(days=window_days)

    keys_per_issue: dict[int, set[str]] = {}
    support_per_issue: dict[int, set[str]] = {}
    by_key: dict[str, list[Issue]] = defaultdict(list)
    for issue in issues:
        keys = family_keys(issue, organs)
        keys_per_issue[issue.number] = keys
        support_per_issue[issue.number] = supporting_keys(issue)
        if "candidate-delivered" in (issue.labels or []):
            continue  # delivered: a closure candidate, not a family member
        primary = primary_key(issue, organs)
        if primary:
            by_key[primary].append(issue)

    # Host per group: the issue that is ABOUT the family, else the oldest.
    host_of_group: dict[str, Issue] = {}
    for key, group in by_key.items():
        numbers = {i.number for i in group}
        host_of_group[key] = min(group, key=lambda i: _host_rank(i, key, numbers))

    # A recurrence is a RECENT issue whose host is a DIFFERENT, older issue.
    recurrences: list[Recurrence] = []
    for key, group in by_key.items():
        host = host_of_group[key]
        for issue in group:
            if issue.number == host.number:
                continue
            if _parse_ts(issue.createdAt, now) < horizon:
                continue  # not recent enough (older than the window)
            kind, _, detail = key.partition(":")
            shared = (len(keys_per_issue[issue.number] & keys_per_issue[host.number])
                      + len(support_per_issue[issue.number] & support_per_issue[host.number]))
            # §3 : un parent DECLARE et different de l'hote n'est pas une
            # violation : c'est une filiation a arbitrer. Le parent peut etre
            # ferme (les deux cites par la revue le sont) : l'arbitrage reste
            # humain, l'organe ne dit pas « violation ».
            declared = declared_parent(issue)
            recurrences.append(Recurrence(
                issue=issue.number,
                host=host.number,
                signal=kind,
                detail=detail,
                shared=shared,
                host_score=_host_score(host, key, numbers),
                names_family=_names_family(issue, kind, detail, numbers),
                group_size=len(by_key[key]),
                title=issue.title,
                one_line=f"#{issue.number} — {issue.title}",
                declared_parent=declared,
            ))
    return sorted(recurrences, key=lambda r: (r.host, r.issue))


def family_table(issues: list[Issue], organs: set[str]) -> list[dict]:
    """The consolidation table: one row per family, with its open members.

    This is the shape the coordinator asked for ("l'issue de famille retenue +
    les issues absorbables + le motif"): the host, the key that gathers the
    family, and every OPEN issue that shares it.

    Two properties make the table usable:

      - the families are **disjoint** (an issue belongs to one family);
      - an issue labelled ``candidate-delivered`` is **not** a member: it is
        already attested as delivered and awaits a closure -- folding it into
        another issue would destroy the delivery proof. It is reported apart,
        as a closure candidate.
    """
    by_key: dict[str, list[Issue]] = defaultdict(list)
    for issue in issues:
        if "candidate-delivered" in (issue.labels or []):
            continue  # delivered: a closure candidate, not a family member
        primary = primary_key(issue, organs)
        if primary:
            by_key[primary].append(issue)

    host_of_group: dict[str, Issue] = {}
    for key, group in by_key.items():
        numbers = {i.number for i in group}
        host_of_group[key] = min(group, key=lambda i: _host_rank(i, key, numbers))

    table: dict[int, dict] = {}
    for key, group in by_key.items():
        host = host_of_group[key]
        row = table.setdefault(host.number, {
            "host": host.number,
            "host_title": host.title,
            "key": key,
            "members": {},
        })
        for issue in group:
            if issue.number != host.number:
                row["members"][issue.number] = issue.title

    out = []
    for number, row in table.items():
        out.append({
            "host": number,
            "host_title": row["host_title"],
            "key": row["key"],
            "n_open": len(row["members"]) + 1,
            "members": [
                {"issue": n, "title": t} for n, t in sorted(row["members"].items())
            ],
        })
    return sorted(out, key=lambda r: (-r["n_open"], r["host"]))


def delivered_candidates(issues: list[Issue]) -> list[dict]:
    """The open issues the repo already attests as delivered.

    They are not duplication candidates: the work is done and the issue
    awaits a closure, which belongs to the coordinator, not to a fold-back.
    """
    out = []
    for issue in issues:
        if "candidate-delivered" in (issue.labels or []):
            out.append({"issue": issue.number, "title": issue.title})
    return sorted(out, key=lambda r: r["issue"])


def _pool_status(n_read: int, total: int | None) -> tuple[int | None, bool | None]:
    """(dropped, pool_complete) for a pool of ``n_read`` over ``total`` open.

    ``pool_complete`` is False as soon as ONE issue was left out: a truncated
    pool must never read as the population.
    """
    if total is None:
        return None, None
    dropped = max(0, total - n_read)
    return dropped, dropped == 0
