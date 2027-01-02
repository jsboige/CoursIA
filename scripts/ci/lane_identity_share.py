#!/usr/bin/env python3
"""Part du compte partagé parmi les commits de lane fusionnés (#31403, critère 2).

Le critère de sortie de #31403 : sur 7 jours, moins de 10 % des commits de
lane fusionnés portent l'identité personnelle du mainteneur. Cet organe
mesure cette part sur l'historique git, en lecture seule et sans réseau.

Ce qu'il lit, et rien d'autre :

  * un commit est **de lane** s'il porte un trailer ``Lane:`` ou un tag
    ``Grain:`` de lane ;
  * l'auteur affiché d'un commit fusionné en squash est le **compte qui a
    ouvert la PR**, pas l'identité git des commits (§7 de
    ``docs/reference/git-workflow-detail.md``) ;
  * les identités de la flotte (comptes de siège, Apps de siège) sont lues
    dans ``scripts/ci/gh_identity.py``, par ``check_lane_pr_identity.py`` :
    l'organe n'en dérive aucune.

Trois classes d'auteur, parmi les commits de lane de la base mesurée :

  * ``IDENTITE-LANE`` — compte de siège ou App de siège ;
  * ``SHARED-LOGIN``  — le compte partagé : auteur au nom du login, ou à la
                        même adresse qu'un commit signé du nom du login
                        (l'ancrage, voir ci-dessous) ;
  * ``AUTRE``         — tout le reste. Ces commits sont nommés dans la sortie
                        et ne comptent **pas** dans la part : l'organe ne les
                        attribue à personne.

**L'ancrage.** Le nom affiché du compte partagé a changé entre le 20 et le
24/12/2026 : chercher le seul nom du login rendrait un zéro faux. Le compte
est donc reconnu à son adresse, celle des commits signés du nom brut du
login dans l'historique récent (``--lookback-days``).

**Fail-closed.** Les auteurs ``AUTRE`` bornent la part : elle vaut au moins
la part mesurée, au plus la part mesurée plus la leur. La mesure est
``INCONNU``, jamais un zéro, quand ces deux bornes tombent de part et
d'autre du seuil — les auteurs non identifiés peuvent alors faire basculer
le verdict —, et quand il n'y a aucun commit de lane dans la fenêtre.

**Classes exemptées** (hors base mesurée, chacune cite sa décision). Un
commit signé par plusieurs lanes reste dans la base dès qu'une d'elles
n'est pas exemptée.

  * ``myia-ai-01:CoursIA-2`` — décision #19308, table ``EXEMPT_LANES`` de
    ``check_lane_pr_identity.py`` ;
  * les sessions cloud hors flotte (``mcode-cloud-<n>``, ``astra``) —
    exemption #17713, et décision du coordinateur du 20/12 sur #31403.

Sorties : ``0`` si la part est sous le seuil (``TENU``), ``1`` si elle
l'atteint (``NON-TENU``), ``2`` si la mesure est impossible ou non concluable
(``INCONNU``).

Usage :

    python scripts/ci/lane_identity_share.py --since 2026-12-24T00:00:00Z --until 2026-12-30T23:59:59Z
    python scripts/ci/lane_identity_share.py --last 400 --rev 07fb3d8d
    python scripts/ci/lane_identity_share.py --since 2026-12-24T00:00:00Z --json
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections import Counter
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from datetime import datetime, timedelta
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
try:  # pragma: no cover - le module est local au dépôt
    from check_lane_pr_identity import (
        EXEMPT_LANES,
        extract_lane,
        known_fleet_logins,
    )
    from gh_identity import (
        COORDINATOR_LANE_APP_LOGIN,
        SHARED_LOGIN,
    )
except ImportError as exc:  # pragma: no cover
    raise SystemExit(
        f"gh_identity ou check_lane_pr_identity introuvable ({exc}) : la "
        "mesure d'identite ne peut pas lire les identites de la flotte."
    ) from exc

VERDICT_TENU = "TENU"
VERDICT_NON_TENU = "NON-TENU"
VERDICT_INCONNU = "INCONNU"

CLASSE_LANE = "IDENTITE-LANE"
CLASSE_PARTAGE = "SHARED-LOGIN"
CLASSE_AUTRE = "AUTRE"
CLASSES = (CLASSE_LANE, CLASSE_PARTAGE, CLASSE_AUTRE)

SEUIL_DEFAUT = 10.0
LOOKBACK_DEFAUT_JOURS = 90

# Trailer `Lane: <machine[:workspace]>` (règle globale « Signature de lane »).
LANE_TRAILER_RE = re.compile(
    r"^[ \t]*Lane:[ \t]*(?P<lane>[A-Za-z0-9_.\-]+(?::[A-Za-z0-9_.\-]+)?)[ \t]*$",
    re.MULTILINE,
)

# Machines des sessions cloud hors flotte.
CLOUD_SESSION_RE = re.compile(r"^(?:mcode-cloud-\d+|astra)(?::[A-Za-z0-9_.\-]+)?$")

SEP_CHAMP = "\x1f"
SEP_ENREG = "\x00"
FMT_COMMIT = "%H%x1f%cI%x1f%an%x1f%ae%x1f%B"
FMT_ANCRAGE = "%an%x1f%ae"


@dataclass(frozen=True)
class Commit:
    """Un commit lu : auteur affiché, date de fusion, lanes qui le signent."""

    sha: str
    date: str
    auteur: str
    adresse: str
    lanes: tuple[str, ...]


def lanes_of(message: str) -> tuple[str, ...]:
    """Lanes distinctes qui signent un message de commit, par ordre d'apparition.

    Un trailer ``Lane:`` en tête de ligne, ou le lane du tag ``Grain:`` (lu
    par ``check_lane_pr_identity.extract_lane``, seule source de ce regex).
    """
    lanes: list[str] = [
        match.group("lane") for match in LANE_TRAILER_RE.finditer(message)
    ]
    grain = extract_lane(message) or ""
    if grain:
        lanes.append(grain)
    return tuple(dict.fromkeys(lanes))


def exempt_reason(lane: str) -> str | None:
    """Décision qui exempte une lane, ou None si la lane est mesurée."""
    if lane in EXEMPT_LANES:
        return "lane exemptée, décision #19308 (table EXEMPT_LANES)"
    if CLOUD_SESSION_RE.match(lane):
        return "session cloud hors flotte, exemption #17713"
    return None


def fleet_logins() -> frozenset[str]:
    """Identités de la flotte, en minuscules : comptes de siège, Apps de siège.

    Lues dans ``gh_identity`` par ``known_fleet_logins()``, plus l'App propre
    à la lane du coordinateur (``COORDINATOR_LANE_APP_LOGIN``).
    """
    return frozenset(known_fleet_logins()) | {COORDINATOR_LANE_APP_LOGIN.lower()}


def classify_author(
    name: str,
    address: str,
    fleet: frozenset[str],
    anchors: set[str],
    shared_names: frozenset[str] = frozenset(),
) -> str:
    """Classe d'un auteur affiché — pure, testable sans réseau."""
    lowered = name.strip().lower()
    if lowered in fleet:
        return CLASSE_LANE
    if (
        lowered == SHARED_LOGIN.lower()
        or lowered in shared_names
        or address.strip().lower() in anchors
    ):
        return CLASSE_PARTAGE
    return CLASSE_AUTRE


def parse_commits(records: Iterable[str]) -> list[Commit]:
    """Enregistrements `git log -z --format=FMT_COMMIT` -> commits."""
    commits: list[Commit] = []
    for record in records:
        fields = record.split(SEP_CHAMP)
        if len(fields) < 5:
            raise ValueError(f"enregistrement git illisible : {record[:80]!r}")
        commits.append(
            Commit(
                sha=fields[0],
                date=fields[1],
                auteur=fields[2],
                adresse=fields[3],
                lanes=lanes_of(SEP_CHAMP.join(fields[4:])),
            )
        )
    return commits


def _git_log(repo: str, rev: str, fmt: str, options: Sequence[str] = ()) -> list[str]:
    """Enregistrements d'un `git log`, découpés sur le séparateur NUL."""
    command = ["git", "-C", repo, "log", "-z", f"--format={fmt}", rev, *options]
    proc = subprocess.run(command, capture_output=True, check=False)
    if proc.returncode != 0:
        raise OSError(
            f"{' '.join(command)} : rc={proc.returncode} "
            f"{proc.stderr.decode('utf-8', 'replace').strip()[:200]}"
        )
    raw = proc.stdout.decode("utf-8", "replace")
    return [record for record in raw.split(SEP_ENREG) if record.strip()]


def _rev_parse(repo: str, rev: str) -> str:
    proc = subprocess.run(
        ["git", "-C", repo, "rev-parse", rev], capture_output=True, check=False
    )
    if proc.returncode != 0:
        raise OSError(
            f"git rev-parse {rev} : rc={proc.returncode} "
            f"{proc.stderr.decode('utf-8', 'replace').strip()[:200]}"
        )
    return proc.stdout.decode("utf-8", "replace").strip()


def load_commits(
    repo: str,
    rev: str,
    since: str | None = None,
    until: str | None = None,
    last: int | None = None,
) -> list[Commit]:
    """Commits de `rev` : les `last` plus récents, ou ceux d'une fenêtre de dates.

    `--since` / `--until` portent sur la date du committer, c'est-à-dire la
    date de fusion d'un commit squash.
    """
    options: list[str] = []
    if last is not None:
        options.append(f"-{last}")
    if since:
        options.append(f"--since={since}")
    if until:
        options.append(f"--until={until}")
    return parse_commits(_git_log(repo, rev, FMT_COMMIT, options))


def anchor_window(commits: Sequence[Commit], lookback_days: int) -> tuple[str, str]:
    """Fenêtre de recherche de l'ancrage : `lookback_days` avant le commit le plus récent."""
    newest = max(
        datetime.fromisoformat(commit.date.replace("Z", "+00:00")) for commit in commits
    )
    return (newest - timedelta(days=lookback_days)).isoformat(), newest.isoformat()


def load_anchor_addresses(repo: str, rev: str, since: str, until: str) -> tuple[int, set[str]]:
    """(nombre de commits d'ancrage, leurs adresses) sur la fenêtre de recul.

    Un commit d'ancrage est signé du nom brut du compte partagé. Son adresse
    est celle du compte : tout commit à la même adresse est le compte partagé.
    """
    records = _git_log(repo, rev, FMT_ANCRAGE, [f"--since={since}", f"--until={until}"])
    addresses: set[str] = set()
    count = 0
    for record in records:
        author, _, address = record.partition(SEP_CHAMP)
        if author.strip().lower() == SHARED_LOGIN.lower():
            count += 1
            if address.strip():
                addresses.add(address.strip().lower())
    return count, addresses


def measure(
    commits: Sequence[Commit],
    fleet: frozenset[str],
    anchors: set[str],
    threshold: float = SEUIL_DEFAUT,
    anchor_count: int = 0,
    shared_names: frozenset[str] = frozenset(),
) -> dict:
    """Le rapport de mesure, sous forme de dictionnaire."""
    lane_commits = [commit for commit in commits if commit.lanes]
    base = [
        commit
        for commit in lane_commits
        if not all(exempt_reason(lane) for lane in commit.lanes)
    ]
    classes = {
        commit.sha: classify_author(
            commit.auteur, commit.adresse, fleet, anchors, shared_names
        )
        for commit in base
    }
    counts = Counter(classes.values())
    size = len(base)
    part = 100.0 * counts[CLASSE_PARTAGE] / size if size else None
    part_outside = (
        100.0 * (counts[CLASSE_PARTAGE] + counts[CLASSE_AUTRE]) / size if size else None
    )
    others = Counter(
        commit.auteur for commit in base if classes[commit.sha] == CLASSE_AUTRE
    )
    multi_lane = 0
    per_lane: dict[str, Counter] = {}
    for commit in base:
        lanes = [lane for lane in commit.lanes if not exempt_reason(lane)]
        multi_lane += len(lanes) > 1
        for lane in lanes:
            per_lane.setdefault(lane, Counter())[classes[commit.sha]] += 1
    rows = []
    for lane, lane_counts in per_lane.items():
        total = sum(lane_counts[cls] for cls in CLASSES)
        rows.append(
            {
                "lane": lane,
                "commits": total,
                "identite_lane": lane_counts[CLASSE_LANE],
                "login_partage": lane_counts[CLASSE_PARTAGE],
                "autre": lane_counts[CLASSE_AUTRE],
                "part": 100.0 * lane_counts[CLASSE_PARTAGE] / total,
            }
        )
    rows.sort(key=lambda row: (-row["part"], row["lane"]))

    # La part vaut au moins `part`, au plus `part_outside` : un auteur AUTRE
    # est le compte partagé ou ne l'est pas. Le verdict est certain quand les
    # deux bornes sont du même côté du seuil ; sinon les auteurs non
    # identifiés peuvent le faire basculer, et l'organe ne conclut pas.
    reasons: list[str] = []
    if size == 0:
        verdict = VERDICT_INCONNU
        reasons.append("aucun commit de lane dans la fenêtre")
    elif part >= threshold:
        verdict = VERDICT_NON_TENU
    elif part_outside < threshold:
        verdict = VERDICT_TENU
    else:
        verdict = VERDICT_INCONNU
        reasons.append(
            f"{counts[CLASSE_AUTRE]} auteur(s) non identifié(s) "
            f"({_pct(100.0 * counts[CLASSE_AUTRE] / size)}) peuvent faire "
            f"basculer le verdict : la part est entre {_pct(part)} et "
            f"{_pct(part_outside)}, pour un seuil de {_pct(threshold)}"
        )
    if counts[CLASSE_AUTRE] and not anchors and not shared_names:
        reasons.append(
            "aucun ancrage du compte partagé : il n'est reconnu qu'à son nom "
            "brut, un nom affiché reste non identifié"
        )

    all_shared = sum(
        1
        for commit in commits
        if classify_author(commit.auteur, commit.adresse, fleet, anchors, shared_names)
        == CLASSE_PARTAGE
    )
    return {
        "verdict": verdict,
        "raisons": reasons,
        "seuil": threshold,
        "commits_lus": len(commits),
        "commits_de_lane": len(lane_commits),
        "commits_toutes_lanes_exemptees": len(lane_commits) - size,
        "base_mesuree": size,
        "commits_multi_lanes": multi_lane,
        "classes": {cls: counts[cls] for cls in CLASSES},
        "part_login_partage": part,
        "part_hors_identite_de_lane": part_outside,
        "tous_commits_sous_login_partage": all_shared,
        "ancrage": {"commits": anchor_count, "adresses": len(anchors)},
        "autres_auteurs": dict(others.most_common()),
        "lanes": rows,
        "lanes_sous_seuil": sum(1 for row in rows if row["part"] < threshold),
    }


def _pct(value: float | None) -> str:
    if value is None:
        return "n/d"
    return f"{value:.1f}".replace(".", ",") + " %"


def render_text(
    report: dict,
    rev: str,
    rev_resolu: str,
    since: str | None,
    until: str | None,
    last: int | None,
    lookback_days: int,
) -> list[str]:
    """Le rapport en lignes de texte, en français."""
    if last is not None:
        window = f"les {last} derniers commits"
    else:
        window = f"date de fusion de {since} à {until or 'maintenant'}"
    size = report["base_mesuree"]
    classes = report["classes"]

    def share(count: int) -> str:
        return _pct(100.0 * count / size) if size else "n/d"

    ancrage = report["ancrage"]
    lines = [
        f"Base : {rev} = {rev_resolu[:12]} ; fenêtre : {window}",
        "  (aucun fetch par cet organe : la révision est celle du clone)",
        f"commits lus : {report['commits_lus']}",
    ]
    lines.append(
        f"  portant un marqueur de lane (trailer Lane: ou tag Grain:) : "
        f"{report['commits_de_lane']}"
    )
    lines.append(
        f"  dont toutes les lanes sont exemptées : "
        f"{report['commits_toutes_lanes_exemptees']}"
    )
    lines.append(
        f"  base mesurée : {size} (dont signés par plusieurs lanes mesurées : "
        f"{report['commits_multi_lanes']})"
    )
    lines.append("Auteur des commits de la base :")
    lines.append(
        f"  identité de lane (compte de siège ou App de siège) : "
        f"{classes[CLASSE_LANE]} ({share(classes[CLASSE_LANE])})"
    )
    lines.append(
        f"  compte partagé : {classes[CLASSE_PARTAGE]} "
        f"({share(classes[CLASSE_PARTAGE])})"
    )
    lines.append(
        f"  autre : {classes[CLASSE_AUTRE]} ({share(classes[CLASSE_AUTRE])})"
    )
    lines.append(
        f"Ancrage du compte partagé : {ancrage['commits']} commits signés du nom "
        f"brut `{SHARED_LOGIN}` sur {lookback_days} jours, "
        f"{ancrage['adresses']} adresse(s)"
    )
    lines.append(
        "Tous commits confondus, auteur au compte partagé : "
        f"{report['tous_commits_sous_login_partage']} / {report['commits_lus']}"
    )
    lines.append(
        "Critère : part du compte partagé parmi les commits de lane fusionnés = "
        f"{_pct(report['part_login_partage'])} (seuil {_pct(report['seuil'])})"
    )
    lines.append(
        "  hors identité de lane (compte partagé et autres) : "
        f"{_pct(report['part_hors_identite_de_lane'])}"
    )
    lines.append(f"Verdict : {report['verdict']}")
    if report["autres_auteurs"]:
        rendered = ", ".join(
            f"{name} {count}" for name, count in report["autres_auteurs"].items()
        )
        lines.append(f"Auteurs non identifiés, non comptés dans la part : {rendered}")
    for reason in report["raisons"]:
        lines.append(f"  raison : {reason}")
    lines.append("Par lane (compte partagé / commits de la base) :")
    for row in report["lanes"]:
        lines.append(
            f"  {row['lane']:<52} {row['login_partage']:4d} / {row['commits']:4d} "
            f"({_pct(row['part'])})"
        )
    lines.append(
        f"lanes sous le seuil : {report['lanes_sous_seuil']} / {len(report['lanes'])}"
    )
    lines.append(
        "Classes exemptées (hors base) : "
        f"{', '.join(sorted(EXEMPT_LANES))} (décision #19308) ; sessions cloud hors "
        "flotte `mcode-cloud-<n>`, `astra` (exemption #17713)"
    )
    return lines


EXIT_CODES = {VERDICT_TENU: 0, VERDICT_NON_TENU: 1, VERDICT_INCONNU: 2}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument("--repo", default=".",
                        help="dépôt git lu (défaut : le répertoire courant)")
    parser.add_argument("--rev", default="origin/main",
                        help="révision lue (défaut : origin/main ; l'organe ne fait "
                             "aucun fetch)")
    parser.add_argument("--since", help="date de fusion de début (ISO 8601, "
                                        "suffixe Z recommandé)")
    parser.add_argument("--until", help="date de fusion de fin (ISO 8601 ; "
                                        "défaut : maintenant)")
    parser.add_argument("--last", type=int,
                        help="mesure les N derniers commits de la révision, sans "
                             "fenêtre de dates")
    parser.add_argument("--threshold", type=float, default=SEUIL_DEFAUT,
                        help="seuil en pourcentage (défaut : 10)")
    parser.add_argument("--lookback-days", type=int, default=LOOKBACK_DEFAUT_JOURS,
                        help="jours d'historique lus pour ancrer l'adresse du compte "
                             "partagé (défaut : 90)")
    parser.add_argument("--shared-name", action="append", default=[],
                        metavar="NOM",
                        help="nom affiché à compter comme compte partagé, en plus du "
                             "nom du login et de l'ancrage (répétable)")
    parser.add_argument("--json", action="store_true", help="sortie JSON")
    args = parser.parse_args(argv)
    if args.last is not None and (args.since or args.until):
        parser.error("--last s'exclut de --since et --until")
    if args.last is None and not args.since:
        parser.error("--since est requis sans --last")

    def inconnu(reason: str) -> int:
        if args.json:
            print(json.dumps({"verdict": VERDICT_INCONNU, "raisons": [reason]},
                             ensure_ascii=True, indent=2))
        else:
            print(f"INCONNU : mesure impossible ({reason}).")
        return EXIT_CODES[VERDICT_INCONNU]

    try:
        rev_resolu = _rev_parse(args.repo, args.rev)
        commits = load_commits(args.repo, args.rev, args.since, args.until, args.last)
        anchor_count, anchors = 0, set()
        if commits:
            since_anchor, until_anchor = anchor_window(commits, args.lookback_days)
            anchor_count, anchors = load_anchor_addresses(
                args.repo, args.rev, since_anchor, until_anchor
            )
    except (OSError, ValueError) as exc:
        return inconnu(str(exc))

    shared_names = frozenset(
        name.strip().lower() for name in args.shared_name if name.strip()
    )
    report = measure(commits, fleet_logins(), anchors, args.threshold, anchor_count,
                     shared_names)
    payload = {
        **report,
        "rev": args.rev,
        "rev_resolu": rev_resolu,
        "since": args.since,
        "until": args.until,
        "last": args.last,
        "lookback_days": args.lookback_days,
        "noms_partages_declares": sorted(shared_names),
    }
    if args.json:
        print(json.dumps(payload, ensure_ascii=True, indent=2))
    else:
        if hasattr(sys.stdout, "reconfigure"):  # pragma: no cover - dépend de la console
            sys.stdout.reconfigure(errors="replace")
        print("\n".join(render_text(report, args.rev, rev_resolu, args.since,
                                    args.until, args.last, args.lookback_days)))
    return EXIT_CODES[report["verdict"]]


if __name__ == "__main__":
    sys.exit(main())
