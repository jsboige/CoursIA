#!/usr/bin/env python3
"""Flux de production par lane, sans modele ni appels hors sources mesurees.

La recherche GitHub est bornee au plafond reel de l'API search (1000 resultats,
soit 10 pages de 100) ; au-dela, la pagination est une vraie troncature et le
flux n'est pas publie. Les lanes
sont attribuees avec les fonctions canoniques de ``seat_production``. Le flux
hub est lu depuis ``hub-traffic-latest.json``; son absence ou sa peremption
reste ``INCONNU`` et n'est jamais assimilee a zero.

Configuration :
  COURSIA_PRODUCTION_FEED_DIR : dossier de sortie (defaut GDrive de la mission)
  COURSIA_HUB_TRAFFIC_PATH    : fichier hub (defaut dans le dossier de sortie)
  COURSIA_PRODUCTION_FEED_LANES : lanes attendues, separees par des virgules

Schema hub lu : ``generated_at`` UTC et ``lanes`` (ou ``sieges``), indexe par
``machine:workspace``. Chaque lane porte ``windows`` avec les cles ``2h``,
``6h`` et ``24h``; chaque fenetre porte ``requests``, ``output_tokens``,
``providers``, ``errors`` et ``last_request``. Les champs supplementaires sont
conserves dans le JSON d'archive, pas interpretes comme preuve de trafic.

Le producteur est l'exporteur claudish ``hub-traffic/1`` (claudish#1731). Trois
regles de ce schema sont lues ici (#32472) :

* une cle dont la machine ou le workspace est inconnu du proxy (``(none)``,
  ``(unknown)``, ``unknown``) est un compartiment de trafic non attribue, pas
  une lane : il est resume a part et ne recoit jamais un des quatre etats ;
* ``coverage`` (par fenetre ``w2h``/``w6h``/``w24h``) et ``known_biases`` sont
  portes dans ``sources.hub`` ;
* une lane absente d'un hub frais n'est comptee a zero que si la fenetre est
  lue, sa machine observee et non aveugle, et qu'aucun trafic non attribue ne
  peut lui revenir; sinon son trafic reste inconnu, avec le motif.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import seat_production as seat  # noqa: E402

REPO = "jsboige/CoursIA"
WINDOWS_HOURS = (2, 6, 24)
CLUSTER_MERGE_WINDOW_HOURS = 4
CLUSTER_MERGE_FLOOR_4H = 20
PERIOD_MINUTES = 30
HUB_STALE_AFTER = timedelta(minutes=2 * PERIOD_MINUTES)
HUB_ACTIVITY_THRESHOLD = 0
# Le basculement du hub du 13/12 a coupe neuf reponses; la fenetre n'est pas
# assimilable a un silence ordinaire lorsqu'elle est encore dans les 24 h.
HUB_CUTOVERS = (datetime(2026, 12, 13, 18, 4, tzinfo=timezone.utc),)
#: Plafond reel de l'API search GitHub : 1000 resultats au plus. La page de
#: 100 impose 10 appels au maximum. Le plafond de 3 appels anterieur coupait
#: la lecture a 300 PRs : au-dela de 300 PRs mises a jour en 24 h (mesure :
#: 332 au 19/12), l'organe sortait en « flux non publie » et la production
#: devenait aveugle. Au-dela du plafond reel, la troncature est vraie : le
#: flux n'est pas publie (fail-closed inchange).
GRAPHQL_PAGE_SIZE = 100
MAX_GRAPHQL_CALLS = 10
#: Plafond de resultats que l'API search peut rendre au total.
GITHUB_SEARCH_RESULT_CEILING = GRAPHQL_PAGE_SIZE * MAX_GRAPHQL_CALLS
#: Plafond de lignes de sieges dans le tableau Markdown : le roster passe en
#: tete, au-dela ce sont les sieges de scratch qui occupent la page (#31983).
MAX_MARKDOWN_LANES = 48
#: La page se lit en moins de soixante lignes ; le budget est recalcule a chaque
#: rendu (en-tete, tableau, note et ligne de repli en consomment une part).
MAX_MARKDOWN_LINES = 59
#: Le roster de #31983 a grossi ce script (795 lignes, plafond des scripts neufs
#: : 800) : la prochaine evolution exigera la scission du module.
#: Parties de cle hub qui ne designent aucune lane. `(none)` : colonne nulle
#: (libelle de usage-query) ; `(unknown)` : workspace nul normalise par le
#: store claudish ; `unknown` : en-tete client absent (client-attribution.ts).
UNATTRIBUTED_PARTS = frozenset({"(none)", "(unknown)", "unknown", "none", ""})
#: `gh` est un binaire console. Sous `pythonw.exe` (tache planifiee, sans
#: console), chaque appel ouvre sa propre fenetre clignotante : le drapeau
#: `CREATE_NO_WINDOW` la supprime. Valeur neutre hors Windows (0).
CREATE_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)

PR_SEARCH_QUERY = f"""
query($q: String!, $after: String) {{
  search(query: $q, type: ISSUE, first: {GRAPHQL_PAGE_SIZE}, after: $after) {{
    pageInfo {{ hasNextPage endCursor }}
    nodes {{
      ... on PullRequest {{
        number body state createdAt mergedAt headRefName
        author {{ login }}
      }}
    }}
  }}
}}
"""


def parse_utc(value: str) -> datetime:
    """Parse un horodatage ISO-8601 en UTC, en acceptant le suffixe Z."""
    parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
    if parsed.tzinfo is None:
        raise ValueError(f"horodatage sans fuseau : {value}")
    return parsed.astimezone(timezone.utc)


def fetch_recent_prs(now: datetime, runner=subprocess.run) -> tuple[list[dict[str, Any]], int]:
    """Lit les PRs mises a jour en 24 h, bornees au plafond reel de l'API.

    La pagination suit les pages de l'API search jusqu'a son plafond
    (``MAX_GRAPHQL_CALLS`` appels, ``GITHUB_SEARCH_RESULT_CEILING`` resultats).
    Au-dela, la troncature est vraie : l'appel leve, le flux n'est pas publie.

    La fenetre lue est un **instantane** : elle est figee sur `now`
    (`updated:cutoff..borne`) et le tri est explicite (`sort:updated-desc`,
    les plus recentes d'abord). Une PR mise a jour pendant la pagination sort
    donc de l'instantane au lieu de remonter entre deux pages et d'echapper a
    la lecture ; le flux du cycle suivant la prendra. La deduplication par
    numero reste en filet.
    """
    cutoff = (now - timedelta(hours=24)).strftime("%Y-%m-%dT%H:%M:%SZ")
    borne = now.strftime("%Y-%m-%dT%H:%M:%SZ")
    search = f"repo:{REPO} is:pr updated:{cutoff}..{borne} sort:updated-desc"
    after: str | None = None
    calls = 0
    prs: list[dict[str, Any]] = []
    vus: set[int] = set()
    while calls < MAX_GRAPHQL_CALLS:
        command = ["gh", "api", "graphql", "-f", f"query={PR_SEARCH_QUERY}", "-f", f"q={search}"]
        if after:
            command.extend(["-F", f"after={after}"])
        result = runner(
            command,
            capture_output=True,
            text=True,
            encoding="utf-8",
            creationflags=CREATE_NO_WINDOW,
        )
        calls += 1
        if result.returncode != 0:
            raise RuntimeError(f"gh GraphQL a echoue (code {result.returncode}) : {result.stderr.strip()[:300]}")
        try:
            payload = json.loads(result.stdout)
            connection = payload["data"]["search"]
        except (json.JSONDecodeError, KeyError, TypeError) as exc:
            raise RuntimeError("reponse GraphQL incomplete ou invalide") from exc
        if not isinstance(connection, dict):
            raise RuntimeError("reponse GraphQL search invalide")
        nodes = connection.get("nodes")
        if not isinstance(nodes, list) or any(not isinstance(node, dict) for node in nodes):
            raise RuntimeError("reponse GraphQL nodes invalide")
        # L'API search classe par pertinence : le classement bouge entre deux
        # pages, une PR peut donc revenir sur la page suivante. Sans
        # deduplication, elle serait comptee deux fois dans les fenetres de
        # production. La deduplication porte sur le numero de PR.
        for node in nodes:
            number = node.get("number")
            if number is None:
                prs.append(node)
                continue
            if number in vus:
                continue
            vus.add(number)
            prs.append(node)
        page = connection.get("pageInfo") or {}
        if not isinstance(page, dict):
            raise RuntimeError("reponse GraphQL pageInfo invalide")
        if not page.get("hasNextPage"):
            return prs, calls
        after = page.get("endCursor")
        if not after:
            raise RuntimeError("pagination GraphQL incomplete : endCursor absent")
    raise RuntimeError(
        f"resultats GitHub depassent le plafond de {MAX_GRAPHQL_CALLS} appels "
        f"({GITHUB_SEARCH_RESULT_CEILING} resultats) ; flux non publie")


def _window_counts(prs: list[dict[str, Any]], now: datetime) -> dict[str, dict[str, int]]:
    """Compte les PR creees, encore ouvertes et fusionnees par horodatage."""
    counts: dict[str, dict[str, int]] = {}
    for hours in WINDOWS_HOURS:
        since = now - timedelta(hours=hours)
        counts[str(hours)] = {}
        for pr in prs:
            lane = seat.pr_seat(pr)
            row = counts[str(hours)].setdefault(lane, {"created": 0, "opened": 0, "merged": 0})
            created = pr.get("createdAt")
            if created and parse_utc(created) >= since:
                row["created"] += 1
                if (pr.get("state") or "").upper() == "OPEN":
                    row["opened"] += 1
            merged = pr.get("mergedAt")
            if merged and parse_utc(merged) >= since:
                row["merged"] += 1
    return counts


def _cluster_counts(prs: list[dict[str, Any]], counts: dict[str, dict[str, int]],
                    now: datetime) -> dict[str, Any]:
    """Agrege les fenetres de production et le plancher des fusions sur 4 h."""
    windows: dict[str, dict[str, int]] = {}
    for hours in WINDOWS_HOURS:
        lane_counts = counts[str(hours)].values()
        windows[f"{hours}h"] = {
            key: sum(row[key] for row in lane_counts)
            for key in ("created", "opened", "merged")
        }
    merge_since = now - timedelta(hours=CLUSTER_MERGE_WINDOW_HOURS)
    merged_4h = sum(
        1 for pr in prs
        if pr.get("mergedAt") and parse_utc(pr["mergedAt"]) >= merge_since
    )
    return {
        "windows": windows,
        "merged_4h": merged_4h,
        "merge_window_hours": CLUSTER_MERGE_WINDOW_HOURS,
        "merge_floor_4h": CLUSTER_MERGE_FLOOR_4H,
    }


def _github_only_status(window: dict[str, int]) -> tuple[str, str]:
    """Decrit uniquement la production PR quand le signal hub est indisponible."""
    if window["created"] or window["merged"]:
        return "ACTIF (GitHub seul)", "github_pr_created_or_merged"
    return "SILENCIEUX (GitHub seul)", "zero_github_pr_created_or_merged"


EPHEMERAL_FAMILIES = (
    (re.compile(r"^mcode-cloud-\d+:CoursIA$"), "sessions cloud (mcode-cloud-*)"),
    (re.compile(r"^cloud:[^:]+$"), "sessions cloud (cloud:*)"),
    (re.compile(r"^bonus:[^:]+$"), "sessions bonus (bonus:*)"),
    (re.compile(r"^non-attribue:[^:]+$"), "PR non attribuées (non-attribue:*)"),
    (re.compile(r"^login:[^:]+$"), "comptes de connexion (login:*)"),
)


KNOWN_WORKER_LANES = tuple(f"myia-po-{year}:CoursIA" for year in range(2023, 2029))


def _ephemeral_family(lane: str) -> str | None:
    for pattern, label in EPHEMERAL_FAMILIES:
        if pattern.fullmatch(lane):
            return label
    return None


def _traffic_cell(value: int | None, known: int | None) -> str:
    """Cellule de trafic : somme exacte, ou borne inferieure (somme connue)."""
    if value is not None:
        return str(value)
    return "?" if known is None else f"≥{known}"


def _aggregate_markdown_row(lanes: list[tuple[str, dict[str, Any]]], hub_fresh: bool,
                            activity_threshold: int, role: str | None = None) -> dict[str, Any]:
    """Agrege une famille de lignes uniquement pour le rendu Markdown."""
    windows = {
        f"{hours}h": {
            key: sum(row["prs"][f"{hours}h"][key] for _, row in lanes)
            for key in ("created", "opened", "merged")
        }
        for hours in WINDOWS_HOURS
    }
    requests: dict[str, int | None] = {}
    known_sum: dict[str, int] = {}
    for hours in WINDOWS_HOURS:
        values = [row["hub_requests"][f"{hours}h"] for _, row in lanes]
        known = [value for value in values if value is not None]
        requests[f"{hours}h"] = sum(known) if len(known) == len(values) else None
        known_sum[f"{hours}h"] = sum(known)
    token_values = [row["hub_output_tokens_6h"] for _, row in lanes]
    output_tokens_6h = (
        sum(token_values)
        if all(isinstance(value, int) and not isinstance(value, bool) for value in token_values)
        else None
    )
    last_pr_values = [row.get("last_pr_observed_at") for _, row in lanes]
    last_pr_observed_at = max((value for value in last_pr_values if value is not None), default=None)
    activity = windows["6h"]["created"] > 0 or windows["6h"]["merged"] > 0
    if not hub_fresh:
        status = "ACTIF (GitHub seul)" if activity else "SILENCIEUX (GitHub seul)"
    elif activity:
        status = "PRODUIT"
    elif known_sum["6h"] > activity_threshold:
        # Le trafic connu suffit a etablir l'etat : un membre sans mesure n'efface pas les autres.
        status = "A VIDE"
    elif requests["6h"] is None:
        status = "INCONNU"
    elif any(row["status_reason"] == "hub_cutover_window" for _, row in lanes):
        status = "INCONNU"
    else:
        status = "SILENCIEUX"
    cutovers = sorted({window for _, row in lanes for window in row["hub_cutover_windows"]})
    return {
        "role": role or ("sessions cloud" if "cloud" in lanes[0][0] or "mcode-cloud" in lanes[0][0] else "sièges éphémères"),
        "status": status,
        "prs": windows,
        "hub_requests": requests,
        "hub_requests_known_sum": known_sum,
        "hub_output_tokens_6h": output_tokens_6h,
        "last_pr_observed_at": last_pr_observed_at,
        "hub_cutover_windows": cutovers,
        "seat_count": len(lanes),
    }


def _roster_key(lane: str, row: dict[str, Any]) -> tuple[int, int, int, str]:
    """Rang de role, puis activite de la fenetre 24 h, puis nom de la lane."""
    role = seat.role_of(lane)
    rank = seat.ROLE_ORDER.index(role) if role in seat.ROLE_ORDER else len(seat.ROLE_ORDER)
    window = row["prs"]["24h"]
    return (rank, -(window["merged"] + window["created"]), -window["merged"], lane)


def _markdown_entries(rows: dict[str, Any], hub_fresh: bool, activity_threshold: int,
                      roster: list[str] | None = None) -> list[tuple[str, dict[str, Any]]]:
    """Roster d'abord, puis le reste replie en une ligne : les sieges de scratch
    poussaient les lanes ``po-*`` hors de la page (#31983)."""
    roster_set = set(roster or ())
    families: dict[str, list[tuple[str, dict[str, Any]]]] = {}
    individuals: list[tuple[str, dict[str, Any]]] = []
    for lane, row in sorted(rows.items()):
        family = _ephemeral_family(lane)
        if family:
            families.setdefault(family, []).append((lane, row))
        else:
            individuals.append((lane, row))
    roster_rows = sorted(((lane, row) for lane, row in individuals if lane in roster_set),
                         key=lambda item: _roster_key(item[0], item[1]))
    rest = [(lane, row) for lane, row in individuals if lane not in roster_set]
    entries: list[tuple[str, dict[str, Any]]] = list(roster_rows)
    if rest:
        entries.append((f"sièges hors roster — {len(rest)} sièges",
                        _aggregate_markdown_row(rest, hub_fresh, activity_threshold,
                                               role="hors roster")))
    for family, members in sorted(families.items()):
        if len(members) == 1:
            entries.extend(members)
            continue
        entries.append((f"{family} — {len(members)} sièges",
                        _aggregate_markdown_row(members, hub_fresh, activity_threshold)))
    return entries


def read_hub(path: Path, now: datetime) -> dict[str, Any]:
    """Lit le snapshot hub sans repli; renvoie son etat de fraicheur explicite."""
    if not path.is_file():
        return {"status": "INCONNU", "reason": "absent", "path": str(path), "lanes": {}}
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(data, dict):
            raise ValueError("le snapshot hub doit etre un objet")
        generated_at = data.get("generated_at")
        if not isinstance(generated_at, str):
            raise ValueError("generated_at doit etre une chaine ISO-8601")
        generated = parse_utc(generated_at)
        age = now - generated
        if age < timedelta(0) or age > HUB_STALE_AFTER:
            return {"status": "INCONNU", "reason": "perime", "path": str(path),
                    "generated_at": generated.isoformat().replace("+00:00", "Z"),
                    "age_seconds": int(age.total_seconds()), "lanes": {}}
        lanes = data.get("lanes", data.get("sieges"))
        if (not isinstance(lanes, dict)
                or any(not isinstance(name, str) or not isinstance(value, dict)
                       for name, value in lanes.items())):
            raise ValueError("le champ lanes/sieges doit associer des noms a des objets")
        schema = data.get("schema")
        biases = data.get("known_biases")
        return {"status": "FRAIS", "reason": None, "path": str(path),
                "generated_at": generated.isoformat().replace("+00:00", "Z"),
                "age_seconds": int(age.total_seconds()), "roster_complete": data.get("roster_complete") is True,
                "schema": schema if isinstance(schema, str) else None,
                "coverage": _coverage_summary(data.get("coverage")),
                "known_biases": ([item for item in biases if isinstance(item, str)]
                                 if isinstance(biases, list) else []),
                "lanes": lanes}
    except (OSError, json.JSONDecodeError, KeyError, TypeError, ValueError) as exc:
        return {"status": "INCONNU", "reason": f"invalide: {exc}", "path": str(path), "lanes": {}}


def _is_count(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool) and value >= 0


def _coverage_summary(raw: Any) -> dict[str, dict[str, Any]]:
    """Resume la couverture hub par fenetre (2h/6h/24h), sans les racines locales.

    ``hub-traffic/1`` nomme ses fenetres ``w2h``/``w6h``/``w24h``. Un champ
    absent ou mal type reste ``None`` : il ne vaut jamais couverture.

    ``blind: null`` signifie non mesure ; une liste, meme vide, est mesuree.
    Le motif eventuel est conserve sans recopier les chemins des sources.
    """
    if not isinstance(raw, dict):
        return {}
    summary: dict[str, dict[str, Any]] = {}
    for hours in WINDOWS_HOURS:
        window = raw.get(f"w{hours}h", raw.get(f"{hours}h"))
        if not isinstance(window, dict):
            continue
        blind = window.get("blind")
        fleet = window.get("fleet")
        blind_machines = None
        if isinstance(blind, list):
            names = [item.get("machine") if isinstance(item, dict) else item for item in blind]
            if all(isinstance(name, str) and name.strip() for name in names):
                blind_machines = sorted(names)
        summary[f"{hours}h"] = {
            "since": window.get("since") if isinstance(window.get("since"), str) else None,
            "until": window.get("until") if isinstance(window.get("until"), str) else None,
            "lines": window.get("lines") if _is_count(window.get("lines")) else None,
            "parse_errors": window.get("parse_errors") if _is_count(window.get("parse_errors")) else None,
            "first_ts": window.get("first_ts") if isinstance(window.get("first_ts"), str) else None,
            "last_ts": window.get("last_ts") if isinstance(window.get("last_ts"), str) else None,
            "fleet": sorted(str(item) for item in fleet) if isinstance(fleet, list) else None,
            "blind": blind_machines,
            "blind_reason": window.get("blind_reason") if isinstance(window.get("blind_reason"), str) else None,
        }
    return summary


def hub_key_parts(name: str) -> tuple[str, str]:
    """Separe une cle hub ``machine:workspace`` (workspace vide sans ``:``)."""
    machine, separator, workspace = name.partition(":")
    return machine.strip(), workspace.strip() if separator else ""


def is_unattributed_bucket(name: str) -> bool:
    """Vrai si la cle hub ne designe aucune lane (machine ou workspace inconnu)."""
    machine, workspace = hub_key_parts(name)
    return machine.lower() in UNATTRIBUTED_PARTS or workspace.lower() in UNATTRIBUTED_PARTS


def partition_hub_lanes(hub_lanes: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any]]:
    """Separe les lanes attribuees des compartiments de trafic non attribue."""
    attributed: dict[str, Any] = {}
    unattributed: dict[str, Any] = {}
    for name, value in hub_lanes.items():
        (unattributed if is_unattributed_bucket(name) else attributed)[name] = value
    return attributed, unattributed


def _absent_lane_requests(lane: str, hours: int, hub: dict[str, Any], attributed: dict[str, Any],
                          unattributed: dict[str, Any]) -> tuple[int | None, str]:
    """Trafic d'une lane absente d'un hub frais : zero mesure, ou inconnu avec motif.

    Zero seulement si la fenetre est lue sans erreur de lecture, si la machine
    de la lane est observee et non aveugle, et si aucun compartiment non
    attribue de cette machine (ni compartiment sans machine) n'a de trafic.
    Une machine est observee quand la flotte declaree la nomme hors des
    aveugles, ou, sans flotte, quand une lane attribuee de cette machine a du
    trafic dans la fenetre.
    """
    coverage = hub.get("coverage", {}).get(f"{hours}h")
    if not coverage or not coverage.get("lines") or coverage.get("parse_errors") != 0:
        return None, "hub_window_not_covered"
    machine, _workspace = hub_key_parts(lane)
    machine = machine.casefold()
    blind = coverage.get("blind")
    if blind is not None and machine in {name.casefold() for name in blind}:
        return None, "hub_machine_blind"
    for name, bucket in unattributed.items():
        bucket_machine, _ = hub_key_parts(name)
        if bucket_machine.casefold() in UNATTRIBUTED_PARTS or bucket_machine.casefold() == machine:
            value = _requests_for(bucket, hours)
            if value is None or value > 0:
                return None, "hub_traffic_unattributable"
    fleet = coverage.get("fleet") or []
    observed = (blind is not None and machine in {name.casefold() for name in fleet}) or any(
        (_requests_for(value, hours) or 0) > 0
        for name, value in attributed.items() if hub_key_parts(name)[0].casefold() == machine
    )
    if not observed:
        return None, "hub_machine_not_observed"
    return 0, "absent_from_covered_hub"


def _unattributed_summary(attributed: dict[str, Any], unattributed: dict[str, Any]) -> dict[str, Any]:
    """Resume le trafic non attribue : requetes par fenetre, part et machines sur 6 h."""
    def total(lanes: dict[str, Any], hours: int) -> int | None:
        values = [_requests_for(value, hours) for value in lanes.values()]
        return None if any(value is None for value in values) else sum(values)

    requests = {f"{hours}h": total(unattributed, hours) for hours in WINDOWS_HOURS}
    totals = {}
    for hours in WINDOWS_HOURS:
        unattributed_total = requests[f"{hours}h"]
        attributed_total = total(attributed, hours)
        totals[f"{hours}h"] = (None if unattributed_total is None or attributed_total is None
                               else unattributed_total + attributed_total)
    by_machine: dict[str, int] = {}
    for name, value in unattributed.items():
        machine = hub_key_parts(name)[0] or "(none)"
        count = _requests_for(value, 6)
        if count is not None:
            by_machine[machine] = by_machine.get(machine, 0) + count
    share = None
    if requests["6h"] is not None and totals["6h"]:
        share = round(requests["6h"] / totals["6h"], 3)
    return {
        "buckets": sorted(unattributed),
        "requests": requests,
        "hub_total_requests": totals,
        "share_6h": share,
        "by_machine_6h": dict(sorted(by_machine.items(), key=lambda item: (-item[1], item[0]))),
        "by_machine_6h_partial": requests["6h"] is None,
    }


def _requests_for(hub_lane: dict[str, Any], hours: int) -> int | None:
    windows = hub_lane.get("windows", {})
    window = windows.get(f"{hours}h", windows.get(str(hours), {})) if isinstance(windows, dict) else {}
    if not isinstance(window, dict):
        return None
    value = window.get("requests")
    return value if isinstance(value, int) and not isinstance(value, bool) and value >= 0 else None


def _output_tokens_for(hub_lane: dict[str, Any], hours: int) -> int | None:
    windows = hub_lane.get("windows", {})
    window = windows.get(f"{hours}h", windows.get(str(hours), {})) if isinstance(windows, dict) else {}
    if not isinstance(window, dict):
        return None
    value = window.get("output_tokens")
    return value if isinstance(value, int) and not isinstance(value, bool) and value >= 0 else None


def roster_lanes(explicit: str, prs: list[dict[str, Any]]) -> list[str]:
    """Sieges de la flotte : declares, explicites ou observes sur une PR ; le reste se replie."""
    lanes = set(seat.ROLES)
    lanes.update(KNOWN_WORKER_LANES)
    lanes.update(part.strip() for part in explicit.split(",") if part.strip())
    lanes.update(seat.pr_seat(pr) for pr in prs)
    return sorted(lanes)


def expected_lanes(explicit: str, prs: list[dict[str, Any]], hub: dict[str, Any]) -> list[str]:
    """Combine lanes explicites, sieges canoniques, PR observees et hub frais."""
    lanes = set(roster_lanes(explicit, prs))
    if hub["status"] == "FRAIS":
        lanes.update(partition_hub_lanes(hub["lanes"])[0])
    return sorted(lanes)


def _cutover_windows(now: datetime, hub_cutovers: tuple[datetime, ...]) -> dict[str, list[datetime]]:
    active = [cutover for cutover in hub_cutovers
              if now - timedelta(hours=24) <= cutover <= now]
    return {
        f"{hours}h": [cutover for cutover in active
                      if now - timedelta(hours=hours) <= cutover <= now]
        for hours in WINDOWS_HOURS
    }


def build_feed(now: datetime, prs: list[dict[str, Any]], hub: dict[str, Any],
               explicit_lanes: str = "", activity_threshold: int = HUB_ACTIVITY_THRESHOLD,
               hub_cutovers: tuple[datetime, ...] = HUB_CUTOVERS) -> dict[str, Any]:
    counts = _window_counts(prs, now)
    roster = roster_lanes(explicit_lanes, prs)
    lanes = expected_lanes(explicit_lanes, prs, hub)
    cutover_windows = _cutover_windows(now, hub_cutovers)
    latest_pr_created: dict[str, datetime] = {}
    for pr in prs:
        created = pr.get("createdAt")
        if not isinstance(created, str):
            continue
        lane = seat.pr_seat(pr)
        created_at = parse_utc(created)
        if created_at > latest_pr_created.get(lane, datetime.min.replace(tzinfo=timezone.utc)):
            latest_pr_created[lane] = created_at
    hub_fresh = hub["status"] == "FRAIS"
    attributed, unattributed = partition_hub_lanes(hub["lanes"]) if hub_fresh else ({}, {})
    rows: dict[str, Any] = {}
    for lane in lanes:
        present = lane in attributed
        hub_lane = attributed.get(lane, {})
        window_rows = {f"{hours}h": counts[str(hours)].get(
            lane, {"created": 0, "opened": 0, "merged": 0})
                       for hours in WINDOWS_HOURS}
        requests: dict[str, int | None] = {}
        absent_reasons: dict[str, str] = {}
        for hours in WINDOWS_HOURS:
            if hub_fresh and not present:
                requests[f"{hours}h"], absent_reasons[f"{hours}h"] = _absent_lane_requests(
                    lane, hours, hub, attributed, unattributed)
            else:
                requests[f"{hours}h"] = _requests_for(hub_lane, hours)
        github_activity_6h = (
            window_rows["6h"]["created"] > 0 or window_rows["6h"]["merged"] > 0
        )
        traffic_6h = requests["6h"]
        if not hub_fresh or traffic_6h is None:
            status, status_reason = _github_only_status(window_rows["6h"])
            # Hub frais mais lane absente : le motif dit pourquoi le hub ne tranche pas.
            status_reason = absent_reasons.get("6h", status_reason)
        elif github_activity_6h:
            status, status_reason = "PRODUIT", "github_pr_created_or_merged"
        elif traffic_6h > activity_threshold:
            status, status_reason = "A VIDE", "hub_activity_without_pr_production"
        elif cutover_windows["6h"]:
            status, status_reason = "INCONNU", "hub_cutover_window"
        else:
            status, status_reason = "SILENCIEUX", absent_reasons.get("6h", "zero_hub_requests")
        last_pr = latest_pr_created.get(lane)
        rows[lane] = {
            "role": seat.role_of(lane), "status": status, "status_reason": status_reason,
            "prs": window_rows, "hub_requests": requests,
            "hub_presence": ("present" if present else "absent") if hub_fresh else None,
            "hub_absent_reasons": absent_reasons or None,
            "last_pr_observed_at": last_pr.isoformat().replace("+00:00", "Z") if last_pr else None,
            "hub_output_tokens_6h": _output_tokens_for(hub_lane, 6),
            "hub_cutover_windows": [f"{hours}h" for hours in WINDOWS_HOURS
                                    if cutover_windows[f"{hours}h"]],
            "hub": hub_lane if hub["status"] == "FRAIS" else None,
        }
    warnings = []
    for cutover in cutover_windows["24h"]:
        warnings.append({
            "type": "hub_cutover",
            "at": cutover.isoformat().replace("+00:00", "Z"),
            "affected_windows": [f"{hours}h" for hours in WINDOWS_HOURS
                                 if cutover_windows[f"{hours}h"]],
        })
    return {
        "generated_at": now.astimezone(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z"),
        "window_hours": list(WINDOWS_HOURS), "activity_threshold_requests_6h": activity_threshold,
        "cluster": _cluster_counts(prs, counts, now),
        "measurement_warnings": warnings,
        "sources": {
            "github": {"status": "FRAIS", "queried_at": now.astimezone(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z"),
                        "age_seconds": 0, "graphql_calls": None},
            "hub": {key: value for key, value in hub.items() if key != "lanes"},
        },
        "lane_roster_complete": hub["status"] == "FRAIS" and hub.get("roster_complete") is True,
        "roster_lanes": roster,
        "hub_unattributed": _unattributed_summary(attributed, unattributed) if hub_fresh else None,
        "lanes": rows,
    }


def render_markdown(feed: dict[str, Any]) -> str:
    rows = feed["lanes"]
    warnings = feed.get("measurement_warnings", [])
    cutover_summary = "; ".join(
        f"{item['at']} ({'/'.join(item['affected_windows'])})" for item in warnings
    ) or "aucune"
    cluster = feed["cluster"]
    created = "/".join(str(cluster["windows"][f"{h}h"]["created"]) for h in WINDOWS_HOURS)
    merged = "/".join(str(cluster["windows"][f"{h}h"]["merged"]) for h in WINDOWS_HOURS)
    cluster_summary = (
        f"Cluster : PR créées 2/6/24 h {created} ; fusionnées {merged} ; "
        f"fusions 4 h {cluster['merged_4h']}/{cluster['merge_floor_4h']} (plancher)"
    )
    roster = feed.get("roster_lanes") or []
    entries = _markdown_entries(
        rows, feed["sources"]["hub"]["status"] == "FRAIS",
        feed["activity_threshold_requests_6h"], roster,
    )
    hub_source = feed["sources"]["hub"]
    hub_detail = ""
    coverage_6h = (hub_source.get("coverage") or {}).get("6h")
    if hub_source["status"] == "FRAIS":
        schema = hub_source.get("schema") or "schéma non déclaré"
        if coverage_6h:
            lines_6h = "?" if coverage_6h.get("lines") is None else coverage_6h["lines"]
            blind = coverage_6h.get("blind")
            blind_text = "non mesuré" if blind is None else (", ".join(blind) or "aucune")
            hub_detail = f" ({schema} ; 6 h : {lines_6h} lignes lues, machines aveugles : {blind_text})"
        else:
            hub_detail = f" ({schema} ; couverture non publiée)"
    lines = [f"Production par lane — {feed['generated_at']} UTC",
             f"Sources : GitHub {feed['sources']['github']['status']} ; hub {hub_source['status']}{hub_detail}",
             f"Roster complet : {'oui' if feed['lane_roster_complete'] else 'non (lanes connues seulement)'}",
             f"Fenêtre de bascule hub : {cutover_summary}", cluster_summary]
    unattributed = feed.get("hub_unattributed")
    if unattributed and unattributed["buckets"]:
        requests_6h = unattributed["requests"]["6h"]
        total_6h = unattributed["hub_total_requests"]["6h"]
        share = unattributed["share_6h"]
        share_text = "" if share is None else f" ({share * 100:.1f} %)".replace(".", ",")
        machines = ", ".join(f"{machine} {count}" for machine, count in unattributed["by_machine_6h"].items())
        if unattributed["by_machine_6h_partial"]:
            machines = f"ventilation partielle : {machines or '?'}"
        lines.append(
            f"Trafic hub non attribué 6 h : {'?' if requests_6h is None else requests_6h} req. "
            f"sur {'?' if total_6h is None else total_6h}{share_text} — {machines or 'aucune machine'} ; "
            "ces compartiments ne sont pas des lanes."
        )
    lines += ["", "| Lane | Rôle | État 6 h | PR créées 2/6/24 h | Encore ouvertes* | PR fusionnées 2/6/24 h | Hub req. 2/6/24 h | Tokens sortants 6 h | Dernière PR observée (UTC) | Bascule |",
             "|---|---|---|---:|---:|---:|---:|---:|---|---|"]
    # Budget de lignes : la page se lit en moins de soixante lignes (en-tete, tableau, note et
    # repli en consomment une part) ; le roster passe avant le reste.
    reserve = len(lines) + 2 + 1 + 1
    budget = MAX_MARKDOWN_LINES - reserve
    roster_set = set(roster)
    roster_entries = [entry for entry in entries if entry[0] in roster_set]
    other_entries = [entry for entry in entries if entry[0] not in roster_set]
    kept_other = other_entries[:max(budget, 0)]
    kept_roster = roster_entries[:max(min(budget - len(kept_other), MAX_MARKDOWN_LANES), 0)]
    omitted = ((len(roster_entries) - len(kept_roster))
               + (len(other_entries) - len(kept_other)))
    for lane, row in kept_roster + kept_other:
        created_counts = "/".join(str(row["prs"][f"{h}h"]["created"]) for h in WINDOWS_HOURS)
        opened = "/".join(str(row["prs"][f"{h}h"]["opened"]) for h in WINDOWS_HOURS)
        merged_counts = "/".join(str(row["prs"][f"{h}h"]["merged"]) for h in WINDOWS_HOURS)
        requests = "/".join(
            _traffic_cell(row["hub_requests"][f"{h}h"],
                          row.get("hub_requests_known_sum", {}).get(f"{h}h"))
            for h in WINDOWS_HOURS)
        output_tokens = row.get("hub_output_tokens_6h")
        output_tokens_text = "?" if output_tokens is None else str(output_tokens)
        last_pr = row.get("last_pr_observed_at") or "—"
        cutover = "/".join(row["hub_cutover_windows"]) or "—"
        lines.append(
            f"| {lane} | {row['role']} | {row['status']} | {created_counts} | {opened} | "
            f"{merged_counts} | {requests} | {output_tokens_text} | {last_pr} | {cutover} |"
        )
    if omitted:
        lines.append(f"{omitted} lignes de sièges supplémentaires : consulter production-latest.json.")
    lines.append("* Encore ouvertes = PR créées dans chaque fenêtre et toujours ouvertes.")
    return "\n".join(lines) + "\n"


def _atomic_write(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, temporary = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".tmp", dir=path.parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as stream:
            stream.write(content)
            stream.flush()
            os.fsync(stream.fileno())
        Path(temporary).replace(path)
    except Exception:
        try:
            Path(temporary).unlink()
        except OSError:
            pass
        raise


def write_outputs(feed: dict[str, Any], output_dir: Path) -> None:
    json_text = json.dumps(feed, ensure_ascii=False, indent=2) + "\n"
    markdown = render_markdown(feed)
    _atomic_write(output_dir / "production-latest.json", json_text)
    _atomic_write(output_dir / "production-latest.md", markdown)
    with (output_dir / "production-history.jsonl").open("a", encoding="utf-8", newline="\n") as history:
        history.write(json.dumps(feed, ensure_ascii=False, separators=(",", ":")) + "\n")
        history.flush()
        os.fsync(history.fileno())


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--output-dir", type=Path, default=Path(os.environ["COURSIA_PRODUCTION_FEED_DIR"])
                        if os.environ.get("COURSIA_PRODUCTION_FEED_DIR") else None)
    parser.add_argument("--hub-path", type=Path, default=None)
    parser.add_argument("--lanes", default=os.environ.get("COURSIA_PRODUCTION_FEED_LANES", ""))
    parser.add_argument("--activity-threshold", type=int, default=HUB_ACTIVITY_THRESHOLD)
    parser.add_argument("--dry-run", action="store_true", help="calcule le JSON sans ecrire")
    ns = parser.parse_args(argv)
    if ns.activity_threshold < 0:
        parser.error("--activity-threshold doit etre positif ou nul")
    if not ns.dry_run and ns.output_dir is None:
        parser.error("definir --output-dir ou COURSIA_PRODUCTION_FEED_DIR (aucune destination implicite)")
    hub_path = ns.hub_path
    if hub_path is None:
        configured_hub = os.environ.get("COURSIA_HUB_TRAFFIC_PATH")
        if configured_hub:
            hub_path = Path(configured_hub)
        elif ns.output_dir is not None:
            hub_path = ns.output_dir / "hub-traffic-latest.json"
        else:
            parser.error("definir --hub-path ou COURSIA_HUB_TRAFFIC_PATH pour lire le hub")
    now = datetime.now(timezone.utc).replace(microsecond=0)
    try:
        prs, graphql_calls = fetch_recent_prs(now)
        hub = read_hub(hub_path, now)
        feed = build_feed(now, prs, hub, ns.lanes, ns.activity_threshold)
        feed["sources"]["github"]["graphql_calls"] = graphql_calls
        if ns.dry_run:
            print(json.dumps(feed, ensure_ascii=False, indent=2))
        else:
            write_outputs(feed, ns.output_dir)
            print(f"Production feed ecrit ({len(feed['lanes'])} lanes, {graphql_calls} appels GraphQL, hub {hub['status']}).")
    except (OSError, RuntimeError, ValueError) as exc:
        print(f"production_feed: echec fail-closed : {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
