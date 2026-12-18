#!/usr/bin/env python3
"""Flux de production par lane, sans modele ni appels hors sources mesurees.

La recherche GitHub est bornee a trois appels GraphQL par execution. Les lanes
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
MAX_GRAPHQL_CALLS = 3
MAX_MARKDOWN_LANES = 49
#: `gh` est un binaire console. Sous `pythonw.exe` (tache planifiee, sans
#: console), chaque appel ouvre sa propre fenetre clignotante : le drapeau
#: `CREATE_NO_WINDOW` la supprime. Valeur neutre hors Windows (0).
CREATE_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)

PR_SEARCH_QUERY = """
query($q: String!, $after: String) {
  search(query: $q, type: ISSUE, first: 100, after: $after) {
    pageInfo { hasNextPage endCursor }
    nodes {
      ... on PullRequest {
        number body state createdAt mergedAt headRefName
        author { login }
      }
    }
  }
}
"""


def parse_utc(value: str) -> datetime:
    """Parse un horodatage ISO-8601 en UTC, en acceptant le suffixe Z."""
    parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
    if parsed.tzinfo is None:
        raise ValueError(f"horodatage sans fuseau : {value}")
    return parsed.astimezone(timezone.utc)


def fetch_recent_prs(now: datetime, runner=subprocess.run) -> tuple[list[dict[str, Any]], int]:
    """Lit les PRs mises a jour en 24 h, avec un plafond strict de 3 requetes."""
    cutoff = (now - timedelta(hours=24)).strftime("%Y-%m-%dT%H:%M:%SZ")
    search = f"repo:{REPO} is:pr updated:>={cutoff}"
    after: str | None = None
    calls = 0
    prs: list[dict[str, Any]] = []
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
        prs.extend(nodes)
        page = connection.get("pageInfo") or {}
        if not isinstance(page, dict):
            raise RuntimeError("reponse GraphQL pageInfo invalide")
        if not page.get("hasNextPage"):
            return prs, calls
        after = page.get("endCursor")
        if not after:
            raise RuntimeError("pagination GraphQL incomplete : endCursor absent")
    raise RuntimeError(f"resultats GitHub depassent le plafond de {MAX_GRAPHQL_CALLS} appels; flux non publie")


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


def _aggregate_markdown_row(lanes: list[tuple[str, dict[str, Any]]], hub_fresh: bool,
                            activity_threshold: int) -> dict[str, Any]:
    """Agrege une famille de lignes uniquement pour le rendu Markdown."""
    windows = {
        f"{hours}h": {
            key: sum(row["prs"][f"{hours}h"][key] for _, row in lanes)
            for key in ("created", "opened", "merged")
        }
        for hours in WINDOWS_HOURS
    }
    requests = {}
    for hours in WINDOWS_HOURS:
        values = [row["hub_requests"][f"{hours}h"] for _, row in lanes]
        requests[f"{hours}h"] = sum(values) if all(value is not None for value in values) else None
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
    elif requests["6h"] is None:
        status = "INCONNU"
    elif requests["6h"] > activity_threshold:
        status = "A VIDE"
    elif any(row["status_reason"] == "hub_cutover_window" for _, row in lanes):
        status = "INCONNU"
    else:
        status = "SILENCIEUX"
    cutovers = sorted({window for _, row in lanes for window in row["hub_cutover_windows"]})
    return {
        "role": "sessions cloud" if "cloud" in lanes[0][0] or "mcode-cloud" in lanes[0][0] else "sièges éphémères",
        "status": status,
        "prs": windows,
        "hub_requests": requests,
        "hub_output_tokens_6h": output_tokens_6h,
        "last_pr_observed_at": last_pr_observed_at,
        "hub_cutover_windows": cutovers,
        "seat_count": len(lanes),
    }


def _markdown_entries(rows: dict[str, Any], hub_fresh: bool,
                      activity_threshold: int) -> list[tuple[str, dict[str, Any]]]:
    """Compresse les familles volatiles sans retirer les travailleurs visibles."""
    families: dict[str, list[tuple[str, dict[str, Any]]]] = {}
    entries: list[tuple[str, dict[str, Any]]] = []
    for lane, row in sorted(rows.items()):
        family = _ephemeral_family(lane)
        if family:
            families.setdefault(family, []).append((lane, row))
        else:
            entries.append((lane, row))
    for family, members in sorted(families.items()):
        if len(members) == 1:
            entries.extend(members)
            continue
        summary = _aggregate_markdown_row(members, hub_fresh, activity_threshold)
        entries.append((f"{family} — {len(members)} sièges", summary))
    return sorted(entries, key=lambda item: (item[0].startswith("sessions cloud"), item[0]))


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
        return {"status": "FRAIS", "reason": None, "path": str(path),
                "generated_at": generated.isoformat().replace("+00:00", "Z"),
                "age_seconds": int(age.total_seconds()), "roster_complete": data.get("roster_complete") is True,
                "lanes": lanes}
    except (OSError, json.JSONDecodeError, KeyError, TypeError, ValueError) as exc:
        return {"status": "INCONNU", "reason": f"invalide: {exc}", "path": str(path), "lanes": {}}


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


def expected_lanes(explicit: str, prs: list[dict[str, Any]], hub: dict[str, Any]) -> list[str]:
    """Combine lanes explicites, sieges canoniques, PR observees et hub frais."""
    lanes = set(seat.ROLES)
    lanes.update(KNOWN_WORKER_LANES)
    lanes.update(part.strip() for part in explicit.split(",") if part.strip())
    lanes.update(seat.pr_seat(pr) for pr in prs)
    if hub["status"] == "FRAIS":
        lanes.update(hub["lanes"])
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
    rows: dict[str, Any] = {}
    for lane in lanes:
        hub_lane = hub["lanes"].get(lane, {}) if hub["status"] == "FRAIS" else {}
        window_rows = {f"{hours}h": counts[str(hours)].get(
            lane, {"created": 0, "opened": 0, "merged": 0})
                       for hours in WINDOWS_HOURS}
        requests = {f"{hours}h": _requests_for(hub_lane, hours) for hours in WINDOWS_HOURS}
        github_activity_6h = (
            window_rows["6h"]["created"] > 0 or window_rows["6h"]["merged"] > 0
        )
        traffic_6h = requests["6h"]
        if hub["status"] != "FRAIS" or traffic_6h is None:
            status, status_reason = _github_only_status(window_rows["6h"])
        elif github_activity_6h:
            status, status_reason = "PRODUIT", "github_pr_created_or_merged"
        elif traffic_6h > activity_threshold:
            status, status_reason = "A VIDE", "hub_activity_without_pr_production"
        elif cutover_windows["6h"]:
            status, status_reason = "INCONNU", "hub_cutover_window"
        else:
            status, status_reason = "SILENCIEUX", "zero_hub_requests"
        last_pr = latest_pr_created.get(lane)
        rows[lane] = {
            "role": seat.role_of(lane), "status": status, "status_reason": status_reason,
            "prs": window_rows, "hub_requests": requests,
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
    entries = _markdown_entries(
        rows, feed["sources"]["hub"]["status"] == "FRAIS",
        feed["activity_threshold_requests_6h"],
    )
    lines = [f"Production par lane — {feed['generated_at']} UTC",
             f"Sources : GitHub {feed['sources']['github']['status']} ; hub {feed['sources']['hub']['status']}",
             f"Roster complet : {'oui' if feed['lane_roster_complete'] else 'non (lanes connues seulement)'}",
             f"Fenêtre de bascule hub : {cutover_summary}", cluster_summary,
             "", "| Lane | Rôle | État 6 h | PR créées 2/6/24 h | Encore ouvertes* | PR fusionnées 2/6/24 h | Hub req. 2/6/24 h | Tokens sortants 6 h | Dernière PR observée (UTC) | Bascule |",
             "|---|---|---|---:|---:|---:|---:|---:|---|---|"]
    for lane, row in entries[:MAX_MARKDOWN_LANES]:
        created_counts = "/".join(str(row["prs"][f"{h}h"]["created"]) for h in WINDOWS_HOURS)
        opened = "/".join(str(row["prs"][f"{h}h"]["opened"]) for h in WINDOWS_HOURS)
        merged_counts = "/".join(str(row["prs"][f"{h}h"]["merged"]) for h in WINDOWS_HOURS)
        requests = "/".join("?" if row["hub_requests"][f"{h}h"] is None else str(row["hub_requests"][f"{h}h"])
                             for h in WINDOWS_HOURS)
        output_tokens = row.get("hub_output_tokens_6h")
        output_tokens_text = "?" if output_tokens is None else str(output_tokens)
        last_pr = row.get("last_pr_observed_at") or "—"
        cutover = "/".join(row["hub_cutover_windows"]) or "—"
        lines.append(
            f"| {lane} | {row['role']} | {row['status']} | {created_counts} | {opened} | "
            f"{merged_counts} | {requests} | {output_tokens_text} | {last_pr} | {cutover} |"
        )
    omitted = len(entries) - min(len(entries), MAX_MARKDOWN_LANES)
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
