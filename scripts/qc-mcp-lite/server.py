"""
QuantConnect MCP Lite — lightweight MCP server for CoursIA workflows.

Exposes only the QC REST endpoints used in backtesting workflows:
- compile: create_compile, read_compile
- backtest: create_backtest, read_backtest, list_backtests
- project: list_projects, read_project, attach_library
- file: read_file, update_file_contents, create_file, delete_file
- charts: read_backtest_chart (writes to disk, returns series point counts)

Auth: QC_API_USER_ID + QC_API_ACCESS_TOKEN env vars.
  Uses SHA256(token:timestamp) + Basic auth + Timestamp header.
Rate limit: 10 calls/min enforced in-process.
Schema target: <5k tokens (vs ~40k for full quantconnect/mcp-server).

Usage: python server.py
Config: see docs/qc/quantconnect.md for .mcp.json setup.
"""

import base64
import hashlib
import json
import os
import time
from collections import deque
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Optional

import requests
from mcp.server.fastmcp import FastMCP

API_BASE = "https://www.quantconnect.com/api/v2"
RATE_LIMIT_WINDOW = 60
RATE_LIMIT_MAX = 10

mcp = FastMCP("qc-mcp-lite")

_call_timestamps: deque = deque()


def _get_credentials() -> tuple[str, str]:
    user_id = os.environ.get("QC_API_USER_ID", "")
    token = os.environ.get("QC_API_ACCESS_TOKEN", "")
    if not user_id or not token:
        raise ValueError(
            "QC_API_USER_ID and QC_API_ACCESS_TOKEN env vars required"
        )
    return user_id, token


def _rate_limit():
    now = time.time()
    while _call_timestamps and _call_timestamps[0] < now - RATE_LIMIT_WINDOW:
        _call_timestamps.popleft()
    if len(_call_timestamps) >= RATE_LIMIT_MAX:
        wait = _call_timestamps[0] + RATE_LIMIT_WINDOW - now + 0.1
        if wait > 0:
            time.sleep(wait)
    _call_timestamps.append(time.time())


def _auth_headers() -> dict[str, str]:
    user_id, token = _get_credentials()
    timestamp = str(int(datetime.now(timezone.utc).timestamp()))
    hashed = hashlib.sha256(f"{token}:{timestamp}".encode("utf-8")).hexdigest()
    basic = base64.b64encode(f"{user_id}:{hashed}".encode()).decode()
    return {
        "Authorization": f"Basic {basic}",
        "Timestamp": timestamp,
    }


def _api_post(path: str, data: Optional[dict] = None) -> dict:
    _rate_limit()
    resp = requests.post(
        f"{API_BASE}{path}",
        headers=_auth_headers(),
        json=data or {},
        timeout=120,
    )
    resp.raise_for_status()
    payload = resp.json()
    # QC v2 always returns HTTP 200, even on API-level failures: the body carries
    # {"success": false, "errors": [...]}. raise_for_status() does NOT catch these.
    # Without this guard, a rejected call (e.g. backtest create on a not-ready
    # compile, or a duplicate name) flows through and create_backtest returns an
    # empty backtestId with NO error text — forcing blind retries. Surface it.
    if isinstance(payload, dict) and payload.get("success") is False:
        errors = payload.get("errors") or []
        msg = "; ".join(str(e) for e in errors) or "unknown error"
        raise RuntimeError(f"QC API {path} rejected the request: {msg[:1000]}")
    return payload


def _parse_int(value: Any) -> int:
    """Parse a QC statistics string to int.

    QC statistics values are strings ('318', '1,234', '-'); '-' is the
    'not applicable' marker (a 0-trade backtest shows '-' for several fields).
    Returns 0 for None, '', '-', or anything unparseable.
    """
    if value is None:
        return 0
    text = str(value).strip().replace(",", "")
    if text in ("", "-", "nan", "NaN", "None"):
        return 0
    try:
        return int(float(text))
    except (ValueError, TypeError):
        return 0


def _extract_stats(bt: dict) -> dict:
    stats = bt.get("statistics", {}) or {}
    runtime_stats = bt.get("runtimeStatistics", {}) or {}
    # Surface runtime errors so a failed backtest is diagnosable without a
    # separate raw dump (QC returns 'error' + 'stacktrace' on Runtime Error).
    error = bt.get("error") or ""
    stacktrace = bt.get("stacktrace") or ""
    # totalOrders is NOT reliably at the top level of the QC backtests/read
    # object: on completed backtests it is null there. The authoritative count
    # lives in statistics['Total Orders'] (a string like '318'). The top-level
    # field is only used as a fallback for summary/list responses that omit the
    # statistics dict. Without this, a real strategy that placed 318 orders is
    # reported as totalOrders=0 and falsely diagnosed as 'never traded'.
    total_orders_raw = stats.get("Total Orders")
    if total_orders_raw not in (None, "", "-"):
        total_orders = _parse_int(total_orders_raw)
    else:
        total_orders = bt.get("totalOrders") or 0
    result = {
        "backtestId": bt.get("backtestId", ""),
        "name": bt.get("name", ""),
        "status": bt.get("status", ""),
        "created": bt.get("created", ""),
        "completed": bt.get("completed", ""),
        "tradeableDates": bt.get("tradeableDates", 0),
        "totalOrders": total_orders,
        "equity": bt.get("equity", {}),
        "statistics": {
            "sharpeRatio": stats.get("Sharpe Ratio", "-"),
            "compoundingAnnualReturn": stats.get("Compounding Annual Return", "-"),
            "drawdown": stats.get("Drawdown", "-"),
            # QC's statistics dict keys net profit as 'Net Profit' (a
            # percentage like '76.088%'), NOT 'Total Net Profit' — the latter
            # is a runtimeStatistics label and never appears in statistics.
            "totalNetProfit": stats.get("Net Profit", "-"),
            "probabilisticSharpeRatio": stats.get(
                "Probabilistic Sharpe Ratio", "-"
            ),
        },
        "progress": bt.get("progress", 0),
    }
    # Surface the dollar-denominated net profit from runtimeStatistics (e.g.
    # '$59,745.60') alongside the percentage figure in statistics — useful for
    # diagnosis and disambiguates the '%' return from an absolute PnL.
    runtime_profit = runtime_stats.get("Net Profit")
    if runtime_profit:
        result["statistics"]["netProfitAbsolute"] = runtime_profit
    # Custom runtime statistics (SetRuntimeStatistic) carry instrumented
    # counters — e.g. the #19455 stop-exit proof, or the #19837 'Trainings'
    # tallies. Dropping them forced a raw dump or a browser fallback; pass
    # the dict through verbatim (QC values are display strings).
    if runtime_stats:
        result["runtimeStatistics"] = runtime_stats
    if error or stacktrace:
        # 'error' and 'stacktrace' are often identical; keep both but cap size.
        result["error"] = error[:1200]
        result["stacktrace"] = stacktrace[:1200]
    return result


# ─── Compile ──────────────────────────────────────────────────────────


@mcp.tool()
def create_compile(project_id: int) -> dict:
    """Create a compile job for a QC project. Returns compileId."""
    data = _api_post("/compile/create", {"projectId": project_id})
    return {
        "compileId": data.get("compileId", ""),
        "state": data.get("state", ""),
        "projectId": project_id,
    }


@mcp.tool()
def read_compile(project_id: int, compile_id: str) -> dict:
    """Read compile job status and results."""
    data = _api_post(
        f"/compile/read",
        {"projectId": project_id, "compileId": compile_id},
    )
    return {
        "compileId": compile_id,
        "state": data.get("state", ""),
        "errors": data.get("errors", []),
        "projectId": project_id,
    }


# ─── Backtest ─────────────────────────────────────────────────────────


@mcp.tool()
def create_backtest(
    project_id: int,
    compile_id: str,
    backtest_name: str,
    parameters: Optional[dict] = None,
) -> dict:
    """Create a backtest from a compiled project. Returns backtestId."""
    body: dict[str, Any] = {
        "projectId": project_id,
        "compileId": compile_id,
        "backtestName": backtest_name,
    }
    if parameters:
        body["parameters"] = parameters
    data = _api_post("/backtests/create", body)
    bt = data.get("backtest", data)
    return {
        "backtestId": bt.get("backtestId", data.get("backtestId", "")),
        "projectId": project_id,
        "status": bt.get("status", data.get("status", "")),
    }


@mcp.tool()
def read_backtest(project_id: int, backtest_id: str) -> dict:
    """Read backtest results including Sharpe, CAGR, MaxDD."""
    data = _api_post(
        "/backtests/read",
        {"projectId": project_id, "backtestId": backtest_id},
    )
    bt = data.get("backtest", data)
    return _extract_stats(bt)


@mcp.tool()
def list_backtests(project_id: int) -> dict:
    """List all backtests for a project."""
    data = _api_post(
        "/backtests/list",
        {"projectId": project_id, "includeStatistics": False},
    )
    backtests = data.get("backtests", [])
    return {
        "count": len(backtests),
        "backtests": [
            {
                "backtestId": bt.get("backtestId", ""),
                "name": bt.get("name", ""),
                "created": bt.get("created", ""),
                "status": bt.get("status", ""),
            }
            for bt in backtests[:20]
        ],
    }


# ─── Project ──────────────────────────────────────────────────────────


@mcp.tool()
def create_project(
    name: str, language: str = "Py", organization_id: Optional[str] = None
) -> dict:
    """Create a new QC project. Returns projectId.

    ``language`` is "Py" (default) or "C#". The project is created in the
    account's default organization unless the account has a single org. Used
    to deploy local-only baseline-clone strategies (e.g. QC Strategy Library
    references like LongShortHarvest) to QC Cloud so they can be compiled and
    backtested — ``create_file`` requires an existing project.

    ``organization_id`` names the organization explicitly. It is the escape
    from a saturated default org: the personal org runs a single backtest node,
    so one wedged run makes every later ``create_backtest`` fail with "no spare
    nodes available in your cluster" — including the re-scoped relaunch of the
    very run that wedged. The field is omitted when not given, so the API keeps
    assigning its own default and existing callers are unaffected.
    """
    body: dict[str, Any] = {"name": name, "language": language}
    if organization_id:
        body["organizationId"] = organization_id
    data = _api_post("/projects/create", body)
    # QC returns {"projects": [{projectId, name, organizationId}], ...} — mirror
    # the read_project shape so callers get a consistent projectId field.
    projects = data.get("projects", [])
    proj = projects[0] if projects else {}
    return {
        "projectId": proj.get("projectId", 0),
        "name": proj.get("name", name),
        "language": language,
        "organizationId": proj.get("organizationId", ""),
    }


@mcp.tool()
def list_projects(name_contains: str = "") -> dict:
    """List all QC projects.

    The full list is fetched in one call but capped (client-side) to keep the
    response under the schema token budget. Pass ``name_contains`` to filter
    case-insensitively BEFORE the cap — needed to locate project IDs by strategy
    name when the account has many projects (the cap otherwise hides them).
    """
    data = _api_post("/projects/read")
    projects = data.get("projects", [])
    total = len(projects)
    if name_contains:
        nc = name_contains.lower()
        projects = [p for p in projects if nc in (p.get("name", "") or "").lower()]
    return {
        "count": len(projects),
        "total": total,
        "projects": [
            {
                "projectId": p.get("projectId", 0),
                "name": p.get("name", ""),
                "created": p.get("created", ""),
                "language": p.get("language", ""),
                "organizationId": p.get("organizationId", ""),
            }
            for p in projects[:30]
        ],
    }


@mcp.tool()
def read_project(project_id: int) -> dict:
    """Read a single project's details and list its files (name, size).

    The libraries attached to the project are listed too, and each file
    carries its `isLibrary` flag: those two fields are the proof that a
    shared library is attached (a green compile proves nothing — the
    compilation does not resolve library imports).
    """
    data = _api_post(
        "/projects/read",
        {"projectId": project_id},
    )
    proj = data.get("projects", [{}])[0] if data.get("projects") else data
    # /projects/read does not carry the files: listing them from it always
    # showed `files: []`, even on a project holding main.py (#18938).
    files = _api_post("/files/read", {"projectId": project_id}).get("files", [])
    return {
        "projectId": proj.get("projectId", project_id),
        "name": proj.get("name", ""),
        "description": proj.get("description", ""),
        "language": proj.get("language", ""),
        "organizationId": proj.get("organizationId", ""),
        "libraries": [
            {
                "projectId": lib.get("projectId", 0),
                "libraryName": lib.get("libraryName", ""),
                "access": lib.get("access", False),
            }
            for lib in (proj.get("libraries") or [])
        ],
        "files": [
            {
                "name": f.get("name", ""),
                "size": len(f.get("content", "")),
                "isLibrary": bool(f.get("isLibrary")),
            }
            for f in files
        ],
    }


@mcp.tool()
def attach_library(project_id: int, library_project_id: int) -> dict:
    """Attach a project as a library of another project (QC shared library).

    The library is designated by its numeric project id: QC rejects the
    library name ("Given library ID is not valid"). Cross-organization
    attachment works — the library may live in another organization than the
    consumer, and `access` then comes back true.

    The libraries already attached are read first and the new one is ADDED to
    them: the update payload carries the union, never the single new id — an
    update that carried only the new id would drop the libraries the consumer
    already had.

    Returns the libraries now attached, and the files the consumer sees with
    `isLibrary: true` — the proof of attachment.
    """
    avant = _api_post("/projects/read", {"projectId": project_id})
    proj_avant = (
        avant.get("projects", [{}])[0] if avant.get("projects") else avant
    )
    deja = [
        lib.get("projectId")
        for lib in (proj_avant.get("libraries") or [])
        if lib.get("projectId")
    ]
    cibles = list(dict.fromkeys([*deja, library_project_id]))
    _api_post(
        "/projects/update",
        {"projectId": project_id, "libraries": cibles},
    )
    data = _api_post("/projects/read", {"projectId": project_id})
    proj = data.get("projects", [{}])[0] if data.get("projects") else data
    files = _api_post("/files/read", {"projectId": project_id}).get("files", [])
    return {
        "projectId": project_id,
        "libraries": [
            {
                "projectId": lib.get("projectId", 0),
                "libraryName": lib.get("libraryName", ""),
                "access": lib.get("access", False),
            }
            for lib in (proj.get("libraries") or [])
        ],
        "libraryFiles": [
            f.get("name", "") for f in files if f.get("isLibrary")
        ],
    }


# ─── File ─────────────────────────────────────────────────────────────


@mcp.tool()
def read_file(project_id: int, name: Optional[str] = None) -> dict:
    """Read file(s) from a project. If name is omitted, returns all files."""
    body: dict[str, Any] = {"projectId": project_id}
    if name:
        body["name"] = name
    data = _api_post("/files/read", body)
    files = data.get("files", [])
    if name and files:
        return {
            "name": files[0].get("name", name),
            "content": files[0].get("content", ""),
        }
    return {
        "count": len(files),
        "files": [
            {"name": f.get("name", ""), "size": len(f.get("content", ""))}
            for f in files
        ],
    }


@mcp.tool()
def update_file_contents(project_id: int, name: str, content: str) -> dict:
    """Update a file's contents in a project."""
    data = _api_post(
        "/files/update",
        {"projectId": project_id, "name": name, "content": content},
    )
    return {"success": data.get("success", True), "name": name}


@mcp.tool()
def create_file(project_id: int, name: str, content: str = "") -> dict:
    """Create a new file in a project."""
    data = _api_post(
        "/files/create",
        {"projectId": project_id, "name": name, "content": content},
    )
    return {"success": data.get("success", True), "name": name}


@mcp.tool()
def delete_file(project_id: int, name: str) -> dict:
    """Delete a file from a project.

    Used to drop a local copy of a shared module once the library is
    attached — the consumer then reads the single source. `name` is the path
    as listed by `read_file`: a file in a subfolder keeps its `folder/name`
    form.
    """
    data = _api_post(
        "/files/delete",
        {"projectId": project_id, "name": name},
    )
    return {"success": data.get("success", True), "name": name}


# ─── Backtest charts ──────────────────────────────────────────────────

CHART_POLL_ATTEMPTS = 20
CHART_POLL_WAIT = 3.0


@mcp.tool()
def read_backtest_chart(
    project_id: int,
    backtest_id: str,
    name: str,
    start: int,
    end: int,
    out_path: str,
    count: int = 100,
) -> dict:
    """Write one backtest chart (e.g. "Strategy Equity", or a custom chart) to a JSON file.

    `start` and `end` are Unix timestamps; `count` is the number of points
    requested. Returns the path, and per series its point count and first and
    last timestamps, never the values: a daily series over 20 years must not
    transit through the agent's context. QC answers `status: loading` while it
    builds the chart; the request is repeated a bounded number of times.
    """
    body = {"projectId": project_id, "backtestId": backtest_id, "name": name,
            "count": count, "start": start, "end": end}
    data = _api_post("/backtests/chart/read", body)
    for _ in range(CHART_POLL_ATTEMPTS):
        if "chart" in data:
            break
        time.sleep(CHART_POLL_WAIT)
        data = _api_post("/backtests/chart/read", body)
    chart = data.get("chart")
    if chart is None:
        raise TimeoutError(
            f"chart {name!r} still {data.get('status', 'missing')} "
            f"after {CHART_POLL_ATTEMPTS} polls"
        )
    path = Path(out_path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(chart), encoding="utf-8")
    series = {}
    for key, s in (chart.get("series") or {}).items():
        values = s.get("values") or []
        times = [v[0] if isinstance(v, list) else v.get("x") for v in values if v]
        series[key] = {"points": len(values),
                       "first": times[0] if times else None,
                       "last": times[-1] if times else None}
    return {"path": str(path), "name": chart.get("name", name), "series": series}


# ─── Entry point ──────────────────────────────────────────────────────

if __name__ == "__main__":
    mcp.run(transport="stdio")
