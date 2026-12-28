#!/usr/bin/env python3
"""Audit des filtres de chemin sur les workflows GitHub Actions.

Genere un rapport JSON + Markdown sur la couverture `pull_request.paths` /
`pull_request.paths-ignore` des workflows sous `.github/workflows/`. Detecte
les workflows sans filtre, classe par categorie (gate requis / advisory /
non-require), et signale les ajouts recents comme regression potentielle.

Issue de reference : #10600 (74 workflows, 0 filtre -> partiellement faux ;
62/72 ont deja un filtre paths/paths-ignore sur main a l'instant).

Sortie :
- JSON : `docs/audit/workflow-path-filters/audit-<sha>.json` (complet)
- Markdown : `docs/audit/workflow-path-filters/audit-<sha>.md` (resume humain)
- Last-known : `docs/audit/workflow-path-filters/latest.json` (le plus recent)

Usage :
    python scripts/notebook_tools/audit_workflow_path_filters.py --audit-dir docs/audit/workflow-path-filters
    python scripts/notebook_tools/audit_workflow_path_filters.py --check-regression <previous.json>
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import sys
from pathlib import Path
from typing import Any

import yaml


# La couche d'ANALYSE des filtres vit dans le module PUR
# workflow_path_filters_analyse.py. L'organe l'importe et re-expose ses noms :
# comportement observable inchange (tables comprises).
sys.path.insert(0, str(Path(__file__).resolve().parent))
from workflow_path_filters_analyse import (  # noqa: E402,F401
    CHECKOUT_HYGIENE_FULL_HISTORY_WORKFLOWS,
    EXEMPT_DOCUMENTED,
    REQUIRED_UNFILTERED_WORKFLOWS,
    _checkout_hygiene_fields,
    _checkout_hygiene_positive_control_verdict,
    _classify_unfiltered,
    _parse_on_key,
    _parse_paths,
    _pr_target_filter_excludes_main,
    _scan_checkout_steps,
    check_regression,
)


def audit_workflows(workflows_dir: Path) -> dict[str, Any]:
    """Parcourt `.github/workflows/*.yml` et retourne l'audit complet.

    Returns:
        dict avec :
          - workflows : liste de {name, has_pr_trigger, has_filter,
            paths_count, paths_list, classification}
          - summary : totaux filtered/unfiltered/no-pr-trigger/required-unfiltered
    """
    workflows: list[dict[str, Any]] = []

    for fname in sorted(workflows_dir.iterdir()):
        if fname.suffix not in (".yml", ".yaml"):
            continue

        try:
            content = fname.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            workflows.append(
                {
                    "name": fname.name,
                    "has_pr_trigger": False,
                    "has_filter": False,
                    "paths_count": 0,
                    "paths_list": [],
                    "classification": "unreadable",
                    "error": "cannot read file",
                }
            )
            continue

        try:
            data = yaml.safe_load(content)
        except yaml.YAMLError as e:
            workflows.append(
                {
                    "name": fname.name,
                    "has_pr_trigger": False,
                    "has_filter": False,
                    "paths_count": 0,
                    "paths_list": [],
                    "classification": "unreadable",
                    "error": f"yaml error: {e}",
                }
            )
            continue

        if not isinstance(data, dict):
            continue

        on = _parse_on_key(data)
        pr = on.get("pull_request") if on else None
        pr_target = on.get("pull_request_target") if on else None
        has_pr_trigger_any = pr is not None or pr_target is not None

        # Hygiene de checkout : calculee sur tout workflow portant un
        # checkout, independante de la dimension paths (issue #12385).
        jobs = data.get("jobs") or {}
        saw_checkout, fetch_depth_0, blob_none = _scan_checkout_steps(jobs)
        co = _checkout_hygiene_fields(
            fname.name,
            has_pr_trigger_any,
            fetch_depth_0,
            blob_none,
            CHECKOUT_HYGIENE_FULL_HISTORY_WORKFLOWS,
        )
        base = {
            "name": fname.name,
            "has_checkout_step": saw_checkout,
            "has_fetch_depth_0": fetch_depth_0,
            "has_blob_none_filter": blob_none,
            **co,
        }

        if pr is None:
            workflows.append(
                {
                    **base,
                    "has_pr_trigger": False,
                    "has_filter": False,
                    "paths_count": 0,
                    "paths_list": [],
                    "classification": "no_pr_trigger",
                }
            )
            continue

        # pr can be None (= all PRs), dict with filter, dict without filter,
        # or a list of dicts (multiple PR triggers).
        if isinstance(pr, list):
            paths_combined: list[str] = []
            for entry in pr:
                if isinstance(entry, dict):
                    paths_combined.extend(_parse_paths(entry))
            has_filter = len(paths_combined) > 0
            paths_list = paths_combined
            target_excl = any(
                _pr_target_filter_excludes_main(e) for e in pr
            )
        elif isinstance(pr, dict):
            paths_list = _parse_paths(pr)
            has_filter = len(paths_list) > 0
            target_excl = _pr_target_filter_excludes_main(pr)
        else:
            # pr is None or scalar -> all PRs, no filter
            has_filter = False
            paths_list = []
            target_excl = False

        workflows.append(
            {
                **base,
                "has_pr_trigger": True,
                "has_filter": has_filter,
                "paths_count": len(paths_list),
                "paths_list": paths_list,
                # Filtre effectif sans paths : cible != main (branches-ignore
                # ou allowlist sans main), #15165/#15962.
                "pr_target_filter_excludes_main": target_excl,
                "exempt_documented": EXEMPT_DOCUMENTED.get(fname.name),
                "classification": (
                    "filtered"
                    if has_filter
                    else (
                        "target_filtered"
                        if target_excl
                        else _classify_unfiltered(
                            fname.name,
                            REQUIRED_UNFILTERED_WORKFLOWS,
                            EXEMPT_DOCUMENTED,
                        )
                    )
                ),
            }
        )

    _eligible_reasons = {
        "conforming_blob_none",
        "excluded_full_history",
        "nonconforming_full_clone",
    }
    summary = {
        "total": len(workflows),
        "with_pr_trigger": sum(1 for w in workflows if w["has_pr_trigger"]),
        "filtered": sum(
            1 for w in workflows if w["has_pr_trigger"] and w["has_filter"]
        ),
        "unfiltered": sum(
            1
            for w in workflows
            if w["has_pr_trigger"] and not w["has_filter"]
        ),
        "unfiltered_required": sum(
            1
            for w in workflows
            if w["has_pr_trigger"]
            and not w["has_filter"]
            and w["classification"] == "required"
        ),
        "unfiltered_optional": sum(
            1
            for w in workflows
            if w["has_pr_trigger"]
            and not w["has_filter"]
            and w["classification"] == "optional"
        ),
        # Consolidation #15962 : vocabulaire du recensement autoritaire.
        # Filtre effectif = paths/paths-ignore OU cible != main ;
        # eligible = sans paths, sans filtre-par-la-base, ni required
        # ni exemption documentee (le seul deficit qui compte).
        "with_effective_filter": sum(
            1
            for w in workflows
            if w["has_pr_trigger"]
            and (
                w["has_filter"] or w.get("pr_target_filter_excludes_main")
            )
        ),
        "exempt_documented": sum(
            1
            for w in workflows
            if w["has_pr_trigger"]
            and w.get("classification") == "exempt_documented"
        ),
        "unfiltered_eligible": sum(
            1
            for w in workflows
            if w["has_pr_trigger"]
            and w["classification"] == "optional"
        ),
        "no_pr_trigger": sum(1 for w in workflows if not w["has_pr_trigger"]),
        # Hygiene checkout (issue #12385)
        "checkout_hygiene_machines": sum(
            1 for w in workflows if w["checkout_hygiene_reason"] in _eligible_reasons
        ),
        "checkout_hygiene_conforming": sum(
            1
            for w in workflows
            if w["checkout_hygiene_reason"] == "conforming_blob_none"
        ),
        "checkout_hygiene_excluded": sum(
            1
            for w in workflows
            if w["checkout_hygiene_reason"] == "excluded_full_history"
        ),
        "checkout_hygiene_nonconforming": sum(
            1 for w in workflows if w["checkout_hygiene_nonconforming"]
        ),
    }

    return {
        "generated_at": dt.datetime.now(dt.timezone.utc).isoformat(),
        "workflows_dir": str(workflows_dir),
        "summary": summary,
        "workflows": workflows,
    }


# ---------------------------------------------------------------------------
# Controle positif hygiene-checkout (issue #12385)
# ---------------------------------------------------------------------------

# Workflows volontairement non conformes (PR trigger + fetch-depth: 0 sans
# blob:none) que le detecteur DOIT flagger. Tout le reste du corpus synthetique
# doit rester conforme/exclu. Un 0 de sortie du detecteur ne suffit pas a
# prouver qu'il a regarde : ce jeu de controle le prouve.
_CHECKOUT_HYGIENE_POSITIVE_CONTROL_EXPECTED = {"bad-clone.yml", "bad-target.yml"}


def _synthetic_checkout_workflows_dir(tmp: Path) -> Path:
    """Cree un repertoire de workflows synthetique pour le controle positif.

    Cinq cas couvrent les criteres cumulatifs :
      1. bad-clone.yml    : pull_request + fetch-depth:0 sans blob:none -> NON CONFORME
      2. good-clone.yml   : pull_request + fetch-depth:0 + blob:none      -> conforme
      3. depth-1.yml      : pull_request + fetch-depth:1 -> hors scope (pas de depth 0 ;
                           le motif reel de secret-scan.yml depuis qu'il scanne en --no-git)
      4. push-only.yml    : push + fetch-depth:0, pas de trigger PR        -> hors scope
      5. bad-target.yml   : pull_request_target + fetch-depth:0 sans blob:none -> NON CONFORME

    L'exclusion (liste OPT-IN, vide depuis le retrait de secret-scan.yml le
    2026-10-26) n'a plus de cas ici : son mecanisme reste couvert par
    test_checkout_hygiene_excluded (monkeypatch), qui n'herisse pas de la
    liste reelle.
    """
    wf = tmp / "workflows"
    wf.mkdir(parents=True, exist_ok=True)
    (wf / "bad-clone.yml").write_text(
        """name: Bad Clone
on:
  pull_request:
    branches: [main]
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 0
""",
        encoding="utf-8",
    )
    (wf / "good-clone.yml").write_text(
        """name: Good Clone
on:
  pull_request:
    branches: [main]
    paths: ['**']
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 0
          filter: blob:none
""",
        encoding="utf-8",
    )
    (wf / "depth-1.yml").write_text(
        """name: Depth One
on:
  pull_request:
    branches: [main]
jobs:
  scan:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 1
""",
        encoding="utf-8",
    )
    (wf / "push-only.yml").write_text(
        """name: Push Only
on:
  push:
    branches: [main]
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 0
""",
        encoding="utf-8",
    )
    (wf / "bad-target.yml").write_text(
        """name: Bad Target
on:
  pull_request_target:
    branches: [main]
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 0
""",
        encoding="utf-8",
    )
    return wf


def _checkout_hygiene_positive_control() -> dict[str, Any]:
    """Controle positif du detecteur hygiene-checkout.

    Construit un corpus synthetique, lance le vrai detecteur dessus, et
    verifie qu'il flagge EXACTEMENT les workflows volontairement non conformes.
    Ce controle tourne dans la meme invocation que l'audit principal : un
    `checkout_hygiene_nonconforming == 0` ne suffit pas a prouver que le
    detecteur a regarde — ici on prouve qu'il sait reconnaitre un contrevenant.
    """
    import tempfile

    with tempfile.TemporaryDirectory() as tmp:
        wf = _synthetic_checkout_workflows_dir(Path(tmp))
        audit = audit_workflows(wf)
        return _checkout_hygiene_positive_control_verdict(
            audit["workflows"], _CHECKOUT_HYGIENE_POSITIVE_CONTROL_EXPECTED
        )


def write_markdown(audit: dict[str, Any], path: Path) -> None:
    """Ecrit un resume Markdown pour revue humaine."""
    s = audit["summary"]
    lines = [
        f"# Audit workflow path-filters",
        f"",
        f"**Generated** : {audit['generated_at']}",
        f"**Workflows dir** : `{audit['workflows_dir']}`",
        f"",
        f"## Summary",
        f"",
        f"| Metrique | Valeur |",
        f"|---|---|",
        f"| Total workflows | {s['total']} |",
        f"| Avec `pull_request` trigger | {s['with_pr_trigger']} |",
        f"| **Avec filtre paths/paths-ignore** | **{s['filtered']}** |",
        f"| Sans filtre | {s['unfiltered']} |",
        f"| - dont required (gates/advisories) | {s['unfiltered_required']} |",
        f"| - dont exemptions documentees | {s['exempt_documented']} |",
        f"| - dont filtre par la base (cible != main) | {s['with_effective_filter'] - s['filtered']} |",
        f"| - dont eligible (a investiguer) | {s['unfiltered_eligible']} |",
        f"| Sans `pull_request` trigger | {s['no_pr_trigger']} |",
        f"",
        f"## Sans filtre `paths`/`paths-ignore`",
        f"",
    ]

    unfiltered_required = [
        w for w in audit["workflows"] if w["classification"] == "required"
    ]
    unfiltered_optional = [
        w for w in audit["workflows"] if w["classification"] == "optional"
    ]

    if unfiltered_required:
        lines.extend(
            [
                f"### Required (gates/advisories - non-concerne par l'audit)",
                f"",
            ]
        )
        for w in unfiltered_required:
            lines.append(f"- `{w['name']}`")
        lines.append("")

    unfiltered_exempt = [
        w for w in audit["workflows"] if w["classification"] == "exempt_documented"
    ]
    if unfiltered_exempt:
        lines.extend(
            [
                f"### Exemptions documentees (decision ecrite, pas un oubli)",
                f"",
            ]
        )
        for w in unfiltered_exempt:
            ref = w.get("exempt_documented") or ""
            lines.append(f"- `{w['name']}` — {ref}")
        lines.append("")

    target_filtered = [
        w for w in audit["workflows"] if w["classification"] == "target_filtered"
    ]
    if target_filtered:
        lines.extend(
            [
                f"### Filtre par la base (cible != main, #15165)",
                f"",
            ]
        )
        for w in target_filtered:
            lines.append(f"- `{w['name']}`")
        lines.append("")

    if unfiltered_optional:
        lines.extend(
            [
                f"### Eligibles sans filtre effectif (a investiguer)",
                f"",
            ]
        )
        for w in unfiltered_optional:
            lines.append(f"- `{w['name']}`")
        lines.append("")

    lines.extend(
        [
            f"## Avec filtre `paths`/`paths-ignore`",
            f"",
            f"| Workflow | paths_count |",
            f"|---|---|",
        ]
    )
    for w in audit["workflows"]:
        if w["classification"] == "filtered":
            lines.append(f"| `{w['name']}` | {w['paths_count']} |")
    lines.append("")

    # Hygiene de checkout (issue #12385) — serialize la serie clone partiel
    s = audit["summary"]
    lines.extend(
        [
            f"## Hygiene de checkout (fetch-depth: 0 sans filter: blob:none)",
            f"",
            f"| Metrique | Valeur |",
            f"|---|---|",
            f"| Workflows PR clonant sans clone partiel | **{s.get('checkout_hygiene_nonconforming', 0)}** |",
            f"| - conformes (blob:none present) | {s.get('checkout_hygiene_conforming', 0)} |",
            f"| - exclus (clone complet necessaire) | {s.get('checkout_hygiene_excluded', 0)} |",
            f"| Machines a clone (PR trigger + fetch-depth: 0) | {s.get('checkout_hygiene_machines', 0)} |",
            f"",
            f"### Non conformes (a corriger en clone partiel)",
            f"",
        ]
    )
    nonconforming = [
        w for w in audit["workflows"] if w.get("checkout_hygiene_nonconforming")
    ]
    if nonconforming:
        for w in sorted(nonconforming, key=lambda x: x["name"]):
            lines.append(f"- `{w['name']}`")
    else:
        lines.append("_(aucun)_")
    lines.append("")

    pc = audit.get("checkout_hygiene_positive_control")
    if pc:
        lines.extend(
            [
                f"### Controle positif hygiene-checkout",
                f"",
                f"- Ran : `{pc['ran']}`",
                f"- Attendu : `{', '.join(pc['expected'])}`",
                f"- Detecte : `{', '.join(pc['detected']) or '(vide)'}`",
                f"- **{('OK' if pc['ok'] else 'FAIL')}**",
                f"",
            ]
        )

    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines), encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument(
        "--workflows-dir",
        default=".github/workflows",
        help="Repertoire des workflows GitHub Actions (default: .github/workflows)",
    )
    parser.add_argument(
        "--audit-dir",
        default="docs/audit/workflow-path-filters",
        help="Repertoire de sortie pour les rapports (default: docs/audit/workflow-path-filters)",
    )
    parser.add_argument(
        "--check-regression",
        metavar="PREVIOUS_JSON",
        help="Verifie les regressions contre un audit anterieur (chemin JSON)",
    )
    parser.add_argument(
        "--quiet",
        action="store_true",
        help="Mode silencieux (sortie console minimale)",
    )

    args = parser.parse_args(argv)

    repo_root = Path(__file__).resolve().parents[2]
    workflows_dir = repo_root / args.workflows_dir
    audit_dir = repo_root / args.audit_dir

    if not workflows_dir.is_dir():
        print(f"ERROR: workflows dir not found: {workflows_dir}", file=sys.stderr)
        return 1

    audit = audit_workflows(workflows_dir)

    # Controle positif hygiene-checkout : tourne dans la MEME invocation.
    # Un 0 de sortie ne suffit pas — on prouve ici que le detecteur sait
    # reconnaitre un contrevenant synthetique (issue #12385).
    audit["checkout_hygiene_positive_control"] = _checkout_hygiene_positive_control()

    # Hash SHA-256 du contenu audit pour nommage deterministe
    audit_json = json.dumps(audit, sort_keys=True)
    sha = hashlib.sha256(audit_json.encode("utf-8")).hexdigest()[:12]
    timestamp = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    json_path = audit_dir / f"audit-{timestamp}-{sha}.json"
    md_path = audit_dir / f"audit-{timestamp}-{sha}.md"
    latest_json = audit_dir / "latest.json"
    latest_md = audit_dir / "latest.md"

    audit_dir.mkdir(parents=True, exist_ok=True)
    json_path.write_text(
        json.dumps(audit, indent=2, sort_keys=True), encoding="utf-8"
    )
    write_markdown(audit, md_path)
    latest_json.write_text(
        json.dumps(audit, indent=2, sort_keys=True), encoding="utf-8"
    )
    latest_md.write_text(md_path.read_text(encoding="utf-8"), encoding="utf-8")

    s = audit["summary"]
    if not args.quiet:
        print(f"Audit completed: {s['with_pr_trigger']} PR-triggered workflows")
        print(f"  Filtered: {s['filtered']}")
        print(f"  Unfiltered: {s['unfiltered']} (required: {s['unfiltered_required']}, optional: {s['unfiltered_optional']})")
        print(f"  Effective filter (paths OR target!=main): {s['with_effective_filter']}")
        print(f"  Exempt documented: {s['exempt_documented']}, unfiltered eligible: {s['unfiltered_eligible']}")
        pc = audit["checkout_hygiene_positive_control"]
        print(f"  Checkout hygiene: {s['checkout_hygiene_nonconforming']} "
              f"nonconforming / {s['checkout_hygiene_machines']} clone machines "
              f"(conforming: {s['checkout_hygiene_conforming']}, "
              f"excluded: {s['checkout_hygiene_excluded']})")
        print(f"  Positive control: {'OK' if pc['ok'] else 'FAIL'} "
              f"(expected {sorted(pc['expected'])}, detected {sorted(pc['detected'])})")
        print(f"  Reports:")
        print(f"    JSON: {json_path}")
        print(f"    MD:   {md_path}")
        print(f"    Latest: {latest_json}, {latest_md}")

    # Positive control failing = le detecteur checkout-hygiene est casse,
    # donc toute conclusion "0 nonconforme" serait fausse. Warn loud et
    # structuré (advisory : ne change PAS le code retour, cf. issue #12385).
    if not audit["checkout_hygiene_positive_control"]["ok"]:
        print(
            "WARNING: checkout-hygiene positive control FAILED — the detector "
            "cannot recognize a synthetic offender, so any '0 nonconforming' "
            "conclusion would be untrustworthy.",
            file=sys.stderr,
        )

    # Regression check
    rc = 0
    if args.check_regression:
        prev_path = Path(args.check_regression)
        if not prev_path.is_file():
            print(
                f"ERROR: previous audit file not found: {prev_path}",
                file=sys.stderr,
            )
            return 1
        previous = json.loads(prev_path.read_text(encoding="utf-8"))
        try:
            regressions = check_regression(audit, previous)
        except ValueError as exc:
            # Schema pre-consolidation (#15417) ou JSON corrompu : un ratchet
            # qui compare n'importe quoi ne ratchet rien -- fail-closed (#15962).
            print(f"ERROR: {exc}", file=sys.stderr)
            return 1
        if regressions:
            rc = 1
            print(f"\nREGRESSIONS DETECTED: {len(regressions)}", file=sys.stderr)
            for reg in regressions:
                print(
                    f"  - [{reg['reason']}] {reg['explanation']}",
                    file=sys.stderr,
                )
        else:
            if not args.quiet:
                print("\nNo regressions detected vs previous audit.")

    return rc


if __name__ == "__main__":
    sys.exit(main())
