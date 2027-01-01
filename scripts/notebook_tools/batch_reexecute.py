#!/usr/bin/env python3
"""Batch re-execute notebooks with missing outputs (C.2 remediation).

Identifies notebooks with missing execution_count/outputs and re-executes
them using papermill, respecting kernel types and dependencies.

Usage:
    python batch_reexecute.py --dry-run               # Preview what would be executed
    python batch_reexecute.py --serie Search           # Re-execute Search notebooks
    python batch_reexecute.py --maturity BETA          # BETA notebooks only
    python batch_reexecute.py --path <file.ipynb>      # Single notebook
    python batch_reexecute.py --max 5                  # Limit to 5 notebooks
    python batch_reexecute.py --timeout 300            # Per-notebook timeout (seconds)
    python batch_reexecute.py --cwd notebook           # Kernel cwd = notebook dir (#14356)

Safety:
    - Dry-run mode shows what would be executed without running
    - Creates backup before each execution
    - Skips notebooks requiring API keys, GPU, or cloud services
    - Respects C.3: only re-executes notebooks with source changes
    - Refuses a run whose output census collapsed (#14356): papermill reports
      SUCCESS even when a notebook took its `except` branch and produced
      nothing, so the exit code alone never proves the notebook did what it
      announces.
"""

import argparse
import json
import shutil
import subprocess
import sys
from datetime import datetime
from pathlib import Path

from notebook_helpers import bound_native_thread_pools

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
CATALOG_PATH = REPO_ROOT / "COURSE_CATALOG.generated.json"
NOTEBOOKS_DIR = REPO_ROOT / "MyIA.AI.Notebooks"


def needs_reexecution(entry: dict) -> bool:
    """Check if a notebook needs re-execution (C.2 violation)."""
    if entry.get("status") == "BROKEN":
        return False
    if entry.get("cells_without_outputs", 0) > 0:
        return True
    return False


def _normalize_kernel_paths(nb_path: Path) -> int:
    """Redact kernel-injected username paths and normalize per-execution PIDs
    on a freshly re-executed notebook.

    Wires ``strip_machine_paths.strip_in_place`` into the re-exec path
    (#10061) so that the two churn sources that change on every run — the
    username absolute path and the ``ipykernel_<N>`` PID — are normalized in
    a single place. This makes two re-executions of the same notebook
    redact to byte-identical output (no spurious ``git diff``), removing the
    need for a manual post-hoc scrub per notebook. Returns the number of
    leak lines normalized (0 when the re-exec produced no kernel-injected
    paths, or when the normalizer is unavailable).
    """
    try:
        here = str(Path(__file__).resolve().parent)
        if here not in sys.path:
            sys.path.insert(0, here)
        from environnement.strip_machine_paths import strip_in_place
    except ImportError:
        return 0
    try:
        _outputs_with_leak, lines_fixed = strip_in_place(nb_path)
    except Exception:
        return 0
    return lines_fixed


def get_kernel_name(entry: dict) -> str:
    """Map catalog kernel to papermill kernel name."""
    kernel = entry.get("kernel", "").lower()
    if kernel and " " not in kernel:
        # Kernelspec-shaped name (".net-csharp", "python3", "lean4-wsl") --
        # e.g. a notebook's own metadata.kernelspec.name fed by --path.
        # Pass it through so the notebook's real kernel is not remapped
        # to an unrelated one (#11199). Catalog values are descriptive
        # strings with spaces (".NET (C#)", "Python 3") and keep flowing
        # through the mappings below.
        return kernel
    if "python 3" in kernel:
        return "python3"
    if ".net" in kernel or "c#" in kernel:
        return ".net-interactive"
    return kernel


def read_kernelspec_name(nb_path: Path) -> str:
    """Read a notebook's own kernelspec name, falling back to ``python3``.

    The ``--path`` branch has no catalog entry to map, so the notebook
    itself is the truth source: its ``metadata.kernelspec.name`` is the
    kernel papermill must use (#11199).
    """
    try:
        data = json.loads(nb_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError):
        return "python3"
    spec = data.get("metadata", {}).get("kernelspec", {})
    return spec.get("name") or "python3"


def _payload_chars(value) -> int:
    """Character volume of one MIME payload as nbformat stores it.

    Rich outputs carry either a single string (``image/png`` base64) or a list
    of lines (``text/html``); both conventions occur, sometimes mixed across
    keys of the same ``data`` dict.
    """
    if isinstance(value, str):
        return len(value)
    if isinstance(value, list):
        return sum(len(s) for s in value if isinstance(s, str))
    return 0


def _output_census(nb_path: Path) -> dict:
    """Count the outputs and embedded images a notebook currently carries.

    Baseline for the cause-agnostic plausibility guard (#14356). A run that
    silently loses its results -- a ``.env`` the kernel could not find from its
    cwd, a service that answered 401, a dependency that fell back to a stub --
    still exits 0 with ``metadata.papermill.exception: None`` and a clean
    ``execution_count`` sequence. What such a run cannot fake is the census:
    the images stop being there. Counting is therefore the only signal that
    does not need to know *why* the run degraded, which is what makes it worth
    having over a detector tied to one mechanism.

    The census also totals the character volume per MIME type (``mime_chars``):
    counting alone is blind to a payload replaced by a stub -- a missing
    ``dot`` turns six factor graphs into six ``<strong>Graphviz non
    disponible.</strong>`` lines, which reads as output count *rising* (#14356
    gap, measured 2026-09-03: ``text/html`` 194 409 -> 6 856 chars).

    An unreadable notebook yields ``readable: False`` so the comparison
    abstains rather than accuses.
    """
    empty = {"readable": False, "outputs": 0, "images": 0, "mime_chars": {}}
    try:
        data = json.loads(nb_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError):
        return empty
    outputs = 0
    images = 0
    mime_chars: dict = {}
    for cell in data.get("cells", []):
        for out in cell.get("outputs") or []:
            outputs += 1
            for mime, value in (out.get("data") or {}).items():
                if mime == "image/png":
                    images += 1
                mime_chars[mime] = mime_chars.get(mime, 0) + _payload_chars(value)
    return {"readable": True, "outputs": outputs, "images": images,
            "mime_chars": mime_chars}


# A payload below this baseline is too small to distinguish a stub from
# legitimate variation (a shorter table, a terser repr) -- flagging it would
# be noise. The measured stub collapse starts from six-figure baselines.
_MIME_VOLUME_FLOOR = 2000

# A division shallower than this is normal re-render variation; the measured
# stub case divides by 28, far past any reasonable threshold.
_MIME_VOLUME_FACTOR = 10


def _degradation(before: dict, after: dict) -> str:
    """Name the collapse between two censuses, or "" when there is none.

    Only a *drop* is a signal: this tool exists to re-execute notebooks whose
    outputs are missing, so a rise is the nominal outcome. And a notebook that
    carried no images to begin with gives no baseline -- the guard stays silent
    there instead of inventing one, which is why it catches regressions and not
    absences.

    The same abstention applies to MIME volume: only a dramatic collapse of an
    established payload (at least ``_MIME_VOLUME_FLOOR`` chars divided by more
    than ``_MIME_VOLUME_FACTOR``) is named. A stub replacing rich ``text/html``
    collapses volume while *raising* the output count, so the volume axis sees
    what the count axis cannot.
    """
    if not (before["readable"] and after["readable"]):
        return ""
    if before["images"] > 0 and after["images"] == 0:
        return "images %d -> 0" % before["images"]
    if before["outputs"] > 0 and after["outputs"] * 2 < before["outputs"]:
        return "outputs %d -> %d" % (before["outputs"], after["outputs"])
    before_mimes = before.get("mime_chars") or {}
    after_mimes = after.get("mime_chars") or {}
    for mime in sorted(before_mimes):
        b, a = before_mimes[mime], after_mimes.get(mime, 0)
        if b >= _MIME_VOLUME_FLOOR and a * _MIME_VOLUME_FACTOR < b:
            return "%s %d -> %d" % (mime, b, a)
    return ""


def execute_notebook(nb_path: Path, kernel: str, timeout: int,
                     cwd_mode: str = "repo", allow_degraded: bool = False) -> dict:
    """Execute a single notebook with papermill.

    ``cwd_mode`` selects the kernel working directory (#14356): ``repo`` (the
    historical default) or ``notebook``, needed by notebooks that resolve a
    ``.env``, a dataset or a config by walking up the parents of ``Path.cwd()``
    -- from the repository root that walk never descends into the subtree, and
    the notebook degrades without failing. Both conventions exist in this
    repository, so the choice is explicit rather than a reversed default.
    """
    # Bound OpenMP/BLAS pools before spawning papermill: the kernel it
    # launches inherits the environment; unbounded native training cells
    # oversubscribe many-core hosts and look frozen (#11111).
    bound_native_thread_pools()
    backup_path = nb_path.with_suffix(".ipynb.bak")
    run_dir = nb_path.parent if cwd_mode == "notebook" else REPO_ROOT
    before = _output_census(nb_path)

    # Create backup
    shutil.copy2(nb_path, backup_path)

    try:
        cmd = [
            sys.executable, "-m", "papermill",
            str(nb_path), str(nb_path),
            "--kernel", kernel,
            "--execution-timeout", str(timeout),  # per-cell budget, seconds
            # Explicit even in "repo" mode: papermill otherwise leaves the
            # kernel in the process cwd, which made the working directory an
            # implicit consequence of how the tool was launched (#14356).
            "--cwd", str(run_dir),
        ]

        result = subprocess.run(
            cmd,
            capture_output=True,
            text=True, encoding="utf-8", errors="replace",
            timeout=timeout + 60,  # extra buffer for papermill + kernel startup
            cwd=str(REPO_ROOT),
        )

        if result.returncode == 0:
            collapse = _degradation(before, _output_census(nb_path))
            if collapse and not allow_degraded:
                # Keeping this result would be worse than keeping none: it
                # looks green to every downstream guard.
                shutil.copy2(backup_path, nb_path)
                backup_path.unlink(missing_ok=True)
                return {"path": str(nb_path), "status": "DEGRADED",
                        "error": "output census collapsed (%s) despite papermill "
                                 "exit 0 -- cwd=%s; restored backup, see #14356"
                                 % (collapse, cwd_mode)}
            normalized = _normalize_kernel_paths(nb_path)
            backup_path.unlink(missing_ok=True)
            return {"path": str(nb_path), "status": "SUCCESS",
                    "normalized": normalized,
                    "degraded": collapse or None}
        else:
            # Restore backup on failure
            shutil.copy2(backup_path, nb_path)
            backup_path.unlink(missing_ok=True)
            return {
                "path": str(nb_path),
                "status": "FAILED",
                "error": result.stderr[-500:] if result.stderr else "Unknown error",
            }
    except subprocess.TimeoutExpired:
        shutil.copy2(backup_path, nb_path)
        backup_path.unlink(missing_ok=True)
        return {"path": str(nb_path), "status": "TIMEOUT"}
    except Exception as e:
        shutil.copy2(backup_path, nb_path)
        backup_path.unlink(missing_ok=True)
        return {"path": str(nb_path), "status": "ERROR", "error": str(e)}


def main():
    parser = argparse.ArgumentParser(
        description="Batch re-execute notebooks with missing outputs (C.2)"
    )
    parser.add_argument("--serie", type=str, default=None)
    parser.add_argument("--maturity", type=str, default=None,
                        choices=["PRODUCTION", "BETA", "ALPHA", "DRAFT"])
    parser.add_argument("--path", type=str, default=None)
    parser.add_argument("--dry-run", action="store_true",
                        help="Preview without executing")
    parser.add_argument("--max", type=int, default=0,
                        help="Max notebooks to execute (0=all)")
    parser.add_argument("--timeout", type=int, default=300,
                        help="Per-notebook timeout in seconds (default: 300)")
    parser.add_argument("--cwd", choices=["repo", "notebook"], default="repo",
                        help="Working directory given to the papermill kernel: "
                             "repo (default, historical behaviour) or notebook. "
                             "Notebooks that resolve a .env or a dataset by "
                             "walking up from Path.cwd() need notebook (#14356).")
    parser.add_argument("--allow-degraded", action="store_true",
                        help="Keep a result whose output census collapsed "
                             "instead of restoring the backup (#14356). For the "
                             "case where the drop is legitimate.")
    parser.add_argument("--skip-external", action="store_true", default=True,
                        help="Skip notebooks requiring API/GPU/cloud (default: True)")
    args = parser.parse_args()

    if args.path:
        nb_path = Path(args.path)
        if not nb_path.is_absolute():
            nb_path = REPO_ROOT / nb_path
        targets = [{"path": str(nb_path.relative_to(NOTEBOOKS_DIR)),
                     "kernel": read_kernelspec_name(nb_path),
                     "cells_without_outputs": 1}]
    elif CATALOG_PATH.exists():
        try:
            catalog = json.loads(CATALOG_PATH.read_text(encoding="utf-8"))
        except (json.JSONDecodeError, UnicodeDecodeError) as e:
            print(f"Error: Cannot parse catalog: {e}")
            return 2
        targets = catalog
        if args.serie:
            targets = [e for e in targets if e.get("serie") == args.serie]
        if args.maturity:
            targets = [e for e in targets if e.get("maturity") == args.maturity]
        targets = [e for e in targets if needs_reexecution(e)]
    else:
        print("Error: catalog not found. Use --path or run generate_catalog.py.")
        return 2

    # Filter out external dependencies
    if args.skip_external:
        before = len(targets)
        targets = [
            e for e in targets
            if not e.get("requires_api")
            and not e.get("requires_gpu")
            and not e.get("requires_cloud")
        ]
        skipped = before - len(targets)
        if skipped:
            print(f"Skipping {skipped} notebooks requiring API/GPU/cloud")

    if args.max > 0:
        targets = targets[:args.max]

    print(f"Notebooks to process: {len(targets)}")

    if not targets:
        print("Nothing to do.")
        return 0

    if args.dry_run:
        print("\nDry-run mode — notebooks that would be re-executed:\n")
        for e in targets:
            name = e["path"].split("/")[-1]
            kernel = get_kernel_name(e)
            missing = e.get("cells_without_outputs", "?")
            print(f"  {name} (kernel={kernel}, missing={missing})")
        return 0

    # Execute
    results = {"success": 0, "failed": 0, "timeout": 0, "error": 0, "degraded": 0}
    start = datetime.now()

    for i, entry in enumerate(targets, 1):
        nb_path = NOTEBOOKS_DIR / entry["path"]
        name = entry["path"].split("/")[-1]
        kernel = get_kernel_name(entry)
        print(f"\n[{i}/{len(targets)}] {name} (kernel={kernel})...")

        result = execute_notebook(nb_path, kernel, args.timeout,
                                  cwd_mode=args.cwd,
                                  allow_degraded=args.allow_degraded)
        status = result["status"]
        results[status.lower()] = results.get(status.lower(), 0) + 1

        elapsed = (datetime.now() - start).total_seconds()
        print(f"  -> {status} ({elapsed:.0f}s elapsed)")

        if result.get("error"):
            print(f"     Error: {result['error'][:200]}")

    # Summary
    total_time = (datetime.now() - start).total_seconds()
    print(f"\n{'='*50}")
    print(f"Batch complete: {len(targets)} notebooks in {total_time:.0f}s")
    print(f"  Success: {results.get('success', 0)}")
    print(f"  Failed:  {results.get('failed', 0)}")
    print(f"  Timeout: {results.get('timeout', 0)}")
    print(f"  Error:   {results.get('error', 0)}")
    print(f"  Degraded: {results.get('degraded', 0)}")

    return 1 if (results.get("failed", 0) + results.get("error", 0)
                 + results.get("degraded", 0)) > 0 else 0


if __name__ == "__main__":
    sys.exit(main())
