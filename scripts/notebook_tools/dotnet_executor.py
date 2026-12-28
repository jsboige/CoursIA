"""Execute .NET Interactive notebooks cell-by-cell via jupyter_client.

Usage:
    python dotnet_executor.py <notebook_path> [--timeout 120] [--kernel .net-csharp]
    python dotnet_executor.py --batch <directory> [--pattern "Infer-*.ipynb"]

Writes back the notebook with real execution_count and outputs.
"""

import json
import sys
import time
import argparse
import glob
import os
from pathlib import Path

import jupyter_client

from environnement._dotnet_env import (effective_root, repair_launch_env,
                         sdk_bearing_dotnet_root)
from _papermill_meta import strip_stale_papermill_metadata
from notebook_helpers import bound_native_thread_pools


def _drain_iopub(kc, parent_msg_id, deadline_s=5):
    """Best-effort drain of iopub messages until the kernel goes idle or a
    short deadline passes.

    Used after ``interrupt_kernel()`` on a cell timeout to discard the
    interrupted request's trailing messages so they do not leak into the next
    cell's iopub loop. Only messages whose ``parent_header.msg_id`` matches
    ``parent_msg_id`` are inspected; unrelated messages are left in the queue
    for their owner. Returns silently on any error (drain is best-effort).
    """
    deadline = time.time() + deadline_s
    while time.time() < deadline:
        try:
            msg = kc.get_iopub_msg(timeout=1)
        except Exception:
            return
        if msg.get("parent_header", {}).get("msg_id") != parent_msg_id:
            continue
        if (msg.get("msg_type") == "status"
                and msg.get("content", {}).get("execution_state") == "idle"):
            return


def _wait_for_idle(kc, grace_s):
    """Poll iopub for a kernel-level idle status (any parent) for up to
    ``grace_s`` seconds. Returns True if the kernel went idle.

    An ``interrupt_kernel()`` call that returns without raising is NOT proof
    the interrupt worked: .NET Interactive declares ``interrupt_mode: signal``
    and on Windows accepts the call while the kernel keeps executing the stuck
    cell (verified live: kernel still busy 10 s after a clean interrupt).
    The idle transition is the only observable that distinguishes an honored
    interrupt from a silently ignored one.
    """
    deadline = time.time() + grace_s
    while time.time() < deadline:
        try:
            msg = kc.get_iopub_msg(timeout=1)
        except Exception:
            continue
        if (msg.get("msg_type") == "status"
                and msg.get("content", {}).get("execution_state") == "idle"):
            return True
    return False


def split_text_lines(text):
    """Return text using the historical nbformat list-of-lines convention."""
    lines = text.split("\n")
    return [line + "\n" for line in lines[:-1]] + (
        [lines[-1]] if lines[-1] else []
    )


def _normalize_output_data(data, text_as_lines=False, allowed_mime_types=None):
    """Normalize an iopub data bundle for notebook persistence."""
    if allowed_mime_types is not None:
        data = {mime: value for mime, value in data.items()
                if mime in allowed_mime_types}
    if not text_as_lines:
        return data
    return {
        mime: split_text_lines(value) if isinstance(value, str) else value
        for mime, value in data.items()
    }


def _collect_late_outputs(kc, parent_msg_id, outputs, exec_counter,
                          idle_grace, text_as_lines, allowed_mime_types):
    """Collect display results flushed just after the matching idle message."""
    deadline = time.time() + idle_grace
    while time.time() < deadline:
        try:
            msg = kc.get_iopub_msg(timeout=min(0.3, idle_grace))
        except Exception:
            return
        if msg.get("parent_header", {}).get("msg_id") != parent_msg_id:
            continue
        msg_type = msg.get("msg_type")
        if msg_type not in ("display_data", "execute_result"):
            continue
        content = msg.get("content", {})
        output = {
            "output_type": msg_type,
            "metadata": {},
            "data": _normalize_output_data(
                content.get("data", {}), text_as_lines, allowed_mime_types
            ),
        }
        if msg_type == "execute_result":
            output["execution_count"] = content.get(
                "execution_count", exec_counter
            )
        outputs.append(output)


def execute_notebook(notebook_path, kernel_name=".net-csharp", cell_timeout=120,
                     verbose=False, dry_run=False, interrupt_grace=10,
                     ready_timeout=120, skip_empty_code_cells=False,
                     text_as_lines=False, allowed_mime_types=None,
                     idle_grace=0):
    """Execute a .NET notebook cell-by-cell and update outputs.

    Compatibility options preserve the historical ``exec_dotnet_persist``
    contract without maintaining a second kernel loop. Returns a dict with
    total cells, executed cells, errors, elapsed time, and abort state.
    """
    notebook_path = Path(notebook_path)
    nb = json.loads(notebook_path.read_text(encoding="utf-8"))
    code_cells = [(i, c) for i, c in enumerate(nb["cells"])
                  if c["cell_type"] == "code"]
    if skip_empty_code_cells:
        code_cells = [
            (i, cell) for i, cell in code_cells
            if "".join(cell.get("source", [])).strip()
        ]

    if not code_cells:
        print(f"  No code cells in {notebook_path.name}")
        return {"total": 0, "executed": 0, "errors": 0, "skipped": True}

    if dry_run:
        exec_count = sum(1 for _, c in code_cells if c.get("execution_count"))
        print(f"  [DRY RUN] {notebook_path.name}: {len(code_cells)} code cells, {exec_count} already executed")
        return {"total": len(code_cells), "executed": exec_count, "errors": 0, "skipped": True}

    print(f"  Starting kernel for {notebook_path.name} ({len(code_cells)} code cells)...")

    # Set working directory to notebook's directory for #load directives
    notebook_dir = notebook_path.parent.resolve()
    orig_dir = os.getcwd()

    # Kernel lifecycle objects are initialized to None BEFORE the try so the
    # finally can robustly clean up partial setups. start_kernel / client /
    # start_channels live INSIDE the try: if setup fails AFTER start_kernel()
    # succeeds (e.g. start_channels() raises on a broken kernel transport), the
    # started kernel must still be shut down -- otherwise the .NET kernel
    # process is leaked as an orphan (notably on Windows). Previously the
    # finally only wrapped cell execution, so a setup failure skipped cleanup
    # entirely and leaked the kernel.
    km = None
    kc = None
    stats = {"total": len(code_cells), "executed": 0, "errors": 0, "time": 0,
             "aborted": False}
    exec_counter = 0
    start_time = time.time()

    try:
        # Bound OpenMP/BLAS pools: LightGBM unbounded oversubscribes many-core
        # hosts and training cells look frozen (#11111). Kernel inherits env.
        bound_native_thread_pools()
        km = jupyter_client.KernelManager(kernel_name=kernel_name)
        launch_kwargs = {"cwd": str(notebook_dir)}
        sdk_root = sdk_bearing_dotnet_root()
        if sdk_root:
            # A DOTNET_ROOT without an SDK cannot restore `#r "nuget:"`
            # packages at all (#17361). Repair it for the kernel subprocess
            # only; the machine-level variable is never written. Said out loud
            # rather than silently: a hidden repair is indistinguishable from
            # an env that was fine.
            launch_kwargs["env"] = repair_launch_env(sdk_root)
            # Name the root being replaced through ``effective_root()``, never
            # ``os.environ['DOTNET_ROOT']``: the variable is absent in exactly
            # the case where the repair now fires, and indexing it there turned
            # the announcement into a KeyError that killed the launch.
            print(f"  DOTNET_ROOT+PATH for the kernel: {effective_root()} -> "
                  f"{sdk_root} (resolved root has no SDK)")
        km.start_kernel(**launch_kwargs)
        kc = km.client()
        kc.start_channels()

        # A ready handshake avoids submitting the first cell while .NET is still
        # warming up. Some test doubles do not implement it, so only call the
        # method when it is present.
        wait_for_ready = getattr(kc, "wait_for_ready", None)
        if callable(wait_for_ready):
            wait_for_ready(timeout=ready_timeout)

        for cell_idx, cell in code_cells:
            source = "".join(cell.get("source", []))
            exec_counter += 1

            if verbose:
                preview = source[:80].replace("\n", " ")
                print(f"    [{exec_counter}/{len(code_cells)}] {preview}...")

            msg_id = kc.execute(source)

            outputs = []
            error_occurred = False
            cell_completed = False
            deadline = time.time() + cell_timeout

            while time.time() < deadline:
                try:
                    msg = kc.get_iopub_msg(timeout=5)
                except Exception:
                    continue

                # Only consume iopub messages belonging to THIS cell's execute
                # request. Without this filter, stale output or a stray idle
                # status emitted for a PRIOR cell can pollute this cell's outputs
                # or break the loop early. Messages lacking a parent_header
                # (some kernel broadcasts) are kept for forward-compatibility.
                parent_id = msg.get("parent_header", {}).get("msg_id")
                if parent_id is not None and parent_id != msg_id:
                    continue

                msg_type = msg["msg_type"]
                content = msg["content"]

                if msg_type == "stream":
                    text = content.get("text", "")
                    stream_name = content.get("name", "stdout")
                    outputs.append({
                        "output_type": "stream",
                        "name": stream_name,
                        "text": (split_text_lines(text)
                                 if text_as_lines else text),
                    })
                elif msg_type == "execute_result":
                    data = _normalize_output_data(
                        content.get("data", {}), text_as_lines,
                        allowed_mime_types
                    )
                    outputs.append({
                        "output_type": "execute_result",
                        "data": data,
                        "metadata": {},
                        "execution_count": content.get(
                            "execution_count", exec_counter
                        ),
                    })
                elif msg_type == "display_data":
                    data = _normalize_output_data(
                        content.get("data", {}), text_as_lines,
                        allowed_mime_types
                    )
                    outputs.append({
                        "output_type": "display_data",
                        "data": data,
                        "metadata": {},
                    })
                elif msg_type == "error":
                    error_occurred = True
                    ename = content.get("ename", "Error")
                    evalue = content.get("evalue", "")
                    traceback = content.get("traceback", [])
                    outputs.append({
                        "output_type": "error",
                        "ename": ename,
                        "evalue": evalue,
                        "traceback": traceback,
                    })
                    print(f"    ERROR [{exec_counter}]: {ename}: {evalue[:100]}")
                elif msg_type == "status" and content.get("execution_state") == "idle":
                    cell_completed = True
                    if idle_grace > 0:
                        _collect_late_outputs(
                            kc, msg_id, outputs, exec_counter, idle_grace,
                            text_as_lines, allowed_mime_types
                        )
                    break

            if not cell_completed:
                print(f"    TIMEOUT [{exec_counter}] after {cell_timeout}s")
                # Interrupt the stuck execution so the next cell is not queued
                # behind it. Defensive: wrapped against kernel managers that do
                # not support interrupt.
                try:
                    km.interrupt_kernel()
                except Exception:
                    pass
                if _wait_for_idle(kc, interrupt_grace):
                    # Kernel resumed: drain this request's trailing iopub
                    # messages so they do not leak into the next cell's loop,
                    # mark the timeout, and continue the run.
                    _drain_iopub(kc, msg_id)
                    outputs.append({
                        "output_type": "stream",
                        "name": "stderr",
                        "text": f"[TIMEOUT after {cell_timeout}s]\n",
                    })
                    cell["execution_count"] = exec_counter
                    cell["outputs"] = outputs
                    stats["executed"] += 1
                    stats["errors"] += 1  # a timed-out cell never completed
                else:
                    # Interrupt not honored (kernel still busy): every further
                    # execute request would queue behind the stuck cell and
                    # burn a full timeout each. Escalate: abort the run now;
                    # the finally-block shuts the kernel down for real.
                    print(f"    ABORT [{exec_counter}]: kernel still busy "
                          f"{interrupt_grace}s after interrupt -- interrupt "
                          f"not honored, stopping run")
                    outputs.append({
                        "output_type": "stream",
                        "name": "stderr",
                        "text": (f"[TIMEOUT after {cell_timeout}s]\n"
                                 f"[ABORT: kernel did not return to idle "
                                 f"{interrupt_grace}s after interrupt; run "
                                 f"stopped, remaining cells not executed]\n"),
                    })
                    cell["execution_count"] = exec_counter
                    cell["outputs"] = outputs
                    stats["errors"] += 1
                    stats["aborted"] = True
                    break

            else:
                # Update cell
                cell["execution_count"] = exec_counter
                cell["outputs"] = outputs

                if error_occurred:
                    stats["errors"] += 1
                stats["executed"] += 1

    finally:
        elapsed = round(time.time() - start_time, 1)
        stats["time"] = elapsed
        # Guarded cleanup: kc/km may be None if setup failed before they were
        # fully created, and stop_channels / shutdown_kernel may themselves
        # raise on a half-started kernel. Swallow cleanup-side errors so the
        # ORIGINAL setup/execution error propagates instead of being masked.
        if kc is not None:
            try:
                kc.stop_channels()
            except Exception:
                pass
        if km is not None:
            try:
                km.shutdown_kernel()
            except Exception:
                pass
        os.chdir(orig_dir)

    # A Papermill block that predates this run must not survive the rewrite:
    # it would date these outputs to the wrong run (#11146).
    strip_stale_papermill_metadata(nb)

    # Write back
    notebook_path.write_text(json.dumps(nb, ensure_ascii=False, indent=1), encoding="utf-8")

    if stats.get("aborted"):
        print(f"  ABORTED {notebook_path.name}: {stats['executed']}/{stats['total']} cells "
              f"completed, run stopped on a non-interruptible stuck cell "
              f"({stats['errors']} errors), {elapsed}s")
    else:
        print(f"  DONE {notebook_path.name}: {stats['executed']}/{stats['total']} cells, "
              f"{stats['errors']} errors, {elapsed}s")
    return stats


def batch_execute(directory, pattern="*.ipynb", kernel_name=".net-csharp",
                  cell_timeout=120, verbose=False, dry_run=False,
                  interrupt_grace=10):
    """Execute all matching notebooks in a directory."""
    notebooks = sorted(glob.glob(str(Path(directory) / pattern)))
    print(f"Found {len(notebooks)} notebooks matching '{pattern}' in {directory}")

    results = {}
    for nb_path in notebooks:
        name = Path(nb_path).name
        print(f"\n{'='*60}")
        print(f"Processing: {name}")
        print(f"{'='*60}")
        stats = execute_notebook(nb_path, kernel_name=kernel_name,
                                 cell_timeout=cell_timeout, verbose=verbose,
                                 dry_run=dry_run, interrupt_grace=interrupt_grace)
        results[name] = stats

    print(f"\n{'='*60}")
    print("BATCH SUMMARY")
    print(f"{'='*60}")
    for name, stats in results.items():
        if stats.get("skipped"):
            print(f"  {name}: SKIPPED ({stats['total']} cells)")
        elif stats.get("aborted"):
            print(f"  {name}: ABORTED ({stats['executed']}/{stats['total']} cells, "
                  f"stuck cell not interruptible, {stats['errors']} errors)")
        else:
            print(f"  {name}: {stats['executed']}/{stats['total']} cells, "
                  f"{stats['errors']} errors, {stats.get('time', 0)}s")

    return results


def main():
    parser = argparse.ArgumentParser(description="Execute .NET notebooks cell-by-cell")
    parser.add_argument("path", help="Notebook path or directory for --batch")
    parser.add_argument("--batch", action="store_true", help="Process all notebooks in directory")
    parser.add_argument("--pattern", default="*.ipynb", help="Glob pattern for batch mode")
    parser.add_argument("--kernel", default=".net-csharp", help="Kernel name")
    parser.add_argument("--timeout", type=int, default=120, help="Cell timeout in seconds")
    parser.add_argument("--interrupt-grace", type=int, default=10,
                        help="Seconds to wait for the kernel to go idle after an "
                             "interrupt before aborting the run (an interrupt that "
                             "returns without error can still be a silent no-op)")
    parser.add_argument("--verbose", "-v", action="store_true", help="Show each cell execution")
    parser.add_argument("--dry-run", action="store_true", help="Diagnostic only")
    args = parser.parse_args()

    if args.batch:
        results = batch_execute(args.path, pattern=args.pattern, kernel_name=args.kernel,
                                cell_timeout=args.timeout, verbose=args.verbose,
                                dry_run=args.dry_run,
                                interrupt_grace=args.interrupt_grace)
        failed = any(r.get("errors") or r.get("aborted")
                     for r in results.values() if not r.get("skipped"))
    else:
        stats = execute_notebook(args.path, kernel_name=args.kernel,
                                 cell_timeout=args.timeout, verbose=args.verbose,
                                 dry_run=args.dry_run,
                                 interrupt_grace=args.interrupt_grace)
        failed = bool(stats.get("errors") or stats.get("aborted"))

    # A run with cell errors or an aborted run must fail loudly: callers
    # (agents, CI) branch on the exit code, and a frozen-kernel run that
    # reports success is precisely the defect that hid #11111.
    if failed:
        sys.exit(1)


if __name__ == "__main__":
    main()
