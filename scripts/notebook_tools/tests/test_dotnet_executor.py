"""Tests for scripts/notebook_tools/dotnet_executor.py — .NET Interactive executor.

The module executes .NET notebooks cell-by-cell via ``jupyter_client`` and is
consumed by ``notebook_helpers.py`` (the pipeline that gives notebooks real
``execution_count`` / outputs). It was a **test orphan**: 0 ``test_`` importers
repo-wide. This suite pins its logic without a live kernel by mocking
``jupyter_client.KernelManager`` — covering the dry-run / no-cells pure paths,
the iopub message-routing (stream / execute_result / display_data / error /
idle), the timeout branch, and ``batch_execute`` glob/skip handling.

No live kernel, no network, no .NET runtime. Fast (``time.sleep`` is patched out).
"""
import json
import os
import sys
from pathlib import Path
from unittest.mock import MagicMock, patch

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import dotnet_executor  # noqa: E402
from environnement import _dotnet_env  # noqa: E402


# --- fixtures ---------------------------------------------------------------

def _write_nb(path: Path, cells):
    """Write a notebook with the given cells (list of dicts)."""
    path.write_text(json.dumps({"cells": cells, "metadata": {}}), encoding="utf-8")
    return path


def _code_cell(source):
    src = source if isinstance(source, list) else [source]
    return {"cell_type": "code", "source": src, "execution_count": None, "outputs": []}


def _msg(msg_type, parent=None, **content):
    """Build an iopub message. ``parent`` (optional) sets parent_header.msg_id,
    used to exercise the parent_msg_id filter (Fix A). Messages without it mimic
    parentless kernel broadcasts, which the conservative filter keeps."""
    msg = {"msg_type": msg_type, "content": content}
    if parent is not None:
        msg["parent_header"] = {"msg_id": parent}
    return msg


def _fake_kernel(message_seq_by_cell, idle_after_interrupt=False):
    """Build a KernelManager mock whose client yields the given per-cell messages.

    ``message_seq_by_cell`` is a list of lists: each inner list is the iopub
    message sequence for one cell execution. The fake ``get_iopub_msg`` drains
    the current cell's list, then raises ``queue.Empty`` so the caller's
    ``except Exception: continue`` re-checks the deadline without consuming more.

    ``idle_after_interrupt``: when True, the fake ``interrupt_kernel`` makes
    the kernel emit a kernel-level idle on the next poll -- modeling an
    interrupt that was HONORED (the kernel resumed). When False (default),
    the interrupt is a silent no-op, which is what .NET Interactive
    (interrupt_mode: signal) actually does on Windows (#11111).
    """
    import queue

    # exec_count = number of kc.execute() calls; the messages for the cell
    # currently executing live at seqs[exec_count - 1]. pos is the cursor
    # within that cell's sequence. execute() is called BEFORE the iopub loop,
    # so it sets up the index the loop then drains.
    state = {"exec_count": 0, "pos": 0, "interrupt_idle": False,
             "idle_after_interrupt": idle_after_interrupt}

    def get_iopub_msg(timeout=5):
        # interrupt_idle: set by the fake interrupt when the mock kernel is
        # asked to model an HONORED interrupt -- the next get_iopub_msg after
        # the interrupt returns a kernel-level idle broadcast (no parent).
        if state["interrupt_idle"]:
            state["interrupt_idle"] = False
            return _msg("status", execution_state="idle")
        idx = state["exec_count"] - 1  # 0-indexed current cell
        if idx < 0 or idx >= len(message_seq_by_cell):
            raise queue.Empty
        seq = message_seq_by_cell[idx]
        if state["pos"] >= len(seq):
            raise queue.Empty
        msg = seq[state["pos"]]
        state["pos"] += 1
        return msg

    def execute(source):
        state["exec_count"] += 1
        state["pos"] = 0
        return f"msg-{state['exec_count']}"

    kc = MagicMock()
    kc.execute.side_effect = execute
    kc.get_iopub_msg.side_effect = get_iopub_msg

    def interrupt_kernel():
        if state.get("idle_after_interrupt"):
            state["interrupt_idle"] = True

    km = MagicMock()
    km.client.return_value = kc
    km.interrupt_kernel.side_effect = interrupt_kernel
    return km, kc


@pytest.fixture(autouse=True)
def _no_sleep():
    """The executor sleeps 3s waiting for kernel-ready; patch it out for speed."""
    with patch.object(dotnet_executor.time, "sleep", return_value=None):
        yield


@pytest.fixture
def _patch_kernelmanager():
    """Yield a setter that installs the fake KernelManager."""
    holder = {}

    def install(message_seq_by_cell, idle_after_interrupt=False):
        km, kc = _fake_kernel(message_seq_by_cell,
                              idle_after_interrupt=idle_after_interrupt)
        holder["km"] = km
        holder["kc"] = kc
        return km, kc

    with patch.object(dotnet_executor.jupyter_client, "KernelManager") as MockKM:
        # KernelManager(kernel_name=...) returns the instance we install.
        def factory(kernel_name=None):
            return holder["km"]
        MockKM.side_effect = factory
        yield install


# --- pure paths (no kernel) -------------------------------------------------

def test_no_code_cells_returns_skipped(tmp_path):
    nb = _write_nb(tmp_path / "n.ipynb", [
        {"cell_type": "markdown", "source": ["# hi"]},
    ])
    stats = dotnet_executor.execute_notebook(nb)
    assert stats == {"total": 0, "executed": 0, "errors": 0, "skipped": True}
    # Notebook left untouched (no code cells to update).
    assert json.loads(nb.read_text(encoding="utf-8"))["cells"][0]["cell_type"] == "markdown"


def test_dry_run_counts_executed_without_kernel(tmp_path):
    nb = _write_nb(tmp_path / "n.ipynb", [
        _code_cell("var a = 1;"),
        _code_cell("Console.WriteLine(a);"),  # already executed marker set below
        _code_cell("var b = 2;"),
    ])
    # Mark the 2nd cell as already executed.
    data = json.loads(nb.read_text(encoding="utf-8"))
    data["cells"][1]["execution_count"] = 1
    nb.write_text(json.dumps(data), encoding="utf-8")

    stats = dotnet_executor.execute_notebook(nb, dry_run=True)
    assert stats["skipped"] is True
    assert stats["total"] == 3
    assert stats["executed"] == 1
    assert stats["errors"] == 0


def test_dry_run_zero_executed(tmp_path):
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("x"), _code_cell("y")])
    stats = dotnet_executor.execute_notebook(nb, dry_run=True)
    assert stats["executed"] == 0
    assert stats["total"] == 2


def test_dry_run_does_not_start_kernel(tmp_path, _patch_kernelmanager):
    """dry_run must short-circuit before KernelManager is constructed."""
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("x")])
    dotnet_executor.execute_notebook(nb, dry_run=True)
    # KernelManager factory was never invoked (no install happened).
    assert dotnet_executor.jupyter_client.KernelManager.call_count == 0


# --- message routing (kernel mocked) ----------------------------------------

def test_stream_and_execute_result_routed(tmp_path, _patch_kernelmanager):
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("Console.WriteLine(42);")])
    km, kc = _patch_kernelmanager([[
        _msg("status", execution_state="busy"),
        _msg("stream", name="stdout", text="42\n"),
        _msg("execute_result", data={"text/plain": "43"}),
        _msg("status", execution_state="idle"),
    ]])
    stats = dotnet_executor.execute_notebook(nb)

    assert stats["executed"] == 1
    assert stats["errors"] == 0
    cell = json.loads(nb.read_text(encoding="utf-8"))["cells"][0]
    assert cell["execution_count"] == 1
    types = [o["output_type"] for o in cell["outputs"]]
    assert types == ["stream", "execute_result"]
    assert cell["outputs"][0]["text"] == "42\n"
    assert cell["outputs"][1]["data"] == {"text/plain": "43"}
    assert cell["outputs"][1]["execution_count"] == 1
    km.shutdown_kernel.assert_called_once()


def test_display_data_routed_without_execution_count(tmp_path, _patch_kernelmanager):
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("x.Display();")])
    _patch_kernelmanager([[
        _msg("status", execution_state="busy"),
        _msg("display_data", data={"text/html": "<b>hi</b>"}),
        _msg("status", execution_state="idle"),
    ]])
    dotnet_executor.execute_notebook(nb)
    out = json.loads(nb.read_text(encoding="utf-8"))["cells"][0]["outputs"][0]
    assert out["output_type"] == "display_data"
    assert out["data"] == {"text/html": "<b>hi</b>"}
    # display_data carries no execution_count (unlike execute_result).
    assert "execution_count" not in out


def test_error_output_increments_errors(tmp_path, _patch_kernelmanager):
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("1/0;")])
    _patch_kernelmanager([[
        _msg("status", execution_state="busy"),
        _msg("error", ename="DivideByZero", evalue="division", traceback=["tb1", "tb2"]),
        _msg("status", execution_state="idle"),
    ]])
    stats = dotnet_executor.execute_notebook(nb)
    assert stats["errors"] == 1
    assert stats["executed"] == 1
    out = json.loads(nb.read_text(encoding="utf-8"))["cells"][0]["outputs"][0]
    assert out["output_type"] == "error"
    assert out["ename"] == "DivideByZero"
    assert out["traceback"] == ["tb1", "tb2"]


def test_execution_count_increments_across_cells(tmp_path, _patch_kernelmanager):
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("a"), _code_cell("b"), _code_cell("c")])
    _patch_kernelmanager([
        [_msg("status", execution_state="idle")],
        [_msg("status", execution_state="idle")],
        [_msg("status", execution_state="idle")],
    ])
    stats = dotnet_executor.execute_notebook(nb)
    assert stats["executed"] == 3
    cells = json.loads(nb.read_text(encoding="utf-8"))["cells"]
    assert [c["execution_count"] for c in cells] == [1, 2, 3]


def test_legacy_options_skip_empty_and_normalize_outputs(
        tmp_path, _patch_kernelmanager):
    nb = _write_nb(tmp_path / "n.ipynb", [
        _code_cell("  \n"),
        _code_cell("display(42)"),
    ])
    _, kc = _patch_kernelmanager([[
        _msg("stream", parent="msg-1", name="stdout", text="a\nb"),
        _msg("execute_result", parent="msg-1", execution_count=7,
             data={"text/plain": "42\n", "application/json": {"x": 1}}),
        _msg("status", parent="msg-1", execution_state="idle"),
        _msg("display_data", parent="msg-1",
             data={"text/html": "<b>x</b>\n"}),
    ]])

    stats = dotnet_executor.execute_notebook(
        nb,
        skip_empty_code_cells=True,
        text_as_lines=True,
        allowed_mime_types=("text/plain", "text/html", "image/svg+xml"),
        idle_grace=2.0,
    )

    assert stats["total"] == 1
    assert stats["executed"] == 1
    cells = json.loads(nb.read_text(encoding="utf-8"))["cells"]
    assert cells[0]["execution_count"] is None
    outputs = cells[1]["outputs"]
    assert outputs[0]["text"] == ["a\n", "b"]
    assert outputs[1]["data"] == {"text/plain": ["42\n"]}
    assert outputs[1]["execution_count"] == 7
    assert outputs[2]["data"] == {"text/html": ["<b>x</b>\n"]}
    kc.wait_for_ready.assert_called_once_with(timeout=120)


def test_timeout_interrupt_ignored_aborts_run(tmp_path, _patch_kernelmanager):
    """Timeout + interrupt not honored (kernel never idle) -> ABORT the run.

    This is the .NET Interactive reality (#11111): interrupt_mode 'signal',
    interrupt_kernel() returns cleanly, kernel stays busy. Previously the
    executor kept going: each remaining cell queued behind the stuck one,
    burned a full timeout, and the run reported 'N/N cells, 0 errors', exit 0.
    """
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("ok"), _code_cell("while(true);"),
                                          _code_cell("never-runs")])
    km, kc = _patch_kernelmanager([
        [_msg("status", execution_state="idle")],  # cell 1 completes
        [],                                       # cell 2: no messages, times out
    ])
    # Small positive timeout so the healthy cell completes within its deadline;
    # grace=0 so the ignored interrupt aborts immediately (no real waiting).
    stats = dotnet_executor.execute_notebook(nb, cell_timeout=0.2, interrupt_grace=0)

    assert stats["aborted"] is True
    assert stats["executed"] == 1   # only cell 1 completed
    assert stats["errors"] == 1     # the stuck cell
    cells = json.loads(nb.read_text(encoding="utf-8"))["cells"]
    # Stuck cell carries the TIMEOUT + ABORT stderr markers.
    stuck_out = cells[1]["outputs"][0]
    assert stuck_out["name"] == "stderr"
    assert "TIMEOUT" in stuck_out["text"]
    assert "ABORT" in stuck_out["text"]
    # Remaining cell is untouched: never submitted, never counted.
    assert cells[2]["execution_count"] is None
    assert cells[2]["outputs"] == []
    assert kc.execute.call_count == 2  # cell 3 never submitted
    km.shutdown_kernel.assert_called_once()


def test_timeout_interrupt_honored_continues(tmp_path, _patch_kernelmanager):
    """Timeout + interrupt honored (kernel goes idle) -> run continues."""
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("while(true);"), _code_cell("ok")])
    _patch_kernelmanager([
        [],  # cell 1: times out; fake interrupt then injects kernel idle
        [_msg("status", execution_state="idle")],  # cell 2 completes
    ], idle_after_interrupt=True)
    stats = dotnet_executor.execute_notebook(nb, cell_timeout=0.2, interrupt_grace=1)

    assert stats["aborted"] is False
    assert stats["executed"] == 2   # both cells visited, run went on
    assert stats["errors"] == 1     # the timed-out cell still counts as an error
    cells = json.loads(nb.read_text(encoding="utf-8"))["cells"]
    assert "TIMEOUT" in cells[0]["outputs"][0]["text"]
    assert "ABORT" not in cells[0]["outputs"][0]["text"]
    assert cells[1]["execution_count"] == 2


def test_timeout_interrupt_raises_still_aborts(tmp_path, _patch_kernelmanager):
    """interrupt_kernel() raising (unsupported) is treated as not-honored -> abort."""
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("while(true);")])
    km, _ = _patch_kernelmanager([[]])
    km.interrupt_kernel.side_effect = RuntimeError("Kernel is not interruptible")
    stats = dotnet_executor.execute_notebook(nb, cell_timeout=0.2, interrupt_grace=0)
    assert stats["aborted"] is True
    assert stats["errors"] == 1


def test_kernel_shutdown_on_success(tmp_path, _patch_kernelmanager):
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("x")])
    km, _ = _patch_kernelmanager([[_msg("status", execution_state="idle")]])
    dotnet_executor.execute_notebook(nb)
    km.shutdown_kernel.assert_called_once()


def test_kernel_shutdown_on_error(tmp_path, _patch_kernelmanager):
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("bad")])
    km, _ = _patch_kernelmanager([[
        _msg("error", ename="E", evalue="v", traceback=[]),
        _msg("status", execution_state="idle"),
    ]])
    dotnet_executor.execute_notebook(nb)
    # finally-block still shuts the kernel down even when a cell errored.
    km.shutdown_kernel.assert_called_once()


def test_missing_output_fields_use_defaults(tmp_path, _patch_kernelmanager):
    """An error message with no ename/evalue/traceback falls back to defaults."""
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("x")])
    _patch_kernelmanager([[
        _msg("error"),  # empty content
        _msg("status", execution_state="idle"),
    ]])
    dotnet_executor.execute_notebook(nb)
    out = json.loads(nb.read_text(encoding="utf-8"))["cells"][0]["outputs"][0]
    assert out["ename"] == "Error"  # default
    assert out["evalue"] == ""
    assert out["traceback"] == []


# --- batch_execute ----------------------------------------------------------

def test_batch_execute_collects_results(tmp_path, _patch_kernelmanager):
    _write_nb(tmp_path / "a.ipynb", [_code_cell("x")])
    _write_nb(tmp_path / "b.ipynb", [_code_cell("y")])
    _patch_kernelmanager([
        [_msg("status", execution_state="idle")],
        [_msg("status", execution_state="idle")],
    ])
    results = dotnet_executor.batch_execute(str(tmp_path), pattern="*.ipynb")
    assert set(results.keys()) == {"a.ipynb", "b.ipynb"}
    assert all(r["executed"] == 1 for r in results.values())


def test_batch_execute_respects_pattern(tmp_path, _patch_kernelmanager):
    _write_nb(tmp_path / "match.ipynb", [_code_cell("x")])
    _write_nb(tmp_path / "skip.txt", [_code_cell("x")])  # not .ipynb
    _patch_kernelmanager([[_msg("status", execution_state="idle")]])
    results = dotnet_executor.batch_execute(str(tmp_path), pattern="*.ipynb")
    assert list(results.keys()) == ["match.ipynb"]


def test_batch_execute_skipped_notebooks_marked(tmp_path, _patch_kernelmanager):
    _write_nb(tmp_path / "empty.ipynb", [{"cell_type": "markdown", "source": ["# md"]}])
    _patch_kernelmanager([])  # kernel never used
    results = dotnet_executor.batch_execute(str(tmp_path), pattern="*.ipynb")
    assert results["empty.ipynb"]["skipped"] is True
    assert results["empty.ipynb"]["total"] == 0


# --- Fix A: parent_msg_id filter (cross-cell pollution guard) ----------------

def test_mismatched_parent_msg_id_is_skipped(tmp_path, _patch_kernelmanager):
    """Fix A: an iopub message whose parent_header.msg_id names a DIFFERENT
    request must not be collected into this cell's outputs. The fake kernel's
    execute() returns ``msg-1`` for the first cell, so a stream tagged
    ``parent="stale-..."`` is dropped while ``parent="msg-1"`` is kept."""
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("x")])
    _patch_kernelmanager([[
        _msg("status", execution_state="busy"),
        _msg("stream", parent="stale-from-prior-cell", name="stdout", text="leftover\n"),
        _msg("stream", parent="msg-1", name="stdout", text="ours\n"),
        _msg("status", execution_state="idle"),
    ]])
    dotnet_executor.execute_notebook(nb)
    out = json.loads(nb.read_text(encoding="utf-8"))["cells"][0]["outputs"]
    texts = [o["text"] for o in out if o["output_type"] == "stream"]
    assert "ours\n" in texts
    assert "leftover\n" not in texts  # cross-cell pollution dropped


def test_stray_idle_from_other_request_does_not_break_loop(tmp_path, _patch_kernelmanager):
    """Fix A: a stray idle status bearing a DIFFERENT parent must NOT terminate
    this cell's iopub loop before its own output arrives. Without the filter a
    late idle from the prior cell would break early and lose ``real-output``."""
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("x")])
    _patch_kernelmanager([[
        _msg("status", execution_state="busy"),
        _msg("status", parent="someone-else", execution_state="idle"),  # stray, must NOT break
        _msg("stream", name="stdout", text="real-output\n"),
        _msg("status", execution_state="idle"),  # ours (parentless) -> breaks
    ]])
    dotnet_executor.execute_notebook(nb)
    out = json.loads(nb.read_text(encoding="utf-8"))["cells"][0]["outputs"]
    texts = [o["text"] for o in out if o["output_type"] == "stream"]
    assert texts == ["real-output\n"]  # loop survived the stray idle


def test_parentless_message_is_still_kept(tmp_path, _patch_kernelmanager):
    """Fix A conservative design: messages with NO parent_header (kernel
    broadcasts) are kept, not dropped — pins forward-compatibility."""
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("x")])
    _patch_kernelmanager([[
        _msg("stream", name="stdout", text="broadcast\n"),  # no parent_header
        _msg("status", execution_state="idle"),
    ]])
    dotnet_executor.execute_notebook(nb)
    out = json.loads(nb.read_text(encoding="utf-8"))["cells"][0]["outputs"]
    assert out[0]["text"] == "broadcast\n"  # parentless message kept


# --- Fix B: interrupt + drain on timeout ------------------------------------

def test_interrupt_kernel_called_on_timeout(tmp_path, _patch_kernelmanager):
    """Fix B: on timeout the kernel manager is interrupted so the next cell is
    not queued behind the stuck execution."""
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("while(true);")])
    km, _ = _patch_kernelmanager([[]])
    dotnet_executor.execute_notebook(nb, cell_timeout=0)
    km.interrupt_kernel.assert_called_once()


def test_interrupt_failure_does_not_crash(tmp_path, _patch_kernelmanager):
    """Fix B: if interrupt_kernel() raises (unsupported kernel), the executor
    must survive the exception. Since the interrupt was not honored, the run
    aborts cleanly (kernel shut down, TIMEOUT stderr emitted) instead of
    queueing the remaining cells behind the stuck one."""
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("x")])
    km, _ = _patch_kernelmanager([[]])
    km.interrupt_kernel.side_effect = RuntimeError("interrupt not supported")
    stats = dotnet_executor.execute_notebook(nb, cell_timeout=0.2, interrupt_grace=0)
    assert stats["aborted"] is True
    assert stats["errors"] == 1
    out = json.loads(nb.read_text(encoding="utf-8"))["cells"][0]["outputs"][0]
    assert out["output_type"] == "stream"
    assert "TIMEOUT" in out["text"]
    km.shutdown_kernel.assert_called_once()


def test_drain_after_timeout_consumes_interrupted_idle(tmp_path, _patch_kernelmanager):
    """Fix B: after interrupt, _drain_iopub consumes the interrupted request's
    trailing idle (matching parent) and then returns, so the next cell starts
    clean. The drain recognizes ``msg-1`` (cell 1's id) as the parent to sweep."""
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("a"), _code_cell("b")])
    _patch_kernelmanager([
        # cell 1: timeout branch drains this idle (parent=msg-1 -> matched -> return)
        [_msg("status", parent="msg-1", execution_state="idle")],
        # cell 2: also times out (cell_timeout=0); its drain finds only a parentless
        # idle (unmatched -> continue) then queue.Empty -> best-effort return.
        [_msg("status", execution_state="idle")],
    ])
    stats = dotnet_executor.execute_notebook(nb, cell_timeout=0)
    assert stats["executed"] == 2  # both cells ran despite cell-1 timeout
    cells = json.loads(nb.read_text(encoding="utf-8"))["cells"]
    assert cells[0]["execution_count"] == 1
    assert cells[1]["execution_count"] == 2
    assert any("TIMEOUT" in o.get("text", "") for o in cells[0]["outputs"])
    assert any("TIMEOUT" in o.get("text", "") for o in cells[1]["outputs"])


# --- Fix C: setup-failure kernel leak (lifecycle finally scope) -------------

def test_setup_failure_after_start_shuts_down_kernel(tmp_path, _patch_kernelmanager):
    """Fix C: if setup fails AFTER ``start_kernel()`` succeeds (e.g.
    ``start_channels()`` raises on a broken kernel transport), the started
    kernel must STILL be shut down. Before Fix C the ``finally`` only wrapped
    cell execution — setup lived outside the try — so a setup failure skipped
    cleanup entirely and the .NET kernel process was leaked (orphan, notably on
    Windows). ``shutdown_kernel`` must now be called even when ``start_channels``
    raises.

    Non-vacuous: on the unpatched module ``shutdown_kernel`` is never reached
    (call_count 0 — the leak); on the patched module it is called once.
    """
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("var x = 1;")])
    km, kc = _patch_kernelmanager([[_msg("status", execution_state="idle")]])
    kc.start_channels.side_effect = RuntimeError("start_channels: broken transport")

    with pytest.raises(RuntimeError, match="broken transport"):
        dotnet_executor.execute_notebook(nb)

    km.start_kernel.assert_called_once()      # kernel WAS started
    km.shutdown_kernel.assert_called_once()   # AND shut down (no leak)


def test_setup_failure_surfaces_original_error_not_cleanup_error(tmp_path, _patch_kernelmanager):
    """Fix C finally guard: the cleanup is wrapped so a cleanup-side error
    (``shutdown_kernel`` raising on a half-built manager) does NOT mask the
    ORIGINAL setup error. The surfaced exception is the start_channels cause."""
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("var x = 1;")])
    km, kc = _patch_kernelmanager([[_msg("status", execution_state="idle")]])
    kc.start_channels.side_effect = RuntimeError("start_channels: broken transport")
    km.shutdown_kernel.side_effect = RuntimeError("shutdown: never started")

    with pytest.raises(RuntimeError, match="broken transport"):
        dotnet_executor.execute_notebook(nb)
    km.shutdown_kernel.assert_called_once()  # guard attempted cleanup, then swallowed


# --- Fix D: stale Papermill metadata stripped on write-back (#11146) --------

def test_stale_papermill_block_removed_after_reexec(tmp_path, _patch_kernelmanager):
    """Fix D (#11146): a notebook that carried a ``metadata.papermill`` block
    from a PREVIOUS Papermill pass must not keep it after dotnet_executor
    re-executes it — the block would date the fresh outputs to the old pass.
    The block is stripped on write-back, even when the cell completes fine."""
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("x")])
    data = json.loads(nb.read_text(encoding="utf-8"))
    data["metadata"]["papermill"] = {
        "input_path": "n.ipynb",
        "output_path": "n.ipynb",
        "start_time": "2026-06-09T04:46:32.249433",
        "end_time": "2026-06-09T04:47:28.327814",
        "duration": 56.078381,
        "version": "2.6.0",
    }
    nb.write_text(json.dumps(data), encoding="utf-8")

    _patch_kernelmanager([[_msg("status", execution_state="idle")]])
    stats = dotnet_executor.execute_notebook(nb)
    assert stats["executed"] == 1

    meta = json.loads(nb.read_text(encoding="utf-8"))["metadata"]
    assert "papermill" not in meta


def test_stale_papermill_block_removed_on_aborted_run(tmp_path, _patch_kernelmanager):
    """Fix D: even an ABORTED run rewrites the notebook with partial outputs —
    a pre-existing Papermill block would be no less false there. It must be
    stripped too."""
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("while(true);")])
    data = json.loads(nb.read_text(encoding="utf-8"))
    data["metadata"]["papermill"] = {"duration": 56.0, "version": "2.6.0"}
    nb.write_text(json.dumps(data), encoding="utf-8")

    _patch_kernelmanager([[]])
    stats = dotnet_executor.execute_notebook(nb, cell_timeout=0, interrupt_grace=0)
    assert stats["aborted"] is True

    meta = json.loads(nb.read_text(encoding="utf-8"))["metadata"]
    assert "papermill" not in meta


def test_execution_papermill_subkey_removed(tmp_path):
    """Fix D: a Papermill block nested under ``metadata.execution.papermill``
    (alternate writers) is stripped too, and an emptied ``execution`` dict is
    removed entirely rather than left as an empty husk."""
    nb = {
        "cells": [{"cell_type": "markdown", "source": ["# hi"]}],
        "metadata": {"execution": {"papermill": {"duration": 1.0}}},
    }
    dotnet_executor.strip_stale_papermill_metadata(nb)
    assert nb["metadata"] == {}


def test_no_papermill_metadata_untouched(tmp_path):
    """Fix D: a notebook with no Papermill block is left alone — stripping is
    a no-op, not a removal of unrelated metadata."""
    nb = {"cells": [], "metadata": {"language_info": {"name": ".net-csharp"}}}
    dotnet_executor.strip_stale_papermill_metadata(nb)
    assert nb["metadata"] == {"language_info": {"name": ".net-csharp"}}


# --- DOTNET_ROOT SDK repair (#17361) ----------------------------------------

def _make_root(base: Path, name: str, with_sdk: bool) -> Path:
    """Build a fake dotnet root; ``with_sdk`` adds a versioned ``sdk/`` entry."""
    root = base / name
    (root / "sdk").mkdir(parents=True)
    if with_sdk:
        (root / "sdk" / "10.0.400").mkdir()
    return root


def test_has_sdk_requires_a_versioned_directory(tmp_path):
    """An empty ``sdk/`` is not an SDK -- an install mid-flight or a stray
    folder must not pass for a restorable root."""
    assert _dotnet_env.has_sdk(_make_root(tmp_path, "good", True)) is True
    assert _dotnet_env.has_sdk(_make_root(tmp_path, "empty", False)) is False
    assert _dotnet_env.has_sdk(tmp_path / "absent") is False


def test_repair_when_dotnet_root_unset_and_the_resolved_root_has_no_sdk(
        monkeypatch, tmp_path):
    """An unset DOTNET_ROOT is NOT "nothing to repair" (#17361).

    The host then resolves *itself* from the ``dotnet`` on PATH, and that
    resolution is exactly what this module exists to catch. Measured
    2026-10-29 on myia-po-2028: with DOTNET_ROOT unset, ``shutil.which
    ("dotnet")`` resolves ``C:\\Program Files\\dotnet\\dotnet.exe``, whose
    install ships runtimes and no ``sdk/`` at all (``dotnet --info`` prints
    "No SDKs were found"), while the SDK-bearing root sits elsewhere
    (``%LOCALAPPDATA%\\Microsoft\\dotnet``, SDKs 8.0.426/9.0.319/10.0.402).
    Returning None there left the kernel on a root that cannot restore.
    """
    runtime_only = _make_root(tmp_path, "runtime-only", False)
    good = _make_root(tmp_path, "good", True)
    monkeypatch.delenv("DOTNET_ROOT", raising=False)
    monkeypatch.setattr(_dotnet_env.shutil, "which",
                        lambda name: str(runtime_only / "dotnet"))
    monkeypatch.setattr(_dotnet_env, "sdk_root_candidates", lambda: [str(good)])
    assert _dotnet_env.sdk_bearing_dotnet_root() == str(good)


def test_repair_when_dotnet_root_is_empty(monkeypatch, tmp_path):
    """An empty DOTNET_ROOT is the unset case, not a healthy one: the host
    falls back to its own location, so it must be probed like any other root."""
    runtime_only = _make_root(tmp_path, "runtime-only", False)
    good = _make_root(tmp_path, "good", True)
    monkeypatch.setenv("DOTNET_ROOT", "")
    monkeypatch.setattr(_dotnet_env.shutil, "which",
                        lambda name: str(runtime_only / "dotnet"))
    monkeypatch.setattr(_dotnet_env, "sdk_root_candidates", lambda: [str(good)])
    assert _dotnet_env.sdk_bearing_dotnet_root() == str(good)


def test_no_repair_when_unset_and_the_resolved_root_has_sdk(monkeypatch, tmp_path):
    """The control case: unset DOTNET_ROOT over a healthy resolved root stays
    untouched -- the repair never fires on a root that can already restore."""
    good = _make_root(tmp_path, "good", True)
    monkeypatch.delenv("DOTNET_ROOT", raising=False)
    monkeypatch.setattr(_dotnet_env.shutil, "which",
                        lambda name: str(good / "dotnet"))
    assert _dotnet_env.sdk_bearing_dotnet_root() is None


# ``sdk_bearing_dotnet_root()`` -- the "nothing resolved, nothing configured"
# case used to be pinned here as "no repair". #23972 reversed that contract: an
# unknowable effective root is the shape the repair exists for, and standing
# down there was the hole (measured: ``None`` returned while a per-user install
# carried the SDK). The module's contract now lives in
# ``tests/test_dotnet_env.py``, hermetically: under the #23972 contract this
# site would depend on the host's own ``LOCALAPPDATA`` (the old unconditional
# ``None`` did not), which is why the pin belongs in a file that controls that
# variable itself. The executor suite keeps the cases below, which pin the
# *repair* paths it consumes.


def test_candidates_include_the_per_user_install_root_on_windows(
        monkeypatch, tmp_path):
    """``dotnet-install.ps1 -InstallDir`` defaults to
    ``%LOCALAPPDATA%\\Microsoft\\dotnet``: that root is neither the ``dotnet``
    on PATH nor ``%ProgramFiles%\\dotnet``, so a candidate list built from
    those two alone can never repair a per-user install (measured 2026-10-29
    on myia-po-2028, where it is the *only* root carrying an SDK)."""
    local = tmp_path / "localappdata"
    monkeypatch.setenv("LOCALAPPDATA", str(local))
    monkeypatch.setenv("ProgramFiles", str(tmp_path / "pf"))
    monkeypatch.setattr(_dotnet_env, "_on_windows", lambda: True)
    monkeypatch.setattr(_dotnet_env.shutil, "which", lambda name: None)
    assert str(local / "Microsoft" / "dotnet") in _dotnet_env.sdk_root_candidates()


def test_candidates_do_not_repeat_a_root(monkeypatch, tmp_path):
    """The ``dotnet`` on PATH is routinely the ProgramFiles root itself, and a
    duplicated candidate costs a second probe for nothing (measured: the list
    read ``['C:\\\\Program Files\\\\dotnet', 'C:\\\\Program Files\\\\dotnet']``)."""
    root = _make_root(tmp_path, "dotnet", False)   # == ProgramFiles/dotnet
    monkeypatch.setenv("ProgramFiles", str(tmp_path))
    monkeypatch.setattr(_dotnet_env, "_on_windows", lambda: True)
    monkeypatch.setattr(_dotnet_env.shutil, "which",
                        lambda name: str(root / "dotnet"))
    candidates = _dotnet_env.sdk_root_candidates()
    assert candidates.count(str(root.resolve())) == 1
    assert len(candidates) == len(set(candidates))


def test_no_repair_when_configured_root_has_sdk(monkeypatch, tmp_path):
    good = _make_root(tmp_path, "good", True)
    monkeypatch.setenv("DOTNET_ROOT", str(good))
    assert _dotnet_env.sdk_bearing_dotnet_root() is None


def test_repair_finds_the_dotnet_on_path(monkeypatch, tmp_path):
    """The runtime-only root is swapped for the root of the ``dotnet`` on PATH
    (the one the CLI itself uses)."""
    runtime_only = _make_root(tmp_path, "runtime-only", False)
    good = _make_root(tmp_path, "good", True)
    monkeypatch.setenv("DOTNET_ROOT", str(runtime_only))
    monkeypatch.setattr(_dotnet_env.shutil, "which",
                        lambda name: str(good / "dotnet"))
    assert _dotnet_env.sdk_bearing_dotnet_root() == str(good)


def test_no_repair_when_no_candidate_carries_an_sdk(monkeypatch, tmp_path):
    """No discoverable SDK => None. The repair never invents a root: a wrong
    DOTNET_ROOT is worse than the one already configured."""
    runtime_only = _make_root(tmp_path, "runtime-only", False)
    other = _make_root(tmp_path, "other", False)
    monkeypatch.setenv("DOTNET_ROOT", str(runtime_only))
    monkeypatch.setattr(_dotnet_env, "sdk_root_candidates", lambda: [str(other)])
    assert _dotnet_env.sdk_bearing_dotnet_root() is None


def test_kernel_gets_the_repaired_root_and_says_so(
        tmp_path, monkeypatch, _patch_kernelmanager, capsys):
    """A runtime-only DOTNET_ROOT reaches the kernel repaired, and the repair
    is announced -- a silent repair is indistinguishable from a healthy env."""
    runtime_only = _make_root(tmp_path, "runtime-only", False)
    good = _make_root(tmp_path, "good", True)
    monkeypatch.setenv("DOTNET_ROOT", str(runtime_only))
    monkeypatch.setattr(_dotnet_env, "sdk_root_candidates", lambda: [str(good)])

    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("1+1")])
    km, _ = _patch_kernelmanager([[_msg("status", execution_state="idle")]])
    dotnet_executor.execute_notebook(nb, cell_timeout=1)

    env = km.start_kernel.call_args.kwargs["env"]
    assert env["DOTNET_ROOT"] == str(good)
    # The whole environment is forwarded, not just the repaired variable, and
    # the repaired root goes *first* on PATH: the muxer finds its SDKs next to
    # itself, so PATH is the lever that actually moves the resolution.
    assert env["PATH"] == str(good) + os.pathsep + os.environ["PATH"]
    assert str(runtime_only) in capsys.readouterr().out


def test_kernel_launch_announces_the_repair_without_dotnet_root_set(
        tmp_path, monkeypatch, _patch_kernelmanager, capsys):
    """The repaired case that used to be unreachable: DOTNET_ROOT unset, the
    resolved root has no SDK, a valid root is found. The announcement must name
    the root it replaces -- reading ``os.environ['DOTNET_ROOT']`` for that
    raised ``KeyError`` precisely in this case, turning a repair into a crash
    of the kernel launch."""
    runtime_only = _make_root(tmp_path, "runtime-only", False)
    good = _make_root(tmp_path, "good", True)
    monkeypatch.delenv("DOTNET_ROOT", raising=False)
    monkeypatch.setattr(_dotnet_env.shutil, "which",
                        lambda name: str(runtime_only / "dotnet"))
    monkeypatch.setattr(_dotnet_env, "sdk_root_candidates", lambda: [str(good)])

    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("1+1")])
    km, _ = _patch_kernelmanager([[_msg("status", execution_state="idle")]])
    dotnet_executor.execute_notebook(nb, cell_timeout=1)

    env = km.start_kernel.call_args.kwargs["env"]
    assert env["DOTNET_ROOT"] == str(good)
    assert env["PATH"].startswith(str(good) + os.pathsep)
    out = capsys.readouterr().out
    assert str(runtime_only) in out and str(good) in out


def test_repair_launch_env_moves_the_resolution_with_path_not_the_variable(
        tmp_path, monkeypatch):
    """``DOTNET_ROOT`` alone does not move the SDK resolution (#23352).

    Measured 2026-10-29 on myia-po-2028 (.NET 10.0.402): the ProgramFiles
    muxer answered ``aka.ms/dotnet/sdk-not-found`` to ``new`` and ``add
    package`` with ``DOTNET_ROOT`` pointing at the SDK-bearing root, and
    restored normally once that root came first on ``PATH``. A repair that
    set only the variable would announce a fixed root while the subprocess
    kept failing -- the announcement would read as proof.
    """
    good = _make_root(tmp_path, "good", True)
    monkeypatch.setenv("PATH", os.pathsep.join(["/usr/bin", "/bin"]))
    monkeypatch.delenv("DOTNET_ROOT", raising=False)

    env = _dotnet_env.repair_launch_env(str(good))

    assert env["PATH"] == os.pathsep.join([str(good), "/usr/bin", "/bin"])
    assert env["DOTNET_ROOT"] == str(good)
    # The caller's env is not mutated: the repair is scoped to the subprocess.
    assert os.environ["PATH"] == os.pathsep.join(["/usr/bin", "/bin"])
    assert "DOTNET_ROOT" not in os.environ


def test_repair_launch_env_tolerates_an_empty_path(tmp_path):
    """No inherited PATH must not produce a trailing separator, which some
    loaders read as "current directory first"."""
    good = _make_root(tmp_path, "good", True)
    env = _dotnet_env.repair_launch_env(str(good), base_env={"PATH": ""})
    assert env["PATH"] == str(good)


def test_kernel_launch_unchanged_when_root_is_healthy(
        tmp_path, monkeypatch, _patch_kernelmanager):
    """A healthy DOTNET_ROOT leaves the launch call exactly as it was: no
    ``env`` argument, so the kernel keeps inheriting the parent env."""
    good = _make_root(tmp_path, "good", True)
    monkeypatch.setenv("DOTNET_ROOT", str(good))
    nb = _write_nb(tmp_path / "n.ipynb", [_code_cell("1+1")])
    km, _ = _patch_kernelmanager([[_msg("status", execution_state="idle")]])
    dotnet_executor.execute_notebook(nb, cell_timeout=1)
    assert "env" not in km.start_kernel.call_args.kwargs
