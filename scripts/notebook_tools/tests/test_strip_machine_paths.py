"""Tests for scripts/notebook_tools/environnement/strip_machine_paths.py — .NET NuGet-cache
machine-username leak scrubber.

Detection is **path-based** (NuGet-cache token + username absolute-path
marker), so it matches BOTH dotnet-interactive kernel messages:
- ``display_data`` ``data["text/plain"]``: "Loading extensions from <path>"
- ``stream`` ``text``: "Failed to load kernel extension ... from assembly <path>"

and leaves the **tilde** HOME-placeholder variant (``~\\.nuget\\packages\\...``)
untouched (no username = no leak), cf. the ``#6537`` review.

Tests focus on:
- detection: username NuGet path matches in BOTH messages; tilde never matches;
  relative paths never match
- strip safety: ``execution_count`` preserved, ``outputs`` shape stable, other
  ``data`` keys untouched, JSON stays valid
- idempotency: re-running ``strip_in_place`` on a clean file is a no-op
- list-form (observed) and string-form data/stream values
"""

import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from environnement.strip_machine_paths import (
    NUGET_CACHE_TOKEN,
    USERNAME_MARKERS,
    MACHINE_PATH_TOKENS,
    ACTIVE_CATEGORIES,
    STREAM_KEY,
    DATA_KEYS,
    count_leak_lines,
    find_leak_outputs,
    strip_in_place,
    _has_leak,
    _output_has_leak,
    _redact_line,
    _first_matching_label,
    _normalize_bs,
    _normalize_runtime_pids,
)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _nb(cells):
    return {"cells": cells, "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


def _code(source, outputs=None, execution_count=1):
    return {"cell_type": "code", "source": source, "metadata": {},
            "execution_count": execution_count, "outputs": outputs or []}


def _md(source):
    return {"cell_type": "markdown", "source": [source]}


def _write_nb(path, cells):
    path.parent.mkdir(parents=True, exist_ok=True)
    nb = _nb(cells)
    path.write_text(json.dumps(nb), encoding="utf-8")
    return path


_DISPLAY_LINE = (
    "Loading extensions from `C:\\Users\\jsboi\\.nuget\\packages\\"
    "skiasharp\\2.88.9\\interactive-extensions\\dotnet\\"
    "SkiaSharp.DotNet.Interactive.dll`"
)
_STREAM_LINE = (
    'Failed to load kernel extension "KernelExtension" from assembly '
    "C:\\Users\\jsboi\\.nuget\\packages\\xplot.plotly.interactive\\4.1.0\\"
    "lib\\net7.0\\XPlot.Plotly.Interactive.dll"
)
_TILDE_DISPLAY_LINE = (
    "Loading extensions from `~\\.nuget\\packages\\xplot.plotly.interactive\\"
    "4.1.0\\lib\\net7.0\\XPlot.Plotly.Interactive.dll`"
)
_TILDE_STREAM_LINE = (
    'Failed to load kernel extension "KernelExtension" from assembly '
    "~\\.nuget\\packages\\xplot.plotly.interactive\\4.1.0\\lib\\net7.0\\"
    "XPlot.Plotly.Interactive.dll"
)


def _display_output(line, data_key="text/plain", form="list"):
    value = [line] if form == "list" else line
    return {"output_type": "display_data", "data": {data_key: value},
            "metadata": {}}


def _stream_output(line, form="list"):
    value = [line] if form == "list" else line
    return {"output_type": "stream", "name": "stderr", "text": value}


# ---------------------------------------------------------------------------
# Detection
# ---------------------------------------------------------------------------

def test_has_leak_matches_display_username_path():
    assert _has_leak(_DISPLAY_LINE) is True


def test_has_leak_matches_stream_username_path():
    """The 'Failed to load kernel extension ... from assembly' stream variant
    (the one the v1 signature-based hook missed, cf #6537 review)."""
    assert _has_leak(_STREAM_LINE) is True


def test_has_leak_requires_username_marker_not_just_nuget():
    """Tilde HOME placeholder + NuGet cache = NOT a leak (no username)."""
    assert _has_leak(_TILDE_DISPLAY_LINE) is False
    assert _has_leak(_TILDE_STREAM_LINE) is False


def test_has_leak_requires_nuget_context():
    """Username path present but no NuGet-cache context -> not this leak
    (avoids over-matching arbitrary C:\\Users\\x\\ paths in other outputs)."""
    line = "Wrote output to C:\\Users\\jsboi\\Documents\\report.txt"
    assert _has_leak(line) is False


def test_has_leak_no_signature_still_matches_via_path():
    """Path-based detection: a username NuGet path IS a leak regardless of the
    message prefix (the v1 hook wrongly required 'Loading extensions from')."""
    line = "Cached package at C:\\Users\\jsboi\\.nuget\\packages\\skiasharp\\2.88.9"
    assert _has_leak(line) is True


def test_has_leak_relative_path():
    line = "Loading extensions from `./local-build/MyExt.dll`"
    assert _has_leak(line) is False


def test_has_leak_unix_home_path():
    line = ("Loading extensions from `/home/worker/.nuget/packages/skiasharp/"
            "2.88.9/interactive-extensions/dotnet/SkiaSharp.DotNet.Interactive.dll`")
    assert _has_leak(line) is True


def test_output_has_leak_list_and_string():
    assert _output_has_leak([_DISPLAY_LINE]) is True
    assert _output_has_leak(_STREAM_LINE) is True
    assert _output_has_leak(["ordinary text/plain line"]) is False
    assert _output_has_leak(None) is False


def test_legitimate_prose_not_flagged(tmp_path):
    """Markdown discussing the leak class must not be flagged."""
    cells = [_md("The 'Loading extensions from <NuGet cache>' message is a "
                 "category-A kernel-injected leak (#6529).")]
    p = _write_nb(tmp_path / "prose.ipynb", cells)
    assert count_leak_lines(p) == 0
    assert find_leak_outputs(p) == []


# ---------------------------------------------------------------------------
# Count / find — display_data + stream
# ---------------------------------------------------------------------------

def test_count_and_find_display_list_form(tmp_path):
    out = _display_output(_DISPLAY_LINE, "text/plain", form="list")
    cells = [_code(["#r \"nuget:SkiaSharp\""], outputs=[out], execution_count=3)]
    p = _write_nb(tmp_path / "a.ipynb", cells)
    assert count_leak_lines(p) == 1
    assert find_leak_outputs(p) == [(0, 0, "text/plain")]


def test_count_display_string_form(tmp_path):
    out = _display_output(_DISPLAY_LINE, "text/plain", form="str")
    cells = [_code(["#r \"nuget:SkiaSharp\""], outputs=[out])]
    p = _write_nb(tmp_path / "b.ipynb", cells)
    assert count_leak_lines(p) == 1


def test_count_and_find_stream_list_form(tmp_path):
    """The stream 'Failed to load kernel extension' variant (ML-5-TimeSeries)."""
    out = _stream_output(_STREAM_LINE, form="list")
    cells = [_code(["#r \"nuget:XPlot.Plotly.Interactive\""], outputs=[out])]
    p = _write_nb(tmp_path / "s.ipynb", cells)
    assert count_leak_lines(p) == 1
    assert find_leak_outputs(p) == [(0, 0, STREAM_KEY)]


def test_count_stream_string_form(tmp_path):
    out = _stream_output(_STREAM_LINE, form="str")
    cells = [_code(["#r \"nuget:X\""], outputs=[out])]
    p = _write_nb(tmp_path / "s2.ipynb", cells)
    assert count_leak_lines(p) == 1


def test_count_both_messages_in_one_output(tmp_path):
    """ML-5-TimeSeries shape: display_data 'Loading' + stream 'Failed to load'
    in the same cell. Both must be counted."""
    cells = [_code(["#r \"nuget:XPlot.Plotly.Interactive\""], outputs=[
        _display_output(_DISPLAY_LINE, "text/plain", form="list"),
        _stream_output(_STREAM_LINE, form="list"),
    ])]
    p = _write_nb(tmp_path / "both.ipynb", cells)
    assert count_leak_lines(p) == 2
    assert sorted(find_leak_outputs(p)) == [(0, 0, "text/plain"), (0, 1, STREAM_KEY)]


def test_count_zero_on_tilde_only(tmp_path):
    """ML-7-Recommendation / OR-tools-Stiegler shape: tilde variants only -> 0."""
    cells = [_code(["#r \"nuget:XPlot.Plotly.Interactive\""], outputs=[
        _display_output(_TILDE_DISPLAY_LINE, "text/plain", form="list"),
        _stream_output(_TILDE_STREAM_LINE, form="list"),
    ])]
    p = _write_nb(tmp_path / "tilde.ipynb", cells)
    assert count_leak_lines(p) == 0
    assert find_leak_outputs(p) == []


def test_count_zero_on_clean(tmp_path):
    cells = [_code(["print('hello')"], outputs=[
        {"output_type": "stream", "name": "stdout", "text": ["hello\n"]}])]
    p = _write_nb(tmp_path / "clean.ipynb", cells)
    assert count_leak_lines(p) == 0


# ---------------------------------------------------------------------------
# Strip safety
# ---------------------------------------------------------------------------

def test_strip_display_list_form_preserves_execution_count_and_shape(tmp_path):
    out = _display_output(_DISPLAY_LINE, "text/plain", form="list")
    cells = [_code(["#r \"nuget:SkiaSharp\""], outputs=[out], execution_count=7)]
    p = _write_nb(tmp_path / "list.ipynb", cells)
    outputs_with_leak, fixed = strip_in_place(p)
    assert outputs_with_leak == 1
    assert fixed == 1
    nb = json.loads(p.read_text(encoding="utf-8"))
    cell = nb["cells"][0]
    assert cell["execution_count"] == 7
    assert len(cell["outputs"]) == 1
    data = cell["outputs"][0]["data"]
    assert "text/plain" in data
    assert isinstance(data["text/plain"], list)
    assert count_leak_lines(p) == 0


def test_strip_display_string_form(tmp_path):
    out = _display_output(_DISPLAY_LINE, "text/plain", form="str")
    cells = [_code(["#r \"nuget:X\""], outputs=[out], execution_count=2)]
    p = _write_nb(tmp_path / "str.ipynb", cells)
    _, fixed = strip_in_place(p)
    assert fixed == 1
    nb = json.loads(p.read_text(encoding="utf-8"))
    data = nb["cells"][0]["outputs"][0]["data"]
    assert data["text/plain"] == ""
    assert count_leak_lines(p) == 0


def test_strip_stream_list_form(tmp_path):
    """Strip the 'Failed to load kernel extension' stream variant."""
    out = _stream_output(_STREAM_LINE, form="list")
    cells = [_code(["#r \"nuget:X\""], outputs=[out], execution_count=5)]
    p = _write_nb(tmp_path / "stream.ipynb", cells)
    outputs_with_leak, fixed = strip_in_place(p)
    assert (outputs_with_leak, fixed) == (1, 1)
    nb = json.loads(p.read_text(encoding="utf-8"))
    cell = nb["cells"][0]
    assert cell["execution_count"] == 5
    assert len(cell["outputs"]) == 1
    assert isinstance(cell["outputs"][0]["text"], list)
    assert count_leak_lines(p) == 0


def test_strip_stream_string_form(tmp_path):
    out = _stream_output(_STREAM_LINE, form="str")
    cells = [_code(["#r \"nuget:X\""], outputs=[out])]
    p = _write_nb(tmp_path / "sstream.ipynb", cells)
    _, fixed = strip_in_place(p)
    assert fixed == 1
    nb = json.loads(p.read_text(encoding="utf-8"))
    assert nb["cells"][0]["outputs"][0]["text"] == ""


def test_strip_both_messages_one_cell(tmp_path):
    """ML-5-TimeSeries: both messages stripped, execution_count preserved."""
    cells = [_code(["#r \"nuget:XPlot.Plotly.Interactive\""], outputs=[
        _display_output(_DISPLAY_LINE, "text/plain", form="list"),
        _stream_output(_STREAM_LINE, form="list"),
    ], execution_count=1)]
    p = _write_nb(tmp_path / "ml5.ipynb", cells)
    outputs_with_leak, fixed = strip_in_place(p)
    assert (outputs_with_leak, fixed) == (2, 2)
    assert count_leak_lines(p) == 0


def test_strip_does_not_touch_tilde_variants(tmp_path):
    """Tilde display_data + stream lines must survive a strip untouched."""
    cells = [_code(["#r \"nuget:XPlot.Plotly.Interactive\""], outputs=[
        _display_output(_TILDE_DISPLAY_LINE, "text/plain", form="list"),
        _stream_output(_TILDE_STREAM_LINE, form="list"),
    ], execution_count=2)]
    p = _write_nb(tmp_path / "tilde2.ipynb", cells)
    before = p.read_text(encoding="utf-8")
    outputs_with_leak, fixed = strip_in_place(p)
    assert (outputs_with_leak, fixed) == (0, 0)
    assert p.read_text(encoding="utf-8") == before  # byte-identical


def test_strip_preserves_other_data_keys(tmp_path):
    out = {"output_type": "display_data",
           "data": {"text/plain": [_DISPLAY_LINE],
                    "text/html": ["<i>chart</i>"]},
           "metadata": {}}
    cells = [_code(["#r \"nuget:x\""], outputs=[out])]
    p = _write_nb(tmp_path / "multi.ipynb", cells)
    strip_in_place(p)
    nb = json.loads(p.read_text(encoding="utf-8"))
    data = nb["cells"][0]["outputs"][0]["data"]
    assert data["text/html"] == ["<i>chart</i>"]
    assert count_leak_lines(p) == 0


def test_strip_drops_only_leak_element_in_multiline_list(tmp_path):
    out = {"output_type": "display_data",
           "data": {"text/plain": ["Plotly chart rendered.", _DISPLAY_LINE]},
           "metadata": {}}
    cells = [_code(["#r \"nuget:x\""], outputs=[out])]
    p = _write_nb(tmp_path / "ml.ipynb", cells)
    _, fixed = strip_in_place(p)
    assert fixed == 1
    nb = json.loads(p.read_text(encoding="utf-8"))
    tp = nb["cells"][0]["outputs"][0]["data"]["text/plain"]
    assert "Plotly chart rendered." in tp
    assert not any("Loading extensions from" in (l or "") for l in tp)


def test_strip_stream_drops_only_leak_element(tmp_path):
    """Stream text with a legit stderr line + the leak: only leak dropped."""
    out = _stream_output("[stderr] some benign warning\n", form="str")
    # build a list with a legit line + the leak line
    out2 = {"output_type": "stream", "name": "stderr",
            "text": ["[stderr] benign warning\n", _STREAM_LINE + "\n"]}
    cells = [_code(["#r \"nuget:x\""], outputs=[out2])]
    p = _write_nb(tmp_path / "mls.ipynb", cells)
    _, fixed = strip_in_place(p)
    assert fixed == 1
    nb = json.loads(p.read_text(encoding="utf-8"))
    txt = nb["cells"][0]["outputs"][0]["text"]
    assert any("benign warning" in (l or "") for l in txt)
    assert not any("Failed to load kernel extension" in (l or "") for l in txt)


def test_strip_idempotent(tmp_path):
    cells = [_code(["#r \"nuget:X\""], outputs=[
        _display_output(_DISPLAY_LINE, "text/plain", form="list"),
        _stream_output(_STREAM_LINE, form="list"),
    ])]
    p = _write_nb(tmp_path / "idem.ipynb", cells)
    strip_in_place(p)
    before = p.read_text(encoding="utf-8")
    outputs_with_leak, fixed = strip_in_place(p)
    assert (outputs_with_leak, fixed) == (0, 0)
    assert p.read_text(encoding="utf-8") == before


def test_strip_keeps_valid_json(tmp_path):
    cells = [_code(["#r \"nuget:x\""], outputs=[
        _display_output(_DISPLAY_LINE, "text/plain", form="list"),
        _stream_output(_STREAM_LINE, form="list"),
    ], execution_count=4)]
    p = _write_nb(tmp_path / "json.ipynb", cells)
    strip_in_place(p)
    nb = json.loads(p.read_text(encoding="utf-8"))
    assert nb["nbformat"] == 4


def test_no_leak_no_change(tmp_path):
    cells = [_code(["print('hi')"], outputs=[
        {"output_type": "stream", "name": "stdout", "text": ["hi\n"]}])]
    p = _write_nb(tmp_path / "noop.ipynb", cells)
    before = p.read_text(encoding="utf-8")
    outputs_with_leak, fixed = strip_in_place(p)
    assert (outputs_with_leak, fixed) == (0, 0)
    assert p.read_text(encoding="utf-8") == before


# ---------------------------------------------------------------------------
# Constants sanity
# ---------------------------------------------------------------------------

def test_constants_sensible():
    assert NUGET_CACHE_TOKEN == ".nuget"
    assert "Users\\" in USERNAME_MARKERS
    assert "Users/" in USERNAME_MARKERS
    assert "/home/" in USERNAME_MARKERS
    assert STREAM_KEY == "text"
    assert "text/plain" in DATA_KEYS and "text/html" in DATA_KEYS


# ---------------------------------------------------------------------------
# Multi-runtime category coverage (L496 — pre-flight for #6529 follow-up,
# cf. cycles-c441-c441-multi-cat-strip.md, C534-L1 REDACT design).
#
# Detection is **path-based** (cache-context token + username absolute-path
# marker). Six runtime categories are wired:
#   - nuget     .nuget                                  (dotnet-interactive)
#   - pip       AppData\Roaming\Python                  (CPython peft/torch)
#   - ipykernel AppData\Local\Temp\ipykernel            (kernel pid temp)
#   - conda     .conda\envs                             (conda env, e.g.
#                                                          nn.utils.weight_norm)
#   - hf        .cache\huggingface                      (HF download cache)
#   - other     AppData\Local\Temp                      (generic local Temp
#                                                          audio/scratch)
#
# The original NuGet hook (#6563) used a **DROP** strategy (drop the entire
# string-form value / drop the leak element in list-form). The new Python
# categories use **REDACT** (replace the username-bearing prefix with the
# stable ``<USER_PATH>`` placeholder, preserve the rest of the line).
# REDACT is the right strategy when the path is embedded in a pédagogique
# warning the notebook author wants readers to see — see C534-L1.
# ---------------------------------------------------------------------------

from environnement import strip_machine_paths as _smp  # NB: NEVER ``from ... import`` here,
#                                    # see L496 — module-global rebinding
#                                    # via ``from X import G; G = v`` is a
#                                    # NO-OP; we mutate the actual module
#                                    # attribute.

# Reset hook between tests (matters for tests that mutate ``ACTIVE_CATEGORIES``).
@pytest.fixture(autouse=True)
def _reset_active_categories():
    saved = _smp.ACTIVE_CATEGORIES
    yield
    _smp.ACTIVE_CATEGORIES = saved


# Synthetic leak lines — one per category — used to drive detection + REDACT.
_PIP_LINE = (
    "C:\\Users\\jsboi\\AppData\\Roaming\\Python\\Python313\\site-packages\\"
    "triton\\windows_utils.py:433: UserWarning: Failed to find CUDA."
)
_IPYKERNEL_LINE = (
    "C:\\Users\\jsboi\\AppData\\Local\\Temp\\ipykernel_30104\\1424116259.py:8: "
    "DeprecationWarning: generate_image is deprecated."
)
_CONDA_LINE = (
    "C:\\Users\\jsboi\\.conda\\envs\\mcp-jupyter-py310\\lib\\site-packages\\"
    "torch\\nn\\utils\\weight_norm.py:30: UserWarning: "
    "torch.nn.utils.weight_norm is deprecated."
)
_HF_LINE = (
    "C:\\Users\\jsboi\\.cache\\huggingface\\hub\\models--gpt2\\"
    "snapshots\\abc123\\config.json"
)
_OTHER_LINE = "C:\\Users\\jsboi\\AppData\\Local\\Temp\\test_audio.mp3"

# c.441 c.7e — audit-extension follow-up: 3 new tokens (python / miniconda /
# windowsapps) catch 3 source-nb leaks the 6-token taxonomy missed. Each
# fixture mirrors a real source-nb leak line observed in:
# - Planners-00-Setup-Python (AppData\\Local\\Programs user-local Python install)
# - ICT-21-SAETrajectoires-Python (miniconda3\\envs\\coursia-sae torch warning)
# - Tweety-7b-Ranking-Probabilistic (Microsoft\\WindowsApps Python launcher)
_PYTHON_LINE = (
    "C:\\Users\\jsboi\\AppData\\Local\\Programs\\Python\\Python313\\python.exe"
)
_MINICONDA_LINE = (
    "C:\\Users\\MYIA\\miniconda3\\envs\\coursia-sae\\Lib\\site-packages\\"
    "torch\\nn\\modules\\module.py"
)
_WINDOWSAPPS_LINE = (
    "C:\\Users\\jsboi\\AppData\\Local\\Microsoft\\WindowsApps\\"
    "PythonSoftwareFoundation.Python.3.13_qbz5n2kfra8p0\\python.exe"
)


def test_machine_path_tokens_canonical():
    """The category taxonomy MUST be exactly the 9 listed in C534-L1 + the
    audit-extension follow-up (c.441 c.7e — python / miniconda / windowsapps
    tokens added to catch 3 source-nb leaks missed by the 6-token taxonomy).

    Order matters for ``_first_matching_label`` (first hit wins): nuget →
    pip → ipykernel → conda → hf → python → miniconda → windowsapps → other.
    The hf token (``.cache\\huggingface``) overlaps the ``other`` token
    (``AppData\\Local\\Temp``) **not at all**; what can happen is a single
    line matching pip THEN hf (because ``huggingface_hub`` lives under
    ``AppData\\Roaming\\Python\\site-packages``), and we want the more
    specific pip label to win (it is more diagnostic for the source
    machine — same env-name, same Python interpreter).

    python / miniconda / windowsapps are interleaved between hf and other
    because they're more specific than ``other`` (``AppData\\Local\\Temp``)
    and distinct from conda / pip (different runtime layout, no token
    overlap with the more-specific tokens above them).
    """
    labels = [label for label, _ in MACHINE_PATH_TOKENS]
    assert labels == [
        "nuget", "pip", "ipykernel", "conda", "hf",
        "python", "miniconda", "windowsapps", "other",
    ]
    # Backwards-compat surface preserved.
    assert MACHINE_PATH_TOKENS[0] == ("nuget", NUGET_CACHE_TOKEN)


def test_has_leak_per_category_default_all():
    """Default ``ACTIVE_CATEGORIES = None`` ⇒ ALL 5 new categories match."""
    assert _has_leak(_PIP_LINE) is True
    assert _has_leak(_IPYKERNEL_LINE) is True
    assert _has_leak(_CONDA_LINE) is True
    assert _has_leak(_HF_LINE) is True
    assert _has_leak(_OTHER_LINE) is True


def test_has_leak_still_matches_nuget_default():
    """The merged #6563 hook surface MUST keep matching NuGet leaks."""
    assert _has_leak(_DISPLAY_LINE) is True
    assert _has_leak(_STREAM_LINE) is True


def test_first_matching_label_per_category():
    assert _first_matching_label(_PIP_LINE) == "pip"
    assert _first_matching_label(_IPYKERNEL_LINE) == "ipykernel"
    assert _first_matching_label(_CONDA_LINE) == "conda"
    assert _first_matching_label(_HF_LINE) == "hf"
    assert _first_matching_label(_OTHER_LINE) == "other"
    assert _first_matching_label(_DISPLAY_LINE) == "nuget"
    # No token match ⇒ empty label.
    assert _first_matching_label("plain prose line") == ""
    # Defensive: non-string input.
    assert _first_matching_label(None) == ""  # type: ignore[arg-type]


def test_redact_line_strips_username_prefix():
    """The C534-L1 REDACT design: ``C:\\Users\\<u>\\...`` → ``<USER_PATH>\\...``
    where the username (``jsboi`` here) is **fully removed**, not preserved.
    """
    redacted = _redact_line(_PIP_LINE)
    assert redacted.startswith("<USER_PATH>\\")
    # Username MUST NOT appear post-REDACT.
    assert "jsboi" not in redacted
    # ``Users\\`` MUST NOT appear post-REDACT.
    assert "Users\\" not in redacted
    # Runtime-distinct segment preserved (the pedagogical part).
    assert "AppData\\Roaming\\Python" in redacted
    assert "Failed to find CUDA." in redacted


def test_redact_line_per_category():
    r"""REDACT applies uniformly — every category's username prefix is dropped
    and the runtime-distinct segment is preserved. The placeholder may
    appear mid-line (when the leak is mid-line, e.g. ``Loading extensions
    from `C:\Users\<u>\.nuget\...```), so we assert *contains* not
    *startswith*. The contract is: ``jsboi`` MUST be gone, the runtime
    segment MUST survive.
    """
    cases = [
        (_PIP_LINE, "AppData\\Roaming\\Python"),
        (_IPYKERNEL_LINE, "AppData\\Local\\Temp\\ipykernel_<pid>"),
        (_CONDA_LINE, ".conda\\envs\\mcp-jupyter-py310"),
        (_HF_LINE, ".cache\\huggingface"),
        (_OTHER_LINE, "AppData\\Local\\Temp\\test_audio.mp3"),
        (_DISPLAY_LINE, ".nuget\\packages"),
    ]
    for line, runtime_segment in cases:
        redacted = _redact_line(line)
        assert "jsboi" not in redacted, (line, redacted)
        assert runtime_segment in redacted, (line, redacted, runtime_segment)
        # The stable placeholder MUST appear at least once (the username
        # was successfully redacted to the placeholder form).
        assert "<USER_PATH>" in redacted, (line, redacted)


def test_normalize_runtime_pids_stable_across_reexec():
    """#10061 — the ipykernel per-execution PID must normalize to a stable
    placeholder so two re-execs of the same notebook redact byte-identically
    (no spurious ``git diff``). The PID carries no pedagogy; the trailing
    per-cell source hash (``<hash>.py``) is stable per cell and MUST survive.
    """
    # Two raw kernel lines differing ONLY in the PID (as a fresh re-exec would).
    a = r"C:\Users\jsboi\AppData\Local\Temp\ipykernel_30104\1424116259.py:8: DeprecationWarning"
    b = r"C:\Users\jsboi\AppData\Local\Temp\ipykernel_55982\1424116259.py:8: DeprecationWarning"
    red_a = _redact_line(a)
    red_b = _redact_line(b)
    # The PIDs are gone, replaced by the stable placeholder...
    assert "30104" not in red_a and "55982" not in red_b, (red_a, red_b)
    assert "ipykernel_<pid>" in red_a and "ipykernel_<pid>" in red_b
    # ...so the two redactions are byte-identical (acceptance: empty diff on
    # the PID motif across two re-execs).
    assert red_a == red_b, (red_a, red_b)
    # The per-cell source hash (stable, carries pedagogy) is preserved verbatim.
    assert "1424116259.py" in red_a
    # The unit normalizer is idempotent (re-applying is a no-op).
    assert _normalize_runtime_pids(red_a) == red_a
    # Non-ipykernel numerics are NOT touched (conservative scope: only the
    # ipykernel family, not arbitrary digits).
    assert _normalize_runtime_pids("version 3.10.2 pid=99") == "version 3.10.2 pid=99"


def test_redact_line_per_category_audit_extension_3_tokens():
    """L498 (round-trip output-content test) for the 3 audit-extension tokens
    added in c.441 c.7e. Each new token (python / miniconda / windowsapps)
    must REDACT the username prefix to <USER_PATH>\\, drop the username
    segment, and preserve the runtime-distinct trailing leaf (the pedagogy
    part).

    L498 doctrine: REDACT privacy tooling must have a round-trip OUTPUT
    test (not just a detection boolean). The v1 detection-only test would
    have silently passed even if ``_redact_line`` re-emitted the original
    line verbatim — a falsified coverage.
    """
    cases = [
        # (leak_line, runtime_segment_to_preserve)
        (_PYTHON_LINE, "Python\\Python313\\python.exe"),
        (_MINICONDA_LINE, "envs\\coursia-sae\\Lib\\site-packages\\torch"),
        (_WINDOWSAPPS_LINE,
         "PythonSoftwareFoundation.Python.3.13_qbz5n2kfra8p0\\python.exe"),
    ]
    for line, runtime_segment in cases:
        redacted = _redact_line(line)
        # No username / ``Users\\`` payload survives.
        assert "jsboi" not in redacted, (line, redacted)
        assert "MYIA" not in redacted, (line, redacted)
        assert "Users\\" not in redacted, (line, redacted)
        # Placeholder MUST appear (REDACT happened, not DROP).
        assert "<USER_PATH>" in redacted, (line, redacted)
        # Runtime segment MUST survive (pedagogy — which Python install,
        # which env, which launcher).
        assert runtime_segment in redacted, (line, redacted, runtime_segment)


def test_has_leak_per_token_audit_extension_3_tokens():
    """Detection picks up the 3 new tokens AND these are not double-counted
    by any of the pre-existing 6 categories (no token overlap).
    """
    # python token — ``AppData\\Local\\Programs`` (NOT ``Roaming\\Python``
    # which would be the pip token, NOT ``Local\\Temp`` which is other).
    assert _has_leak(_PYTHON_LINE) is True
    # miniconda token — ``miniconda3\\envs`` (NOT ``.conda\\envs`` which is
    # the conda token; C534-L1 / c.441 c.5 distinction preserved).
    assert _has_leak(_MINICONDA_LINE) is True
    # windowsapps token — ``Microsoft\\WindowsApps``.
    assert _has_leak(_WINDOWSAPPS_LINE) is True
    # Label resolution per first-matching-token: each new token produces
    # its own label (NOT pip / conda / other — proving non-overlap).
    assert _first_matching_label(_PYTHON_LINE) == "python"
    assert _first_matching_label(_MINICONDA_LINE) == "miniconda"
    assert _first_matching_label(_WINDOWSAPPS_LINE) == "windowsapps"


def test_redact_line_unix_home_path():
    """Unix ``/home/<u>/...`` marker is also recognized, and the full
    ``/home/<u>`` segment is dropped (not just the marker)."""
    line = (
        "/home/worker/.nuget/packages/skiasharp/2.88.9/"
        "interactive-extensions/dotnet/SkiaSharp.DotNet.Interactive.dll"
    )
    redacted = _redact_line(line)
    assert redacted.startswith("<USER_PATH>\\")
    assert "worker" not in redacted
    assert ".nuget" in redacted  # runtime segment preserved


def test_redact_line_no_username_marker_noop():
    """Defensive: caller should check ``_has_leak`` first. If there's no
    username marker, the line is returned verbatim (caller invariant)."""
    line = "AppData\\Roaming\\Python is just a path string here, no prefix."
    assert _redact_line(line) == line


def test_redact_line_multiple_markers_iterative_scrub():
    """L499: a single line carrying two ``C:\\Users\\<u>\\`` segments (e.g. a
    HuggingFace ``UserWarning`` whose message names BOTH the pip AppData
    path AND the HF cache path) must have BOTH redacted — not just the
    leftmost. Empirical case: ``GenAI/PostTraining/PT-02-sft_baseline-Python.ipynb``
    cell[8] out[1] text[0] = warning with two PII paths in one stream line.
    """
    # Two-segment line: pip AppData prefix + hf cache path in warning message.
    line = (
        "C:\\Users\\jsboi\\AppData\\Roaming\\Python\\Python313\\site-packages\\"
        "huggingface_hub\\file_download.py:138: UserWarning: "
        "`huggingface_hub` cache-system uses symlinks by default to "
        "efficiently store duplicated files but your machine does not "
        "support them in C:\\Users\\jsboi\\.cache\\huggingface\\hub. "
        "Caching files will still work but in a degraded version."
    )
    redacted = _redact_line(line)
    # Username MUST be entirely removed (both occurrences).
    assert "jsboi" not in redacted, redacted
    assert "Users\\jsboi" not in redacted, redacted
    # BOTH runtime segments preserved pedagogically.
    assert "AppData\\Roaming\\Python" in redacted, redacted
    assert ".cache\\huggingface\\hub" in redacted, redacted
    # The stable placeholder appears twice (one per leaked marker).
    assert redacted.count("<USER_PATH>") == 2, redacted


# --- C538-L1: double-backslash JSON-escaped path leak (orchestration
# sub-conversation-log embedding, L495). Po-2024 HIGH DM msg-20260714T172458
# + msg-20260714T173608 found ``SemanticKernel-10-NotebookMaker-Python.ipynb``
# cell[27] out[0] line[596] (pip WARNING for wordcloud_cli.exe install) had
# 7 doubled backslashes because the surrounding JSON serialization doubled
# every backslash of the embedded sub-notebook's pip output. The v1 hook's
# token guard ``"AppData\\Roaming\\Python" in text`` missed the doubled
# form entirely (the actual on-disk Python str contained ``\\\\``, not
# ``\\``); the username leaked public. Fix: collapse ``\\\\`` → ``\\`` at
# the start of ``_has_leak``, ``_redact_line``, and ``_first_matching_label``
# so the existing token guard and the L499 iterative-scrub loop consume
# the doubled form correctly. The redacted output is then re-encoded via
# ``json.dumps`` in the substitution site (``strip_in_place``), which
# produces the canonical single-bs JSON form (``<USER_PATH>\\...``) so the
# on-disk width is strictly shorter than the doubled input.

# The exact WARNING sentence from ``10-NM cell[27] out[0] line[596]`` (as a
# Python str after JSON-decoding the cell text). Each backslash segment
# (``\\\\`` in source) encodes as a literal 2-char sequence (``\\``) in the
# Python str — i.e., the on-disk form of the leak.
_DOUBLE_BS_PIP_WARNING = (
    "wordcloud_cli.exe is installed in "
    "'C:\\\\Users\\\\jsboi\\\\AppData\\\\Roaming\\\\Python\\\\Python313\\\\Scripts'"
    " which is not on PATH."
)
# Single-bs (normalized) form — what ``_normalize_bs`` should produce and
# what a normal pip warning carries.
_SINGLE_BS_PIP_WARNING = (
    "wordcloud_cli.exe is installed in "
    "'C:\\Users\\jsboi\\AppData\\Roaming\\Python\\Python313\\Scripts'"
    " which is not on PATH."
)


def test_normalize_bs_collapses_double_backslashes():
    """C538-L1: ``_normalize_bs`` collapses ``\\\\`` (Python str: 2 chars)
    to ``\\`` (1 char) so the v1 token guard and the L499 iterative-scrub
    loop's separator consume behave correctly on JSON-escaped paths.

    Idempotent (already single-bs lines are unchanged) and defensive
    (non-string input returned as-is).
    """
    assert _normalize_bs(_DOUBLE_BS_PIP_WARNING) == _SINGLE_BS_PIP_WARNING
    # Idempotent on already-normalized input.
    assert _normalize_bs(_SINGLE_BS_PIP_WARNING) == _SINGLE_BS_PIP_WARNING
    # Defensive on non-string input.
    assert _normalize_bs(None) is None  # type: ignore[arg-type]
    # Empty string is a no-op.
    assert _normalize_bs("") == ""
    # Non-leak plain prose is untouched.
    assert _normalize_bs("no backslashes here at all") == \
        "no backslashes here at all"


def test_has_leak_matches_double_bs_orchestration_log():
    """C538-L1: ``_has_leak`` MUST detect the doubled-backslash variant.

    The v1 hook's token guard ``"AppData\\Roaming\\Python" in text`` missed
    the doubled form entirely because the on-disk Python str contains
    ``\\\\`` (the literal double-backslash pair) NOT the single-bs token.
    Po-2024 reported this gap on 2026-07-14 via DM msg-20260714T172458:
    ``SemanticKernel-10-NotebookMaker-Python.ipynb`` cell[27] out[0] line[596]
    (pip WARNING for wordcloud_cli.exe install) had 7 doubled backslashes
    and the username ``jsboi`` stayed public.
    """
    # Pre-fix expectation: ``_has_leak(double_bs) == False`` (the bug).
    # Post-fix expectation: ``_has_leak(double_bs) == True`` (caught).
    assert _has_leak(_DOUBLE_BS_PIP_WARNING) is True, \
        "C538-L1: _has_leak must detect double-bs orchestration log"
    # Single-bs control still detects (no regression).
    assert _has_leak(_SINGLE_BS_PIP_WARNING) is True
    # Category label disambiguation also reports "pip" on the doubled form.
    assert _first_matching_label(_DOUBLE_BS_PIP_WARNING) == "pip"
    assert _first_matching_label(_SINGLE_BS_PIP_WARNING) == "pip"


def test_redact_line_double_backslash_orchestration_log():
    """C538-L1: ``_redact_line`` MUST strip the username from the
    doubled-backslash variant while preserving the trailing runtime
    pedagogy (``\\AppData\\Roaming\\Python\\Python313\\Scripts``).

    Critical: the username ``jsboi`` must be ENTIRELY removed from the
    output. The pre-fix behavior left the username intact (the L499 loop's
    ``while out[after_marker] not in ('\\', '/')`` misread the doubled
    ``\\\\`` as a single separator and consumed it, leaving
    ``\\jsboi\\AppData`` as a partial-leak garbage). Post-fix the
    normalized ``\\`` is the separator and the loop consumes the username
    properly.
    """
    redacted = _redact_line(_DOUBLE_BS_PIP_WARNING)
    # Username MUST be entirely removed.
    assert "jsboi" not in redacted, \
        "C538-L1: _redact_line must fully remove username on double-bs input, got: %r" % redacted
    assert "Users\\jsboi" not in redacted, \
        "C538-L1: _redact_line must fully remove 'Users\\jsboi' on double-bs input, got: %r" % redacted
    # Stable placeholder appears once (single leak marker per line).
    assert redacted.count("<USER_PATH>") == 1, \
        "C538-L1: expected exactly one <USER_PATH> placeholder, got: %r" % redacted
    # Runtime pedagogy preserved (AppData\\Roaming\\Python + Python313\\Scripts).
    runtime_token = "AppData\\Roaming\\Python"
    assert runtime_token in redacted, \
        "C538-L1: expected runtime token %r preserved, got: %r" % (runtime_token, redacted)
    scripts_token = "Python313\\Scripts"
    assert scripts_token in redacted, \
        "C538-L1: expected trailing relative path %r preserved, got: %r" % (scripts_token, redacted)
    # REDACT consistency: double-bs input and single-bs input must produce
    # the SAME redacted output (the in-memory normalize step collapses the
    # width difference).
    assert redacted == _redact_line(_SINGLE_BS_PIP_WARNING), \
        "C538-L1: double-bs and single-bs inputs must redact identically"
    # No doubled backslashes remain in the redacted output (the substitution
    # site re-encodes via json.dumps, which produces canonical single-bs).
    assert "\\\\" not in redacted, \
        "C538-L1: redacted output should not contain doubled backslashes, got: %r" % redacted


def test_strip_in_place_double_backslash_orchestration_log(tmp_path):
    """C538-L1: end-to-end ``strip_in_place`` on a notebook carrying the
    exact 10-NM cell[27] line[596] doubled-bs pip WARNING. Mirrors the
    po-2024 repo-wide scan finding — same shape, same content, must redact
    in place on disk.

    Verifies the JSON round-trip too: the on-disk ``"\\\\Users\\\\jsboi..."``
    raw bytes JSON-decode to a Python str with ``\\`` segments, the hook
    redacts that to ``<USER_PATH>\\...``, and the on-disk form is then
    ``"\\\\<USER_PATH>\\\\..."`` (canonical single-bs JSON escape width,
    strictly shorter than the doubled input).
    """
    # Build a notebook that embeds the exact WARNING sentence via a stream
    # output. List-form (the observed shape for ``text/plain`` outputs).
    out = _stream_output(_DOUBLE_BS_PIP_WARNING, form="list")
    cells = [_code(["import warnings"], outputs=[out], execution_count=27)]
    p = _write_nb(tmp_path / "double_bs_orchestration.ipynb", cells)
    # Pre-condition: scan sees exactly 1 leak line.
    assert count_leak_lines(p) == 1
    # Apply.
    found, fixed = strip_in_place(p)
    assert (found, fixed) == (1, 1)
    # Post-condition: scan sees 0 leak lines (idempotency).
    assert count_leak_lines(p) == 0
    # And the on-disk content is clean.
    nb = json.loads(p.read_text(encoding="utf-8"))
    text_after = nb["cells"][0]["outputs"][0]["text"]
    assert isinstance(text_after, list)
    cleaned = text_after[0]
    # Username entirely removed.
    assert "jsboi" not in cleaned, \
        "C538-L1: on-disk strip left 'jsboi' in cell output, got: %r" % cleaned
    # Runtime pedagogy preserved.
    assert "AppData\\Roaming\\Python" in cleaned, cleaned
    assert "<USER_PATH>" in cleaned, cleaned
    # The on-disk form has NO doubled backslashes (canonical single-bs JSON).
    assert "\\\\" not in cleaned, \
        "C538-L1: on-disk strip left doubled backslashes, got: %r" % cleaned


def test_redact_line_empty_and_non_string():
    """Defensive: empty / non-string input must not crash."""
    assert _redact_line("") == ""
    # Non-string input — caller invariant is to check ``_has_leak`` first
    # which itself returns False on non-strings, so this branch is defensive.
    assert _redact_line(None) is None  # type: ignore[arg-type]


# --- ACTIVE_CATEGORIES filter (L496 anti-rebinding) ---------------------

def test_active_categories_none_means_all():
    """The default (``None``) keeps the ALL-categories behaviour; this is the
    production deployment invariant the pre-commit hook relies on."""
    _smp.ACTIVE_CATEGORIES = None
    assert _has_leak(_PIP_LINE) is True
    assert _has_leak(_HF_LINE) is True
    assert _has_leak(_DISPLAY_LINE) is True


def test_active_categories_filter_to_pip_only():
    """With ``ACTIVE_CATEGORIES = {"pip"}``, ONLY pip matches. This is the
    triage mode a worker would use to ship a per-category batch PR
    (e.g. pip-only, conda-only) without re-introducing cross-cat churn.

    CRITICAL: the test mutates the **module global** via ``_smp.X = ...``
    (NOT ``from strip_machine_paths import ACTIVE_CATEGORIES; X = ...``).
    The latter rebinds the **test module's local namespace** and leaves the
    module untouched — pytest's ``_has_leak`` reads the module global
    directly, so the local rebind would be a silent no-op. See L496.
    """
    _smp.ACTIVE_CATEGORIES = {"pip"}
    assert _has_leak(_PIP_LINE) is True
    assert _has_leak(_IPYKERNEL_LINE) is False  # not in filter
    assert _has_leak(_CONDA_LINE) is False
    assert _has_leak(_HF_LINE) is False
    assert _has_leak(_OTHER_LINE) is False
    # NuGet also filtered out.
    assert _has_leak(_DISPLAY_LINE) is False


def test_active_categories_filter_to_nuget_only_backwards_compat():
    """A pure-nuget filter reproduces the v1 hook behaviour exactly — proves
    the multi-cat extension does not regress the merged #6563 surface."""
    _smp.ACTIVE_CATEGORIES = {"nuget"}
    assert _has_leak(_DISPLAY_LINE) is True
    assert _has_leak(_STREAM_LINE) is True
    assert _has_leak(_PIP_LINE) is False
    assert _has_leak(_CONDA_LINE) is False


def test_active_categories_filter_multi_subset():
    """Multi-category subset (e.g. ``{nuget, pip}``) works as intersection —
    common triage for batched PRs that touch two runtimes."""
    _smp.ACTIVE_CATEGORIES = {"nuget", "pip"}
    assert _has_leak(_DISPLAY_LINE) is True
    assert _has_leak(_PIP_LINE) is True
    assert _has_leak(_IPYKERNEL_LINE) is False
    assert _has_leak(_CONDA_LINE) is False
    assert _has_leak(_HF_LINE) is False
    assert _has_leak(_OTHER_LINE) is False


def test_active_categories_unknown_label_filter():
    """An unknown category label is silently ignored (the filter intersects
    with the canonical label set, so an empty intersection means nothing
    matches — i.e. ZERO leaks, even if the line is dirty)."""
    _smp.ACTIVE_CATEGORIES = {"unknown-runtime-xyz"}
    assert _has_leak(_PIP_LINE) is False
    assert _has_leak(_DISPLAY_LINE) is False


# --- strip_in_place REDACT behaviour ------------------------------------

def test_strip_python_display_list_form_redacts_in_place(tmp_path):
    """A pip AppData leak in ``text/plain`` list-form gets REDACTed in place:
    the runtime segment + warning message survive, only the ``C:\\Users\\<u>``
    prefix is replaced with ``<USER_PATH>\\``."""
    out = _display_output(_PIP_LINE, "text/plain", form="list")
    cells = [_code(["import warnings"], outputs=[out], execution_count=11)]
    p = _write_nb(tmp_path / "redact.ipynb", cells)
    outputs_with_leak, fixed = strip_in_place(p)
    assert (outputs_with_leak, fixed) == (1, 1)
    nb = json.loads(p.read_text(encoding="utf-8"))
    cell = nb["cells"][0]
    # execution_count preserved (C.2 invariant).
    assert cell["execution_count"] == 11
    # The list element got REDACTed, not dropped — the runtime segment
    # + warning message must still be present.
    redacted_line = cell["outputs"][0]["data"]["text/plain"][0]
    assert redacted_line.startswith("<USER_PATH>\\")
    assert "jsboi" not in redacted_line
    assert "AppData\\Roaming\\Python" in redacted_line
    assert "Failed to find CUDA." in redacted_line
    # Re-scan: zero leaks.
    assert count_leak_lines(p) == 0


def test_strip_python_stream_string_form_redacts(tmp_path):
    """String-form stream text gets REDACTed in place (not dropped)."""
    out = _stream_output(_PIP_LINE, form="str")
    cells = [_code(["import warnings"], outputs=[out], execution_count=12)]
    p = _write_nb(tmp_path / "stream_str.ipynb", cells)
    _, fixed = strip_in_place(p)
    assert fixed == 1
    nb = json.loads(p.read_text(encoding="utf-8"))
    text = nb["cells"][0]["outputs"][0]["text"]
    assert text.startswith("<USER_PATH>\\")
    assert "jsboi" not in text
    assert count_leak_lines(p) == 0


def test_strip_python_conda_redacts_warning_kept_intact(tmp_path):
    """The conda ``UserWarning: torch.nn.utils.weight_norm is deprecated``
    pedagogical content MUST survive the strip (C534-L1 REDACT, not DROP)."""
    out = _display_output(_CONDA_LINE, "text/plain", form="list")
    cells = [_code(["import torch.nn.utils.weight_norm as wn"], outputs=[out])]
    p = _write_nb(tmp_path / "conda.ipynb", cells)
    _, fixed = strip_in_place(p)
    assert fixed == 1
    nb = json.loads(p.read_text(encoding="utf-8"))
    line = nb["cells"][0]["outputs"][0]["data"]["text/plain"][0]
    assert "weight_norm is deprecated" in line  # pedagogical message preserved
    assert "jsboi" not in line
    assert "mcp-jupyter-py310" in line  # conda env name preserved
    assert count_leak_lines(p) == 0


def test_strip_nuget_drops_element_keeps_list_shape(tmp_path):
    """Backwards-compat: the NuGet branch still DROPs leak elements in
    list-form (not REDACTs) — this is the surface merged via #6567 and
    changing it would re-open the already-merged batch."""
    out = _display_output(_DISPLAY_LINE, "text/plain", form="list")
    cells = [_code(["#r \"nuget:X\""], outputs=[out], execution_count=9)]
    p = _write_nb(tmp_path / "nuget.ipynb", cells)
    _, fixed = strip_in_place(p)
    assert fixed == 1
    nb = json.loads(p.read_text(encoding="utf-8"))
    tp = nb["cells"][0]["outputs"][0]["data"]["text/plain"]
    # The NuGet leak element is DROPPED, not redacted.
    assert all("Loading extensions from" not in (l or "") for l in tp)
    assert all("jsboi" not in (l or "") for l in tp)


def test_strip_redact_idempotent(tmp_path):
    """Re-running ``strip_in_place`` on a REDACTed file is a no-op (zero
    leaks, no further mutation). Mirrors the NuGet idempotency invariant."""
    out = _display_output(_PIP_LINE, "text/plain", form="list")
    cells = [_code(["import warnings"], outputs=[out])]
    p = _write_nb(tmp_path / "idem2.ipynb", cells)
    strip_in_place(p)
    before = p.read_text(encoding="utf-8")
    outputs_with_leak, fixed = strip_in_place(p)
    assert (outputs_with_leak, fixed) == (0, 0)
    assert p.read_text(encoding="utf-8") == before


def test_strip_mixed_categories_one_cell_redact_then_drop(tmp_path):
    """Both NuGet (DROP) and pip (REDACT) leaks in the same cell: each gets
    its strategy applied. NuGet element dropped from list, pip element
    REDACTed in place."""
    out = {"output_type": "display_data",
           "data": {"text/plain": [_DISPLAY_LINE, _PIP_LINE]},
           "metadata": {}}
    cells = [_code(["mixed"], outputs=[out], execution_count=14)]
    p = _write_nb(tmp_path / "mixed.ipynb", cells)
    _, fixed = strip_in_place(p)
    assert fixed == 2
    nb = json.loads(p.read_text(encoding="utf-8"))
    tp = nb["cells"][0]["outputs"][0]["data"]["text/plain"]
    # NuGet dropped.
    assert not any("Loading extensions from" in (l or "") for l in tp)
    # pip REDACTed (preserved with username prefix gone).
    assert any(l.startswith("<USER_PATH>\\AppData\\Roaming\\Python") for l in tp)
    assert count_leak_lines(p) == 0


# ---------------------------------------------------------------------------
# Negative-detection contracts (ported from scripts/tests/test_strip_machine_paths.py
# tranche #10066 tranche 8, see #10103 — pinning the 4 negative-detection
# contracts that keep ``_has_leak`` from over-matching on benign prose)
# ---------------------------------------------------------------------------

def test_has_leak_tilde_home_placeholder_not_leak():
    """The dotnet-interactive tilde variant (``~\\.nuget\\...``) is the HOME
    placeholder — no username, so NOT a leak (must stay untouched).
    Pinned: cf. ``#6537`` review on the initial implementation."""
    assert _has_leak("~\\.nuget\\packages\\dotnet.interactive\\1.0.0") is False


def test_has_leak_token_without_username_not_leak():
    """A bare cache token (no ``Users\\<u>``) is not a leak."""
    assert _has_leak("Loading from .nuget\\packages\\foo") is False


def test_has_leak_username_without_token_not_leak():
    """A ``Users\\`` path with NO runtime cache token is not a category-A leak."""
    assert _has_leak("C:\\Users\\bob\\Desktop\\notes.txt") is False


def test_has_leak_plain_text_not_leak():
    """Plain output with no path-shaped strings is not a leak."""
    assert _has_leak("just some output with no paths") is False


# ---------------------------------------------------------------------------
# RedactLine trailing-relative contract (ported from #10066 tranche 8 / #10103)
# ---------------------------------------------------------------------------

def test_redact_line_preserves_trailing_relative_path():
    """The pedagogical content (library path after the cache token) is kept
    verbatim: only the username prefix is replaced by ``<USER_PATH>``.

    Without this pin, a future refactor of ``_redact_line`` that drops the
    trailing leaf (e.g. ``.dll`` filename) would silently erase the runtime
    token that's the whole point of the warning students see.
    """
    line = "C:\\Users\\jsboi\\.nuget\\packages\\microsoft.dotnet.interactive\\1.0.0\\dllexport.dll"
    out = _redact_line(line)
    assert "jsboi" not in out
    assert "<USER_PATH>" in out
    # Trailing relative path (the cache token + library leaf) survives.
    assert ".nuget\\packages\\microsoft.dotnet.interactive\\1.0.0\\dllexport.dll" in out


def test_redact_line_drive_letter_prefix_consumed():
    """``C:\\Users\\<u>\\...`` → ``<USER_PATH>\\...`` (drive letter dropped).

    The drive letter is a Windows-only artifact and must NOT survive in the
    redacted output (cross-platform readability).
    """
    line = "C:\\Users\\jsboi\\.nuget\\packages\\foo"
    out = _redact_line(line)
    assert "jsboi" not in out
    # Drive letter must NOT appear in the redacted prefix (the placeholder
    # occupies the position).
    assert not out.startswith("C:\\")
    assert out.startswith("<USER_PATH>")


def test_redact_line_idempotent_after_redaction():
    """Re-running ``_redact_line`` on an already-redacted line is a no-op:
    ``REDACTED_PATH`` carries no username marker, so the second pass is
    inert. This is what makes ``--apply-all`` safe to run repeatedly.
    """
    for line in (_PIP_LINE, _DISPLAY_LINE, _STREAM_LINE, _HF_LINE, _CONDA_LINE):
        once = _redact_line(line)
        twice = _redact_line(once)
        assert once == twice, f"redact_line not idempotent on {line!r}"


# ---------------------------------------------------------------------------
# Notebook-level error paths (ported from #10066 tranche 8 / #10103)
# ---------------------------------------------------------------------------

def test_count_skips_markdown_cells(tmp_path):
    """``count_leak_lines`` only scans code-cell outputs — a markdown cell
    carrying a path-looking string is not a leak (path is content, not
    a runtime artifact)."""
    nb = _nb([
        {"cell_type": "markdown",
         "source": ["some text C:\\Users\\jsboi\\.nuget\\packages\\foo"]},
        _code(["x = 1"], outputs=[]),
    ])
    p = tmp_path / "md.ipynb"
    p.write_text(json.dumps(nb), encoding="utf-8")
    assert count_leak_lines(p) == 0


def test_count_returns_zero_on_missing_file(tmp_path):
    """A missing path returns 0 (not an exception): the helper is a
    counter, callers chain ``count`` without try/except."""
    assert count_leak_lines(tmp_path / "does_not_exist.ipynb") == 0


def test_find_returns_empty_on_missing_file(tmp_path):
    """Mirror of ``test_count_returns_zero_on_missing_file`` for the locator
    variant: returns ``[]``, not raise."""
    assert find_leak_outputs(tmp_path / "does_not_exist.ipynb") == []


def test_count_returns_zero_on_invalid_json(tmp_path):
    """A malformed notebook JSON is treated as zero-leak (don't crash on
    scanner noise — the reporter degrades gracefully, the operator
    surfaces the parse error separately if needed)."""
    bad = tmp_path / "bad.ipynb"
    bad.write_text("{not valid json", encoding="utf-8")
    assert count_leak_lines(bad) == 0


# ---------------------------------------------------------------------------
# CLI --scan subprocess contract (ported from #10066 tranche 8 / #10103 —
# canon had no CLI subprocess coverage before this port)
# ---------------------------------------------------------------------------

# Path to the script-under-test, resolved at import time so the subprocess
# tests point at the live source (not a stale installed copy).
_SMP_SCRIPT = Path(__file__).resolve().parent.parent / "environnement" / "strip_machine_paths.py"


def _cli(*args, timeout=60):
    """Run ``strip_machine_paths.py`` with the given args and return the
    completed ``subprocess.CompletedProcess``."""
    return subprocess.run(
        [sys.executable, str(_SMP_SCRIPT), *args],
        capture_output=True, text=True, encoding="utf-8",
        errors="replace", timeout=timeout,
    )


def test_cli_scan_clean_notebook_reports_no_defect(tmp_path):
    """``--scan <path>`` is a dry-run reporter: exit 0, no ``[DEFECT]`` in
    stdout for a clean notebook. The gate signal (exit 1) only fires under
    ``--scan-all --check`` (separate code path)."""
    cells = [_code(["print('x')"], outputs=[_stream_output("all good\n")])]
    p = _write_nb(tmp_path / "clean.ipynb", cells)
    r = _cli("--scan", str(p))
    assert r.returncode == 0, r.stderr
    assert "[DEFECT]" not in r.stdout
    assert "0 notebook(s) carrying 0 leak" in r.stdout


def test_cli_scan_leaky_notebook_reports_defect(tmp_path):
    """``--scan`` flags defects inline (``[DEFECT]`` + summary line) but
    still exits 0 — it is a reporter, not a gate. Use ``--scan-all --check``
    for the gating CI exit code."""
    out = _stream_output(
        "C:\\Users\\jsboi\\.nuget\\packages\\foo\\1.0.0\\bar.dll\n")
    cells = [_code(["pass"], outputs=[out])]
    p = _write_nb(tmp_path / "leak.ipynb", cells)
    r = _cli("--scan", str(p))
    assert r.returncode == 0, r.stderr
    assert "[DEFECT]" in r.stdout
    assert "leak.ipynb" in r.stdout
    assert "1 notebook(s) carrying 1 leak" in r.stdout


def test_cli_scan_missing_path_exits_two(tmp_path):
    """A missing path triggers ``argparse.parser.error`` — exit code 2 with
    a friendly stderr message and no Python traceback. Operators relying on
    ``--scan`` in shell pipelines can branch on ``$? == 2`` to distinguish
    'path typo' from 'real defects found'."""
    r = _cli("--scan", str(tmp_path / "nope.ipynb"))
    assert r.returncode == 2, (
        f"expected exit 2 (argparse error), got {r.returncode}. "
        f"stderr={r.stderr!r}"
    )
    assert "Traceback" not in r.stderr
    assert "path not found" in r.stderr.lower()

# Custom absolute NuGet caches seen in the 26239 and 26249 E2E outputs.
_REAL_CUSTOM_BANNER = (
    'Loading extensions from `/workspace/coursia-toolchains/nuget/skiasharp/'
    '2.88.6/interactive-extensions/dotnet/SkiaSharp.DotNet.Interactive.dll`'
)


@pytest.mark.parametrize('banner', [
    _REAL_CUSTOM_BANNER,
    _REAL_CUSTOM_BANNER + '\n',
    'Loading extensions from `/opt/shared cache/pkg.name/1.2.3-beta.1/'
    'interactive-extensions/dotnet/Extension.dll`',
    'Loading extensions from `D:\\cache\\pkg\\1.0.0\\interactive-extensions\\dotnet\\Ext.dll`',
    'Loading extensions from `\\\\server\\cache\\pkg\\1.0.0\\interactive-extensions\\dotnet\\Ext.dll`',
])
def test_custom_nuget_banner_is_detected(banner):
    assert _has_leak(banner)
    assert _first_matching_label(banner) == 'nuget'


@pytest.mark.parametrize('banner', [
    _REAL_CUSTOM_BANNER.replace('/workspace/', '~/workspace/'),
    _REAL_CUSTOM_BANNER.replace('/workspace/', './workspace/'),
    _REAL_CUSTOM_BANNER.replace('Loading extensions from ', 'Loaded extensions from '),
    _REAL_CUSTOM_BANNER.replace('`', ''),
    _REAL_CUSTOM_BANNER.replace('/interactive-extensions/', '/lib/'),
    _REAL_CUSTOM_BANNER.replace('/2.88.6/', '/latest/'),
    _REAL_CUSTOM_BANNER.replace('.dll`', '.pdb`'),
    'scientific result\n' + _REAL_CUSTOM_BANNER,
    _REAL_CUSTOM_BANNER + '\nscientific result',
])
def test_custom_nuget_near_matches_are_preserved(banner):
    assert not _has_leak(banner)


def test_custom_nuget_category_filter():
    from environnement import strip_machine_paths as smp

    smp.ACTIVE_CATEGORIES = {'pip'}
    assert not _has_leak(_REAL_CUSTOM_BANNER)
    smp.ACTIVE_CATEGORIES = {'nuget'}
    assert _has_leak(_REAL_CUSTOM_BANNER)


@pytest.mark.parametrize('form', ['list', 'string'])
def test_custom_nuget_surgical_and_idempotent(tmp_path, form):
    # Two matching real-world banners plus nearby output and notebook state.
    banner_value = [_REAL_CUSTOM_BANNER] if form == 'list' else _REAL_CUSTOM_BANNER
    keep = 'scientific result\n' + _REAL_CUSTOM_BANNER
    cells = [_code(['# source must survive\n', 'print("scientific result")\n'], [
        {'output_type': 'display_data', 'metadata': {'tag': 'retained'},
         'data': {'text/plain': banner_value, 'image/svg+xml': ['<svg/>']}},
        _stream_output(keep),
        _display_output('ordinary result'),
    ], execution_count=19)]
    p = _write_nb(tmp_path / 'real-banner.ipynb', cells)
    before = json.loads(p.read_text(encoding='utf-8'))
    assert count_leak_lines(p) == 1
    assert find_leak_outputs(p) == [(0, 0, 'text/plain')]
    assert strip_in_place(p) == (1, 1)
    after = json.loads(p.read_text(encoding='utf-8'))
    expected = json.loads(json.dumps(before))
    expected['cells'][0]['outputs'][0]['data']['text/plain'] = [] if form == 'list' else ''
    assert after == expected
    clean_bytes = p.read_bytes()
    assert strip_in_place(p) == (0, 0)
    assert p.read_bytes() == clean_bytes


@pytest.mark.parametrize('form', ['list', 'string'])
def test_matching_metadata_and_non_code_fields_are_byte_preserved(tmp_path, form):
    value = [_REAL_CUSTOM_BANNER] if form == 'list' else _REAL_CUSTOM_BANNER
    nb = _nb([
        {'cell_type': 'markdown', 'metadata': {'text/plain': value},
         'source': [_REAL_CUSTOM_BANNER]},
        _code(['pass\n'], [_display_output(_REAL_CUSTOM_BANNER, form=form)]),
    ])
    nb['metadata'] = {'text/plain': value, 'text': value}
    p = tmp_path / 'metadata.ipynb'
    p.write_text(json.dumps(nb, indent=2), encoding='utf-8')
    raw_before = p.read_text(encoding='utf-8')
    needle = json.dumps(_REAL_CUSTOM_BANNER)
    # Locate the output after its output_type; metadata copies remain untouched.
    position = raw_before.index(needle, raw_before.index('"output_type": "display_data"'))
    expected = (raw_before[:position] + ('' if form == 'list' else '""')
                + raw_before[position + len(needle):])
    assert strip_in_place(p) == (1, 1)
    assert p.read_text(encoding='utf-8') == expected
    assert json.loads(expected)['metadata'] == nb['metadata']


def test_custom_banner_preserves_crlf_and_neighbor_elements(tmp_path):
    nb = _nb([_code(['pass\n'], [{
        'output_type': 'display_data', 'metadata': {},
        'data': {'text/plain': ['before', _REAL_CUSTOM_BANNER, 'after']},
    }])])
    raw = json.dumps(nb, indent=2).replace('\n', '\r\n').encode()
    p = tmp_path / 'crlf.ipynb'
    p.write_bytes(raw)
    needle = (json.dumps(_REAL_CUSTOM_BANNER) + ',').encode()
    assert strip_in_place(p) == (1, 1)
    # Only the banner and its separator are removed; line endings are intact.
    assert p.read_bytes() == raw.replace(needle, b'', 1)
    assert json.loads(p.read_bytes())['cells'][0]['outputs'][0]['data']['text/plain'] == ['before', 'after']


@pytest.mark.parametrize(('category', 'cache'), [
    ('pip', r'AppData\Roaming\Python\cache'),
    ('hf', r'.cache\huggingface\cache'),
])
def test_banner_overlap_respects_non_nuget_category(tmp_path, category, cache):
    from environnement import strip_machine_paths as smp

    smp.ACTIVE_CATEGORIES = {category}
    banner = (f'Loading extensions from `C:\\Users\\alice\\{cache}\\pkg\\1.0.0\\'
              'interactive-extensions\\dotnet\\Ext.dll`')
    p = _write_nb(tmp_path / 'overlap.ipynb', [_code(['pass\n'], [_display_output(banner)])])
    assert _has_leak(banner)
    assert _first_matching_label(banner) == category
    assert strip_in_place(p) == (1, 1)
    result = json.loads(p.read_text(encoding='utf-8'))['cells'][0]['outputs'][0]['data']['text/plain'][0]
    assert result.startswith('Loading extensions from `<USER_PATH>')
    assert 'alice' not in result
    assert result.endswith('interactive-extensions\\dotnet\\Ext.dll`')
    assert strip_in_place(p) == (0, 0)


def test_adjacent_drop_runs_and_redactions_preserve_complete_json(tmp_path):
    """Exhaust all DROP/REDACT/keep sequences through length five."""
    from itertools import product

    warning = (r'warning C:\Users\alice\AppData\Roaming\Python\Python313'
               r'\site-packages\m.py: detail')
    redacted = (r'warning <USER_PATH>\AppData\Roaming\Python\Python313'
                r'\site-packages\m.py: detail')
    values = {'D': _REAL_CUSTOM_BANNER, 'R': warning, 'K': 'science é [x]'}
    for size in range(1, 6):
        for sequence in product('DRK', repeat=size):
            if 'D' not in sequence:
                continue
            original = _nb([_code(['source'], [{
                'output_type': 'display_data',
                'metadata': {'text/plain': [_REAL_CUSTOM_BANNER]},
                'data': {'text/plain': [values[k] for k in sequence],
                         'image/svg+xml': ['<svg/>']},
            }])])
            expected = json.loads(json.dumps(original))
            expected['cells'][0]['outputs'][0]['data']['text/plain'] = [
                redacted if k == 'R' else values[k] for k in sequence if k != 'D'
            ]
            p = tmp_path / 'runs.ipynb'
            p.write_text(json.dumps(original, ensure_ascii=False, separators=(',', ':')),
                         encoding='utf-8')
            count = sequence.count('D') + sequence.count('R')
            assert strip_in_place(p) == (1, count), sequence
            # json.loads must succeed before checking the exact bytes and data.
            assert json.loads(p.read_bytes()) == expected, sequence
            assert p.read_bytes() == json.dumps(expected, ensure_ascii=False,
                                                separators=(',', ':')).encode(), sequence
            clean = p.read_bytes()
            assert strip_in_place(p) == (0, 0), sequence
            assert p.read_bytes() == clean, sequence
