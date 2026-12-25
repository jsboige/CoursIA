#!/usr/bin/env python3
"""Tests for the discovery variant of strip_probe_banner.py and its reporting.

Split from ``test_strip_probe_banner.py``, which holds the probe-banner and
empty-envelope tests: together they passed the 800-line ceiling set for new
scripts (``scripts/tests/test_script_size_ratchet.py``).
"""

import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from environnement.strip_probe_banner import (
    BANNER_SIGNATURES,
    DISCOVERY_VARIANT_SIGNATURES,
    PROBE_SIGNATURES,
    count_banner_lines,
    count_banner_units,
    count_defects,
    count_discovery_outputs,
    has_banner,
    has_discovery_variant,
    strip_banner_in_place,
)
from test_strip_probe_banner import _code, _write_nb

ORGAN = (Path(__file__).resolve().parent.parent / "environnement"
         / "strip_probe_banner.py")


# ---------------------------------------------------------------------------
# The "this cell" discovery bootstrap — a SECOND, distinct banner (#23530)
# ---------------------------------------------------------------------------

def _discovery_output() -> dict:
    """Synthetic "this cell" discovery bootstrap output.

    Mirrors the shape measured on the inherited corpus (2026-10-30): a WHOLE
    ``display_data`` output whose ``data`` carries exactly ``text/html``,
    holding the discovery div plus a require.js bootstrap that fetches
    ``${rootUrl}discovery``. It embeds NONE of the three
    ``PROBE_SIGNATURES`` -- that is precisely why it needs its own set.
    """
    lines = [
        "\r\n",
        "<div>\r\n",
        "    <div id='dotnet-interactive-this-cell-$CACHE_BUSTER$' style='display: none'>\r\n",
        "        The below script needs to be able to find the current output cell; this is an easy method to get it.\r\n",
        "    </div>\r\n",
        "    <script type='text/javascript'>\r\n",
        "    const rootUrl = document.baseURI;\r\n",
        "    let response = await timeout(1000, fetch(`${rootUrl}discovery`, {\r\n",
        "        method: 'POST',\r\n",
        "        cache: 'no-cache',\r\n",
        "        mode: 'cors',\r\n",
        "    }));\r\n",
        "    </script>\r\n",
        "</div>\r\n",
    ]
    return {
        "output_type": "display_data",
        "data": {"text/html": lines},
        "metadata": {},
    }


def _probe_only_output() -> dict:
    """A probeAddresses banner output WITHOUT any discovery token.

    Used to keep the "both variants" test independent of the shared fixture
    (the historical ``_banner_html`` fixture also embeds the discovery div).
    """
    return {
        "output_type": "display_data",
        "data": {"text/html": ["<div>\r\n", "probeAddresses();\r\n", "</div>\r\n"]},
        "metadata": {},
    }


class TestDiscoveryVariant:
    """The discovery bootstrap is detected by the guard set and stripped by
    its OWN step.

    The guard-facing ``BANNER_SIGNATURES`` absorbed the discovery token only
    after the #23530 sweep drove the residue to 0 (24 carriers stripped
    2026-12-24); before that, widening it reported the inherited residue
    (177 notebooks measured 2026-10-30) as new defects — the widening
    measured and reverted on #22728. The probe *stripper* still restricts
    itself to ``PROBE_SIGNATURES``: dropping only the signature-bearing line
    of a discovery output would leave a broken bootstrap behind.
    """

    def test_discovery_signature_is_in_the_guard_set_but_not_the_probe_set(self):
        assert "dotnet-interactive-this-cell" in BANNER_SIGNATURES
        assert "dotnet-interactive-this-cell" not in PROBE_SIGNATURES
        assert DISCOVERY_VARIANT_SIGNATURES == ("dotnet-interactive-this-cell",)
        assert set(DISCOVERY_VARIANT_SIGNATURES) & set(PROBE_SIGNATURES) == set()

    def test_guard_detection_flags_a_discovery_blob(self):
        blob = _discovery_output()["data"]["text/html"]
        assert has_banner(blob) is True, "the guard flags it since the #23530 sweep"
        assert has_banner(blob, PROBE_SIGNATURES) is False
        assert has_discovery_variant(blob) is True

    def test_count_discovery_outputs_counts_outputs_not_lines(self, tmp_path):
        cells = [_code(["x = 1\r\n"], outputs=[_discovery_output()])]
        nb = _write_nb(tmp_path / "x.ipynb", cells)

        assert count_discovery_outputs(str(nb)) == 1
        assert count_banner_units(str(nb), "discovery") == 1
        # The probe APPLY units stay at zero on a discovery-only notebook:
        # the probe stripper leaves it to the discovery step.
        assert count_banner_units(str(nb), "probe") == 0
        # Detection (count_defects / --check) flags it via the full set.
        assert count_banner_lines(str(nb)) == 1
        assert count_defects(str(nb), "probe") == 1

    def test_strip_removes_the_whole_output(self, tmp_path):
        other = {"output_type": "stream", "name": "stdout", "text": ["hi\r\n"]}
        cells = [_code(["Console.WriteLine(1);\r\n"],
                       outputs=[_discovery_output(), other], execution_count=7)]
        nb = _write_nb(tmp_path / "x.ipynb", cells)

        found, fixed = strip_banner_in_place(str(nb), "discovery")
        assert (found, fixed) == (1, 1)

        new_nb = json.loads(nb.read_text(encoding="utf-8"))
        cell = new_nb["cells"][0]
        assert cell["execution_count"] == 7, "execution_count preserved"
        assert len(cell["outputs"]) == 1, "the banner output is gone"
        assert cell["outputs"][0] == other, "the real output is byte-identical"
        assert "dotnet-interactive-this-cell" not in nb.read_text(encoding="utf-8")

    def test_source_is_never_touched(self, tmp_path):
        source = ["Console.WriteLine(\"dotnet-interactive-this-cell\");\r\n"]
        cells = [_code(source, outputs=[_discovery_output()], execution_count=2)]
        nb = _write_nb(tmp_path / "x.ipynb", cells)

        strip_banner_in_place(str(nb), "discovery")

        new_nb = json.loads(nb.read_text(encoding="utf-8"))
        assert new_nb["cells"][0]["source"] == source

    def test_idempotent(self, tmp_path):
        cells = [_code(["x = 1\r\n"], outputs=[_discovery_output()])]
        nb = _write_nb(tmp_path / "x.ipynb", cells)

        assert strip_banner_in_place(str(nb), "discovery") == (1, 1)
        before = nb.read_bytes()
        assert strip_banner_in_place(str(nb), "discovery") == (0, 0)
        assert nb.read_bytes() == before

    def test_mixed_output_is_refused_not_destroyed(self, tmp_path):
        mixed = {
            "output_type": "display_data",
            "data": {"text/plain": ["42\r\n"],
                     "text/html": _discovery_output()["data"]["text/html"]},
            "metadata": {},
        }
        cells = [_code(["x = 1\r\n"], outputs=[mixed])]
        nb = _write_nb(tmp_path / "x.ipynb", cells)
        before = nb.read_bytes()

        found, fixed = strip_banner_in_place(str(nb), "discovery")
        assert found == 1, "the unit is counted"
        assert fixed == 0, "but refused: blanking it would destroy a real result"
        assert nb.read_bytes() == before

    def test_variant_both_strips_probe_and_discovery(self, tmp_path):
        cells = [_code(["x = 1\r\n"],
                       outputs=[_probe_only_output(), _discovery_output()])]
        nb = _write_nb(tmp_path / "x.ipynb", cells)

        found, fixed = strip_banner_in_place(str(nb), "both")
        assert found == fixed, "every counted unit is removed"
        assert count_banner_lines(str(nb)) == 0
        assert count_discovery_outputs(str(nb)) == 0
        new_nb = json.loads(nb.read_text(encoding="utf-8"))
        outs = new_nb["cells"][0]["outputs"]
        # The probe output KEEPS its non-signature lines -- the historical
        # probe behaviour drops only the banner-bearing elements (asserted by
        # TestStripBannerSafety). The discovery output is removed as a whole.
        assert len(outs) == 1
        assert all(
            not any(sig in line for sig in BANNER_SIGNATURES)
            for line in outs[0]["data"]["text/html"]
        )

    def test_default_variant_leaves_the_discovery_bootstrap_alone(self, tmp_path):
        # The default path (the pre-commit hook and the guard) must not
        # silently start stripping the discovery bootstrap: that widening is
        # a separate, sweep-gated decision (#23530).
        cells = [_code(["x = 1\r\n"], outputs=[_discovery_output()])]
        nb = _write_nb(tmp_path / "x.ipynb", cells)
        before = nb.read_bytes()

        strip_banner_in_place(str(nb))

        assert nb.read_bytes() == before

    # --- Gardes de forme (revue NanoClaw, 2026-10-30T14:34Z) --------------

    def test_string_form_strips_two_outputs_without_offset_drift(self, tmp_path):
        # The string form edits the raw text in place. Capturing every match
        # offset once and then rewriting left-to-right splices the JSON at the
        # wrong place from the SECOND output on, because each edit shrinks the
        # file. Two string-form outputs is the smallest case that exposes it.
        html = "".join(_discovery_output()["data"]["text/html"])
        first = {"output_type": "display_data", "data": {"text/html": html},
                 "metadata": {}}
        second = {"output_type": "display_data", "data": {"text/html": html},
                  "metadata": {}}
        cells = [_code(["x = 1\r\n"], outputs=[first, second], execution_count=3)]
        nb = _write_nb(tmp_path / "x.ipynb", cells)

        found, fixed = strip_banner_in_place(str(nb), "discovery")

        assert (found, fixed) == (2, 2)
        new_nb = json.loads(nb.read_text(encoding="utf-8"))
        assert count_discovery_outputs(str(nb)) == 0
        # The JSON must still parse and the cell must keep its identity: a
        # drifted splice truncates the document or the neighbouring keys.
        assert new_nb["cells"][0]["execution_count"] == 3
        assert new_nb["cells"][0]["source"] == ["x = 1\r\n"]

    def test_output_with_sibling_real_content_is_refused(self, tmp_path):
        # Mime keys are exactly ["text/html"], so the key check alone would
        # call this strippable and delete the whole list body -- destroying
        # the table. The structural guard (one balanced <div> block, nothing
        # else) is what refuses it.
        bootstrap = _discovery_output()["data"]["text/html"]
        polluted = dict(_discovery_output())
        polluted["data"] = {"text/html": list(bootstrap) + ["<table>result</table>"]}
        cells = [_code(["x = 1\r\n"], outputs=[polluted])]
        nb = _write_nb(tmp_path / "x.ipynb", cells)
        before = nb.read_bytes()

        found, fixed = strip_banner_in_place(str(nb), "discovery")

        assert found == 1, "the unit is counted"
        assert fixed == 0, "but refused: the table would be destroyed"
        assert nb.read_bytes() == before

    def test_source_quoting_the_wrapper_is_never_touched(self, tmp_path):
        # The string-form pattern anchors on `"text/html": "<...>"`, which also
        # appears inside a cell's `source` when that cell quotes the literal.
        # Only a match decoding to the EXACT string of a target output is
        # rewritten, so the docstring's "output-only" promise is structural.
        html = "".join(_discovery_output()["data"]["text/html"])
        quoted = '"text/html": ' + json.dumps(html) + "\r\n"
        cells = [
            _code([quoted], outputs=[]),
            _code(["x = 1\r\n"], outputs=[_discovery_output()]),
        ]
        nb = _write_nb(tmp_path / "x.ipynb", cells)

        found, fixed = strip_banner_in_place(str(nb), "discovery")

        assert found == fixed == 1
        new_nb = json.loads(nb.read_text(encoding="utf-8"))
        assert new_nb["cells"][0]["source"] == [quoted], "source must be intact"
        assert count_discovery_outputs(str(nb)) == 0


class TestApplyReporting:
    """`--apply` must never report a repair it did not make (#34317 point 3).

    Under the default probe variant, a discovery-only notebook is detected
    (full BANNER_SIGNATURES) but the probe strip removes nothing; the
    report used to print [FIXED] because 0 fixed equalled 0 expected.
    The working invocation is `--variant both --apply <path>` (--apply is
    nargs="+", so the option must precede the paths).
    """

    def _run(self, *argv: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, str(ORGAN), *argv],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
        )

    def test_probe_apply_does_not_claim_fixed_on_discovery_only(self, tmp_path):
        # Stage under the repo (pytest tmp_path may sit on another drive
        # than the worktree, where os.path.relpath raises).
        staging = Path.cwd() / ".tmp-strip-reporting-test"
        staging.mkdir(exist_ok=True)
        try:
            nb = _write_nb(staging / "disc.ipynb",
                           [_code(["x = 1"], outputs=[_discovery_output()])])
            before = nb.read_bytes()

            result = self._run("--apply", str(nb))

            assert "[FIXED]" not in result.stdout
            assert "[SKIP]" in result.stdout
            assert nb.read_bytes() == before, "probe strip must not touch it"

            result = self._run("--variant", "both", "--apply", str(nb))
            assert "[FIXED]" in result.stdout
            assert count_discovery_outputs(str(nb)) == 0
        finally:
            for child in staging.iterdir():
                child.unlink()
            staging.rmdir()
