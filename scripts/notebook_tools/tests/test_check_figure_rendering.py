"""Tests for check_figure_rendering.py — figure outputs the reader will
never see (#26690, demand 2; founding case PR #26613).

Pins the three-finding contract and its deliberate silences: a healthy SVG
served as text/html is invisible on the GitHub renderer (SVG_IN_HTML), a
drawing-less or unclosed SVG renders blank (BROKEN_SVG), a PNG decoding
under the floor is mechanically empty (TINY_PNG) -- while a healthy SVG
under its own mime, a substantial PNG, a rich HTML table carrying a small
decorative SVG icon, and text-only outputs all stay silent. Diff bounding:
only cells added, source-changed or output-changed since base are judged.
No network, no kernel.
"""
import base64
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from check_figure_rendering import (analyze, analyze_diff, run,
                                    DOMINANCE_FRACTION)

HEALTHY_SVG = (
    "<svg xmlns='http://www.w3.org/2000/svg' width='10' height='10'>"
    "<rect width='10' height='10' fill='white'/>"
    "<path d='M 0 0 L 10 10' stroke='black'/></svg>"
)
EMPTY_SVG = (
    "<svg xmlns='http://www.w3.org/2000/svg' width='10' height='10'>"
    "</svg>"
)


def out(data):
    return {"output_type": "display_data", "data": data}


def code_cell(outputs):
    return {"cell_type": "code", "source": ["x=1"], "outputs": outputs}


def nb(cells):
    return {"cells": list(cells)}


def kinds(findings):
    return sorted(f["kind"] for f in findings)


def test_founding_case_svg_in_html():
    # The .NET SvgMarkup formatter registers "text/html": renders locally,
    # sanitised away by the GitHub notebook renderer.
    got = analyze(nb([code_cell([out({"text/html": [HEALTHY_SVG]})])]))
    assert kinds(got) == ["SVG_IN_HTML"]


def test_svg_own_mime_is_silent():
    got = analyze(nb([code_cell([out({"image/svg+xml": [HEALTHY_SVG]})])]))
    assert got == []


def test_svg_without_drawing_element_is_broken():
    got = analyze(nb([code_cell([out({"image/svg+xml": [EMPTY_SVG]})])]))
    assert kinds(got) == ["BROKEN_SVG"]


def test_unclosed_svg_in_html_is_broken():
    got = analyze(nb([code_cell([out({"text/html": HEALTHY_SVG[:30]})])]))
    assert kinds(got) == ["BROKEN_SVG"]


def test_decoration_in_rich_html_is_not_dominant():
    html = ("<table><tr><td>mesured results table</td></tr></table>"
            + HEALTHY_SVG)
    got = analyze(nb([code_cell([out({"text/html": html})])]))
    assert got == []


def test_substantial_png_is_silent():
    b64 = base64.b64encode(b"x" * 5000).decode()
    got = analyze(nb([code_cell([out({"image/png": b64})])]))
    assert got == []


def test_tiny_png_is_flagged():
    b64 = base64.b64encode(b"\x89PNG\r\n\x1a\n" + b"x" * 40).decode()
    got = analyze(nb([code_cell([out({"image/png": b64})])]))
    assert kinds(got) == ["TINY_PNG"]


def test_stream_output_is_silent():
    got = analyze(nb([code_cell([{"output_type": "stream",
                                  "name": "stdout", "text": ["ok"]}])]))
    assert got == []


def test_diff_bounding_skips_unchanged_and_judges_added():
    base = nb([code_cell([out({"text/html": [HEALTHY_SVG]})]),
               code_cell([out({"image/png": base64.b64encode(b"y" * 5000).decode()})])])
    same = nb([code_cell([out({"text/html": [HEALTHY_SVG]})]),
               code_cell([out({"image/png": base64.b64encode(b"y" * 5000).decode()})])])
    assert analyze_diff(base, same) == []
    grown = nb([code_cell([out({"text/html": [HEALTHY_SVG]})]),
                code_cell([out({"text/html": [HEALTHY_SVG]})])])
    got = analyze_diff(base, grown)
    assert [(f["cell"], f["kind"]) for f in got] == [(1, "SVG_IN_HTML")]


def test_run_census_counts_by_kind(tmp_path):
    p = tmp_path / "n.ipynb"
    p.write_text(__import__("json").dumps(
        nb([code_cell([out({"text/html": [HEALTHY_SVG]})]),
            code_cell([out({"image/svg+xml": [EMPTY_SVG]})])])), encoding="utf-8")
    report = run([p.name], cwd=tmp_path)
    assert report["counts"] == {"BROKEN_SVG": 1, "SVG_IN_HTML": 1}
    assert report["total"] == 2
    assert report["base"] is None


def test_dominance_fraction_is_strict_minority():
    # The threshold itself must stay well under a half: a figure sharing its
    # output with substantial HTML is not "a figure hidden in HTML".
    assert DOMINANCE_FRACTION <= 0.25


# --- #32166 : cas limites P3 du cliquet (decisions ecrites dans le fil) ------

def test_diff_bounding_insertion_over_reports_tail():
    # #32166 P3 cas 2 (mesure) : une cellule inseree au milieu fait passer
    # « changee » toute cellule positionnelle apres le point de glissement —
    # sur-rapport, jamais sous-rapport (pas de faux vert). La decision est
    # ecrite dans le fil de l'issue ; la promotion bloquante exige un diff
    # aligne par signature.
    png5k = base64.b64encode(b"y" * 5000).decode()
    base = nb([code_cell([out({"image/png": png5k})]),
               code_cell([out({"text/html": [HEALTHY_SVG]})])])
    inserted = nb([code_cell([out({"image/png": png5k})]),
                   code_cell([out({"text/html": [HEALTHY_SVG]})]),
                   code_cell([out({"text/html": [HEALTHY_SVG]})])])
    got = analyze_diff(base, inserted)
    # La cellule inseree (1) et la cellule de queue décalée en 2 sont
    # rapportees ; la cellule PNG inchantee (0) reste silencieuse.
    assert [(f["cell"], f["kind"]) for f in got] == [(1, "SVG_IN_HTML"),
                                                     (2, "SVG_IN_HTML")]


def test_analyze_diff_empty_base_covers_rename():
    # #32166 P3 cas 2 (mesure) : un carnet renommé n'a pas de fichier a la
    # base ; run() retombe sur une base vide (sautee de CalledProcessError).
    # Tout le carnet est alors juge : sur-rapport, jamais sous-rapport.
    head = nb([code_cell([out({"text/html": [HEALTHY_SVG]})])])
    got = analyze_diff(nb([]), head)
    assert [(f["cell"], f["kind"]) for f in got] == [(0, "SVG_IN_HTML")]


def test_run_fail_open_marks_raw_ref_resolution(tmp_path):
    # #32166 P3 cas 1 (mesure) : un ref illisible ne retombe pas silencieusement
    # sur le ref brut — la degradation est portee par `base_resolution` dans le
    # rapport publie, et le sur-rapport (tout est juge) est visible.
    p = tmp_path / "n.ipynb"
    p.write_text(json.dumps(
        nb([code_cell([out({"text/html": [HEALTHY_SVG]})])])), encoding="utf-8")
    report = run([p.name], base_ref="ref-inexistante-32166", cwd=tmp_path)
    assert report["base_resolution"] == "raw-ref-fail-open"
    assert report["counts"] == {"SVG_IN_HTML": 1}


def test_run_no_base_has_no_resolution(tmp_path):
    # Mode census (pas de base) : pas de resolution, champ a None.
    p = tmp_path / "n.ipynb"
    p.write_text(json.dumps(
        nb([code_cell([out({"text/html": [HEALTHY_SVG]})])])), encoding="utf-8")
    report = run([p.name], cwd=tmp_path)
    assert report["base_resolution"] is None
