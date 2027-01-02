"""Tests of `scripts/slides/deck_parity_core.py` (issue #29716): verdict rule and the two guards.

Core fixtures are built by hand; the SVG regression uses Chromium and a deck figure.
The thresholds under test
are the ones frozen on 2026-11-27 (issue #25773): 85 % under the reference,
100 % on one axis for MIEUX, 1.4 px noise floor on both guards. The width
axis is corrected on 2026-12-03: the 4:3 reference width share is converted
into the 16:9 deck frame before the comparison.

Readiness of a DOM read (issue #29716, 2026-12-21): a cold Slidev dev server
mounts the deck progressively; an unmounted page (zero-size frame, no layout,
imgs=[]) used to be a stable signature and was published as a NON MESURE.
"""
from pathlib import Path

import numpy as np
import pytest
import measure_deck_parity as mdp
from measure_deck_parity import _stable_measure, figure_gray, measure_ready

from deck_parity_core import (
    NOISE_PX,
    VERDICT_BETTER,
    VERDICT_DEFECT,
    VERDICT_EQUIV,
    VERDICT_UNMEASURED,
    Block,
    analyze_pair,
    ink_profile,
    intersection,
    ncc_map,
    overflow_findings,
    overlap_findings,
    ref_width_in_frame,
    size_verdict,
    verdict,
    worst_verdict,
)

def test_real_svg_raster_and_png_regression(tmp_path):
    from PIL import Image
    from deck_parity_core import gray

    sync_playwright = pytest.importorskip("playwright.sync_api").sync_playwright
    svg = (Path(__file__).resolve().parents[2] / "slides" / "02-resolution-problemes"
           / "images" / "fig_ga_pipeline.svg")
    png = tmp_path / "alpha.png"
    Image.new("RGBA", (4, 3), (0, 0, 0, 0)).save(png)
    with sync_playwright() as playwright:
        browser = playwright.chromium.launch()
        page = browser.new_page()
        raster = figure_gray(page, svg)
        assert raster.shape == (300, 960)
        assert raster.min() < 100 and raster.max() == 255
        assert np.array_equal(figure_gray(page, png), gray(png))
        assert np.all(figure_gray(page, png) == 255)
        browser.close()


REF_W, REF_H = 50.0, 40.0   # reference figure: 50 % of the frame width, 40 % of its height


# --------------------------------------------------------------------------
# Verdict rule
# --------------------------------------------------------------------------
def test_size_verdict_default_when_under_on_both_axes():
    assert size_verdict(REF_W, REF_H, 0.80 * REF_W, 0.80 * REF_H) == VERDICT_DEFECT
    # under on one axis only is not DEFAUT
    assert size_verdict(REF_W, REF_H, 0.50 * REF_W, REF_H) != VERDICT_DEFECT


def test_size_verdict_better_needs_one_axis_at_reference_and_the_other_at_85_percent():
    assert size_verdict(REF_W, REF_H, REF_W, 0.87 * REF_H) == VERDICT_BETTER
    assert size_verdict(REF_W, REF_H, 0.90 * REF_W, 1.30 * REF_H) == VERDICT_BETTER
    # one axis at reference, the other under 85 %: EQUIVALENT, not MIEUX
    assert size_verdict(REF_W, REF_H, REF_W, 0.84 * REF_H) == VERDICT_EQUIV


def test_size_verdict_equivalent_is_the_remainder():
    assert size_verdict(REF_W, REF_H, 0.86 * REF_W, 0.90 * REF_H) == VERDICT_EQUIV
    assert size_verdict(REF_W, REF_H, 0.85 * REF_W, 0.99 * REF_H) == VERDICT_EQUIV


def test_size_verdict_unmeasured_without_reference():
    assert size_verdict(None, None, 10.0, 10.0) == VERDICT_UNMEASURED
    assert size_verdict(REF_W, None, 10.0, 10.0) == VERDICT_UNMEASURED


def test_boundary_85_percent_is_not_under():
    # exactly 85 % on one axis, 84 % on the other: not under on both -> not DEFAUT
    assert size_verdict(REF_W, REF_H, 0.85 * REF_W, 0.84 * REF_H) != VERDICT_DEFECT
    # exactly 85 % on both axes: not DEFAUT (strict inequality), nothing reaches -> EQUIVALENT
    assert size_verdict(REF_W, REF_H, 0.85 * REF_W, 0.85 * REF_H) == VERDICT_EQUIV
    # 84.9 % on both axes: DEFAUT
    assert size_verdict(REF_W, REF_H, 0.849 * REF_W, 0.849 * REF_H) == VERDICT_DEFECT


def test_boundary_100_percent_is_reached():
    # exactly at the reference on both axes: MIEUX
    assert size_verdict(REF_W, REF_H, REF_W, REF_H) == VERDICT_BETTER
    # just below on both axes: EQUIVALENT
    assert size_verdict(REF_W, REF_H, 0.999 * REF_W, 0.999 * REF_H) == VERDICT_EQUIV
    # exactly at the reference on height, width at exactly 85 %: MIEUX
    assert size_verdict(REF_W, REF_H, 0.85 * REF_W, REF_H) == VERDICT_BETTER


def test_verdict_named_defect_overrides_size():
    assert verdict(REF_W, REF_H, REF_W, REF_H, named_defect=True) == VERDICT_DEFECT
    assert verdict(None, None, 1.0, 1.0, named_defect=True) == VERDICT_DEFECT


def test_verdict_unmeasured_when_correlation_below_threshold():
    assert verdict(REF_W, REF_H, 10.0, 10.0, ncc=0.49) == VERDICT_UNMEASURED
    assert verdict(REF_W, REF_H, 10.0, 10.0, ncc=0.5) == VERDICT_DEFECT
    assert verdict(REF_W, REF_H, 10.0, 10.0, ncc=None) == VERDICT_DEFECT


def test_worst_verdict_order():
    assert worst_verdict([]) == VERDICT_UNMEASURED
    assert worst_verdict([VERDICT_BETTER, VERDICT_EQUIV]) == VERDICT_EQUIV
    assert worst_verdict([VERDICT_BETTER, VERDICT_UNMEASURED, VERDICT_DEFECT]) == VERDICT_DEFECT
    assert worst_verdict([VERDICT_EQUIV, VERDICT_UNMEASURED]) == VERDICT_UNMEASURED


def test_analyze_pair_slide_verdict_and_named_defects():
    frame = {"x": 0.0, "y": 44.4, "w": 1440.0, "h": 811.1}
    images = [{"src": "a.png", "rect": {"x": 100.0, "y": 100.0, "w": 720.0, "h": 324.44}},
              {"src": "b.png", "rect": {"x": 900.0, "y": 100.0, "w": 144.0, "h": 81.11}}]
    matches = {"a.png": {"found": True, "ncc": 0.95, "ref_slide": "slide-01.png", "shifted": False,
                         "ref_w_pct": 50.0, "ref_h_pct": 40.0},
               "b.png": {"found": False, "ncc": 0.3, "ref_slide": "slide-01.png", "shifted": False}}
    pair = analyze_pair(1, 1, frame, images, matches, set(), [])
    a, b = pair["images"]
    assert a["w_pct"] == pytest.approx(50.0) and a["h_pct"] == pytest.approx(40.0)
    assert a["h_ratio"] == pytest.approx(1.0) and a["verdict"] == VERDICT_BETTER
    assert b["verdict"] == VERDICT_UNMEASURED and b["ref_w_pct"] is None
    assert pair["verdict"] == VERDICT_UNMEASURED and pair["named_defects"] == []
    # a guard finding on the slide makes a named defect -> DEFAUT
    finding = overlap_findings([Block("image", "a.png", images[0]["rect"]),
                                Block("text", "caption", {"x": 600.0, "y": 300.0, "w": 200.0, "h": 20.0})])[0]
    pair = analyze_pair(1, 1, frame, images, matches, set(), [finding])
    assert pair["verdict"] == VERDICT_DEFECT and len(pair["named_defects"]) == 1
    # a full-slide capture is a named defect on its image, whatever its size
    pair = analyze_pair(1, 1, frame, images, matches, {"a.png"}, [])
    assert pair["images"][0]["verdict"] == VERDICT_DEFECT
    assert pair["images"][0]["ref_w_pct"] is None and pair["verdict"] == VERDICT_DEFECT
    # no rendered image: nothing to compare
    assert analyze_pair(1, 1, frame, [], {}, set(), [])["verdict"] == VERDICT_UNMEASURED


# --------------------------------------------------------------------------
# Width axis: the 4:3 reference converted into the 16:9 deck frame
# --------------------------------------------------------------------------
DECK_FRAME = (1440.0, 811.1)      # measured Slidev frame at the 1440 x 900 viewport
REF_ASPECT = (0.50 * 1500) / (0.40 * 1125)   # pixel aspect of the reference figure 50 % x 40 %


def _same_figure_in_the_deck_frame(height_share: float) -> tuple[dict, list[dict], dict]:
    """The reference figure (50 % x 40 % of the render) at a given height share in the deck."""
    frame = {"x": 0.0, "y": 44.4, "w": DECK_FRAME[0], "h": DECK_FRAME[1]}
    h = height_share * frame["h"]
    w = h * REF_ASPECT
    images = [{"src": "fig.png", "rect": {"x": 100.0, "y": 100.0, "w": w, "h": h}}]
    matches = {"fig.png": {"found": True, "ncc": 0.95, "ref_slide": "slide-01.png", "shifted": False,
                           "ref_w_pct": 50.0, "ref_h_pct": 40.0}}
    return frame, images, matches


def test_ref_width_in_frame_converts_the_reference_share():
    # same figure, same height share: the reference is 4:3, the deck frame 16:9
    assert ref_width_in_frame(50.0, *DECK_FRAME) == pytest.approx(37.55, abs=0.01)
    # a 4:3 reference in a 4:3 frame, a square reference in a square frame: identity
    assert ref_width_in_frame(50.0, 1440.0, 1080.0) == pytest.approx(50.0)
    assert ref_width_in_frame(50.0, 1000.0, 1000.0, (1000, 1000)) == pytest.approx(50.0)
    assert ref_width_in_frame(None, *DECK_FRAME) is None


def test_same_figure_at_reference_height_is_better_on_both_axes():
    frame, images, matches = _same_figure_in_the_deck_frame(0.40)
    row = analyze_pair(1, 1, frame, images, matches, set(), [])["images"][0]
    assert row["w_pct"] == pytest.approx(37.55, abs=0.02) and row["h_pct"] == pytest.approx(40.0)
    assert row["ref_w_frame_pct"] == pytest.approx(37.55, abs=0.01)
    assert row["h_ratio"] == pytest.approx(1.0, abs=0.002)
    assert row["w_ratio"] == pytest.approx(1.0, abs=0.005)
    assert row["size_verdict"] == VERDICT_BETTER and row["verdict"] == VERDICT_BETTER
    # the raw width shares compared directly read 0.75, under the 85 % threshold:
    # the same figure judged EQUIVALENT by the rule as frozen on 2026-11-27
    assert row["w_ratio_raw"] == pytest.approx(0.751, abs=0.002)
    assert size_verdict(row["ref_w_pct"], row["ref_h_pct"], row["w_pct"], row["h_pct"]) == VERDICT_EQUIV


def test_a_true_size_defect_stays_a_defect_after_the_conversion():
    # the same figure at half the reference height: under on both axes
    frame, images, matches = _same_figure_in_the_deck_frame(0.20)
    row = analyze_pair(1, 1, frame, images, matches, set(), [])["images"][0]
    assert row["h_ratio"] == pytest.approx(0.5, abs=0.005)
    assert row["w_ratio"] == pytest.approx(0.5, abs=0.005)
    assert row["verdict"] == VERDICT_DEFECT
    # 90 % of the reference height: neither axis reaches it, neither is under 85 %
    frame, images, matches = _same_figure_in_the_deck_frame(0.36)
    row = analyze_pair(1, 1, frame, images, matches, set(), [])["images"][0]
    assert row["w_ratio"] == pytest.approx(0.90, abs=0.005)
    assert row["verdict"] == VERDICT_EQUIV


# --------------------------------------------------------------------------
# Guard (a): overlap between two content blocks
# --------------------------------------------------------------------------
def _overlap_pair(dx: float, dy: float):
    a = {"x": 0.0, "y": 0.0, "w": 100.0, "h": 100.0}
    b = {"x": 100.0 - dx, "y": 100.0 - dy, "w": 100.0, "h": 100.0}
    return a, b


def test_intersection_disjoint_and_overlapping():
    # touching edges are not an overlap
    assert intersection({"x": 0, "y": 0, "w": 10, "h": 10}, {"x": 10, "y": 0, "w": 10, "h": 10}) == (0.0, 0.0)
    assert intersection({"x": 0, "y": 0, "w": 10, "h": 10}, {"x": 20, "y": 20, "w": 10, "h": 10}) == (0.0, 0.0)
    assert intersection(*_overlap_pair(30.0, 20.0)) == (30.0, 20.0)


def test_overlap_found_beyond_noise_floor():
    a, b = _overlap_pair(50.0, 40.0)
    findings = overlap_findings([Block("image", "fig.png", a), Block("text", "note", b)])
    assert len(findings) == 1
    f = findings[0]
    assert f.guard == "overlap" and f.excess_px == pytest.approx(40.0) and f.area_px2 == pytest.approx(2000.0)
    assert f.as_dict()["area_px2"] == 2000.0


def test_overlap_under_noise_floor_is_ignored():
    # a 1.4 px wide strip (rounded to 0.1 px) is rendering noise
    a, b = _overlap_pair(NOISE_PX + 0.00004, 400.0)
    assert overlap_findings([Block("image", "fig.png", a), Block("text", "note", b)]) == []
    # 1.5 px on both sides is beyond the floor
    a, b = _overlap_pair(1.5, 1.5)
    assert len(overlap_findings([Block("image", "fig.png", a), Block("text", "note", b)])) == 1
    # wide but thin: one side under the floor -> ignored
    a, b = _overlap_pair(300.0, 1.0)
    assert overlap_findings([Block("image", "fig.png", a), Block("text", "note", b)]) == []


def test_overlap_text_lines_are_not_compared_with_each_other():
    r = {"x": 0.0, "y": 0.0, "w": 100.0, "h": 100.0}
    assert overlap_findings([Block("text", "a", r), Block("text", "b", r)]) == []
    # image against image is compared
    assert len(overlap_findings([Block("image", "a", r), Block("image", "b", r)])) == 1


# --------------------------------------------------------------------------
# Guard (b): overflow beyond the container
# --------------------------------------------------------------------------
FRAME = {"x": 0.0, "y": 44.4, "w": 1440.0, "h": 811.1}


def test_overflow_found_beyond_noise_floor():
    # layout container 123 px taller than the frame (slide 41 of deck 02)
    layout = dict(FRAME, h=FRAME["h"] + 123.0)
    findings = overflow_findings(FRAME, "frame", [("div", "slidev-layout", layout)])
    assert len(findings) == 1
    assert findings[0].excess_px == pytest.approx(123.0) and findings[0].other == "frame"
    # list item leaving through the bottom edge
    li = {"x": 100.0, "y": 892.7, "w": 600.0, "h": 30.0}
    assert len(overflow_findings(FRAME, "frame", [("li", "", li)])) == 1
    # leaving through the left edge
    left = {"x": -20.0, "y": 100.0, "w": 50.0, "h": 20.0}
    assert overflow_findings(FRAME, "frame", [("span", "", left)])[0].excess_px == pytest.approx(20.0)


def test_overflow_under_noise_floor_is_ignored():
    # +1.4 px (slide 48 of deck 02): rendering noise, 1.4000001 rounds to 1.4
    noisy = dict(FRAME, h=FRAME["h"] + NOISE_PX + 1e-6)
    assert overflow_findings(FRAME, "frame", [("div", "slidev-layout", noisy)]) == []
    inside = {"x": 10.0, "y": 100.0, "w": 100.0, "h": 100.0}
    assert overflow_findings(FRAME, "frame", [("img", "", inside)]) == []
    # +1.5 px is beyond the floor
    beyond = dict(FRAME, h=FRAME["h"] + 1.5)
    assert len(overflow_findings(FRAME, "frame", [("div", "slidev-layout", beyond)])) == 1


def test_overflow_against_the_layout_container():
    container = {"x": 50.0, "y": 50.0, "w": 1000.0, "h": 700.0}
    out = {"x": 900.0, "y": 600.0, "w": 300.0, "h": 100.0}       # 150 px past the right edge
    findings = overflow_findings(container, "layout", [("img", "", out)])
    assert len(findings) == 1 and findings[0].excess_px == pytest.approx(150.0)
    assert findings[0].other == "layout"


# --------------------------------------------------------------------------
# Ink profile and correlation (pure, image side)
# --------------------------------------------------------------------------
def test_ink_profile_on_a_synthetic_frame():
    rgb = np.full((240, 400, 3), 255.0)
    assert ink_profile(rgb)["coverage_pct"] == 0.0
    assert ink_profile(rgb)["largest_void_pct"] == 100.0
    # dark block covering the bottom-right quarter: 20 x 12 cells of the 40 x 24 grid
    rgb[120:, 200:] = 0.0
    p = ink_profile(rgb)
    assert p["coverage_pct"] == pytest.approx(25.0)
    assert p["bottom_half_pct"] == pytest.approx(50.0)
    assert p["largest_void_pct"] == pytest.approx(50.0)   # 20 x 24 on the left half
    # pixel indices are 0-based: 299.5 / 400 and 179.5 / 240
    assert p["centroid"] == pytest.approx([75.0, 75.0], abs=0.3)


def test_ncc_map_finds_a_template_at_its_anchor():
    rng = np.random.default_rng(0)
    ref = rng.uniform(0, 255, (120, 160))
    tpl = ref[30:60, 40:100].copy()
    m = ncc_map(ref, tpl)
    u, v = np.unravel_index(int(np.argmax(m)), m.shape)
    assert (int(v), int(u)) == (40, 30) and m[u, v] == pytest.approx(1.0, abs=1e-6)
    assert m.shape == (120 - 30 + 1, 160 - 60 + 1)


# --------------------------------------------------------------------------
# Readiness: a cold Slidev server mounts the deck progressively (#29716)
# --------------------------------------------------------------------------
def _read(**kw):
    """One DOM read as measure_deck_parity's JS returns it; a mounted image slide by default."""
    base = {"present": True, "frame": {"x": 0.0, "y": 44.4, "w": 1440.0, "h": 811.1},
            "layout": {"x": 0.0, "y": 44.4, "w": 1440.0, "h": 811.1},
            "imgs": [{"src": "fig.png", "rect": {"x": 308.57, "y": 155.73, "w": 705.31, "h": 220.41},
                      "nat": [960, 300], "maxH": "none", "position": "static"}],
            "lines": [], "frame_out": [], "layout_out": [], "overflowY": "visible",
            "img_total": 1, "img_loaded": 1, "fonts": "loaded"}
    base.update(kw)
    return base


COLD_UNMOUNTED = _read(frame={"x": 0.0, "y": 0.0, "w": 0.0, "h": 0.0}, layout=None, imgs=[],
                       img_total=0, img_loaded=0)
READY = _read()


class _FakePage:
    """Page double: the nav evaluation returns None, the JS read pops one state (last sticks)."""

    def __init__(self, states):
        self.states = list(states)
        self.reads = 0

    def evaluate(self, script, *args):
        if not args:
            return None
        self.reads += 1
        return self.states.pop(0) if len(self.states) > 1 else self.states[0]

    def wait_for_timeout(self, ms):
        return None


def test_measure_ready_truth_table():
    assert measure_ready(READY) is True
    assert measure_ready(_read(imgs=[], img_total=0, img_loaded=0)) is True   # text-only slide
    assert measure_ready({"no": 46, "present": False}) is False
    assert measure_ready(COLD_UNMOUNTED) is False
    assert measure_ready(_read(layout=None)) is False
    assert measure_ready(_read(frame={"x": 0.0, "y": 0.0, "w": 0.0, "h": 0.0})) is False
    assert measure_ready(_read(img_loaded=0)) is False                        # image not loaded
    assert measure_ready(_read(imgs=[dict(READY["imgs"][0], nat=[0, 0])])) is False
    assert measure_ready(_read(fonts="loading")) is False


def test_stable_measure_waits_for_a_cold_page_to_mount():
    # the 2026-12-21 cold read: page present, zero-size frame, no layout, imgs=[] on every
    # read; the old loop called that signature stable and returned it as the measure
    page = _FakePage([COLD_UNMOUNTED] * 4 + [READY] * 10)
    m = _stable_measure(page, 46, wait_ms=0, timeout_s=30.0)
    assert m["ready"] is True and m["layout"] is not None and len(m["imgs"]) == 1
    assert page.reads >= 7          # 4 cold reads refused, then 3 agreeing ready reads


def test_stable_measure_refuses_an_unmounted_page_at_timeout(monkeypatch):
    # Horloge avancante : sous freezeclock, time.time() est fige et la
    # boucle `while time.time() - t0 < timeout_s` ne sort jamais (#36374).
    class _HorlogeAvancante:
        def __init__(self, base):
            self._t = base

        def time(self):
            self._t += 0.04
            return self._t

    import time as _time
    monkeypatch.setattr(mdp, "time", _HorlogeAvancante(_time.time()))
    page = _FakePage([COLD_UNMOUNTED])
    m = _stable_measure(page, 46, wait_ms=0, timeout_s=0.05)
    assert m["present"] is True and m["ready"] is False


def test_stable_measure_waits_for_images_then_agrees_on_the_ready_read():
    pending = _read(img_loaded=0)
    loading_fonts = _read(fonts="loading")
    page = _FakePage([pending, pending, loading_fonts, READY, READY, READY])
    m = _stable_measure(page, 5, wait_ms=0, timeout_s=30.0)
    assert m["ready"] is True and m["img_loaded"] == 1
    assert page.reads == 6
