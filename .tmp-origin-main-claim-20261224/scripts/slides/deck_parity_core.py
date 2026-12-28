"""Pure functions of the Slidev / PPTX deck parity instrument (issue #29716).

Everything here is importable without a browser: the verdict rule, the two
layout guards, the ink profile on a 40 x 24 grid and the multi-scale
normalized cross-correlation used to measure a figure inside the PPTX
reference render. The browser side lives in ``measure_deck_parity.py``.

Method (frozen on 2026-11-27, see issue #25773):

* Slidev side: deck served locally, 1440 x 811 frame, per-element
  ``getBoundingClientRect``; the KaTeX MathML twin is excluded so a formula is
  counted once.
* Reference side: ``pptx-reference/slide-NN.png`` (1500 x 1125, 4:3); the size
  of a figure in the reference is the best normalized correlation of the deck
  image over a scale sweep, not an eyeball estimate.
* Per pair: coverage (fraction of the frame occupied) per axis. Height is the
  primary axis, width the secondary one.
* Width axis (corrected on 2026-12-03): the reference render is 4:3 and the
  deck frame is 16:9, so the same figure at the same height share covers a
  smaller share of the deck width. The reference width share is converted into
  the deck frame before the comparison; the raw shares are kept in the report
  (``ref_w_pct``, ``w_ratio_raw``).
* Noise floor: a guard finding counts only beyond 1.4 px.
"""
from __future__ import annotations

import hashlib
import io
from dataclasses import dataclass, field
from collections.abc import Mapping
from pathlib import Path

import numpy as np
from PIL import Image

# --------------------------------------------------------------------------
# Constants of the method
# --------------------------------------------------------------------------
NOISE_PX = 1.4          # below this, a guard finding is rendering noise
UNDER_RATIO = 0.85      # "under the reference" on an axis
NCC_MIN = 0.5           # below this, the figure is not located in the reference
REF_RENDER = (1500, 1125)
DECK_FRAME = (1440, 811)  # Slidev frame at the 1440 x 900 viewport of the method
GRID_COLS, GRID_ROWS = 40, 24
INK_LUMA = 140.0        # Rec.601 luminance below which a pixel is ink
INK_CELL_PCT = 3.0      # a grid cell is occupied beyond this ink share

VERDICT_DEFECT = "DEFAUT"
VERDICT_BETTER = "MIEUX"
VERDICT_EQUIV = "EQUIVALENT"
VERDICT_UNMEASURED = "NON MESURE"
VERDICT_ORDER = {VERDICT_DEFECT: 3, VERDICT_UNMEASURED: 2, VERDICT_EQUIV: 1, VERDICT_BETTER: 0}

Rect = dict[str, float]


def worst_verdict(verdicts: list[str]) -> str:
    """Aggregate image verdicts into the slide verdict (worst wins)."""
    if not verdicts:
        return VERDICT_UNMEASURED
    return max(verdicts, key=lambda v: VERDICT_ORDER[v])


# --------------------------------------------------------------------------
# Verdict rule
# --------------------------------------------------------------------------
def size_verdict(ref_w: float | None, ref_h: float | None, w_pct: float, h_pct: float) -> str:
    """Size-only verdict of one figure against its measured reference size.

    ``DEFAUT`` when under the reference by more than 15 % on BOTH axes,
    ``MIEUX`` when one axis reaches the reference while the other stays at or
    above 85 %, ``EQUIVALENT`` otherwise, ``NON MESURE`` without a located
    reference.

    The two reference shares must be expressed in the same frame as the
    measured ones: ``ref_width_in_frame`` does it for the width axis, whose
    reference is measured in the 4:3 render while the deck frame is 16:9.
    """
    if ref_w is None or ref_h is None:
        return VERDICT_UNMEASURED
    under_w = w_pct < UNDER_RATIO * ref_w
    under_h = h_pct < UNDER_RATIO * ref_h
    if under_w and under_h:
        return VERDICT_DEFECT
    if (w_pct >= ref_w or h_pct >= ref_h) and not under_w and not under_h:
        return VERDICT_BETTER
    return VERDICT_EQUIV


def verdict(ref_w: float | None, ref_h: float | None, w_pct: float, h_pct: float,
            *, ncc: float | None = None, named_defect: bool = False) -> str:
    """Full verdict: size rule, then the named-defect override.

    A named defect (new overlap, new overflow, full-slide capture used as a
    thumbnail) is ``DEFAUT`` whatever the size says. A reference located with a
    correlation below ``NCC_MIN`` is ``NON MESURE``: presence is plausible, size
    is not established.
    """
    if named_defect:
        return VERDICT_DEFECT
    if ncc is not None and ncc < NCC_MIN:
        return VERDICT_UNMEASURED
    return size_verdict(ref_w, ref_h, w_pct, h_pct)


# --------------------------------------------------------------------------
# Geometry helpers and the two guards
# --------------------------------------------------------------------------
def rect_from_xyxy(x0: float, y0: float, x1: float, y1: float) -> Rect:
    return {"x": float(x0), "y": float(y0), "w": float(x1 - x0), "h": float(y1 - y0)}


def intersection(a: Rect, b: Rect) -> tuple[float, float]:
    """Overlap width and height of two rectangles ((0, 0) when disjoint or touching)."""
    w = min(a["x"] + a["w"], b["x"] + b["w"]) - max(a["x"], b["x"])
    h = min(a["y"] + a["h"], b["y"] + b["h"]) - max(a["y"], b["y"])
    if w <= 0 or h <= 0:
        return 0.0, 0.0
    return float(w), float(h)


@dataclass
class Block:
    """A content block of a slide: an image or a text line."""

    kind: str                 # "image" or "text"
    label: str
    rect: Rect

    @property
    def key(self) -> str:
        return f"{self.kind}:{self.label}"


@dataclass
class Finding:
    """A guard finding beyond the noise floor."""

    guard: str                # "overlap" or "overflow"
    subject: str
    other: str = ""           # overlapped block, or container kind
    excess_px: float = 0.0    # overlap min side, or overflow beyond the container
    area_px2: float = 0.0
    detail: dict = field(default_factory=dict)

    def as_dict(self) -> dict:
        return {"guard": self.guard, "subject": self.subject, "other": self.other,
                "excess_px": round(self.excess_px, 1), "area_px2": round(self.area_px2, 1),
                **self.detail}


def _beyond(value: float, threshold: float) -> bool:
    """Strictly beyond the threshold, at 0.1 px resolution (1.4000001 is 1.4)."""
    return round(value, 1) > threshold


def overlap_findings(blocks: list[Block], threshold: float = NOISE_PX) -> list[Finding]:
    """Guard (a): overlap between two content blocks of one slide.

    An image overlapping a text line or another image, with the overlap wider
    AND taller than the noise floor. Text lines are not compared with each
    other: inline fragments of one paragraph legitimately share vertical space.
    """
    out: list[Finding] = []
    for i, a in enumerate(blocks):
        for b in blocks[i + 1:]:
            if a.kind == "text" and b.kind == "text":
                continue
            w, h = intersection(a.rect, b.rect)
            if w <= 0 or h <= 0:
                continue
            if not (_beyond(w, threshold) and _beyond(h, threshold)):
                continue
            out.append(Finding("overlap", a.key, b.key, min(w, h), w * h,
                               {"w_px": round(w, 1), "h_px": round(h, 1)}))
    return out


def overflow_findings(container: Rect, container_kind: str,
                      elements: list[tuple[str, str, Rect]],
                      threshold: float = NOISE_PX) -> list[Finding]:
    """Guard (b): an element beyond its container (or the frame).

    ``elements`` is a list of ``(tag, class, rect)``; the excess is the largest
    distance by which the element leaves the container on any side.
    """
    out: list[Finding] = []
    right, bottom = container["x"] + container["w"], container["y"] + container["h"]
    for tag, cls, r in elements:
        excess = max(r["x"] + r["w"] - right, r["y"] + r["h"] - bottom,
                     container["x"] - r["x"], container["y"] - r["y"])
        if not _beyond(excess, threshold):
            continue
        out.append(Finding("overflow", f"{tag}.{cls}".rstrip("."), container_kind, excess,
                           detail={"rect": r}))
    return out


def guard_verdict(findings: list[Finding]) -> bool:
    """True when at least one guard finding makes a named defect."""
    return bool(findings)


# --------------------------------------------------------------------------
# Full-slide capture used as a thumbnail (named defect)
# --------------------------------------------------------------------------
def sha256_file(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def is_slide_capture(image_path: Path, render_path: Path) -> bool:
    """True when the deck image is byte-identical to the reference render."""
    return image_path.is_file() and render_path.is_file() and \
        sha256_file(image_path) == sha256_file(render_path)


# --------------------------------------------------------------------------
# Ink profile (40 x 24 grid)
# --------------------------------------------------------------------------
def load_rgb(source: Path | bytes) -> np.ndarray:
    """RGB array of an image file or PNG bytes, alpha composited on white."""
    im = Image.open(source if isinstance(source, Path) else io.BytesIO(source))
    if "A" in im.getbands():
        fond = Image.new("RGBA", im.size, (255, 255, 255, 255))
        fond.alpha_composite(im.convert("RGBA"))
        im = fond
    return np.asarray(im.convert("RGB"), dtype=np.float64)


def ink_profile(rgb: np.ndarray, cols: int = GRID_COLS, rows: int = GRID_ROWS,
                cell_pct: float = INK_CELL_PCT, luma: float = INK_LUMA) -> dict:
    """Coverage of the frame by dark ink on a ``cols x rows`` grid.

    Returns the occupied-cell share of the whole frame and of its bottom half,
    the largest empty rectangle and the ink centroid (percent of the frame).
    """
    H, W = rgb.shape[:2]
    mask = (0.299 * rgb[..., 0] + 0.587 * rgb[..., 1] + 0.114 * rgb[..., 2]) < luma
    ch, cw = H / rows, W / cols
    occ = np.zeros((rows, cols), dtype=bool)
    for ry in range(rows):
        for rx in range(cols):
            cell = mask[int(ry * ch):int((ry + 1) * ch), int(rx * cw):int((rx + 1) * cw)]
            occ[ry, rx] = cell.size > 0 and 100.0 * cell.mean() >= cell_pct
    tot = int(occ.sum())
    bottom = int(occ[rows // 2:].sum())
    best = (0, None)
    heights = np.zeros(cols, dtype=int)
    for ry in range(rows):
        heights = np.where(occ[ry], 0, heights + 1)
        stack: list[tuple[int, int]] = []
        for rx in range(cols + 1):
            hcur = int(heights[rx]) if rx < cols else 0
            start = rx
            while stack and stack[-1][1] >= hcur:
                s, h = stack.pop()
                area = h * (rx - s)
                if area > best[0]:
                    best = (area, {"x": s, "y": ry - h + 1, "w": rx - s, "h": h})
                start = s
            stack.append((start, hcur))
    ys, xs = np.nonzero(mask)
    centroid = ([round(100.0 * float(xs.mean()) / W, 1), round(100.0 * float(ys.mean()) / H, 1)]
                if len(xs) else None)
    return {
        "size": [W, H],
        "ink_pct": round(100.0 * float(mask.mean()), 2),
        "coverage_pct": round(100.0 * tot / (cols * rows), 2),
        "bottom_half_pct": round(100.0 * bottom / ((rows - rows // 2) * cols), 2),
        "largest_void_pct": round(100.0 * best[0] / (cols * rows), 2),
        "largest_void_cells": best[1],
        "centroid": centroid,
    }


# --------------------------------------------------------------------------
# Multi-scale normalized cross-correlation (FFT, no OpenCV)
# --------------------------------------------------------------------------
def gray(source: Path | bytes) -> np.ndarray:
    """Grayscale float array of an image, alpha composited on white."""
    im = Image.open(source if isinstance(source, Path) else io.BytesIO(source))
    if "A" in im.getbands():
        fond = Image.new("RGBA", im.size, (255, 255, 255, 255))
        fond.alpha_composite(im.convert("RGBA"))
        im = fond
    return np.asarray(im.convert("L"), dtype=np.float64)


def shrink(arr: np.ndarray, factor: int) -> np.ndarray:
    h, w = arr.shape
    return np.asarray(
        Image.fromarray(arr.astype(np.uint8)).resize(
            (max(4, w // factor), max(4, h // factor)), Image.LANCZOS),
        dtype=np.float64)


def _integrals(ref: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    ii = np.pad(ref, ((1, 0), (1, 0))).cumsum(0).cumsum(1)
    ii2 = np.pad(ref * ref, ((1, 0), (1, 0))).cumsum(0).cumsum(1)
    return ii, ii2


def _ncc(ref: np.ndarray, fi: np.ndarray, P: int, ii: np.ndarray, ii2: np.ndarray,
         tpl: np.ndarray) -> np.ndarray:
    H, W = ref.shape
    h, w = tpl.shape
    n = h * w
    t = tpl - tpl.mean()
    ft = np.fft.rfft2(t, s=(P, P))
    corr = np.fft.irfft2(fi * np.conj(ft), s=(P, P))[: H - h + 1, : W - w + 1]
    s1 = ii[h:, w:] - ii[:-h, w:] - ii[h:, :-w] + ii[:-h, :-w]
    s2 = ii2[h:, w:] - ii2[:-h, w:] - ii2[h:, :-w] + ii2[:-h, :-w]
    var = s2 - s1 * s1 / n
    var[var < 1e-9] = np.inf
    return corr / np.sqrt((t * t).sum() * var)


def ncc_map(ref: np.ndarray, tpl: np.ndarray) -> np.ndarray:
    """Normalized cross-correlation (TM_CCOEFF_NORMED) for every anchor."""
    P = 1
    while P < max(ref.shape):
        P *= 2
    ii, ii2 = _integrals(ref)
    return _ncc(ref, np.fft.rfft2(ref, s=(P, P)), P, ii, ii2, tpl)


Match = tuple[float, float, int, int, int, int]   # ncc, scale, x, y, w, h


def best_at(tpl_src: np.ndarray, ref: np.ndarray, smin: float, smax: float, step: float) -> Match:
    """Best (ncc, scale, x, y, w, h) of a template over a scale sweep."""
    th, tw = tpl_src.shape
    H, W = ref.shape
    out: Match = (-1.0, smin, 0, 0, 0, 0)
    P = 1
    while P < max(H, W):
        P *= 2
    fi = np.fft.rfft2(ref, s=(P, P))
    ii, ii2 = _integrals(ref)
    s = smin
    while s <= smax + 1e-9:
        w, h = max(4, round(tw * s)), max(4, round(th * s))
        if w < W and h < H:
            tpl = np.asarray(Image.fromarray(tpl_src.astype(np.uint8)).resize((w, h), Image.LANCZOS),
                             dtype=np.float64)
            m = _ncc(ref, fi, P, ii, ii2, tpl)
            u, v = np.unravel_index(int(np.argmax(m)), m.shape)
            if m[u, v] > out[0]:
                out = (float(m[u, v]), s, int(v), int(u), w, h)
        s += step
    return out


def locate(tpl: np.ndarray, ref: np.ndarray) -> Match:
    """Coarse sweep (0.30..2.60, step 0.05) then fine sweep (step 0.01) around it."""
    coarse = best_at(tpl, ref, 0.30, 2.60, 0.05)
    fine = best_at(tpl, ref, max(0.2, coarse[1] - 0.06), coarse[1] + 0.06, 0.01)
    return max(coarse, fine)


def cross_locate(tpl: np.ndarray, renders: Mapping[str, np.ndarray],
                 downsample: int = 4) -> list[dict]:
    """Search a template in every reference render (coarse pass, then fine on the top 3).

    ``renders`` maps a render name to its grayscale array. Returns the fine
    matches sorted by correlation, each with its size in percent of the render.
    """
    small_tpl = shrink(tpl, downsample)
    coarse = []
    for name in renders.keys():
        arr = shrink(renders[name], downsample)
        ncc, s, x, y, w, h = best_at(small_tpl, arr, 0.30, 2.60, 0.05)
        coarse.append((ncc, s, x * downsample, y * downsample, w * downsample, h * downsample, name))
    coarse.sort(reverse=True)
    fine: list[dict] = []
    for ncc, s, x, y, w, h, name in coarse[:3]:
        ref = renders[name]
        f = locate(tpl, ref)
        fine.append({"render": name, "ncc": round(f[0], 3), "scale": round(f[1], 2),
                     "x": f[2], "y": f[3], "w": f[4], "h": f[5],
                     "w_pct": round(100.0 * f[4] / ref.shape[1], 1),
                     "h_pct": round(100.0 * f[5] / ref.shape[0], 1)})
    fine.sort(key=lambda m: -m["ncc"])
    return fine


def ref_match(tpl: np.ndarray, nominal: str, renders: Mapping[str, np.ndarray]) -> dict:
    """Locate a deck figure in the reference: nominal twin first, then all renders.

    ``renders`` maps a render name to its grayscale array (the caller may load
    them lazily; only ``__getitem__`` is used). Returns the match used for the
    size comparison, the render carrying it, and whether the pairing is
    shifted (figure on a neighbouring PPTX slide).
    """
    ref = renders[nominal]
    m = locate(tpl, ref)
    RH, RW = ref.shape
    out = {"found": m[0] >= NCC_MIN, "ncc": round(m[0], 3), "scale": round(m[1], 2),
           "ref_slide": nominal, "shifted": False,
           "ref_w_pct": round(100.0 * m[4] / RW, 1), "ref_h_pct": round(100.0 * m[5] / RH, 1),
           "ref_x": m[2], "ref_y": m[3], "ref_w": m[4], "ref_h": m[5], "cross": None}
    if out["found"]:
        return out
    fine = cross_locate(tpl, renders)
    out["cross"] = fine[:3]
    if fine and fine[0]["ncc"] >= NCC_MIN:
        best = fine[0]
        out.update(found=True, ncc=best["ncc"], scale=best["scale"], ref_slide=best["render"],
                   shifted=best["render"] != nominal, ref_w_pct=best["w_pct"],
                   ref_h_pct=best["h_pct"], ref_x=best["x"], ref_y=best["y"],
                   ref_w=best["w"], ref_h=best["h"])
    return out


# --------------------------------------------------------------------------
# Pair analysis
# --------------------------------------------------------------------------
def pct_of_frame(rect: Rect, frame: Rect) -> tuple[float, float]:
    """Width and height of a rectangle as a share (percent) of the frame."""
    return (round(100.0 * rect["w"] / frame["w"], 2), round(100.0 * rect["h"] / frame["h"], 2))


def ref_width_in_frame(ref_w_pct: float | None, frame_w: float, frame_h: float,
                       render: tuple[int, int] = REF_RENDER) -> float | None:
    """Reference width share converted into the deck frame, at the same height share.

    The reference render is 4:3 and the deck frame 16:9: the same figure at the
    same height share covers a smaller share of the deck width (x 0.75). The
    converted share is the one the reference figure would occupy in the deck
    frame, the only share comparable with the measured ``w_pct``.
    """
    if ref_w_pct is None:
        return None
    return round(ref_w_pct * (frame_h / frame_w) / (render[1] / render[0]), 2)


def analyze_images(images: list[dict], frame: Rect, matches: dict[str, dict],
                   captures: set[str]) -> list[dict]:
    """One row per rendered image: coverage per axis, reference, size verdict.

    ``images`` carries ``src`` and ``rect``; ``matches`` the ``ref_match`` of
    each source; ``captures`` the sources that are a full-slide capture.
    """
    rows: list[dict] = []
    for im in images:
        src = im["src"]
        w_pct, h_pct = pct_of_frame(im["rect"], frame)
        m = matches.get(src) or {}
        capture = src in captures
        row = {"src": src, "w_pct": w_pct, "h_pct": h_pct, "rect": im["rect"],
               "ref_slide": m.get("ref_slide"), "shifted": bool(m.get("shifted")),
               "ncc": m.get("ncc"), "ref_w_pct": None, "ref_h_pct": None,
               "ref_w_frame_pct": None, "w_ratio": None, "w_ratio_raw": None,
               "h_ratio": None, "slide_capture": capture}
        if m.get("found") and not capture:
            ref_w_frame = ref_width_in_frame(m["ref_w_pct"], frame["w"], frame["h"])
            row.update(ref_w_pct=m["ref_w_pct"], ref_h_pct=m["ref_h_pct"],
                       ref_w_frame_pct=ref_w_frame,
                       w_ratio_raw=round(w_pct / m["ref_w_pct"], 3),
                       w_ratio=round(w_pct / ref_w_frame, 3),
                       h_ratio=round(h_pct / m["ref_h_pct"], 3))
        row["size_verdict"] = size_verdict(row["ref_w_frame_pct"], row["ref_h_pct"], w_pct, h_pct)
        row["verdict"] = verdict(row["ref_w_frame_pct"], row["ref_h_pct"], w_pct, h_pct,
                                 ncc=row["ncc"], named_defect=capture)
        rows.append(row)
    return rows


def analyze_pair(slide_no: int, pptx_no: int, frame: Rect | None, images: list[dict],
                 matches: dict[str, dict], captures: set[str],
                 findings: list[Finding]) -> dict:
    """Verdict of one Slidev slide / PPTX slide pair.

    Slide verdict = worst image verdict, then ``DEFAUT`` when a guard found a
    named defect on the slide. Without any rendered image the pair is
    ``NON MESURE`` (nothing to compare) unless a guard fires.
    """
    rows = analyze_images(images, frame, matches, captures) if frame else []
    size_v = worst_verdict([r["size_verdict"] for r in rows])
    named = [f.as_dict() for f in findings] + [
        {"guard": "slide-capture", "subject": r["src"], "other": f"pptx {pptx_no}",
         "excess_px": 0.0, "area_px2": 0.0} for r in rows if r["slide_capture"]]
    v = VERDICT_DEFECT if named else worst_verdict([r["verdict"] for r in rows])
    return {"slide": slide_no, "pptx": pptx_no, "present": frame is not None,
            "frame": frame, "images": rows, "size_verdict": size_v, "verdict": v,
            "named_defects": named}


def summarize(pairs: list[dict]) -> dict:
    counts = {k: 0 for k in VERDICT_ORDER}
    for p in pairs:
        counts[p["verdict"]] += 1
    return {"pairs": len(pairs), "measured": sum(1 for p in pairs if p["present"]),
            "verdicts": counts, "supports": counts[VERDICT_BETTER] + counts[VERDICT_EQUIV]}


# --------------------------------------------------------------------------
# Markdown rendering
# --------------------------------------------------------------------------
def _fmt(v: float | None, nd: int = 1) -> str:
    return "-" if v is None else f"{v:.{nd}f}"


def _image_cell(row: dict) -> str:
    ref = "-" if row["ref_w_pct"] is None else f"{_fmt(row['ref_w_pct'])} x {_fmt(row['ref_h_pct'])}"
    cap = " [full-slide capture]" if row["slide_capture"] else ""
    return (f"`{row['src']}`{cap} H {_fmt(row['h_pct'])} % / W {_fmt(row['w_pct'])} % "
            f"(ref {ref}, ncc {_fmt(row['ncc'], 2)})")


def pair_markdown_row(p: dict) -> str:
    ref = f"PPTX {p['pptx']}"
    shifted = sorted({r["ref_slide"] for r in p["images"] if r["shifted"]})
    if shifted:
        ref += " (figure on " + ", ".join(s.replace("slide-", "").replace(".png", "") for s in shifted) + ")"
    if not p["present"]:
        return f"| {p['slide']} | {ref} | page absent | | {p['verdict']} | |"
    imgs = p["images"]
    height = "<br>".join(_fmt(r["h_pct"]) for r in imgs) if imgs else "-"
    width = "<br>".join(_fmt(r["w_pct"]) for r in imgs) if imgs else "-"
    guards = "; ".join(f"{d['guard']} {d['subject']} {_fmt(d['excess_px'])} px"
                       for d in p["named_defects"]) or "none"
    return f"| {p['slide']} | {ref} | {height} | {width} | {p['verdict']} | {guards} |"


PAIR_TABLE_HEADER = ("| slide | reference | height % of frame | width % of frame | verdict | guards |\n"
                     "|---|---|---|---|---|---|")


def pairs_markdown(pairs: list[dict]) -> str:
    lines = [PAIR_TABLE_HEADER, *[pair_markdown_row(p) for p in pairs]]
    return "\n".join(lines)


def images_markdown(pairs: list[dict]) -> str:
    lines = ["| slide | image | height % | width % | reference H x W % (4:3) | reference W % in the deck frame | ratio H / W | size verdict | verdict |",
             "|---|---|---|---|---|---|---|---|---|"]
    for p in pairs:
        for r in p["images"]:
            lines.append(f"| {p['slide']} | `{r['src']}` | {_fmt(r['h_pct'])} | {_fmt(r['w_pct'])} | "
                         f"{_fmt(r['ref_h_pct'])} x {_fmt(r['ref_w_pct'])} | "
                         f"{_fmt(r.get('ref_w_frame_pct'))} | "
                         f"{_fmt(r['h_ratio'], 2)} / {_fmt(r['w_ratio'], 2)} | "
                         f"{r['size_verdict']} | {r['verdict']} |")
    return "\n".join(lines)


def ink_markdown(pairs: list[dict]) -> str:
    lines = ["| slide | ref bottom half % | slidev bottom half % | gap (slidev - ref) |",
             "|---|---|---|---|"]
    for p in pairs:
        ink = p.get("ink") or {}
        ref, sv = ink.get("ref"), ink.get("slidev")
        if not ref or not sv:
            continue
        lines.append(f"| {p['slide']} | {_fmt(ref['bottom_half_pct'])} | "
                     f"{_fmt(sv['bottom_half_pct'])} | {_fmt(sv['bottom_half_pct'] - ref['bottom_half_pct'])} |")
    return "\n".join(lines)


def diff_pairs(before: list[dict], after: list[dict]) -> list[dict]:
    """Side-by-side comparison of two passes, one entry per pair."""
    idx = {p["slide"]: p for p in before}
    out: list[dict] = []
    for a in after:
        b = idx.get(a["slide"])
        if b is None:
            out.append({"slide": a["slide"], "before": None, "after": a["verdict"]})
            continue
        def sizes(p: dict) -> dict[str, tuple]:
            return {r["src"]: (r["w_pct"], r["h_pct"]) for r in p["images"]}
        sb, sa = sizes(b), sizes(a)
        changed = {s: (sb[s], sa[s]) for s in sb if s in sa and
                   (abs(sb[s][0] - sa[s][0]) > 0.05 or abs(sb[s][1] - sa[s][1]) > 0.05)}
        removed = sorted(set(sb) - set(sa))
        added = sorted(set(sa) - set(sb))
        nb = {(d["guard"], d["subject"], d["other"]) for d in b.get("named_defects", [])}
        na = {(d["guard"], d["subject"], d["other"]) for d in a.get("named_defects", [])}
        out.append({"slide": a["slide"], "before": b["verdict"], "after": a["verdict"],
                    "verdict_changed": b["verdict"] != a["verdict"],
                    "size_changed": changed, "images_removed": removed, "images_added": added,
                    "defects_new": sorted(na - nb), "defects_resolved": sorted(nb - na)})
    return out


def diff_markdown(diff: list[dict]) -> str:
    lines = ["| slide | verdict before | verdict after | images resized | removed | added | new defects | resolved defects |",
             "|---|---|---|---|---|---|---|---|"]
    for d in diff:
        resized = "; ".join(f"`{s}` W {_fmt(a[0])} -> {_fmt(b[0])} H {_fmt(a[1])} -> {_fmt(b[1])}"
                            for s, (a, b) in d.get("size_changed", {}).items()) or "-"
        lines.append(
            f"| {d['slide']} | {d['before']} | {d['after']} | {resized} | "
            f"{', '.join(d.get('images_removed', [])) or '-'} | "
            f"{', '.join(d.get('images_added', [])) or '-'} | "
            f"{'; '.join('/'.join(x) for x in d.get('defects_new', [])) or '-'} | "
            f"{'; '.join('/'.join(x) for x in d.get('defects_resolved', [])) or '-'} |")
    return "\n".join(lines)
