"""Measure the geometric parity of a Slidev deck against its PPTX reference (issue #29716).

Versioned, single-command replay of the instrument used on 2026-11-27 for
deck 02 (issue #25773). For each paired slide the tool:

* reads the Slidev geometry in the DOM (frame, images, text lines, elements
  leaving the frame or the layout container) through Playwright;
* measures each deck figure inside the PPTX reference render by multi-scale
  normalized correlation (nominal twin first, then every render when the
  twin does not carry it);
* computes the ink profile (40 x 24 grid) of both sides;
* applies the verdict rule and the two guards (see ``deck_parity_core``).

The deck server is NOT started by the tool: give it ``--base-url``.

A read is accepted only once the slide is mounted (frame sized, layout present,
images loaded, web fonts settled): a cold dev server that mounts the deck
progressively is waited for, never measured as an empty page (#29716).

Usage::

    python scripts/slides/measure_deck_parity.py --deck slides/02-resolution-problemes \\
        --base-url http://localhost:3033 --out <dir outside the repo> [--diff before.json]

Outputs ``parity.json`` and ``parity.md`` in ``--out``. Exit code 0 when the
pass is complete, 2 when at least one pair could not be measured.
"""
from __future__ import annotations

import argparse
import base64
import datetime as dt
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import deck_parity_core as core  # noqa: E402

# Slidev slide (data-slidev-no) -> PPTX slide, the 34 pairs carrying a figure
# before the #27426 pilot (map02.json of 2026-11-27). Four nominal twins carry
# no figure; the reference is then found on a neighbour by the cross-search.
PAIRS: dict[int, int] = {
    5: 4, 8: 7, 12: 11, 13: 12, 14: 13, 17: 17, 18: 18, 23: 22, 24: 23, 26: 25,
    27: 26, 28: 27, 29: 28, 30: 29, 31: 30, 33: 36, 34: 38, 35: 39, 41: 44, 42: 45,
    43: 46, 45: 48, 46: 49, 48: 51, 50: 52, 51: 53, 52: 54, 57: 59, 58: 60, 59: 61,
    60: 62, 61: 63, 64: 66, 78: 75,
}

JS = r"""
(no) => {
  const pg = document.querySelector(`.slidev-page[data-slidev-no="${no}"]`);
  if (!pg) return { no, present: false };
  const R = (r) => ({ x: +r.x.toFixed(2), y: +r.y.toFixed(2), w: +r.width.toFixed(2), h: +r.height.toFixed(2) });
  const pr = pg.getBoundingClientRect();
  const skip = (el) => el.closest('.katex-mathml,math,script,style,noscript');
  const imgs = [];
  for (const im of pg.querySelectorAll('img')) {
    const r = im.getBoundingClientRect();
    if (r.width < 2 || r.height < 2) continue;
    const cs = getComputedStyle(im);
    if (cs.display === 'none' || cs.visibility === 'hidden' || +cs.opacity === 0) continue;
    imgs.push({ src: (im.currentSrc || im.getAttribute('src') || '').split('/').pop().split('?')[0],
                rect: R(r), nat: [im.naturalWidth, im.naturalHeight],
                maxH: cs.maxHeight, position: cs.position });
  }
  const lines = [];
  const seen = new Set();
  const walker = document.createTreeWalker(pg, NodeFilter.SHOW_TEXT);
  let nd;
  while ((nd = walker.nextNode())) {
    const txt = (nd.nodeValue || '').trim();
    if (!txt || !nd.parentElement || skip(nd.parentElement)) continue;
    let hidden = false;
    for (let a = nd.parentElement; a && a !== pg; a = a.parentElement) {
      const s = getComputedStyle(a);
      if (s.display === 'none' || s.visibility === 'hidden' || +s.opacity === 0) { hidden = true; break; }
    }
    if (hidden) continue;
    const rg = document.createRange();
    rg.selectNodeContents(nd);
    for (const r of rg.getClientRects()) {
      if (r.width < 2 || r.height < 2) continue;
      const key = [r.x, r.y, r.width, r.height].map((v) => Math.round(v)).join(',');
      if (seen.has(key)) continue;
      seen.add(key);
      lines.push({ rect: R(r), text: txt.slice(0, 70) });
    }
  }
  const lay = pg.querySelector('.slidev-layout');
  const lr = lay ? lay.getBoundingClientRect() : null;
  const outside = (r, c) => r.bottom > c.bottom + 0.5 || r.right > c.right + 0.5 ||
                           r.top < c.top - 0.5 || r.left < c.left - 0.5;
  const frame_out = [], layout_out = [];
  for (const el of pg.querySelectorAll('*')) {
    if (skip(el)) continue;
    const r = el.getBoundingClientRect();
    if (r.width === 0 && r.height === 0) continue;
    const tag = el.tagName.toLowerCase();
    const cls = (typeof el.className === 'string' ? el.className : '').split(' ')[0].slice(0, 32);
    if (outside(r, pr)) frame_out.push({ tag, cls, rect: R(r) });
    if (lr && lay.contains(el) && el !== lay && outside(r, lr)) layout_out.push({ tag, cls, rect: R(r) });
  }
  const allImgs = [...pg.querySelectorAll('img')].filter((im) => !skip(im));
  const img_total = allImgs.length;
  const img_loaded = allImgs.filter((im) => im.complete && im.naturalWidth > 0).length;
  const fonts = (document.fonts && document.fonts.status) || 'loaded';
  return { no, present: true, frame: R(pr), layout: lr ? R(lr) : null, imgs, lines,
           frame_out, layout_out, overflowY: getComputedStyle(pg).overflowY,
           img_total, img_loaded, fonts };
}
"""


def _render_name(pptx_no: int) -> str:
    return f"slide-{pptx_no:02d}.png"


class ReferenceRenders:
    """Grayscale reference renders, loaded lazily; ``all()`` loads every render."""

    def __init__(self, ref_dir: Path) -> None:
        self.ref_dir = ref_dir
        self._cache: dict[str, object] = {}

    def __getitem__(self, name: str):
        if name not in self._cache:
            self._cache[name] = core.gray(self.ref_dir / name)
        return self._cache[name]

    def keys(self) -> list[str]:
        return sorted(self.all())

    def all(self) -> dict:
        for p in sorted(self.ref_dir.glob("slide-*.png")):
            self[p.name]
        return self._cache


def measure_ready(m: dict) -> bool:
    """True once a DOM read is a measure: frame sized, layout mounted, images loaded, fonts settled.

    A cold Slidev dev server mounts the deck progressively: before its turn a page sits in the
    DOM with a zero-size frame and no layout container, and every read returns imgs=[], lines=[]
    -- a *stable* empty signature. Such a read is not a measure (#29716, measured 2026-12-21:
    slide 46 read ``layout None``, imgs=0, NON MESURE, then DEFAUT with 3 images once mounted).
    """
    if not m.get("present"):
        return False
    frame = m.get("frame") or {}
    if not frame.get("w") or not frame.get("h"):
        return False
    if m.get("layout") is None:
        return False
    if m.get("fonts", "loaded") != "loaded":
        return False
    if m.get("img_loaded", m.get("img_total", 0)) != m.get("img_total", 0):
        return False
    return all((im.get("nat") or [0, 0])[0] > 0 and (im.get("nat") or [0, 0])[1] > 0
               for im in m.get("imgs", []))


def _signature(m: dict) -> str:
    return json.dumps([[round(v[k], 1) for k in "xywh"] for v in
                       [i["rect"] for i in m.get("imgs", [])] + [l["rect"] for l in m.get("lines", [])]])


def _stable_measure(page, no: int, wait_ms: int, timeout_s: float = 20.0) -> dict:
    """Navigate to slide ``no`` and read the DOM until two ready reads agree.

    Only a ready read (``measure_ready``) enters the stability signature: an unmounted page on
    a cold server is waited for up to ``timeout_s``. The returned measure carries ``ready``.
    """
    page.evaluate(f"() => window.__slidev__.nav.go({no})")
    page.wait_for_timeout(wait_ms)
    t0 = time.time()
    prev, stable, m = None, 0, {}
    while time.time() - t0 < timeout_s:
        m = page.evaluate(JS, no)
        ready = measure_ready(m)
        sig = _signature(m) if ready else None
        stable = stable + 1 if ready and sig == prev else 0
        prev = sig
        if stable >= 2:
            break
        page.wait_for_timeout(500)
    out = dict(m)
    out["ready"] = measure_ready(m)
    return out


def figure_gray(page, path: Path):
    """Rasterize SVG with the existing Chromium session; keep PNG decoding unchanged."""
    if path.suffix.lower() != ".svg":
        return core.gray(path)
    encoded = base64.b64encode(path.read_bytes()).decode("ascii")
    png = page.evaluate("""async (encoded) => {
        const image = new Image();
        image.src = 'data:image/svg+xml;base64,' + encoded;
        await image.decode();
        if (!image.naturalWidth || !image.naturalHeight) throw new Error('Empty SVG');
        const canvas = document.createElement('canvas');
        canvas.width = image.naturalWidth;
        canvas.height = image.naturalHeight;
        canvas.getContext('2d').drawImage(image, 0, 0);
        return canvas.toDataURL('image/png').split(',')[1];
    }""", encoded)
    return core.gray(base64.b64decode(png))


def measure_deck(base_url: str, deck: Path, pairs: dict[int, int], out_dir: Path,
                 shots_dir: Path | None = None, wait_ms: int = 1500) -> dict:
    """Run the browser pass and the reference matching; returns the full report."""
    from playwright.sync_api import sync_playwright  # lazy: browser side only

    images_dir, ref_dir = deck / "images", deck / "pptx-reference"
    renders = ReferenceRenders(ref_dir)
    results: list[dict] = []
    incomplete: list[str] = []
    with sync_playwright() as p:
        browser = p.chromium.launch()
        ctx = browser.new_context(viewport={"width": 1440, "height": 900})
        page = ctx.new_page()
        page.goto(f"{base_url.rstrip('/')}/1?clicks=99", wait_until="domcontentloaded", timeout=60000)
        total = 0
        for _ in range(40):
            total = page.evaluate("() => window.__slidev__?.nav?.total ?? 0") or 0
            if total:
                break
            page.wait_for_timeout(1000)
        if not total:
            raise RuntimeError("window.__slidev__.nav.total absent: is this a Slidev dev server?")
        for no, pptx_no in pairs.items():
            m = _stable_measure(page, no, wait_ms)
            if not m.get("present"):
                incomplete.append(f"slide {no}: page absent from the DOM")
                results.append(core.analyze_pair(no, pptx_no, None, [], {}, {}, []))
                continue
            if not m.get("ready"):
                incomplete.append(f"slide {no}: not ready after the read timeout "
                                  "(frame, layout, images or fonts missing): no verdict")
                results.append(core.analyze_pair(no, pptx_no, None, [], {}, {}, []))
                continue
            shot = page.locator(f'.slidev-page[data-slidev-no="{no}"]').screenshot()
            if shots_dir is not None:
                shots_dir.mkdir(parents=True, exist_ok=True)
                (shots_dir / f"slide-{no:03d}.png").write_bytes(shot)
            frame = m["frame"]
            blocks = [core.Block("image", i["src"], i["rect"]) for i in m["imgs"]] + \
                     [core.Block("text", l["text"], l["rect"]) for l in m["lines"]]
            findings = core.overlap_findings(blocks)
            findings += core.overflow_findings(frame, "frame", [(e["tag"], e["cls"], e["rect"]) for e in m["frame_out"]])
            if m["layout"]:
                findings += core.overflow_findings(m["layout"], "layout",
                                                   [(e["tag"], e["cls"], e["rect"]) for e in m["layout_out"]])
            matches: dict[str, dict] = {}
            for im in m["imgs"]:
                src = im["src"]
                path = images_dir / src
                if not path.is_file():
                    incomplete.append(f"slide {no}: image file missing ({src})")
                    continue
                matches[src] = core.ref_match(figure_gray(page, path), _render_name(pptx_no), renders)
            pair = core.analyze_pair(no, pptx_no, frame, m["imgs"], matches, set(),
                                     findings)
            pair["ink"] = {"ref": core.ink_profile(core.load_rgb(ref_dir / _render_name(pptx_no))),
                           "slidev": core.ink_profile(core.load_rgb(shot))}
            pair["overflow_y"] = m["overflowY"]
            results.append(pair)
            print(f"slide {no:3} pptx {pptx_no:2} {pair['verdict']:12} imgs={len(m['imgs'])} "
                  f"defects={len(pair['named_defects'])}", flush=True)
        browser.close()
    return {"pairs": results, "incomplete": incomplete, "deck_total": total}


def _mark_captures(results: list[dict], deck: Path) -> None:
    """Flag deck images byte-identical to their reference render (full-slide captures)."""
    for r in results:
        render = deck / "pptx-reference" / _render_name(r["pptx"])
        for im in r["images"]:
            if core.is_slide_capture(deck / "images" / im["src"], render):
                im["slide_capture"] = True
                im.update(ref_w_pct=None, ref_h_pct=None, ref_w_frame_pct=None,
                          w_ratio=None, w_ratio_raw=None, h_ratio=None,
                          size_verdict=core.VERDICT_UNMEASURED, verdict=core.VERDICT_DEFECT)
        r["named_defects"] = [d for d in r["named_defects"] if d["guard"] != "slide-capture"] + [
            {"guard": "slide-capture", "subject": im["src"], "other": f"pptx {r['pptx']}",
             "excess_px": 0.0, "area_px2": 0.0} for im in r["images"] if im["slide_capture"]]
        if r["named_defects"]:
            r["verdict"] = core.VERDICT_DEFECT


def build_report(base_url: str, deck: Path, raw: dict) -> dict:
    pairs = raw["pairs"]
    return {
        "tool": "measure_deck_parity", "version": 2,
        "generated_at": dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds"),
        "deck": str(deck), "base_url": base_url, "deck_total": raw["deck_total"],
        "constants": {"noise_px": core.NOISE_PX, "under_ratio": core.UNDER_RATIO,
                      "ncc_min": core.NCC_MIN, "grid": [core.GRID_COLS, core.GRID_ROWS],
                      "ink_luma": core.INK_LUMA, "ink_cell_pct": core.INK_CELL_PCT,
                      "ref_render": list(core.REF_RENDER), "deck_frame": list(core.DECK_FRAME),
                      "width_in_frame": core.ref_width_in_frame(100.0, *core.DECK_FRAME)},
        "pairs": pairs, "incomplete": raw["incomplete"],
        "summary": core.summarize(pairs), "complete": not raw["incomplete"],
    }


def render_markdown(report: dict, diff: list[dict] | None) -> str:
    s = report["summary"]
    v = s["verdicts"]
    lines = [
        f"# Deck parity: {report['deck']} against PPTX reference",
        "",
        f"Generated {report['generated_at']} from {report['base_url']}. "
        f"Deck slides: {report['deck_total']}; pairs: {s['pairs']}; measured: {s['measured']}. "
        f"Verdicts: DEFAUT {v['DEFAUT']}, EQUIVALENT {v['EQUIVALENT']}, MIEUX {v['MIEUX']}, "
        f"NON MESURE {v['NON MESURE']}; {s['supports']}/{s['pairs']} support the comparison. "
        f"Complete: {report['complete']}.",
        "",
        "## Pairs",
        "",
        core.pairs_markdown(report["pairs"]),
        "",
        "Height and width are the share (percent) of the 1440 x 811 frame occupied by each "
        "rendered image, one line per image in DOM order. Guards: overlap between two content "
        "blocks, overflow beyond the frame or the layout container, full-slide capture used as a "
        "thumbnail; all beyond the 1.4 px noise floor.",
        "",
        "## Images",
        "",
        core.images_markdown(report["pairs"]),
        "",
        "Reference sizes are measured in the 4:3 render (1500 x 1125). Their width share is "
        "converted into the 16:9 deck frame at the same height share before the comparison: a "
        "figure at the reference height and aspect reads 1.00 on both axes, where the raw width "
        "ratio (kept in the JSON as `w_ratio_raw`) reads 0.75.",
        "## Vertical anchoring (bottom-half ink, 40 x 24 grid)",
        "",
        core.ink_markdown(report["pairs"]),
    ]
    if diff is not None:
        lines += ["", "## Diff against the previous pass", "", core.diff_markdown(diff)]
    lines.append("")
    return "\n".join(lines)


def parse_pairs(text: str) -> dict[int, int]:
    out: dict[int, int] = {}
    for item in text.split(","):
        a, b = item.strip().split(":")
        out[int(a)] = int(b)
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--deck", default="slides/02-resolution-problemes")
    ap.add_argument("--base-url", required=True)
    ap.add_argument("--out", required=True, help="output directory, outside the repo")
    ap.add_argument("--diff", help="parity.json of a previous pass, compared side by side")
    ap.add_argument("--pairs", help="override the pair table, e.g. 5:4,17:17")
    ap.add_argument("--shots-dir", help="keep the Slidev frame screenshots (PNG)")
    ap.add_argument("--wait-ms", type=int, default=1500)
    args = ap.parse_args(argv)
    deck, out_dir = Path(args.deck), Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    pairs = parse_pairs(args.pairs) if args.pairs else PAIRS
    try:
        raw = measure_deck(args.base_url, deck, pairs, out_dir,
                           Path(args.shots_dir) if args.shots_dir else None, args.wait_ms)
    except Exception as exc:  # the pass did not run: incomplete, never a verdict
        print(f"measurement failed: {exc!r}", file=sys.stderr)
        return 2
    _mark_captures(raw["pairs"], deck)
    report = build_report(args.base_url, deck, raw)
    diff = None
    if args.diff:
        before = json.loads(Path(args.diff).read_text(encoding="utf-8"))
        diff = core.diff_pairs(before["pairs"], report["pairs"])
    (out_dir / "parity.json").write_text(json.dumps(report, ensure_ascii=False, indent=1), encoding="utf-8")
    (out_dir / "parity.md").write_text(render_markdown(report, diff), encoding="utf-8", newline="\n")
    s = report["summary"]
    print(f"-> {out_dir / 'parity.json'} ({s['measured']}/{s['pairs']} measured, {report['summary']['verdicts']})")
    return 0 if report["complete"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
