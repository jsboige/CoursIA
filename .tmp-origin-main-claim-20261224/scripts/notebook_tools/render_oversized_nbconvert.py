"""Render a notebook to standalone HTML via nbconvert, without executing it.

Piste 2 de #10968 : un notebook dont l'output massif fait boucler pandoc sous
Quarto (`echo: true`) est rendu en quelques secondes par nbconvert, qui lit les
outputs committés (jamais de kernel). Ce script rend reproductible cette mesure
et valide le résultat : code visible, images embarquées, wallclock borné.

Usage:
    python render_oversized_nbconvert.py <notebook.ipynb>... [--outdir DIR]
    python render_oversized_nbconvert.py --check <notebook.ipynb>...  # exit 1 si échec

Read-only : le notebook n'est jamais modifié (C.2 / Stop & Repair).
"""

from __future__ import annotations

import argparse
from html.parser import HTMLParser
import glob
import subprocess
import sys
import time
from pathlib import Path


class _LabCellStats(HTMLParser):
    """Compte les éléments du DOM des cellules, pas les chaînes du CSS."""

    _VOID_TAGS = {"area", "base", "br", "col", "embed", "hr", "img", "input",
                  "link", "meta", "param", "source", "track", "wbr"}

    def __init__(self) -> None:
        super().__init__()
        self._stack: list[tuple[str, set[str], bool, bool]] = []
        self.input_areas = 0
        self.output_areas = 0
        self.images = 0

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        values = dict(attrs)
        classes = set((values.get("class") or "").split())
        direct_parent_is_main = bool(self._stack and self._stack[-1][0] == "main")
        is_notebook_cell = (
            tag == "div" and direct_parent_is_main
            and "jp-Cell" in classes and "jp-Notebook-cell" in classes
        )
        is_code_cell = is_notebook_cell and "jp-CodeCell" in classes
        in_code_cell = is_code_cell or any(is_code for _, _, _, is_code in self._stack)
        in_cell = is_notebook_cell or any(is_cell for _, _, is_cell, _ in self._stack)
        input_wrapper = bool(
            len(self._stack) >= 2
            and "jp-Cell-inputWrapper" in self._stack[-1][1]
            and self._stack[-2][3]
        )
        output_wrapper = bool(
            len(self._stack) >= 2
            and "jp-Cell-outputWrapper" in self._stack[-1][1]
            and self._stack[-2][3]
        )
        if in_code_cell and input_wrapper and "jp-InputArea" in classes:
            self.input_areas += 1
        if in_code_cell and output_wrapper and "jp-OutputArea" in classes:
            self.output_areas += 1
        if in_cell and tag == "img" and (values.get("src") or "").startswith("data:image/"):
            self.images += 1
        if tag not in self._VOID_TAGS:
            self._stack.append((tag, classes, is_notebook_cell, is_code_cell))

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        self.handle_starttag(tag, attrs)
        if tag not in self._VOID_TAGS:
            self.handle_endtag(tag)

    def handle_endtag(self, tag: str) -> None:
        # nbconvert's lab template is well-formed, but unwind to the matching
        # tag so optional/custom elements cannot leak cell context forward.
        for index in range(len(self._stack) - 1, -1, -1):
            if self._stack[index][0] == tag:
                del self._stack[index:]
                break


def _html_stats(path: Path) -> dict[str, int]:
    """Compte les éléments des cellules du HTML nbconvert (lab template)."""
    data = path.read_text(encoding="utf-8", errors="replace")
    parser = _LabCellStats()
    parser.feed(data)
    parser.close()
    return {
        "doctype": int(data.lstrip().startswith("<!DOCTYPE html>")),
        "input_areas": parser.input_areas,
        "output_areas": parser.output_areas,
        "images": parser.images,
        "bytes": len(data.encode("utf-8")),
    }


def render_one(nb: Path, outdir: Path | None = None, timeout_s: int = 600) -> dict[str, object]:
    """Rend un notebook via nbconvert (outputs committés, pas d'exécution)."""
    nb = nb.expanduser().absolute()
    if not nb.is_file():
        return {"notebook": str(nb), "status": "FAIL", "reason": "notebook absent ou non lisible"}
    output_dir = (outdir.expanduser().resolve() if outdir is not None
                  else nb.parent.resolve())
    output_dir.mkdir(parents=True, exist_ok=True)
    stem = nb.stem
    html = output_dir / f"{stem}.html"
    if html.exists() and html.samefile(nb):
        return {"notebook": str(nb), "status": "FAIL",
                "reason": f"la destination HTML est un alias du notebook source : {html}"}
    if html.is_symlink():
        return {"notebook": str(nb), "status": "FAIL",
                "reason": f"la destination HTML symbolique est ambiguë : {html}"}
    start = time.perf_counter()
    cmd = [
        sys.executable, "-m", "nbconvert",
        "--to", "html", "--HTMLExporter.template_name=lab",
        "--ExecutePreprocessor.enabled=False",
        "--output", "{notebook_name}", "--output-dir", str(output_dir),
        glob.escape(str(nb)),
    ]
    try:
        subprocess.run(cmd, check=True, timeout=timeout_s,
                       capture_output=True, text=True, encoding="utf-8", errors="replace")
        wallclock_s = round(time.perf_counter() - start, 2)
    except subprocess.TimeoutExpired:
        return {"notebook": str(nb), "status": "FAIL", "reason": f"timeout>{timeout_s}s",
                "wallclock_s": timeout_s}
    except subprocess.CalledProcessError as exc:
        return {"notebook": str(nb), "status": "FAIL",
                "reason": exc.stderr.strip().splitlines()[-1][:200]
                if exc.stderr else f"exit {exc.returncode}"}
    if not html.is_file():
        return {"notebook": str(nb), "status": "FAIL",
                "reason": f"nbconvert n'a pas produit le fichier attendu : {html}"}
    stats = _html_stats(html)
    ok = (stats["doctype"] == 1 and stats["input_areas"] > 0 and stats["bytes"] > 0)
    result: dict[str, object] = {
        "notebook": str(nb),
        "status": "RENDER_OK" if ok else "FAIL",
        "wallclock_s": wallclock_s,
        "html_bytes": stats["bytes"],
        "code_areas": stats["input_areas"],
        "output_areas": stats["output_areas"],
        "images": stats["images"],
        "html_path": str(html),
    }
    if not ok:
        reason = []
        if stats["doctype"] != 1:
            reason.append("doctype HTML absent")
        if stats["input_areas"] == 0:
            reason.append("aucune zone d'entrée de code dans les cellules")
        if stats["bytes"] == 0:
            reason.append("HTML vide")
        result["reason"] = "; ".join(reason)
    return result


def _preflight_destinations(notebooks: list[Path], outdir: Path | None) -> tuple[list[Path], list[str]]:
    """Refuse les sorties qui écraseraient une entrée ou une autre sortie."""
    inputs = [nb.expanduser().absolute() for nb in notebooks]
    destinations = []
    for nb in inputs:
        output_dir = outdir.expanduser().resolve() if outdir is not None else nb.parent.resolve()
        destinations.append(output_dir / f"{nb.stem}.html")

    errors: list[str] = []
    seen: dict[Path, Path] = {}
    for index, destination in enumerate(destinations):
        normalized = destination.resolve(strict=False)
        prior = seen.get(normalized)
        if prior is not None:
            errors.append(f"collision de sortie '{destination}' entre '{prior}' et '{inputs[index]}'")
        else:
            seen[normalized] = inputs[index]

        if destination.is_symlink():
            errors.append(f"destination de sortie symbolique refusée : '{destination}'")
        if not destination.exists():
            continue
        if not destination.is_file():
            errors.append(f"destination de sortie existante non fichier : '{destination}'")
            continue
        for source in inputs:
            if source.is_file() and destination.samefile(source):
                errors.append(f"collision de sortie : '{destination}' désigne le notebook source '{source}'")
        for prior_destination in destinations[:index]:
            if prior_destination.exists() and destination.samefile(prior_destination):
                errors.append(f"collision de sorties existantes : '{destination}' et '{prior_destination}' désignent le même fichier")
    return destinations, errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("notebooks", nargs="+", type=Path,
                        help="notebooks à rendre (outputs committés)")
    parser.add_argument("--outdir", type=Path, default=None,
                        help="répertoire de sortie (défaut: côté du notebook)")
    parser.add_argument("--check", action="store_true",
                        help="exit 1 si un notebook échoue (CI)")
    args = parser.parse_args()

    _, preflight_errors = _preflight_destinations(args.notebooks, args.outdir)
    if preflight_errors:
        for error in dict.fromkeys(preflight_errors):
            print(f"ERREUR : {error} ; aucune écriture effectuée.", file=sys.stderr)
        return 2

    results = [render_one(nb, args.outdir) for nb in args.notebooks]
    for r in results:
        if r["status"] == "RENDER_OK":
            print(f"RENDER_OK {r['wallclock_s']:>6.1f}s "
                  f"{r['html_bytes']}o {r['code_areas']} code-areas "
                  f"{r['images']} img — {r['notebook']}")
        else:
            print(f"FAIL      {r['reason']} — {r['notebook']}")

    failures = [r for r in results if r["status"] != "RENDER_OK"]
    return 1 if (args.check and failures) else 0


if __name__ == "__main__":
    raise SystemExit(main())
