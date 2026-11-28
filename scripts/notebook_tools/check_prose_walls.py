#!/usr/bin/env python3
"""Recense les carnets « compliques » de l'Epic #18703 (murs de prose, payoff tardif, volume).

Pourquoi cet outil existe
-------------------------
Issue #29036, fille de l'Epic #18703. L'Epic definit un carnet « complique »
par trois mesures observables :

| Critere       | Mesure                                          | Seuil       |
|---------------|-------------------------------------------------|-------------|
| Murs de prose | cellule markdown de plus de N caracteres        | 2 murs      |
| Payoff tardif | position de la premiere SORTIE image (% du carnet) | 40 %    |
| Volume        | total des caracteres de source                  | 60 000      |

Aucun organe du depot ne les mesurait : le census du 01/10 est epuise, celui du
18/11 (75 candidats) venait d'un script de lane non commite. Cet organe est le
rejeu **commite** de ce census : meme corpus (fichiers **suivis** seulement),
memes seuils, meme carve-out.

Definitions retenues (et pourquoi)
------------------------------------
Elles sont inferées des six comptes du constat de #29036, mesure sur `main`
`51513d8d3d03` le 28/11 ; les seuils sont tous **en parametre**.

1. **Corpus** : les `.ipynb` **suivis** (`git ls-files`) sous
   `MyIA.AI.Notebooks/`. Sont exclus : les repertoires `_archive/`, `_output/`
   et `.ipynb_checkpoints/`, les fichiers `*_output.ipynb` et les jumeaux
   `*_en.ipynb`. Un carnet de moins de 15 cellules n'est pas censusable
   (le seuil de 15 cellules vient du census de l'Epic).
2. **Mur** : une cellule **markdown** dont la source concatenee depasse
   `--wall-chars` (4000) caracteres. Un enonce d'exercice est **exempt**
   (derogation #17777) : l'exemption porte sur une cellule dont la source
   **COMMENCE** par un titre `## Exercice` -- pas sur une cellule qui contient
   un tel titre plus bas, qui reste un mur.
3. **Volume** : somme des longueurs de source de **toutes** les cellules
   (markdown, code et raw), pas seulement du markdown. C'est le sens de
   « total caracteres de source » dans l'Epic.
4. **Image** : une cellule dont une **sortie** (`outputs`) porte un mime
   `image/*` (raster ou SVG). Le markdown `![](...)`, le HTML `<img>` et les
   pieces jointes ne sont pas des figures : l'Epic parle de « premiere sortie
   image ».
5. **Position** : indice de la premiere cellule figure / nombre de cellules du
   carnet. Le ratio en caracteres et le ratio en cellules de code donnent des
   comptes differents ; le ratio en cellules est celui qui reproduit les
   comptes du constat.

Usage
-----
    python scripts/notebook_tools/check_prose_walls.py              # rapport texte
    python scripts/notebook_tools/check_prose_walls.py --json       # sortie structuree
    python scripts/notebook_tools/check_prose_walls.py --fail       # rc 1 si un carnet est "complique"
    python scripts/notebook_tools/check_prose_walls.py --ref 51513d8d3d03   # rejoue un commit
    python scripts/notebook_tools/check_prose_walls.py --self-test
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from typing import Any, Dict, Iterable, List, Optional, Tuple

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
NOTEBOOK_ROOT = "MyIA.AI.Notebooks"

EXCLUDED_DIRS = ("_archive", "_output", ".ipynb_checkpoints")
EXCLUDED_SUFFIXES = ("_output.ipynb", "_en.ipynb")

# Derogation #17777 : un enonce d'exercice est un titre de section `## Exercice`.
# Le pluriel `## Exercices` n'en fait pas partie (le mot est suivi d'une
# lettre) : un bloc d'exercices reste un mur de prose.
EXERCISE_RE = re.compile(r"^##\s+Exercice\b", re.IGNORECASE)

DEFAULT_WALL_CHARS = 4000
DEFAULT_MIN_CELLS = 15
DEFAULT_VOLUME_CHARS = 60000
DEFAULT_IMAGE_POSITION = 0.40


# ---------------------------------------------------------------------------
# Lecture
# ---------------------------------------------------------------------------


def cell_source(cell: Dict[str, Any]) -> str:
    """Source d'une cellule (liste de lignes ou chaine)."""
    src = cell.get("source", "")
    if isinstance(src, list):
        return "".join(str(part) for part in src)
    if isinstance(src, str):
        return src
    return ""


def is_exercise_statement(source: str) -> bool:
    """Vrai si la cellule est un enonce d'exercice (derogation #17777)."""
    return bool(EXERCISE_RE.match(source.strip()))


def has_image_output(cell: Dict[str, Any]) -> bool:
    """Vrai si une sortie de la cellule porte un mime `image/*`."""
    for output in cell.get("outputs") or []:
        data = output.get("data") or {}
        if not isinstance(data, dict):
            continue
        for mime in data:
            if str(mime).lower().startswith("image/"):
                return True
    return False


def is_excluded(rel_path: str) -> bool:
    """Vrai si le chemin est exclu du corpus (archives, sorties, jumeaux `_en`)."""
    parts = rel_path.replace("\\", "/").split("/")
    for part in parts[:-1]:
        if part in EXCLUDED_DIRS:
            return True
    return parts[-1].endswith(EXCLUDED_SUFFIXES)


def _git(repo_root: str, args: List[str]) -> bytes:
    """Appelle git et renvoie sa sortie standard (echec = exception)."""
    proc = subprocess.run(
        ["git", "-C", repo_root, *args],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            "git %s a echoue (rc=%d) : %s"
            % (" ".join(args), proc.returncode,
               proc.stderr.decode("utf-8", "replace").strip())
        )
    return proc.stdout


def _tracked_paths(repo_root: str, root: str) -> List[str]:
    """Chemins relative des `.ipynb` **suivis** sous `root`."""
    raw = _git(repo_root, ["ls-files", "-z", "--", root])
    out = []
    for chunk in raw.decode("utf-8", "replace").split("\0"):
        if chunk.strip().endswith(".ipynb"):
            out.append(chunk.replace("\\", "/"))
    return sorted(out)


def _tree_paths(repo_root: str, root: str, ref: str) -> List[Tuple[str, str]]:
    """(chemin, sha) des `.ipynb` de `ref` sous `root`."""
    raw = _git(repo_root, ["ls-tree", "-r", "-z", ref])
    out = []
    for chunk in raw.decode("utf-8", "replace").split("\0"):
        if not chunk:
            continue
        meta, _, path = chunk.partition("\t")
        parts = meta.split()
        if len(parts) >= 3 and parts[1] == "blob" and path.endswith(".ipynb"):
            if path.replace("\\", "/").startswith(root.rstrip("/") + "/"):
                out.append((path.replace("\\", "/"), parts[2]))
    return sorted(out)


def _read_blobs(repo_root: str, entries: List[Tuple[str, str]]) -> Iterable[Tuple[str, bytes]]:
    """Lit le contenu des blobs via `git cat-file --batch`.

    La liste des sha est fournie par un FICHIER : ecrire sur le stdin de
    l'enfant pendant qu'il ecrit 800 Mo sur sa sortie deadlock (le tampon de
    tube Windows fait 64 Ko).
    """
    if not entries:
        return
    handle, feed = tempfile.mkstemp(prefix="prose_walls_feed_", suffix=".txt")
    try:
        with os.fdopen(handle, "w", encoding="ascii", newline="\n") as fh:
            for _, sha in entries:
                fh.write(sha + "\n")
        with open(feed, "rb") as stdin, subprocess.Popen(
            ["git", "-C", repo_root, "cat-file", "--batch"],
            stdin=stdin,
            stdout=subprocess.PIPE,
            bufsize=1 << 20,
        ) as proc:
            assert proc.stdout is not None
            stream = proc.stdout
            for path, sha in entries:
                header = stream.readline().decode("utf-8", "replace").strip()
                if not header:
                    break
                fields = header.split()
                if len(fields) >= 3 and fields[1] == "blob":
                    size = int(fields[2])
                    body = stream.read(size)
                    stream.read(1)  # le separateur final
                    yield path, body
                else:
                    yield path, b""
            proc.wait()
    finally:
        if os.path.exists(feed):
            os.unlink(feed)


def _read_worktree(repo_root: str, paths: List[str]) -> Iterable[Tuple[str, bytes]]:
    """Lit les fichiers du travail courant."""
    for rel in paths:
        absolute = os.path.join(repo_root, rel.replace("/", os.sep))
        try:
            with open(absolute, "rb") as fh:
                yield rel, fh.read()
        except OSError:
            yield rel, b""


# ---------------------------------------------------------------------------
# Mesure
# ---------------------------------------------------------------------------


def measure(notebook: Dict[str, Any], wall_chars: int = DEFAULT_WALL_CHARS) -> Dict[str, Any]:
    """Mesure un carnet : murs, volume, premiere figure et sa position."""
    cells = notebook.get("cells") or []
    total = len(cells)
    walls: List[Dict[str, int]] = []
    volume = 0
    first_image: Optional[int] = None
    for index, cell in enumerate(cells):
        source = cell_source(cell)
        volume += len(source)
        if cell.get("cell_type") == "markdown" and len(source) > wall_chars:
            if not is_exercise_statement(source):
                walls.append({"index": index, "chars": len(source)})
        if first_image is None and has_image_output(cell):
            first_image = index
    position = None
    if first_image is not None and total:
        position = first_image / total
    return {
        "cells": total,
        "walls": walls,
        "wall_count": len(walls),
        "volume": volume,
        "first_image": first_image,
        "position": position,
    }


def _census(cells: Iterable[Tuple[str, bytes]], wall_chars: int, min_cells: int,
            volume_chars: int, image_position: float) -> Dict[str, Any]:
    """Compte et classe les carnets lus."""
    counts = {
        "tracked": 0,
        "excluded": 0,
        "read": 0,
        "unread": 0,
        "min_cells": 0,
        "one_wall": 0,
        "two_walls": 0,
        "two_walls_and_volume": 0,
        "late_image": 0,
        "late_image_and_volume": 0,
        "no_image": 0,
        "all_criteria": 0,
    }
    two_walls: List[Dict[str, Any]] = []
    all_criteria: List[str] = []
    unread: List[str] = []
    for rel, body in cells:
        counts["tracked"] += 1
        if is_excluded(rel):
            counts["excluded"] += 1
            continue
        try:
            notebook = json.loads(body.decode("utf-8"))
        except (UnicodeDecodeError, ValueError):
            counts["unread"] += 1
            unread.append(rel)
            continue
        if not isinstance(notebook, dict):
            counts["unread"] += 1
            unread.append(rel)
            continue
        counts["read"] += 1
        metrics = measure(notebook, wall_chars)
        if metrics["cells"] < min_cells:
            continue
        counts["min_cells"] += 1
        walls = metrics["wall_count"]
        volume_ok = metrics["volume"] >= volume_chars
        late = metrics["position"] is not None and metrics["position"] >= image_position
        if walls >= 1:
            counts["one_wall"] += 1
        if walls >= 2:
            counts["two_walls"] += 1
            if volume_ok:
                counts["two_walls_and_volume"] += 1
                two_walls.append({
                    "path": rel,
                    "cells": metrics["cells"],
                    "walls": metrics["walls"],
                    "volume": metrics["volume"],
                    "first_image": metrics["first_image"],
                    "position": metrics["position"],
                })
        if late:
            counts["late_image"] += 1
            if volume_ok:
                counts["late_image_and_volume"] += 1
        if metrics["first_image"] is None:
            counts["no_image"] += 1
        if walls >= 2 and late and volume_ok:
            counts["all_criteria"] += 1
            all_criteria.append(rel)
    two_walls.sort(key=lambda item: (-len(item["walls"]), -item["volume"], item["path"]))
    return {
        "counts": counts,
        "two_walls_and_volume": two_walls,
        "all_criteria": all_criteria,
        "unread": unread,
    }


def census(root: str = NOTEBOOK_ROOT, wall_chars: int = DEFAULT_WALL_CHARS,
           min_cells: int = DEFAULT_MIN_CELLS, volume_chars: int = DEFAULT_VOLUME_CHARS,
           image_position: float = DEFAULT_IMAGE_POSITION, ref: Optional[str] = None,
           repo_root: str = REPO_ROOT) -> Dict[str, Any]:
    """Census complet du corpus (suivi, ou commit donne via `ref`)."""
    if ref:
        entries = _tree_paths(repo_root, root, ref)
        source = _read_blobs(repo_root, entries)
    else:
        paths = _tracked_paths(repo_root, root)
        source = _read_worktree(repo_root, paths)
    result = _census(source, wall_chars, min_cells, volume_chars, image_position)
    result["criteria"] = {
        "root": root,
        "wall_chars": wall_chars,
        "min_cells": min_cells,
        "volume_chars": volume_chars,
        "image_position": image_position,
        "ref": ref,
    }
    return result


# ---------------------------------------------------------------------------
# Rendu
# ---------------------------------------------------------------------------


def report(result: Dict[str, Any]) -> str:
    """Rendu texte du census."""
    criteria = result["criteria"]
    counts = result["counts"]
    lines = [
        "Census des carnets compliques (criteres de l'Epic #18703)",
        "  mur >= %d caracteres (exempt : enonce `## Exercice`) ; volume >= %d caracteres ;"
        % (criteria["wall_chars"], criteria["volume_chars"]),
        "  premiere figure (sortie image/*) a >= %d %% du carnet ; plancher %d cellules"
        % (round(criteria["image_position"] * 100), criteria["min_cells"]),
        "  corpus : %s%s" % (criteria["root"], (" @ " + criteria["ref"]) if criteria["ref"] else ""),
        "",
        "  suivis : %d ; exclus : %d ; lus : %d ; illisibles : %d ; >= %d cellules : %d"
        % (counts["tracked"], counts["excluded"], counts["read"], counts["unread"],
           criteria["min_cells"], counts["min_cells"]),
        "  un mur ou plus : %d ; deux murs ou plus : %d ; deux murs et volume : %d"
        % (counts["one_wall"], counts["two_walls"], counts["two_walls_and_volume"]),
        "  premiere figure tardive : %d ; tardive et volume : %d ; aucune figure : %d"
        % (counts["late_image"], counts["late_image_and_volume"], counts["no_image"]),
        "  les trois criteres : %d" % counts["all_criteria"],
    ]
    if result["all_criteria"]:
        lines.append("")
        lines.append("Trois criteres :")
        for path in result["all_criteria"]:
            lines.append("  - %s" % path)
    if result["two_walls_and_volume"]:
        lines.append("")
        lines.append("Deux murs et volume (%d) :" % len(result["two_walls_and_volume"]))
        for item in result["two_walls_and_volume"]:
            walls = ", ".join(
                "(%d,%d)" % (wall["index"], wall["chars"]) for wall in item["walls"])
            position = "-" if item["position"] is None else "%.0f%%" % (item["position"] * 100)
            lines.append("  - %s [murs %s ; %d c ; figure %s]"
                         % (item["path"], walls, item["volume"], position))
    if result["unread"]:
        lines.append("")
        lines.append("Illisibles (%d) :" % len(result["unread"]))
        for path in result["unread"]:
            lines.append("  - %s" % path)
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Controle interne
# ---------------------------------------------------------------------------


def _md(source: str) -> Dict[str, Any]:
    """Cellule markdown synthetique."""
    return {"cell_type": "markdown", "source": source.splitlines(True)}


def _code(source: str) -> Dict[str, Any]:
    """Cellule de code synthetique."""
    return {"cell_type": "code", "source": source.splitlines(True),
            "outputs": [], "execution_count": None}


def _image_cell(source: str = "plot()") -> Dict[str, Any]:
    """Cellule de code portant une sortie image (PNG)."""
    cell = _code(source)
    cell["outputs"] = [{"output_type": "display_data",
                        "data": {"image/png": "iVBORw0KGgo="}}]
    return cell


def self_test() -> int:
    """Controle interne : cas synthetiques, sans dependance au corpus."""
    long_text = "x" * 4001
    cases = []

    # 1. controle POSITIF : une cellule de 4001 caracteres est un mur.
    cases.append((
        "mur de 4001 caracteres",
        measure({"cells": [_md(long_text)]}, 4000)["wall_count"],
        1,
    ))
    # 2. controle NEGATIF : l'enonce d'exercice est exempt (#17777).
    cases.append((
        "enonce d'exercice exempt",
        measure({"cells": [_md("## Exercice 3\n\n" + long_text)]}, 4000)["wall_count"],
        0,
    ))
    # 3. controle NEGATIF : un carnet `_en` est exclu du corpus.
    cases.append((
        "jumeau _en exclu",
        int(is_excluded("Serie/Foo_en.ipynb")),
        1,
    ))
    cases.append((
        "carnet normal retenu",
        int(is_excluded("Serie/Foo.ipynb")),
        0,
    ))
    # 4. le seuil est strict : 4000 caracteres exactement n'est pas un mur.
    cases.append((
        "4000 caracteres exactement",
        measure({"cells": [_md("y" * 4000)]}, 4000)["wall_count"],
        0,
    ))
    # 5. une cellule de code n'est jamais un mur de prose.
    cases.append((
        "cellule de code ignoree",
        measure({"cells": [_code("z" * 5000)]}, 4000)["wall_count"],
        0,
    ))
    # 6. le volume compte TOUTES les cellules (markdown + code).
    metrics = measure({"cells": [_md("a" * 30000), _code("b" * 30000)]}, 4000)
    cases.append(("volume tous types de cellules", metrics["volume"], 60000))
    # 7. la figure est une SORTIE image/* ; le markdown `![]()` n'en est pas une.
    cases.append((
        "markdown image non figurante",
        measure({"cells": [_md("![schema](schema.png)"), _code("x=1")] * 1}, 4000)["first_image"],
        None,
    ))
    cases.append((
        "sortie image figurante",
        measure({"cells": [_code("x=1"), _image_cell()]}, 4000)["first_image"],
        1,
    ))
    # 8. la position est l'indice de la figure divise par le nombre de cellules.
    cells = [_code("c%d" % i) for i in range(8)] + [_image_cell()]
    cases.append((
        "position de la premiere figure",
        round(measure({"cells": cells}, 4000)["position"] or 0.0, 3),
        0.889,
    ))
    # 9. une enonce d'exercice PLUS BAS dans la cellule reste un mur.
    cases.append((
        "exercice non en tete : mur conserve",
        measure({"cells": [_md("## A retenir\n\n" + long_text + "\n\n## Exercice 1\n")]},
                4000)["wall_count"],
        1,
    ))

    failures = []
    for label, got, expected in cases:
        if got != expected:
            failures.append("%s : attendu %r, obtenu %r" % (label, expected, got))
    if failures:
        for failure in failures:
            sys.stderr.write("ECHEC %s\n" % failure)
        return 1
    sys.stdout.write("self-test OK (%d cas)\n" % len(cases))
    return 0


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=NOTEBOOK_ROOT, help="racine du corpus")
    parser.add_argument("--wall-chars", type=int, default=DEFAULT_WALL_CHARS,
                        help="seuil d'un mur de prose (defaut : %d)" % DEFAULT_WALL_CHARS)
    parser.add_argument("--min-cells", type=int, default=DEFAULT_MIN_CELLS,
                        help="plancher de cellules (defaut : %d)" % DEFAULT_MIN_CELLS)
    parser.add_argument("--volume-chars", type=int, default=DEFAULT_VOLUME_CHARS,
                        help="seuil de volume (defaut : %d)" % DEFAULT_VOLUME_CHARS)
    parser.add_argument("--image-position", type=float, default=DEFAULT_IMAGE_POSITION,
                        help="position de la premiere figure (defaut : %.2f)"
                        % DEFAULT_IMAGE_POSITION)
    parser.add_argument("--ref", default=None,
                        help="commit a lire au lieu du travail courant")
    parser.add_argument("--json", action="store_true", help="sortie structuree")
    parser.add_argument("--fail", action="store_true",
                        help="code de sortie 1 si un carnet a deux murs et le volume")
    parser.add_argument("--self-test", action="store_true", help="controle interne")
    args = parser.parse_args(argv)

    if args.self_test:
        return self_test()

    try:
        result = census(root=args.root, wall_chars=args.wall_chars,
                        min_cells=args.min_cells, volume_chars=args.volume_chars,
                        image_position=args.image_position, ref=args.ref)
    except RuntimeError as exc:
        sys.stderr.write("[prose-walls] %s\n" % exc)
        return 2

    if args.json:
        payload = {
            "criteria": result["criteria"],
            "counts": result["counts"],
            "two_walls_and_volume": result["two_walls_and_volume"],
            "all_criteria": result["all_criteria"],
            "unread": result["unread"],
        }
        sys.stdout.write(json.dumps(payload, ensure_ascii=False, indent=1) + "\n")
    else:
        sys.stdout.write(report(result) + "\n")
    if args.fail and result["counts"]["two_walls_and_volume"]:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
