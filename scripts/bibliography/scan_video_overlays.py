#!/usr/bin/env python3
"""Repérer les incrustations d'une vidéo par ses coupures, et composer des planches de tri.

Origine : Concern du mainteneur sur #28772 (03/12 2026). Une distillation vidéo
part du texte -- transcription, chapitres, liens de la description -- et une
incrustation silencieuse n'entre dans aucune de ces trois sources : elle n'est
ni prononcée, ni chapitrée, ni liée. Les publications affichées à l'écran sans
être nommées restaient donc invisibles à la chaîne entière.

L'organe ferme cet angle mort en quatre gestes, sur un fichier vidéo LOCAL
(donc rétroactivement sur toute distillation passée) :

  1. DÉTECTER -- les changements bruts du flux vidéo : le filtre ``select`` de
     ffmpeg muni du critère ``scene`` rend, pour chaque coupure, son
     horodatage et son score. Une incrustation qui remplace le plan est une
     coupure franche ; c'est la signature que le Concern désigne.
  2. EXTRAIRE -- une frame juste APRÈS chaque coupure (l'incrustation suit le
     changement) et une juste AVANT (le plan qu'elle recouvre).
  3. COMPOSER -- des planches de N vignettes étiquetées (index, horodatage),
     plus un manifeste JSON : l'index y mène au fichier et à l'horodatage.
  4. RELIRE -- ``--select`` agrandit les frames retenues au tri ; le texte lu
     est ensuite confronté aux motifs d'identifiants (arXiv, DOI) avant dépôt.

Ce que l'organe NE fait pas : il n'écrit aucune référence, ne dépose rien au
gisement et ne juge pas la pertinence. Il rend des planches triables.

Limite déclarée : une incrustation qui apparaît en FONDU, sans coupure franche,
n'est pas vue par le mode coupures. ``--interval S`` la cherche par
échantillonnage régulier à la place ; les deux modes ne se cumulent pas dans
un même passage. Le score ``scene`` se mesure sur la vidéo RÉDUITE (largeur
``--analysis-width``, 320 par défaut) : c'est ce qui rend le passage d'un
épisode de deux heures pratiquable, et le seuil s'entend à cette échelle.

Sorties (dans ``--out``) :
    frames/f%04d_after.jpg, f%04d_before.jpg   les frames extraites
    sheets/sheet_%02d.jpg                      les planches
    manifest.json                              index, fichier, horodatage, score

Codes de sortie :
    0 -- passage mené à son terme (aucune coupure trouvée compris : c'est un
         résultat, le contre-témoin d'une vidéo sans coupure l'exige)
    2 -- erreur (ffmpeg absent, vidéo illisible, arguments incohérents)

Organisme utilitaire (``tooling``) : aucun statut d'échec propre, aucun
workflow CI ne s'y arrête.

Usage :
    python scan_video_overlays.py --video IN.mp4 --out DIR
    python scan_video_overlays.py --video IN.mp4 --out DIR --from 1:44:00
    python scan_video_overlays.py --video IN.mp4 --out DIR --interval 20
    python scan_video_overlays.py --video IN.mp4 --out DIR --select 3,7,12
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

# Analyse sur une vidéo réduite : le score de scène est stable à cette échelle
# et le passage d'un long épisode reste pratiquable. Le seuil par défaut est
# celui d'ffmpeg pour la détection de scène ; il est surchargeable.
DEFAULT_THRESHOLD = 0.30
DEFAULT_ANALYSIS_WIDTH = 320
DEFAULT_PER_SHEET = 12
DEFAULT_SHEET_COLS = 3
DEFAULT_TILE_WIDTH = 480
# La frame « après » est prise avec un décalage : l'incrustation n'est pas
# nécessairement posée à la frame même de la coupure (transition d'un ou deux
# temps). Un demi-seconde suffit sur les incrustations mesurées.
AFTER_DELAY = 0.5
BEFORE_DELAY = 0.5

SCENE_LINE_RE = re.compile(r"lavfi\.scene_score=([0-9.]+)")
FRAME_LINE_RE = re.compile(r"pts_time:([0-9.]+)")


class OrganError(RuntimeError):
    """Erreur d'usage ou d'environnement : l'organe s'arrête avec exit 2."""


def _run(cmd: list[str], timeout: int = 3600) -> subprocess.CompletedProcess:
    """Exécute une commande sans shell, en texte UTF-8 tolérant."""
    return subprocess.run(
        cmd, capture_output=True, text=True, encoding="utf-8",
        errors="replace", timeout=timeout,
    )


def _ffmpeg() -> str:
    exe = shutil.which("ffmpeg")
    if exe is None:
        raise OrganError(
            "ffmpeg introuvable sur le PATH. Réparation attendue (règle F) : "
            "installer ffmpeg, pas contourner l'organe."
        )
    return exe


def parse_time(code: str) -> float:
    """``SS`` / ``MM:SS`` / ``HH:MM:SS`` -> secondes."""
    text = code.strip()
    sign = -1.0 if text.startswith("-") else 1.0
    parts = text.lstrip("-").split(":")
    if not 1 <= len(parts) <= 3 or not all(p.isdigit() for p in parts):
        raise OrganError(f"horodatage illisible : {code!r}")
    if any(int(p) > 59 for p in parts[1:]):
        raise OrganError(f"horodatage illisible : {code!r}")
    total = 0.0
    for part in parts:
        total = total * 60 + int(part)
    return sign * total


def fmt_time(seconds: float) -> str:
    s = int(round(seconds))
    return f"{s // 3600:02d}:{s % 3600 // 60:02d}:{s % 60:02d}"


def parse_scene_metadata(text: str, require_score: bool = True) -> list[dict]:
    """Sortie de ``metadata=print`` -> ``[{"t": float, "score": float}]``.

    Une frame sélectionnée imprime son en-tête (``frame:N pts:X pts_time:T``)
    puis ses métadonnées (``lavfi.scene_score=S``). L'horodatage est celui de
    l'en-tête qui PRÉCÈDE le score, jamais celui qui suit.

    ``require_score=False`` (mode intervalle) ne lit que les en-têtes : le
    filtre ``fps`` ne pose aucun score de scène, et les lire serait une
    absence, pas une coupure.
    """
    cuts: list[dict] = []
    pending: float | None = None
    for raw in text.splitlines():
        line = raw.strip()
        m = FRAME_LINE_RE.search(line)
        if m:
            pending = float(m.group(1))
            if not require_score:
                cuts.append({"t": pending, "score": 0.0})
                pending = None
            continue
        m = SCENE_LINE_RE.search(line)
        if m and pending is not None:
            cuts.append({"t": pending, "score": float(m.group(1))})
            pending = None
    return cuts


def detect_cuts(
    video: Path,
    threshold: float = DEFAULT_THRESHOLD,
    analysis_width: int = DEFAULT_ANALYSIS_WIDTH,
    start: float | None = None,
    end: float | None = None,
    interval: float | None = None,
) -> list[dict]:
    """Coupures de ``video`` (mode scène) ou échantillons réguliers (mode intervalle).

    En mode scène, seules les frames dont le score dépasse ``threshold`` sont
    imprimées. En mode intervalle, une frame toutes les ``interval`` secondes ;
    le score y vaut 0.0 (il n'y a pas de score de scène dans ce mode) et le
    champ reste présent pour que le manifeste garde une seule forme.
    """
    ffmpeg = _ffmpeg()
    if interval is not None and interval <= 0:
        raise OrganError("--interval doit être strictement positif")
    if interval is not None:
        # `metadata=print` n'imprime RIEN pour une frame sans métadonnée :
        # le filtre `fps` n'en pose aucune, il faut donc en poser une pour
        # que l'en-tête (et son horodatage) sorte.
        vf = (
            f"scale={analysis_width}:-2,fps=1/{interval}:start_time=0,"
            f"metadata=mode=add:key=svo_sample:value=1,metadata=print:file=-"
        )
    else:
        vf = (
            f"scale={analysis_width}:-2,"
            f"select='gt(scene,{threshold})',metadata=print:file=-"
        )
    # `-ss` AVANT `-i` : recherche en ENTRÉE (saut vers l'image-clé, puis
    # décodage court). Après `-i`, c'est une recherche en sortie : tout le
    # début serait décodé pour être jeté -- mesuré, et sans rebasing.
    cmd = [ffmpeg, "-hide_banner", "-nostats"]
    if start is not None:
        cmd += ["-ss", f"{start:.3f}"]
    cmd += ["-i", str(video)]
    if end is not None:
        # `-t` (durée) plutôt que `-to` (position) : après un `-ss` d'entrée,
        # les horodatages repartent de zéro (mesuré), et une durée se lit
        # sans ambiguïté.
        span = end - (start or 0.0)
        if span <= 0:
            raise OrganError("--to doit être strictement après --from")
        cmd += ["-t", f"{span:.3f}"]
    cmd += ["-vf", vf, "-an", "-f", "null", "-"]
    proc = _run(cmd)
    if proc.returncode != 0:
        raise OrganError(
            f"ffmpeg a échoué sur la détection (rc={proc.returncode}) : "
            f"{proc.stderr[-600:]}"
        )
    cuts = parse_scene_metadata(proc.stdout, require_score=interval is None)
    # Après un `-ss` d'entrée, les horodatages repartent de zéro (mesuré) :
    # on remet l'origine absolue pour que l'index du manifeste se lise sur
    # la vidéo entière. La toute première frame n'a pas besoin d'être
    # écartée en mode scène : sans frame précédente, ffmpeg lui donne un
    # score nul, donc jamais supérieur au seuil.
    if start is not None:
        for c in cuts:
            c["t"] += start
    return cuts


def extract_frame(video: Path, timestamp: float, dest: Path) -> bool:
    """Écrit une frame JPEG de ``video`` à ``timestamp``. Vrai si le fichier existe."""
    dest.parent.mkdir(parents=True, exist_ok=True)
    cmd = [
        _ffmpeg(), "-hide_banner", "-nostats", "-loglevel", "error",
        "-ss", f"{max(timestamp, 0.0):.3f}", "-i", str(video),
        "-frames:v", "1", "-q:v", "2", "-y", str(dest),
    ]
    proc = _run(cmd, timeout=600)
    return proc.returncode == 0 and dest.exists() and dest.stat().st_size > 0


def gray_signature(path: Path) -> str:
    """Empreinte d'une frame réduite en niveaux de gris 16x16 (dédup)."""
    from PIL import Image

    with Image.open(path) as im:
        gray = im.convert("L").resize((16, 16))
        return hashlib.sha1(gray.tobytes()).hexdigest()


def build_sheets(
    entries: list[dict], sheets_dir: Path, per_sheet: int = DEFAULT_PER_SHEET,
    cols: int = DEFAULT_SHEET_COLS, tile_width: int = DEFAULT_TILE_WIDTH,
) -> list[str]:
    """Compose les planches de tri. Rend la liste des fichiers de planche."""
    from PIL import Image, ImageDraw

    sheets_dir.mkdir(parents=True, exist_ok=True)
    sheets: list[str] = []
    if not entries:
        return sheets

    band = 24
    for start in range(0, len(entries), per_sheet):
        chunk = entries[start:start + per_sheet]
        tiles = []
        tile_h = 0
        for entry in chunk:
            frame_path = entry["after_path"]
            if not frame_path or not Path(frame_path).exists():
                continue
            with Image.open(frame_path) as im:
                im = im.convert("RGB")
                ratio = im.height / im.width if im.width else 1
                resized = im.resize((tile_width, max(1, int(tile_width * ratio))))
            tiles.append((entry, resized))
            tile_h = max(tile_h, resized.height)
        if not tiles:
            continue
        rows = math_ceil(len(tiles), cols)
        width = cols * tile_width + (cols + 1) * 8
        height = rows * (tile_h + band) + (rows + 1) * 8
        sheet = Image.new("RGB", (width, height), (16, 16, 16))
        draw = ImageDraw.Draw(sheet)
        for i, (entry, resized) in enumerate(tiles):
            row, col = divmod(i, cols)
            x = 8 + col * (tile_width + 8)
            y = 8 + row * (tile_h + band + 8)
            label = f"#{entry['index']:04d}  {entry['time']}"
            draw.text((x + 4, y + 4), label, fill=(255, 220, 120))
            sheet.paste(resized, (x, y + band))
        out = sheets_dir / f"sheet_{len(sheets) + 1:02d}.jpg"
        sheet.save(out, quality=88)
        sheets.append(str(out))
    return sheets


def math_ceil(a: int, b: int) -> int:
    return -(-a // b)


def select_frames(entries: list[dict], indices: list[int], dest_dir: Path) -> list[str]:
    """Copie en pleine résolution les frames retenues au tri."""
    dest_dir.mkdir(parents=True, exist_ok=True)
    written: list[str] = []
    for idx in indices:
        for entry in entries:
            if entry["index"] == idx and entry["after_path"]:
                src = Path(entry["after_path"])
                if src.exists():
                    dst = dest_dir / f"selected_{idx:04d}.jpg"
                    shutil.copyfile(src, dst)
                    written.append(str(dst))
                break
    return written


def run(
    video: Path, out_dir: Path, threshold: float = DEFAULT_THRESHOLD,
    analysis_width: int = DEFAULT_ANALYSIS_WIDTH, start: float | None = None,
    end: float | None = None, interval: float | None = None,
    per_sheet: int = DEFAULT_PER_SHEET, cols: int = DEFAULT_SHEET_COLS,
    selected: list[int] | None = None, keep_before: bool = True,
) -> dict:
    """Passe complète : détection, extraction, planches, manifeste."""
    if not video.exists():
        raise OrganError(f"vidéo introuvable : {video}")
    out_dir.mkdir(parents=True, exist_ok=True)
    frames_dir = out_dir / "frames"
    sheets_dir = out_dir / "sheets"

    cuts = detect_cuts(
        video, threshold=threshold, analysis_width=analysis_width,
        start=start, end=end, interval=interval,
    )

    entries: list[dict] = []
    previous_signature = ""
    for i, cut in enumerate(cuts, start=1):
        after_t = cut["t"] + AFTER_DELAY
        before_t = max(cut["t"] - BEFORE_DELAY, 0.0)
        after_path = frames_dir / f"f{i:04d}_after.jpg"
        ok = extract_frame(video, after_t, after_path)
        entry = {
            "index": i,
            "t": round(cut["t"], 3),
            "time": fmt_time(cut["t"]),
            "score": round(cut["score"], 4),
            "after_path": str(after_path) if ok else None,
            "after_time": fmt_time(after_t),
        }
        if ok and after_path.exists():
            signature = gray_signature(after_path)
            entry["duplicate_of_previous"] = bool(
                signature and signature == previous_signature
            )
            previous_signature = signature
        if keep_before:
            before_path = frames_dir / f"f{i:04d}_before.jpg"
            if extract_frame(video, before_t, before_path):
                entry["before_path"] = str(before_path)
                entry["before_time"] = fmt_time(before_t)
        entries.append(entry)

    sheets = build_sheets(entries, sheets_dir, per_sheet=per_sheet, cols=cols)
    selected_files = []
    if selected:
        selected_files = select_frames(entries, selected, out_dir / "selected")

    manifest = {
        "video": str(video),
        "video_bytes": video.stat().st_size,
        "mode": "interval" if interval is not None else "scene",
        "threshold": threshold,
        "analysis_width": analysis_width,
        "window": {"from": start, "to": end},
        "cuts_detected": len(cuts),
        "entries": entries,
        "sheets": sheets,
        "selected": selected_files,
    }
    (out_dir / "manifest.json").write_text(
        json.dumps(manifest, ensure_ascii=False, indent=2), encoding="utf-8"
    )
    return manifest


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Repérer les incrustations d'une vidéo par ses coupures."
    )
    parser.add_argument("--video", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--threshold", type=float, default=DEFAULT_THRESHOLD)
    parser.add_argument("--analysis-width", type=int, default=DEFAULT_ANALYSIS_WIDTH)
    parser.add_argument("--from", dest="start", type=str, default=None)
    parser.add_argument("--to", dest="end", type=str, default=None)
    parser.add_argument("--interval", type=float, default=None)
    parser.add_argument("--per-sheet", type=int, default=DEFAULT_PER_SHEET)
    parser.add_argument("--cols", type=int, default=DEFAULT_SHEET_COLS)
    parser.add_argument(
        "--select", type=str, default=None,
        help="indices de frames à agrandir (séparés par des virgules)",
    )
    args = parser.parse_args(argv)

    try:
        start = parse_time(args.start) if args.start else None
        end = parse_time(args.end) if args.end else None
        selected = None
        if args.select:
            selected = [int(x) for x in args.select.replace(" ", "").split(",") if x]
        manifest = run(
            args.video, args.out, threshold=args.threshold,
            analysis_width=args.analysis_width, start=start, end=end,
            interval=args.interval, per_sheet=args.per_sheet, cols=args.cols,
            selected=selected,
        )
    except OrganError as exc:
        print(f"ERREUR : {exc}", file=sys.stderr)
        return 2
    except ValueError as exc:
        print(f"ERREUR : {exc}", file=sys.stderr)
        return 2

    print(
        f"coupures={manifest['cuts_detected']} "
        f"planches={len(manifest['sheets'])} "
        f"manifeste={args.out / 'manifest.json'}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
