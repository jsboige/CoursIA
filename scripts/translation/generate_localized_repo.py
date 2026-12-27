#!/usr/bin/env python3
"""Construit l'arbre d'un depot de langue ``CoursIA-<lang>`` hors du hub (Epic #29530, fille 2).

Un depot de langue est un **rendu** des CSV ``translations/<famille>/<serie>.csv``
(voir ``docs/reference/localized-repos-generation-plan.md``) : chaque notebook
du perimetre y devient ``<nom>_<lang>.ipynb`` par le moteur T4
(:func:`render_notebook.render`), les ressources non traduites (donnees,
scripts, Docker) y sont copiees telles quelles, et le harnais du hub
(``.claude/``, scripts de coordination, CSV) n'y entre pas.

Cet organe ne **traduit** pas : une cellule markdown dont ``text_<lang>`` est
vide est comptee comme ``missing_translation`` et son notebook est **saute**
(seuil 100 %, meme borne que le defaut ``--min-coverage 1.0`` de T4, #13544
§3). Il n'appelle ni le reseau ni un moteur LLM, ne cree jamais de depot git,
et n'ecrit jamais dans le hub.

Le depot porte aussi les **gabarits contributeur** de la fille 7
(``CONTRIBUTING.md`` et ``AGENTS.md``), copies depuis
``scripts/translation/templates/child-repo/`` a la racine de l'arbre : ils
decrivent le circuit de contribution d'une edition localisee (prose, code
traduit, correction de fond au pivot, nouveau carnet au hub) et la frontiere
qu'un contributeur -- ou son agent -- ne franchit pas.

Refus (exit 2, rien n'est ecrit) :

* ``--out`` resout a l'interieur du hub ;
* ``--lang`` hors ``check_perimeter.TARGET_LANGS``, ou colonne ``text_<lang>``
  absente de tout CSV ;
* le controle de perimetre ``check_perimeter`` en echec (violation ou
  PERIMETER.md illisible) ;
* un gabarit contributeur absent (un depot genere sans instructions
  contributeur n'est pas le depot de la fille 7).

Par defaut (sans ``--out``) l'organe tourne en **dry-run** : il calcule le
rapport complet sans rien ecrire.

Usage
-----
::

    # Dry-run : rapport de couverture et de cout, aucun ecrit
    python scripts/translation/generate_localized_repo.py --lang en

    # Ecriture reelle, hors du hub
    python scripts/translation/generate_localized_repo.py --lang en --out D:/tmp/CoursIA-en

    # Rapport JSON sur stdout, ou dans un fichier (hors du hub)
    python scripts/translation/generate_localized_repo.py --lang en --json
    python scripts/translation/generate_localized_repo.py --lang en --report rapport.json

Motifs de saut d'un notebook (``skipped``) : ``lang_out_of_perimeter`` (le CSV
ne declare pas la langue), ``source_missing`` (chemin du CSV absent du disque),
``missing_translation`` (au moins une cellule markdown sans traduction),
``orphan_rows`` (le CSV porte des ``cell_id`` absents du notebook : T4 refuse
le rendu), ``source_is_twin`` (le CSV reference un jumeau ``X_<lang>.ipynb``, qui n'est
jamais une source), ``render_error`` (notebook illisible).
"""
from __future__ import annotations

import argparse
import csv
import json
import shutil
import sys
import time
from collections import Counter
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Dict, List, Optional

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import check_perimeter  # noqa: E402
import render_notebook  # noqa: E402

NOTEBOOKS_DIRNAME = "MyIA.AI.Notebooks"
# Entrees du hub copiees telles quelles dans le depot de langue (plan §3).
COPIED_TOP_LEVEL = ("MyIA.AI.Notebooks", "docker-configurations",
                    "LICENSE", "THIRD_PARTY_NOTICES.md")
# Jamais copies, ou jamais rendus.
EXCLUDED_DIR_NAMES = {".claude", "bin", "obj", "__pycache__"}
# Gabarits contributeur emis a la racine du depot de langue (fille 7, #29530).
# Ils vivent dans le hub, pas dans l'arbre copie : ils sont ecrits, pas copies.
TEMPLATES_DIR = HERE / "templates" / "child-repo"
EMITTED_TEMPLATES = ("CONTRIBUTING.md", "AGENTS.md")

SKIP_LANG_OUT = "lang_out_of_perimeter"
SKIP_SOURCE_MISSING = "source_missing"
SKIP_MISSING_TRANSLATION = "missing_translation"
SKIP_ORPHAN_ROWS = "orphan_rows"
SKIP_RENDER_ERROR = "render_error"
SKIP_SOURCE_IS_TWIN = "source_is_twin"


@dataclass
class NotebookEntry:
    """Sort d'un notebook du perimetre."""

    notebook: str  # chemin POSIX relatif au hub (colonne ``notebook`` du CSV)
    status: str  # rendered | skipped
    reason: str = ""  # motif quand status == skipped
    md_cells: int = 0
    translated_cells: int = 0
    missing_translation_cells: int = 0
    out: str = ""  # chemin POSIX relatif a la cible, quand rendu


@dataclass
class SeriesReport:
    """Couverture d'un CSV (= une serie)."""

    csv: str  # chemin POSIX relatif au hub
    lang_in_perimeter: bool
    notebooks_referenced: int = 0
    notebooks_in_perimeter: int = 0  # references par le CSV ET presents sur disque
    rendered: int = 0
    skipped: int = 0
    skipped_by_reason: Dict[str, int] = field(default_factory=dict)
    missing_translation_cells: int = 0
    entries: List[NotebookEntry] = field(default_factory=list)


@dataclass
class Report:
    """Rapport machine d'une generation."""

    tool: str
    lang: str
    mode: str  # dry-run | write
    repo_root: str
    out: Optional[str]
    perimeter_verdict: str
    csv_count: int
    copied_candidates: int  # fichiers qui seraient copies (ou ont ete copies)
    copied_files: int  # fichiers effectivement copies (0 en dry-run)
    templates: List[str]  # gabarits contributeur emis a la racine (noms)
    templates_missing: List[str]  # gabarits absents (annonces en dry-run, refus en ecriture)
    templates_overwritten: int  # gabarits qui ont remplace un fichier deja present
    rendering_executions: int  # appels a render_notebook.render
    elapsed_seconds: float
    totals: Dict[str, int]
    series: List[SeriesReport]


class Refusal(Exception):
    """Condition qui interdit la generation ; rien n'a ete ecrit."""


# --------------------------------------------------------------------------
# Gardes
# --------------------------------------------------------------------------


def find_repo_root(start: Path) -> Path:
    """Remonte jusqu'au dossier qui porte ``MyIA.AI.Notebooks`` ; sinon ``start``."""
    start = start.resolve()
    for candidate in [start, *start.parents]:
        if (candidate / NOTEBOOKS_DIRNAME).is_dir():
            return candidate
    return start


def _is_inside(path: Path, root: Path) -> bool:
    try:
        path.resolve().relative_to(root.resolve())
        return True
    except ValueError:
        return False


def check_language(lang: str, csv_paths: List[Path]) -> None:
    """Refuse une langue inconnue ou absente de tout CSV."""
    if lang not in check_perimeter.TARGET_LANGS:
        raise Refusal(
            f"langue {lang!r} inconnue : langues cibles possibles "
            f"{check_perimeter.TARGET_LANGS} (source unique check_perimeter.py)."
        )
    column = f"text_{lang}"
    for csv_path in csv_paths:
        try:
            with csv_path.open(encoding="utf-8", newline="") as fh:
                if column in (csv.DictReader(fh).fieldnames or []):
                    return
        except (OSError, UnicodeDecodeError):
            continue
    raise Refusal(
        f"colonne {column!r} absente de tout CSV : la langue {lang!r} n'a pas "
        f"de colonne de traduction dans le schema des {len(csv_paths)} CSV."
    )


def run_perimeter_gate(translations_root: Path) -> str:
    """Applique ``check_perimeter`` (fonctions importees, pas de sous-processus).

    Leve :class:`Refusal` sur violation ou perimetre illisible.
    """
    perimeter_path = translations_root / "PERIMETER.md"
    if not perimeter_path.exists():
        raise Refusal(f"PERIMETER.md introuvable : {perimeter_path}")
    try:
        perimeter = check_perimeter.parse_perimeter(perimeter_path)
    except ValueError as exc:
        raise Refusal(f"PERIMETER.md malformé : {exc}") from exc
    csv_paths = sorted(translations_root.rglob("*.csv"))
    anomalies, _ = check_perimeter.compute_anomalies(
        csv_paths, perimeter, translations_root=translations_root
    )
    violations = [a for a in anomalies if a.verdict == "PERIMETER_VIOLATION"]
    if violations:
        sample = "; ".join(f"{a.csv} lang={a.detail.get('lang')}" for a in violations[:5])
        raise Refusal(
            f"controle de perimetre en echec : {len(violations)} PERIMETER_VIOLATION "
            f"({sample}). Rien n'est generer tant que le perimetre n'est pas satisfait."
        )
    return "OK"


# --------------------------------------------------------------------------
# Enumeration
# --------------------------------------------------------------------------


def _csv_notebooks(csv_path: Path) -> List[str]:
    """Notebooks references par un CSV (ordre d'apparition, deduplique)."""
    seen: List[str] = []
    done = set()
    with csv_path.open(encoding="utf-8", newline="") as fh:
        for row in csv.DictReader(fh):
            nb = (row.get("notebook") or "").strip()
            if nb and nb not in done:
                done.add(nb)
                seen.append(nb)
    return seen


def _is_twin(nb_name: str, lang: str) -> bool:
    return nb_name.endswith(f"_{lang}.ipynb")


def _twin_out_path(source: Path, lang: str) -> Path:
    return source.with_name(f"{source.stem}_{lang}{source.suffix}")


def iter_copied_files(repo_root: Path) -> List[Path]:
    """Fichiers du hub copies tels quels (hors notebooks, hors dossiers exclus)."""
    out: List[Path] = []
    for entry in COPIED_TOP_LEVEL:
        path = repo_root / entry
        if path.is_file():
            out.append(path)
        elif path.is_dir():
            for candidate in sorted(path.rglob("*")):
                if not candidate.is_file() or candidate.suffix == ".ipynb":
                    continue
                if EXCLUDED_DIR_NAMES & set(candidate.relative_to(repo_root).parts):
                    continue
                out.append(candidate)
    return out


def iter_template_files(strict: bool = True) -> List[Path]:
    """Gabarits contributeur du hub (fille 7) ; :class:`Refusal` si l'un manque.

    Un depot de langue sans instructions contributeur ne dit pas a son lecteur
    ou va une correction -- la fille 7 est une partie du depot, pas un
    supplement. Un gabarit absent fait donc refuser la generation plutot que
    produire un arbre incomplet en silence.

    ``strict=False`` (dry-run) : les gabarits presents sont rendus, les absents
    sont annonces dans le rapport. Un dry-run n'ecrit rien, donc le refus n'a
    pas d'objet et priverait le diagnostic sur un hub qui pose ses gabarits.
    """
    present = [TEMPLATES_DIR / name for name in EMITTED_TEMPLATES
               if (TEMPLATES_DIR / name).is_file()]
    if strict and len(present) != len(EMITTED_TEMPLATES):
        missing = [name for name in EMITTED_TEMPLATES if not (TEMPLATES_DIR / name).is_file()]
        raise Refusal(
            f"gabarit contributeur absent : {', '.join(missing)} dans {TEMPLATES_DIR}. "
            f"Un depot de langue porte les instructions de contribution (fille 7, #29530)."
        )
    return present


def _template_bytes(src: Path) -> bytes:
    """Contenu d'un gabarit, en LF quelle que soit la fin de ligne du checkout.

    Un checkout Windows (``core.autocrlf``) livre du CRLF, un checkout Linux du
    LF : sans normalisation, deux generations du meme hub emettraient deux
    fichiers differents. Le gabarit est du texte, la normalisation est sans
    perte.
    """
    return src.read_bytes().replace(b"\r\n", b"\n").replace(b"\r", b"\n")


# --------------------------------------------------------------------------
# Generation
# --------------------------------------------------------------------------


def generate(
    repo_root: Path,
    lang: str,
    *,
    out: Optional[Path] = None,
    translations_root: Optional[Path] = None,
) -> Report:
    """Construit (ou simule) l'arbre du depot de langue et renvoie le rapport.

    ``out=None`` : dry-run, rien n'est ecrit. Sinon ``out`` doit etre hors du
    hub (verifie par l'appelant via :func:`refuse_targets_inside_repo`).
    """
    t0 = time.perf_counter()
    repo_root = repo_root.resolve()
    translations_root = (translations_root or repo_root / "translations").resolve()
    csv_paths = sorted(translations_root.rglob("*.csv"))
    perimeter = check_perimeter.parse_perimeter(translations_root / "PERIMETER.md")
    mode = "dry-run" if out is None else "write"
    if out is not None:
        out = Path(out).resolve()

    series: List[SeriesReport] = []
    executions = 0
    # Precondition verifiee AVANT le premier ecrit : un gabarit absent refuse la
    # generation sans laisser un arbre a moitie rendu. Un dry-run n'ecrit rien :
    # il annonce les gabarits manquants au lieu de refuser.
    templates = iter_template_files(strict=out is not None)
    templates_missing = [name for name in EMITTED_TEMPLATES
                         if name not in {p.name for p in templates}]
    for csv_path in csv_paths:
        rel_csv = csv_path.relative_to(repo_root).as_posix() \
            if _is_inside(csv_path, repo_root) else csv_path.as_posix()
        declared = set()
        for key in (rel_csv, f"translations/{rel_csv}"):
            if key in perimeter:
                declared = perimeter[key]
                break
        rep = SeriesReport(csv=rel_csv, lang_in_perimeter=lang in declared)
        for nb_rel in _csv_notebooks(csv_path):
            rep.notebooks_referenced += 1
            source = (repo_root / nb_rel).resolve()
            if not source.exists():
                rep.entries.append(NotebookEntry(nb_rel, "skipped", SKIP_SOURCE_MISSING))
                continue
            rep.notebooks_in_perimeter += 1
            if not rep.lang_in_perimeter:
                rep.entries.append(NotebookEntry(nb_rel, "skipped", SKIP_LANG_OUT))
                continue
            if _is_twin(source.name, lang):
                rep.entries.append(NotebookEntry(nb_rel, "skipped", SKIP_SOURCE_IS_TWIN))
                continue
            target = _twin_out_path(source, lang)
            try:
                _, text_map = render_notebook.read_csv_for_lang(
                    csv_path, [nb_rel, source.name], lang
                )
                nb = json.loads(source.read_text(encoding="utf-8"))
            except (OSError, ValueError, json.JSONDecodeError) as exc:
                rep.entries.append(
                    NotebookEntry(nb_rel, "skipped", SKIP_RENDER_ERROR, reason=str(exc)[:200])
                )
                continue
            md_ids = [c.get("id", "") for c in nb.get("cells", [])
                      if c.get("cell_type") == "markdown"]
            missing = sum(1 for cid in md_ids if not text_map.get(cid, "").strip())
            entry = NotebookEntry(
                notebook=nb_rel, status="skipped",
                md_cells=len(md_ids), translated_cells=len(md_ids) - missing,
                missing_translation_cells=missing,
            )
            if missing:
                entry.reason = SKIP_MISSING_TRANSLATION
                rep.missing_translation_cells += missing
                rep.entries.append(entry)
                continue
            out_nb = (out / source.relative_to(repo_root)).with_name(target.name) if out else target
            try:
                executions += 1
                render_notebook.render(
                    source, csv_path, lang, out_nb,
                    dry_run=(out is None), min_coverage=1.0,
                )
            except (FileNotFoundError, ValueError) as exc:
                msg = str(exc)
                entry.reason = SKIP_ORPHAN_ROWS if msg.startswith("orphelin") else SKIP_RENDER_ERROR
                if entry.reason == SKIP_RENDER_ERROR:
                    entry.reason = f"{SKIP_RENDER_ERROR}: {msg[:200]}"
                rep.entries.append(entry)
                continue
            entry.status = "rendered"
            entry.out = out_nb.relative_to(out).as_posix() if out else out_nb.name
            rep.entries.append(entry)
        rep.rendered = sum(1 for e in rep.entries if e.status == "rendered")
        rep.skipped = sum(1 for e in rep.entries if e.status == "skipped")
        rep.skipped_by_reason = dict(Counter(e.reason for e in rep.entries if e.reason))
        series.append(rep)

    copied = iter_copied_files(repo_root)
    copied_files = 0
    if out is not None:
        for src in copied:
            dst = out / src.relative_to(repo_root)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
            copied_files += 1

    # Gabarits contributeur (fille 7) : ecrits a la racine, hors du repertoire
    # copie. En dry-run ils sont seulement annonces.
    templates_overwritten = 0
    if out is not None:
        for src in templates:
            dst = out / src.name
            if dst.exists():
                templates_overwritten += 1
            dst.write_bytes(_template_bytes(src))

    totals = {
        "csv": len(series),
        "notebooks_referenced": sum(s.notebooks_referenced for s in series),
        "notebooks_in_perimeter": sum(s.notebooks_in_perimeter for s in series),
        "rendered": sum(s.rendered for s in series),
        "skipped": sum(s.skipped for s in series),
        "skipped_by_reason": dict(Counter(
            e.reason for s in series for e in s.entries if e.reason
        )),
        "missing_translation_cells": sum(s.missing_translation_cells for s in series),
        "series_with_lang_in_perimeter": sum(1 for s in series if s.lang_in_perimeter),
    }
    return Report(
        tool="generate_localized_repo.py", lang=lang, mode=mode,
        repo_root=str(repo_root), out=str(out) if out else None,
        perimeter_verdict="OK", csv_count=len(csv_paths),
        copied_candidates=len(copied), copied_files=copied_files,
        templates=[src.name for src in templates],
        templates_missing=templates_missing,
        templates_overwritten=templates_overwritten,
        rendering_executions=executions, elapsed_seconds=round(time.perf_counter() - t0, 3),
        totals=totals, series=series,
    )


def format_summary(report: Report) -> str:
    """Resume humain court, sur stdout."""
    t = report.totals
    lines = [
        f"[generate_localized_repo] lang={report.lang} mode={report.mode}",
        f"  series (CSV)                 : {t['csv']}",
        f"  series avec la langue        : {t['series_with_lang_in_perimeter']}",
        f"  notebooks references         : {t['notebooks_referenced']}",
        f"  notebooks dans le perimetre  : {t['notebooks_in_perimeter']}",
        f"  rendus                       : {t['rendered']}",
        f"  sautes                       : {t['skipped']} {t['skipped_by_reason']}",
        f"  cellules sans traduction     : {t['missing_translation_cells']}",
        f"  fichiers copies              : {report.copied_candidates} candidats, "
        f"{report.copied_files} copies",
        f"  gabarits contributeur        : {len(report.templates)} "
        f"({', '.join(report.templates) or 'aucun'})",
        f"  executions de rendu          : {report.rendering_executions}",
        f"  temps ecoule (s)             : {report.elapsed_seconds}",
    ]
    if report.templates_missing:
        lines.append("  gabarits absents (non emis)  : "
                     + ", ".join(report.templates_missing))
    if report.mode == "write" and report.templates_overwritten:
        lines.append(f"  gabarits ecrases             : {report.templates_overwritten} "
                     f"fichier(s) preexistant(s) remplace(s)")
    if report.mode == "dry-run":
        lines.append("  dry-run : rien n'a ete ecrit.")
    return "\n".join(lines)


def main(argv: Optional[List[str]] = None) -> int:
    p = argparse.ArgumentParser(
        description="Arbre d'un depot de langue hors du hub (Epic #29530, fille 2)."
    )
    p.add_argument("--lang", required=True, help="Langue cible (colonne text_<lang> des CSV)")
    p.add_argument("--out", type=Path, default=None,
                   help="Dossier cible, HORS du hub. Absent : dry-run, rien n'est ecrit.")
    p.add_argument("--repo-root", type=Path, default=None,
                   help="Racine du hub (defaut : dossier porte par le script)")
    p.add_argument("--translations-root", type=Path, default=None,
                   help="Dossier des CSV (defaut : <repo-root>/translations)")
    p.add_argument("--report", type=Path, default=None, metavar="FICHIER",
                   help="Ecrire le rapport JSON dans ce fichier (hors du hub).")
    p.add_argument("--json", action="store_true", help="Rapport JSON sur stdout")
    args = p.parse_args(argv)

    repo_root = find_repo_root(args.repo_root or HERE)
    translations_root = (args.translations_root or repo_root / "translations").resolve()
    out = args.out.resolve() if args.out is not None else None
    report_path = args.report.resolve() if args.report is not None else None

    try:
        for label, target in (("--out", out), ("--report", report_path)):
            if target is not None and (_is_inside(target, repo_root)
                                      or (target.is_dir() and _is_inside(repo_root, target))):
                raise Refusal(
                    f"{label} resout a l'interieur du hub ou le contient ({repo_root}) : "
                    f"{target}. Un depot de langue se construit hors du hub ; rien n'a ete ecrit."
                )
        if not translations_root.is_dir():
            raise Refusal(f"dossier des CSV introuvable : {translations_root}")
        csv_paths = sorted(translations_root.rglob("*.csv"))
        check_language(args.lang, csv_paths)
        verdict = run_perimeter_gate(translations_root)
    except Refusal as exc:
        print(f"REFUS : {exc}", file=sys.stderr)
        return 2

    try:
        report = generate(repo_root, args.lang, out=out, translations_root=translations_root)
    except Refusal as exc:
        print(f"REFUS : {exc}", file=sys.stderr)
        return 2
    report.perimeter_verdict = verdict
    payload = asdict(report)
    if report_path is not None:
        report_path.parent.mkdir(parents=True, exist_ok=True)
        report_path.write_text(
            json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8"
        )
    if args.json:
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    else:
        print(format_summary(report))
    return 0

if __name__ == "__main__":
    sys.exit(main())
