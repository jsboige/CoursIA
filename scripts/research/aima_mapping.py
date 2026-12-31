"""Cartographie du cursus CoursIA sur les tables des matieres d'AIMA (3e et 4e edition).

Grain #24997 (EPIC #24993). Trois livrables, tous reproductibles :

1. `toc`  : extrait les deux tables des matieres des PDF archives dans le gisement
   bibliographique et ecrit deux CSV dont chaque ligne est verifiable contre une page
   du PDF (colonne `pdf_page`).
2. `map`  : croise ces tables avec le parcours pilote (`docs/curriculum/aima-walk.md`)
   et sa cartographie de competences (`docs/curriculum/aima-walk-competences.md`) pour
   produire la correspondance section -> phase -> carnets -> competences, la liste des
   sections sans couverture, les ecarts entre editions, et le contenu qui depasse le
   livre.
3. `check`: controle la coherence interne des CSV produits (les lignes de TOC
   conservent leur marque de verification, et chaque ligne de couverture renvoie
   a une section presente dans la table) ; ne rouvre pas les PDF, dont la
   re-verification des ancres est le role de `toc` (garde anti-drift).

Regles appliquees :
- les PDF ne sont jamais copies dans le depot ; seule l'ancre (numero de page) sort ;
- les competences viennent de la source unique `aima-walk-competences.md` (regle de
  projection exacte : le tableau est lu, pas recalcule) ;
- rien n'est invente : une correspondance impossible est declaree, pas comblee.

Usage :
  python scripts/research/aima_mapping.py toc  --out-dir docs/curriculum/aima-mapping
  python scripts/research/aima_mapping.py map  --out-dir docs/curriculum/aima-mapping
  python scripts/research/aima_mapping.py check --out-dir docs/curriculum/aima-mapping
"""

from __future__ import annotations

import argparse
import csv
import difflib
import importlib.util
import json
import os
import re
import shutil
import sys
import tempfile
from pathlib import Path


def _charger_analyse():
    """Charge le module d'analyse voisin, quel que soit le mode d'appel.

    Import direct quand le fichier est execute comme script ou importe comme
    paquet ; chargement par chemin quand runpy execute l'organe sans son
    dossier sur sys.path (les suites de l'organe procedent ainsi).
    """
    if __package__:
        from . import aima_mapping_analyse as module
        return module
    try:
        import aima_mapping_analyse as module
        return module
    except ImportError:
        chemin = Path(__file__).resolve().with_name("aima_mapping_analyse.py")
        spec = importlib.util.spec_from_file_location("aima_mapping_analyse", chemin)
        module = importlib.util.module_from_spec(spec)
        sys.modules["aima_mapping_analyse"] = module
        spec.loader.exec_module(module)
        return module


analyse = _charger_analyse()

# La surface observable de l'organe ne change pas : les noms extraits restent
# exposes ici, et pointent sur les objets du module pur.
RE_CHAPTER = analyse.RE_CHAPTER
RE_PART = analyse.RE_PART
RE_APPENDIX_SECTION = analyse.RE_APPENDIX_SECTION
RE_APPENDIX = analyse.RE_APPENDIX
RE_FRONT = analyse.RE_FRONT
RE_BACKMATTER = analyse.RE_BACKMATTER
RE_INDEX_ENTRY = analyse.RE_INDEX_ENTRY
RE_LINK = analyse.RE_LINK
FRONT_MATTER = analyse.FRONT_MATTER
STOPWORDS = analyse.STOPWORDS
BEYOND_MARKERS = analyse.BEYOND_MARKERS
JONCTION_MARKERS = analyse.JONCTION_MARKERS
TOC_FIELDS = analyse.TOC_FIELDS
ABREVIATIONS = analyse.ABREVIATIONS
TITRES_GENERIQUES = analyse.TITRES_GENERIQUES
RENOMMAGES_DECLARES = analyse.RENOMMAGES_DECLARES
CORRESPONDANCE_CHAPITRES_DECLAREE = analyse.CORRESPONDANCE_CHAPITRES_DECLAREE
_norm = analyse._norm
_tokens = analyse._tokens
_title_on_page = analyse._title_on_page
Entry = analyse.Entry
_match_forms = analyse._match_forms
_rows_of = analyse._rows_of
Step = analyse.Step
Phase = analyse.Phase
_notebooks_in = analyse._notebooks_in
_hors_livre_in = analyse._hors_livre_in
_jonction_in = analyse._jonction_in
_extract_marker = analyse._extract_marker
_sentence_end = analyse._sentence_end
match_chapters = analyse.match_chapters
_chapter_of = analyse._chapter_of
_title_score = analyse._title_score
_appariement_flou_possible = analyse._appariement_flou_possible
match_sections = analyse.match_sections
build_coverage = analyse.build_coverage

REPO_ROOT = Path(__file__).resolve().parents[2]

PDF_3E = "2010 - Russell Norvig - Artificial Intelligence - A Modern Approach (3rd Edition).pdf"
PDF_4E = "2021 - Russell Norvig - Artificial Intelligence - A Modern Approach (4th Edition).pdf"

WALK_MD = "docs/curriculum/aima-walk.md"
COMPETENCES_MD = "docs/curriculum/aima-walk-competences.md"

RE_PHASE = re.compile(r"^###\s+(Phase\s+(\d+)|Épilogue)\b")
RE_AIMA_REF = re.compile(r"\(AIMA\s+ch\.\s*([^)]*)\)")
RE_STEP = re.compile(r"^(\d+)\.\s")
RE_COMP_ROW = re.compile(r"^\|\s*(\d+)\s*\(([^)]*)\)\s*\|")


# --------------------------------------------------------------------------- TOC

def _require_pymupdf() -> None:
    """Charge PyMuPDF uniquement pour les commandes qui lisent les PDF."""
    global pymupdf
    try:
        import pymupdf
    except ImportError as exc:  # dependance requise par `toc`, pas par `map` ou `check`
        sys.stderr.write(
            "pymupdf absent : installez-le avec `pip install pymupdf` pour la commande toc\n"
        )
        raise SystemExit(1) from exc


def extract_3e(pdf_path: Path) -> list[Entry]:
    _require_pymupdf()
    doc = pymupdf.open(pdf_path)
    try:
        return analyse.extract_3e_entries(doc.get_toc())
    finally:
        doc.close()


def _find_part_in_printed_toc(doc, entry) -> int:
    """Page PDF (1-based) de la table des matieres imprimee qui porte l'intitule
    de partie : le numero romain y est seul sur sa ligne, l'intitule juste
    dessous. C'est la seule occurrence du texte de l'intitule dans le livre.
    """
    needle = _norm(entry.title)
    roman = entry.number.strip().upper()
    for index in range(8, 40):
        if index >= doc.page_count:
            break
        text = doc[index].get_text()
        if "Contents" not in text:
            continue
        lines = [l.strip() for l in text.splitlines() if l.strip()]
        for pos, line in enumerate(lines):
            if line.upper() != roman:
                continue
            for follow in lines[pos + 1:]:
                if follow.upper() == roman:
                    break
                if _norm(follow) == needle:
                    return index + 1
                break
    return 0


def verify_3e(pdf_path: Path, entries: list[Entry]) -> None:
    _require_pymupdf()
    doc = pymupdf.open(pdf_path)
    try:
        for e in entries:
            if not e.pdf_page:
                e.notes.append("pas d'ancre")
                continue
            page = int(e.pdf_page)
            if not 1 <= page <= doc.page_count:
                e.notes.append("page PDF hors document")
                continue
            if e.kind == "part":
                # La 3e ne porte pas d'intitule de partie sur une page de garde :
                # l'intitule figure dans la table des matieres imprimee, ou le
                # numero romain est seul sur sa ligne. On y ancre donc la ligne,
                # et on conserve la page de depart de la partie (celle du
                # premier chapitre) comme information de parcours.
                toc_page = _find_part_in_printed_toc(doc, e)
                if toc_page:
                    e.pdf_page = str(toc_page)
                    e.verified = True
                    e.notes.append(
                        f"intitule verifie dans la table des matieres imprimee ; "
                        f"la partie commence a la page PDF {page}")
                else:
                    e.notes.append("intitule de partie non retrouve dans la table des "
                                   "matieres imprimee ; l'ancre est la premiere page "
                                   "de la partie (premier chapitre)")
                continue
            text = doc[page - 1].get_text()
            e.verified = _title_on_page(text, e.title, e.number)
            if not e.verified:
                spaced = re.sub(r"(?<=[A-Z])(?=[a-z])", " ", e.title)
                if spaced != e.title and _title_on_page(text, spaced, e.number):
                    e.title = spaced
                    e.verified = True
                    e.notes.append("espace insere (collage du signet PDF)")
            if not e.verified:
                e.notes.append("titre non retrouve sur la page de l'outline")
    finally:
        doc.close()


def parse_4e_toc(pdf_path: Path) -> list[Entry]:
    _require_pymupdf()
    doc = pymupdf.open(pdf_path)
    try:
        lines: list[str] = []
        for i in range(16, 27):
            for raw in doc[i].get_text().splitlines():
                line = raw.strip()
                if line:
                    lines.append(line)
        return analyse.parse_4e_toc_lines(lines)
    finally:
        doc.close()


def anchor_4e(pdf_path: Path, entries: list[Entry]) -> None:
    """Ancre chaque entree sur sa page PDF par un balayage sequentiel du corps.

    L'ordre de la table des matieres est l'ordre du livre : les entrees sont donc
    avancees dans l'ordre, page par page, ce qui rend l'ancre non ambigue. Un repli
    « souple » (titre present dans le texte sans ligne isolee) est note comme tel.
    """
    _require_pymupdf()
    doc = pymupdf.open(pdf_path)
    try:
        cursor = 0
        pending = list(entries)
        for i in range(26, doc.page_count):
            text = doc[i].get_text()
            lines = {_norm(l) for l in text.splitlines() if l.strip()}
            hay = _norm(text)
            progressed = True
            while progressed and cursor < len(pending):
                progressed = False
                entry = pending[cursor]
                if _match_forms(entry) & lines:
                    entry.pdf_page = str(i + 1)
                    entry.verified = True
                    cursor += 1
                    progressed = True
                    continue
                needle = _norm(entry.title)
                if len(_tokens(entry.title)) >= 2 and needle and needle in hay:
                    entry.pdf_page = str(i + 1)
                    entry.verified = True
                    entry.notes.append("ancre souple (titre non isole en ligne)")
                    cursor += 1
                    progressed = True
        for entry in pending[cursor:]:
            entry.notes.append("non ancre dans le corps")
    finally:
        doc.close()


def verify_4e(pdf_path: Path, entries: list[Entry]) -> None:
    _require_pymupdf()
    doc = pymupdf.open(pdf_path)
    try:
        for e in entries:
            if not e.pdf_page:
                e.notes.append("pas d'ancre")
                continue
            page = int(e.pdf_page)
            if not 1 <= page <= doc.page_count:
                e.notes.append("page PDF hors document")
                continue
            if _title_on_page(doc[page - 1].get_text(), e.title):
                e.verified = True
            else:
                e.verified = False
                e.notes.append("titre non retrouve sur la page ancree")
    finally:
        doc.close()


def _write_csv(path: Path, rows: list[dict], fields: list[str]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


# ----------------------------------------------------------------- sources du parcours


def parse_walk(path: Path) -> list[Phase]:
    """Lit le parcours pilote et en extrait phases, references AIMA et etapes."""
    phases: list[Phase] = []
    current: Phase | None = None
    lines = path.read_text(encoding="utf-8").splitlines()
    for i, line in enumerate(lines):
        m = RE_PHASE.match(line)
        if m:
            label = m.group(1).strip()
            number = m.group(2) or ""
            body = line.split("—", 1)[1].strip() if "—" in line else ""
            title = body
            ref = ""
            rm = RE_AIMA_REF.search(body)
            if rm:
                ref = rm.group(1).strip()
                title = (body[:rm.start()] + body[rm.end():]).strip(" —,")
            chapters = re.findall(r"\d+", ref)
            beyond = re.sub(r"\d+[\s\-–]?", "", ref).strip(" ,+")
            current = Phase(label=label, number=number, title=title, aima_ref=ref,
                            chapters=chapters, beyond=beyond)
            phases.append(current)
            continue
        if current is None:
            continue
        sm = RE_STEP.match(line)
        if sm:
            number = int(sm.group(1))
            body = [lines[i]]
            for follow in lines[i + 1:]:
                if RE_STEP.match(follow) or RE_PHASE.match(follow):
                    break
                body.append(follow)
            text = "\n".join(body)
            current.steps.append(Step(number=number, phase=current.label,
                                       notebooks=_notebooks_in(text), text=text,
                                       hors_livre=_hors_livre_in(text),
                                       jonction=_jonction_in(text)))
    return phases


def parse_competences(path: Path) -> dict[int, dict]:
    """Lit la table de cartographie des competences (source unique des codes)."""
    out: dict[int, dict] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        m = RE_COMP_ROW.match(line)
        if not m:
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 3:
            continue
        step = int(m.group(1))
        phase = m.group(2)
        codes = [c.strip() for c in cells[2].split(",") if c.strip()]
        out[step] = {"phase": phase, "notebooks": cells[1], "competences": codes}
    return out


# --------------------------------------------------------------------------- commandes

def cmd_toc(args) -> int:
    all_rows: list[dict] = []
    if args.edition in ("3e", "both"):
        entries = extract_3e(args.bib_dir / PDF_3E)
        verify_3e(args.bib_dir / PDF_3E, entries)
        rows = _rows_of("3e", entries)
        _write_csv(args.out_dir / "aima3e-toc.csv", rows, TOC_FIELDS)
        all_rows += rows
    if args.edition in ("4e", "both"):
        entries4 = parse_4e_toc(args.bib_dir / PDF_4E)
        anchor_4e(args.bib_dir / PDF_4E, entries4)
        verify_4e(args.bib_dir / PDF_4E, entries4)
        rows4 = _rows_of("4e", entries4)
        _write_csv(args.out_dir / "aima4e-toc.csv", rows4, TOC_FIELDS)
        all_rows += rows4
    total = len(all_rows)
    verified = sum(1 for r in all_rows if r["verified"] == "oui")
    print(f"toc : lignes={total} verifiees={verified} non_verifiees={total - verified}")
    return 0


def _read_toc(path: Path) -> list[dict]:
    with path.open(encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh))


def cmd_map(args) -> int:
    toc3 = _read_toc(args.out_dir / "aima3e-toc.csv")
    toc4 = _read_toc(args.out_dir / "aima4e-toc.csv")
    phases = parse_walk(REPO_ROOT / WALK_MD)
    comps = parse_competences(REPO_ROOT / COMPETENCES_MD)

    chapters_3e = {r["number"]: r["title"] for r in toc3 if r["kind"] == "chapter"}
    chapters_4e = {r["number"]: r["title"] for r in toc4 if r["kind"] == "chapter"}

    cite_to_phase_4e: dict[str, list[Phase]] = {}
    for phase in phases:
        for chapter in phase.chapters:
            cite_to_phase_4e.setdefault(chapter, []).append(phase)

    sections_3e = [r for r in toc3 if r["kind"] == "section"]
    sections_4e = [r for r in toc4 if r["kind"] == "section"]
    correspondance = match_sections(sections_3e, sections_4e)
    _write_csv(args.out_dir / "aima-editions-correspondance.csv", correspondance,
               ["titre_4e", "section_4e", "chapitre_4e", "titre_3e", "section_3e",
                "chapitre_3e", "similarite", "statut"])

    chapter_map = match_chapters(correspondance, toc3, toc4)

    couverture_3e = build_coverage("3e", toc3, phases, comps, chapter_map, cite_to_phase_4e)
    couverture_4e = build_coverage("4e", toc4, phases, comps, chapter_map, cite_to_phase_4e)
    _write_csv(args.out_dir / "aima-walk-sections.csv", couverture_3e + couverture_4e,
               ["edition", "niveau", "numero", "titre", "chapitre", "page_pdf",
                "phases", "carnets", "competences", "couvert"])

    chapitres = []
    for phase in phases:
        notebooks, competences = [], []
        hors_livre = []
        for step in phase.steps:
            notebooks.extend(step.notebooks)
            if step.hors_livre:
                hors_livre.append(f"etape {step.number} : {step.hors_livre}")
            info = comps.get(step.number)
            if info:
                competences.extend(info["competences"])
        for chapter in phase.chapters:
            appariement = chapter_map.get(chapter, {})
            jumeaux = appariement.get("chapitres_3e", [])
            twin = appariement.get("chapitre_3e", "")
            chapitres.append({
                "phase": phase.label,
                "titre_phase": phase.title,
                "chapitre_4e_cite": chapter,
                "titre_4e": chapters_4e.get(chapter, ""),
                "chapitre_3e_apparie": ", ".join(jumeaux),
                "titre_3e": "; ".join(chapters_3e.get(num, "") for num in jumeaux),
                "decalage": (str(int(twin) - int(chapter))
                             if len(jumeaux) == 1 and twin and chapter.isdigit()
                             and twin.isdigit() else ""),
                "sections_communes": str(appariement.get("sections_communes", 0)),
                "origine": appariement.get("origine", ""),
                "motif": appariement.get("motif", ""),
                "carnets": "; ".join(dict.fromkeys(notebooks)),
                "competences": "; ".join(dict.fromkeys(competences)),
                "hors_livre": " | ".join([phase.beyond] + hors_livre) if (phase.beyond or hors_livre) else "",
            })
    _write_csv(args.out_dir / "aima-walk-chapitres.csv", chapitres,
               ["phase", "titre_phase", "chapitre_4e_cite", "titre_4e", "chapitre_3e_apparie",
                "titre_3e", "decalage", "sections_communes", "origine", "motif",
                "carnets", "competences", "hors_livre"])

    # Ce qui depasse le livre, etape par etape : le parcours le marque lui-meme.
    hors_livre_rows = []
    for phase in phases:
        for step in phase.steps:
            if not step.hors_livre:
                continue
            hors_livre_rows.append({
                "phase": phase.label,
                "titre_phase": phase.title,
                "etape": str(step.number),
                "nature": "hors_livre",
                "marqueur": step.hors_livre,
                "carnets": "; ".join(dict.fromkeys(step.notebooks)),
            })
    # Ce que le parcours a relu dans ses termes modernes : rattache au livre,
    # mais reecrit par le depot.
    for phase in phases:
        for step in phase.steps:
            if not step.jonction:
                continue
            hors_livre_rows.append({
                "phase": phase.label,
                "titre_phase": phase.title,
                "etape": str(step.number),
                "nature": "jonction",
                "marqueur": step.jonction,
                "carnets": "; ".join(dict.fromkeys(step.notebooks)),
            })
    _write_csv(args.out_dir / "aima-hors-livre.csv", hors_livre_rows,
               ["phase", "titre_phase", "etape", "nature", "marqueur", "carnets"])

    resume = {
        "phases": len(phases),
        "etapes": sum(len(p.steps) for p in phases),
        "sections_3e": len(sections_3e),
        "sections_4e": len(sections_4e),
        # Les lignes de couverture portent des sections ET des chapitres :
        # un compteur nomme "sections" ne doit en compter que les sections.
        "sections_couvertes_4e": sum(
            1 for r in couverture_4e if r["couvert"] == "oui" and r["niveau"] == "section"),
        "sections_couvertes_3e": sum(
            1 for r in couverture_3e if r["couvert"] == "oui" and r["niveau"] == "section"),
        "chapitres_couverts_4e": sum(
            1 for r in couverture_4e if r["couvert"] == "oui" and r["niveau"] == "chapter"),
        "chapitres_couverts_3e": sum(
            1 for r in couverture_3e if r["couvert"] == "oui" and r["niveau"] == "chapter"),
        "chapitres_apparies": len(chapter_map),
        "sections_communes_entre_editions": sum(1 for r in correspondance if r["statut"] == "commun"),
        "sections_renommees": sum(1 for r in correspondance if r["statut"] == "renomme"),
        "sections_regroupees": sum(1 for r in correspondance if r["statut"] == "regroupe"),
        "sections_absentes_de_la_3e": sum(1 for r in correspondance if r["statut"] == "absent_de_la_3e"),
        # Un chapitre sans pendant est un chapitre dont la liste de pendants 3e est
        # VIDE : la presence dans la table ne suffit pas a dire qu'il a un jumeau.
        "chapitres_4e_sans_pendant_3e": sorted(
            (num for num in chapters_4e
             if not chapter_map.get(num, {}).get("chapitres_3e")
             and any(r["chapitre_4e"] == num for r in correspondance)),
            key=lambda n: int(n)),
        "chapitres_3e_sans_pendant_4e": sorted(
            (num for num in chapters_3e
             if not any(num in entry.get("chapitres_3e", []) for entry in chapter_map.values())),
            key=lambda n: int(n)),
    }
    (args.out_dir / "aima-mapping-resume.json").write_text(
        json.dumps(resume, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(resume, ensure_ascii=False))
    return 0


def cmd_check(args) -> int:
    """Controle la coherence interne des CSV produits (TOC vers couverture).

    Ne rouvre pas les PDF : la re-verification des ancres contre les pages est
    le role de `toc`.
    """
    rc = 0
    for name in ("aima3e-toc.csv", "aima4e-toc.csv"):
        path = args.out_dir / name
        if not path.exists():
            sys.stderr.write(f"absent : {path}\n")
            rc = 1
            continue
        rows = _read_toc(path)
        bad = [r for r in rows if r["verified"] != "oui"]
        print(f"{name}: {len(rows)} lignes, {len(rows) - len(bad)} verifiees, {len(bad)} non verifiees")
        for r in bad:
            print(f"   non verifiee : {r['kind']} {r['number']} {r['title'][:60]} (pdf {r['pdf_page']})")
        rc = 1 if bad else rc

    # Rejoue uniquement `map` avec les TOC épinglées : aucun PDF n'est rouvert.
    # Les fichiers produits restent dans un répertoire temporaire, jamais dans
    # le dossier des artefacts commités.
    map_artifacts = (
        "aima-walk-sections.csv",
        "aima-walk-chapitres.csv",
        "aima-hors-livre.csv",
        "aima-mapping-resume.json",
    )
    toc_paths = [args.out_dir / name for name in ("aima3e-toc.csv", "aima4e-toc.csv")]
    if all(path.is_file() for path in toc_paths):
        with tempfile.TemporaryDirectory(prefix="aima-mapping-check-") as temp:
            replay_dir = Path(temp)
            for path in toc_paths:
                shutil.copyfile(path, replay_dir / path.name)
            cmd_map(argparse.Namespace(out_dir=replay_dir))

            for name in map_artifacts:
                committed = args.out_dir / name
                replayed = replay_dir / name
                if not committed.is_file():
                    sys.stderr.write(f"artefact absent : {name}\n")
                    rc = 1
                    continue
                # Les CSV/JSON commités peuvent être en CRLF selon le checkout ;
                # les fins de ligne ne constituent pas un drift de contenu.
                contenu_commite = committed.read_bytes().replace(b"\r\n", b"\n")
                contenu_rejoue = replayed.read_bytes().replace(b"\r\n", b"\n")
                if contenu_commite == contenu_rejoue:
                    continue

                sys.stderr.write(f"drift détecté : {name}\n")
                committed_lines = committed.read_text(encoding="utf-8").splitlines(keepends=True)
                replayed_lines = replayed.read_text(encoding="utf-8").splitlines(keepends=True)
                diff = list(difflib.unified_diff(
                    committed_lines,
                    replayed_lines,
                    fromfile=f"commité/{name}",
                    tofile=f"map rejoué/{name}",
                ))
                extrait = diff[:40]
                sys.stderr.writelines(extrait)
                if len(diff) > len(extrait):
                    sys.stderr.write("... extrait tronqué ...\n")
                rc = 1
    else:
        for path in toc_paths:
            if not path.is_file():
                sys.stderr.write(f"source épinglée absente : {path.name}\n")
        rc = 1

    # coherence : chaque ligne de couverture renvoie a une section presente dans la TOC
    couverture = args.out_dir / "aima-walk-sections.csv"
    if couverture.exists():
        cov = _read_toc(couverture)
        for edition, toc_name in (("3e", "aima3e-toc.csv"), ("4e", "aima4e-toc.csv")):
            known = {(r["kind"], r["number"]) for r in _read_toc(args.out_dir / toc_name)}
            orphelines = [r for r in cov if r["edition"] == edition
                          and (r["niveau"], r["numero"]) not in known]
            print(f"couverture {edition} : {len(cov)} lignes au total, "
                  f"{len(orphelines)} sans section correspondante")
            rc = 1 if orphelines else rc
    return rc


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("commande", choices=["toc", "map", "check"])
    ap.add_argument("--edition", choices=["3e", "4e", "both"], default="both")
    ap.add_argument("--bib-dir", type=Path, default=None,
                    help="dossier des PDF AIMA (defaut : AIMA_BIB_DIR)")
    ap.add_argument("--out-dir", type=Path, default=Path("docs/curriculum/aima-mapping"))
    args = ap.parse_args(argv)
    if args.bib_dir is None:
        brut = os.environ.get("AIMA_BIB_DIR")
        if not brut:
            raise SystemExit(
                "AIMA_BIB_DIR n'est pas définie : indiquez le dossier des PDF AIMA, "
                "ou passer --bib-dir."
            )
        args.bib_dir = Path(brut)
    if args.commande == "toc":
        return cmd_toc(args)
    if args.commande == "map":
        return cmd_map(args)
    return cmd_check(args)


if __name__ == "__main__":
    raise SystemExit(main())
