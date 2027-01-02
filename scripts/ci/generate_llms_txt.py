#!/usr/bin/env python3
"""Generate ``llms.txt`` at the root of the Quarto site (issue #35875).

What it is: a short entry point for an assistant that only knows the
published site address (``https://jsboige.github.io/CoursIA/llms.txt``). It
says what the repository is, carries the "amorce" a visitor can paste into
their assistant, and links to the parcourse guide, the equipment constraints
and the course catalogue.

Every piece of content is read from the repository sources at generation
time -- nothing is typed into the output by hand:

- what the repository is: the paragraph under ``## Ce que ce dépôt est`` in
  ``AGENTS.md``;
- the amorce: the blockquote of the ``## Commencer par un objectif`` section
  of ``PARCOURS.md`` (and the sentence introducing it);
- the links: ``site-url`` and ``repo-url`` come from ``_quarto.yml``. Each
  target is checked before anything is written: its source file exists, a
  rendered page (``.html`` target) is listed in the ``project.render`` list,
  a raw resource is not (or the site would serve the rendered page instead),
  and a GitHub anchor names a heading that exists in the source.

No number is copied (issue #35875, criterion 2: no totals, no counts, no
dates). The generated text is checked for digits and the script refuses to
write a file that carries one.

Wiring: called by ``.github/workflows/quarto-pages-deploy.yml`` in the
``build`` job (push to main), after the Quarto render and in every render
mode, and in the ``validate-pr`` job (before the render list is scoped, so
the link checks see the full list). It writes ``_site/llms.txt``. The
workflow's path filters list this script and the sources that feed it
(``AGENTS.md``, ``PARCOURS.md``, ``docs/**``, ``COURSE_CATALOG.generated.md``)
so that editing a source re-runs the build that regenerates the file.

Usage:
    python scripts/ci/generate_llms_txt.py                # writes _site/llms.txt
    python scripts/ci/generate_llms_txt.py --check        # exit 1 if missing or stale
    python scripts/ci/generate_llms_txt.py --check-urls   # HTTP 200 for every link
"""
from __future__ import annotations

import argparse
import fnmatch
import re
import sys
import urllib.error
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]

# The repository description is the paragraph of one section of AGENTS.md.
ABOUT_SOURCE = "AGENTS.md"
ABOUT_SECTION = "Ce que ce dépôt est"
# The "amorce" lives in one section of PARCOURS.md: its blockquote carries
# the text a visitor copies into their assistant.
AMORCE_SOURCE = "PARCOURS.md"
AMORCE_SECTION = "Commencer par un objectif"

# Published links, in the order the issue lists them. Each entry names the
# SOURCE it comes from and how the site serves it:
#   - "github-anchor": the source on GitHub, anchored at a section heading;
#   - "raw": the source is a project resource copied as-is to the site root;
#   - "rendered": the source document is in project.render and the site
#     serves its .html output.
# Titles and notes are authored here and carry no digit (the digit guard
# below covers the whole generated file, these included).
LINKS = (
    {
        "title": "Amorce à copier",
        "note": "la section « Commencer par un objectif » de PARCOURS.md, sur GitHub ; "
                "le texte de l'amorce est reproduit ci-dessus",
        "source": AMORCE_SOURCE,
        "kind": "github-anchor",
        "anchor": AMORCE_SECTION,
    },
    {
        "title": "Parcours d'apprentissage (PARCOURS.md)",
        "note": "le guide des parcours narratifs et verticaux, et comment en choisir un",
        "source": AMORCE_SOURCE,
        "kind": "raw",
    },
    {
        "title": "Contraintes d'équipement (docs/parcours.qmd)",
        "note": "les profils d'équipement (local sobre, ML.NET + symbolique, GenAI complet) "
                "selon le matériel disponible",
        "source": "docs/parcours.qmd",
        "kind": "rendered",
    },
    {
        "title": "Catalogue des cours (COURSE_CATALOG.generated.md)",
        "note": "la liste vivante des carnets par série : ce qui existe, dans quelle série",
        "source": "COURSE_CATALOG.generated.md",
        "kind": "rendered",
    },
)

FOOTER = (
    "Fichier généré au rendu du site par scripts/ci/generate_llms_txt.py "
    "depuis les sources du dépôt ; ne pas modifier à la main."
)

URL_RE = re.compile(r"https?://[^\s)>\]]+")


class SourceError(RuntimeError):
    """A source is missing or does not let the link exist: nothing is written."""


def _read(path: Path) -> str:
    if not path.is_file():
        raise SourceError(f"source absente : {path}")
    return path.read_text(encoding="utf-8")


def _section_body(md_text: str, heading: str, where: str) -> list[str]:
    """Return the lines under ``## <heading>`` up to the next h1/h2 heading."""
    lines = md_text.splitlines()
    start = None
    for i, line in enumerate(lines):
        if line.strip() == f"## {heading}":
            start = i + 1
            break
    if start is None:
        raise SourceError(f"{where}: section « ## {heading} » introuvable")
    body: list[str] = []
    for line in lines[start:]:
        if re.match(r"^#{1,2}\s", line):
            break
        body.append(line)
    return body


def _first_paragraph(body: list[str], where: str) -> str:
    """Join the first paragraph of a Markdown body on one line."""
    para: list[str] = []
    for line in body:
        stripped = line.strip()
        if not stripped:
            if para:
                break
            continue
        para.append(stripped)
    if not para:
        raise SourceError(f"{where}: paragraphe vide")
    return " ".join(para)


def _amorce(body: list[str], where: str) -> tuple[str, str]:
    """Return (lead-in sentence, blockquote text joined on one line)."""
    lead = ""
    i = 0
    while i < len(body) and not body[i].lstrip().startswith(">"):
        if body[i].strip():
            lead = body[i].strip()
        i += 1
    quote: list[str] = []
    while i < len(body) and body[i].lstrip().startswith(">"):
        quote.append(body[i].lstrip()[1:].strip())
        i += 1
    if not quote:
        raise SourceError(f"{where}: pas de citation (amorce) sous « ## {AMORCE_SECTION} »")
    return lead, " ".join(part for part in quote if part)


def _config_value(yml_text: str, key: str) -> str:
    match = re.search(
        rf"^\s*{re.escape(key)}:\s*['\"]?([^'\"\s]+)['\"]?\s*$", yml_text, re.M)
    if not match:
        raise SourceError(f"_quarto.yml: clé {key} introuvable")
    return match.group(1).rstrip("/")


def _render_entries(yml_text: str) -> set[str]:
    """Return the entries of the ``project.render`` list of ``_quarto.yml``."""
    entries: set[str] = set()
    in_project = False
    for line in yml_text.splitlines():
        if line.startswith("project:"):
            in_project = True
            continue
        if in_project:
            if line and not line.startswith((" ", "\t", "#", "-")):
                break
            match = re.match(r'\s*-\s+"([^"]+)"\s*$', line)
            if match:
                entries.add(match.group(1))
    return entries


def _in_render_list(source: str, entries: set[str]) -> bool:
    for entry in entries:
        if entry == source:
            return True
        if any(ch in entry for ch in "*?[") and fnmatch.fnmatchcase(source, entry):
            return True
    return False


def _github_slug(heading: str) -> str:
    slug = heading.strip().lower()
    slug = re.sub(r"[^\w\s-]", "", slug)
    return re.sub(r"\s+", "-", slug)


def _resolve_link(spec: dict, repo_root: Path, site_url: str, repo_url: str,
                  render_entries: set[str]) -> str:
    source = spec["source"]
    if not (repo_root / source).is_file():
        raise SourceError(f"lien « {spec['title']} » : source absente du dépôt : {source}")
    kind = spec["kind"]
    if kind == "rendered":
        target = Path(source).with_suffix(".html").as_posix()
        if not _in_render_list(source, render_entries):
            raise SourceError(
                f"lien « {spec['title']} » : {source} n'est pas dans la liste de rendu "
                f"project.render de _quarto.yml -- le site ne servirait pas {target}")
        return f"{site_url}/{target}"
    if kind == "raw":
        if _in_render_list(source, render_entries):
            raise SourceError(
                f"lien « {spec['title']} » : {source} est dans la liste de rendu -- "
                f"le site servirait la page rendue, pas le fichier brut")
        return f"{site_url}/{source}"
    if kind == "github-anchor":
        text = _read(repo_root / source)
        heading = spec["anchor"]
        if not re.search(rf"^#+\s+{re.escape(heading)}\s*$", text, re.M):
            raise SourceError(
                f"lien « {spec['title']} » : titre « {heading} » introuvable dans {source}")
        return f"{repo_url}/blob/main/{source}#{_github_slug(heading)}"
    raise SourceError(f"type de lien inconnu : {kind}")


def _digit_lines(text: str) -> list[tuple[int, str]]:
    return [(i, line) for i, line in enumerate(text.splitlines(), 1)
            if re.search(r"\d", line)]


def build_llms_txt(repo_root: Path) -> str:
    """Return the llms.txt text built from the sources, or raise SourceError."""
    repo_root = Path(repo_root)
    yml_text = _read(repo_root / "_quarto.yml")
    site_url = _config_value(yml_text, "site-url")
    repo_url = _config_value(yml_text, "repo-url")
    render_entries = _render_entries(yml_text)

    about = _first_paragraph(
        _section_body(_read(repo_root / ABOUT_SOURCE), ABOUT_SECTION, ABOUT_SOURCE),
        ABOUT_SOURCE)
    lead, amorce = _amorce(
        _section_body(_read(repo_root / AMORCE_SOURCE), AMORCE_SECTION, AMORCE_SOURCE),
        AMORCE_SOURCE)

    lines: list[str] = ["# CoursIA", "", f"> {about}", "", "## Amorce", ""]
    if lead:
        lines += [lead, ""]
    lines += [f"> {amorce}", "", "## Liens", ""]
    for spec in LINKS:
        url = _resolve_link(spec, repo_root, site_url, repo_url, render_entries)
        lines.append(f"- [{spec['title']}]({url}): {spec['note']}")
    lines += ["", FOOTER, ""]
    text = "\n".join(lines)

    bad = _digit_lines(text)
    if bad:
        raise SourceError(
            "llms.txt ne doit recopier aucun nombre (critère 2 de #35875 : "
            "ni totaux, ni effectifs, ni dates) -- chiffre(s) trouvé(s) : "
            + " | ".join(f"ligne {n}: {line[:80]}" for n, line in bad))
    return text


def _write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")


def _http_status(url: str) -> int:
    request = urllib.request.Request(url, headers={"User-Agent": "coursia-llms-txt-check"})
    try:
        with urllib.request.urlopen(request, timeout=30) as response:
            return int(response.status)
    except urllib.error.HTTPError as exc:
        return int(exc.code)
    except Exception as exc:  # network failure: report, never conclude
        print(f"[llms-txt] {type(exc).__name__}: {exc}", file=sys.stderr)
        return 0


def check_urls(text: str) -> int:
    """Fetch every URL of the generated text; exit 1 if one is not HTTP 200."""
    urls: list[str] = []
    for url in URL_RE.findall(text):
        if url not in urls:
            urls.append(url)
    failures = 0
    for url in urls:
        status = _http_status(url)
        print(f"[llms-txt] {status} {url}")
        if status != 200:
            failures += 1
    if failures:
        print(f"[llms-txt] {failures} lien(s) ne répondent pas 200", file=sys.stderr)
        return 1
    print(f"[llms-txt] tous les liens répondent 200 ({len(urls)})")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--repo-root", type=Path, default=REPO_ROOT,
                        help="repository root (default: this checkout)")
    parser.add_argument("--out", type=Path, default=None,
                        help="output file (default: <repo-root>/_site/llms.txt)")
    parser.add_argument("--check", action="store_true",
                        help="exit 1 if the output file is missing or differs")
    parser.add_argument("--check-urls", action="store_true",
                        help="HTTP 200 for every URL of the generated text")
    args = parser.parse_args(argv)

    out = args.out if args.out is not None else args.repo_root / "_site" / "llms.txt"
    try:
        text = build_llms_txt(args.repo_root)
    except SourceError as exc:
        print(f"::error::llms.txt: {exc}", file=sys.stderr)
        return 1

    if args.check_urls:
        return check_urls(text)
    if args.check:
        if not out.is_file():
            print(f"::error::llms.txt absent : {out}", file=sys.stderr)
            return 1
        if out.read_text(encoding="utf-8") != text:
            print(f"::error::llms.txt périmé : {out} diffère de la sortie du générateur",
                  file=sys.stderr)
            return 1
        print(f"[llms-txt] {out} à jour")
        return 0

    _write(out, text)
    print(f"[llms-txt] écrit {out} ({len(text)} caractères, {len(text.splitlines())} lignes)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
