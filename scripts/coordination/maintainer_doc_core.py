"""Fonctions pures de l'organe du Google Doc du mainteneur.

Deux moitiés sans effet de bord, partagées entre l'organe
(`maintainer_doc.py`, qui porte la configuration, l'état local, la couche
Drive et la garde) et ses tests :

- DOCX -> réponses : `docx_document` valide la partie `word/document.xml`,
  `harvest_answers` en extrait les fiches répondues, `diff_harvests` compare
  deux récoltes ;
- feuille Markdown -> HTML : `render_sheet_html` rend la page importable dans
  Google Docs (rendu vérifié à l'import : sommaire, liens de retour,
  identifiants de titre, une ligne « Ta réponse » surlignée par fiche).

Rien ici ne lit l'horloge, l'environnement, des arguments ou un fichier :
les octets et les textes entrent, des octets et des textes sortent.
"""
from __future__ import annotations

import html
import io
import re
import xml.etree.ElementTree as ET
import zipfile
from collections.abc import Iterable, Iterator, Mapping
from dataclasses import dataclass
from typing import Any

W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
DOCX_DOCUMENT_PART = "word/document.xml"
ANSWER_LINE_RE = re.compile(r"\s*Ta réponse\s*:\s*(.*)$")

MD_EXTENSIONS = ("extra", "sane_lists")
SHEET_ANSWER_RE = re.compile(r"<p><strong>Ta réponse</strong>\s*:\s*</p>")
SHEET_ANSWER_HTML = (
    '<p><strong>Ta réponse :</strong> '
    '<span style="background-color:#fff2a8">&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;</span></p>'
)
# L'en-tête ne promet que ce que la récolte lit : un commentaire Google Docs
# (`word/comments.xml`) n'est jamais récolté, l'en-tête ne l'invite donc pas.
SHEET_HEADER_MARKDOWN = (
    "Une fiche par question encore ouverte, posée par une lane du cluster CoursIA. "
    "**Pour répondre** : écrire sur la ligne surlignée « Ta réponse » de la fiche "
    "(une lettre, ou une phrase libre).\n\n"
    "**Ce qui se passe ensuite** : ai-01 relève les réponses à chaque cycle (toutes les deux heures), "
    "les relaie à la lane concernée, puis retire la fiche ; la réponse mot pour mot reste dans "
    "le journal des réponses enregistrées. Les nouvelles questions arrivent dans la dernière section (Z).\n\n"
    "**Qui écrit ici** : seul ai-01 régénère ce document. Les lanes posent leurs questions dans "
    "le registre ASK-USER du dashboard global ; ai-01 les reporte ici. Une seule liste, pas deux."
)


class OrganError(Exception):
    """Erreur de l'organe : un message pour l'opérateur, sans valeur sensible."""


# --- DOCX -> réponses ----------------------------------------------------


def docx_document(data: bytes) -> bytes:
    """Valide un DOCX (archive zip, partie `word/document.xml` bien formée) et la rend."""
    try:
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            if DOCX_DOCUMENT_PART not in set(archive.namelist()):
                raise OrganError(f"pas un DOCX ({DOCX_DOCUMENT_PART} absent)")
            part = archive.read(DOCX_DOCUMENT_PART)
    except zipfile.BadZipFile as exc:
        raise OrganError("pas un DOCX (archive zip attendue)") from exc
    try:
        ET.fromstring(part)
    except ET.ParseError as exc:
        raise OrganError(f"pas un DOCX ({DOCX_DOCUMENT_PART} XML mal formé)") from exc
    return part


def docx_paragraphs(document_xml: bytes) -> Iterator[tuple[str, str]]:
    """Rend (style, texte) pour chaque paragraphe d'un `word/document.xml`."""
    root = ET.fromstring(document_xml)
    for para in root.iter(W + "p"):
        style = para.find(f"{W}pPr/{W}pStyle")
        style_val = style.get(W + "val", "") if style is not None else ""
        text = "".join(t.text or "" for t in para.iter(W + "t"))
        yield style_val, text


def harvest_answers(document_xml: bytes) -> list[dict[str, str]]:
    """Réponses remplies d'un document : une entrée par fiche (question, réponse).

    Une réponse est rattachée au dernier titre de niveau 3 (la fiche) ; sa
    ligne commence par « Ta réponse : » et porte du texte. Les espaces
    insécables (la zone surlignée du Doc en produit) sont ramenés à des
    espaces, la réponse est détrimée ; rien d'autre n'est normalisé, pour que
    deux récoltes du même texte se comparent égales.
    """
    answers: list[dict[str, str]] = []
    question: str | None = None
    for style, text in docx_paragraphs(document_xml):
        if style.lower().startswith("heading3"):
            question = text.strip()
            continue
        match = ANSWER_LINE_RE.match(text)
        if match and question:
            answer = match.group(1).replace(" ", " ").strip()
            if answer:
                answers.append({"question": question, "answer": answer})
    return answers


def diff_harvests(
    previous: Iterable[Mapping[str, str]], current: Iterable[Mapping[str, str]]
) -> dict[str, Any]:
    """Compare deux récoltes, clées par question : nouvelles, modifiées, disparues.

    L'ordre de la récolte courante est conservé pour `new` et `modified`,
    celui de la récolte précédente pour `disappeared`.
    """
    prev = {row["question"]: row["answer"] for row in previous}
    cur = {row["question"]: row["answer"] for row in current}
    new = [{"question": q, "answer": a} for q, a in cur.items() if q not in prev]
    modified = [
        {"question": q, "previous": prev[q], "answer": a}
        for q, a in cur.items()
        if q in prev and prev[q] != a
    ]
    disappeared = [
        {"question": q, "answer": a} for q, a in prev.items() if q not in cur
    ]
    return {
        "counts": {
            "previous": len(prev),
            "current": len(cur),
            "new": len(new),
            "modified": len(modified),
            "disappeared": len(disappeared),
        },
        "new": new,
        "modified": modified,
        "disappeared": disappeared,
    }


# --- feuille Markdown -> HTML --------------------------------------------


@dataclass
class _Fiche:
    title: str
    body: list[str]


@dataclass
class _Section:
    title: str
    intro: list[str]
    questions: list[_Fiche]


def _md(text: str) -> str:
    import markdown  # import tardif : la récolte et l'export n'en ont pas besoin

    return markdown.markdown(text, extensions=list(MD_EXTENSIONS))


def _inline(text: str) -> str:
    # Un titre tel que « 1. foo » se rendrait sinon en liste ordonnée, pas en titre.
    text = re.sub(r"^(\d+)\. ", r"\1\\. ", text)
    out = _md(text).strip()
    if out.startswith("<p>") and out.endswith("</p>"):
        out = out[3:-4]
    return out


def parse_sheet(lines: list[str]) -> list[_Section]:
    """Sections (`## `) et fiches (`### `) de la feuille.

    Ce qui précède la première section est ignoré.
    """
    sections: list[_Section] = []
    section: _Section | None = None
    fiche: _Fiche | None = None
    for line in lines:
        if line.startswith("## "):
            section = _Section(line[3:].strip(), [], [])
            sections.append(section)
            fiche = None
        elif line.startswith("### ") and section is not None:
            fiche = _Fiche(line[4:].strip(), [])
            section.questions.append(fiche)
        elif fiche is not None:
            fiche.body.append(line)
        elif section is not None:
            section.intro.append(line)
    return sections


def _strip_rule(body: list[str]) -> list[str]:
    while body and body[-1].strip() in ("", "---"):
        body.pop()
    return body


def render_sheet_html(sheet_markdown: str, stamp: str = "") -> tuple[str, dict[str, int]]:
    """Feuille Markdown -> page HTML importable dans Google Docs ; rend (page, comptes).

    Reprend le rendu vérifié à l'import : sommaire en tête, liste par section,
    liens de retour depuis chaque fiche, identifiants de titre (liens internes
    après import), et une ligne « Ta réponse » surlignée par fiche -- ajoutée
    quand le corps de la fiche n'en porte pas.
    """
    sections = parse_sheet(sheet_markdown.splitlines())
    total = sum(len(section.questions) for section in sections)
    parts = ["<html><head><meta charset='utf-8'></head><body>"]
    parts.append('<h1 id="haut">CoursIA — Questions au mainteneur (registre vivant)</h1>')
    parts.append(_md(SHEET_HEADER_MARKDOWN))
    parts.append(f"<p><em>{html.escape(stamp)} — {total} questions ouvertes.</em></p>")
    parts.append('<h2 id="sommaire">Sommaire</h2><ul>')
    for index, section in enumerate(sections, 1):
        count = len(section.questions)
        plural = "s" if count > 1 else ""
        parts.append(
            f'<li><a href="#s-{index:02d}">{_inline(section.title)}</a>'
            f" — {count} question{plural}</li>"
        )
    parts.append("</ul>")
    number = 0
    for index, section in enumerate(sections, 1):
        sid = f"s-{index:02d}"
        parts.append(f'<h2 id="{sid}">{_inline(section.title)}</h2>')
        intro = "\n".join(_strip_rule(list(section.intro))).strip()
        if intro:
            parts.append(_md(intro))
        if section.questions:
            parts.append("<p><strong>Dans cette section :</strong></p><ol>")
            base = number
            for offset in range(len(section.questions)):
                parts.append(
                    f'<li><a href="#q-{base + offset + 1:03d}">'
                    f"{_inline(section.questions[offset].title)}</a></li>"
                )
            parts.append("</ol>")
        parts.append('<p>↑ <a href="#sommaire">Retour au sommaire</a></p>')
        for fiche in section.questions:
            number += 1
            parts.append(f'<h3 id="q-{number:03d}">{_inline(fiche.title)}</h3>')
            body_html, n_answers = SHEET_ANSWER_RE.subn(
                SHEET_ANSWER_HTML, _md("\n".join(_strip_rule(list(fiche.body))))
            )
            if n_answers == 0:
                body_html += SHEET_ANSWER_HTML
            parts.append(body_html)
            parts.append(
                f'<p>↑ <a href="#{sid}">{_inline(section.title)}</a>'
                ' · ↑ <a href="#sommaire">Sommaire</a></p><hr/>'
            )
    parts.append("</body></html>")
    return "\n".join(parts), {"sections": len(sections), "questions": number}


def check_sheet_publishable(counts: Mapping[str, int]) -> None:
    """Refuse une feuille à 0 section ou 0 question ; ne rend rien sinon.

    `publish` remplace le Doc entier : une feuille mal lue (mauvais encodage,
    titres `## ` non reconnus) y laisserait un registre vide. Le refus précède
    tout appel à l'outil Drive, `--dry-run` et `--force` compris.
    """
    sections, questions = int(counts["sections"]), int(counts["questions"])
    if sections == 0 or questions == 0:
        raise OrganError(
            f"feuille non publiable ({sections} section(s), {questions} question(s)) : "
            "publier remplacerait le Doc par un registre vide -- vérifier la feuille "
            "et ses titres `## ` / `### `"
        )
