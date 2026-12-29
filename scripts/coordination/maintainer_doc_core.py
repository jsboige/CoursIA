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


def doc_evidence(document_xml: bytes) -> dict[str, int]:
    """Preuve de récolte : ce que le Doc courant dit de ses fiches et réponses.

    Quatre comptes, tous mesurés sur le texte du Doc :

    - `fiches` : les titres de niveau 3 (les fiches du registre) ;
    - `reponses` : les lignes « Ta réponse » porteuses de texte ;
    - `fiches_sans_reponse` : les fiches dont aucune ligne de réponse ne
      porte de texte (des questions encore ouvertes) ;
    - `reponses_non_recoltees` : les lignes de réponse qui ne suivent
      aucune fiche -- la récolte les perd, elle rattache chaque réponse au
      dernier titre de niveau 3 rencontré.

    La preuve sert à distinguer un registre vide *légitimement* (le
    mainteneur a répondu à tout) d'un registre vide *par erreur de lecture*.
    """
    fiches = 0
    reponses = 0
    fiches_repondues = 0
    non_recoltees = 0
    titre_courant: str | None = None
    fiche_repondue = False

    for style, text in docx_paragraphs(document_xml):
        if style.lower().startswith("heading3"):
            if titre_courant is not None and fiche_repondue:
                fiches_repondues += 1
            titre_courant = text.strip()
            fiche_repondue = False
            fiches += 1
            continue
        match = ANSWER_LINE_RE.match(text)
        if not match:
            continue
        if not match.group(1).replace("\u00a0", " ").strip():
            continue  # ligne de réponse vide : la fiche attend encore
        reponses += 1
        if titre_courant is None:
            non_recoltees += 1
        else:
            fiche_repondue = True
    if titre_courant is not None and fiche_repondue:
        fiches_repondues += 1
    return {
        "fiches": fiches,
        "reponses": reponses,
        "fiches_sans_reponse": fiches - fiches_repondues,
        "reponses_non_recoltees": non_recoltees,
    }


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
    parts.append(
        f"<p><em>{html.escape(stamp)} — {total} question"
        f"{'s' if total > 1 else ''} ouverte{'s' if total > 1 else ''}.</em></p>"
    )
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


def document_body_html(document_xml: bytes) -> str:
    """Rend le corps d'un `word/document.xml` en HTML simple.

    Rendu volontairement grossier : un paragraphe par `<p>`, un titre de
    niveau `n` par `<h{n}>`, une liste par `<ul>`/`<li>`. C'est la forme que
    l'organe réécrit dans le Doc : elle préserve le texte et l'ordre, ce qui
    suffit à la garde d'intégrité (le squelette des titres et le texte des
    blocs insérés).

    Les runs d'un paragraphe sont concaténés : Word les fragmente pour la
    mise en forme, pas pour le contenu.
    """
    root = ET.fromstring(document_xml)
    parts: list[str] = ["<html><head><meta charset='utf-8'></head><body>"]
    in_list = False
    for para in root.iter(W + "p"):
        style = para.find(f"{W}pPr/{W}pStyle")
        style_val = style.get(W + "val", "") if style is not None else ""
        text = "".join(t.text or "" for t in para.iter(W + "t")).strip()
        level = _heading_level(style_val)
        is_item = "listparagraph" in style_val.lower()
        if is_item:
            if not in_list:
                parts.append("<ul>")
                in_list = True
            parts.append(f"<li>{html.escape(text)}</li>")
            continue
        if in_list:
            parts.append("</ul>")
            in_list = False
        if not text:
            continue
        if level:
            parts.append(f"<h{level}>{html.escape(text)}</h{level}>")
        else:
            parts.append(f"<p>{html.escape(text)}</p>")
    if in_list:
        parts.append("</ul>")
    parts.append("</body></html>")
    return "\n".join(parts)


def _heading_level(style_val: str) -> int:
    """Niveau d'un titre Word (`Heading1`..`Heading3`), 0 si ce n'est pas un titre."""
    match = re.search(r"heading\s*([1-6])", style_val, re.IGNORECASE)
    return int(match.group(1)) if match else 0


def _html_text(markup: str) -> str:
    """Texte nu d'un fragment HTML : balises retirées, entités déréférencées.

    Le texte seul sert à comparer deux écritures du même contenu : le HTML
    publié et le DOCX ré-exporté ne portent jamais les mêmes attributs, mais
    le texte rendered est le même.
    """
    without = re.sub(r"<[^>]+>", " ", markup)
    return html.unescape(without)


def check_insert_preserves_document(
    outline_before: list[str], outline_after: list[str], section_html: str
) -> None:
    """Vérifie qu'une insertion n'a perdu ni déplacé de section du document.

    Le squelette après doit être le squelette avant, plus le titre de la
    section insérée. Un titre disparu ou dupliqué est refusé : le Doc serait
    abîmé par l'écriture.
    """
    expected = list(outline_before)
    inserted_title = next(
        (_html_text(m.group(1)).strip()
         for m in re.finditer(r"<h[1-3][^>]*>(.*?)</h[1-3]>", section_html, re.DOTALL)),
        None,
    )
    if inserted_title:
        expected.append(inserted_title)
    if list(outline_after) != expected:
        raise OrganError(
            "intégrité du document non préservée : "
            f"{len(outline_before)} section(s) avant, {len(outline_after)} après "
            f"(attendu {len(expected)})"
        )


def render_section_html(section_markdown: str, title: str = "") -> str:
    """Rend une section Markdown (un `## Titre` et son corps) en HTML insérable.

    Le rendu est celui de `render_sheet_html` pour une section isolée : mêmes
    conventions d'import Google Docs (liens de retour, `hr` de séparation).
    Une section sans titre est refusée : l'insertion serait invisible dans le
    sommaire du Doc.
    """
    text = section_markdown.strip()
    if not text:
        raise OrganError("section vide")
    heading = title.strip()
    if not heading:
        first = next((line for line in text.splitlines() if line.startswith("## ")), "")
        if not first:
            raise OrganError(
                "section sans titre `## ` : elle serait invisible dans le sommaire"
            )
        heading = first[3:].strip()
        text = "\n".join(text.splitlines()[1:]).strip()
    parts = [f'<h2 id="section-inseree">{_inline(heading)}</h2>']
    body = _md(text).strip()
    if body:
        parts.append(body)
    parts.append("<hr/>")
    return "\n".join(parts)


def insert_section_html(body_html: str, section_html: str) -> str:
    """Insère une section HTML dans un corps de document, sans rien écraser.

    L'insertion se fait juste avant la balise `</body>` (à défaut, avant
    `</html>`, à défaut en fin de texte) : tout ce qui précède et tout ce
    qui suit le point d'insertion est conservé **octet pour octet**.

    Le bloc inséré est délimité par deux marqueurs de section (`<!--
    section-inseree: debut -->` / `<!-- section-inseree: fin -->`) qui
    permettent de le retrouver ensuite dans une vérification d'intégrité.
    """
    if not section_html.strip():
        raise OrganError("section à insérer vide")
    block = (
        "<!-- section-inseree: debut -->\n"
        f"{section_html.rstrip()}\n"
        "<!-- section-inseree: fin -->"
    )
    for closing in ("</body>", "</html>"):
        index = body_html.lower().rfind(closing)
        if index != -1:
            return f"{body_html[:index]}{block}\n{body_html[index:]}"
    return f"{body_html.rstrip()}\n{block}\n"


def split_inserted_sections(body_html: str) -> tuple[str, list[str]]:
    """Sépare un corps de document en (avant, blocs insérés).

    `avant` est le document privé de ses blocs insérés, reconstitué exactement
    comme il l'était avant l'insertion ; les blocs sont rendus dans l'ordre.
    Un document sans bloc inséré rend `(body_html, [])`.
    """
    pattern = re.compile(
        r"<!--\s*section-inseree:\s*debut\s*-->\n?(.*?)\n?<!--\s*section-inseree:\s*fin\s*-->",
        re.DOTALL,
    )
    blocks = [match.group(1) for match in pattern.finditer(body_html)]
    without = pattern.sub("", body_html)
    return without, blocks


def _text_blocks(markup: str) -> list[str]:
    """Le texte de chaque bloc de niveau (titre, paragraphe, item de liste).

    Un bloc vide est ignoré (`<hr/>`, `<p></p>`) : il ne prouve rien.
    """
    blocks: list[str] = []
    for match in re.finditer(
        r"<h[1-6][^>]*>(.*?)</h[1-6]>|<p[^>]*>(.*?)</p>|<li[^>]*>(.*?)</li>",
        markup, re.DOTALL | re.IGNORECASE,
    ):
        text = _normalize_space(_html_text(next(g for g in match.groups() if g is not None)))
        if text:
            blocks.append(text)
    return blocks


def section_presence(body_html: str, section_html: str) -> bool:
    """La section insérée est-elle bien présente dans le corps ?

    La comparaison se fait sur le **texte** des deux côtés : le HTML publié
    et le DOCX ré-exporté ne portent pas les mêmes balises
    (`<h2 id="section-inseree">` contre `<h2>`), mais le texte rendu est le
    même. Chaque bloc de la section doit se retrouver dans le corps : une
    insertion partielle — le titre seul, sans le corps — n'est pas une
    insertion vérifiée.
    """
    blocks = _text_blocks(section_html)
    if not blocks:
        return False
    haystack = _normalize_space(_html_text(body_html))
    return all(block in haystack for block in blocks)


def _normalize_space(text: str) -> str:
    return re.sub(r"\s+", " ", text.replace(" ", " ")).strip()


def section_heading(section_html: str) -> str:
    """Le titre texte d'une section HTML insérable (vide si elle n'en a pas).

    C'est le premier bloc de la section : son titre. Il sert d'identifiant de
    l'insertion dans un corps rendu par un autre chemin que celui de la
    fusion (le HTML publié et le DOCX ré-exporté ne portent pas les mêmes
    balises, mais le même texte).
    """
    blocks = _text_blocks(section_html)
    return blocks[0] if blocks else ""


def count_section_occurrences(body_html: str, section_html: str) -> int:
    """Combien de fois la section apparaît dans un corps de document.

    L'unicité de l'insertion se mesure sur le **titre** de la section : c'est
    le seul bloc qui l'identifie après un aller-retour export/publication. Un
    corps qui ne porte pas la section rend `0` ; un corps qui la porte deux
    fois rend `2` — c'est ce compte qui rend l'insertion idempotence (une
    seconde exécution voit `1` et refuse d'ajouter) et unique (après
    écriture, le compte doit avoir augmenté d'exactement une unité).
    """
    heading = section_heading(section_html)
    if not heading:
        return 0
    return sum(1 for block in _text_blocks(body_html) if block == heading)


def document_outline(body_html: str) -> list[str]:
    """Squelette d'un corps de document : la suite de ses titres.

    Sert à vérifier qu'une insertion n'a pas déplacé ni perdu de section :
    le squelette avant et le squelette après doivent coïncider, le bloc inséré
    en tête compris.
    """
    return [_html_text(m.group(1)).strip()
            for m in re.finditer(r"<h[1-3][^>]*>(.*?)</h[1-3]>", body_html, re.DOTALL)]


def check_sheet_publishable(
    counts: Mapping[str, int], *, evidence: Mapping[str, int] | None = None
) -> None:
    """Refuse une feuille qui viderait le registre ; ne rend rien sinon.

    `publish` remplace le Doc entier : une feuille mal lue (mauvais encodage,
    titres `## ` non reconnus) y laisserait un registre vide. Deux verdicts,
    distincts :

    - **registre vide par erreur de lecture** : la feuille n'a aucune section,
      ou la récolte du Doc courant n'apporte aucune preuve. Le refus est net,
      `--dry-run` et `--force` compris : rien ne justifie d'écrire le Doc.
    - **registre vide légitimement** : la feuille a des sections et plus
      aucune fiche -- le mainteneur a répondu à tout, et les fiches retirées
      du registre ne portaient plus de question ouverte. La publication est
      alors permise, à condition que la récolte du Doc courant n'ait rien
      laissé derrière elle : ni fiche sans réponse (une question ouverte qui
      disparaîtrait du registre), ni réponse non récoltée (une réponse que la
      récolte perdrait).

    `evidence` est la preuve portée par l'état local après la récolte du Doc
    courant (`doc_evidence`) ; `None` signifie « aucune preuve » : le refus
    s'applique. La fraîcheur de cette récolte (postérieure au dernier export
    et au dernier écritage du Doc) est vérifiée par ailleurs, par la garde
    « récolter avant publier ».
    """
    sections, questions = int(counts["sections"]), int(counts["questions"])
    if sections == 0:
        raise OrganError(
            "feuille non publiable (0 section(s), 0 question(s)) : "
            "publier remplacerait le Doc par un registre vide -- vérifier la feuille "
            "et ses titres `## ` / `### `"
        )
    if questions > 0:
        return
    if evidence is None:
        raise OrganError(
            f"feuille non publiable ({sections} section(s), 0 question(s)) : "
            "registre vide sans preuve -- la récolte du Doc courant n'atteste pas "
            "que les fiches retirées portaient toutes une réponse ; exporter puis "
            "récolter avant de publier"
        )
    orphelines = int(evidence.get("reponses_non_recoltees", 0))
    if orphelines:
        raise OrganError(
            f"feuille non publiable ({sections} section(s), 0 question(s)) : "
            f"registre vide alors que la récolte du Doc courant perd {orphelines} "
            "réponse(s) -- une réponse du mainteneur serait effacée"
        )
    sans_reponse = int(evidence.get("fiches_sans_reponse", 0))
    if sans_reponse:
        raise OrganError(
            f"feuille non publiable ({sections} section(s), 0 question(s)) : "
            f"registre vide alors que le Doc courant porte {sans_reponse} "
            "fiche(s) sans réponse -- des questions encore ouvertes seraient effacées"
        )
