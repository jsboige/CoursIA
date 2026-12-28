#!/usr/bin/env python3
"""Le MASQUE des rubriques exclues de l'organe de perimetre (#31348).

`scripts/check_pr_perimeter.py` parle au reseau (les lectures `gh`) et au
journal (stdout, stderr). Ce qui concernait le MARQUAGE du texte -- le
masque des rubriques explicitement exclues (« Hors perimetre », « Out of
scope », ...) et son helper sans regex -- y etait melange au reste : le
fichier grossissait a chaque correction du masque, et le cliquet de taille
(`scripts/ci/script_size_ceilings.d/`) devenait un bruit au lieu d'un
signal. Ce module les enleve de la, a l'image de ce que #30884 a fait pour
la couche de decision (`scripts/ci/pr_perimeter_assertion.py`).

Ce qu'il porte
--------------
* `_EXCLUDED_SCOPE_HEADING` : le vocabulaire ferme des rubriques exclues ;
* `_strip_closed_inline_comments` : le retrait des commentaires HTML
  ouverts ET fermes sur une meme ligne (#31270) ;
* `_mask_excluded_sections` : le masque lui-meme -- il remplace les lignes
  d'une rubrique exclue par une ligne vide, SANS deplacer les numeros de
  ligne ;
* `_fence_line_indices` : le detecteur de fence markdown dont le masque
  depend (une fence est transcription, jamais une revendication de
  l'auteur). Il est ici parce que le masque en a besoin, et l'organe le
  relit depuis ce module -- une seule definition, deux consommateurs.

Le contrat
----------
Aucune semantique nouvelle : les memes entrees rendent la MEME sortie, au
caractere pres. Le module est PUR -- ni reseau, ni horloge, ni systeme de
fichiers -- et se teste en isolation
(`scripts/tests/test_pr_perimeter_mask.py`).

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie et AUCUN verdict de PR. `check_pr_perimeter` reste le seul point
d'entree, et le seul a parler au reseau et au journal.
"""

import re

def _fence_line_indices(text: str) -> tuple[set[int], int | None]:
    """Return (in_fence_indices, orphan_opener_line).

    The set contains the 0-based indices of lines that sit INSIDE a markdown
    fence. The int is the 0-based index of the orphan opener line -- the
    delimiter that was opened but never closed, so the fence runs to EOF --
    and None when every fence is closed (#11723). In CommonMark terms the
    fence running to EOF is the correct rendering behaviour (and what GitHub
    does), but it has a perverse downstream consequence: every line after
    the orphan opener is excluded from the scan, and the gate becomes a
    silent no-op for the rest of the body. Localizing the opener lets
    `--scan-thread` distinguish "no candidates found" from "no candidates
    read" AND point the author at the exact line to close, which is exactly
    the false-negative shape #11678's founder case measured.

    Mirrors the existing _quote_spans exemption idea: a fence is transcription,
    never an author's own claim. Workers document their L898 cross-lane
    verification in fences (command output verbatim), and that transcription
    carries file counts ("0 fichiers en commun") that would otherwise be
    mis-extracted as authorial perimeter assertions. Issue #11670 founder
    case: PR #11664 body contains L898 proof in a fenced block; the line
    "0 fichiers en commun avec les autres PR" sits inside the fence without
    the fence delimiters on the line itself, so the line-level scanner used
    by `--scan-thread` would otherwise surface it. The check is line-based
    and O(n) once per text.

    Fence delimiters are lines starting with three or more backticks OR
    three or more tildes. The closing delimiter matches either family.
    Delimiter lines themselves are NOT in the returned set (only the lines
    they enclose).
    """
    indices: set[int] = set()
    in_fence = False
    orphan_opener: int | None = None
    for idx, raw_line in enumerate(text.splitlines()):
        stripped = raw_line.lstrip()
        # A closing delimiter closes the fence BEFORE we record this line:
        # the delimiter itself is not part of the fenced body.
        if in_fence and (stripped.startswith("`" * 3) or stripped.startswith("~" * 3)):
            in_fence = False
            orphan_opener = None
            continue
        if not in_fence:
            # Open the fence on the next iteration.
            if (stripped.startswith("`" * 3) and len(stripped) >= 3) or (
                stripped.startswith("~" * 3) and len(stripped) >= 3
            ):
                in_fence = True
                orphan_opener = idx
            continue
        # We're inside a fence (opening was on a previous line, no closing on
        # this one). Add this line to the set.
        indices.add(idx)
    return indices, orphan_opener


_EXCLUDED_SCOPE_HEADING = re.compile(
    r"^(?:hors[ -]+(?:périmètre|perimetre|scope)|"
    r"out[ -]+of[ -]+scope|excluded[ -]+from[ -]+scope|"
    r"outside[ -]+(?:the[ -]+)?scope)\s*:?$", re.IGNORECASE,
)


def _strip_closed_inline_comments(line: str) -> str:
    """Retire les commentaires HTML ouverts ET fermés sur la ligne (sans regex, #31270)."""
    out, pos = [], 0
    while True:
        start = line.find("<!--", pos)
        end = line.find("-->", start + 4) if start >= 0 else -1
        if start < 0 or end < 0:
            out.append(line[pos:])
            return "".join(out)
        out.append(line[pos:start])
        pos = end + 3


def _mask_excluded_sections(text: str) -> str:
    """Masque les rubriques explicitement exclues, sans décaler les lignes."""
    lines = text.splitlines(keepends=True)
    fenced, _ = _fence_line_indices(text)
    excluded_level = None
    in_comment = False
    html_block = None
    out = []
    for idx, line in enumerate(lines):
        heading = None
        # Seuls les commentaires blocs affectent les lignes suivantes ; un
        # marqueur cité en prose ou en code inline ne les ouvre pas.
        literal_comment = in_comment or html_block is not None
        if idx not in fenced and html_block is not None:
            if re.search(r"</" + html_block + r"\s*>", line, re.IGNORECASE):
                html_block = None
        elif idx not in fenced:
            html_open = re.match(r"^ {0,3}<(pre|script|style|textarea)(?:\s|>|$)", line, re.IGNORECASE)
            if html_open:
                literal_comment = True
                tag = html_open.group(1)
                if not re.search(r"</" + tag + r"\s*>", line, re.IGNORECASE):
                    html_block = tag
        # #30267: the closure check must run while in_comment is True, but
        # literal_comment is itself in_comment (assigned above) -- the old
        # `and not literal_comment` guard made the `if in_comment` branch
        # unreachable, so a multi-line comment was never closed and every
        # later heading was swallowed (the guard "stayed in the comment").
        # The elif already scopes opener detection to the not-in_comment
        # case, so the guard is dropped.
        if idx not in fenced and html_block is None:
            if in_comment:
                if "-->" in line:
                    in_comment = False
            elif re.match(r"^ {0,3}<!--", line):
                literal_comment = True
                if "-->" not in line:
                    in_comment = True
        # Un commentaire inline fermé sur un titre laisse son texte visible.
        visible_line = _strip_closed_inline_comments(line)
        if idx not in fenced and not literal_comment:
            match = re.match(r"^ {0,3}(#{1,6})(?:\s+|$)(.*)$", visible_line.rstrip("\r\n"))
            if match:
                titre = re.sub(r"\s+#+\s*$", "", match.group(2)).strip()
                heading = (len(match.group(1)), titre)
            elif idx + 1 < len(lines) and idx + 1 not in fenced:
                underline = re.fullmatch(r" {0,3}(=+|-+)\s*", lines[idx + 1].rstrip("\r\n"))
                if (underline and line.strip() and (idx == 0 or not lines[idx - 1].strip())
                        and re.match(r"^ {0,3}\S", line)
                        and not re.match(r"^ {0,3}(?:[-+*]\s|\d+[.)]\s|>)", line)):
                    heading = (1 if underline.group(1)[0] == "=" else 2, line.strip())
        if heading:
            level, title = heading
            title = re.sub(r"^(?:\*\*|__)(.*?)(?:\*\*|__)$", r"\1", title).strip()
            if excluded_level is not None and level <= excluded_level:
                excluded_level = None
            # Un sous-titre reste dans la rubrique exclue de son parent.
            if excluded_level is None and _EXCLUDED_SCOPE_HEADING.fullmatch(title):
                excluded_level = level
        if excluded_level is not None:
            out.append("\n" if line.endswith(("\n", "\r")) else "")
        else:
            out.append(line)
    return "".join(out)
