#!/usr/bin/env python3
"""Lecture du titre markdown d'une cellule -- definition partagee.

Une cellule markdown peut s'ouvrir sur une ligne qui n'est PAS un titre :

- un **separateur de section** (`***`, `---`, `___`, forme espacee `* * *`
  comprise) ;
- une **ancre HTML seule** (`<a id="..."></a>`), qui sert d'ancre de retour.

Le contrat #23397 a etabli que ni l'un ni l'autre ne doit masquer le titre
qui suit : c'est le titre qui ferme la section, pas le separateur qui
l'ouvre.

Deux organes lisaient ces cellules differemment. `check_split_reading_cells.py`
ignorait ces lignes (helper `_first_title_line`) ; `check_credited_examples.py`
s'arretait a la premiere ligne non vide et lisait donc `***` comme un
en-tete d'exemple qui n'en est pas un. Consequence mesuree : les exemples
guides credites dont l'en-tete s'ouvre sur un separateur etaient **invisibles**
a l'organe, et leur disparition entre la base et la tete d'une PR n'etait
pas signalee (#29112).

La definition vit ici, une seule fois : la duplication etant precisement la
cause de la derive constatee.

API publique :
  - ``HTML_ANCHOR_ONLY_RE`` : ancre HTML seule.
  - ``HORIZONTAL_RULE_RE`` : separateur de section.
  - ``first_title_line(src)`` : premiere ligne porteuse de titre.
"""
from __future__ import annotations

import re

# Ancre HTML seule : `<a id="x"></a>` / `<a name="x"></a>`. Une ancre
# accompagnee de texte porte un titre -- seule l'ancre isolee est ignoree.
HTML_ANCHOR_ONLY_RE = re.compile(
    r"^<a\s+(?:id|name)\s*=\s*[\"'][^\"']*[\"']\s*>\s*</a>\s*$",
    re.IGNORECASE,
)

# Separateur de section horizontal : `***`, `---`, `___` (forme espacee
# comprise, `* * *`).
HORIZONTAL_RULE_RE = re.compile(r"^(?:\*\s*){3,}$|^(?:-\s*){3,}$|^(?:_\s*){3,}$")


def first_title_line(src: str) -> str:
    """Premiere ligne de `src` qui porte un TITRE.

    Les lignes vides, les separateurs de section et les ancres HTML seules
    sont ignoreses : ils peuvent ouvrir la cellule sans porter de titre. La
    premiere ligne restante est le titre -- qu'elle commence ou non par des
    diises (`###`).

    Retourne `""` si la cellule ne porte aucun titre.
    """
    for line in src.split("\n"):
        line = line.strip()
        if not line:
            continue
        if HORIZONTAL_RULE_RE.match(line):
            continue
        if HTML_ANCHOR_ONLY_RE.match(line):
            continue
        return line
    return ""
