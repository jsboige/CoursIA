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

**Deux lectures, deux questions.** Les deux lignes qui peuvent ouvrir une
cellule sans porter de titre ne sont pas traitees de la meme facon par les
deux organes, et c'est **deliberé** :

- le **lecteur de sections** (`check_split_reading_cells.py`) cherche « ou est
  le titre de section ? » : il saute le separateur *et* l'ancre (#23397,
  #26602) ;
- le **proprietaire de la convention d'attribution**
  (`check_credited_examples.py`) cherche « cette cellule ouvre-t-elle sur le
  titre d'un exemple guide credited ? » : il saute le separateur (#29112) mais
  l'ancre **arrete** la lecture — la convention d'attribution reconnait un
  en-tete dont la cellule OUVRE sur le titre, pas sur une ancre (#26851,
  convention ecrite et testee).

API publique :
  - ``HTML_ANCHOR_ONLY_RE`` : ancre HTML seule.
  - ``HORIZONTAL_RULE_RE`` : separateur de section.
  - ``first_title_line(src)`` : premiere ligne porteuse de titre (separateurs
    ET ancres ignoreses) — la lecture de titre de section.
  - ``first_attribution_title_line(src)`` : premiere ligne d'en-tete selon la
    convention d'attribution (separateur ignore, ancre **arrete** la lecture).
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

    Lecture du **lecteur de sections** (#23397, #26602).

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


def first_attribution_title_line(src: str) -> str:
    """Premiere ligne d'en-tete selon la CONVENTION D'ATTRIBUTION (#26851).

    Le separateur de section n'est pas un titre : il est ignore (#29112, sur
    le contrat #23397). L'ancre HTML seule, elle, **arrete** la lecture : la
    convention d'attribution reconnait un en-tete d'exemple guide credited
    dont la cellule OUVRE sur le titre, pas sur une ancre (#26851 -- convention
    ecrite et testee, `test_ancre_avant_titre_credite_conserve_convention_
    attribution`). Le lecteur de sections pose une autre question — « ou est le
    titre de section ? » — et saute donc l'ancre pour la trouver (#26602) ;
    les deux lectures sont ici, cote a cote, pour que la difference soit
    explicite plutot que subie.

    Retourne `""` si la cellule ne porte aucune ligne d'en-tete.
    """
    for line in src.split("\n"):
        line = line.strip()
        if not line:
            continue
        if HORIZONTAL_RULE_RE.match(line):
            continue
        return line
    return ""
