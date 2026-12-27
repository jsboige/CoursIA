"""Detection STRUCTURELLE des rubriques de reserves (#30594).

Le filet de B.0 (`scripts/check_unaddressed_nits.py`) reconnait un marquage
LITERAL : une reserve emise dans une autre formulation n'est pas vue. Les
revues de persona (Hermes / NanoClaw) n'emettent pas leurs reserves avec ces
mots : elles les ENUMERENT -- une rubrique `## Reserves`, des items `R1`,
`R2`, `Reserve n`. Ce module lit cette STRUCTURE.

Choix de conception (et pourquoi)
----------------------------------
* **Structure, pas vocabulaire.** #14682 a refuse d'elargir le filet aux
  mots de prose (« la prose sur-accuse d'un facteur 5 ») : le contrat est
  cote EMISSION. Le module lit donc la RUBRIQUE et l'ETIQUETTE que la
  persona pose, pas des phrases.
* **La persona pose sa gravite dans l'etiquette.** `(a corriger avant
  fusion)`, `(mineur)`, `(info)`, `(non bloquant)`, `(CI, neutre)` :
  l'etiquette EST l'emission -- le module la lit.
* **Un verdict positif ferme la porte.** #30467 enumere deux observations
  puis conclut « Decision : mergeable » : ce sont des observations, pas des
  reserves. Sans cette garde, la PR serait bloquee par une revue qui la
  valide -- l'over-accusation que l'issue signale.
* **Une reserve explicitement traitee n'est pas une reserve.** « R2 ... :
  **traite** », « R4 ... : **tranche par execution** » : le mot de resolution
  porte dans la ligne de l'item eteint celui-ci. La negation est respectee
  (« pas corrige » n'est pas une resolution).
* **Une section « Ce qui bloque »** pose des items bloquants par elle-meme :
  c'est une declaration de gravite, pas une enumeration neutre.

Le module est autonome : l'organe l'importe, il n'importe pas l'organe
(cycle). La normalisation d'accent est donc reimplementee ici (trois lignes,
miroir exact de `_unaccent`).
"""

from __future__ import annotations

import re
import unicodedata
from typing import List, NamedTuple, Optional, Tuple

# --- normalisation --------------------------------------------------------


def _unaccent(text: str) -> str:
    """Miroir de `_unaccent` de l'organe (NFD + drop des Mn)."""
    return "".join(
        c for c in unicodedata.normalize("NFD", text)
        if unicodedata.category(c) != "Mn"
    )


# --- grammaire ------------------------------------------------------------

# Un TITRE qui ouvre une rubrique de reserves.
_RUBRIC_TITLES = ("reserve", "ce qui bloque", "ce qui reste a corriger")

# Une etiquette d'item : `R1`, `Reserve 3`, `Reserve R1`.
_ITEM_RE = re.compile(r"^(?P<label>R\d+|Reserve\s+R?\d+|Reserve\s+[A-Z]\d*)\b")

# La decoration devant l'etiquette : puce de liste, numero, `**`.
_DECOR_RE = re.compile(r"^\s{0,6}(?:[-*+]\s+|\d+[.)]\s+)?(?:\*\*|__)?\s*")

# Un TITRE markdown (`## ...`).
_HEAD_RE = re.compile(r"^\s{0,3}(#{1,6})\s+(?P<text>.+?)\s*$")

# L'etiquette de gravite posee entre parentheses juste apres l'etiquette.
_QUALIFIER_RE = re.compile(r"^\s*\((?P<q>[^)]*)\)")

# La meme etiquette, posee plus loin : dans l'OUVERTURE de l'item.
_HEAD_PAREN_RE = re.compile(r"\((?P<q>[^)]*)\)")

# La numerotation de liste, retiree de l'ouverture d'un item.
_LIST_NUM_RE = re.compile(r"^\s{0,6}(?:\d+[.)]\s+|[-*+]\s+)")

# Un item de liste (dans une rubrique).
_LISTISH_RE = re.compile(r"^\s{0,6}(?:[-*+]\s+|\d+[.)]\s+)")

# Formulations de CORRECTION : l'item demande une action.
_HARD_RE = re.compile(
    r"a corriger|a trancher|a traiter|a nommer|a reprendre"
    r"|(?<!non[- ])\bbloquant"
    r"|avant (?:la )?fusion|avant de fusionner"
    r"|avant (?:le )?merge|avant de merger"
)

# Les glypbes de severite que l'organe compte deja comme concern vivant.
_GLYPH_RE = re.compile(r"[\U0001F7E1\U0001F534]")

# Formulations de GRAVITE MINEURE, dans l'ETIQUETTE : l'item n'est pas une
# reserve. `info` et `non bloquant` n'y sont lus que dans l'etiquette (un
# mot isole dans une phrase n'est pas une qualification) ; `mineur` et `nit`
# sont lus partout dans la ligne de l'item.
_MINOR_QUALIFIER_RE = re.compile(
    r"\binfo\b|\bnon[- ]bloquant\b|\bneutre\b|\bnon imputable\b"
)
_MINOR_RE = re.compile(
    r"\bmineure?s?\b|\bnit\b|\bnon imputable\b|\bnon[- ]bloquant\b|\bneutre\b"
)

# Formulations de RESOLUTION : l'item a ete traite.
_RESOLUTION_RE = re.compile(r"\b(traite|tranche|resolu|corrige)\b")

# La negation devant une resolution l'annule (« pas corrige »).
_NEGATION_RE = re.compile(r"\b(pas|non|jamais|sans|aucun|ni)\b")

# Un verdict POSITIF : la revue conclut, elle ne reserve pas.
_POSITIVE_RE = re.compile(
    r"\bmergeable\b|\bcomment_without_concerns\b"
    r"|verdict\s*:?\s*\*\*?\s*:?\s*ok\b"
    r"|safe (?:for|to) merge"
    r"|aucun (?:bloquant|blocage|reserve)\b"
    r"|rien (?:de|a) (?:bloquant|corriger|signaler|traiter)\b"
)

# La fenetre de lecture d'un item : sa ligne, depuis l'etiquette.
_WINDOW_MAX = 240

# La fenetre de lecture de l'OUVERTURE d'un item (avant « : », « — »).
_HEAD_MAX = 160


class ReserveItem(NamedTuple):
    """Un item de reserve lu dans une revue."""

    label: str
    window: str
    head: str
    state: str


# --- lecture --------------------------------------------------------------


def _split_label(line: str) -> Optional[Tuple[str, str]]:
    """Separe l'etiquette (`R1`) de la suite de la ligne, si elle y est."""
    rest = line[_DECOR_RE.match(line).end():]
    match = _ITEM_RE.match(rest)
    if not match:
        return None
    return match.group("label"), rest[match.end():]


def _has_resolution(low: str) -> bool:
    """Le texte porte-t-il une resolution NON niee (« traite », « tranche »)?"""
    for match in _RESOLUTION_RE.finditer(low):
        before = low[max(0, match.start() - 25):match.start()]
        if _NEGATION_RE.search(before):
            continue
        return True
    return False


def _make_item(label: str, remainder: str, blocking_section: bool) -> Optional[ReserveItem]:
    """Construit un item (et son etat) a partir de son etiquette et de sa ligne.

    `R0` est une note de methode (« R0 (methode, a garder en tete ...) ») :
    ce n'est pas une reserve, l'item est ignore.
    """
    if label.lower() == "r0":
        return None
    window = remainder[:_WINDOW_MAX]
    qualifier_match = _QUALIFIER_RE.match(window)
    qualifier = qualifier_match.group("q") if qualifier_match else ""
    rest = window[qualifier_match.end():] if qualifier_match else window
    rest = rest.lstrip(" \t*_—–-:·|>")
    rest = _LIST_NUM_RE.sub("", rest)
    head = re.split(r"\s[:：]\s|\s—\s|\s–\s", rest, maxsplit=1)[0][:_HEAD_MAX]
    if not qualifier:
        # L'etiquette de gravite n'est pas toujours posee APRES l'etiquette
        # de l'item : « R6 — Corps de PR (mineur) » la porte dans l'ouverture.
        head_match = _HEAD_PAREN_RE.search(head)
        if head_match:
            qualifier = head_match.group("q")
    low = window.lower()
    if blocking_section or _HARD_RE.search(low) or _GLYPH_RE.search(window):
        state = "HARD"
    elif _has_resolution(low):
        state = "DISMISSED"
    elif _MINOR_RE.search(low) or _MINOR_QUALIFIER_RE.search(qualifier.lower()):
        state = "DISMISSED"
    elif head.lower().startswith("reserve"):
        state = "EXPLICIT"
    else:
        state = "PLAIN"
    return ReserveItem(label=label, window=window, head=head, state=state)


def _parse(body: str) -> Tuple[List[ReserveItem], bool]:
    """Lit les items de reserve d'un corps et dit s'il porte une rubrique."""
    items: List[ReserveItem] = []
    rubric_level: Optional[int] = None
    blocking_section = False
    in_code = False
    for raw in (body or "").splitlines():
        stripped = raw.strip()
        if stripped.startswith("```") or stripped.startswith("~~~"):
            in_code = not in_code
            continue
        if in_code:
            continue
        line = _unaccent(raw)
        head = _HEAD_RE.match(line)
        if head:
            level = len(head.group(1))
            text = head.group("text").strip()
            if rubric_level is not None and level <= rubric_level:
                rubric_level = None
                blocking_section = False
            low = text.lower()
            if _split_label(text) is None and low.startswith("ce qui bloque"):
                rubric_level = level
                blocking_section = True
                continue
            if _split_label(text) is None and any(low.startswith(t) for t in _RUBRIC_TITLES):
                rubric_level = level
                blocking_section = False
                continue
            labelled = _split_label(text)
            if labelled is not None:
                item = _make_item(labelled[0], labelled[1], blocking_section)
                if item is not None:
                    items.append(item)
            continue
        if rubric_level is None:
            # Hors rubrique : seul un item ETIQUETE (`R1`, `Reserve n`) compte
            # -- une ligne libre n'est pas une reserve.
            labelled = _split_label(line)
            if labelled is not None:
                item = _make_item(labelled[0], labelled[1], False)
                if item is not None:
                    items.append(item)
            continue
        if not (_LISTISH_RE.match(raw) or stripped.startswith("**")):
            continue
        labelled = _split_label(line)
        if labelled is None:
            # Un item sans etiquette (`1. la mesure est juste`) : il compte
            # seulement dans une rubrique qui se declare bloquante.
            if blocking_section:
                item = _make_item("", stripped, True)
                if item is not None:
                    items.append(item)
            continue
        item = _make_item(labelled[0], labelled[1], blocking_section)
        if item is not None:
            items.append(item)
    return items, rubric_level is not None


def reserve_items(body: str) -> List[ReserveItem]:
    """Les items de reserve lus dans un corps de revue (diagnostic)."""
    return _parse(body)[0]


def positive_verdict(body: str) -> bool:
    """Le corps conclut-il par un verdict POSITIF (la revue valide) ?"""
    return bool(_POSITIVE_RE.search(_unaccent(body or "").lower()))


def enumerates_reserves(body: str) -> bool:
    """Le corps ENUMERE-t-il des reserves vivantes ?

    Une enumeration est un Rubrique (`## Reserves`) ou des items `R#` /
    `Reserve n`, dont au moins un porte une gravite non mineure.

    Trois garde-fous, tous mesures sur le corpus de l'issue #30594 :

    * un item explicitement traite (« R2 ... : **traite** ») n'est pas une
      reserve ;
    * un item qualifie mineur / info / non bloquant n'est pas une reserve ;
    * une revue qui conclut positivement (« Decision : mergeable ») ne
      reserve pas sur des items non qualifies -- sans quoi #30467 serait
      bloquee par la revue qui la valide.
    """
    items, has_rubric = _parse(body)
    if not items:
        return False
    if any(item.state == "HARD" for item in items):
        return True
    if positive_verdict(body):
        return False
    live = [item for item in items if item.state in ("EXPLICIT", "PLAIN")]
    if not live:
        return False
    # Un item isole sans rubrique est un indice faible : la persona en
    # enumere d'ordinaire plusieurs (mesure : 48 revues sur 48 en portent
    # au moins deux).
    return len(live) >= 2 or has_rubric
