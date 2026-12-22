#!/usr/bin/env python3
"""G7 de la grille d'audit pedagogique (#31402) : numerotation des exercices.

Question G7 de la grille (issue #31402, fille #32488) :

    « La numerotation des exercices est-elle continue (repart a 1, pas de
    trou) et un exemple guide precede-t-il chaque exercice du meme concept ? »

Cette question n'etait portee par AUCUN organe : ``count_exercises.py`` compte
les exercices (seuil de 3), ``check_pr_exercises.py`` le rend visible sur une
PR, mais aucun ne regarde la CONTINUITE de la numerotation ni l'ordre
« exemple guide avant exercice ». Les deux defauts constates par le
mainteneur sur Search-02 (numerotation 1, 3, 4, 5 ; exemples guides places
apres les exercices) ne pouvaient donc etre ni detectes ni comptes.

Le script consomme, il ne reimplemente pas :

* ``count_exercises.count_exercises_in_notebook`` -- le COMPTE des exercices
  (et le seuil de 3) ; c'est lui qui consomme deja la convention
  d'attribution des exemples guides credites (``check_credited_examples``),
  que cet organe ne reimplemente pas ;
* ``exercises_count_decision.exercise_number`` -- le numero d'exercice ;
  ``exercises_count_decision.section_header`` -- le titre qui regit une
  cellule ;
* ``count_exercises.classify_notebook`` -- le genre du carnet (setup, Lean,
  artefact : hors corpus pedagogique).

La NUMEROTATION, elle, se lit au niveau du LECTEUR : un carnet
n'IDENTIFIE ses exercices que par ce qui les NOMME -- un titre markdown
(« ## Exercice 2 -- ... ») ou le premier commentaire d'une cellule de code
(« # Exercice 2 : ... »). Le compteur canonique, lui, detecte des STUBS :
il compte une section « ## 6. Exercices » TROIS fois (mesure : RL-06-DQN,
cellules 31, 31, 31) et rate les exercices enchaines dans les commentaires
de code (RL-06-DQN, cellules 32, 33, 34 ; Causalite-01, cellules 40, 41,
42). Sa liste de hits n'est donc pas une SUITE de numeros exploitable :
l'organe lit les ENONCES que le lecteur voit et garde le compteur
canonique pour le compte.

Trois regles sont produites, avec une echelle de severite qui ne declares
ERROR que ce qui est OBJECTIF :

``G7-a`` -- CONTINUITE de la numerotation, lue dans l'ordre du carnet.
Deux cas distincts, deux severites :

* un TROU au milieu de la suite (l'exercice 1 suivi de l'exercice 3) est
  un ERROR : un nombre saute entre deux exercices presents, le lecteur
  ne peut pas le reconstruire ;
* une suite qui COMMENCE a N > 1 est un ADVISORY : c'est legitime dans
  une serie qui poursuit la numerotation d'un carnet precedent (mesure :
  71 carnets du corpus, dont 20 portent un marqueur de continuation
  dans leur introduction) ;
* un numero DECLARE deux fois dans le meme concept est un ERROR : deux
  TITRES de meme numero ne se fusionnent jamais (mesure : PT-11d, cellule
  36 ; QC-Py-05, cellules 11, 29 et 42 ; QC-Py-07, cellules 32, 55 et 68 ;
  MGS-07b, cellules 10 et 13 -- quatre carnets, huit ERROR).

Trois apparences de doublon ne sont PAS un doublon, et l'organe les ecarte :

* un titre qui RENVOIE a l'exercice enonce plus bas (« Exercice 2 (place
  plus bas dans cette Partie 4) ») ne declare rien : il pointe (mesure :
  QC-Py-22, cellules 33 et 34) ;
* un « Exemple guide N » porte le numero de l'exercice qu'il digere : la
  convention de labelling garde le numero d'origine, donc le numero est
  PRESENT mais CONSOMME (mesure : SL-01, ou les numeros 3 et 5 n'existent
  que comme exemples guides) ;
* deux CELLULES DE CODE de meme numero sont un seul exercice : une cellule
  de code n'est pas une DECLARATION, c'est une implementation -- le stub
  et la « demonstration attendue » qui suit portent le meme numero
  (mesure : Argumentation-02b, cellules 16-17 et 19-20).

``G7-b`` (ADVISORY) -- EXEMPLE AVANT EXERCICE : le premier exercice du carnet
doit etre precede d'un exemple guide. C'est l'ordre qui compte (les exemples
placés APRES les exercices ne servent plus l'etudiant), et c'est la partie
decidable de la question G7.

``G7-c`` (ADVISORY) -- CONTRADICTION entre un stub et son en-tete : le
commentaire du stub annonce un exercice que l'en-tete qui le regit ne
declare pas (mesure : GameTheory-03e, en-tete « Exercice 4 » suivi du
stub « # Exercice 1 -- le mur du pas »). C'est un ADVISORY et non un
ERROR : le commentaire peut legitimer desiguer un autre exercice (mesure :
GameTheory-06, cellule 76, un espace de travail qui cite l'exercice 1
lointain), et l'organe ne tranche pas ce jugement-la. Une cellule d'en-tete
qui regroupe PLUSIEURS enonces ne contredit pas : le stub qui suit
appartient a l'un d'eux (mesure : MGS-07b, ou la section « Exercices »
enonce les trois exercices du carnet).

L'absence TOTALE d'exemple titre n'est pas un finding par carnet : la
mesure sur le corpus pedagogique (2543 carnets, 2026-12-22) montre que
1840 d'entre eux (72 %) ne titrent aucun exemple -- la convention de
labelling « Exemple guide » n'est pas appliquee dans le corpus. Le constat
est porte au niveau du corpus ; l'organe ne garde que l'ecart decidable.

MESURE finale sur le meme corpus (2543 carnets, 2026-12-22) : 8 ERROR
repartis sur 4 carnets (les quatre doublons de numerotation ci-dessus,
verifies a la main cellule par cellule) et 248 ADVISORY sur 207 carnets ;
par regle, 76 G7-a, 127 G7-b et 53 G7-c.

La partie « du MEME CONCEPT » de la question G7 n'est PAS mesuree ici : le
« concept » est un jugement pedagogique, pas une donnee du carnet. Une
notion mecanique de concept (titre de niveau 1 ou 2) a ete mesuree sur les
huit carnets de la selection de seance du pilote (#32488) : elle produisait
6 advisories, dont 4 dus au DECOUPAGE (un titre « Resume » ou « Exercices »
ouvre un groupe qui n'est pas un concept). L'organe rend donc l'ecart
DECIDABLE audible et laisse le judgement de concept a l'auditeur -- un
organe qui devine le concept produit des faux positifs.

Le carnet est lu tel quel ; l'organe ne modifie rien.

Usage :
    python scripts/notebook_tools/check_exercise_numbering.py NB.ipynb
    python scripts/notebook_tools/check_exercise_numbering.py NB.ipynb --json
    python scripts/notebook_tools/check_exercise_numbering.py Dossier/ --json
    python scripts/notebook_tools/check_exercise_numbering.py NB.ipynb --check
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import unicodedata
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

_TOOLS_DIR = Path(__file__).resolve().parent
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from count_exercises import (  # noqa: E402
    classify_notebook,
    count_exercises_in_notebook,
)
from check_credited_examples import is_credited_example_header  # noqa: E402
from exercises_count_decision import (  # noqa: E402
    EXERCISE_INSTANCE_EN_RE,
    EXERCISE_INSTANCE_RE,
    EXERCISE_NUMBER_RE,
    EXERCISE_SECTION_EN_RE,
    EXERCISE_SECTION_RE,
    exercise_number,
    section_header,
)

#: Titre ATX : le niveau compte les dieses, le texte est le libelle.
_ATX_RE = re.compile(r"^\s{0,3}(#{1,6})\s+(.*)$")

#: Un titre d'EXEMPLE (guide, corrige, resolu) : « Exemple 1 », « Exemple guide ».
#: Le mot doit COMMENCER le titre : « Exercice 2 (variation) : ... l'ordre des
#: exemples ? » PARLE d'exemples sans en etre un (mesure : SL-01, ou l'enonce
#: 2 etait pris pour un exemple et disparait de la numerotation).
_EXAMPLE_TITLE_RE = re.compile(
    r"^[^\w]*(?:\d+[.)]\s*)?exemples?\b", re.IGNORECASE
)

#: Le numero porte par un titre d'EXEMPLE DIGERE (« Exemple guide 3 »,
#: « Exemple resolu 3 »). Un exercice resolu devient un exemple guide en
#: GARDANT son numero : le numero est donc PRESENT, mais consomme (mesure :
#: SL-01, ou les numeros 3 et 5 n'existent que comme exemples guides). La
#: mention de DIGESTION est exigee : un « Exemple 1 » illustratif n'est pas
#: un exercice consomme.
_EXAMPLE_NUMBER_RE = re.compile(
    r"\bexemples?\s+(?:guide|corrig[eé]e?s?|r[eé]solu[e]?s?)\s*(\d+)\b",
    re.IGNORECASE,
)

#: Un titre de BILAN : il clot un groupe, il n'en ouvre pas un.
_SUMMARY_TITLE_RE = re.compile(
    r"\b(resume|resumé|conclusion|synthese|synthèse|bilan|"
    r"pour conclure|points cles|points clés)\b",
    re.IGNORECASE,
)

#: Un titre en gras (« **Exemple 1** ») porte aussi l'exemple.
_BOLD_TITLE_RE = re.compile(r"^\s*\*\*\s*(.+?)\s*\*\*\s*:?\s*$")

#: Le mot d'exercice, au singulier (ANNONCE un exercice) ou au pluriel
#: (ouvre une SECTION d'exercices, qui n'en est pas un).
_SINGULAR_EXERCISE_RE = re.compile(r"\b(exercice|exercise)\b", re.IGNORECASE)
_PLURAL_EXERCISE_RE = re.compile(r"\b(exercices|exercises)\b", re.IGNORECASE)

#: Un titre qui PARLE D'un exercice deja annonce ne l'ANNONCE pas :
#: « Verification de l'exercice 1 », « Correction de l'exercice 2 ». Le
#: numero y est une REFERENCE, pas une declaration : les compter
#: produirait un faux « numero duplique ».
_NON_ANNOUNCING_RE = re.compile(
    r"\b(verification|verifications|correction|corrections|corrige|corriges|"
    r"solution|solutions|reponse|reponses|indice|indices|retour|"
    r"variante|variantes|commentaire|commentaires)\b",
    re.IGNORECASE,
)

#: Un TITRE annonce un exercice s'il COMMENCE par le mot d'exercice (apres
#: les marqueurs de mise en forme et un numero de section). Un titre qui le
#: mentionne plus loin est une REFERENCE : « Indication pour l'exercice 1 »,
#: « le guide de l'exercice 2 » parlent d'un exercice deja annonce, ils n'en
#: declarent pas un nouveau (mesure : ChoixSocial-08, MLC-03b).
_TITLE_EXERCISE_START_RE = re.compile(
    r"^[^\w]*(?:\d+[.)]\s*)?(?:exercice|exercise)\b", re.IGNORECASE
)

#: Un enonce porte la mention « resolu » / « corrige » : c'est la VERSION
#: RESOLUE d'un exercice deja annonce, pas une nouvelle declaration
#: (mesure : 03-Aspire-Observabilite, ou le meme exercice 4 est repris en
#: version resolue apres le stub).
_RESOLVED_MARKER_RE = re.compile(
    r"\b(resolu|resolue|resolus|resolues|corrige|corrigee|corriges|corrigees)\b",
    re.IGNORECASE,
)

#: Un exercice RESOLU mentionne dans le CORPS d'une cellule d'exemple
#: (« *Exercice 1 resolu dans la PR #22688 et repris ici comme exemple
#: guide.* ») : le numero est porte par l'exemple, mais dans le texte,
#: sous un titre sans numero (mesure : Search-01, cellules 37, 42, 45).
#: La mention doit lier le numero au marqueur de resolution dans la
#: meme phrase : une simple reference (« l'exercice 3, vu plus haut »)
#: ne porte rien.
_RESOLVED_EXERCISE_IN_BODY_RE = re.compile(
    r"\bexercic(?:e|es)\s*([-+]?\d+[a-z]?)\b[^.\n]{0,60}?"
    r"\b(resolu|resolue|resolus|resolues|corrige|corrigee|corriges|"
    r"corrigees)\b",
    re.IGNORECASE,
)

#: Le numero COMPLET d'un exercice. Le numero canonique
#: (``exercise_number``) ne capture que la partie entiere : « Exercice 1.1 »
#: y vaut « 1 », ce qui confond deux exercices distincts (mesure :
#: QC-Py-26, ou 1.1 et 1.2 sont vus comme deux « exercice 1 »).
_EXERCISE_FULL_NUMBER_RE = re.compile(
    r"\b(?:exercic(?:e|es)|exercises?)\s*([-+]?\d+(?:\.\d+)*[a-z]?)",
    re.IGNORECASE,
)


def _full_number(text: str) -> str | None:
    """Le numero complet d'un exercice (« 1 », « 1.1 », « 3b »)."""
    match = _EXERCISE_FULL_NUMBER_RE.search(text)
    if not match:
        return None
    return match.group(1).lstrip("-+").lower()

#: Le premier commentaire (ou la premiere ligne de docstring) d'une cellule
#: de code.
_COMMENT_LINE_RE = re.compile(r"^\s*(?:#|//|<!--)\s*(.*)$")

#: Un commentaire (ou un titre) qui COMMENCE par le mot d'exercice : il
#: DECLARE un exercice ; celui qui ne fait que le mentionner y fait
#: reference. Une decoration de tete (« # --- Exercice 2 : ... ») est
#: toleree : le lecteur y voit une declaration (mesure : Search-03, ou les
#: exercices 2 a 4 n'existent que par ce commentaire).
_LEADING_EXERCISE_WORD_RE = re.compile(
    r"^[-=*_\s]*(?:\d+[.)]\s*)?(?:exercice|exercise)\b"
)

#: Un stub qui porte une mention de supplement : c'est un ENCORE, pas le
#: stub perime de son en-tete.
_SUPPLEMENTARY_RE = re.compile(
    r"\b(supplementaire|supplementaires?|bonus|variante|variantes|bis|"
    r"extension|complementaire)\b",
    re.IGNORECASE,
)

#: Une marque qui rend un titre REFERENCE a un exercice deja annonce, quand
#: elle suit immediatement le numero (« Exercice 3 (suite) »).
_CONTINUATION_REF_RE = re.compile(
    r"^\s*[\(\[]?\s*(suite|bis|variante|continuation|reprise)\b"
)

#: Une marque de RENVOI EN AVANT : le titre annonce un exercice qui est
#: enonce PLUS BAS (« Exercice 2 (place plus bas dans cette Partie 4) »).
#: Ce titre ne DECLARE donc pas cet exercice : il y renvoie. Sans cette
#: regle, le renvoi et l'enonce reel formeraient un faux doublon (mesure :
#: QC-Py-22).
_FORWARD_POINTER_RE = re.compile(
    r"^\s*[\(\[]?\s*(?:plac[eé]e?|ci-dessous|plus bas|plus loin|"
    r"renvoy[eé]e?|d[eé]taill[eé]e?|voir)\b",
    re.IGNORECASE,
)

#: Un titre de section de CORRIGES : la zone ou les exercices re-annonces
#: sont digeres. Le mot peut COMMENCER le titre (« ## 8. Corriges des
#: exercices ») ou le precede (« Annexe — solutions des exercices »).
_CORRECTION_SECTION_RE = re.compile(
    r"^\s*\d+[.)]?\s*(corriges?|corrigee?s?|solutions?|resolution|"
    r"reponses?|corrige)\b"
    r"|(corrig\w*|solution\w*|resolution\w*|reponse\w*)\b[^.]{0,40}"
    r"\b(exercices?|exercises?)\b",
    re.IGNORECASE,
)

#: Severites : l'ERROR est objective (un trou de numerotation), l'ADVISORY est
#: une convention de redaction (l'absence d'exemple guide).
ERROR = "ERROR"
ADVISORY = "ADVISORY"


@dataclass
class ExerciseRecord:
    """Un exercice detecte, avec sa preuve et son groupe de concept."""

    cell_index: int
    cell_type: str
    number: str | None
    group: int
    group_title: str
    title: str


@dataclass
class Finding:
    """Un ecart mesure, avec la cellule qui le porte."""

    rule: str
    severity: str
    cell_index: int | None
    message: str


@dataclass
class NotebookReport:
    """Le verdict de l'organe sur UN carnet."""

    path: str
    kind: str
    exercises: int = 0
    statements: int = 0
    numbered: int = 0
    variants: list[str] = field(default_factory=list)
    examples: int = 0
    groups: int = 0
    findings: list[Finding] = field(default_factory=list)
    error: str = ""

    @property
    def errors(self) -> list[Finding]:
        return [f for f in self.findings if f.severity == ERROR]

    @property
    def advisories(self) -> list[Finding]:
        return [f for f in self.findings if f.severity == ADVISORY]


# ---------------------------------------------------------------------------
# Le parcours des cellules : groupes de concept et exemples guides.
# ---------------------------------------------------------------------------


def _cell_source(cell: dict) -> str:
    source = cell.get("source", [])
    if isinstance(source, str):
        return source
    return "".join(source)


def _strip_accents(text: str) -> str:
    """Le texte sans ses accents.

    Les titres francais sont accentues (« Verification de l'exercice 2 ») :
    sans cette normalisation, le motif ne les verrait pas.
    """
    decomposed = unicodedata.normalize("NFKD", text)
    return "".join(ch for ch in decomposed if not unicodedata.combining(ch))


#: Une clôture de code : son contenu n'est PAS du markdown (les
#: commentaires Python « # Faire : » y ressemble a des titres).
_FENCE_RE = re.compile(r"^\s*(```+|~~~+)")


def _strip_fenced_code(source: str) -> str:
    """La source sans les blocs de code clôtures.

    Un commentaire de code dans un bloc ```` ``` ```` (« # Au lieu de : »)
    ressemble a un titre ATX de niveau 1 : sans ce filtre, il ouvre un
    groupe fantome (mesure : RL-06, ou le groupe s'appelait « Faire : »).
    """
    kept: list[str] = []
    fence: str | None = None
    for line in source.split("\n"):
        match = _FENCE_RE.match(line)
        if fence is not None:
            if match and match.group(1)[0] == fence[0]:
                fence = None
            continue
        if match:
            fence = match.group(1)
            continue
        kept.append(line)
    return "\n".join(kept)


def _atx_titles(source: str) -> list[tuple[int, str]]:
    """Titres ATX d'une cellule markdown : ``(niveau, texte)`` dans l'ordre."""
    out: list[tuple[int, str]] = []
    for line in _strip_fenced_code(source).split("\n"):
        m = _ATX_RE.match(line)
        if m:
            out.append((len(m.group(1)), m.group(2).strip()))
    return out


def _bold_titles(source: str) -> list[str]:
    """Titres en gras d'une cellule markdown (« **Exemple 1** »)."""
    out: list[str] = []
    for line in _strip_fenced_code(source).split("\n"):
        m = _BOLD_TITLE_RE.match(line)
        if m:
            out.append(m.group(1).strip())
    return out


def _is_exercise_instance_title(text: str) -> bool:
    """Vrai pour un titre qui nomme UN exercice (singulier)."""
    return bool(
        EXERCISE_INSTANCE_RE.search(text) or EXERCISE_INSTANCE_EN_RE.search(text)
    )


def _is_exercise_section_title(text: str) -> bool:
    """Vrai pour un titre de SECTION d'exercices (pluriel seul).

    ``## 9. Exercices`` regroupe des exercices sans en etre un : il ne doit
    pas couper un groupe de concept.
    """
    has_plural = bool(
        EXERCISE_SECTION_RE.search(text) or EXERCISE_SECTION_EN_RE.search(text)
    )
    return has_plural and not _is_exercise_instance_title(text)


def _is_example_title(text: str) -> bool:
    """Vrai pour un titre d'EXEMPLE (« Exemple 1 », « Exemple guide »).

    Le mot « exemple » doit COMMENCER le titre : un enonce qui PARLE
    d'exemples (« Exercice 2 : ... l'ordre des exemples ? ») n'est pas un
    exemple (mesure : SL-01).
    """
    return bool(_EXAMPLE_TITLE_RE.match(_strip_accents(text)))


def _example_number(text: str) -> str | None:
    """Le numero porte par un titre d'exemple guide (« Exemple guide 3 »).

    Un titre peut aussi porter le numero via le mot d'exercice
    (« Exemple guide — Exercice 2 : ... ») : le numero est alors celui
    de l'ancien exercice digere (mesure : PyMC-04, exemples guides 2 et
    3 sous cette forme).
    """
    match = _EXAMPLE_NUMBER_RE.search(_strip_accents(text))
    if match:
        return match.group(1)
    return _full_number(text)


def _is_correction_section(text: str) -> bool:
    """Vrai pour un titre de section de CORRIGES.

    Les corriges reprennent les titres des exercices qu'ils corrigent :
    les numeros qui y sont re-annonces sont DIGERES, pas de nouvelles
    declarations (mesure : Lean-06, section 8 ; SL-01b, « Annexe —
    solutions des exercices »). Un titre qui nomme LUI-MEME un exercice
    (« Exercice 3 : solution attendue ») n'est pas une section de
    corriges : il declare un exercice.
    """
    if _is_exercise_instance_title(text):
        return False
    normalized = _strip_accents(text).lower()
    return bool(_CORRECTION_SECTION_RE.search(normalized))


@dataclass
class _CellWalk:
    """Ce que le parcours des cellules sait a l'instant T."""

    group: int = 0
    group_title: str = "(racine)"
    examples_in_group: dict[int, int] = field(default_factory=dict)
    example_cells: list[int] = field(default_factory=list)
    group_at_cell: dict[int, int] = field(default_factory=dict)
    group_title_at_cell: dict[int, str] = field(default_factory=dict)
    digested_at_cell: dict[int, bool] = field(default_factory=dict)
    digested: bool = False


def _walk_cells(cells: list[dict]) -> _CellWalk:
    """Parcourt les cellules et attribue a chacune son groupe de concept.

    Un groupe s'ouvre sur un titre de niveau 1 ou 2 qui n'est ni un exercice,
    ni une section d'exercices, ni un exemple, ni un titre de BILAN (« Resume »,
    « Conclusion ») : un bilan clot un groupe, il n'en ouvre pas un. Les
    exemples marquent leur groupe sans l'ouvrir.

    Une section de CORRIGES (« ## 8. Corriges des exercices ») ouvre une
    zone DIGEREE : les exercices qui y sont re-annonces sont les corriges
    de ceux d'avant, pas de nouveaux exercices (mesure : Lean-06, ou les
    corriges reprennent les titres « Exercice 1 », « Exercice 2 » ...).
    """
    walk = _CellWalk()
    for idx, cell in enumerate(cells):
        walk.group_at_cell[idx] = walk.group
        walk.group_title_at_cell[idx] = walk.group_title
        if cell.get("cell_type") != "markdown":
            walk.digested_at_cell[idx] = walk.digested
            continue
        source = _cell_source(cell)
        atx = _atx_titles(source)
        bold = _bold_titles(source)
        titles = atx + [(0, text) for text in bold]
        # Une cellule qui OUVRE une section de corriges en fait elle-meme
        # partie : elle peut lister les exercices qu'elle corrige.
        opens_correction = any(_is_correction_section(text) for _, text in titles)
        walk.digested_at_cell[idx] = walk.digested or opens_correction
        for level, text in atx:
            if not text:
                continue
            if _is_example_title(text):
                walk.examples_in_group[walk.group] = (
                    walk.examples_in_group.get(walk.group, 0) + 1
                )
                walk.example_cells.append(idx)
                continue
            if _is_correction_section(text):
                walk.digested = True
                continue
            if _is_exercise_instance_title(text) or _is_exercise_section_title(text):
                continue
            if _SUMMARY_TITLE_RE.search(text):
                continue
            if level <= 2:
                walk.digested = False
                walk.group += 1
                walk.group_title = text
                walk.group_at_cell[idx] = walk.group
                walk.group_title_at_cell[idx] = text
        # Un titre en GRAS (« **Exemple 1** ») marque un exemple, il
        # n'ouvre pas un groupe de concept : c'est une mise en forme, pas
        # un plan (mesure : 03-Aspire-Observabilite, ou « **Important** :
        # ... » ouvrait un groupe fantome).
        for text in bold:
            if text and _is_example_title(text):
                walk.examples_in_group[walk.group] = (
                    walk.examples_in_group.get(walk.group, 0) + 1
                )
                walk.example_cells.append(idx)
    return walk


def _governing_header(cells: list[dict], idx: int) -> dict | None:
    """Le titre qui regit une cellule : elle-meme si elle est markdown."""
    if cells[idx].get("cell_type") == "markdown":
        return cells[idx]
    return section_header(cells, idx)


def _is_example_header_cell(header: dict | None) -> bool:
    """Vrai si le titre regitant la cellule est un titre d'EXEMPLE."""
    if header is None:
        return False
    source = _cell_source(header)
    titles = [text for _level, text in _atx_titles(source)]
    titles.extend(_bold_titles(source))
    if any(_is_example_title(text) for text in titles):
        return True
    return is_credited_example_header(header)


def _announces_exercise(text: str) -> tuple[bool, int]:
    """Ce texte annonce-t-il UN exercice ? ``(annonce, position du mot)``.

    Le pluriel ouvre une SECTION d'exercices (« ## 6. Exercices ») qui
    n'en est pas un : c'est le PREMIER mot d'exercice rencontre qui
    tranche.
    """
    singular = _SINGULAR_EXERCISE_RE.search(text)
    plural = _PLURAL_EXERCISE_RE.search(text)
    if singular is None:
        return False, -1
    if plural is not None and plural.start() < singular.start():
        return False, -1
    return True, singular.start()


def _statement_title(text: str) -> bool:
    """Vrai si ce titre ANNONCE un exercice.

    Sont exclus : les titres de section d'exercices (pluriel) et les
    titres qui parlent D'un exercice deja annonce (« Verification de
    l'exercice 1 », « Indication pour l'exercice 2 », « le guide de
    l'exercice 3 ») -- le numero y est une reference, pas une
    declaration. Le titre doit donc COMMENCER par le mot d'exercice.
    La comparaison se fait sur le texte SANS ACCENT : « Verification »
    doit etre lu comme « Verification ».
    """
    announces, position = _announces_exercise(text)
    if not announces:
        return False
    prefix = _strip_accents(text[:position]).lower()
    if _NON_ANNOUNCING_RE.search(prefix):
        return False
    return bool(_TITLE_EXERCISE_START_RE.match(_strip_accents(text)))


def _leading_text(source: str) -> str:
    """Le premier commentaire (ou la premiere ligne de docstring)."""
    for line in source.split("\n"):
        stripped = line.strip()
        if not stripped:
            continue
        m = _COMMENT_LINE_RE.match(line)
        if m:
            return m.group(1).strip()
        for quote in ('"""', "'''"):
            if stripped.startswith(quote):
                return stripped[len(quote):].strip()
        return ""
    return ""


def _starts_with_exercise_word(text: str) -> bool:
    """Vrai si le texte COMMENCE par le mot d'exercice.

    Un commentaire de tete qui commence par le mot d'exercice ANNONCE un
    exercice ; un commentaire qui le mentionne au milieu (« cf. l'exercice
    2 ci-dessus ») est une REFERENCE. Un numero de tete (« 3. Exercice »)
    est tolere.
    """
    normalized = _strip_accents(text).lower().strip()
    return bool(_LEADING_EXERCISE_WORD_RE.match(normalized))


def _leading_exercise_comment(source: str) -> str:
    """Le premier commentaire qui ANNONCE un exercice.

    Le commentaire doit COMMENCER par le mot d'exercice : un commentaire
    qui le mentionne en courant (« cf. l'exercice 2 ») est une reference.
    Le commentaire n'a pas besoin d'etre la premiere ligne de la cellule
    (mesure : Dynamics-06, cellule 26, ou `using System;` precede
    l'en-tete de l'exercice).
    """
    for line in source.split("\n"):
        m = _COMMENT_LINE_RE.match(line)
        if not m:
            continue
        text = m.group(1).strip()
        if _announces_exercise(text)[0] and _starts_with_exercise_word(text):
            return text
    return ""


def _is_forward_pointer(text: str) -> bool:
    """Vrai si le titre RENVOIE a un exercice enonce plus bas.

    « Exercice 2 (place plus bas dans cette Partie 4) » ne DECLARE pas
    l'exercice 2 : il y renvoie. Sans cette regle, le renvoi et l'enonce
    reel seraient comptes deux fois (mesure : QC-Py-22).
    """
    match = _EXERCISE_FULL_NUMBER_RE.search(text)
    if match is None:
        return False
    tail = _strip_accents(text[match.end():])
    return bool(_FORWARD_POINTER_RE.match(tail))


def _is_continuation_reference(text: str) -> bool:
    """Vrai si le titre REFERENCE un exercice deja annonce.

    « Exercice 3 (suite) : ... » reprend l'exercice 3 : ce n'est pas une
    nouvelle declaration, et son numero ne doit pas compter comme un
    doublon. La marque doit suivre IMMEDIATEMENT le numero ; un titre
    dont le sujet porte le mot (« Exercice 1 : Variante du Dilemme du
    Prisonnier ») reste une declaration.
    """
    match = _EXERCISE_FULL_NUMBER_RE.search(text)
    if match is None:
        return False
    tail = _strip_accents(text[match.end():]).lower()
    return bool(_CONTINUATION_REF_RE.match(tail))


def _index_of(cells: list[dict], cell: dict | None) -> int | None:
    """L'index de la cellule dans la liste (identite, pas egalite)."""
    if cell is None:
        return None
    for idx, candidate in enumerate(cells):
        if candidate is cell:
            return idx
    return None


def _header_exercise_number(header: dict | None) -> str | None:
    """Le numero d'exercice annonce par un titre, s'il en annonce un."""
    numbers = _header_exercise_numbers(header)
    if not numbers:
        return None
    return _header_first_number(header)


def _header_first_number(header: dict | None) -> str | None:
    """Le numero du PREMIER titre qui annonce un exercice dans la cellule
    d'en-tete (None si ce premier titre ne porte pas de numero)."""
    titles = _header_statement_titles(header)
    if not titles:
        return None
    return _full_number(titles[0])


def _header_statement_titles(header: dict | None) -> list[str]:
    """Les titres de la cellule d'en-tete qui ANNONCENT un exercice."""
    if header is None or header.get("cell_type") != "markdown":
        return []
    source = _cell_source(header)
    atx = [text for _level, text in _atx_titles(source)]
    bold = _bold_titles(source)
    titles = [text for text in atx if _statement_title(text)]
    # Un titre en gras n'annonce un exercice que s'il est SEUL dans sa
    # cellule : une cellule qui porte deja un titre ATX et qui reprend les
    # exercices en gras est un SOMMAIRE (mesure : PyDS-02, ou la section
    # « Exercices fondamentaux » liste les exercices avant de les enoncer).
    if not atx:
        titles = [text for text in bold if _statement_title(text)]
    return titles


def _header_exercise_numbers(header: dict | None) -> set[str]:
    """Les numeros d'exercices declares par la cellule d'en-tete.

    Une cellule peut regrouper PLUSIEURS enonces (mesure : MGS-07b, ou la
    section « Exercices » enonce les trois exercices du carnet) : le stub
    qui suit appartient alors a l'un d'eux, et son numero ne CONTREDIT pas
    l'en-tete.
    """
    numbers: set[str] = set()
    for text in _header_statement_titles(header):
        number = _full_number(text)
        if number is not None:
            numbers.add(number)
    return numbers


def _exercise_statements(
    cells: list[dict],
) -> tuple[list[ExerciseRecord], set[str], list[Finding]]:
    """Les ENONCES d'exercices que le lecteur voit, les DIGERES, les CONTRADICTS.

    Un enonce est une cellule qui NOMME un exercice :

    * une cellule markdown dont un titre (ATX ou gras) annonce un
      exercice ;
    * une cellule de code dont un commentaire de TETE annonce un
      exercice (le commentaire doit COMMENCER par le mot d'exercice : un
      commentaire qui le mentionne en courant n'est qu'une reference).

    Les enonces places SOUS un titre d'exemple sont DIGERES : la
    convention de labelling (`.claude/rules/exercise-example-labeling.md`)
    prevoit qu'un exercice resolu devienne un « Exemple guide » en
    gardant son en-tete d'origine. Le numero est alors PRESENT mais
    consomme : la numerotation visible repart a 2, legitimement.
    L'organe distingue donc un numero MANQUANT (un trou) d'un numero
    DIGERE.

    Un stub qui annonce un numero DIFFERENT de celui de son en-tete
    CONTRADIT l'en-tete (mesure : GameTheory-03e, en-tete « Exercice 4 »
    suivi du stub « # Exercice 1 -- le mur du pas »). L'organe le signale
    (regle G7-c) et l'ecarte de la suite : son numero n'est pas un
    nouvel exercice, c'est un numero perime. Un stub qui porte une
    mention de supplement (« Exercice 2 (supplementaire) ») est en
    revanche un ENCORE : il reste dans la suite, et c'est la regle de
    continuite qui signalera le numero repete.
    """
    walk = _walk_cells(cells)
    records: list[ExerciseRecord] = []
    explained: set[str] = set()
    example_numbers: set[str] = set()
    contradictions: list[Finding] = []

    for idx, cell in enumerate(cells):
        cell_type = cell.get("cell_type")
        source = _cell_source(cell)
        titles_in_cell: list[str] = []
        if cell_type == "markdown":
            atx = [text for _level, text in _atx_titles(source)]
            bold = _bold_titles(source)
            # Un « Exemple guide N » PORTE le numero de l'exercice qu'il
            # digere : le numero est PRESENT, mais consomme (la convention
            # de labelling garde le numero d'origine). Il ne peut donc pas
            # expliquer un HOLE interieur que si aucun enonce ne porte ce
            # numero (mesure : SL-01, ou les numeros 3 et 5 n'existent que
            # comme exemples guides).
            for text in atx + bold:
                if _is_example_title(text):
                    number = _example_number(text)
                    if number is not None:
                        example_numbers.add(number)
            if any(_is_example_title(text) for text in atx + bold):
                # Un titre d'exemple SANS numero peut porter celui de
                # l'exercice resolu dans le CORPS de la cellule
                # (« Exercice N resolu ... repris ici comme exemple
                # guide ») : le numero est present, mais consomme.
                for match in _RESOLVED_EXERCISE_IN_BODY_RE.finditer(
                    _strip_accents(source)
                ):
                    example_numbers.add(match.group(1).lstrip("-+").lower())
            titles_in_cell = [t for t in atx if _statement_title(t)]
            if not titles_in_cell and not atx:
                # Un titre en gras n'annonce un exercice que s'il est SEUL
                # dans sa cellule : sinon la cellule est un SOMMAIRE, qui
                # REPERE les exercices sans les declarer (mesure : PyDS-02,
                # SW-11, 01-2-Generation-Image-API).
                titles_in_cell = [t for t in bold if _statement_title(t)]
        elif cell_type == "code":
            comment = _leading_exercise_comment(source)
            if comment:
                titles_in_cell = [comment]
        else:
            continue
        if not titles_in_cell:
            continue

        # Une cellule peut PORTER plusieurs exercices : les enonces d'une
        # meme cellule sont souvent regroupes (mesure : RL-06, ou les
        # enonces 1, 2 et 3 sont trois titres de la meme cellule).
        for title in titles_in_cell:
            if _is_continuation_reference(title):
                # « Exercice 3 (suite) » : ce titre REPREND un exercice deja
                # annonce, il n'en declare pas un nouveau.
                continue

            if _is_forward_pointer(title):
                # « Exercice 2 (place plus bas dans cette Partie 4) » : ce
                # titre RENVOIE a l'exercice enonce plus bas, il ne le
                # declare pas (mesure : QC-Py-22).
                continue

            if _RESOLVED_MARKER_RE.search(_strip_accents(title)):
                # « Exercice 4, resolu » : c'est la VERSION RESOLUE d'un
                # exercice deja annonce, pas une seconde declaration.
                resolved_number = _full_number(title) or exercise_number(title)
                if resolved_number is not None:
                    explained.add(resolved_number)
                continue

            number = _full_number(title) or exercise_number(title)
            header = _governing_header(cells, idx)
            header_number = _header_exercise_number(header)
            header_numbers = _header_exercise_numbers(header)
            if number is None and cell_type == "code":
                number = header_number

            if _is_example_header_cell(header):
                if number is not None:
                    explained.add(number)
                continue

            if walk.digested_at_cell.get(idx, False):
                # Section de corriges : l'exercice y est re-annonce, il n'est
                # pas declare une seconde fois.
                if number is not None:
                    explained.add(number)
                continue

            if (
                cell_type == "code"
                and header_number is not None
                and number is not None
                and header_number != number
                and number not in header_numbers
                and not _SUPPLEMENTARY_RE.search(title)
            ):
                header_index = _index_of(cells, header)
                if header_index is not None and idx - header_index <= 3:
                    contradictions.append(
                        Finding(
                            rule="G7-c",
                            severity=ADVISORY,
                            cell_index=idx,
                            message=(
                                f"le stub annonce l'exercice {number} alors que son "
                                f"en-tete (cellule {header_index}) annonce l'exercice "
                                f"{header_number} : les deux lectures ne concordent "
                                f"pas (stub perime, ou reference a un autre "
                                f"exercice ?)"
                            ),
                        )
                    )
                    # Le stub appartient a son en-tete : son numero perime n'entre
                    # pas dans la suite, sinon la contradiction creerait un trou
                    # factice.
                    number = header_number

            records.append(
                ExerciseRecord(
                    cell_index=idx,
                    cell_type=cell_type,
                    number=number,
                    group=walk.group_at_cell.get(idx, 0),
                    group_title=walk.group_title_at_cell.get(idx, "(racine)"),
                    title=title[:120],
                )
            )
    return records, explained, example_numbers, contradictions


def _merge_records(records: list[ExerciseRecord]) -> list[ExerciseRecord]:
    """Fusionne l'en-tete d'un exercice et son stub : un seul exercice.

    L'en-tete (« ## Exercice 2 ») et son stub (« # Exercice 2 : ... ») sont
    deux occurrences d'un meme exercice, pas un doublon. Le stub est
    rattache au TITRE qui le precede dans le meme CONCEPT -- meme s'il en
    est eloigne (mesure : FT-00b, ou les trois titres d'exercices sont
    groupes et les trois stubs viennent onze cellules plus loin). Deux
    TITRES de meme numero ne sont jamais fusionnes : ils restent un
    doublon reel.

    Deux CELLULES DE CODE de meme numero sont de meme : une cellule de
    code n'est jamais une DECLARATION, c'est une implementation. Le stub
    et la « demonstration attendue » qui suit portent le meme numero
    d'exercice (mesure : Argumentation-02b, cellules 16-17 et 19-20) :
    c'est un seul exercice en deux cellules.
    """
    merged: list[ExerciseRecord] = []
    anchors: dict[tuple[int, str], int] = {}
    code_anchors: dict[tuple[int, str], int] = {}
    for record in sorted(records, key=lambda r: r.cell_index):
        if record.cell_type == "code" and record.number is not None:
            key = (record.group, record.number)
            if key in anchors or key in code_anchors:
                continue
            code_anchors[key] = record.cell_index
        merged.append(record)
        if record.cell_type == "markdown" and record.number is not None:
            anchors[(record.group, record.number)] = record.cell_index
    return merged


def _base_number(number: str) -> int | None:
    """Le numero de BASE d'une numerotation (« 1b » -> 1, « 1.1 » -> None).

    Un suffixe LETTRE marque une variante du meme exercice
    (« Exercice 1b » est la suite de l'exercice 1, pas une autre serie) :
    pour la CONTINUITE, il compte comme son numero de base. Un numero
    DECIMAL (« 1.1 ») est une autre serie (mesure : QC-Py-26) et ne
    rentre pas dans la suite entiere.
    """
    if re.fullmatch(r"\d+[a-z]?", number):
        return int(re.match(r"\d+", number).group())
    return None


def _is_restart(previous_number: str | None, number: str | None) -> bool:
    """La numerotation REDESCEND-t-elle ?

    Une serie d'exercices peut recommencer a 1 au milieu d'un carnet
    (les parties d'un meme notebook renumerotent chacune leurs
    exercices). Les numeros vus avant la descente ne sont alors pas des
    doublons.
    """
    if previous_number is None or number is None:
        return False
    previous_base = _base_number(previous_number)
    current_base = _base_number(number)
    if previous_base is None or current_base is None:
        return False
    return current_base < previous_base


def _check_continuity(
    records: list[ExerciseRecord],
    explained: set[str],
    example_numbers: set[str] | None = None,
) -> list[Finding]:
    """Regle G7-a : la numerotation repart a 1 et ne saute aucun nombre.

    Un numero MANQUANT n'est un trou que s'il n'est pas DIGERE (present
    dans un exemple guide) : voir ``_explained_numbers``.

    Un numero porte par un « Exemple guide N » rend le numero PRESENT mais
    consomme : il excuse donc un TROU INTERIEUR (entre deux enonces d'un
    meme concept), le trou ENTRE concepts, et l'advisory « la numerotation
    ne repart pas a 1 » (mesure : Z3-01b, exemples guides 1, 2, 3 puis
    exercice 4 ; le lecteur voit la serie complete, les numeros manquants
    ont ete digeres en exemples). Pour le premier exercice numerote
    seulement, un numero qui apparait plus loin dans le carnet n'est
    jamais « absent » non plus (mesure : CSP-07-Soft-CSharp, exercice 4
    en cellule 34, exercice 1 en cellule 36).
    """
    consumed = explained | (example_numbers or set())
    findings: list[Finding] = []
    all_numbered = [r for r in records if r.number is not None]
    # La CONTINUITE se lit sur les numeros ENTIERS et leurs variantes
    # a suffixe lettre (« Exercice 1b » compte comme le 1) : une
    # numerotation decimale (« Exercice 1.1 », « Exercice 1.2 ») est
    # une autre serie, pas une suite manquant (mesure : QC-Py-26) ;
    # « Exercice 1b » est la variante du 1 (mesure : App-05).
    numbered = [r for r in all_numbered if _base_number(r.number) is not None]

    # Les DOUBLONS se lisent sur TOUS les numeros, decimaux compris.
    seen_in_group: dict[int, dict[str, int]] = {}
    previous_seen: ExerciseRecord | None = None
    for current in all_numbered:
        if (
            previous_seen is not None
            and current.number == previous_seen.number
            and previous_seen.cell_type != current.cell_type
            and current.cell_index - previous_seen.cell_index <= 3
        ):
            # En-tete et stub du meme exercice : une seule occurrence.
            previous_seen = current
            continue
        if previous_seen is not None and _is_restart(previous_seen.number, current.number):
            # La numerotation REDESCEND : une serie nouvelle commence, les
            # numeros deja vus ne sont plus des doublons (mesure :
            # 06-Meal_Planner, dont les parties B et C renumerotent leurs
            # exercices a partir de 1).
            seen_in_group.pop(current.group, None)
        seen = seen_in_group.setdefault(current.group, {})
        if current.number in seen:
            first_cell = seen[current.number]
            findings.append(
                Finding(
                    rule="G7-a",
                    severity=ERROR,
                    cell_index=current.cell_index,
                    message=(
                        f"numero d'exercice duplique : l'exercice "
                        f"{current.number} apparait deux fois dans le concept "
                        f"« {current.group_title} » (cellules {first_cell} et "
                        f"{current.cell_index})"
                    ),
                )
            )
        else:
            seen[current.number] = current.cell_index
        previous_seen = current

    if not numbered:
        return findings

    first = numbered[0]
    unnumbered_before = any(
        r.number is None and r.cell_index < first.cell_index for r in records
    )
    # Un numero porte par un exemple guide est present (consomme) ; un
    # numero qui apparait plus loin dans le carnet existe aussi : seul
    # reste « absent » celui qui n'existe ni en exemple ni en exercice.
    present = {str(_base_number(r.number)) for r in numbered}
    missing_before = [
        str(n)
        for n in range(1, _base_number(first.number))
        if str(n) not in consumed and str(n) not in present
    ]
    if _base_number(first.number) != 1 and not unnumbered_before and missing_before:
        findings.append(
            Finding(
                rule="G7-a",
                severity=ADVISORY,
                cell_index=first.cell_index,
                message=(
                    f"la numerotation des exercices ne repart pas a 1 "
                    f"(premier exercice numerote : {first.number}, cellule "
                    f"{first.cell_index}, groupe « {first.group_title} » ; "
                    f"numero(s) absent(s) : {', '.join(missing_before)}) -- "
                    f"legitime dans une serie qui continue la numerotation "
                    f"d'un carnet precedent"
                ),
            )
        )

    previous: ExerciseRecord | None = None
    for current in numbered:
        if (
            previous is not None
            and current.number == previous.number
            and previous.cell_type != current.cell_type
            and current.cell_index - previous.cell_index <= 3
        ):
            # En-tete et stub du meme exercice : une seule occurrence.
            continue
        if previous is not None:
            expected = _base_number(previous.number) + 1
            actual = _base_number(current.number)
            if current.group == previous.group:
                if actual != expected:
                    missing = [
                        str(n) for n in range(expected, actual)
                        if str(n) not in consumed
                    ]
                    if missing:
                        findings.append(
                            Finding(
                                rule="G7-a",
                                severity=ERROR,
                                cell_index=current.cell_index,
                                message=(
                                    f"trou de numerotation : l'exercice "
                                    f"{previous.number} est suivi de l'exercice "
                                    f"{current.number} (attendu {expected}), meme "
                                    f"concept « {current.group_title} » ; "
                                    f"numero(s) absent(s) : {', '.join(missing)} "
                                    f"(cellule {current.cell_index})"
                                ),
                            )
                        )
            elif actual not in (1, expected):
                missing = [
                    str(n) for n in range(expected, actual) if str(n) not in consumed
                ]
                if missing:
                    findings.append(
                        Finding(
                            rule="G7-a",
                            severity=ADVISORY,
                            cell_index=current.cell_index,
                            message=(
                                f"trou de numerotation entre concepts : l'exercice "
                                f"{previous.number} (« {previous.group_title} ») est "
                                f"suivi de l'exercice {current.number} "
                                f"(« {current.group_title} »), attendu {expected} ou "
                                f"un redemarrage a 1 ; numero(s) absent(s) : "
                                f"{', '.join(missing)} (cellule {current.cell_index}) "
                                f"-- depend de l'intention de l'auteur : une serie "
                                f"nouvelle peut reprendre la numerotation a son "
                                f"propre rythme"
                            ),
                        )
                    )
        previous = current
    return findings


def _check_examples(records: list[ExerciseRecord], walk: _CellWalk) -> list[Finding]:
    """Regle G7-b : un exemple guide precede-t-il le premier exercice ?

    L'absence TOTALE d'exemple titre n'est PAS un finding par carnet : la
    mesure sur le corpus pedagogique (2543 carnets, 2026-12-22) montre que
    1840 d'entre eux (72 %) ne titrent aucun exemple -- la convention de
    labelling « Exemple guide » n'est pas appliquee dans le corpus. Un
    finding par carnet sur cette mesure serait donc 1840 faux positifs : le
    constat est porte au niveau du corpus (dans le corps de la PR), et
    l'organe ne garde que l'ecart decidable -- l'ORDRE.
    """
    findings: list[Finding] = []
    if not walk.example_cells:
        return findings
    if not records:
        return findings
    numbered = [r for r in records if r.number is not None]
    first_exercise = numbered[0] if numbered else records[0]
    if not any(cell < first_exercise.cell_index for cell in walk.example_cells):
        findings.append(
            Finding(
                rule="G7-b",
                severity=ADVISORY,
                cell_index=first_exercise.cell_index,
                message=(
                    f"aucun exemple guide TITRE ne precede le premier exercice "
                    f"(exercice {first_exercise.number or 'non numerote'}, "
                    f"cellule {first_exercise.cell_index}) ; les exemples "
                    f"titres sont plus loin dans le carnet. Les solutions non "
                    f"titrees ne sont pas comptees comme exemples (la "
                    f"convention de labelling les nomme « Exemple guide »)"
                ),
            )
        )
    return findings


def analyse_notebook(path: Path) -> NotebookReport:
    """Analyse UN carnet et rend son verdict."""
    kind, _threshold = classify_notebook(path)
    report = NotebookReport(path=str(path), kind=kind)
    try:
        count = count_exercises_in_notebook(path)
        if count.parse_error:
            raise ValueError(count.parse_error)
        with open(path, "r", encoding="utf-8-sig") as handle:
            nb = json.load(handle)
        cells = nb.get("cells", [])
    except (ValueError, OSError, json.JSONDecodeError) as exc:
        report.error = str(exc)
        return report
    walk = _walk_cells(cells)
    records, explained, example_numbers, contradictions = _exercise_statements(cells)
    records = _merge_records(records)
    report.exercises = len(count.exercises)
    report.statements = len(records)
    report.numbered = sum(1 for r in records if r.number is not None)
    report.variants = [
        r.number for r in records if r.number is not None and not r.number.isdigit()
    ]
    report.examples = sum(walk.examples_in_group.values())
    report.groups = len({r.group for r in records})
    report.findings.extend(contradictions)
    report.findings.extend(_check_continuity(records, explained, example_numbers))
    report.findings.extend(_check_examples(records, walk))
    return report


def _collect_paths(inputs: list[str]) -> list[Path]:
    paths: list[Path] = []
    for raw in inputs:
        candidate = Path(raw)
        if candidate.is_dir():
            paths.extend(sorted(candidate.rglob("*.ipynb")))
        else:
            paths.append(candidate)
    return paths


def _render_text(reports: list[NotebookReport]) -> str:
    lines: list[str] = []
    for report in reports:
        lines.append(f"== {report.path} (genre : {report.kind})")
        if report.error:
            lines.append(f"   ERREUR DE LECTURE : {report.error}")
            continue
        lines.append(
            f"   exercices={report.exercises} enonces={report.statements} "
            f"numerotes={report.numbered} "
            f"exemples={report.examples} concepts={report.groups}"
        )
        if report.variants:
            lines.append(
                f"   variantes de numerotation hors sequence : "
                f"{', '.join(sorted(set(report.variants)))}"
            )
        if not report.findings:
            lines.append("   aucun ecart")
        for finding in report.findings:
            cell = (
                f"cellule {finding.cell_index}" if finding.cell_index is not None
                else "cellule -"
            )
            lines.append(
                f"   [{finding.severity}] {finding.rule} ({cell}) : "
                f"{finding.message}"
            )
    errors = sum(len(r.errors) for r in reports)
    advisories = sum(len(r.advisories) for r in reports)
    lines.append(
        f"-- {len(reports)} carnet(s) : {errors} ERROR, {advisories} ADVISORY"
    )
    return "\n".join(lines)


def _payload(reports: list[NotebookReport]) -> dict[str, Any]:
    return {
        "notebooks": [
            {
                "path": r.path,
                "kind": r.kind,
                "exercises": r.exercises,
                "statements": r.statements,
                "numbered": r.numbered,
                "examples": r.examples,
                "groups": r.groups,
                "variants": r.variants,
                "error": r.error,
                "findings": [asdict(f) for f in r.findings],
            }
            for r in reports
        ],
        "totals": {
            "notebooks": len(reports),
            "errors": sum(len(r.errors) for r in reports),
            "advisories": sum(len(r.advisories) for r in reports),
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "G7 de la grille d'audit pedagogique (#31402) : continuite de la "
            "numerotation des exercices et exemple guide avant l'exercice du "
            "meme concept."
        )
    )
    parser.add_argument(
        "paths", nargs="+", help="Carnets .ipynb ou dossier(s) a analyser."
    )
    parser.add_argument(
        "--json", dest="json_out", action="store_true",
        help="Sortie machine lisible.",
    )
    parser.add_argument(
        "--check", action="store_true",
        help="Sort en 1 si un ecart ERROR est mesure (les ADVISORY ne bloquent pas).",
    )
    parser.add_argument(
        "--advisory", action="store_true",
        help="Ne jamais sortir en 1 (comportement consultatif).",
    )
    args = parser.parse_args(argv)

    reports = [analyse_notebook(path) for path in _collect_paths(args.paths)]
    if args.json_out:
        print(json.dumps(_payload(reports), indent=2, ensure_ascii=False))
    else:
        print(_render_text(reports))
    if args.advisory:
        return 0
    errors = sum(len(r.errors) for r in reports)
    return 1 if (errors and args.check) else 0


if __name__ == "__main__":
    sys.exit(main())
