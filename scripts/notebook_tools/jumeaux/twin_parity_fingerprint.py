"""Empreinte structurelle d'une paire de jumeaux (#22267).

Le registre de parite (`scripts/notebook_tools/twin_pairs.d/`) atteste qu'une
paire Python/C# a ete relue « a parite ». Ce que l'attestation ne dit pas, c'est
**ce qui a change** depuis la derniere lecture : `--update` ecrit les SHAs
courants, sans dire si les deux cotes ont bouge ensemble ou si un seul cote a
bouge (forme exacte d'une rupture de parite).

Ce module fournit le discriminant manquant, purement structurel :

- `fingerprint(nb)` : une empreinte de ce qui structure le carnet (cellules,
  titres de sections, exercices, corrections, assertions, sorties) ;
- `delta(avant, apres)` : ce qu'une lecture a change sur un cote ;
- `moved(d)` : ce delta porte-t-il un changement STRUCTUREL ?
- `equivalent(d1, d2)` : deux cotes ont-ils bouge de facon comparable ?
- `side_status(changed, delta)` : l'etat d'un cote ;
- `classify(*sides)` : la classe de la variation ;
- `describe(classification, sides)` : la raison mesuree.

`changed` vaut `True` (le contenu du cote differe de celui qui est
enregistre), `False` (il y est identique), ou `None` (la mesure est
impossible : carnet illisible, ou aucune reference enregistree).

Aucune dependance git ici : le module ne fait que de l'analyse de carnets, ce
qui le rend testable isolement. Le plumbing git (lire un blob historique,
calculer les SHAs) reste dans l'organe `check_twin_parity.py`, qui l'injecte
comme module frere.
"""

from __future__ import annotations

import re
import unicodedata
from typing import Any

__all__ = [
    "fingerprint",
    "delta",
    "equivalent",
    "moved",
    "side_status",
    "classify",
    "describe",
    "COUNTERS",
    "CLASSES",
    "REFUSED_CLASSES",
    "LIMITE_DECLAREE",
]

# Compteurs compares dans un delta. Un compteur absent d'un cote vaut 0 :
# une asymetrie de couverture (le carnet C# n'a pas les memes exercices que
# le carnet Python) est un fait de conception, pas une rupture -- seule la
# DIFFERENCE de ces compteurs entre l'etat d'avant et l'etat d'apres est
# comparee d'un cote a l'autre.
COUNTERS = (
    "cells",
    "code_cells",
    "markdown_cells",
    "exercises",
    "stubs",
    "solutions",
    "asserts",
    "code_with_outputs",
)

#: Les classes de variation, de la plus calme a la plus engageante.
CLASSES = (
    "ok",
    "non-structurel",
    "indetermine",
    "non-comparable",
    "symetrique",
    "divergent",
    "asymetrique",
)

#: Classes que `--update` REFUSE d'ecrire sans raison nommee : la parite ne
#: se presume pas sur une variation asymetrique, divergente, ou illisible.
#:
#: `non-comparable` n'en fait PAS partie : c'est le cas ou le MOUVEMENT de
#: chaque cote est mesure (le contenu a bouge ou non) mais la COMPARAISON
#: structurelle est impossible (l'empreinte d'avant n'a pas pu etre relue).
#: L'asymetrie y est ecartee par construction (les deux cotes ont bouge),
#: et l'ecriture porte une raison qui le dit.
REFUSED_CLASSES = ("asymetrique", "divergent", "indetermine")

# Les carnets ecrivent indifferemment avec ou sans accents (« a completer »,
# « a compléter ») : chaque voyelle qui porte un accent est acceptee sous ses
# deux formes, pour qu'un stub n'echappe pas au compte selon la typographie.
_EXERCISE_RE = re.compile(r"exercice|exercise", re.IGNORECASE)
_STUB_RE = re.compile(r"todo|[aà] compl[eé]ter|not implemented", re.IGNORECASE)
_SOLUTION_RE = re.compile(r"solution|exemple r[eé]solu", re.IGNORECASE)
_ASSERT_RE = re.compile(r"\bassert\b|\bAssert\w*\s*\(|AssertEqual|AssertClose|AssertTrue", re.IGNORECASE)
_HEADING_RE = re.compile(r"^\s{0,3}(#{1,6})\s+(.*?)\s*#*\s*$")


def _norm_title(title: str) -> str:
    """Normalise un titre de section pour comparer deux cotes d'une paire.

    La casse, les accents et la ponctuation sont neutralises : deux jumeaux
    d'une meme serie ne titrent pas toujours leurs sections de facon
    identique ("Interpretation" / "Interprétation"), et cette difference
    typographique n'est pas une rupture de parite. L'information utile est
    l'ENSEMBLE des titres, compare section par section.
    """
    t = title.strip().lower()
    # Les accents sont retires par decomposition NFD : `isalnum()` accepte
    # les lettres accentuees, il faut donc les decomposer explicitement avant
    # de filtrer -- sinon "Interpretation" et "Interprétation" restent deux
    # titres distincts et le delta de sections les compte comme divergents.
    t = "".join(ch for ch in unicodedata.normalize("NFD", t)
                if not unicodedata.combining(ch))
    t = "".join(ch for ch in t if ch.isalnum() or ch.isspace())
    return " ".join(t.split())


def _source_of(cell: dict) -> str:
    src = cell.get("source", "")
    if isinstance(src, list):
        return "".join(src)
    return str(src)


def fingerprint(nb: dict) -> dict[str, Any]:
    """Empreinte structurelle d'un carnet (dict JSON du .ipynb).

    Volontairement insensitive au contenu des reponses : deux jumeaux qui
    affichent les memes valeurs avec des sorties reexecutees a des moments
    differents ont des sorties differentes ; c'est la STRUCTURE qui doit
    rester comparable.
    """
    cells = nb.get("cells", []) or []
    headings: list[str] = []
    exercises = stubs = solutions = asserts = 0
    code_with_outputs = 0
    code_cells = markdown_cells = 0
    for cell in cells:
        ctype = cell.get("cell_type")
        src = _source_of(cell)
        if ctype == "code":
            code_cells += 1
            if cell.get("outputs"):
                code_with_outputs += 1
            asserts += len(_ASSERT_RE.findall(src))
        elif ctype == "markdown":
            markdown_cells += 1
            for line in src.splitlines():
                m = _HEADING_RE.match(line)
                if m:
                    headings.append(_norm_title(m.group(2)))
        if _EXERCISE_RE.search(src):
            exercises += 1
        if _STUB_RE.search(src):
            stubs += 1
        if _SOLUTION_RE.search(src):
            solutions += 1
    return {
        "cells": len(cells),
        "code_cells": code_cells,
        "markdown_cells": markdown_cells,
        "exercises": exercises,
        "stubs": stubs,
        "solutions": solutions,
        "asserts": asserts,
        "code_with_outputs": code_with_outputs,
        "headings": headings,
    }


def delta(before: dict, after: dict) -> dict[str, Any]:
    """Ce qu'une lecture a change sur un cote (avant -> apres)."""
    out: dict[str, Any] = {}
    for key in COUNTERS:
        out[key] = int(after.get(key, 0)) - int(before.get(key, 0))
    hb = set(before.get("headings", []) or [])
    ha = set(after.get("headings", []) or [])
    out["headings_added"] = sorted(ha - hb)
    out["headings_removed"] = sorted(hb - ha)
    return out


def moved(d: dict | None) -> bool:
    """Un delta porte-t-il un changement STRUCTUREL ?

    Vrai si un compteur a bouge, ou si une section a ete ajoutee / retiree.
    Faux pour un delta absent (etat d'avant illisible) : l'absence de mesure
    n'est pas une absence de changement -- c'est l'inconnu, traite ailleurs.
    """
    if not d:
        return False
    for key, value in d.items():
        if value:
            return True
    return False


def equivalent(d1: dict, d2: dict) -> bool:
    """Deux cotes ont-ils bouge de facon comparable ?

    Comparaison sur les DIFFERENCES de compteurs et sur le NOMBRE de sections
    ajoutees / retirees. Les TITRES ne sont pas compares : deux jumeaux d'une
    meme serie ne nomment pas toujours leurs sections de facon identique, et
    l'ecart de nommage n'est pas une rupture de parite. Ce qui compte est le
    nombre de sections retirees / ajoutees de chaque cote.
    """
    for key in COUNTERS:
        if int(d1.get(key, 0)) != int(d2.get(key, 0)):
            return False
    if len(d1.get("headings_added", [])) != len(d2.get("headings_added", [])):
        return False
    if len(d1.get("headings_removed", [])) != len(d2.get("headings_removed", [])):
        return False
    return True


def side_status(changed: bool | None, delta: dict | None) -> str:
    """L'etat d'un cote depuis le dernier audit.

    - `inchange` : le contenu du cote n'a pas bouge (empreinte de contenu
      identique a celle qui est enregistree) ;
    - `structurel` : il a bouge, et l'empreinte structurelle bouge aussi ;
    - `non-structurel` : il a bouge, mais l'empreinte structurelle est
      identique (sorties re-executees, prose ou code reecrits) ;
    - `non-comparable` : il a bouge et son empreinte d'AVANT n'a pas pu etre
      relue (blob absent de l'historique, clone partiel) -- le MOUVEMENT est
      mesure, la COMPARAISON structurelle ne l'est pas ;
    - `inconnu` : le mouvement lui-meme est impossible a mesurer --
      `changed` vaut `None` (carnet illisible a HEAD, ou aucune reference
      enregistree pour ce cote au dernier audit). On ne presume rien d'une
      mesure absente.

    La distinction `non-comparable` / `inconnu` est la CHARNiere de #22267 :
    les deux etats se ressemblent (le cote n'a pas bouge et on ne peut pas
    le dire), mais ils ne se traitent pas pareil. `inconnu` = on ignore si le
    cote a bouge : l'asymetrie peut se cacher derriere, on refuse d'ecrire.
    `non-comparable` = on sait que le cote a bouge : l'asymetrie est ecartee
    par le mouvement lui-meme, et l'ecriture porte une raison qui dit que la
    comparaison n'a pas ete faite.

    `changed = False` est un fait mesure par lui-meme (empreinte de contenu
    egale) : il ne depende pas de la lisibilite du blob d'avant.
    """
    if changed is None:
        return "inconnu"
    if not changed:
        return "inchange"
    if delta is None:
        return "non-comparable"
    return "structurel" if moved(delta) else "non-structurel"


def classify(*sides: tuple[bool | None, dict | None]) -> str:
    """Classe une variation a partir de l'etat de chaque cote.

    `sides` : une suite de couples `(a_bouge, delta)`, un par cote DECLARE
    (python, csharp, et rust pour un triplet -- 19 entrees du registre
    mesurent les trois).

    - `ok` : aucun cote n'a bouge ;
    - `asymetrique` : au moins un cote a bouge et un autre n'a pas suivi --
      la rupture de parite, lisible sur le MOUVEMENT seul ;
    - `indetermine` : le MOUVEMENT d'au moins un cote est impossible a
      mesurer (`changed is None`) -- on ignore si ce cote a bouge, donc
      l'asymetrie peut se cacher derriere, et la prudence l'emporte ;
    - `non-comparable` : le mouvement de chaque cote EST mesure, mais la
      comparaison structurelle est impossible (empreinte d'avant illisible) ;
      l'asymetrie est ecartee par le mouvement lui-meme ;
    - `non-structurel` : TOUS les cotes ont bouge, aucun structurellement
      (deux re-executions, deux reecritures de prose) ;
    - `symetrique` : tous les cotes ont bouge, de facon equivalente -- la
      parite est *plausible* et se re-atteste sur cette mesure ;
    - `divergent` : tous les cotes ont bouge, mais differemment -- deux
      editions distinctes ; la parite ne se presume pas.

    La lecture se fait EN DEUX TEMPS -- c'est la charniere de #22267 :

    1. **le mouvement** (`changed`) : chaque cote a-t-il bouge depuis le
       dernier audit ? Cette mesure ne depend PAS de la lisibilite du blob
       d'avant (elle compare le contenu courant a l'empreinte enregistree,
       ou les SHAs de blob), elle est donc toujours disponible ;
    2. **la comparaison** structurelle (les `delta`) : qu'est-ce qui a bouge
       dans chaque cote ? Elle exige l'empreinte d'AVANT de chaque cote.

    Les deux temps ne se confondent pas. Une variation asymetrique -- un
    cote a bouge sans que l'autre suive -- se lit sur le MOUVEMENT seul :
    c'est ce qui rend la detection fiable meme quand l'empreinte d'avant est
    illisible, et c'est la classe que #22267 veut voir passer en premier.

    Une variation asymetrique l'est QUEL QUE SOIT le delta du cote qui a
    bouge. L'empreinte est structurelle : elle ne voit ni la VALEUR d'une
    sortie re-executee, ni le texte d'une cellule de prose ou de code. Un
    cote seul dont la prose change est donc `asymetrique` avec un delta nul
    -- et c'est bien une divergence quand l'autre cote dit autre chose (cas
    mesure sur `Complexity-03d` : une cellule markdown d'un seul cote, deux
    formulations differentes, commentaire 7259581133 de #22267). La parite
    ne se presume pas d'un delta nul : elle se lit.
    """
    if not sides:
        # Rien n'a ete mesure : rien n'est etabli.
        return "indetermine"
    mouvements = [changed for changed, _ in sides]
    if any(m is None for m in mouvements):
        # Le mouvement d'un cote est inconnu : l'asymetrie peut se cacher
        # derriere (un cote a pu changer sans que l'autre suive). On ne
        # compare pas, on refuse d'ecrire.
        return "indetermine"
    if not any(mouvements):
        return "ok"
    if not all(mouvements):
        # Au moins un cote a bouge depuis le dernier audit, et au moins un
        # autre n'a pas suivi : c'est LA forme d'une rupture de parite.
        # Ce verdict ne depend d'aucun delta : il se lit sur le mouvement.
        return "asymetrique"
    deltas = [delta for _, delta in sides]
    # Pas de garde `len(deltas) < 2` ici (retiree, review NanoClaw du
    # 2026-12-04 sur #30340, R3) : on est arrive par `all(mouvements)` sur une
    # liste non vide, donc `sides` compte au moins deux entrees et cette garde
    # n'avait aucune entree possible -- une branche qui nomme une mesure
    # impossible se lit comme une couverture qui n'existe pas.
    if any(d is None for d in deltas):
        # Tous les cotes ont bouge -- l'asymetrie est ecartee -- mais la
        # comparaison structurelle est impossible (empreinte d'avant
        # illisible). L'ecriture porte une raison qui le dit.
        return "non-comparable"
    if not any(moved(d) for d in deltas):
        return "non-structurel"
    if all(equivalent(deltas[0], d) for d in deltas[1:]):
        return "symetrique"
    return "divergent"


LIMITE_DECLAREE = ("cette mesure est structurelle : elle ne compare ni la "
                   "valeur des sorties ni le texte des cellules")

# Combien d'en-tetes une raison d'attestation cite avant d'elider le reste.
_MAX_HEADINGS = 6


def describe(classification: str, sides: list[dict]) -> str:
    """Raison mesuree, prete a etre ecrite dans une attestation.

    La raison dit CE QUI a bouge, cote par cote -- c'est la difference entre
    une attestation qui prouve une lecture et une attestation qui ne dit rien.
    Elle dit aussi ce qu'elle n'etablit pas (`LIMITE_DECLAREE`) : une raison
    mesuree n'est pas une lecture des carnets.
    `sides` : une liste de dicts `{"side", "changed", "delta", "unreadable"}`.
    """
    def part(label: str, d: dict | None) -> str:
        if d is None:
            return f"{label} : empreinte indisponible"
        mv = {k: v for k, v in d.items()
              if k not in ("headings_added", "headings_removed") and v}
        txt = ", ".join(f"{k} {v:+d}" for k, v in sorted(mv.items())) or "aucun compteur bouge"
        add, rem = d.get("headings_added", []), d.get("headings_removed", [])
        # Les en-tetes sont cites (normalises par `_norm_title`), pas seulement
        # comptes : un relecteur qui doit verifier la parite a besoin de savoir
        # QUELLE section a bouge, et deux sections ajoutees d'un cote contre
        # deux autres de l'autre ne se distinguent pas sur un compte (review
        # NanoClaw du 2026-12-04 sur #30340, R5). Liste bornee : au-dela de
        # `_MAX_HEADINGS` la raison d'attestation deviendrait un mur.
        for libelle, items in (("ajoutees", add), ("retirees", rem)):
            if not items:
                continue
            montres = ", ".join(items[:_MAX_HEADINGS])
            reste = len(items) - _MAX_HEADINGS
            if reste > 0:
                montres += f", ... ({reste} autre(s))"
            txt += f" ; sections {libelle} : {montres}"
        return f"{label} : {txt}"

    parts = [part(s.get("side", "?"), s.get("delta")) for s in sides]
    etat = " ; ".join(parts)
    bouges = [s.get("side", "?") for s in sides if s.get("changed")]

    if classification == "ok":
        return "ok : aucun changement de contenu mesure sur les cotes depuis le dernier audit."
    if classification == "non-structurel":
        return (f"non-structurel : tous les cotes ont bouge sans changement de "
                f"structure ({', '.join(bouges)}) : {etat}. "
                f"Parite structurelle conservee ; {LIMITE_DECLAREE}.")
    if classification == "symetrique":
        return (f"symetrique : tous les cotes ont bouge de facon equivalente "
                f"({', '.join(bouges)}) : {etat}. "
                f"Parite structurelle plausible ; {LIMITE_DECLAREE}.")
    if classification == "indetermine":
        inconnus = [s.get("side", "?") for s in sides
                    if s.get("changed") is None]
        return (f"indetermine : mouvement non mesure "
                f"({', '.join(inconnus) if inconnus else '?'}) : "
                "le contenu courant de ce cote n'a pas pu etre compare a "
                "l'etat enregistre au dernier audit (carnet illisible a HEAD, "
                "ou aucune reference enregistree pour ce cote). "
                "La parite ne se presume pas : relire les carnets, puis "
                "rejouer avec --reason \"<ce qui a ete relu>\" "
                "--audit-kind manual.")
    if classification == "non-comparable":
        illisibles = [s.get("side", "?") for s in sides
                       if s.get("delta") is None]
        return (f"non-comparable : tous les cotes ont bouge "
                f"({', '.join(bouges)}) mais la comparaison structurelle est "
                f"impossible ({', '.join(illisibles) if illisibles else '?'}) : "
                "l'empreinte d'AVANT n'a pas pu etre relue (absent de "
                "l'historique, ou clone partiel). "
                "Re-stamp de l'etat courant, sans comparaison.")
    if classification == "divergent":
        return f"divergent : tous les cotes ont bouge, differemment : {etat}."
    if classification == "asymetrique":
        verbe = "a bouge" if len(bouges) == 1 else "ont bouge"
        suivis = [s.get("side", "?") for s in sides if s.get("changed") is False]
        return (f"asymetrique : {', '.join(bouges)} {verbe} depuis le dernier "
                f"audit sans que {', '.join(suivis)} suive : {etat}.")
    return f"Variation mesuree ({classification}). {etat}"
