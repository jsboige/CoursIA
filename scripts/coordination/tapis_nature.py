#!/usr/bin/env python3
"""La NATURE d'un grain : parapluie ou grain de worker.

Decidee sur les **metadonnees seules** (titre + labels) : la voie legere ne
lit ni corps ni fil, et le tapis decide sur ce qu'il a deja lu. Aucune
lecture reseau de plus, aucun cout de temps ajoute.

Deux classes :

- **parapluie** : la graine d'une FAMILLE. Elle ne se sert pas elle-meme --
  une lane y prend un SOUS-GRAIN. Deux cas :

  1. le conteneur **declare** : label `epic`/`umbrella`, titre `[EPIC...]` ;
  2. la **racine de famille** d'une consolidation : l'issue porte le label
     `consolidation` ET un AUTRE titre declare son numero comme racine
     (`[ICT #20298] G4 -- ...`, `Fix(tooling,#16231): ...`). La voie legere
     ne lit pas les corps : elle lit les TITRES, qui portent la declaration.

  Effet mesure (24/11, pool de 489 issues ouvertes) : les **huit** premiers
  grains d'une lane worker etaient **huit** issues de consolidation -- une
  priorite TOTALE, devant la bande d'age ET devant la regle « jamais
  visitee ». Apres la correction, la tete du tirage est une suite de
  **sous-grains** (#27170, #28195, #28305, #28306) et les racines passent
  dans le slot des conteneurs. La priorite de consolidation reste : un
  sous-grain (une feuille) la garde, et l'invariant I7 tient -- une
  consolidation **seule** n'a personne qui la declare racine : c'est une
  feuille.

- **worker** : le reste.

La **troisieme** classe a ete **retiree** (30/11, PR #28435) : le grain
de **harnais** (labels `harnais` / `coordination`), ecarte de la tete d'une
lane **worker**. La decision du mainteneur du 28/11 (#29014) borne le
tapis a **deux** exclusions portees par des labels -- `candidate-delivered`
(l'urne, decidee par l'organe d'occupation) et `pause` (decidee par les
regles en donnees) -- et n'admet **aucun autre filtre ni aucun poids** : un
decalage se corrige par une decision datee (`tapis_simple.py planifier`) ou
par le claim pose au dispatch, jamais par un filtre. Le label `harnais` ne
retire donc plus rien de la tete : il reste une **information** pour les
lanes qui arbitrent.
"""
from __future__ import annotations

import re

#: Le label d'une racine de famille (une consolidation de famille).
LABEL_CONSOLIDATION = "consolidation"

#: Les labels d'un conteneur declare.
LABELS_CONTENEUR = frozenset({"epic", "umbrella"})

#: Un crochet de TETE qui porte un numero : le parent declare par le titre.
_BRACKET_RE = re.compile(r"^\s*\[[^\]]*?#(\d+)[^\]]*\]")

#: Un crochet de TETE `[EPIC #N] ...` : le crochet porte l'EPIC ET son numero.
_EPIC_RE = re.compile(r"^\s*\[\s*epic\b[^\]]{0,40}?#(\d+)", re.IGNORECASE)

#: Un numero cite entre parentheses : la parenthese du TITRE declare une
#: racine de famille. La forme est **large** (toute parenthese qui porte un
#: numero) -- mesure (25/11, pool de 490 issues ouvertes) : 54 racines, dont
#: 35 par une parenthese seule ; les 8 consolidations promues ont chacune des
#: sous-grains vivants, et une mention pure n'en promeut aucune.
_PAREN_RE = re.compile(r"\(([^)]*?#(\d+)[^)]*)\)")


def parent_de_titre(titre: str, numero: int | None = None) -> int | None:
    """Le parent de famille declare par le TITRE, ou None.

    Seul un crochet de TETE compte : `[ICT #20298] G4`, `[#20250 phase 3]`,
    `[EPIC #18605 - Pli 3]`. Un crochet sans numero (`[GameTheory]`) ne
    declare rien ; un numero qui est l'issue elle-meme ne declare rien non
    plus.

    La forme entre parentheses (`Fix(tooling,#16231)`) ne declare PAS le
    parent : elle porte le scope du travail, qui designe souvent une autre
    issue (`(paire avec G1 #26864)`).
    """
    m = _BRACKET_RE.match(titre or "")
    if not m:
        return None
    n = int(m.group(1))
    return None if (numero is not None and n == numero) else n


def racines_declarees(metas: list[dict]) -> set[int]:
    """Les numeros qu'un AUTRE titre declare comme RACINE de famille.

    Une passe sur les titres de toutes les issues ouvertes -- la voie legere
    les a deja lus. Deux formes :

    - le crochet de tete (`[ICT #20298] G4`) ;
    - la **parenthese** du titre : `Fix(tooling,#16231): ...`, `(fille #14446,
      3e serie)`, `(sous-grain de #3973)`, `(Parcours (#5081))`.

    La parenthese est **large** : toute parenthese qui cite un numero
    declare une racine, meme une mention pure (`(Concern #24179)`). La forme
    etroite (le SCOPE seul) perdrait #5081 -- dont l'unique enfant (#24224)
    declare sa mere par `(Parcours (#5081))`.

    Le numero d'une issue ne se declare pas **elle-meme** : c'est le seul
    cas ecarte. Une racine qui est elle-meme dans le pool reste une racine --
    c'est justement elle que les sous-grains nomment.
    """
    racines: set[int] = set()
    for it in metas:
        n = int(it["number"])
        titre = it.get("title") or ""
        if m := _BRACKET_RE.match(titre):
            if int(m.group(1)) != n:
                racines.add(int(m.group(1)))
        for mm in _PAREN_RE.finditer(titre):
            p = int(mm.group(2))
            if p != n:
                racines.add(p)
    return racines


def est_conteneur_declare(titre: str, labels: list[str]) -> bool:
    """Le conteneur DECLARE : label `epic`/`umbrella`, ou titre `[EPIC...]`.

    La regle **canonique** : elle vit ici (module sans dependance de
    coordination), et la voie lourde y delègue au lieu de la recopier.
    """
    poses = {lab.strip().lower() for lab in labels}
    if poses & LABELS_CONTENEUR:
        return True
    t = (titre or "").lstrip(" [")
    return t.upper().startswith("EPIC") and not _EPIC_RE.match(titre or "")


def est_parapluie(titre: str, labels: list[str], numero: int | None = None,
                  racines: set[int] | None = None) -> bool:
    """La graine est-elle un PARAPLUIE (une racine de famille) ?

    Deux cas :

    1. le conteneur **declare** (label `epic`/`umbrella`, titre `[EPIC...]`) ;
    2. la **racine d'une consolidation** : le label `consolidation` et un
       autre titre declare son numero -- la famille se sert par ses
       sous-grains.

    Le cas 2 demande les RACINES DECLAREES (une passe sur les titres) : sans
    elles, toute consolidation serait une racine, et une consolidation seule
    dans le pool -- une FEUILLE -- perdrait sa priorite (invariant I7).
    """
    if est_conteneur_declare(titre, labels):
        return True
    poses = {lab.strip().lower() for lab in labels}
    return (LABEL_CONSOLIDATION in poses and numero is not None
            and numero in (racines or set()))
