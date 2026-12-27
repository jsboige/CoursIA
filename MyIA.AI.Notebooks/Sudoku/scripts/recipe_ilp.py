"""recipe_ilp -- confrontation reelle des recettes Sudoku a un moteur ILP.

Point 1 restant de #30417 : la confrontation au moteur de programmation
logique inductive de SymbolicLearning (SL-06) etait declaree "non faite",
faute d'executeur Prolog dans la serie. Elle est ici **faite et mesuree** :
Aleph 5 tourne sur SWI-Prolog, sur les memes grilles du corpus, avec les
memes predicats du noyau executable comme connaissance de fond.

Ce que la confrontation mesure
------------------------------
Trois choses, et rien d'autre :

1. **Redecouvrance** : Aleph induit-il, sur le corpus d'entrainement, des
   regles qui correspondent aux transcriptions publiees de #26242
   (``recipe_kernel.TRANSCRIPTIONS``) ? La comparaison se fait par **cle
   canonique** (``recipe_search.canonical_key``), donc sur l'isomorphisme de
   la recette, pas sur son nom.
2. **Sonde contre l'oracle** : chaque regle induite, transcrite en recette
   du noyau, est re-auditee par le **meme** organe que les deux autres
   recherches (``recipe_search.screen``, oracle DLX). Une regle ILP qui
   n'est pas saine ne rejoint donc pas le jeu utile.
3. **Cout d'hypotheses examinees** : combien d'hypotheses chaque recherche a
   examinees pour atteindre la meme regle. C'est la seule unite de comparaison
   honnete entre un moteur de couverture (Aleph) et une enumeration
   canonique (le nombre de recettes ecreenes). Les deux compteurs internes
   ne sont **pas** identiques et le module le dit ; il publie les deux.

Encodage d'une tache ILP
------------------------
Chaque tache declare une tete, un vocabulaire de fond aligne sur les
**atomes du noyau** (``CARD``, ``SPOTS``, ``ONLY``, ``IN``, ``EQ``,
``EQ_ALIGNED``, ``SEES``, ``NOSEES``) et une arite de tete. Le predicat
cible d'Aleph est un evenement de grille : ``naked_single(G, C)`` veut dire
"sur la grille G, la case C porte un naked single". Les exemples positifs
sont les liaisons ou **le noyau** reconnait le motif publie ; les exemples
negatifs sont les autres liaisons du meme domaine.

Chaque predicat de fond occupe des **positions declarees** dans la tete
(``Background.slots``) : le predicat est donc aligne positionnellement sur
les arguments de la tete, et une clause induite se transcrit en motif du
noyau sans reinterpretation.

Transcription d'une clause Aleph en recette du noyau
-----------------------------------------------------
Le corps induit donne des atomes (unite, predicat, bornes, variables) ; la
tete donne les roles des variables (unite, valeur, case). La transcription
reconstruit le motif du noyau : liants (unites, valeurs, cases) puis
atomes, puis la conclusion **publiee** de la regle visee, renommee sur les
variables de la tete. Ce que le moteur induit est donc le **premisse** ; ce
que la regle publiee apporte est l'**action**. Une clause dont le corps n'est
pas expressible dans le vocabulaire du noyau est **refusee** et nommee comme
telle -- jamais approchee.

Limites declarees
------------------
- La regle ``naked_pair`` est **hors perimetre** : le noyau exprime
  l'appartenance de deux cases a une unite par le liant ``XS``, qui n'est
  pas un atome. Une tache ILP qui ne dispose que des atomes du noyau ne
  peut pas lier deux cases a une unite. La limite est donc declaree, pas
  contournee.
- Le budget interne d'Aleph (clauses candidates qu'il construit) n'est pas
  le budget de l'enumeration (recettes canoniques ecreenes). Les deux
  compteurs sont publies cote a cote ; aucune egalite n'est revendiquee.
- L'execution exige SWI-Prolog **et** le pack ``aleph``. Absents, la
  confrontation reste ``not_run`` et le module le dit.
- La borne haute ``SPOTS[2,9]`` de la regle publiee des points croises est
  inatteignable sous le premisse ``IN(b, v, l)`` : un bloc croise une ligne
  en exactement trois cases. La borne ``SPOTS[2,3]`` induite par Aleph est
  donc equivalente, pas une regle plus etroite ; seule la cle canonique
  differe.

Determinisme
------------
Aucun reseau, aucune graine : Aleph n'echantillonne pas et les exemples sont
fixes (les huit premieres grilles du corpus), dans l'ordre du corpus ; la
transcription est deterministe. Une re-execution rend le meme resultat
(teste).
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable, Optional, Sequence

import recipe_kernel as rk
import recipe_search as rs

__all__ = [
    "AlephConfig",
    "Background",
    "TaskSpec",
    "InducedClause",
    "TaskResult",
    "ConfrontationResult",
    "PUBLISHED_MEASUREMENT",
    "TASKS",
    "find_swipl",
    "aleph_available",
    "build_aleph_program",
    "run_aleph",
    "parse_aleph_output",
    "transcribe_clause",
    "enumerate_recipes_ranks",
    "confront_ilp",
    "main",
]


# --------------------------------------------------------------------------- #
# 0. Parametrage du moteur
# --------------------------------------------------------------------------- #

@dataclass(frozen=True)
class AlephConfig:
    """Bornes du run Aleph, figees pour que la mesure soit reproductible.

    Attributes
    ----------
    clauselength:
        Nombre maximal de litteraux d'une clause induite (tete comprise).
    depth:
        Profondeur de recherche dans l'espace des clauses.
    minpos:
        Nombre minimal d'exemples positifs que la clause retenue doit
        couvrir : en dessous, la clause decouvre une accidentalite.
    noise:
        Nombre maximal d'exemples negatifs couverts. A zero, la clause
        retenue ne couvre aucun negatif -- c'est la condition de coherence
        qui rend la regle induite candidate a l'audit contre l'oracle.
    verbosity:
        Verbosite d'Aleph (2 : theorie detaillee et compteurs).
    timeout_s:
        Borne de temps de l'appel SWI-Prolog, en secondes.
    """
    clauselength: int = 3
    depth: int = 5
    minpos: int = 2
    noise: int = 0
    verbosity: int = 2
    timeout_s: int = 300


# --------------------------------------------------------------------------- #
# 1. Description d'une tache ILP
# --------------------------------------------------------------------------- #

@dataclass(frozen=True)
class Background:
    """Un predicat de fond et les positions de tete qu'il occupe.

    Attributes
    ----------
    suffix:
        Famille du predicat : ``card``, ``card2``, ``spots``, ``spots2``,
        ``only``, ``in``, ``eq``, ``sees``, ``nosees``, ``eq_aligned``.
    slots:
        Positions de la tete (sans la grille) occupees par le predicat, dans
        l'ordre de lecture. Le predicat est donc aligne positionnellement
        sur la tete.
    """
    suffix: str
    slots: tuple[int, ...]


@dataclass(frozen=True)
class TaskSpec:
    """Une tache ILP : une tete, un vocabulaire de fond, une regle visee.

    Attributes
    ----------
    name:
        Nom de la tache.
    target:
        Nom du predicat cible Prolog.
    arg_kinds:
        Types des arguments de la tete, hors grille. ``"block"`` et
        ``"row"`` sont des raffinements de ``"unit"`` : ils restreignent le
        domaine sans introduire de predicat nouveau.
    published:
        La regle du noyau que la tache vise (une transcription de #26242).
    published_vars:
        Association nom de variable publiee -> position de tete
        correspondante.
    background:
        Predicats de fond disponibles.
    variants:
        Couples de bornes essayes pour les predicats quantifies : ce sont
        ceux de la grammaire du noyau (``recipe_search.GRAMMAR``).
    """
    name: str
    target: str
    arg_kinds: tuple[str, ...]
    published: rk.Recipe
    published_vars: dict[str, int]
    background: tuple[Background, ...]
    variants: tuple[tuple[int, int], ...] = ()

    def target_arity(self) -> int:
        """Nombre d'arguments du predicat cible, grille comprise."""
        return len(self.arg_kinds) + 1

    def published_vars_order(self) -> tuple[str, ...]:
        """Noms de variables de la regle publiee, dans l'ordre de la tete."""
        return tuple(
            name for name, _ in sorted(
                self.published_vars.items(), key=lambda item: item[1])
        )

    def slot_kinds(self, background: Background) -> tuple[str, ...]:
        """Types des arguments occupes par un predicat de fond."""
        return tuple(self.arg_kinds[slot] for slot in background.slots)


# --------------------------------------------------------------------------- #
# 2. Resultats
# --------------------------------------------------------------------------- #

@dataclass(frozen=True)
class InducedClause:
    """Une clause induite par Aleph.

    Attributes
    ----------
    text:
        Texte Prolog de la clause (point final compris).
    positives:
        Nombre d'exemples positifs couverts, tel que rapporte par Aleph.
    negatives:
        Nombre d'exemples negatifs couverts.
    """
    text: str
    positives: int = 0
    negatives: int = 0

    @property
    def head(self) -> str:
        """Partie tete de la clause (avant ``:-``)."""
        return self.text.split(":-", 1)[0].strip()

    @property
    def body(self) -> str:
        """Partie corps de la clause (apres ``:-``), point final exclu."""
        return self.text.split(":-", 1)[1].strip().rstrip(".").strip()


@dataclass
class TaskResult:
    """Resultat d'une tache ILP : clauses induites, transcription, sonde.

    Attributes
    ----------
    spec:
        La tache executee.
    clauses_constructed:
        Compteur interne d'Aleph : clauses candidates construites pendant
        la recherche. Ce n'est **pas** le budget de l'enumeration ; il est
        publie tel quel.
    clauses:
        Clauses retenues dans la theorie d'Aleph.
    recipes:
        Recettes du noyau transcrites depuis les clauses retenues.
    untranscribed:
        Clauses retenues dont le corps n'est pas expressible dans le
        vocabulaire du noyau, avec le motif du refus.
    screen:
        Verdicts de ``recipe_search.screen`` pour les recettes transcrites.
    same_as_published:
        Vrai si une recette transcrite a la meme cle canonique que la
        regle publiee visee.
    elapsed_s:
        Duree de l'appel au moteur, en secondes.
    """
    spec: TaskSpec
    clauses_constructed: int = 0
    clauses: list[InducedClause] = field(default_factory=list)
    recipes: list[rk.Recipe] = field(default_factory=list)
    untranscribed: list[tuple[str, str]] = field(default_factory=list)
    screen: list[rs.ScreenEntry] = field(default_factory=list)
    same_as_published: bool = False
    elapsed_s: float = 0.0
    error: str = ""

    def as_dict(self) -> dict[str, object]:
        """Payload JSON-serialisable de la tache."""
        return {
            "task": self.spec.name,
            "target": self.spec.target,
            "clauses_constructed": self.clauses_constructed,
            "clauses_retained": len(self.clauses),
            "recipes_transcribed": len(self.recipes),
            "untranscribed": [
                {"clause": text, "reason": reason}
                for text, reason in self.untranscribed
            ],
            "screen": [
                {
                    "recipe": entry.recipe.name,
                    "status": entry.status,
                    "grids": entry.grids,
                    "eliminations": entry.eliminations,
                    "placements": entry.placements,
                }
                for entry in self.screen
            ],
            "same_as_published": self.same_as_published,
            "published_key": rs.canonical_key(self.spec.published),
            "transcribed_keys": sorted(
                rs.canonical_key(recipe) for recipe in self.recipes
            ),
            "elapsed_s": round(self.elapsed_s, 2),
            "error": self.error,
        }


@dataclass
class ConfrontationResult:
    """Resultat global d'une confrontation ILP.

    Attributes
    ----------
    status:
        ``"run"`` si le moteur a produit un resultat, ``"not_run"``
        sinon.
    engine:
        Identification du moteur et de sa version.
    tasks:
        Resultat par tache.
    enumeration_ranks:
        Rang de chaque cle canonique publiee dans l'ordre de generation de
        ``recipe_search.enumerate_recipes`` : le nombre de recettes
        canoniques engendrees avant elle.
    comparison:
        Comparaison, par tache, du cout d'hypotheses examinees.
    """
    status: str
    engine: str
    tasks: list[TaskResult] = field(default_factory=list)
    enumeration_ranks: dict[str, int] = field(default_factory=dict)
    comparison: list[dict[str, object]] = field(default_factory=list)

    def as_dict(self) -> dict[str, object]:
        """Payload JSON-serialisable de la confrontation."""
        return {
            "status": self.status,
            "engine": self.engine,
            "tasks": [task.as_dict() for task in self.tasks],
            "enumeration_ranks": dict(sorted(self.enumeration_ranks.items())),
            "comparison": list(self.comparison),
        }


# --------------------------------------------------------------------------- #
# 3. Localisation de l'executeur
# --------------------------------------------------------------------------- #

def find_swipl() -> Optional[str]:
    """Chemin d'un executeur SWI-Prolog, ou ``None`` s'il est absent.

    Cherche ``swipl`` sur le PATH puis dans les emplacements standard.
    Aucune installation n'est tentee : l'execution du moteur est une
    competence de la machine, pas un contournement (regle F). Absente, la
    confrontation reste ``not_run``.
    """
    resolved = shutil.which("swipl")
    if resolved:
        return resolved
    for candidate in ("/usr/bin/swipl", "/usr/local/bin/swipl",
                      "/opt/homebrew/bin/swipl"):
        if shutil.which(candidate):
            return candidate
    return None


def aleph_available(swipl: Optional[str] = None) -> bool:
    """Le moteur est-il interrogeable (executeur present, pack ``aleph``) ?

    La reponse est mesuree, pas supposee : un SWI-Prolog sans le pack
    ``aleph`` ne peut rien induire. Le test est fait en executant une
    consultation minimale.
    """
    executable = swipl or find_swipl()
    if executable is None:
        return False
    goal = "use_module(library(aleph)), true"
    try:
        proc = subprocess.run(
            [executable, "-q", "-g", goal, "-t", "halt"],
            capture_output=True, text=True, encoding="utf-8", timeout=60,
        )
    except (OSError, subprocess.SubprocessError):
        return False
    return proc.returncode == 0


# --------------------------------------------------------------------------- #
# 4. Faits de fond
# --------------------------------------------------------------------------- #

#: Type d'argument -> symbole de liant du noyau.
_BINDER_OF_KIND: dict[str, str] = {
    "unit": "U",
    "block": "B",
    "row": "L",
    "column": "C",
    "value": "V",
    "cell": "X",
}

#: Familles de predicats de fond : signature des arguments (hors grille) et
#: predicat du noyau qu'elles recouvrent.
_BACKGROUND_FAMILIES: dict[str, tuple[tuple[str, ...], str]] = {
    "card": (("cell",), "CARD"),
    "card2": (("cell", "cell"), "CARD"),
    "spots": (("unit", "value"), "SPOTS"),
    "spots2": (("unit", "unit", "value"), "SPOTS"),
    "only": (("unit", "value"), "ONLY"),
    "in": (("unit", "value", "unit"), "IN"),
    "eq": (("cell", "cell"), "EQ"),
    "sees": (("cell", "cell"), "SEES"),
    "nosees": (("cell", "cell"), "NOSEES"),
    "eq_aligned": (("unit", "unit", "value"), "EQ_ALIGNED"),
}

#: Familles quantifiees : elles portent des bornes, tries par le noyau.
_BOUNDED_FAMILIES = frozenset({"card", "card2", "spots", "spots2"})


def _domain_of(kind: str, state: rk.State) -> list[int]:
    """Domaine d'un type d'argument pour une grille donnee."""
    if kind == "unit":
        return list(range(27))
    if kind == "block":
        return list(range(18, 27))
    if kind == "row":
        return list(range(9))
    if kind == "column":
        return list(range(9, 18))
    if kind == "value":
        return list(rk.ALL_DIGITS)
    if kind == "cell":
        return [cell for cell in range(81) if state.values[cell] == 0]
    raise ValueError(f"type d'argument inconnu : {kind!r}")


def _atom_with_args(family: str, bounds: Optional[tuple[int, int]],
                    names: tuple[str, ...]) -> rk.Atom:
    """Atome du noyau avec les arguments donnes."""
    _, pred = _BACKGROUND_FAMILIES[family]
    if family in _BOUNDED_FAMILIES:
        assert bounds is not None
        return rk.Atom(pred, names, bounds[0], bounds[1])
    return rk.Atom(pred, names)


def _true_bindings(state: rk.State, kinds: Sequence[str], suffix: str,
                   bounds: Optional[tuple[int, int]]) -> list[tuple[int, ...]]:
    """Liaisons du noyau pour lesquelles le predicat de fond est vrai.

    Le calcul passe par l'API publique du noyau (``recipe_kernel.match``) :
    la connaissance de fond est donc **exactement** la semantique du noyau,
    pas une reimplementation.

    La conclusion de la recette de fond est une **conclusion de service** :
    elle n'est jamais appliquee, elle sert seulement a passer la validation du
    noyau, qui refuse une conclusion dont les variables ne seraient pas
    liees.
    """
    signature, _ = _BACKGROUND_FAMILIES[suffix]
    if len(kinds) != len(signature):
        raise ValueError(
            f"signature incompatible : {suffix!r} attend {signature}, "
            f"tache donne {tuple(kinds)}")
    binders: list[rk.Binder] = []
    names: list[str] = []
    for index, kind in enumerate(kinds):
        fresh = (f"w{index}_0",)
        names.extend(fresh)
        binders.append(rk.Binder(_BINDER_OF_KIND[kind], fresh))
    atom = _atom_with_args(suffix, bounds, tuple(names))
    recipe = rk.Recipe("fond", tuple(binders) + (atom,),
                        rk.Conclusion("PLACE", ("sole", names[-1])),
                        source="connaissance de fond")
    found: set[tuple[int, ...]] = set()
    for binding in rk.match(recipe, state):
        found.add(tuple(binding[name] for name in names))
    return sorted(found)


# --------------------------------------------------------------------------- #
# 5. Construction du programme Aleph
# --------------------------------------------------------------------------- #

def _prolog_name(suffix: str, bounds: Optional[tuple[int, int]]) -> str:
    """Nom du predicat Prolog de fond."""
    if bounds is None:
        return suffix
    return f"{suffix}_{bounds[0]}_{bounds[1]}"


def _background_lines(spec: TaskSpec, state: rk.State, grid: int) -> list[str]:
    """Faits de fond Prolog d'une grille pour une tache."""
    lines: list[str] = []
    for background in spec.background:
        kinds = spec.slot_kinds(background)
        variants: list[Optional[tuple[int, int]]] = (
            [None] if background.suffix not in _BOUNDED_FAMILIES
            else list(spec.variants)
        )
        for bounds in variants:
            for binding in _true_bindings(state, kinds, background.suffix, bounds):
                args = ", ".join(str(value) for value in (grid,) + binding)
                lines.append(f"{_prolog_name(background.suffix, bounds)}({args}).")
    return lines


def _mode_declarations(spec: TaskSpec) -> list[str]:
    """Declarations de mode et de determination d'une tache."""
    lines: list[str] = []
    kinds = ", ".join("+" + kind for kind in spec.arg_kinds)
    lines.append(f":- modeh(1, {spec.target}(+grid, {kinds})).")
    for background in spec.background:
        kinds = ", ".join("+" + kind for kind in spec.slot_kinds(background))
        variants: list[Optional[tuple[int, int]]] = (
            [None] if background.suffix not in _BOUNDED_FAMILIES
            else list(spec.variants)
        )
        for bounds in variants:
            name = _prolog_name(background.suffix, bounds)
            lines.append(f":- modeb(1, {name}(+grid, {kinds})).")
            arity = len(background.slots) + 1
            lines.append(f":- determination({spec.target}/{spec.target_arity()}, "
                         f"{name}/{arity}).")
    return lines


def _type_declarations(spec: TaskSpec) -> list[str]:
    """Declarations de types Prolog, une par type present dans la tete."""
    kinds = set(spec.arg_kinds)
    lines: list[str] = []
    if kinds & {"unit", "block", "row", "column"}:
        lines.append("unit(X) :- integer(X), X >= 0, X =< 26.")
    if "block" in kinds:
        lines.append("block(X) :- integer(X), X >= 18, X =< 26.")
    if "row" in kinds:
        lines.append("row(X) :- integer(X), X >= 0, X =< 8.")
    if "column" in kinds:
        lines.append("column(X) :- integer(X), X >= 9, X =< 17.")
    if "value" in kinds:
        lines.append("value(X) :- integer(X), X >= 1, X =< 9.")
    if "cell" in kinds:
        lines.append("cell(X) :- integer(X), X >= 0, X =< 80.")
    lines.append("grid(X) :- integer(X), X >= 0, X =< 63.")
    return lines


def _product(domains: Sequence[Sequence[int]]) -> Iterable[tuple[int, ...]]:
    """Produit cartésien des domaines, dans l'ordre des domaines."""
    if not domains:
        yield ()
        return
    head, *rest = domains
    for value in head:
        for tail in _product(rest):
            yield (value,) + tail


def _example_lines(spec: TaskSpec, states: Sequence[rk.State]
                   ) -> tuple[list[str], list[str]]:
    """Exemples positifs et negatifs d'une tache.

    Les positifs sont les liaisons ou le noyau reconnait la regle publiee ;
    les negatifs sont les autres liaisons du meme domaine. Les deux listes
    sont dedoublonnees et triees : l'ordre ne depend que du corpus.
    """
    positives: set[tuple[int, ...]] = set()
    negatives: set[tuple[int, ...]] = set()
    order = spec.published_vars_order()
    for grid, state in enumerate(states):
        for binding in rk.match(spec.published, state):
            positives.add((grid,) + tuple(binding[name] for name in order))
        domains = [_domain_of(kind, state) for kind in spec.arg_kinds]
        for candidate in _product(domains):
            key = (grid,) + candidate
            if key not in positives:
                negatives.add(key)
    pos_lines = [f"{spec.target}({', '.join(str(v) for v in key)})."
                 for key in sorted(positives)]
    neg_lines = [f"{spec.target}({', '.join(str(v) for v in key)})."
                 for key in sorted(negatives)]
    return pos_lines, neg_lines


def build_aleph_program(spec: TaskSpec, puzzles: Sequence[str],
                        config: Optional[AlephConfig] = None,
                        max_grids: int = 8) -> str:
    """Programme Prolog complet d'une tache ILP.

    Parameters
    ----------
    spec:
        La tache a encoder.
    puzzles:
        Grilles d'entrainement (81 caracteres).
    config:
        Parametrage du run ; defaut borne si absent.
    max_grids:
        Nombre maximal de grilles d'entrainement.

    Returns
    -------
    str
        Le texte Prolog a consulter par SWI-Prolog.
    """
    if config is None:
        config = AlephConfig()
    grids = list(puzzles[:max_grids])
    if not grids:
        raise ValueError("au moins une grille d'entrainement est requise")
    states = [rk.State.from_puzzle(puzzle) for puzzle in grids]

    lines: list[str] = []
    lines.append(":- use_module(library(aleph)).")
    lines.append(":- aleph.")
    lines.append(":- style_check(-discontiguous).")
    lines.append(f":- aleph_set(clauselength, {config.clauselength}).")
    lines.append(f":- aleph_set(depth, {config.depth}).")
    lines.append(f":- aleph_set(minpos, {config.minpos}).")
    lines.append(f":- aleph_set(noise, {config.noise}).")
    lines.append(f":- aleph_set(verbosity, {config.verbosity}).")
    lines.append("")
    lines.extend(_type_declarations(spec))
    lines.append("")
    lines.extend(_mode_declarations(spec))
    lines.append("")

    background: list[str] = []
    for grid, state in enumerate(states):
        background.extend(_background_lines(spec, state, grid))
    positives, negatives = _example_lines(spec, states)

    lines.append(":- begin_bg.")
    lines.extend(background)
    lines.append(":- end_bg.")
    lines.append("")
    lines.append(":- begin_in_pos.")
    lines.extend(positives)
    lines.append(":- end_in_pos.")
    lines.append("")
    lines.append(":- begin_in_neg.")
    lines.extend(negatives)
    lines.append(":- end_in_neg.")
    lines.append("")
    return "\n".join(lines) + "\n"


# --------------------------------------------------------------------------- #
# 6. Execution et lecture de la sortie d'Aleph
# --------------------------------------------------------------------------- #

_RULE_HEADER = re.compile(
    r"^\[Rule\s+\d+\]\s+\[Pos cover = (\d+)\s+Neg cover = (\d+)\]")
_TOTAL_CONSTRUCTED = re.compile(r"total clauses constructed\D*(\d+)")


def parse_aleph_output(output: str) -> tuple[list[InducedClause], int]:
    """Extrait les clauses retenues et le compteur de clauses construites.

    La section ``[theory]`` d'Aleph liste les regles retenues ; chacune
    est precedee de sa couverture positive et negative. La liste des
    exemples couverts (``[positive examples covered]``) **n'est pas** une
    regle : elle est donc ignoree. Le total des clauses candidates
    construites pendant la recherche est lu dans
    ``[total clauses constructed]``, cherche dans toute la sortie.
    """
    clauses: list[InducedClause] = []
    total_match = _TOTAL_CONSTRUCTED.search(output)
    total_constructed = int(total_match.group(1)) if total_match else 0

    in_theory = False
    reading_rule = False
    positives = negatives = 0
    buffer: list[str] = []
    for line in output.splitlines():
        stripped = line.strip()
        if stripped.startswith("[theory]"):
            in_theory = True
            continue
        if not in_theory:
            continue
        if stripped.startswith("[Training set performance]"):
            break
        header = _RULE_HEADER.match(stripped)
        if header:
            if buffer:
                clauses.append(InducedClause(" ".join(buffer), positives, negatives))
                buffer = []
            positives, negatives = int(header.group(1)), int(header.group(2))
            reading_rule = True
            continue
        if stripped.startswith("["):
            if buffer:
                clauses.append(InducedClause(" ".join(buffer), positives, negatives))
                buffer = []
            reading_rule = False
            continue
        if reading_rule and stripped:
            buffer.append(stripped)
    if buffer:
        clauses.append(InducedClause(" ".join(buffer), positives, negatives))
    return clauses, total_constructed


def _output_is_readable(output: str) -> bool:
    """La sortie porte les deux marqueurs que le lecteur sait lire.

    La section ``[theory]`` (meme vide : une theorie sans regle est un
    resultat legitime) et le compteur ``[total clauses constructed]`` sont
    les deux seuls elements dont ``parse_aleph_output`` tire une mesure ;
    sans eux la sortie est illisible et n'est pas un resultat.
    """
    return "[theory]" in output and _TOTAL_CONSTRUCTED.search(output) is not None


def run_aleph(program: str, *, config: Optional[AlephConfig] = None,
              swipl: Optional[str] = None) -> tuple[list[InducedClause], int, str]:
    """Execute Aleph sur un programme et rend les clauses retenues.

    Le programme est passe sur l'entree standard de SWI-Prolog
    (``consult(user)``) : aucune conversion de chemin n'est necessaire,
    ce qui rend l'appel identique sous Linux et sous WSL.

    Raises
    ------
    RuntimeError
        Si l'executeur est absent, si l'appel echoue, ou si la sortie est
        illisible (section ``[theory]`` ou compteur de clauses construites
        absents) : une sortie illisible n'est jamais comptee comme un succes.
    """
    if config is None:
        config = AlephConfig()
    executable = swipl or find_swipl()
    if executable is None:
        raise RuntimeError(
            "SWI-Prolog absent : la confrontation ILP ne peut pas etre "
            "executee sur cette machine")
    goal = "consult(user), with_output_to(string(S), induce), write(S)"
    try:
        proc = subprocess.run(
            [executable, "-q", "-g", goal, "-t", "halt"],
            input=program, capture_output=True, text=True,
            encoding="utf-8", timeout=config.timeout_s,
        )
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError(f"Aleph a depasse {config.timeout_s} s") from exc
    raw = proc.stdout + proc.stderr
    if proc.returncode != 0:
        raise RuntimeError(f"Aleph a echoue (rc={proc.returncode}) : {raw[:400]}")
    if not _output_is_readable(raw):
        raise RuntimeError(
            "Sortie d'Aleph illisible : section [theory] ou compteur de "
            f"clauses construites absent ({raw[:200]!r})")
    clauses, total = parse_aleph_output(raw)
    return clauses, total, raw


# --------------------------------------------------------------------------- #
# 7. Transcription d'une clause en recette du noyau
# --------------------------------------------------------------------------- #

def _literal_to_atom(literal: str, variables: dict[str, str]
                      ) -> tuple[Optional[rk.Atom], str]:
    """Traduit un litteral Prolog de fond en atome du noyau.

    Les predicats de fond portent leur famille et leurs bornes dans leur
    nom (``card_2_2``) ; la traduction inverse le nommage et renormalise les
    variables sur les noms de la tete. Le premier argument du litteral est
    la grille : il est retire, une recette du noyau ne depend pas de la
    grille.
    """
    literal = literal.strip().rstrip(".")
    if "(" not in literal or not literal.endswith(")"):
        return None, "litteral illisible"
    head, _, rest = literal.partition("(")
    args_text = rest[:-1]
    args = [arg.strip() for arg in args_text.split(",")] if args_text else []
    if len(args) < 2:
        return None, "litteral sans arguments de fond"
    args = args[1:]                       # le premier argument est la grille
    name = head.strip()
    family: Optional[str] = None
    bounds: Optional[tuple[int, int]] = None
    for candidate in sorted(_BACKGROUND_FAMILIES, key=len, reverse=True):
        if name == candidate:
            family = candidate
            break
        if name.startswith(candidate + "_"):
            digits = name[len(candidate) + 1:].split("_")
            if len(digits) == 2 and all(part.isdigit() for part in digits):
                family = candidate
                bounds = (int(digits[0]), int(digits[1]))
                break
    if family is None:
        return None, f"predicat hors vocabulaire du noyau : {name!r}"
    signature, _ = _BACKGROUND_FAMILIES[family]
    if len(args) != len(signature):
        return None, f"arity inattendue pour {name!r} : {len(args)}"
    if family in _BOUNDED_FAMILIES and bounds is None:
        return None, f"predicat quantifie sans bornes : {name!r}"
    if family not in _BOUNDED_FAMILIES and bounds is not None:
        return None, f"predicat non quantifie avec bornes : {name!r}"
    if any(arg not in variables for arg in args):
        return None, "variable du litteral absente de la tete"
    names = tuple(variables[arg] for arg in args)
    return _atom_with_args(family, bounds, names), ""


def _split_body(body: str) -> list[str]:
    """Decoupe un corps Prolog en litteraux, sur les seules virgules de
    premier niveau (celles qui separent les litteraux, pas les arguments)."""
    literals: list[str] = []
    depth = 0
    current: list[str] = []
    for char in body:
        if char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
        if char == "," and depth == 0:
            literals.append("".join(current))
            current = []
            continue
        current.append(char)
    literals.append("".join(current))
    return [literal.strip() for literal in literals if literal.strip()]


def transcribe_clause(clause: InducedClause, spec: TaskSpec
                      ) -> tuple[Optional[rk.Recipe], str]:
    """Transcrit une clause induite en recette du noyau.

    La tete donne les roles : le premier argument est la grille (ignoree --
    une recette du noyau ne depend pas de la grille), les suivants sont
    unites, valeurs ou cases. Le corps donne les atomes. La conclusion est
    celle de la regle publiee visee, renommee sur les variables de la tete.

    Returns
    -------
    tuple[Optional[rk.Recipe], str]
        La recette et un motif de refus (vide si la transcription reussit).
    """
    head = clause.head
    if "(" not in head:
        return None, "tete illisible"
    head_name, _, head_args_text = head.partition("(")
    head_name = head_name.strip()
    if head_name != spec.target:
        return None, f"tete inattendue : {head_name!r}"
    head_args = [arg.strip() for arg in head_args_text.rstrip(")").split(",")]
    if len(head_args) != spec.target_arity():
        return None, f"arity de tete inattendue : {len(head_args)}"
    variables = {arg: f"v{index}" for index, arg in enumerate(head_args)}

    atoms: list[rk.Atom] = []
    for literal in _split_body(clause.body):
        atom, reason = _literal_to_atom(literal, variables)
        if atom is None:
            return None, reason or f"litteral refuse : {literal!r}"
        atoms.append(atom)
    if not atoms:
        return None, "corps vide"

    motif: list[rk.Binder | rk.Atom] = []
    for kind, name in zip(spec.arg_kinds, head_args[1:]):
        motif.append(rk.Binder(_BINDER_OF_KIND[kind], (variables[name],)))
    motif.extend(atoms)

    conclusion = _rename_conclusion(spec, head_args, variables)
    recipe = rk.Recipe(
        f"ilp_{spec.name}",
        tuple(motif),
        conclusion,
        source=f"Aleph : {clause.text}",
    )
    try:
        recipe.validate()
    except rk.RecipeError as exc:
        return None, f"recette refusee par le noyau : {exc}"
    return recipe, ""


def _rename_conclusion(spec: TaskSpec, head_args: Sequence[str],
                       variables: dict[str, str]) -> rk.Conclusion:
    """Renomme la conclusion publiee sur les variables de la tete.

    La conclusion publiee utilise les noms de variables de la transcription
    (``x``, ``u``, ``v``...) ; la tete Aleph utilise ``v0``, ``v1``... Le
    renommage passe par la position de chaque variable publiee dans la tete
    (``TaskSpec.published_vars``) : la position ``0`` designe le premier
    argument **apres** la grille.
    """
    conclusion = spec.published.conclusion
    rename = {}
    for published_name, position in spec.published_vars.items():
        index = position + 1                  # l'argument 0 est la grille
        if index < len(head_args):
            rename[published_name] = variables[head_args[index]]
    target = tuple(rename.get(part, part) for part in conclusion.target)
    value = tuple(rename.get(part, part) for part in conclusion.value)
    exclude = tuple(rename.get(part, part) for part in conclusion.exclude)
    return rk.Conclusion(conclusion.kind, target, value, exclude)


# --------------------------------------------------------------------------- #
# 8. Rang des regles publiees dans l'enumeration canonique
# --------------------------------------------------------------------------- #

def enumerate_recipes_ranks(keys: Sequence[str],
                            grammar: rs.GRAMMAR = rs.GRAMMAR) -> dict[str, int]:
    """Rang de chaque cle canonique dans l'ordre de generation de l'enumeration.

    Le rang est le nombre de recettes canoniques engendrees **avant** la regle
    : c'est le cout d'hypotheses examinees de l'enumeration, comparable au
    compteur de clauses d'Aleph.

    La generation complete est lourde (de l'ordre du million de recettes) :
    l'appel est explicite et separe de la confrontation elle-meme.

    Parameters
    ----------
    keys:
        Cles canoniques cherchees.
    grammar:
        Grammaire de reference.

    Returns
    -------
    dict[str, int]
        Rang (1 pour la premiere) de chaque cle trouvee ; les cles absentes
        sont omises.
    """
    wanted = set(keys)
    ranks: dict[str, int] = {}
    recipes = rs.enumerate_recipes(grammar=grammar)
    for index, recipe in enumerate(recipes, start=1):
        key = rs.canonical_key(recipe)
        if key in wanted:
            ranks[key] = index
            if len(ranks) == len(wanted):
                break
    del recipes
    return ranks


# --------------------------------------------------------------------------- #
# 9. Les taches et la confrontation
# --------------------------------------------------------------------------- #

def _tasks() -> list[TaskSpec]:
    """Les taches ILP de la confrontation.

    Une tache par regle publiee dont la grappe d'atomes est exprimable en
    predicats de fond alignes sur les arguments de la tete. La regle
    ``naked_pair`` est exclue : son liant ``XS`` n'est pas un atome (voir
    la docstring du module).
    """
    naked_single = next(r for r in rk.TRANSCRIPTIONS if r.name == "naked_single")
    hidden_single = next(r for r in rk.TRANSCRIPTIONS if r.name == "hidden_single")
    pointing_row = next(
        r for r in rk.TRANSCRIPTIONS
        if r.name == "pointing_pair"
        and any(isinstance(term, rk.Binder) and term.symbol == "L"
                for term in r.motif))
    x_wing = next(r for r in rk.TRANSCRIPTIONS if r.name == "x_wing")
    bounds = rs.GRAMMAR.card_bounds
    return [
        TaskSpec(
            name="naked_single",
            target="naked_single",
            arg_kinds=("cell",),
            published=naked_single,
            published_vars={"x": 0},
            background=(Background("card", (0,)),),
            variants=bounds,
        ),
        TaskSpec(
            name="hidden_single",
            target="hidden_single",
            arg_kinds=("unit", "value"),
            published=hidden_single,
            published_vars={"u": 0, "v": 1},
            background=(
                Background("spots", (0, 1)),
                Background("only", (0, 1)),
            ),
            variants=bounds,
        ),
        TaskSpec(
            name="pointing_pair",
            target="pointing_pair",
            arg_kinds=("block", "value", "row"),
            published=pointing_row,
            published_vars={"b": 0, "v": 1, "l": 2},
            background=(
                Background("spots", (0, 1)),
                Background("in", (0, 1, 2)),
            ),
            variants=bounds,
        ),
        TaskSpec(
            name="x_wing",
            target="x_wing",
            arg_kinds=("row", "row", "value"),
            published=x_wing,
            published_vars={"r1": 0, "r2": 1, "v": 2},
            background=(
                Background("spots2", (0, 1, 2)),
                Background("eq_aligned", (0, 1, 2)),
            ),
            variants=bounds,
        ),
    ]


#: Les taches de la confrontation, construites une fois.
TASKS: tuple[TaskSpec, ...] = tuple(_tasks())


def confront_ilp(puzzles: Sequence[str], solutions: dict[str, Sequence[int]],
                 *, specs: Optional[Sequence[TaskSpec]] = None,
                 config: Optional[AlephConfig] = None,
                 max_grids: int = 8, swipl: Optional[str] = None,
                 grid_budget: int = 8,
                 enumeration_ranks: Optional[dict[str, int]] = None
                 ) -> ConfrontationResult:
    """Confrontation complete : Aleph sur les grilles, sonde contre l'oracle.

    Parameters
    ----------
    puzzles:
        Grilles du corpus.
    solutions:
        Solutions certifiees, indexees par grille.
    specs:
        Taches a executer ; defaut : toutes les taches declarees.
    config:
        Parametrage Aleph.
    max_grids:
        Nombre maximal de grilles d'entrainement.
    swipl:
        Chemin de l'executeur Prolog.
    grid_budget:
        Nombre de grilles par recette pour la sonde (``screen``).
    enumeration_ranks:
        Rangs deja mesures (voir ``enumerate_recipes_ranks``) ; calcule ici
        s'ils sont absents.

    Returns
    -------
    ConfrontationResult
        La mesure, tache par tache.
    """
    if config is None:
        config = AlephConfig()
    if specs is None:
        specs = TASKS
    executable = swipl or find_swipl()
    if executable is None or not aleph_available(executable):
        # Un executeur Prolog sans le pack ``aleph`` n'est pas un moteur : la
        # confrontation n'a pas eu lieu, elle n'est pas non plus un echec
        # d'execution. Les deux cas rendent le meme statut, dit au lecteur.
        return ConfrontationResult(
            status="not_run",
            engine="Aleph 5 via SWI-Prolog",
        )
    results: list[TaskResult] = []
    for spec in specs:
        result = TaskResult(spec=spec)
        try:
            program = build_aleph_program(spec, puzzles, config, max_grids=max_grids)
            started = time.monotonic()
            clauses, total, _raw = run_aleph(program, config=config, swipl=executable)
            result.elapsed_s = time.monotonic() - started
        except (RuntimeError, ValueError, rk.RecipeError) as exc:
            result.error = str(exc)
            results.append(result)
            continue
        result.clauses_constructed = total
        result.clauses = clauses
        recipes: list[rk.Recipe] = []
        for clause in clauses:
            recipe, reason = transcribe_clause(clause, spec)
            if recipe is None:
                result.untranscribed.append((clause.text, reason))
                continue
            recipes.append(recipe)
        result.recipes = recipes
        if recipes:
            result.screen = rs.screen(
                recipes, puzzles, solutions, grids_per_recipe=grid_budget)
            published_key = rs.canonical_key(spec.published)
            result.same_as_published = any(
                rs.canonical_key(recipe) == published_key for recipe in recipes
            )
        results.append(result)

    if enumeration_ranks is None:
        enumeration_ranks = enumerate_recipes_ranks(
            [rs.canonical_key(spec.published) for spec in specs])
    comparison: list[dict[str, object]] = []
    for result in results:
        key = rs.canonical_key(result.spec.published)
        comparison.append({
            "task": result.spec.name,
            "aleph_clauses_constructed": result.clauses_constructed,
            "enumeration_rank": enumeration_ranks.get(key),
            "same_as_published": result.same_as_published,
        })
    return ConfrontationResult(
        status="run",
        engine="Aleph 5 via SWI-Prolog",
        tasks=results,
        enumeration_ranks=dict(enumeration_ranks),
        comparison=comparison,
    )


# --------------------------------------------------------------------------- #
# 10. Mesure publiee, rendu et ligne de commande
# --------------------------------------------------------------------------- #

#: Rangs des regles publiees dans l'enumeration canonique, mesures sur la
#: grammaire de reference (generation complete : 29,6 s), indices par cle
#: canonique. Le rang est le nombre de recettes engendrees avant la regle.
PUBLISHED_ENUMERATION_RANKS: dict[str, int] = {
    rs.canonical_key(spec.published): rank
    for spec, rank in zip(TASKS, (1, 207034, 594220, 1410161))
}

#: Mesure publiee de la confrontation (huit premieres grilles du corpus du
#: pilote, parametrage ``AlephConfig`` par defaut). C'est une **mesure
#: enregistree**, rejouable par ``confront_ilp`` quand le moteur est present
#: et par la ligne de commande ; elle n'est jamais recalculée a l'import.
PUBLISHED_MEASUREMENT: dict[str, object] = {
    "status": "run",
    "engine": "Aleph 5 via SWI-Prolog 9.2.9 (pack aleph, WSL Ubuntu 26.04)",
    "module": "MyIA.AI.Notebooks/Sudoku/scripts/recipe_ilp.py",
    "source": "#30417 point 1 ; mesuree sur le corpus du pilote, 2026-12-25",
    "protocol": {
        "training_grids": 8,
        "fitness_grids_per_recipe": 8,
        "aleph": {"clauselength": AlephConfig.clauselength,
                  "depth": AlephConfig.depth,
                  "minpos": AlephConfig.minpos,
                  "noise": AlephConfig.noise},
        "vocabulary": "atomes du noyau executable : CARD, SPOTS, ONLY, IN, EQ_ALIGNED",
        "examples": (
            "positifs = les liaisons ou la regle publiee declenche ; "
            "negatifs = les autres liaisons du meme domaine"),
        "determinism": (
            "aucune graine : Aleph n'echantillonne pas, les exemples sont "
            "fixes (les huit premieres grilles du corpus) et la recherche "
            "est deterministe"),
    },
    "tasks": [
        {
            "task": "naked_single",
            "induced": "naked_single(A,B) :- card_1_1(A,B).",
            "clauses_constructed": 2,
            "enumeration_rank": 1,
            "same_as_published": True,
            "screen": {"status": "sound_useful", "eliminations": 239,
                       "placements": 74},
        },
        {
            "task": "hidden_single",
            "induced": "hidden_single(A,B,C) :- spots_1_1(A,B,C).",
            "clauses_constructed": 2,
            "enumeration_rank": 207034,
            "same_as_published": True,
            "screen": {"status": "sound_useful", "eliminations": 434,
                       "placements": 259},
        },
        {
            "task": "pointing_pair",
            "induced": "pointing_pair(A,B,C,D) :- spots_2_3(A,B,C), in(A,B,C,D).",
            "clauses_constructed": 10,
            "enumeration_rank": 594220,
            "same_as_published": False,
            "gap": (
                "borne SPOTS[2,3] au lieu de SPOTS[2,9] : sous le premisse "
                "IN(b, v, l), tous les spots de v du bloc b sont dans la ligne "
                "l, et un bloc croise une ligne en exactement trois cases ; la "
                "borne haute 9 est donc inatteignable et les deux bornes sont "
                "equivalentes sur toute grille, pas seulement sur le corpus. "
                "La regle induite est semantiquement la regle publiee, saine, "
                "et de meme comportement ; seule la cle canonique differe par "
                "la borne"),
            "screen": {"status": "sound_useful", "eliminations": 14,
                       "placements": 0},
        },
        {
            "task": "x_wing",
            "induced": "x_wing(A,B,C,D) :- spots2_2_2(A,C,B,D), eq_aligned(A,C,B,D).",
            "clauses_constructed": 27,
            "enumeration_rank": 1410161,
            "same_as_published": True,
            "screen": {"status": "sound_useful", "eliminations": 1,
                       "placements": 0},
        },
    ],
    "out_of_scope": {
        "naked_pair": (
            "le noyau exprime l'appartenance de deux cases a une unite par le "
            "liant XS, qui n'est pas un atome : une tache limitee aux atomes du "
            "noyau ne peut pas lier deux cases a une unite ; la limite est "
            "declaree, la regle n'est pas approchee"),
    },
    "rediscovered": (
        "3 regles sur 4 a l'identique (cle canonique egale), la quatrieme "
        "equivalente a la borne haute pres (SPOTS[2,3] au lieu de [2,9], "
        "borne 9 inatteignable sous IN)"),
    "cost": (
        "Aleph atteint ces regles avec 2 a 27 clauses candidates construites ; "
        "l'enumeration canonique doit engendrer 1 a 1 410 161 recettes avant de "
        "les atteindre"),
    "budget_note": (
        "les deux compteurs ne sont pas la meme unite : clauses construites par "
        "un moteur de couverture d'un cote, recettes canoniques engendrees de "
        "l'autre ; c'est une comparaison d'hypotheses examinees, aucune egalite "
        "de budget n'est revendiquee"),
    "engine_absence": (
        "sans SWI-Prolog et le pack aleph, la confrontation reste not_run et "
        "le module le dit"),
}


def render_markdown(measurement: dict[str, object]) -> str:
    """Tableau de la confrontation : regle induite, cout des deux recherches."""
    protocol = measurement["protocol"]
    assert isinstance(protocol, dict)
    lines: list[str] = [
        f"Moteur : {measurement['engine']}",
        f"Entrainement : {protocol['training_grids']} grilles ; "
        f"vocabulaire : {protocol['vocabulary']}",
        f"Determinisme : {protocol['determinism']}",
        "",
        "| Tache | Clause induite | Clauses construites (Aleph) | "
        "Rang dans l'enumeration | Regle publiee | Sonde |",
        "|---|---|---:|---:|---|---|",
    ]
    tasks = measurement["tasks"]
    assert isinstance(tasks, list)
    for task in tasks:
        assert isinstance(task, dict)
        screen = task["screen"]
        assert isinstance(screen, dict)
        verdict = (
            f"{screen['status']} ({screen['eliminations']} elim., "
            f"{screen['placements']} plac.)")
        same = ("identique" if task["same_as_published"]
                else "equivalente (borne)")
        lines.append(
            f"| {task['task']} | `{task['induced']}` | "
            f"{task['clauses_constructed']} | {task['enumeration_rank']} | "
            f"{same} | {verdict} |")
    for name, reason in measurement["out_of_scope"].items():
        lines += ["", f"- **{name}** (hors perimetre) : {reason}"]
    lines += ["", str(measurement["cost"]), "", str(measurement["budget_note"]), ""]
    return "\n".join(lines)


def main(argv: Optional[Sequence[str]] = None) -> int:
    """Rejoue la confrontation sur le corpus du pilote et l'imprime.

    Sans moteur, la ligne de commande rend la mesure publiee et dit que le
    rejeu n'a pas eu lieu ; elle n'invente jamais un resultat.
    """
    import argparse

    here = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(
        description="Confrontation des recettes Sudoku au moteur ILP "
                    "(Aleph via SWI-Prolog), #30417 point 1.")
    parser.add_argument("--corpus-dir", type=Path, default=here / "Puzzles")
    parser.add_argument("--grids", type=int, default=8)
    parser.add_argument("--json", type=Path)
    parser.add_argument("--markdown", action="store_true")
    args = parser.parse_args(argv)

    import recipe_compare as rc

    puzzles, solutions = rc.load_corpus(args.corpus_dir, limit=args.grids)
    result = confront_ilp(
        puzzles, solutions, max_grids=args.grids,
        grid_budget=args.grids, enumeration_ranks=dict(PUBLISHED_ENUMERATION_RANKS))
    payload: dict[str, object] = {"measurement": PUBLISHED_MEASUREMENT,
                                  "replay": result.as_dict()}
    if args.json is not None:
        args.json.write_text(json.dumps(payload, indent=1, sort_keys=True) + "\n",
                             encoding="utf-8", newline="\n")
    if args.markdown:
        sys.stdout.write(render_markdown(PUBLISHED_MEASUREMENT) + "\n")
    sys.stdout.write(f"rejeu : {result.status}\n")
    for task in result.tasks:
        sys.stdout.write(f"  {task.spec.name}: clauses={task.clauses_constructed} "
                         f"identique={task.same_as_published} erreur={task.error!r}\n")
    return 0 if result.status == "run" else 3


if __name__ == "__main__":
    raise SystemExit(main())
