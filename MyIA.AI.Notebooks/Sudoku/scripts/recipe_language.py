"""Langage de motifs fixe et fonction objectif de memorisabilite (#26242, etape 1).

Le mainteneur demande une fonction objectif calculable pour les regles d'inference
du Sudoku : la longueur de description de la *recette* d'une regle sous un langage
de motifs fixe et ecrit. Cette longueur sert de proxy de la complexite de
Kolmogorov de la recette et de sa memorisabilite humaine (issue #26242, etape 1).

Deux principes gouvernent ce module.

1. Le langage et la regle de cout sont **figes avant la mesure**. Aucun score n'est
   ajuste pour retrouver un ordre attendu : les egalites et les inversions de
   l'intuition se publient telles quelles.
2. La recette doit etre **fidele** au code de l'organe
   (`scripts/inference_trace.py`) : chaque entree de `RECIPES` cite les lignes qui
   la fondent, et le test verifie que le vocabulaire est ferme et que chaque plage
   citee est exactement la methode cible (`recompute_recipe_evidence.py`, #30995).

Historique du langage (mesure, pas choix apres coup)
----------------------------------------------------
La version 1 du vocabulaire (loci, valeurs, liens, guards, conclusions) a ete
figee puis confrontee aux 25 regles de l'organe : 24 elements de motif n'y avaient
pas de symbole, sur 20 des 25 regles. Le manque etait systematique -- les
*conditions de geometrie* (les places d'une valeur sont toutes dans telle unite,
deux paires partagent une case, un rectangle a cheval sur deux blocs) et les
*comparaisons de cardinalite* (`2 <= |candidats| <= 3`). La version 2, figee
ci-dessous avant tout score, ajoute ces primitives. Ce qu'elle ajoute est publie
et compte pour le langage, pas pour une regle isolee.

Lot 10 de #27533 (``finned_x_wing``, ``finned_swordfish``) : leurs deux recettes
n'ajoutent AUCUN symbole. Elles composent des terminaux existants -- ``IN`` avec
le role libre ``fins`` (deja employe avec ``spots``, ``card`` ou ``extras``) et
``XS`` pour la borne d'au plus trois ailerons dans un bloc -- et concluent par
``ELIM``, l'elimination ne couvrant pas toute l'unite. Le langage reste donc en
v2 : ce lot mesure deux regles de plus, il n'etend pas la mesure.

Lot 11 de #27533 (``empty_rectangle``) : sa recette n'ajoute AUCUN symbole non
plus. Elle reprend ``B``, ``V``, ``SPOTS[2,4]`` et ``IN`` -- le suffixe libre
``L+C`` disant que les places de la valeur tiennent dans une ligne et une
colonne du bloc -- puis ``C`` pour l'unite du lien fort ``S`` et ``OUT(s,B)``
pour ses deux cases hors du bloc ; le cas transpose (lien fort en ligne) est
compte dans ``variants``. Le langage reste en v2.

Lot BUG+1 : la version 3 ajoute deux predicats globaux pour les cases vides
et les occurrences par unite. Les recettes precedentes restent inchangees ;
les scores reposent desormais sur ce vocabulaire etendu, defini ici avant leur
nouvelle mesure.

La version 4 distingue les chaines de candidats individuels et l'incompatibilite
d'une cible avec leurs deux extremites : voir deux cases ne suffit pas lorsque
deux candidats partagent une meme case.

La version 5 ajoute deux symboles pour les ensembles presque verrouilles :
l'ensemble lui-meme (`ALS`) et le candidat commun restreint de deux ensembles
(`RESTRICTED_COMMON`). La recette d'ALS-XZ est courte parce que l'ensemble est
emballe dans un terminal, quelle que soit sa taille.

La version 6 ajoute quatre symboles pour Sue de Coq : le noyau pris sur une
intersection (`CORE`), un secteur de la ligne ou du bloc (`SECTOR`, deux fois),
l'absence de candidat commun aux secteurs (`DISJOINT`) et le compte exact des
candidats sur l'ensemble (`COUNT_LOCKED`).

Regle de cout
-------------
Tout symbole terminal coute 1 ; il n'y a pas de cout de composition. Un parametre
fait partie du symbole (`SPOTS=2`, `CARD[2,3]`, `PATH(>=3)` coutent 1). Consequence
assumee : `naked_pair`, `naked_triple` et `naked_quad` ont le meme score, la recette
etant la meme a la borne pres ; de meme `x_chain` est courte, parce que le langage
emballe une chaine bornee dans un seul terminal -- c'est exactement ce que le
mainteneur demande d'inscrire dans le langage.

Le score d'une regle vaut `len(motif) + 1` : la conclusion (`PLACE`, `ELIM`,
`ELIM_U`) est elle aussi un symbole de la description. Comme toutes les conclusions
coutent 1, l'ordre induit par le score est identique a celui du seul motif.

Ce que le module ne dit pas
---------------------------
Il ne dit pas qu'une regle courte est *meilleure* : il dit combien de symboles il
faut pour l'enoncer. La confrontation au reel se fait ailleurs, par la couverture
mesuree des grilles (volet 3) et par l'enumeration sous Lean (volet 4).
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass
from typing import Final, Iterable, Mapping

# --------------------------------------------------------------------------- #
# 1. Le langage : vocabulaire ferme (v5, fige avant la mesure)
# --------------------------------------------------------------------------- #

#: Loci et quantifications.
LOCI: Final[Mapping[str, str]] = {
    "U": "une unite quelconque des 27 (ligne, colonne ou bloc), quantifiee",
    "L": "une ligne",
    "C": "une colonne",
    "B": "un bloc",
    "X": "une case",
    "XS": "n cases d'une meme unite",
    "P": "une paire de cases alignees (meme ligne ou meme colonne)",
    "K": "deux cases d'un meme bloc",
}

#: Valeurs et candidats.
VALUES: Final[Mapping[str, str]] = {
    "V": "une valeur",
    "VS": "n valeurs",
    "CARD": "la cardinalite de l'ensemble des candidats d'une case",
    "SPOTS": "le nombre de places d'une valeur dans une unite",
    "ONLY": "une valeur n'a qu'une place dans une unite",
}

#: Predicats de geometrie (ajoutes en v2 : ils manquaient a 20 des 25 regles).
GEOMETRY: Final[Mapping[str, str]] = {
    "SEES": "x et y se voient (meme unite)",
    "NOSEES": "x et y ne se voient pas",
    "IN": "les places d'une valeur sont toutes dans l'unite nommee",
    "SHARE": "deux paires de cases partagent n case(s)",
    "RECT": "un rectangle de quatre cases, a cheval sur exactement n blocs",
    "DIAG": "deux cases diagonalement opposees dans leur rectangle",
    "EMPTY": "n cases non donnees (vides au depart)",
    "SOLVED": "n cases deja resolues",
}

#: Liens entre candidats et structures de chaine.
LINKS: Final[Mapping[str, str]] = {
    "S": "lien fort : une valeur a exactement deux places dans une unite",
    "W": "lien faible : une case porte deux candidats (case bivalue)",
    "ALT": "chaine alternee de liens forts et faibles, de longueur bornee",
    "PATH": "chaine simple de cases qui se voient, de longueur bornee",
    "COLOR": "composante connexe coloree en n couleurs le long des liens forts",
    "CONFLICT": "deux cases de meme couleur se voient",
    "OUT": "les places du lien fort sont hors du motif nomme",
    "XOR_CANDIDATES": "liens exclusifs entre candidats dans une case ou une unite",
    "OPPOSITE_CONFLICTS": "le candidat cible contredit les deux couleurs",
    "AIC_PATH": "chaine simple bornee de candidats, alternant liens forts et faibles, forte aux deux bouts",
    "ENDPOINT_CONFLICTS": "le candidat cible est incompatible avec chacune des deux extremites",
    "ALS": "ensemble presque verrouille : k cases d'une meme unite portant k+1 valeurs",
    "RESTRICTED_COMMON": "un candidat commun dont toutes les places d'un ensemble "
                         "voient toutes celles de l'autre",
    "CORE": "deux ou trois cases de l'intersection d'une ligne et d'un bloc portant "
            "au moins deux candidats de plus que de cases",
    "SECTOR": "cases de la ligne ou du bloc, hors de l'intersection, qui partagent "
              "un candidat avec le noyau",
    "DISJOINT": "deux ensembles de cases sans candidat commun",
    "COUNT_LOCKED": "un ensemble de cases portant autant de candidats que de cases",
}

#: Guards et hypotheses.
GUARDS: Final[Mapping[str, str]] = {
    "NEQ": "deux ensembles sont distincts",
    "EQ": "deux ensembles sont identiques",
    "HYP_UNIQUE": "hypothese que la grille a une solution unique",
    "BUG_BIVALUES": "toutes les cases vides sont bivalentes sauf une trivalue",
    "BUG_TWICE": "apres retrait du candidat, chaque chiffre manquant a deux places dans chaque unite",
}

#: Conclusions possibles d'une recette.
CONCLUSIONS: Final[Mapping[str, str]] = {
    "PLACE": "placer la valeur dans la case",
    "ELIM": "eliminer la valeur de la case",
    "ELIM_U": "eliminer la valeur des cases de l'unite hors du motif",
}

#: Un element que le langage ne couvre pas encore. Un `UNKNOWN` dans `RECIPES`
#: est refuse par les tests : il signale une recette non transcrite, pas une
#: recette valide.
UNKNOWN: Final = "UNKNOWN"

VOCABULARY: Final[Mapping[str, str]] = {
    **LOCI,
    **VALUES,
    **GEOMETRY,
    **LINKS,
    **GUARDS,
    **CONCLUSIONS,
    UNKNOWN: "element hors du langage : a trancher, jamais a convertir en voisin",
}

#: Symboles qui exigent un parametre : un `CARD` nu ne dit rien, un `XS` nu non plus.
_NEEDS_SUFFIX: Final[frozenset[str]] = frozenset(
    {"XS", "VS", "CARD", "SPOTS", "IN", "SHARE", "RECT", "SOLVED", "EMPTY", "ALT",
     "PATH", "COLOR", "OUT", "AIC_PATH"}
)

#: Symboles qui n'en prennent pas : un suffixe y serait du bruit de lecture.
#: Les roles d'un motif (`SEES(x,r1)` contre `SEES(p,w1)`) ne sont pas des
#: parametres : deux occurrences du meme terminal s'ecrivent pareil.
_NO_SUFFIX: Final[frozenset[str]] = frozenset(
    {"U", "L", "C", "B", "X", "P", "K", "V", "ONLY", "SEES", "NOSEES", "DIAG",
     "S", "W", "CONFLICT", "NEQ", "EQ", "HYP_UNIQUE", "BUG_BIVALUES", "BUG_TWICE",
     "XOR_CANDIDATES", "OPPOSITE_CONFLICTS", "ENDPOINT_CONFLICTS",
     "ALS", "RESTRICTED_COMMON", "CORE", "SECTOR", "DISJOINT", "COUNT_LOCKED",
     "PLACE", "ELIM", "ELIM_U"}
)

#: Un symbole est un nom du vocabulaire, suivi d'un suffixe parmi : `(...)` libre,
#: `[a,b]` intervalle, ou une comparaison `=n`, `<=n`, `>=n`, `<n`, `>n`.
_SYMBOL_RE: Final = re.compile(
    r"^(?P<name>[A-Z_]+)(?P<suffix>\([^()]*\)|\[[0-9]+,[0-9]+\]|(?:<=|>=|=|<|>)[0-9]+)?$"
)


def parse_symbol(symbol: str) -> tuple[str, str | None]:
    """Decompose un symbole en (nom, suffixe) ; leve si l'ecriture est hors langage.

    >>> parse_symbol("SPOTS=2")
    ('SPOTS', '=2')
    >>> parse_symbol("CARD[2,3]")
    ('CARD', '[2,3]')
    >>> parse_symbol("XS(2)")
    ('XS', '(2)')
    >>> parse_symbol("NAKED")
    Traceback (most recent call last):
    ...
    ValueError: symbole hors du langage : 'NAKED'
    >>> parse_symbol("SPOTS")
    Traceback (most recent call last):
    ...
    ValueError: symbole sans son parametre : 'SPOTS'
    """
    match = _SYMBOL_RE.match(symbol.strip())
    if match is None:
        raise ValueError(f"symbole hors du langage : {symbol!r}")
    name = match.group("name")
    suffix = match.group("suffix")
    if name == UNKNOWN:
        return name, suffix
    if name in _NEEDS_SUFFIX:
        if suffix is None:
            raise ValueError(f"symbole sans son parametre : {symbol!r}")
        return name, suffix
    if name in _NO_SUFFIX:
        if suffix is not None:
            raise ValueError(f"symbole qui ne prend pas de parametre : {symbol!r}")
        return name, None
    raise ValueError(f"symbole hors du langage : {symbol!r}")


def is_well_formed(symbol: str) -> bool:
    """Vrai si le symbole appartient au langage ferme (parametre compris)."""
    try:
        parse_symbol(symbol)
    except ValueError:
        return False
    return True


def is_unknown(symbol: str) -> bool:
    """Vrai si le symbole est un `UNKNOWN(...)` non tranche."""
    try:
        name, _ = parse_symbol(symbol)
    except ValueError:
        return False
    return name == UNKNOWN


# --------------------------------------------------------------------------- #
# 2. La fonction objectif
# --------------------------------------------------------------------------- #


@dataclass(frozen=True)
class Recipe:
    """Recette d'une regle : un motif, une conclusion, et sa preuve dans le code.

    Attributes
    ----------
    rule:
        Nom de la regle, tel qu'il figure dans `InferenceSolver.RULE_ORDER`.
    motif:
        Symboles du langage, dans l'ordre de lecture de la recette.
    conclusion:
        Symbole de conclusion (`PLACE`, `ELIM` ou `ELIM_U`).
    evidence:
        Reference `fichier:ligne` des lignes de l'organe qui fondent la recette.
    variants:
        Nombre de variantes que l'implementation traite sous ce meme nom de regle.
        Un nom de regle n'est pas une technique : `unique_rectangle` en porte six.
    """

    rule: str
    motif: tuple[str, ...]
    conclusion: str
    evidence: str = ""
    variants: int = 1

    @property
    def score(self) -> int:
        """Longueur de description : un symbole par element, plus la conclusion."""
        return len(self.motif) + 1

    @property
    def tokens(self) -> tuple[str, ...]:
        """Motif puis conclusion."""
        return self.motif + (self.conclusion,)

    def describe(self) -> str:
        """Recette en une ligne, dans l'ordre de lecture."""
        return " ".join(self.tokens)


#: Recettes des 33 regles de l'organe, transcrites depuis
#: `MyIA.AI.Notebooks/Sudoku/scripts/inference_trace.py` (lignes citees).
#:
#: Ordre de `InferenceSolver.RULE_ORDER`, qui est aussi l'ordre d'application.
RECIPES: Final[Mapping[str, Recipe]] = {
    recipe.rule: recipe
    for recipe in (
        Recipe("naked_single", ("X", "CARD=1"), "PLACE", "inference_trace.py:335-345"),
        Recipe("hidden_single", ("U", "V", "SPOTS=1"), "PLACE", "inference_trace.py:347-365"),
        Recipe("naked_pair", ("U", "XS(2)", "CARD=2", "EQ"), "ELIM_U",
               "inference_trace.py:367-397"),
        Recipe("naked_triple", ("U", "XS(3)", "CARD[2,3]", "VS(3)"), "ELIM_U",
               "inference_trace.py:500-540"),
        Recipe("naked_quad", ("U", "XS(4)", "CARD[2,4]", "VS(4)"), "ELIM_U",
               "inference_trace.py:500-540"),
        Recipe("hidden_pair", ("U", "VS(2)", "SPOTS<=2", "XS(2)"), "ELIM",
               "inference_trace.py:548-584"),
        Recipe("hidden_triple", ("U", "VS(3)", "SPOTS<=3", "XS(3)"), "ELIM",
               "inference_trace.py:548-584"),
        Recipe("hidden_quad", ("U", "VS(4)", "SPOTS<=4", "XS(4)"), "ELIM",
               "inference_trace.py:548-584"),
        Recipe("pointing_pair", ("B", "V", "SPOTS>=2", "L", "IN(spots,L)"), "ELIM_U",
               "inference_trace.py:399-428"),
        Recipe("locked_claiming", ("U", "V", "SPOTS>=2", "B", "IN(spots,B)"), "ELIM_U",
               "inference_trace.py:595-630"),
        Recipe("x_wing", ("V", "L", "L", "SPOTS=2", "EQ"), "ELIM_U",
               "inference_trace.py:430-480"),
        Recipe("swordfish", ("V", "U", "U", "U", "SPOTS[2,3]", "IN(spots,U*3)"), "ELIM_U",
               "inference_trace.py:640-690"),
        Recipe("jellyfish", ("V", "U", "U", "U", "U", "SPOTS[2,4]", "IN(spots,U*4)"),
               "ELIM_U", "inference_trace.py:640-690"),
        Recipe("finned_x_wing",
               ("V", "L", "L", "SPOTS>=2", "IN(spots,U*2)", "IN(fins,B)",
                "XS(<=3)"), "ELIM", "inference_trace.py:700-780"),
        Recipe("finned_swordfish",
               ("V", "U", "U", "U", "SPOTS>=2", "IN(spots,U*3)", "IN(fins,B)",
                "XS(<=3)"), "ELIM", "inference_trace.py:700-780"),
        Recipe("skyscraper",
               ("V", "S", "S", "SHARE(1)", "NOSEES", "SEES", "SEES"),
               "ELIM", "inference_trace.py:812-870"),
        Recipe("two_string_kite", ("V", "S", "S", "K", "SEES", "SEES"),
               "ELIM", "inference_trace.py:872-910"),
        Recipe("empty_rectangle",
               ("B", "V", "SPOTS[2,4]", "IN(spots,L+C)", "C", "S",
                "OUT(s,B)", "SEES", "SEES"), "ELIM",
               "inference_trace.py:1727-1776", variants=2),
        Recipe("xy_wing",
               ("W", "W", "W", "SEES", "SEES", "SEES",
                "SEES"), "ELIM", "inference_trace.py:914-962"),
        Recipe("xyz_wing",
               ("X", "CARD=3", "W", "W", "W", "SEES", "SEES",
                "SEES", "SEES", "SEES"), "ELIM",
               "inference_trace.py:964-1004"),
        Recipe("remote_pairs",
               ("VS(2)", "X", "CARD=2", "PATH(odd,>=3)", "SEES", "SEES"),
               "ELIM", "inference_trace.py:1035-1084"),
        Recipe("xy_chain",
               ("V", "X", "CARD=2", "PATH(>=3)", "SEES", "SEES"), "ELIM",
               "inference_trace.py:1165-1192"),
        Recipe("x_chain", ("V", "ALT(>=3)", "SEES", "SEES"), "ELIM",
               "inference_trace.py:1086-1130"),
        Recipe("simple_coloring",
               ("V", "S", "COLOR(2)", "CONFLICT", "SEES", "SEES"), "ELIM",
               "inference_trace.py:1563-1659"),
        Recipe("w_wing",
               ("W", "W", "NOSEES", "S", "OUT(s,wings)", "SEES",
                "SEES", "SEES", "SEES"), "ELIM",
               "inference_trace.py:1661-1723"),
        Recipe("unique_rectangle",
               ("HYP_UNIQUE", "RECT(2B)", "EMPTY(4X)", "V", "V", "CARD=2", "CARD>2",
                "CARD=3", "EQ", "P", "VS(m)", "IN(card,extras)", "P", "IN(spots,U)",
                "DIAG", "IN(spots,2L2C)"), "ELIM", "inference_trace.py:1277-1330",
               variants=6),
        Recipe("hidden_rectangle",
               ("HYP_UNIQUE", "RECT(2B)", "EMPTY(4X)", "V", "V", "CARD=2",
                "IN(spots,L+C)"), "ELIM", "inference_trace.py:1426-1462"),
        Recipe("avoidable_rectangle",
               ("HYP_UNIQUE", "RECT(2B)", "EMPTY(4X)", "SOLVED(3)", "DIAG",
                "SOLVED(2)", "P", "CARD=2"), "ELIM", "inference_trace.py:1464-1540",
               variants=2),
        Recipe("bug_plus_one", ("HYP_UNIQUE", "BUG_BIVALUES", "BUG_TWICE"),
               "PLACE", "inference_trace.py:1817-1852"),
        Recipe("xor_coloring", ("XOR_CANDIDATES", "COLOR(2)", "OPPOSITE_CONFLICTS"),
               "ELIM", "inference_trace.py:1854-1927"),
        Recipe("aic", ("AIC_PATH(<=9)", "ENDPOINT_CONFLICTS"), "ELIM",
               "inference_trace.py:1929-1990"),
        Recipe("als_xz",
               ("ALS", "ALS", "RESTRICTED_COMMON", "SEES", "SEES"),
               "ELIM", "inference_trace.py:1992-2062"),
        Recipe("sue_de_coq",
               ("CORE", "SECTOR", "SECTOR", "DISJOINT", "COUNT_LOCKED", "SEES"),
               "ELIM", "inference_trace.py:2064-2146"),
    )
}


# --------------------------------------------------------------------------- #
# 3. Lecture : table, JSON, controle de completude
# --------------------------------------------------------------------------- #


def scores(recipes: Mapping[str, Recipe] | None = None) -> dict[str, int]:
    """Score de chaque regle."""
    source = RECIPES if recipes is None else recipes
    return {rule: recipe.score for rule, recipe in source.items()}


def ranked(recipes: Mapping[str, Recipe] | None = None) -> list[Recipe]:
    """Recettes triees par score croissant, puis par nom de regle."""
    source = RECIPES if recipes is None else recipes
    return sorted(source.values(), key=lambda recipe: (recipe.score, recipe.rule))


def bad_symbols(recipes: Mapping[str, Recipe] | None = None) -> dict[str, list[str]]:
    """Symboles hors langage ou non tranches, par regle (vide = tout est valide)."""
    source = RECIPES if recipes is None else recipes
    problems: dict[str, list[str]] = {}
    for rule, recipe in source.items():
        bad = [token for token in recipe.tokens if not is_well_formed(token) or is_unknown(token)]
        if bad:
            problems[rule] = bad
    return problems


def unscored(rule_order: Iterable[str]) -> list[str]:
    """Regles de l'organe qui n'ont pas encore de recette."""
    return [rule for rule in rule_order if rule not in RECIPES]


def format_table(recipes: Mapping[str, Recipe] | None = None) -> str:
    """Table texte, une ligne par regle, du score le plus court au plus long."""
    lines = [
        "score  var  regle                recette",
        "-----  ---  -------------------  ------------------------------------------------",
    ]
    for recipe in ranked(recipes):
        lines.append(
            f"{recipe.score:5d}  {recipe.variants:3d}  {recipe.rule:<19}  {recipe.describe()}"
        )
    return "\n".join(lines)


def as_json(recipes: Mapping[str, Recipe] | None = None) -> str:
    """Table serialisee, pour un consommateur outille."""
    payload = [
        {
            "rule": recipe.rule,
            "score": recipe.score,
            "variants": recipe.variants,
            "motif": list(recipe.motif),
            "conclusion": recipe.conclusion,
            "evidence": recipe.evidence,
        }
        for recipe in ranked(recipes)
    ]
    return json.dumps(payload, ensure_ascii=False, indent=2)


def main(argv: list[str] | None = None) -> int:
    """CLI : `--table` (defaut) ou `--json`."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--table", action="store_true", help="table lisible (defaut)")
    output.add_argument("--json", action="store_true", help="table serialisee")
    args = parser.parse_args(argv)
    if args.json:
        print(as_json())
    else:
        print(format_table())
    return 0


if __name__ == "__main__":
    sys.exit(main())
