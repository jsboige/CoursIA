"""rule_purity -- frontiere explicite de l'inference pure, derivee du code par AST.

Volet 3 de l'EPIC #26242 (#27214). La demande du recetteur est textuelle :
« une regle qui encapsule une recherche ou une preuve par cas ne doit pas etre
presentee comme de l'inference pure au sens de cet epic ». Ce module rend cette
frontiere **mesurable** au lieu de la laisser a l'appreciation.

La classification est DERIVEE du code de ``inference_trace.py``, jamais declaree
ici :

- ``pure`` : la methode de la regle, et les methodes qu'elle appelle, n'enumerent
  aucun candidat de motif par combinaison et ne declarent aucune hypothese ;
- ``enumerative`` : la cloture d'appels de la methode contient au moins un
  ``itertools.combinations`` -- preuve par cas **bornee** sur le motif, sans essai
  de valeur. C'est de la preuve par cas au sens de l'epic, donc pas du pur
  raisonnement sur les indices ;
- ``uniqueness`` : la docstring de la methode se declare « technique d'unicite »
  -- la regle suppose la grille a solution unique. L'hypothese porte sur le
  corpus, pas sur les indices : elle est plus forte que les deux precedentes et
  l'emporte dans la classification (les trois rectangles enumerent aussi).

Trois faits sont mesures sur l'organe, pas supposes :

1. **Aucun appel d'essai de valeur** : la classe ``InferenceSolver`` ne
   contient aucun appel ``_backtrack``, la methode d'essai de valeur du carnet
   08. C'est le critere « sans gomme » de l'epic, verifie par AST sur l'appel
   nomme et non par la lecture de la prose du module ; ce que ce predicat ne
   voit pas est publie plus bas.
2. **La correspondance regle -> methode est conventionnelle** (``_<regle>``) :
   les 25 noms de ``RULE_ORDER`` ont leur methode, aucune table ecrite a la main
   ne peut deriver du code.
3. **L'enumeration se lit dans la cloture d'appels**, pas dans la seule methode
   d'entree : ``_naked_triple`` delegue a ``_naked_tuple``, ``_swordfish`` a
   ``_fish``. Juger sur la seule methode d'entree classerait ces regles ``pure``
   a tort.

Ce que la mesure ne couvre pas
------------------------------
Le predicat d'enumeration est **nomme** : un appel ``itertools.combinations``
dans la cloture. Il mesure la FORME de l'enumeration, pas la nature du
raisonnement. Les ecarts se comptent par FAMILLE, et non par le seul couple
``naked_pair`` / ``naked_triple`` ; ils sont mesures et figes par des tests
plutot que tus :

1. **Boucles explicites sur les candidats.** Une preuve par cas ecrite en
   boucles imbriquees n'est pas comptee. ``naked_pair`` sort ``pure`` alors que
   ``naked_triple`` sort ``enumerative``, deux motifs de meme nature dont le
   premier enumere par deux boucles, le second par ``combinations``.
2. **Les poissons.** ``x_wing`` sort ``pure`` : ``_x_wing_base`` enumere les
   paires d'unites par deux boucles ``for i`` / ``for j in range(i+1, ...)``.
   ``swordfish`` et ``jellyfish`` sortent ``enumerative`` parce que ``_fish``
   fait la meme chose par ``itertools.combinations(bases, n)`` ; la docstring de
   ``_fish`` dit elle-meme que le X-Wing couvre le fish n=2. Meme famille, meme
   raisonnement, deux classes par la forme de l'enumeration.
3. **Les chaines et parcours de graphe.** ``remote_pairs``, ``x_chain``,
   ``simple_coloring`` et ``xy_chain`` sortent ``pure`` alors que leurs
   docstrings decrivent un parcours en largeur, un coloriage ou une chaine.
   ``xy_chain`` est l'ecart le plus net : sa docstring se declare « preuve par
   cas bornee (deux cas pour la premiere case) », « de meme nature que
   ``xy_wing`` », et ``_xy_chain_from`` cherche la chaine par une fonction
   interne recursive (``walk``), sous l'hypothese « ``cur`` vaut ``link`` ».
   Aucun candidat n'est modifie pendant ce parcours -- les eliminations sont
   appliquees une fois la chaine trouvee -- donc ce n'est pas un essai de
   valeur ; mais c'est une preuve par cas au sens de l'epic, et la classe dit
   ``pure``. ``xy_wing``, de meme nature selon l'organe lui-meme, sort
   ``enumerative`` par sa seule forme d'enumeration.
4. **Le verdict « sans gomme » est un appel nomme, pas l'absence de
   recursion.** ``search_verdict()`` ne voit que les appels ``_backtrack`` :
   une recursion directe (comme le ``walk`` de ``_xy_chain_from``) ou un appel
   indirect via ``getattr(self, ...)`` n'est pas vu. Le verdict mesure donc
   l'absence de la gomme du carnet 08, jamais l'absence de toute recursion.

La frontiere publiee est donc celle de ce predicat ; elargir la mesure
(boucles imbriquees sur les candidats, recursion, appels indirects) est un autre
grain, et changer de predicat change les comptes.

Ordre des criteres (mainteneur, 04/12 puis 07/12)
-------------------------------------------------
Cette qualification ne dit **pas** qu'une regle existante vaudrait une regle
neuve, ni que les deux seraient egalement acceptables. Le critere principal de
l'epic #26242 est celui de la **recette courte** : la longueur de description
de la regle, c'est-a-dire la facilite de l'expliquer et de la retenir
(complexite de Kolmogorov). Il vit dans ``recipe_language.Recipe.score``, fige
avant toute mesure, et ce module le **consomme** sans le modifier.

La frontiere de l'inference pure est donc un axe **secondaire**, et la table
rend les regles dans l'ordre du critere principal. Les deux axes ne se
compensent pas : un score court ne rend pas une regle pure, une regle pure
n'est pas plus acceptable qu'une regle enumerative. Un lecteur qui veut un
verdict de memorisabilite lit la premiere colonne ; la classe ne vient
qu'ensuite.

Usage :

    python scripts/rule_purity.py --markdown
    python scripts/rule_purity.py --json /chemin/table.json
    python scripts/rule_purity.py --source /autre/inference_trace.py --markdown
"""
from __future__ import annotations

import argparse
import ast
import json
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

# ``inference_trace`` importe ``dlx_certificates``, qui vit un niveau au-dessus :
# les deux repertoires sont poses avant l'import, pour que le CLI fonctionne
# depuis n'importe quel cwd (meme bootstrap que les tests de la serie).
_SUDOKU = Path(__file__).resolve().parents[1]
for _p in (str(_SUDOKU), str(_SUDOKU / "scripts")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from inference_trace import InferenceSolver  # noqa: E402
import recipe_language as rl  # noqa: E402

FORMAT = "coursia.sudoku.purity"
VERSION = 1

#: Critere principal de la qualification (mainteneur #26242, 04/12 puis 07/12) :
#: la longueur de description de la recette, avant toute lecture de la classe
#: de purete.
PRIMARY_CRITERION = "recipe_length"

CLASS_PURE = "pure"
CLASS_ENUMERATIVE = "enumerative"
CLASS_UNIQUENESS = "uniqueness"

#: Vocabulaire ferme, dans l'ordre de severite croissante.
CLASSES: Tuple[str, ...] = (CLASS_PURE, CLASS_ENUMERATIVE, CLASS_UNIQUENESS)

#: Marqueur textuel par lequel l'organe declare lui-meme une technique d'unicite.
UNIQUENESS_MARKER = "technique d'unicite"

#: Nom du solveur dont les regles sont classifiees.
SOLVER_CLASS = "InferenceSolver"

#: Methode d'essai de valeur du carnet 08 : son appel est le critere « avec gomme ».
SEARCH_METHOD = "_backtrack"

SOURCE_DEFAULT = Path(__file__).with_name("inference_trace.py")


@dataclass(frozen=True)
class RulePurity:
    """Classification mesuree d'une regle d'inference."""

    rule: str
    klass: str
    entry_method: str
    closure: Tuple[str, ...]
    combination_lines: Tuple[int, ...]
    uses_uniqueness: bool

    @property
    def uses_enumeration(self) -> bool:
        return bool(self.combination_lines)

    def as_dict(self) -> Dict:
        return {
            "rule": self.rule,
            "klass": self.klass,
            "entry_method": self.entry_method,
            "closure": list(self.closure),
            "combination_lines": list(self.combination_lines),
            "uses_enumeration": self.uses_enumeration,
            "uses_uniqueness": self.uses_uniqueness,
        }


# ---------------------------------------------------------------------------
# Lecture du code : classe du solveur, methodes, appels
# ---------------------------------------------------------------------------


def parse_source(source: str, label: str = "<source>") -> ast.Module:
    """Parse le source ; leve ``ValueError`` si le texte n'est pas du Python."""
    try:
        return ast.parse(source)
    except SyntaxError as exc:  # pragma: no cover - garde d'entree
        raise ValueError(f"{label} : source Python illisible ({exc.msg})") from exc


def solver_class(tree: ast.Module, name: str = SOLVER_CLASS) -> ast.ClassDef:
    """Rend la classe ``name`` ; leve ``ValueError`` si elle est absente."""
    for node in tree.body:
        if isinstance(node, ast.ClassDef) and node.name == name:
            return node
    raise ValueError(f"source : classe {name!r} introuvable")


def method_index(cls: ast.ClassDef) -> Dict[str, ast.FunctionDef]:
    """Index nom -> methode de la classe (les ``@property`` sont exclues)."""
    index: Dict[str, ast.FunctionDef] = {}
    for node in cls.body:
        if isinstance(node, ast.AsyncFunctionDef):
            raise ValueError(
                f"classe {cls.name} : methode asynchrone {node.name!r} -- "
                "la classification AST ne la couvre pas")
        if isinstance(node, ast.FunctionDef):
            index[node.name] = node
    return index


def self_calls(node: ast.AST) -> List[str]:
    """Noms des methodes appelees en ``self.<nom>(...)`` sous ``node``."""
    found: List[str] = []
    for sub in ast.walk(node):
        if not isinstance(sub, ast.Call):
            continue
        func = sub.func
        if (isinstance(func, ast.Attribute) and isinstance(func.value, ast.Name)
                and func.value.id == "self"):
            found.append(func.attr)
    return found


def closure(index: Dict[str, ast.FunctionDef], entry: str) -> Tuple[str, ...]:
    """Cloture d'appels depuis ``entry`` : methodes atteignables, triees.

    Les appels sortant de la classe (fonctions de module, methodes inconnues)
    ne sont pas suivis : la frontiere mesuree est celle des methodes de la
    classe du solveur.
    """
    if entry not in index:
        raise ValueError(f"methode {entry!r} absente de la classe du solveur")
    seen = {entry}
    stack = [entry]
    while stack:
        current = stack.pop()
        for called in self_calls(index[current]):
            if called in index and called not in seen:
                seen.add(called)
                stack.append(called)
    return tuple(sorted(seen))


def combination_lines(nodes: Iterable[ast.AST]) -> Tuple[int, ...]:
    """Lignes ou ``itertools.combinations`` (ou ``combinations``) est appele."""
    lines: List[int] = []
    for node in nodes:
        for sub in ast.walk(node):
            if not isinstance(sub, ast.Call):
                continue
            func = sub.func
            name = None
            if isinstance(func, ast.Attribute):
                name = func.attr
            elif isinstance(func, ast.Name):
                name = func.id
            if name == "combinations":
                lines.append(getattr(sub, "lineno", 0))
    return tuple(sorted(set(lines)))


def declares_uniqueness(node: ast.AST) -> bool:
    """Vrai si la docstring de la methode declare une technique d'unicite."""
    doc = ast.get_docstring(node) or ""
    return UNIQUENESS_MARKER in doc


def search_calls(cls: ast.ClassDef) -> Tuple[int, ...]:
    """Lignes ou la classe appelle une methode d'essai de valeur (``_backtrack``)."""
    lines: List[int] = []
    for sub in ast.walk(cls):
        if (isinstance(sub, ast.Call) and isinstance(sub.func, ast.Attribute)
                and sub.func.attr == SEARCH_METHOD):
            lines.append(getattr(sub, "lineno", 0))
    return tuple(sorted(set(lines)))


# ---------------------------------------------------------------------------
# Classification derivee
# ---------------------------------------------------------------------------


def rule_table(source: str,
               rule_order: Optional[Sequence[str]] = None) -> Dict[str, RulePurity]:
    """Classifie chaque regle de ``rule_order`` depuis le code de l'organe.

    ``rule_order`` vaut ``InferenceSolver.RULE_ORDER`` par defaut. Une regle sans
    methode ``_<regle>`` leve : l'organe et la frontiere ne peuvent pas deriver
    l'un de l'autre en silence.
    """
    order = list(rule_order) if rule_order is not None else list(
        InferenceSolver.RULE_ORDER)
    cls = solver_class(parse_source(source))
    index = method_index(cls)

    table: Dict[str, RulePurity] = {}
    for rule in order:
        entry = f"_{rule}"
        methods = closure(index, entry)
        lines = combination_lines(index[name] for name in methods)
        unique = declares_uniqueness(index[entry])
        if unique:
            klass = CLASS_UNIQUENESS
        elif lines:
            klass = CLASS_ENUMERATIVE
        else:
            klass = CLASS_PURE
        table[rule] = RulePurity(
            rule=rule,
            klass=klass,
            entry_method=entry,
            closure=methods,
            combination_lines=lines,
            uses_uniqueness=unique,
        )
    return table


def search_verdict(source: str) -> str:
    """Verdict « sans gomme » de la classe du solveur : ``none`` ou une raison.

    ``none`` signifie qu'aucun appel ``_backtrack`` n'existe dans la classe. Un
    appel mesure renvoie ``essai-de-valeur:<lignes>`` -- l'epic exige alors que
    la regle concernee ne soit pas presentee comme de l'inference pure.

    Le predicat est nomme : un appel ``_backtrack``. Une recursion directe ou un
    appel indirect par ``getattr`` ne sont pas vus (cf. « Ce que la mesure ne
    couvre pas », point 4 du module).
    """
    cls = solver_class(parse_source(source))
    lines = search_calls(cls)
    if lines:
        return "essai-de-valeur:" + ",".join(str(n) for n in lines)
    return "none"


def check_table(table: Dict[str, RulePurity], source: str,
                rule_order: Optional[Sequence[str]] = None) -> None:
    """Verifie qu'une table declaree est celle que le code mesure.

    Fail-closed sur les quatre ecarts qui feraient d'une table une declaration
    d'intention plutot qu'une mesure : regle absente ou inconnue, classe hors
    vocabulaire, drapeau contredit par l'AST, et surtout une regle classee
    ``pure`` qui enumere ou suppose l'unicite (le critere meme de l'epic).
    """
    order = list(rule_order) if rule_order is not None else list(
        InferenceSolver.RULE_ORDER)
    expected = rule_table(source, order)

    unknown = sorted(set(table) - set(order))
    if unknown:
        raise ValueError(f"table : regles hors de RULE_ORDER : {unknown}")
    missing = sorted(set(order) - set(table))
    if missing:
        raise ValueError(f"table : regles non classifiees : {missing}")

    for rule in order:
        declared = table[rule]
        measured = expected[rule]
        if declared.rule != rule:
            raise ValueError(f"table : entree {rule!r} porte rule={declared.rule!r}")
        if declared.klass not in CLASSES:
            raise ValueError(
                f"table : {rule} de classe {declared.klass!r} hors vocabulaire "
                f"{CLASSES}")
        if declared.klass == CLASS_PURE and (
                measured.uses_enumeration or measured.uses_uniqueness):
            raise ValueError(
                f"table : {rule} est declaree pure alors que le code "
                f"{'enumerE des combinaisons' if measured.uses_enumeration else 'suppose l unicite'}"
                f" ({measured.combination_lines or 'docstring'})")
        if declared.klass != measured.klass:
            raise ValueError(
                f"table : {rule} declaree {declared.klass!r}, mesuree "
                f"{measured.klass!r}")
        if tuple(declared.combination_lines) != measured.combination_lines:
            raise ValueError(
                f"table : {rule} cite les lignes {declared.combination_lines}, "
                f"le code en mesure {measured.combination_lines}")


# ---------------------------------------------------------------------------
# Rapport sur des pas de trace
# ---------------------------------------------------------------------------


def recipe_scores(source: Optional[Dict[str, int]] = None,
                  rules: Optional[Iterable[str]] = None) -> Dict[str, int]:
    """Score de description de chaque regle -- le critere principal.

    Le score vient de ``recipe_language`` et n'est jamais recalcule ici : la
    recette et sa regle de cout sont figees avant la mesure. ``rules`` est
    l'ensemble a couvrir (par defaut ``RULE_ORDER``) ; une regle sans recette
    fait lever : une regle muette sur sa memorisabilite ne peut pas etre
    qualifiee, et un score par defaut la ferait passer pour courte.
    """
    scores = dict(source if source is not None else rl.scores())
    required = InferenceSolver.RULE_ORDER if rules is None else list(rules)
    missing = [rule for rule in required if rule not in scores]
    if missing:
        raise ValueError(f"purity : regles sans recette : {missing}")
    return scores


def purity_report(rule_counts: Dict[str, int],
                  table: Optional[Dict[str, RulePurity]] = None,
                  source: Optional[str] = None,
                  scores: Optional[Dict[str, int]] = None) -> Dict:
    """Classe des pas comptes par regle ; leve si une regle est hors table.

    ``rule_counts`` vient d'une trace ou d'une ligne de mesure verifiee
    (``CoverageRow.rules_used``, rendu par ``measure_coverage``). Une regle non
    classifiee fait lever : un pas ne disparait jamais du total parce que sa
    classe est inconnue. Les regles sont rendues dans l'ordre du critere
    principal (score de recette), la classe n'etant qu'un attribut secondaire
    de chaque ligne.

    Le champ ``search`` est **mesure** par ``search_verdict`` sur la meme
    source que la table -- ``source``, sinon l'organe par defaut -- et non
    ecrit une fois pour toutes : un rapport « sans gomme » qui n'aurait pas
    regarde le source serait une declaration d'intention. Une table issue
    d'une autre source se passe donc avec son ``source``.
    """
    text = source if source is not None else SOURCE_DEFAULT.read_text(encoding="utf-8")
    table = table if table is not None else rule_table(text)
    scores = recipe_scores(scores, table)
    search = search_verdict(text)
    unknown = sorted(set(rule_counts) - set(table))
    if unknown:
        raise ValueError(f"purity : regles hors de la table : {unknown}")
    bad = sorted(rule for rule, n in rule_counts.items()
                 if not isinstance(n, int) or n < 0)
    if bad:
        raise ValueError(f"purity : comptes invalides pour {bad}")

    by_class = {klass: 0 for klass in CLASSES}
    steps_by_rule: Dict[str, Dict] = {}
    for rule in InferenceSolver.RULE_ORDER:
        if rule not in rule_counts:
            continue
        klass = table[rule].klass
        count = rule_counts[rule]
        by_class[klass] += count
        steps_by_rule[rule] = {
            "klass": klass,
            "steps": count,
            "recipe_score": scores[rule],
        }

    total = sum(by_class.values())
    ordered = sorted(steps_by_rule, key=lambda rule: (scores[rule], rule))
    return {
        "format": FORMAT,
        "version": VERSION,
        "primary_criterion": PRIMARY_CRITERION,
        "search": search,
        "steps": total,
        "by_class": by_class,
        "pure_only": by_class[CLASS_ENUMERATIVE] == 0
                     and by_class[CLASS_UNIQUENESS] == 0,
        "rules": {rule: steps_by_rule[rule] for rule in ordered},
    }


def render_table(table: Dict[str, RulePurity], search: str,
                 scores: Optional[Dict[str, int]] = None) -> str:
    """Rend la frontiere en markdown, dans l'ordre du critere principal."""
    scores = recipe_scores(scores, table)
    lines = [
        "# Frontiere de l'inference pure (EPIC #26242, volet 3)",
        "",
        f"Est-ce sans gomme : **{search}** (aucun appel `_backtrack` dans la classe "
        f"`{SOLVER_CLASS}`).",
        "",
        "Critere **principal** : longueur de description de la recette "
        "(`recipe_language`), de la plus courte a la plus longue. La classe de "
        "purete est un attribut **secondaire** -- elle ne dit pas quelles regles "
        "accepter.",
        "",
        "| Score | Regle | Classe | Combinaisons | Unicite | Methode |",
        "|---:|---|---|---|---|---|",
    ]
    ordered = sorted(table, key=lambda rule: (scores[rule], rule))
    for rule in ordered:
        entry = table[rule]
        combos = (", ".join(f"L{n}" for n in entry.combination_lines)
                  if entry.combination_lines else "-")
        lines.append(
            f"| {scores[rule]} | `{rule}` | {entry.klass} | {combos} | "
            f"{'oui' if entry.uses_uniqueness else 'non'} | `{entry.entry_method}` |")
    counts = {klass: sum(1 for e in table.values() if e.klass == klass)
              for klass in CLASSES}
    lines += ["", "Comptes : " + " · ".join(
        f"{klass} {counts[klass]}/{len(table)}" for klass in CLASSES) + "."]
    # La table seule ferait croire a une frontiere sans exception : elle porte
    # son predicat et renvoie aux ecarts nommes (aucun nom de regle ici, la
    # table ne cite chaque regle qu'une fois).
    lines += [
        "",
        "La classe est un predicat **nomme** : `pure` signifie ni appel "
        "`itertools.combinations` ni declaration d'unicite dans la cloture "
        "d'appels. Les ecarts connus (enumeration en boucles explicites, "
        "poissons, chaines et parcours) sont nommes et figes par test dans le "
        "module -- voir « Ce que la mesure ne couvre pas ».",
    ]
    return "\n".join(lines)


def render_report(report: Dict) -> str:
    """Rend un rapport de purete de pas en markdown."""
    lines = [
        "# Purete des pas d'une trace",
        "",
        f"Pas comptes : **{report['steps']}** · sans gomme : **{report['search']}** · "
        f"inference pure seule : **{'oui' if report['pure_only'] else 'non'}**",
        "",
        "| Classe | Pas |",
        "|---|---:|",
    ]
    for klass in CLASSES:
        lines.append(f"| {klass} | {report['by_class'][klass]} |")
    used = list(report["rules"].items())  # ordre du critere principal
    if used:
        lines += ["", "| Score | Regle | Classe | Pas |", "|---:|---|---|---:|"]
        for rule, entry in used:
            lines.append(f"| {entry['recipe_score']} | `{rule}` | "
                         f"{entry['klass']} | {entry['steps']} |")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Frontiere de l'inference pure des regles Sudoku (#26242).")
    parser.add_argument("--source", default=str(SOURCE_DEFAULT),
                        help="organe a classifier (defaut : inference_trace.py)")
    parser.add_argument("--json", metavar="PATH",
                        help="ecrit la table mesuree en JSON")
    parser.add_argument("--markdown", action="store_true",
                        help="affiche la frontiere en markdown")
    args = parser.parse_args(argv)

    path = Path(args.source)
    if not path.is_file():
        print(f"source introuvable : {path}", file=sys.stderr)
        return 2
    source = path.read_text(encoding="utf-8")
    table = rule_table(source)
    search = search_verdict(source)
    # Critere principal : les scores de recette de l'organe importe. Une regle
    # classifiee sans recette fait echouer le CLI (sortie 2), jamais une ligne
    # sans score.
    try:
        scores = recipe_scores(rules=table)
    except ValueError as exc:
        print(f"purity : {exc}", file=sys.stderr)
        return 2

    if args.json:
        payload = {
            "format": FORMAT,
            "version": VERSION,
            "primary_criterion": PRIMARY_CRITERION,
            "search": search,
            "rules": [dict(table[rule].as_dict(), recipe_score=scores[rule])
                      for rule in sorted(InferenceSolver.RULE_ORDER,
                                         key=lambda rule: (scores[rule], rule))],
        }
        Path(args.json).write_text(
            json.dumps(payload, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
    if args.markdown or not args.json:
        print(render_table(table, search, scores))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
