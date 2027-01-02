"""Classificateur AST : un `git` qui emet des chemins doit desactiver le citement.

`git` *cite* les chemins non ASCII quand `core.quotePath` vaut `true` (le
defaut) : `Créateur de mail personnalisé.ipynb` sort
`Cr\\303\\251ateur de mail personnalis\\303\\251.ipynb`. Ce chemin n'existe pas
sur le disque, et les organes qui le consomment se trompent -- lire un chemin
cite leve `Invalid argument`, ou pire, ecarte le carnet en silence (faux vert).

Un appel est *emetteur de chemins* s'il porte l'une des options
`--name-only` / `--name-status` ou s'il invoque l'une des sous-commandes
`ls-files` / `ls-tree` (issue #30957). Il est *sur* s'il passe `-z` (sortie
brute, NUL-separee) ou s'il desactive le citement par
`-c core.quotePath=false` (cle insensible a la casse).

Ce classificateur est partage par deux consommateurs qui ne doivent jamais
diverger : l'organe de CI (`tests/test_quote_path_notebook_organs.py`, qui en
fait un test parametre par fichier) et le reparateur
(`reparation/fix_quote_path_calls.py`, qui applique la correction deterministe). La
definition d'un appel fautif vit donc ici, une seule fois.

Le predicat ne depend pas du NOM du helper : `_git`, `git_output`,
`run_git` emettent les memes chemins que `git`, et un predicat qui ne lisait
que le nom litteral `git` laissait VERTS des fichiers dont le wrapper
emettait des chemins cites (angle mort mesure sur #32632).

L'exemption par runner est mesuree, jamais declaree par son nom : un litteral
execute par un runner local n'est couvert que si le corps de ce runner injecte
vraiment le drapeau a chaque passage (`runner_injects`). L'exemption des
fichiers de temoins est mesuree de meme : elle tient a l'assertion qui exige
une sortie CITEE (`has_citation_assertion`).
"""
from __future__ import annotations

import ast
from collections.abc import Iterator
from dataclasses import dataclass

# Options qui font emettre des chemins a `git diff`, `git show`, `git log`...
PATH_EMITTING_ARGS = ("--name-only", "--name-status")
# Sous-commandes qui emettent des chemins sans porter aucune de ces options.
PATH_EMITTING_SUBCOMMANDS = ("ls-files", "ls-tree")
# Ce qui rend un appel sur : sortie brute, ou citement desactive.
SAFE_ARGS = ("-z",)
SAFE_CONFIG = "core.quotepath=false"

# Un littéral execute par un runner qui injecte le drapeau est couvert par ce
# runner -- et seulement si le corps du runner injecte vraiment (voir
# `runner_injects`). L'exemption est nommee par fichier, pas par famille.
INJECTING_RUNNERS = {
    "anti_entropy_register.py": "_run",
}

# Fichiers de TEMOINS : ils doivent reproduire le comportement fautif pour le
# prouver -- une sortie citee ne s'observe pas sur un `git` qui desactive le
# citement. L'exemption est MESUREE : le fichier doit asserter qu'il attend
# une sortie citee (`has_citation_assertion`). Retirer cette assertion rend
# l'exemption perimee, et l'invariant la reclame alors.
WITNESS_FILES = {
    "test_quote_path_notebook_organs.py",
    # Temoin du cite OCTAL : ce fichier epingle `core.quotePath=true` dans
    # le depot qu'il construit, pour montrer que `git diff --name-status`
    # sans `-z` cite une destination accentuee en echappements octal. Le
    # drapeau du depot `core.quotePath=false` neutraliserait le piege que le
    # temoin mesure -- le temoin doit reproduire le comportement fautif.
    # L'exemption reste MESUREE : le fichier asserte qu'il attend une sortie
    # CITEE (le chemin cite commence par un guillemet).
    "test_cell_order_ci.py",
}


@dataclass(frozen=True)
class Offense:
    """Un appel git emetteur de chemins qui ne desactive pas le citement.

    `kind` : `literal` (litteral d'argv fautif), `helper` (un helper dont le
    corps construit un argv `git` appele avec une sous-commande/option
    emettrice doit porter le drapeau dans son propre litteral), `runner` (le
    runner declare n'injecte pas).
    """

    kind: str
    lineno: int
    message: str
    node: ast.AST | None = None


def string_elements(node: ast.AST) -> list[str]:
    """Elements string litteraux d'une liste ou d'un tuple (hors Starred)."""
    out: list[str] = []
    for elt in getattr(node, "elts", []):
        if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
            out.append(elt.value)
    return out


def strings_of(node: ast.AST) -> list[str]:
    """Chaines litterales d'un argument (Constante ou liste/tuple)."""
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return [node.value]
    return string_elements(node)


def before_pathspec(elements: list[str]) -> list[str]:
    """Les options Git precedent le separateur des chemins litteraux."""
    if "--" in elements:
        return elements[:elements.index("--")]
    return elements


def is_path_emitting(elements: list[str]) -> bool:
    """L'appel emet-il des chemins ? Option emettrice OU sous-commande git.

    La position de la sous-commande dans l'argv est indifferente : `git -C repo
    ls-files` comme `git ls-files` sont reconnus, et `-c core.quotePath=false`
    peut donc se placer n'importe ou avant la sous-commande.
    """
    return any(
        e in PATH_EMITTING_ARGS or e in PATH_EMITTING_SUBCOMMANDS
        for e in elements)


def is_safe(elements: list[str]) -> bool:
    """L'appel desactive-t-il le citement ?

    `-z` sort les chemins bruts ; `core.quotePath=false` les sort litteralement.
    La cle de configuration git est insensible a la casse : `core.quotepath=false`
    vaut `core.quotePath=false`.
    """
    options = before_pathspec(elements)
    return any(e in SAFE_ARGS for e in options) or any(
        flag == "-c" and value.lower() == SAFE_CONFIG
        for flag, value in zip(options, options[1:]))


def git_lists(tree: ast.AST) -> Iterator[ast.List | ast.Tuple]:
    """Listes et tuples Python dont le premier element est la chaine `git`.

    Le tuple compte autant que la liste : `anti_entropy_register.py` declare ses
    commandes en tuples (#28809), et un invariant qui ne lit que les listes ne
    voit pas la moitie des appels.
    """
    for node in ast.walk(tree):
        if (isinstance(node, (ast.List, ast.Tuple))
                and string_elements(node)[:1] == ["git"]):
            yield node


def direct_subprocess_argvs(tree: ast.AST) -> set[int]:
    """Identite des noeuds passes en position d'argv a `subprocess.<f>`.

    Un litteral donne directement a `subprocess.run([...])` ne passe par aucun
    runner : rien ne peut injecter le drapeau a sa place.
    """
    marked: set[int] = set()
    for node in ast.walk(tree):
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                and isinstance(node.func.value, ast.Name)
                and node.func.value.id == "subprocess" and node.args):
            marked.add(id(node.args[0]))
    return marked


def runner_injects(tree: ast.AST, helper_name: str) -> bool:
    """Le corps du runner porte-t-il litteralement `core.quotePath=false` ?"""
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name == helper_name:
            for sub in ast.walk(node):
                if (isinstance(sub, ast.Constant)
                        and str(sub.value).strip().lower() == SAFE_CONFIG):
                    return True
    return False


def helper_git_list(tree: ast.AST, helper_name: str) -> ast.List | ast.Tuple | None:
    """Le litteral d'argv du corps d'un helper `def helper(*args)`."""
    return git_helper_literals(tree).get(helper_name)


def git_helper_literals(tree: ast.AST) -> dict[str, ast.List | ast.Tuple]:
    """Tout helper dont le corps construit un argv `git`.

    Le predicat ne doit pas dependre du NOM du helper : un wrapper renomme
    (`_git`, `git_output`, `run_git`) emet exactement les memes chemins qu'un
    helper `git`, et l'audit qui ne lisait que le nom litteral `git` le
    rendait VERT sur un fichier dont le wrapper emettait des chemins cites
    (angle mort mesure sur #32632).

    Le litteral retenu est le PREMIER argv `git` du corps de la fonction ;
    un litteral de comparaison (motif de reconnaissance) est exclu par le
    reparateur, qui refuse de l'ecrire tout seul.
    """
    out: dict[str, ast.List | ast.Tuple] = {}
    for node in ast.walk(tree):
        if not isinstance(node, ast.FunctionDef):
            continue
        for sub in ast.walk(node):
            if (isinstance(sub, (ast.List, ast.Tuple))
                    and string_elements(sub)[:1] == ["git"]):
                out.setdefault(node.name, sub)
                break
    return out


def helper_call_protects_paths(call: ast.Call) -> bool:
    """Ne reconnait que les préfixes littéraux de commande sans ambiguïté.

    Dans `git ls-files --exclude -z`, le motif vaut « -z ». Une option
    dynamique avant le drapeau pourrait aussi en consommer la valeur.
    """
    prefix = []
    for arg in call.args:
        if not isinstance(arg, ast.Constant) or not isinstance(arg.value, str):
            break
        prefix.append(arg.value)
    commands = ("ls-tree", "ls-files", "diff", "show", "log")
    if (len(prefix) >= 3 and prefix[0] == "-c"
            and prefix[1].lower() == SAFE_CONFIG and prefix[2] in commands):
        return True
    if not prefix or prefix[0] not in commands:
        return False
    for option in prefix[1:]:
        if option == "-z":
            return True
        if option not in ("-r", "--name-only", "--name-status"):
            break
    return False


def unsafe_helper_path_calls(tree: ast.AST, helper_name: str) -> list[ast.Call]:
    """Appels du helper qui emettent des chemins sans protection a cet appel."""
    hits: list[ast.Call] = []
    for node in ast.walk(tree):
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                and node.func.id == helper_name):
            strings: list[str] = []
            for arg in node.args:
                strings.extend(strings_of(arg))
            if is_path_emitting(strings) and not helper_call_protects_paths(node):
                hits.append(node)
    return hits


def has_citation_assertion(tree: ast.AST) -> bool:
    """Le fichier exige-t-il explicitement une sortie CITEE ?

    Un temoin du comportement fautif doit le prouver : il asserte que la
    sortie commence par un guillemet. C'est cette assertion qui autorise le
    fichier a garder une invocation `git` nue ; sa suppression rend
    l'exemption perimee.
    """
    for node in ast.walk(tree):
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                and node.func.attr == "startswith" and node.args):
            arg = node.args[0]
            if (isinstance(arg, ast.Constant) and isinstance(arg.value, str)
                    and arg.value.startswith('"')):
                return True
    return False


def audit_tree(tree: ast.AST, *, runner: str | None = None,
               witness: bool = False) -> list[Offense]:
    """Les appels fautifs d'un arbre syntaxique, avec leur nature."""
    direct = direct_subprocess_argvs(tree)
    runner_safe = bool(runner) and runner_injects(tree, runner)
    offenders: list[Offense] = []

    for lst in git_lists(tree):
        elements = string_elements(lst)
        if not is_path_emitting(elements) or is_safe(elements):
            continue
        # Un litteral execute par un runner qui injecte est couvert -- un
        # litteral donne directement a subprocess ne l'est pas.
        if runner_safe and id(lst) not in direct:
            continue
        offenders.append(Offense(
            "literal", lst.lineno, f"litteral ligne {lst.lineno}", lst))

    if runner and not runner_safe:
        offenders.append(Offense(
            "runner", 0, f"runner `{runner}()` sans core.quotePath=false"))

    # Un fichier de temoin doit reproduire la sortie citee : ses helpers nus
    # ne sont pas fautifs, ils sont la preuve.
    if witness:
        return offenders

    # Tout helper dont le corps construit un argv `git` est juge, quel que
    # soit son NOM : `_git` emet les memes chemins que `git`. Le runner declare
    # est juge par SA regle (il doit injecter) : le meme site ne peut pas etre
    # signale deux fois.
    for helper_name, helper in git_helper_literals(tree).items():
        if helper_name == runner:
            continue
        if is_safe(string_elements(helper)):
            continue
        if not unsafe_helper_path_calls(tree, helper_name):
            continue
        # Un litteral execute par un runner qui injecte est couvert.
        if runner_safe and id(helper) not in direct:
            continue
        offenders.append(Offense(
            "helper", helper.lineno,
            f"helper {helper_name}() sans core.quotePath=false", helper))

    return offenders


def audit_source(text: str, *, filename: str = "<source>",
                 runner: str | None = None) -> list[Offense]:
    """Les appels fautifs d'une source Python (le runner se deduit du nom)."""
    tree = ast.parse(text, filename=filename)
    witness = (filename in WITNESS_FILES and has_citation_assertion(tree))
    return audit_tree(tree, runner=runner or INJECTING_RUNNERS.get(filename),
                      witness=witness)
