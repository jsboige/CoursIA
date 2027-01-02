"""Le français qui reste dans un carnet traduit, et les mots isolés que le code laisse traduire (#35372)."""
from __future__ import annotations

import ast
import re
import unicodedata

import check_code_translation as cct
from cluster_code import shown_ids

_FRENCH = re.compile(r"\b(?:les|des|une|est|dans|pour|avec|sont|du|aux|cette|qui|sur|par|ne|pas)\b", re.I)
_ENGLISH = re.compile(r"\b(?:the|of|and|is|are|in|to|with|for|that|by|not|this|from)\b", re.I)
_SPAN = re.compile(r"(?<!`)`([^`\n]+)`(?!`)")
_LINK = re.compile(r"\]\(([^)\s]+)\)")
_YEAR = re.compile(r"\((?:1[89]|20)\d\d\w?\)")  # une référence : « Knuth, D.E. (1976). **Mariages stables** »
_TITLE = re.compile(r"(\*{1,3}|_)(?=\S).+?(?<=\S)\1|\"[^\"]+\"|“[^”]+”")
# Mots qu'un texte anglais n'écrit pas. Ni « de Rham », ni « et al. », ni « \\le », ni un nom de carnet à tirets.
_PLAIN = re.compile(
    r"(?<![\w\\-])(?:"
    r"(?i:oui|voir|aucune?|avec|sans|pour|dans|selon|depuis|chaque|[eé]carts?|seuils?|moyennes?|valeurs?|nombres?|temps|moins"
    r"|fen[eê]tres?|entr[eé]es?|erreurs?|graines?|pertes?|[eé]tapes?|lignes?|colonnes?)"
    r"|les|des|une|sont|aux|et(?! al\b)|est(?!\.)|(?:le|la|du|sur|par|ou|au)(?! [A-Z])"
    r"|(?!na[iï]ve|étale)[a-zà-ÿ]*[àâçéèêîôùûœ][a-zà-ÿ]*)(?![\w-])")


def bare(text: str) -> str:
    """Texte sans accents ni casse : « Données » et « donnees » sont le même mot."""
    return "".join(c for c in unicodedata.normalize("NFKD", text) if not unicodedata.combining(c)).casefold()


def french_words(text: str) -> set[str]:
    """Mots français d'un texte court, hors accents graves : « ecart x/y = », « |H| sans RBL », « oui »."""
    return set(_PLAIN.findall(_SPAN.sub("", text)))


def french_left(text: str, kept: set[str] = frozenset()) -> list[str]:
    """Lignes où il reste au moins deux mots-outils français, hors code, liens et mots de ``kept``.

    Une ligne qui a plus de mots-outils anglais que de français est une phrase
    anglaise qui cite un texte français. Une référence garde le titre de l'ouvrage.
    """
    found = []
    for line in text.splitlines():
        line = _TITLE.sub("", line) if _YEAR.search(line) else line
        line = _LINK.sub("]", _SPAN.sub("", line))
        left = [m.lower() for m in _FRENCH.findall(line) if m.lower() not in kept]
        if len(set(left)) >= 2 and len(left) >= len(_ENGLISH.findall(line)):
            found.append(line.strip()[:90])
    return found


def backwards(text: str, proposal: str, french: set[str]) -> bool:
    """Vrai si la relecture rend du français pour un texte déjà traduit : elle a pris la traduction à l'envers."""
    weight = [len(_FRENCH.findall(t)) + len(re.findall("[àâçéèêëîïôùûœ]", t.lower())) for t in (text, proposal)]
    return weight[1] > weight[0] or (bare(proposal) in french and bare(text) not in french)


def identifiers(cells: list[dict]) -> set[str]:
    """Noms de variables, de fonctions, d'attributs et d'arguments du code, que la traduction garde."""
    trees = [ast.parse("".join(c["source"])) for c in cells if c["cell_type"] == "code"]
    return {value for tree in trees for n in ast.walk(tree) for name in ("id", "attr", "arg", "name")
            if isinstance(value := getattr(n, name, None), str)}


def free_words(cells: list[dict], printed: str) -> set[str]:
    """Mots isolés qui ne servent qu'à l'affichage : ``verdict = 'oui' if ok else 'non'``.

    L'un d'eux au moins figure dans la sortie ``printed``, et le carnet ne les emploie jamais
    autrement : ni clé, ni nom de colonne, ni valeur comparée, ni option, ni
    identifiant du même nom. Les branches d'un même choix se traduisent ensemble,
    ou pas du tout. L'exécution arbitre ensuite, comme pour tout texte.
    """
    groups: dict[tuple, set[str]] = {}
    used = identifiers(cells)
    for rank, cell in enumerate(cells):
        if cell["cell_type"] != "code":
            continue
        tree = ast.parse("".join(cell["source"]))
        shown = shown_ids(tree)
        parent = {id(child): node for node in ast.walk(tree) for child in ast.iter_child_nodes(node)}
        for node in cct._string_constants(tree):
            if id(node) in shown or _only_kept(node, parent):
                up = parent[id(node)]
                together = id(up) if isinstance(up, (ast.IfExp, ast.Dict)) else node.value
                groups.setdefault((rank, together), set()).add(node.value)
            else:
                used.add(node.value)
    one = {w for group in groups.values() for w in group if re.fullmatch(r"\S*[^\W\d_]{2}\S*", w)}
    read = {w for w in one if re.search(rf"(?<!\w){re.escape(w)}(?!\w)", printed)}
    return {w for group in groups.values() if group & read and not group & used for w in group & one}


def _only_kept(node: ast.Constant, parent: dict[int, ast.AST]) -> bool:
    """Vrai si la valeur est seulement rangée : branche d'un choix, valeur d'un dictionnaire, affectation, retour."""
    up = parent[id(node)]
    if not (isinstance(up, (ast.Assign, ast.Return, ast.BoolOp, ast.Tuple)) or isinstance(up, ast.IfExp) and up.test is not node
            or isinstance(up, ast.Dict) and any(v is node for v in up.values)):
        return False
    here: ast.AST = node
    while not isinstance(here, ast.stmt):
        up = parent[id(here)]
        if isinstance(up, (ast.Compare, ast.keyword)) or isinstance(up, ast.Subscript) and up.slice is here:
            return False
        here = up
    return True
