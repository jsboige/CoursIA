#!/usr/bin/env python3
"""La COUCHE DE CLASSIFICATION des lignes de code, et le VERDICT du ratchet.

L'organe ``scripts/notebook_tools/check_code_comment_density.py`` mesure la
densité de commentaires des carnets modifiés (#26782, #26788). Sa logique de
classement des lignes physiques y vivait, mêlée à la lecture des carnets, au
plumbing git et au rendu de la sortie : la CLASSIFICATION par TOKENIZER
(Python via ``tokenize``, C# par machine à états consciente des chaînes), le
COMPTE des lignes par classe et le VERDICT du ratchet.

Ce module ne parle à PERSONNE : ni réseau, ni disque, ni horloge, ni journal.
Il ne lit aucun carnet et n'écrit aucun fichier : il reçoit des lignes de
code DÉJÀ lues et rend des COMPTES (les lignes de code et de commentaire
d'une cellule) et des VERDICTS (RED, OK, ALREADY_BELOW, NOT_JUDGED). Il
reçoit aussi des LISTES de cellules DÉJÀ lues et rend les CELLULES
AJOUTÉES (celles que la PR apporte) -- c'est une question de classement,
comme le reste de ce module. Seule
la bibliothèque standard est importée (``difflib``, ``io``, ``re``,
``tokenize``) : rien d'autre n'a de prise sur lui.

L'organe garde ce qui lui appartient : la LECTURE des carnets, les
STATISTIQUES agrégées par langue, le plumbing git, l'auto-test interne et les
EFFETS (sortie texte, sortie JSON, codes de sortie).

Ce qui est décidé ici
---------------------
* la CLASSE de chaque ligne physique : ``CODE``, ``COMMENT``,
  ``STRING_CONT``, ``BLANK``, ``EXCLUDED`` -- une ligne = exactement
  une classe ;
* le COMPTE des lignes de code et de commentaire d'une cellule -- une ligne
  à commentaire de fin de ligne compte au numérateur ET reste une ligne de
  code au dénominateur, sans quoi un carnet dont chaque ligne porterait un
  commentaire de fin de ligne réduirait le dénominateur à zéro et
  échapperait au garde par construction ;
* l'IDENTIFICATION des cellules AJOUTÉES par la PR : une cellule MODIFIÉE
  garde son ``id``, elle n'est donc pas un apport ; sans ``id``,
  l'alignement des sources distingue l'INSERTION d'une modification ;
* le VERDICT du ratchet : un carnet AJOUTÉ sous le seuil rouge, un carnet
  MODIFIÉ qui passe sous le seuil rouge, la dette héritée (déjà sous le
  seuil à la base) reste ADVISORY, un carnet de moins de 40 lignes de code
  n'est pas jugé.

Aucun code de sortie n'est rendu ici, aucun carnet n'est lu : l'organe garde
la lecture, les statistiques et les effets.
"""
from __future__ import annotations

import difflib
import io
import re
import tokenize

# Classes de ligne (une ligne = exactement une classe).
CODE = "CODE"
COMMENT = "COMMENT"
STRING_CONT = "STRING_CONT"
BLANK = "BLANK"
EXCLUDED = "EXCLUDED"

# Seuils de la spec #26782 (point 2).
MIN_DENSITY = 0.05          # 5 % de lignes de commentaire
MIN_CODE_LINES = 40         # en dessous : carnet non juge


# ---------------------------------------------------------------------------
# Classification Python : par tokenizer stdlib.
# ---------------------------------------------------------------------------

_MAGIC_PREFIXES = ("%", "!", "?")


def _excluded_py_line(stripped: str) -> bool:
    """Ligne magie/directive Python : exclue des deux compteurs."""
    if not stripped:
        return False
    if stripped.startswith(_MAGIC_PREFIXES):
        return True
    # `#r "NuGet: ..."` (polyglot .NET), `#!csharp`, `#!shebang-like`.
    if stripped.startswith("#!") or re.match(r"^#r[\s\"']", stripped):
        return True
    return False


def classify_python(source: str, degraded: list | None = None) -> list[str]:
    """Classe chaque ligne physique d'une cellule Python par tokenizer.

    En cas d'erreur de tokenisation (source non-Python dans une cellule
    python, syntaxe exotique), repli DEGRADE sur une classification par
    ligne ; le repli s'annonce en ajoutant ``"python_tokenize"`` a la liste
    ``degraded`` fournie par l'appelant, que ``notebook_stats`` publie sous
    ``py_degraded``. Mieux vaut une mesure approchee mais SIGNALEE qu'un
    carnet invisible ou une mesure presentee comme exacte.
    """
    lines = source.splitlines()
    n = len(lines)
    classes = [BLANK] * n
    try:
        tokens = list(tokenize.generate_tokens(io.StringIO(source).readline))
    except (tokenize.TokenError, IndentationError, SyntaxError, ValueError):
        if degraded is not None:
            degraded.append("python_tokenize")
        return _classify_python_naive(source)
    string_spans: list[tuple[int, int]] = []
    for tok in tokens:
        row = tok.start[0]
        if row > n:
            continue
        i = row - 1
        if tok.type == tokenize.COMMENT:
            classes[i] = COMMENT
        elif tok.type in (tokenize.NL, tokenize.NEWLINE, tokenize.ENDMARKER,
                          tokenize.INDENT, tokenize.DEDENT, tokenize.ENCODING):
            if classes[i] == BLANK:
                classes[i] = BLANK
        else:
            # STRING, NAME, NUMBER, OP... : ligne de code.
            if classes[i] != COMMENT:
                classes[i] = CODE
            if tok.type == tokenize.STRING and tok.end[0] > tok.start[0]:
                string_spans.append((tok.start[0], tok.end[0]))
    # Interieur d'une chaine multi-lignes : ni code ni commentaire (les
    # lignes n'ont emis aucun token propre ; on les marque explicites pour
    # ne pas les laisser BLANK par accident).
    for start, end in string_spans:
        for row in range(start + 1, min(end, n) + 1):
            i = row - 1
            if classes[i] == BLANK:
                classes[i] = STRING_CONT
    # Magies et directives, hors chaine : une ligne qui COMMENCE par `%`,
    # `!`, `?`, `#!` ou `#r ` n'est ni code ni commentaire pour la densite
    # (IPython l'exclut deja de l'execution Python). Le tokenizer produit
    # des tokens OP/NAME sur `%matplotlib` et un COMMENT sur `#!csharp` :
    # l'override porte sur toute classe sauf STRING_CONT.
    for i, line in enumerate(lines):
        if classes[i] == STRING_CONT:
            continue
        if _excluded_py_line(line.strip()):
            classes[i] = EXCLUDED
    return classes


def _split_py_code_comment(line: str) -> tuple[str, bool, str | None]:
    """Coupe une ligne en (code, a_un_commentaire, triple_ouvert).

    Un ``#`` n'ouvre un commentaire que s'il est HORS CHAINE : dans
    ``s = "a # b"`` c'est du texte. ``triple_ouvert`` rend le delimiteur
    ``\"\"\"``/``'''`` laisse ouvert en fin de ligne (docstring multi-lignes).
    """
    i, n = 0, len(line)
    quote: str | None = None
    while i < n:
        if quote is not None:
            if line[i] == "\\":
                i += 2
                continue
            if line.startswith(quote, i):
                i += len(quote)
                quote = None
                continue
            i += 1
            continue
        for triple in ('"""', "'''"):
            if line.startswith(triple, i):
                quote = triple
                i += 3
                break
        else:
            ch = line[i]
            if ch in ('"', "'"):
                quote = ch
            elif ch == "#":
                return line[:i], True, None
            i += 1
    opened = quote if quote in ('"""', "'''") else None
    return line, False, opened


def _classify_python_naive(source: str) -> list[str]:
    """Repli ligne a ligne quand ``tokenize`` echoue (mesure DEGRADEE).

    Mime les classes du tokenizer : une ligne portant un commentaire est
    COMMENT meme si du code la precede (regle de densite, cf
    ``_has_code_before_comment``) ; un ``#`` dans une chaine n'est pas un
    commentaire ; l'interieur d'une docstring est STRING_CONT, pas du code.
    """
    out: list[str] = []
    triple: str | None = None
    for line in source.splitlines():
        stripped = line.strip()
        if triple is not None:
            out.append(STRING_CONT)
            if triple in stripped:
                triple = None
            continue
        if not stripped:
            out.append(BLANK)
            continue
        if _excluded_py_line(stripped):
            out.append(EXCLUDED)
            continue
        _code, has_comment, opened = _split_py_code_comment(line)
        # La ligne d'ouverture d'une docstring porte le token chaine : le
        # tokenizer la classe CODE (test_docstring_interior...).
        out.append(COMMENT if has_comment else CODE)
        if opened is not None:
            triple = opened
    return out


# ---------------------------------------------------------------------------
# Classification C# / F# : machine a etats consciente des chaines.
# Etats portes d'une ligne a l'autre : code, block_comment (``/* */`` ou
# ``(* *)``), string (echappements ``\\``), verbatim (``@"..."``, ``""``).
# Un ``#`` DANS une chaine ne compte pas (spec point 1) ; une directive
# preprocesseur (``#region``, ``#pragma``, ``#r``, ``#!polyglot``) est
# EXCLUDED, pas commentaire.
# ---------------------------------------------------------------------------

def classify_csharp(source: str, fsharp: bool = False) -> list[str]:
    """Classification ligne par ligne, etat d'ENTREE porte entre lignes."""
    classes: list[str] = []
    state = "code"
    for line in source.splitlines():
        stripped = line.strip()
        if state in ("string", "verbatim"):
            # Interieur de chaine multi-lignes : la ligne est une
            # continuation SAUF si elle ferme la chaine ET porte du VRAI
            # code apres la fermeture -- une queue de ponctuation (`";`,
            # `");`) n'est pas du code, la compter gonflerait le
            # denominateur d'un point par chaine verbatim.
            before, closed, after, new_state = _split_close_string(line, state)
            tail_code = after.strip().strip(");, \t")
            if closed and tail_code:
                classes.append(CODE)
            else:
                classes.append(STRING_CONT)
            state = new_state
            continue
        if state == "block_comment":
            has_comment = True
            new_state = _block_close(line, fsharp)
            classes.append(COMMENT)
            state = new_state
            continue
        if stripped.startswith("#"):
            classes.append(EXCLUDED)
            continue
        has_comment, has_code, new_state, rest_is_comment = _scan_csharp_line(
            line, fsharp)
        if rest_is_comment:
            # `//` rencontre : le reste de la ligne est commentaire ; la
            # ligne est COMMENT (avec ou sans code avant).
            classes.append(COMMENT)
        elif has_comment and has_code:
            classes.append(COMMENT)
        elif has_comment:
            classes.append(COMMENT)
        elif has_code:
            classes.append(CODE)
        else:
            classes.append(BLANK)
        state = new_state
    return classes


def _block_close(line: str, fsharp: bool) -> str:
    closer = "*)" if fsharp else "*/"
    idx = line.find(closer)
    if idx < 0:
        return "block_comment"
    rest = line[idx + 2:]
    # Simplification assumee : du code peut suivre la fermeture sur la meme
    # ligne (rare en carnets) ; on rouvre l'analyse a partir de la fin.
    _, _, new_state, _ = _scan_csharp_line(rest, fsharp)
    return new_state


def _split_close_string(line: str, state: str):
    """Cherche la fermeture de chaine dans une ligne de continuation.

    Rend (avant, fermee ?, apres, etat_sortie).
    """
    i = 0
    while i < len(line):
        ch = line[i]
        if state == "verbatim" and ch == '"':
            if i + 1 < len(line) and line[i + 1] == '"':
                i += 2
                continue
            return line[:i], True, line[i + 1:], "code"
        if state == "string" and ch == "\\":
            i += 2
            continue
        if state == "string" and ch == '"':
            return line[:i], True, line[i + 1:], "code"
        i += 1
    return line, False, "", state


def _scan_csharp_line(line: str, fsharp: bool):
    """Analyse d'une ligne partant de l'etat code.

    Rend (has_comment, has_code, etat_sortie, reste_commentaire).
    """
    has_comment = False
    has_code = False
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        nxt = line[i + 1] if i + 1 < n else ""
        if not fsharp and ch == "/" and nxt == "/":
            return has_comment, has_code, "code", True
        if fsharp and ch == "/" and nxt == "/":
            return has_comment, has_code, "code", True
        if not fsharp and ch == "/" and nxt == "*":
            has_comment = True
            i += 2
            # La fin de ligne peut fermer le bloc.
            j = i
            closed = False
            while j < n:
                if line[j] == "*" and j + 1 < n and line[j + 1] == "/":
                    closed = True
                    break
                j += 1
            if closed:
                i = j + 2
                continue
            return has_comment, has_code, "block_comment", False
        if fsharp and ch == "(" and nxt == "*":
            has_comment = True
            i += 2
            j = i
            closed = False
            while j < n:
                if line[j] == "*" and j + 1 < n and line[j + 1] == ")":
                    closed = True
                    break
                j += 1
            if closed:
                i = j + 2
                continue
            return has_comment, has_code, "block_comment", False
        if ch == "@" and nxt == '"':
            has_code = True
            i += 2
            j = i
            closed = False
            while j < n:
                if line[j] == '"':
                    if j + 1 < n and line[j + 1] == '"':
                        j += 2
                        continue
                    closed = True
                    break
                j += 1
            if closed:
                i = j + 1
                continue
            return has_comment, has_code, "verbatim", False
        if ch == "$" and nxt == '"':
            # Chaine interpolee : la fermeture echappee suit les regles de
            # la chaine reguliere ($"{x}" -- les {{ }} sont des accolades
            # de contenu, pas des fermetures).
            has_code = True
            i += 2
            nxt_i = _consume_regular_string(line, i)
            if isinstance(nxt_i, int):
                i = nxt_i
                continue
            return has_comment, has_code, "string", False
        if ch == '"':
            has_code = True
            i += 1
            nxt_i = _consume_regular_string(line, i)
            if isinstance(nxt_i, int):
                i = nxt_i
                continue
            return has_comment, has_code, "string", False
        if ch == "'":
            has_code = True
            j = i + 1
            if j < n and line[j] == "\\":
                j += 2
            while j < n and line[j] != "'":
                j += 1
            i = j + 1 if j < n else n
            continue
        if not ch.isspace():
            has_code = True
        i += 1
    return has_comment, has_code, "code", False


def _consume_regular_string(line: str, i: int):
    """Consomme une chaine "..." a partir de i (apres l'ouvrant).

    Rend l'index APRES la fermeture, ou None si non fermee sur la ligne.
    """
    n = len(line)
    while i < n:
        if line[i] == "\\":
            i += 2
            continue
        if line[i] == '"':
            return i + 1
        i += 1
    return None


# ---------------------------------------------------------------------------
# Comptes par classe : les lignes de code et de commentaire d'une cellule.
# ---------------------------------------------------------------------------


def _has_code_before_comment(line: str, lang: str) -> bool:
    """Une ligne classee COMMENT porte-t-elle du code devant le marqueur ?

    Proxy assume : la ligne entiere commence par le marqueur (``#``,
    ``//``, ``/*``, ``(*``) ; toute autre ligne COMMENT est un commentaire
    de fin de ligne -- le tokenizer a deja confirme le token commentaire,
    la question n'est que la presence d'un prefixe de code.
    """
    stripped = line.strip()
    if lang == "python":
        return not stripped.startswith("#")
    starters = ("//", "/*", "(*") if lang != "python" else ("#",)
    return not stripped.startswith(starters)


def count_lines(source: str, classes: list[str], lang: str) -> dict:
    """Compte les lignes de CODE et de COMMENT d'une cellule deja classee.

    Une ligne a commentaire de fin de ligne compte au numerateur ET reste
    une ligne de code au denominateur (regle de densite, cf la docstring de
    l'organe) : sans cela, un carnet dont chaque ligne porterait un
    commentaire de fin de ligne reduirait le denominateur a zero et
    echapperait au garde par construction. Une ligne entiere commentaire
    n'entre qu'au numerateur.
    """
    lignes = source.splitlines()
    code = sum(1 for c in classes if c == CODE)
    comment = sum(1 for c in classes if c == COMMENT)
    code += sum(1 for line, c in zip(lignes, classes)
                if c == COMMENT and _has_code_before_comment(line, lang))
    return {"code": code, "comment": comment}


def _signature(cell: dict) -> tuple:
    """Identite de contenu d'une cellule : type + source concatenee."""
    return (cell.get("cell_type"), "".join(cell.get("source") or []))


def added_cells(base_nb: dict | None, head_nb: dict) -> list[dict]:
    """Cellules de la tete ABSENTES de la base : l'apport de la PR.

    Deux lectures, dans cet ordre :

    - quand TOUTES les cellules des deux cotes portent un ``id``
      (nbformat 4.5), l'id fait foi : une cellule MODIFIEE garde son id,
      elle n'est donc pas une cellule ajoutee ;
    - sinon, l'alignement des sources (``difflib``) distingue l'INSERTION
      d'une MODIFICATION (APPROXIMATION : sans id, une insertion collee a
      une modification est lue comme une modification).

    L'id ne fait foi que s'il est UNIVERSEL : sinon la cellule sans id
    serait ecartee de l'apport, qui redeviendrait invisible (#36111).
    Le stock herite n'entre jamais dans le resultat (#26782).
    """
    cells = list(head_nb.get("cells") or [])
    if base_nb is None:
        return cells
    base_cells = list(base_nb.get("cells") or [])
    base_ids = {c.get("id") for c in base_cells if c.get("id")}
    if base_cells and all(c.get("id") for c in base_cells + cells):
        return [c for c in cells if c["id"] not in base_ids]
    matcher = difflib.SequenceMatcher(
        a=[_signature(c) for c in base_cells],
        b=[_signature(c) for c in cells])
    ajoutes: list[dict] = []
    for tag, _i1, _i2, j1, j2 in matcher.get_opcodes():
        if tag == "insert":
            ajoutes.extend(cells[j1:j2])
    return ajoutes


# ---------------------------------------------------------------------------
# Verdicts.
# ---------------------------------------------------------------------------

def verdict(base_stats: dict | None, head_stats: dict,
            base_remeasure: dict | None = None,
            ajout_stats: dict | None = None) -> dict:
    """Rouge ssi apport/regression de la PR (spec #26782 point 2).

    ``base_remeasure`` porte l'etat publie de la remesure d'une base sans
    noyau (#30625) : le motif du refus distingue une base VRAIMENT sans code
    d'une base qu'une tete polyglotte empeche de remesurer.

    ``ajout_stats`` porte la mesure des CELLULES AJOUTEES par la PR (le
    sous-ensemble des cellules de la tete absentes de la base). Elles sont
    jugees POUR ELLES-MEMES : une dette heritee n'etouffe plus l'apport de
    la PR, et un carnet bien commente qui recoit une cellule de 45 lignes
    sans commentaire rougit quand meme (#26782, tranche de fermeture du
    31/12 : « le ratchet passe en bloquant, sur les cellules ajoutees
    seulement »). Sans ce parametre, le comportement d'avant est intact :
    le verdict ne depend que du carnet entier.
    """
    head_lines = head_stats["code_lines"]
    head_dens = head_stats["density"]
    if head_lines < MIN_CODE_LINES:
        return {"verdict": "NOT_JUDGED",
                "reason": f"{head_lines} lignes de code < {MIN_CODE_LINES}"}
    if head_dens is None:
        return {"verdict": "NOT_JUDGED", "reason": "aucune ligne de code"}
    # L'APPORT de la PR est juge avant le carnet entier : des cellules
    # ajoutees sans commentaire sont rouges meme dans un carnet propre, et
    # meme quand le carnet porte une dette heritee.
    if ajout_stats is not None:
        aj_code = ajout_stats.get("code_lines", 0)
        aj_dens = ajout_stats.get("density")
        if (aj_code >= MIN_CODE_LINES and aj_dens is not None
                and aj_dens < MIN_DENSITY):
            return {"verdict": "RED",
                    "reason": (f"cellules ajoutees sous le seuil "
                               f"({aj_code} lignes de code, {aj_dens:.1%})"),
                    "density": head_dens, "code_lines": head_lines,
                    "added_density": aj_dens, "added_code_lines": aj_code}
    if head_dens >= MIN_DENSITY:
        return {"verdict": "OK",
                "density": head_dens, "code_lines": head_lines}
    # Sous le seuil : rouge pour un AJOUT ; rouge pour une MODIFICATION qui
    # PASSE sous le seuil ; dette heritee -> advisory, jamais gate.
    if base_stats is None:
        return {"verdict": "RED", "reason": "carnet ajoute sous le seuil",
                "density": head_dens, "code_lines": head_lines}
    base_dens = base_stats["density"]
    if base_dens is None:
        # Base sans ligne de code MESURABLE : carnet de prose, cellules code
        # vides, ou base sans langue qu'une tete polyglotte empeche de
        # remesurer (#30625 R1). Le verdict reste RED (fail-closed), mais le
        # motif ne pretend plus que la PR introduit le code quand la base n'a
        # simplement pas pu etre mesuree.
        reason = "code introduit sous le seuil (base sans code)"
        if base_remeasure and base_remeasure.get("status") == "skipped":
            reason = ("remesure de la base impossible (tete polyglotte) : "
                      "verdict RED par prudence (fail-closed)")
        return {"verdict": "RED",
                "reason": reason,
                "density": head_dens, "base_density": None,
                "code_lines": head_lines}
    if base_dens < MIN_DENSITY:
        return {"verdict": "ALREADY_BELOW",
                "reason": "stock deja sous le seuil a la base (dette §I)",
                "density": head_dens, "base_density": base_dens,
                "code_lines": head_lines}
    return {"verdict": "RED",
            "reason": "densite passee sous le seuil "
                      f"({base_dens:.1%} -> {head_dens:.1%})",
            "density": head_dens, "base_density": base_dens,
            "code_lines": head_lines}
