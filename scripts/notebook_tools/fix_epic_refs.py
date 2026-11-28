#!/usr/bin/env python3
"""Deplace les references d'EPIC hors de l'en-tete d'un carnet (Epic #20250, phase 3).

Le probleme
------------
Le premier paragraphe d'un carnet (et, plus generalement, sa cellule d'en-tete)
annonce le contenu a l'apprenant. L'EPIC #20250 tranche :

    « une mention ponctuelle de provenance ("carnet issu de l'Epic #N"), en pied
    de carnet ou dans une note discrete, jamais dans le premier paragraphe ».

Le carnet doit donc presenter son etat final, sans le vocabulaire de
coordination de l'EPIC qui l'a produit (« EPIC #N, Prong B. »).

La reparation
-------------
Deux gestes mecaniques, sur la **seule** cellule d'en-tete :

1. la **clause de coordination** (« EPIC #1206, Prong B. ») est retiree de
   l'en-tete ; le reste de la phrase (la provenance pedagogique : « Port pyz3
   du notebook C# ... ») est **conserve** ;
2. la reference est deposee en **pied de carnet**, sous forme d'une note
   discrete : ``> Carnet issu de l'EPIC #1206.``

Ce qui n'est PAS touche
-----------------------
- les **cellules de code** et leurs **sorties** : l'operation ne modifie que
  des cellules markdown, donc aucune re-execution C.2 n'est due ;
- la cellule d'en-tete au-dela de la clause retiree : le reste de la cellule
  est byte-identique ;
- les carnets dont l'en-tete ne cite **aucune** EPIC : ils ne sont pas
  candidates.

Invariant de round-trip
-----------------------
Un carnet **canonique** est reecrit en ``json.dumps(nb, ensure_ascii=False,
indent=1)`` (+ la convention de fin de ligne du fichier d'origine), donc son
round-trip reste byte-identique. Un carnet **non canonique** n'est plus refuse :
il est ecrit par l'ecrivain canonique des organes de ``scripts/notebook_tools/``
(``notebook_helpers.write_notebook``), qui normalise le fichier (issue #29034).

Couture du retrait
------------------
Le retrait d'une clause laisse une ponctuation qui pend : virgule devant une
fermeture, separateur juste apres une ouverture, virgule doublee, tiret sans
complement. Cette ponctuation se **nettoie**. Une couture dont le retrait
laisserait une phrase tronquee -- la clause etait un complement gouverne, le
sujet de la phrase, la valeur d'une etiquette ou le texte d'un lien -- reste
**refusee**. Le census imprime le motif de chaque refus.

Lecture des carnets
-------------------
Par defaut l'organe ne lit que les carnets **suivis** (``git ls-files``) : un
fichier local ignore par git ne doit pas emporter le census. ``--disk`` rend
le parcours du disque ; hors d'un depot git (rien n'y est suivi), c'est aussi le
parcours du disque qui s'applique. Un carnet illisible est signale sur une ligne
et compte en fin de census ; il n'interrompt jamais le balayage.

Usage
-----
    python scripts/notebook_tools/fix_epic_refs.py --scan  <notebook|dir>
    python scripts/notebook_tools/fix_epic_refs.py --apply <notebook|dir>

``--scan`` mesure (classe de defaut) et n'ecrit rien ; ``--apply`` repare.
``--disk`` etend la lecture aux carnets non suivis.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

# La clause de coordination retiree de l'en-tete.
#
# Forme canonique mesuree (serie SMT/Z3-API, 4 carnets) :
#     « ... . EPIC #1206, Prong B. »
#     « ... . EPIC #1206, Prong B. (La section B7 Rational du C#, ...) »
#
# Le motif retient la reference d'EPIC **et** le vocabulaire de revue qui la
# suit dans la meme phrase (« Prong A/B »), qui n'a pas sa place dans un carnet
# presente a l'apprenant. Il ne retient PAS la reference elle-meme : elle est
# re-deposee en pied de carnet.
#
# La frontiere est volontairement etroite : une reference d'EPIC **hors** des
# formes ci-dessous (autre casse, « issue #N », « PR #N ») n'est pas traitee
# par cet outil — la phase 3 de l'EPIC #20250 les laisse au triage manuel.
_EPIC_CORE = r"EPIC\s*#\d+(?:[ \t]*,[ \t]*Prong[ \t]+[A-Z]\.)?"

EPIC_CLAUSE_RE = re.compile(
    # branche 1 : un groupe parenthese dont le contenu est **exactement** la
    # clause (« (epic #4960) ») -- le retrait emporte alors les parentheses,
    # donc il ne laisse pas de parenthese vide derriere lui.
    r"\([ \t]*" + _EPIC_CORE + r"[ \t]*\)"
    # branche 2 : la clause nue, eventuellement precedee de son elision
    # (« l'EPIC #1206 ») et suivie de son point final.
    r"|[ \t]*(?:[A-Za-z]'[ \t]*)?" + _EPIC_CORE + r"\.?",
    re.IGNORECASE,
)

# Le vocabulaire de revue adjoint, separe de la reference par une virgule et
# demarrant une phrase (donc precedee d'un point).
PRONG_RE = re.compile(r"(?<=[\s.!?])Prong\s+[A-Z]\.?(?=\s|$|[),.])", re.IGNORECASE)

# --- Couture du retrait : ce qui se nettoie, ce qui se refuse -------------
#
# Le retrait d'une clause laisse derriere lui une **couture**. Deux familles
# de suites ont ete mesurees sur le corpus (2026-11-28) :
#
# 1. une **ponctuation orpheline** : le texte d'origine portait deja la
#    ponctuation autour de la clause (virgule avant une fermeture, separateur
#    juste apres une ouverture, virgule doublee quand la clause etait un
#    element de liste, tiret cadratin qui n'avait plus de complement) ; le
#    retrait la rend redondante. Elle se **nettoie** mecaniquement.
# 2. une **phrase tronquee** : la clause retiree etait le complement d'un mot
#    (« le driver de l'Epic #N entraine »), le sujet d'une phrase, ou la valeur
#    d'une etiquette (« Parent : Epic #N (outil) »). La retirer laisse du
#    texte qui ne se lit plus ; l'ecriture reste **refusee**.
#
# Le controle porte sur les voisins de la clause dans le texte d'ORIGINE, pas
# sur une fenetre de caracteres : la fenetre de 40 caracteres qui vivait ici
# refusait une couture propre des qu'une etiquette etrangere a la couture
# (« **Serie** : ») tombait dans la fenetre.

# Ponctuation qui, collee a droite du retrait, laisse la phrase en suspens :
# le mot qui precede gouvernait la clause retiree, ou la clause ouvrait un
# groupe qui n'a plus de contenu.
_DANGLING_AFTER = frozenset(",;:)]([.*")
# Ponctuation qui, collee a gauche du retrait, annonce un groupe remplace.
_DANGLING_BEFORE = frozenset(",;:")
# Separateurs qui ne doivent pas garder une espace devant eux apres le
# retrait. Le deux-points en est absent : la typographie francaise en garde
# une (« Python : EPIC #N » -> « Python. », la ponctuation de la phrase
# redevient la ponctuation du libelle).
_NO_SPACE_BEFORE = frozenset(",;.)\"'")
# Marqueurs de liste ou de titre dont le contenu vient d'etre retire : un
# separateur ou un tiret colle derriere eux pend dans le vide.
_MARKUP_PREFIX = frozenset("-*+>#")
# Le tiret cadratin qui separait le libelle retire de son complement.
_DASHES = "–—-"

# Un element de source reduit a de la ponctuation par le retrait (liste
# « - EPIC #N », gras vide « **EPIC #N** ») est vide, pas refuse.
_PUNCT_ONLY_RE = re.compile(r"^[\s(\[\{)\]\},;:.—–\-|>*#`']*$")

# Les paires que le nettoyage ne reduit pas : deux points ou deux separateurs
# identiques colles a la couture apres nettoyage.
SEAM_BAD_PAIRS = {(".", "."), (",", ","), (";", ";")}

# Les motifs de refus, en clair : ce sont eux que le census imprime et que le
# rapport de PR reprend pour dire ce qui reste et sous quelle forme.
REFUS_HEAD = "retrait en tete de phrase laissant une phrase tronquee -- ecriture refusee"
REFUS_WORD_JOIN = "retrait entre deux mots laissant une phrase tronquee -- ecriture refusee"
REFUS_GOVERNED = "retrait d'un complement gouverne laissant la phrase en suspens -- ecriture refusee"
REFUS_LABEL = "retrait d'une valeur d'etiquette laissant le libelle en suspens -- ecriture refusee"
REFUS_EMPTY_LINK = "retrait laissant un lien vide -- ecriture refusee"

# La note de pied de carnet deposee par l'organe.
FOOTER_TEMPLATE = "> Carnet issu de l'EPIC #{ref}."

# Le separateur qui precede la note de pied. La forme `***` est celle du
# depot : le hook pre-commit `fix-hr-separator` convertit toute ligne `---`
# d'un carnet (ouvreur de bloc YAML) en `***`, et la forme emise ici est donc
# deja celle qu'atteindrait le hook -- l'ecriture est donc idempotente.
FOOTER_SEPARATOR = "***"


def _tracked_notebooks(target: Path) -> list[Path] | None:
    """Les carnets **suivis** sous ``target``, par ``git ls-files``.

    Le parcours du disque (``rglob``) lit aussi ce que git ignore : un fichier
    local invalide faisait perdre le census entier (constat de l'issue #29034 :
    un ``.ipynb`` non suivi et non JSON sous ``QuantConnect/ESGF-2026/lean-workspace/``
    -- dossier ignore par ``.gitignore`` -- avortait ``--scan MyIA.AI.Notebooks``
    en ``JSONDecodeError``, alors que tous les carnets suivis etaient valides).
    Le defaut ne lit donc que ce que le depot connait ; ``--disk`` rend
    l'ancien parcours. Renvoie ``None`` hors d'un depot git (il n'y a alors
    rien de suivi : l'appelant lit le disque).
    """
    completed = subprocess.run(
        ["git", "-C", str(target), "ls-files", "-z", "--", "*.ipynb"],
        capture_output=True,
        check=False,
    )
    if completed.returncode != 0:
        return None
    names = completed.stdout.decode("utf-8", "surrogateescape").split("\0")
    return sorted(target / name for name in names if name)


def _iter_notebooks(target: Path, from_disk: bool = False):
    """Les carnets a lire : suivis par defaut, tout le disque sur ``--disk``.

    Une cible fichier est toujours lue telle quelle : nommer un carnet est
    une decision explicite, pas un balayage.
    """
    if target.is_dir():
        tracked = None if from_disk else _tracked_notebooks(target)
        if tracked is None:
            yield from sorted(target.rglob("*.ipynb"))
        else:
            yield from tracked
    elif target.suffix == ".ipynb":
        yield target
    else:
        raise SystemExit(f"cible illisible : {target}")


def _header_index(cells: list[dict]) -> int | None:
    """Index de la cellule d'en-tete : la premiere cellule markdown.

    Un carnet commence par une cellule markdown d'en-tete (titre, navigation,
    provenance). Le carnet commence autrement (cellule de code, ou pas de
    cellule markdown du tout) n'est pas candidat.
    """
    for i, cell in enumerate(cells):
        if cell.get("cell_type") == "markdown":
            return i
    return None


def _last_markdown_index(cells: list[dict]) -> int | None:
    for i in range(len(cells) - 1, -1, -1):
        if cells[i].get("cell_type") == "markdown":
            return i
    return None


def _source_text(cell: dict) -> str:
    src = cell.get("source", [])
    return src if isinstance(src, str) else "".join(src)


def _set_source_text(cell: dict, text: str) -> None:
    """Ecrit la source en conservant la forme d'origine (chaine ou liste)."""
    if isinstance(cell.get("source"), str):
        cell["source"] = text
        return
    lines = text.splitlines(keepends=True)
    cell["source"] = lines


def _serialise(nb: dict, trailing_newline: bool) -> bytes:
    out = json.dumps(nb, ensure_ascii=False, indent=1)
    if trailing_newline:
        out += "\n"
    return out.encode("utf-8")


class NotebookUnreadable(Exception):
    """Carnet qu'on ne peut pas lire : signale, jamais fatal.

    Un fichier local invalide ne doit pas emporter le census entier (constat
    de l'issue #29034). Le motif porte le type et le message de l'exception
    d'origine, pour tenir sur la ligne qu'imprime le census.
    """


def _load(path: Path) -> tuple[bytes, dict]:
    """Lit le carnet, ou leve ``NotebookUnreadable`` avec un motif d'une ligne."""
    try:
        raw = path.read_bytes()
    except OSError as exc:
        raise NotebookUnreadable(f"{type(exc).__name__} : {exc}") from exc
    try:
        return raw, json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise NotebookUnreadable(f"{type(exc).__name__} : {exc}") from exc


def _prev_nonspace(text: str, pos: int) -> int:
    """Index du dernier caractere non blanc avant ``pos``, sur la ligne.

    Renvoie ``-1`` quand la couture commence sa ligne (debut du texte ou saut
    de ligne juste avant) : le caractere de la ligne precedente n'est pas un
    voisin de la couture.
    """
    i = pos - 1
    while i >= 0 and text[i] in " \t":
        i -= 1
    if i < 0 or text[i] == "\n":
        return -1
    return i


def _next_nonspace(text: str, pos: int) -> int:
    """Index du premier caractere non blanc a partir de ``pos``, sur la ligne.

    Renvoie ``-1`` quand la couture finit sa ligne (saut de ligne ou fin du
    texte).
    """
    i = pos
    while i < len(text) and text[i] in " \t":
        i += 1
    if i >= len(text) or text[i] == "\n":
        return -1
    return i


def _space_run_start(text: str, pos: int) -> int:
    """Debut de la suite d'espaces qui termine juste avant ``pos``."""
    i = pos
    while i > 0 and text[i - 1] in " 	":
        i -= 1
    return i


def _drop(text: str, start: int, end: int, pos: int) -> tuple[str, int]:
    """Retire ``text[start:end]`` et decale la couture ``pos`` en consequence."""
    text = text[:start] + text[end:]
    if pos >= end:
        pos -= end - start
    elif pos > start:
        pos = start
    return text, pos


def _line_end(text: str, pos: int) -> int:
    """Fin de la suite d'espaces qui suit ``pos`` (la ligne, elle, s'arrete)."""
    i = pos
    while i < len(text) and text[i] in " \t":
        i += 1
    return i


def _clean_seam(text: str, pos: int) -> tuple[str, int]:
    """Nettoie la couture locale du retrait.

    Tous les residus traites ici sont produits par le retrait lui-meme et se
    lisent a la couture, sans franchir le saut de ligne :

    - les espaces mecaniques : l'espace qui suivait la clause apres une
      parenthese ouvrante (« (Epic #2137 Phase 2 » -> « (Phase 2 »), l'espace
      qui la precedait devant une fermeture (« `fallacy_rules.py`
      (epic #4960), » -> « `fallacy_rules.py`, »), le double espace ;
    - la ponctuation rendue redondante : virgule devant une fermeture (« (...,
      EPIC #N) » -> « (...) »), separateur juste apres une ouverture (« (EPIC
      #N, decision D4) » -> « (decision D4) »), separateur double quand la
      clause etait un element de liste (« integrees,, strate » -> « integrees,
      strate »), tiret cadre sans complement (« series -- EPIC #N) » ->
      « series) »), deux-points dont la valeur etait la clause (« Python :
      EPIC #N. » -> « Python. »), espace devant une fermeture d'emphase
      (« Verdict SOTA ** » -> « Verdict SOTA** »).

    Un separateur qui se retrouve en fin de ligne emporte avec lui les espaces
    qui le suivent : sans cela la ligne se termine par une espace.

    Le nettoyage est **local** : le reste de la cellule reste byte-identique.
    """
    for _ in range(8):
        before = text[pos - 1: pos] if pos > 0 else ""
        after = text[pos: pos + 1]
        if after == " " and before == "(":
            text = text[:pos] + text[pos + 1:]
            continue
        if before == " " and after in _NO_SPACE_BEFORE:
            text = text[: pos - 1] + text[pos:]
            pos -= 1
            continue
        if before == " " and after == " ":
            text = text[:pos] + text[pos + 1:]
            continue
        p = _prev_nonspace(text, pos)
        n = _next_nonspace(text, pos)
        # separateur en fin de ligne : sa droite etait la clause
        if n < 0:
            if p >= 0 and text[p] in ":,;":
                text, pos = _drop(text, _space_run_start(text, p),
                                  _line_end(text, p + 1), pos)
                continue
            break
        if p < 0:
            break
        left, right = text[p], text[n]
        # separateur devant une fermeture, ou deux-points devant un point
        if (left in ",;" and right in ")]") or (left == ":" and right in ".,;"):
            text, pos = _drop(text, _space_run_start(text, p), p + 1, pos)
            continue
        # separateur juste apres une ouverture
        if left in "([" and right in ",;":
            text, pos = _drop(text, n, n + 1, pos)
            continue
        # tiret sans complement : devant une fermeture, ou apres une ouverture
        # ou un marqueur de titre dont le libelle etait la clause
        if left in _DASHES and right in ")]([":
            text, pos = _drop(text, _space_run_start(text, p), p + 1, pos)
            continue
        if (left in "([" or left in _MARKUP_PREFIX) and right in _DASHES:
            end = n + 1
            while end < len(text) and text[end] in " \t":
                end += 1
            text, pos = _drop(text, n, end, pos)
            continue
        # separateur double quand la clause etait un element de liste
        if left == right and left in ",;":
            text, pos = _drop(text, n, n + 1, pos)
            continue
        # espace devant une fermeture d'emphase
        if (text[n:n + 2] == "**" and n >= 2
                and text[n - 1] == " " and text[n - 2] not in " *"):
            text = text[:n - 1] + text[n:]
            continue
        break
    return text, pos


def _seam_refusal(text: str, start: int, end: int) -> str | None:
    """Motif de refus si le retrait de ``text[start:end]`` tronque la phrase.

    Le verdict se lit sur les **voisins de la clause dans le texte d'origine**
    -- jamais sur une fenetre : ce qui decide, c'est ce que la clause tenait
    comme role grammatical, et ce role se lit aux deux caracteres qui
    l'encadrent.

    - en tete de ligne, suivi d'un mot : la clause etait le sujet (« L'Epic
      #N a ouvert... ») ;
    - entre deux mots : la clause etait un complement (« le driver de l'Epic
      #N entraine ») ;
    - apres un mot, avant une ponctuation ou une fermeture : un mot gouverne
      la clause retiree (« au sens de l'EPIC #N : », « (Prong B de l'EPIC
      #N) ») ;
    - apres un mot, en fin de ligne : le complement gouverne s'achevait la,
      il ne reste que le mot qui le gouvernait (« dataset demo pour l'EPIC
      #N. ») ;
    - apres un deux-points : la clause etait la valeur d'un libelle (« Label :
      EPIC #N »), le libelle resterait sans valeur ;
    - apres un separateur, avant une ouverture : la clause etait la valeur
      d'une etiquette (« Parent : Epic #N (outil) ») ;
    - apres un marqueur de liste, avant un separateur : l'element de liste
      etait la clause (« - EPIC #N : marathon ») ;
    - entre crochets : le retrait viderait le texte d'un lien ;
    - apres une apostrophe non consommee par le motif : l'elision pend.

    Renvoie ``None`` quand la couture est nettoyable mecaniquement.
    """
    span = text[start:end]
    # Un groupe parenthese dont le contenu est **exactement** la clause
    # (« (EPIC #1409) ») emporte ses parentheses : le retrait est propre, le
    # voisin de gauche ne gouverne rien et le voisin de droite trouve son
    # propre sujet. Les autres formes (« de l'EPIC #1409 (grain G2) ») sont
    # des complements : la coupe se voit.
    if span.startswith("(") and span.endswith(")"):
        return None
    p = _prev_nonspace(text, start)
    n = _next_nonspace(text, end)
    before = text[p] if p >= 0 else ""
    after = text[n] if n >= 0 else ""
    if p < 0:
        if after.isalnum():
            return REFUS_HEAD
        return None
    if before in "'\u2019":
        return REFUS_GOVERNED
    if before.isalnum():
        if after.isalnum():
            return REFUS_WORD_JOIN
        if after == "" or after in _DANGLING_AFTER:
            return REFUS_GOVERNED
        return None
    if before == ":":
        return REFUS_LABEL
    if n < 0:
        return None
    if before in _DANGLING_BEFORE and after in "([":
        return REFUS_LABEL
    if before in _MARKUP_PREFIX and after in ",;:":
        return REFUS_LABEL
    if before == "[" and after == "]":
        return REFUS_EMPTY_LINK
    return None


def _strip_clause(text: str) -> tuple[str, list[str]] | None:
    """Retire la clause de coordination d'un fragment de source.

    Renvoie ``(nouveau fragment, numeros d'EPIC retires)`` ou ``None`` si le
    fragment ne contient aucune clause. Le retrait est **chirurgical** : seuls
    les spans de la clause sont effaces, plus la ponctuation rendue redondante
    a la couture (voir ``_clean_seam``). Un retrait qui laisserait une phrase
    tronquee est **refuse** (voir ``_seam_refusal``) : la couture se nettoie
    quand la ponctuation pend, jamais quand c'est le sens qui manque.
    """
    matches = list(EPIC_CLAUSE_RE.finditer(text))
    if not matches:
        return None
    refs = [m.group(0).strip() for m in matches]
    numbers = re.findall(r"EPIC\s*#(\d+)", " ".join(refs), re.IGNORECASE)
    for match in matches:
        reason = _seam_refusal(text, match.start(), match.end())
        if reason:
            raise ValueError(reason)
    new = text
    seams: list[int] = []
    for start, end in reversed([m.span() for m in matches]):
        # La clause emporte parfois le point final de la phrase (« Grain #N,
        # Epic #M. »). Ce point appartenait a la phrase, pas a la clause :
        # la virgule qui precedait la clause le redevient.
        if new[end - 1:end] == ".":
            q = _prev_nonspace(new, start)
            if q >= 0 and new[q] == ",":
                new = new[:q] + "." + new[q + 1:]
        new = new[:start] + new[end:]
        new, start = _clean_seam(new, start)
        if start > 0 and start < len(new) and new[start - 1] == "(" and new[start] == ")":
            raise ValueError("parenthese vide apres retrait -- ecriture refusee")
        seams.append(start)
    # Le vocabulaire de revue qui suivait la reference sans virgule. Il subit
    # le meme jugement que la reference : le retirer ne doit tronquer ni une
    # phrase ni un libelle.
    for match in reversed(list(PRONG_RE.finditer(new))):
        start, end = match.span()
        reason = _seam_refusal(new, start, end)
        if reason:
            raise ValueError(reason)
        new = new[:start] + new[end:]
        new, start = _clean_seam(new, start)
        seams.append(start)
    # Ce que le nettoyage ne sait pas reduire (deux points separes par le
    # retrait d'une phrase de revue) reste un refus, pas une « reparation ».
    for start in seams:
        seam = new[max(0, start - 1): start + 1]
        if len(seam) == 2 and (seam[0], seam[1]) in SEAM_BAD_PAIRS:
            raise ValueError("ponctuation orpheline a la couture -- ecriture refusee")
    # Un element reduit a de la ponctuation par le retrait (« - EPIC #N »,
    # « **EPIC #N** ») s'efface : il ne reste plus rien a dire.
    if new.strip() and _PUNCT_ONLY_RE.match(new):
        new = ""
    return new, numbers


def _rewrite_source(source) -> tuple[object, list[str]] | None:
    """Retire la clause de coordination de la source d'une cellule.

    La source d'une cellule Jupyter est une **liste de lignes**. Le retrait
    est fait **element par element** : la structure de la liste est donc
    preservee a l'octet, et le diff ne montre que les lignes touchees (une
    re-serialisation de la liste ferait apparaitre un churn de lignes sans
    changement de texte).

    Une clause qui chevauche deux elements serait la seule maniere de
    modifier la structure : elle est **refusee** (une reference d'EPIC
    residuelle dans la cellule trahit ce cas).

    La **couture de deux elements** est nettoyee quand la clause etait seule
    en tete de sa ligne et que sa fermeture y est restee (« ..., volet B,
    \\nEPIC #N) : un port ») : la fermeture remonte en fin de ligne
    precedente et la virgule qui y attendait la clause s'efface. Une
    fermeture orpheline que la ligne precedente n'attend pas (pas de
    separateur en fin de ligne) reste **refusee**.
    """
    if isinstance(source, str):
        elements = [source]
        is_list = False
    else:
        elements = list(source)
        is_list = True
    joined_before = "".join(elements)
    balance_before = joined_before.count("(") - joined_before.count(")")
    numbers: list[str] = []
    changed = False
    head_cuts: set[int] = set()
    for i, elem in enumerate(elements):
        if not isinstance(elem, str):
            raise ValueError("source non textuelle -- ecriture refusee")
        first = EPIC_CLAUSE_RE.search(elem)
        head_start = len(elem) - len(elem.lstrip(" \t"))
        out = _strip_clause(elem)
        if out is None:
            continue
        elements[i], nums = out
        numbers.extend(nums)
        changed = True
        if first is not None and first.start() == head_start:
            head_cuts.add(i)
    if not changed:
        return None
    # Couture de deux elements (voir la docstring).
    for i in sorted(head_cuts):
        if i == 0:
            continue
        head = elements[i].lstrip(" \t")
        if not head or head[0] not in ")]":
            continue
        prev = elements[i - 1]
        body = prev.rstrip("\n")
        newline = "\n" if prev.endswith("\n") else ""
        if not body.rstrip(" \t").endswith((",", ";")):
            raise ValueError(
                "ponctuation orpheline a la couture de deux lignes -- ecriture refusee"
            )
        tail = body.rstrip(" \t")[:-1] + head[0]
        rest = head[1:].lstrip(" \t")
        # Un separateur qui suivait la clause remonte avec la fermeture :
        # sinon il ouvre la ligne suivante (« ) : un port » -> « ) : » puis
        # « un port »).
        if rest[:1] in (",", ";", ":", "\u2014", "\u2013"):
            sep = rest[0]
            rest = rest[1:].lstrip(" \t")
            tail += " :" if sep == ":" else sep
        elements[i - 1] = tail + newline
        elements[i] = rest
    joined = "".join(elements)
    if re.search(r"EPIC\s*#\d+", joined, re.IGNORECASE):
        raise ValueError(
            "reference d'EPIC a cheval sur deux elements de la source -- ecriture refusee"
        )
    # Le retrait ne doit pas desequilibrer les parentheses de la cellule :
    # une parenthese qui dispara sans son pendant signale une forme que
    # l'outil ne sait pas traiter. (La parenthese vide, elle, est detectee
    # **a la couture** par `_strip_clause` -- un « () » legitime du texte
    # d'origine, comme un appel `Solver()`, ne doit pas bloquer.)
    if joined.count("(") - joined.count(")") != balance_before:
        raise ValueError("parentheses non equilibrees apres retrait -- ecriture refusee")
    return (elements if is_list else elements[0]), numbers


def _footer_note(numbers: list[str]) -> str:
    refs = ", ".join(f"#{n}" for n in dict.fromkeys(numbers))
    return f"> Carnet issu de l'EPIC {refs}."


def _append_footer(text: str, note: str) -> str:
    base = text.rstrip()
    return f"{base}\n\n{FOOTER_SEPARATOR}\n\n{note}\n"


def _plan(path: Path) -> dict:
    """Predicat d'eligibilite UNIQUE, partage par le scan et l'application.

    Le scan et l'application doivent repondre de la MEME chose sur un carnet
    donne : sinon le decompte « avant/apres » d'une fournee ne vaut rien (un
    carnet compte « repariable » par le scan mais refuse a l'ecriture). La
    forme mesuree de cette derive : une reference **citee mais non retirable**
    (reference a cheval sur deux elements de la source) -- le scan la voyait,
    l'application repondait « aucune reference d'EPIC en en-tete ».

    Le carnet **non canonique** (round-trip non byte-identique) n'est plus un
    refus : l'ecriture passe par l'ecrivain canonique des organes de
    ``notebook_tools`` (``notebook_helpers.write_notebook``), qui normalise le
    fichier au lieu de le laisser hors d'atteinte (issue #29034).

    L'ordre des controles est donc fixe, et le motif de refus est rendu tel
    quel par les deux portes :

    1. pas de cellule markdown d'en-tete -> rien a citer ;
    2. le retrait echoue (phrase tronquee, parenthese vide ou desequilibree) ;
    3. une reference est citee mais aucune clause n'est retirable ;
    4. pas de cellule markdown distincte pour le pied de carnet ;
    5. la note de pied est deja presente.
    """
    raw, nb = _load(path)
    cells = nb.get("cells", [])
    hidx = _header_index(cells)
    trailing = raw.endswith(b"\n")
    plan = {
        "path": path,
        "nb": nb,
        "cells": cells,
        "header_index": hidx,
        "canonical": False,
        "trailing_newline": trailing,
        "refs": [],
        "removable": [],
        "refused": None,
        "new_header": None,
        "footer_index": None,
        "footer": None,
    }
    if hidx is None:
        plan["refused"] = "sans cellule markdown d'en-tete"
        return plan
    plan["canonical"] = _serialise(nb, trailing) == raw
    header_text = _source_text(cells[hidx])
    plan["refs"] = re.findall(r"EPIC\s*#(\d+)", header_text, re.IGNORECASE)
    try:
        result = _rewrite_source(cells[hidx].get("source"))
    except ValueError as exc:
        plan["refused"] = f"refus : {exc}"
        return plan
    if not result:
        if plan["refs"]:
            plan["refused"] = ("reference d'EPIC citee mais clause non couverte "
                               "(reference a cheval sur deux elements de la source) "
                               "-- ecriture refusee")
        return plan
    plan["new_header"], plan["removable"] = result[0], result[1]
    # Les controles de DESTINATION sont ici, et non dans `apply_one` : c'est
    # ce qui rend le predicat unique. Mesure du 2026-11-09 (adjoint, PR #25405)
    # : `apply_one` gardait deux refus absents du scan -- une seule cellule
    # markdown, note de pied deja presente -- donc le scan annoncait
    # « repariable » la ou l'application refusait d'ecrire. Le decompte
    # « avant/apres » d'une fournee ne voulait alors rien dire.
    lidx = _last_markdown_index(cells)
    if lidx is None:
        plan["refused"] = "aucune cellule markdown pour le pied de carnet"
        return plan
    if lidx == hidx:
        plan["refused"] = "une seule cellule markdown (pas de pied distinct) -- ecriture refusee"
        return plan
    footer = _footer_note(plan["removable"])
    if footer in _source_text(cells[lidx]):
        plan["refused"] = "note de pied deja presente -- ecriture refusee"
        return plan
    plan["footer_index"] = lidx
    plan["footer"] = footer
    return plan


def analyse(path: Path) -> dict:
    """Mesure le defaut sur un carnet sans ecrire.

    Un carnet **illisible** (JSON invalide, encodage casse, fichier absent)
    n'interrompt pas le census : il est rendu avec sa cle ``unreadable``
    renseignee, et l'appelant le compte a part (issue #29034).
    """
    try:
        plan = _plan(path)
    except NotebookUnreadable as exc:
        return {
            "path": path,
            "header_index": None,
            "refs": [],
            "removable": [],
            "refused": None,
            "unreadable": str(exc),
            "canonical": None,
            "trailing_newline": None,
        }
    info = {
        "path": path,
        "header_index": plan["header_index"],
        "refs": plan["refs"],
        "removable": plan["removable"],
        "refused": plan["refused"],
        "unreadable": None,
        "canonical": plan["canonical"],
        "trailing_newline": plan["trailing_newline"],
    }
    if plan["new_header"] is not None:
        info["new_header"] = plan["new_header"]
    return info


def _write_canonical(path: Path, nb: dict) -> None:
    """Ecrit le carnet par l'ecrivain canonique des organes de ``notebook_tools``.

    ``notebook_helpers.write_notebook`` (``scripts/notebook_tools/notebook_helpers.py``)
    est l'ecrivain que les autres organes du dossier utilisent deja : il
    serialise en ``json.dump(indent=1, ensure_ascii=False)`` suivi d'un saut de
    ligne, et ne touche pas aux metadonnees papermill. Il sert ici au seul cas
    ou ``_serialise`` ne reproduit pas le fichier a l'octet -- un carnet non
    canonique (mesure : ``SW-09-JSONLD-CSharp.ipynb`` porte des lignes blanches
    parasites entre deux elements de ``source``) -- au lieu de le refuser.
    """
    here = str(Path(__file__).resolve().parent)
    if here not in sys.path:
        sys.path.insert(0, here)
    from notebook_helpers import write_notebook  # import paresseux : --scan n'en a pas besoin

    write_notebook(str(path), nb)


def apply_one(path: Path, dry_run: bool) -> str:
    try:
        plan = _plan(path)
    except NotebookUnreadable as exc:
        return f"carnet illisible ({exc}) -- ignore"
    if plan["refused"]:
        return plan["refused"]
    if plan["new_header"] is None:
        return "aucune reference d'EPIC en en-tete"
    new_header, numbers = plan["new_header"], plan["removable"]
    cells = plan["cells"]
    hidx = plan["header_index"]
    lidx = plan["footer_index"]
    footer = plan["footer"]
    if not dry_run:
        cells[hidx]["source"] = new_header
        _set_source_text(cells[lidx], _append_footer(_source_text(cells[lidx]), footer))
        if plan["canonical"]:
            path.write_bytes(_serialise(plan["nb"], plan["trailing_newline"]))
        else:
            _write_canonical(path, plan["nb"])
    return f"en-tete nettoye ({', '.join('#' + n for n in numbers)}) -> pied de carnet"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--scan", action="store_true", help="mesurer, n'ecrire rien")
    group.add_argument("--apply", action="store_true", help="reparer")
    parser.add_argument("target", help="carnet ou repertoire")
    parser.add_argument(
        "--disk",
        action="store_true",
        help="lire tout le disque (rglob) au lieu des seuls fichiers suivis",
    )
    args = parser.parse_args(argv)

    root = Path(args.target)
    candidates = 0
    refused = 0
    unreadable = 0
    for path in _iter_notebooks(root, from_disk=args.disk):
        info = analyse(path)
        if info["unreadable"]:
            unreadable += 1
            print(f"{path} : ILLISIBLE ({info['unreadable']})")
            continue
        # Un carnet qui ne cite aucune EPIC n'est ni candidat ni refuse : le
        # decompte annonce « carnets cites mais formes non couvertes ». Le
        # refus « sans cellule markdown d'en-tete » n'entre donc pas la.
        if not info["refs"]:
            continue
        if args.scan:
            if info["refused"]:
                refused += 1
                print(f"{path} : REFUS ({info['refused']})")
            else:
                candidates += 1
                print(f"{path} : en-tete cite {', '.join('#' + n for n in info['refs'])}")
        else:
            outcome = apply_one(path, dry_run=False)
            print(f"{path} : {outcome}")
    if args.scan:
        print(f"\ncarnets dont l'en-tete cite une EPIC, repairables : {candidates}")
        print(f"carnets cites mais formes non couvertes (refuses) : {refused}")
        print(f"carnets illisibles (ignores) : {unreadable}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
