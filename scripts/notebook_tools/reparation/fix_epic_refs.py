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

Ecriture canonique
------------------
Le fichier est reecrit par le writer canonique partage avec les autres organes
de ``scripts/notebook_tools/`` : ``write_notebook`` (``notebook_helpers``),
c'est-a-dire ``json.dumps(nb, ensure_ascii=False, indent=1)`` + fin de ligne
LF. Un carnet dont le round-trip n'est pas byte-identique (carnet **non
canonique**) n'est plus **refuse** : il est **normalise** au passage par ce
writer.

Lisite et perimetre de lecture
------------------------------
- Le scan lit par defaut **uniquement les carnets suivis par git**
  (``git ls-files``) ; ``--include-untracked`` ouvre la lecture au disque.
- Un carnet **illisible** (JSON invalide, encodage non UTF-8) ne fait plus
  **avorter** la fournee : il est signale en une ligne, ignore, et compte dans
  un compteur de fin de scan.

Usage
-----
    python scripts/notebook_tools/reparation/fix_epic_refs.py --scan  <notebook|dir>
    python scripts/notebook_tools/reparation/fix_epic_refs.py --apply <notebook|dir>
    python scripts/notebook_tools/reparation/fix_epic_refs.py --scan --include-untracked <dir>

``--scan`` mesure (classe de defaut) et n'ecrit rien ; ``--apply`` repare.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

from notebook_helpers import write_notebook

# La clause de coordination retiree de l'en-tete.
#
# Forme canonique mesuree (serie SolveursSMT/Z3, 4 carnets) :
#     « ... . EPIC #1206, Prong B. »
#     « ... . EPIC #1206, Prong B. (La section B7 Rational du C#, ...) »
#
# Formes de la serie Tweety (phase 3, tranche Tweety) :
#     « ... Marathon parite .NET <-> Python : EPIC #4956. »   (prefixe -> :)
#     « ... **Value-add du jumeau C# (Prong B, EPIC #3801)** » (Prong avant ref)
#     « ... (marathon #4956, parite .NET <-> Python, axe-2 SOTA #3801 Prong B) »
#     « ... (EPIC [#4667](https://github.com/jsboige/CoursIA/issues/4667)) »
#       (reference portee par un lien Markdown nu : le lien ne dit rien de plus
#       que le numero, il part avec lui ; un lien portant un titre propre,
#       comme « [Tw-3 Advanced-Logics] », n'est PAS de cette forme)
#
# Le motif retient la reference d'EPIC **et** le vocabulaire de revue qui la
# suit dans la meme phrase (« Prong A/B »), qui n'a pas sa place dans un carnet
# presente a l'apprenant. Il ne retient PAS la reference elle-meme : elle est
# re-deposee en pied de carnet. Les informations pedagogiques (nom du twin,
# librairies, transports, classe de verdict, position dans la serie) sont
# conservees : seule la reference de coordination part en pied.
#
# La frontiere est volontairement etroite : une reference d'EPIC **hors** des
# formes ci-dessous (autre casse, « issue #N » isolee, « PR #N ») n'est pas
# traitee par cet outil — la phase 3 de l'EPIC #20250 les laisse au triage
# manuel. Les genitifs mesures sont couverts ; les comptages et les formes
# dont le retrait laisserait un residu restent refuses au triage manuel.
_EPIC_REF = r"(?:#\d+|\[#\d+\]\(https://github\.com/[^)]*\))"
_EPIC_CORE = r"EPIC[ \t]*" + _EPIC_REF + r"(?:[ \t]*,?[ \t]*Prong[ \t]+[A-Z]\.?)?"

EPIC_CLAUSE_RE = re.compile(
    # branche 1 : un groupe parenthese dont le contenu est **exactement** la
    # clause (« (epic #4960) », « (Prong B, EPIC #3801) ») -- le retrait
    # emporte alors les parentheses, donc il ne laisse pas de parenthese vide
    # derriere lui.
    r"\([ \t]*(?:" + _EPIC_CORE + r"|Prong[ \t]+[A-Z][ \t]*,[ \t]*" + _EPIC_CORE + r")[ \t]*\)"
    # branche 2 : la clause nue, avec ses prefixes de coordination bornes
    # (marathon, parite, axe-SOTA), son elision ou son genitif mesure.
    # (« l'EPIC #1206 », « l'(EPIC #4956 Prong B) » : l'elision qui precede
    # directement une parenthese ouvrante emporte les DEUX parentheses du
    # renvoi -- sinon la fermante orpheline desequilibre la cellule), d'un
    # prefixe en deux-points (« Marathon parite .NET <-> Python : EPIC #4956. »)
    # ou d'une virgule de renvoi (« , parite ..., axe-2 SOTA #N Prong B »), et
    # suivie de son point final.
    # Les prefixes sont bornes a UNE suite de vocabulaire de coordination
    # (parite/marathon/axe-SOTA/Prong) : un « : » de prose ordinaire n'est
    # jamais absorbe (seuls ces prefixes terminent par le separateur).
    r"|[ \t]*(?:\b[Dd]e[ \t]+)?(?:[A-Za-z]'[ \t]*)?"
    r"(?:"
    r"[Mm]arathon[ \t]+[^,;:\n]{0,80}:[ \t]*"          # « Marathon parite .NET <-> Python : »
    r"|,[ \t]*parite[ \t]+[^.,;:\n]{0,60},[ \t]*axe-2[ \t]+SOTA[ \t]+#\d+[ \t]+Prong[ \t]+[A-Z]\.?"  # queue de parenthese de renvoi
    r")?"
    r"(\((?=" + _EPIC_CORE + r"[ \t]*\)))?(" + _EPIC_CORE + r"\.?(\))?)",
    re.IGNORECASE,
)

# Le vocabulaire de revue adjoint, separe de la reference par une virgule et
# demarrant une phrase (donc precedee d'un point).
PRONG_RE = re.compile(r"(?<=[\s.!?])Prong\s+[A-Z]\.?(?=\s|$|[),.])", re.IGNORECASE)

# Les reliquats de ponctuation qu'un retrait de clause pourrait laisser
# derriere lui. Le controle est **local** (fenetre autour de la couture) : un
# carnet peut contenir des `..` legitimes (`{0..9}`, `1.4142...`,
# `../Z3-Linq2Z3`), qui ne sont pas des residus de retrait. On controle donc
# deux espaces consecutifs et une ponctuation precedee d'un espace, plus la
# paire de caracteres a la couture meme.
SEAM_RESIDUE_RE = re.compile(
    r"[ \t]{2,}"
    # Espace avant « , ; ». Les deux-points ne sont PAS controles : la prose
    # francaise en use couramment avec espace avant (« transparence : chaque
    # mecanisme », banniere « **Position** : »), et le retrait d'une clause
    # ne cree jamais ce separateur -- le restreindre ici refuse des carnets
    # sains (mesure tranche Tweety). La couture reelle est couverte par les
    # autres regles et par SEAM_BAD_PAIRS.
    r"|[ \t]+[,;]"
    r"|\(\s*[,;:]"          # parenthese vide, suite a une clause retiree
    r"|[,;]\s*[)]"          # virgule fermant une parenthese
    r"|[A-Za-z]'[ ,;:.]"    # elision danglingue (« l'EPIC #N » -> « l', »)
    r"|\.\s+\."             # points separes
)
SEAM_WINDOW = 40
SEAM_BAD_PAIRS = {(".", "."), (",", ","), (";", ";")}
POSTCOND_WINDOW = 12
_SEP_RUN = re.compile(r"[,;·—–/|]\s+[,;:·—–/]")
_PREP_ORPHAN_RE = re.compile(
    r"\b(?:de|du|des|à|au|aux|dans|sur|par|pour|avec|sans|vers|entre)\s*[,;:)]",
    re.IGNORECASE,
)


def _postcondition(text: str, start: int, original: str, original_start: int, original_end: int) -> None:
    """Refuse les constructions vidées par le retrait à la couture.

    La fenêtre reste courte et ancrée au point de coupe : une recherche large
    signale à tort les fermetures Markdown légitimes éloignées du retrait.
    """
    before = text[start - 1:start]
    after = text[start:start + 2]
    removed = original[original_start:original_end]
    left = original[max(0, original_start - POSTCOND_WINDOW):original_start]
    right = original[original_end:original_end + POSTCOND_WINDOW]
    if re.search(r"\[\s*$", left) and re.match(r"\s*\]\(", right):
        raise ValueError("texte de lien vide apres retrait -- ecriture refusee")
    if re.search(r"\*\s*$", left) and re.match(r"\s*[,;:]", right) and re.match(r"\*?EPIC\b", removed, re.IGNORECASE):
        raise ValueError("accentuation videe apres retrait -- ecriture refusee")
    if re.match(r"\s*l['’]\s*EPIC\b", removed, re.IGNORECASE):
        raise ValueError("elision orpheline apres retrait -- ecriture refusee")
    if re.search(r"\b(?:relève|releve|dépend|depend|provient|résulte|resulte)\s*$", left, re.IGNORECASE) and re.match(
        r"\s+(?:de|du|des|d['’]|à|au|aux)\b", removed, re.IGNORECASE
    ):
        raise ValueError("preposition orpheline : complement requis supprime avec la reference -- ecriture refusee")
    seam = text[max(0, start - 1):start + 4]
    if _SEP_RUN.search(seam):
        raise ValueError("separateurs orphelins a la couture -- ecriture refusee")
    if _PREP_ORPHAN_RE.search(seam):
        raise ValueError("preposition orpheline apres retrait -- ecriture refusee")
    if re.search(r"\b(?:relève|releve|dépend|depend|provient|résulte|resulte)\s+de\s*,", seam, re.IGNORECASE):
        raise ValueError("preposition orpheline apres retrait -- ecriture refusee")
    if before in ",;:" and after[:1] == "]":
        raise ValueError("separateur colle a une fermante -- ecriture refusee")
    if before in ",;:/—–" and after[:1] == ")":
        raise ValueError("separateur orphelin avant fermante -- ecriture refusee")
    seam = text[max(0, start - 1):start + 3]
    if _SEP_RUN.search(seam):
        raise ValueError("separateurs orphelins a la couture -- ecriture refusee")
    removed = original[original_start:original_end]
    left = original[max(0, original_start - POSTCOND_WINDOW):original_start]
    if re.match(r"\s*l['’]\s*EPIC\b", removed, re.IGNORECASE):
        raise ValueError("elision orpheline apres retrait -- ecriture refusee")
    # Inspect only the *new* seam. Searching a broad window can mistake a
    # preposition elsewhere in the sentence for one orphaned by this deletion.
    seam = text[max(0, start - POSTCOND_WINDOW):start + POSTCOND_WINDOW]
    if _PREP_ORPHAN_RE.search(seam):
        raise ValueError("preposition orpheline apres retrait -- ecriture refusee")
    # Refuser les constructions où la suppression enlève aussi une préposition
    # exigée par le verbe restant (ex. « relève de l'Epic #N »). La décision
    # porte sur la couture originale, avant que le span ne soit perdu.
    if re.search(r"\b(?:relève|releve|dépend|depend|provient|résulte|resulte)\s*$", left, re.IGNORECASE) and re.match(
        r"\s+(?:de|du|des|d['’]|à|au|aux)\b", removed, re.IGNORECASE
    ):
        raise ValueError("preposition orpheline : complement requis supprime avec la reference -- ecriture refusee")

# La note de pied de carnet deposee par l'organe.
FOOTER_TEMPLATE = "> Carnet issu de l'EPIC #{ref}."

# Le separateur qui precede la note de pied. La forme `***` est celle du
# depot : le hook pre-commit `fix-hr-separator` convertit toute ligne `---`
# d'un carnet (ouvreur de bloc YAML) en `***`, et la forme emise ici est donc
# deja celle qu'atteindrait le hook -- l'ecriture est donc idempotente.
FOOTER_SEPARATOR = "***"


def _tracked_notebooks(target: Path) -> set[Path]:
    """Les ``.ipynb`` suivis par git sous ``target`` (defaut du scan).

    Le scan lit par defaut **uniquement** les carnets suivis par git
    (``git ls-files``) : un carnet ephemere non suivi (un export Lean en
    cours, un brouillon) peut etre invalide, et il ne doit plus faire
    avorter la fournee. Un chemin absolu hors depot renvoie l'ensemble
    vide (le scan n'y trouve rien a suivre), ce qui est le comportement
    attendu.
    """
    res = subprocess.run(
        ["git", "ls-files", "-z", "--", str(target)],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if res.returncode != 0:
        return set()
    return {Path(p) for p in res.stdout.split("\0") if p.endswith(".ipynb")}


def _iter_notebooks(target: Path, tracked: set[Path] | None = None):
    """Parcourt les carnets a traiter.

    ``tracked`` borne la lecture aux carnets suivis par git (defaut du scan
    sur un repertoire) ; ``None`` lit tout ce qui est sur disque (flag
    ``--include-untracked``). Un fichier nomme explicitement est toujours
    lu, meme non suivi : c'est un choix explicite, et la garde de lecture
    (``_plan``) protege contre un JSON invalide.
    """
    if target.is_dir():
        for p in sorted(target.rglob("*.ipynb")):
            if tracked is None or p in tracked:
                yield p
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
    """Retourne le dernier markdown qui n'est suivi d'aucun code.

    Une cellule markdown suivie d'une cellule de code peut être l'énoncé d'un
    exercice : y déposer le pied séparerait l'énoncé de son stub. Si le carnet
    ne possède aucun markdown terminal après son dernier code, le caller refuse
    l'application pour triage manuel.
    """
    last_code = max(
        (i for i, cell in enumerate(cells) if cell.get("cell_type") == "code"),
        default=-1,
    )
    for i in range(len(cells) - 1, last_code, -1):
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


def _clean_seam(text: str, pos: int) -> tuple[str, int]:
    """Nettoie la couture locale du retrait.

    Trois residus mecaniques, tous produits par le retrait lui-meme :

    - l'espace qui precedait la clause et qui se retrouve devant une virgule
      (« `fallacy_rules.py` (epic #4960), » -> « `fallacy_rules.py`, ») ;
    - l'espace qui suivait la clause et qui se retrouve apres une parenthese
      ouvrante (« (Epic #2137 Phase 2 » -> « (Phase 2 ») ;
    - le double espace, et l'espace terminale laissee par un groupe parenthese
      retire a la fin d'un titre.

    Le nettoyage est **local** (deux caracteres de part et d'autre de la
    coupe) : le reste de la cellule reste byte-identique.
    """
    for _ in range(4):
        before = text[pos - 1: pos]
        after = text[pos: pos + 1]
        if after == " " and before in "(,":
            text = text[:pos] + text[pos + 1:]
            continue
        if before == " " and after in ",;:)":
            text = text[: pos - 1] + text[pos:]
            pos -= 1
            continue
        # Une reference de la forme « titre (Prong B, EPIC #N)\n » laissait
        # l'espace qui precedait le groupe parenthese en fin de ligne. Ce
        # reliquat est produit par la coupe : l'oter est chirurgical et evite
        # un titre markdown avec une espace terminale.
        if before == " " and after == "\n":
            text = text[: pos - 1] + text[pos:]
            pos -= 1
            continue
        if before == " " and after == " ":
            text = text[:pos] + text[pos + 1:]
            continue
        break
    return text, pos


def _clean_line_residue(text: str, pos: int) -> tuple[str, int]:
    """Supprime la ligne de la coupe si le retrait la laisse a la ponctuation.

    Le nettoyage de ``_clean_seam`` est **local** (deux caracteres de part
    et d'autre de la coupe) : il ne voit pas le cas ou le retrait d'une
    clause reduit une **ligne entiere** a un residu de ponctuation (``(``,
    ``,``, ``--``, ``;``) ou a la vide. Cette ligne ne porte plus
    d'information pedagogique : elle est supprimee (avec son saut de
    ligne), au lieu de declencher le refus « residu de ponctuation ».

    Le test est **strict** : la ligne ne doit contenir AUCUN caractere
    alphanumerique. Une ligne qui garde un mot (une phrase tronquee par le
    retrait) n'est **pas** touchee et reste soumise aux controles de residu
    qui suivent -- donc refusee au triage manuel. C'est ce qui fait de ce
    nettoyage un ajout strictement borne : il ne change le comportement que
    sur les lignes sans alphanumerique, et laisse intact tous les refus
    existants (postconditions, ``SEAM_RESIDUE_RE``, ``SEAM_BAD_PAIRS``).
    """
    for _ in range(3):
        line_start = text.rfind("\n", 0, pos) + 1
        line_end = text.find("\n", pos)
        if line_end == -1:
            line_end = len(text)
        line = text[line_start:line_end]
        if re.search(r"[A-Za-z0-9]", line):
            break  # la ligne garde du contenu : on ne la supprime pas
        if line_end < len(text):
            text = text[:line_start] + text[line_end + 1:]
        else:
            text = text[:line_start]
        pos = line_start
    return text, pos


def _strip_clause(text: str) -> tuple[str, list[str]] | None:
    """Retire la clause de coordination d'un fragment de source.

    Renvoie ``(nouveau fragment, numeros d'EPIC retires)`` ou ``None`` si le
    fragment ne contient aucune clause. Le retrait est **chirurgical** : seuls
    les spans de la clause sont effaces, plus les trois residus mecaniques de
    la couture (voir ``_clean_seam``). Si le retrait reduit une **ligne** a un
    residu de ponctuation, ``_clean_line_residue`` supprime cette ligne. Si le
    retrait laisse un residu de ponctuation **sur une ligne qui garde un mot**,
    la fonction **refuse** plutot que de retoucher le fragment -- l'appelant
    ecrit alors la correction a la main.
    """
    matches = list(EPIC_CLAUSE_RE.finditer(text))
    if not matches:
        return None
    refs = [m.group(0).strip() for m in matches]
    numbers = [a or b for a, b in re.findall(
        r"EPIC\s*#(\d+)|EPIC\s*\[#(\d+)\]", " ".join(refs), re.IGNORECASE
    )]
    new = text
    offset = 0
    for original_start, original_end in [m.span() for m in matches]:
        start, end = original_start - offset, original_end - offset
        new = new[:start] + new[end:]
        offset += original_end - original_start
        new, start = _clean_seam(new, start)
        new, start = _clean_line_residue(new, start)
        if start > 0 and start < len(new) and new[start - 1] == "(" and new[start] == ")":
            raise ValueError("parenthese vide apres retrait -- ecriture refusee")
        window = new[max(0, start - SEAM_WINDOW): start + SEAM_WINDOW]
        if SEAM_RESIDUE_RE.search(window):
            raise ValueError("residu de ponctuation apres retrait -- ecriture refusee")
        seam = new[max(0, start - 1): start + 1]
        if len(seam) == 2 and (seam[0], seam[1]) in SEAM_BAD_PAIRS:
            raise ValueError("ponctuation orpheline a la couture -- ecriture refusee")
        _postcondition(new, start, text, original_start, original_end)
    # Le vocabulaire de revue qui suivait la reference sans virgule.
    new = PRONG_RE.sub("", new)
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
    for i, elem in enumerate(elements):
        if not isinstance(elem, str):
            raise ValueError("source non textuelle -- ecriture refusee")
        out = _strip_clause(elem)
        if out is None:
            continue
        elements[i], nums = out
        numbers.extend(nums)
        changed = True
    if not changed:
        return None
    joined = "".join(elements)
    if re.search(r"EPIC\s*(?:#\d+|\[#\d+\])", joined, re.IGNORECASE):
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
    carnet compte « repariable » par le scan mais refuse a l'ecriture). Les
    deux formes mesurees de cette derive :

    - une reference **citee mais non retirable** (reference a cheval sur deux
      elements de la source) : le scan la voyait, l'application repondait
      « aucune reference d'EPIC en en-tete ».

    (Le troisieme cas historique -- le carnet **non canonique**, round-trip
    non byte-identique, que l'application refusait d'ecrire -- n'est plus un
    refus : l'ecrit passe par le writer canonique ``write_notebook`` qui
    normalise le carnet. ``canonical`` reste mesure et rendu a titre
    d'information.)

    L'ordre des controles est donc fixe, et le motif de refus est rendu tel
    quel par les deux portes :

    1. le carnet est illisible (JSON invalide) -> signale et ignore, non refus ;
    2. pas de cellule markdown d'en-tete -> rien a citer ;
    3. le retrait echoue (residu de ponctuation, parenthese desequilibree) ;
    4. une reference est citee mais aucune clause n'est retirable ;
    5. pas de cellule markdown distincte, apres le dernier code, pour le pied ;
    6. la note de pied est deja presente.
    """
    raw = path.read_bytes()
    try:
        nb = json.loads(raw.decode("utf-8"))
    except (json.JSONDecodeError, UnicodeDecodeError) as exc:
        # Un carnet illisible (JSON invalide, encodage non UTF-8) ne doit plus
        # faire avorter la fournee : il est signale en une ligne et ignore, et
        # le compteur de fin de scan le rend visible.
        return {
            "path": path,
            "nb": None,
            "cells": [],
            "header_index": None,
            "canonical": False,
            "trailing_newline": False,
            "refs": [],
            "removable": [],
            "refused": None,
            "new_header": None,
            "footer_index": None,
            "footer": None,
            "unreadable": f"JSON illisible : {exc}",
        }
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
    # ``canonical`` reste mesure et rendu (``analyse``) : il signale un carnet
    # dont l'ecrit differait du format canonique. Ce n'est plus un motif de
    # refus -- l'ecrit passe par le writer canonique ``write_notebook``
    # (``notebook_helpers``), qui normalise le carnet au passage.
    plan["canonical"] = _serialise(nb, trailing) == raw
    header_text = _source_text(cells[hidx])
    plan["refs"] = [a or b for a, b in re.findall(
        r"EPIC\s*#(\d+)|EPIC\s*\[#(\d+)\]", header_text, re.IGNORECASE
    )]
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
        plan["refused"] = (
            "aucune cellule markdown apres la derniere cellule de code "
            "pour le pied de carnet -- triage manuel requis"
        )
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
    """Mesure le defaut sur un carnet sans ecrire."""
    plan = _plan(path)
    info = {
        "path": path,
        "header_index": plan["header_index"],
        "refs": plan["refs"],
        "removable": plan["removable"],
        "refused": plan["refused"],
        "canonical": plan["canonical"],
        "trailing_newline": plan["trailing_newline"],
    }
    if plan["new_header"] is not None:
        info["new_header"] = plan["new_header"]
    if plan.get("unreadable"):
        info["unreadable"] = plan["unreadable"]
    return info


def apply_one(path: Path, dry_run: bool) -> str:
    plan = _plan(path)
    if plan.get("unreadable"):
        return plan["unreadable"]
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
        # Ecrit par le writer canonique partage avec les autres organes de
        # scripts/notebook_tools/ (``write_notebook``) : un carnet non
        # canonique (round-trip non byte-identique) est normalise au passage.
        write_notebook(str(path), plan["nb"])
    return f"en-tete nettoye ({', '.join('#' + n for n in numbers)}) -> pied de carnet"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--scan", action="store_true", help="mesurer, n'ecrire rien")
    group.add_argument("--apply", action="store_true", help="reparer")
    parser.add_argument("target", help="carnet ou repertoire")
    parser.add_argument(
        "--include-untracked", action="store_true",
        help="lire aussi les carnets non suivis par git (defaut : suivis seulement)",
    )
    args = parser.parse_args(argv)

    root = Path(args.target)
    tracked = None if args.include_untracked else _tracked_notebooks(root)
    candidates = 0
    refused = 0
    unreadable = 0
    for path in _iter_notebooks(root, tracked):
        info = analyse(path)
        # Un carnet illisible (JSON invalide) est signale en une ligne et
        # ignore : il ne doit plus faire avorter la fournee.
        if info.get("unreadable"):
            unreadable += 1
            print(f"{path} : ILLISIBLE ({info['unreadable']}) -- ignore")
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
        if unreadable:
            print(f"carnets illisibles (JSON invalide), ignores : {unreadable}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
