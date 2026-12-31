"""Ratchet gate: code cells of changed notebooks must keep a minimum comment
density (issue #26782, user Concerns #26607 / #26616 du 15/11).

« le code est non commenté et tres difficile a lire. Le CI devrait le
rejeter sur ces deux bases. » Aucun organe du depot ne mesurait la densite
de commentaires (recherche ``comment_density|comment_ratio`` dans scripts/ :
0 resultat au 15/11). Mesure de premier passage sur main (``88727241266``) :
C# 331 carnets, mediane 21,5 %, p10 4,1 %, 38 sous 5 % ; Python 1456 carnets,
mediane 17,9 %, p10 7,6 %, 69 sous 5 %. Les tetes des PRs motivees : Z3-20
C# (#26613) 1,0 % ; Ataraxos 13h C# (#26616) 3,3 % ; Frontieres-05 Python
(#26607) 3,7 % -- 5 a 20 fois sous la mediane, et rare sur le stock (107
carnets sur 1787). L'incident est donc un APPORT du Marathon II, pas une
dette generale : le ratchet ne juge que le diff.

Classification par TOKENIZER, pas par regex (spec point 1) : la mesure de
l'issue etait un premier passage regex ; l'organe classe chaque ligne
physique par token -- Python via ``tokenize`` (stdlib), C# par machine a
etats consciente des chaines (``//``, ``/* */``, ``@"..."`` verbatim,
``$"..."`` interpole, echappements, litteraux char). Un ``#`` ou un ``//``
DANS une chaine ne compte pas comme commentaire. La classification des
lignes est celle posee par #26694 pour les marqueurs de stub (lignes de
commentaire seules lues, jamais la chaine voisine).

Classes de ligne (une ligne = exactement une classe) :

  CODE         porte au moins un token significatif hors commentaire
  COMMENT      porte au moins un token commentaire (ligne entiere OU fin de
               ligne -- un commentaire de fin de ligne compte, spec #26782 ;
               la ligne porte alors COMMENT meme si elle porte aussi du code)
  STRING_CONT  continuation d'une chaine multi-lignes (docstring, verbatim) :
               ni code ni commentaire -- une docstring n'est pas un ``#``
  BLANK        vide ou whitespace
  EXCLUDED     magies et directives : ``%magic``, ``!shell``, ``#r``,
               ``#!polyglot``, directives preprocesseur C#

Densite = lignes COMMENT / lignes CODE. Une ligne a commentaire de fin de
ligne compte au numerateur ET reste une ligne de code au denominateur
(un commentaire de fin de ligne compte, spec #26782) : sans cela, un carnet
dont chaque ligne porterait un trailing reduirait le denominateur a zero et
echapperait au gate par construction. Une ligne entiere commentaire
n'entre qu'au numerateur.

Le ratchet (spec point 2), bloquant, borne au diff comme ses freres
``check_output_failure_text.py`` / ``check_output_collapse.py`` :

  - carnet AJOUTE par la PR : rouge si >= 40 lignes de code ET densite < 5 %
    -- c'est le coeur de la demande user (« le CI devrait le rejeter ») ;
  - carnet MODIFIE : rouge si >= 40 lignes de code ET la densite PASSE sous
    5 % (base >= 5 % -> tete < 5 %) ;
  - APPORT de la PR (les CELLULES AJOUTEES, mesurees a part du stock) :
    rouge si l'apport a >= 40 lignes de code ET sa densite est < 5 %. Une
    PR qui ajoute 45 lignes de code sans commentaire est donc rouge meme
    dans un carnet propre, et meme quand le carnet porte une dette
    heritee -- sans cette regle, l'apport invisible d'un carnet propre
    passait, et celui d'un carnet endette ne rougissait pas non plus
    (ALREADY_BELOW, advisory). L'apport est identifie par l'ID des
    cellules (nbformat 4.5) : une cellule MODIFIEE garde son id et n'est
    donc pas un apport ; sans id, l'alignement des sources distingue
    l'insertion d'une modification ;
  - le stock de main n'est JAMAIS juge par le gate : un carnet deja sous le
    seuil a la base qui y reste est signale ADVISORY (ALREADY_BELOW), pas
    rouge -- c'est la dette du plan de remediation (§I de #26782), pas celle
    de la PR. Un carnet qui retombe sous 40 lignes de code n'est pas juge.

Une base sans noyau n'est pas toujours remesurable : la remesure sous la
langue de la tete exige une tete MONO-LANGUE. Ce qui a ete mesure est donc
publie par carnet dans ``base_remeasure`` (JSON et sortie texte) :
``{"status": "measured", "language": ...}``, ``{"status": "partial", ...}``
(une partie des cellules de la base reste sans langue connue : la densite de
base est une mesure PARTIELLE), ou ``{"status": "skipped", "reason": "tete
polyglotte"}``. Dans ce dernier cas le verdict reste RED, par prudence
(fail-closed) : le motif dit « remesure impossible », il n'affirme plus
« base sans code » alors que la base en porte (#30625).

Second axe « difficile a lire » (spec point 3), ADVISORY (mesurer avant de
bloquer), calcule sur les carnets changes :

  LONG_LINE      ligne de cellule code de plus de 120 caracteres
  LONG_BLOCK     plus de 60 lignes consecutives CODE/STRING_CONT sans un
                 seul commentaire dans la meme cellule
  ONE_LETTER     identifiant d'une lettre hors indice de boucle -- exemptes :
                 variables de ``for X in`` / ``for X, Y in`` / comprehension
                 (Python), ``for (T X =`` / ``foreach (var X in`` (C#) ;
                 heuristique ANNOUNCEE, pas une analyse semantique

Un organe de densite peut pousser au commentaire de remplissage ; les
reviewers verifient qu'un commentaire dit POURQUOI ou CE QUE REPRESENTE une
variable, pas qu'il paraphrase la ligne (spec #26782, dernier alinea).

Usage:
    python check_code_comment_density.py <base-ref> [--json]
    python check_code_comment_density.py <base-ref> --readability [--json]
    python check_code_comment_density.py --all [--json]
    python check_code_comment_density.py --self-test

Le mode ratchet resoud la base en merge-base(base, HEAD) : une branche en
retard de sa base est jugee sur son seul diff (convention #11528, reprise
de check_output_failure_text.py). Le mode ``--readability`` ne JAMAIS
gater : exit 0, findings imprimés (enregistre blocking=False).

Exit 1 (mode ratchet seul) ssi au moins un carnet change est rouge.
"""

from __future__ import annotations

import argparse
import difflib
import json
import re
import subprocess
import sys
from pathlib import Path

# La COUCHE DE CLASSIFICATION des lignes -- le classement par TOKENIZER
# (Python via tokenize, C# par machine a etats consciente des chaines), le
# COMPTE des lignes par classe et le VERDICT du ratchet -- sort dans le
# module pur scripts/notebook_tools/comment_density_classify.py : ce module
# ne parle a PERSONNE (ni reseau, ni disque, ni horloge, ni journal), il
# recoit des lignes de code deja lues et rend des comptes et des verdicts.
# L'organe garde la lecture des carnets, les statistiques et les effets.
try:
    import comment_density_classify
except ImportError:  # l'organe importe depuis un dossier hors du sien
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import comment_density_classify  # type: ignore[no-redef]

# Cet artefact precis est declare hors corpus (#18741). Sa transformation
# pendant le renommage #31806 le fait apparaitre comme nouvel ajout a git.
# Ne pas etendre cette exemption aux autres fichiers generes.
GENERATED_EXEMPTION = "MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-99-Notebook-Generated-Python.ipynb"

# Les classes de ligne et les seuils du ratchet ont UNE source : le module de
# classification. L'organe les REPARTIT -- aucune copie, aucune reecriture.
CODE = comment_density_classify.CODE
COMMENT = comment_density_classify.COMMENT
STRING_CONT = comment_density_classify.STRING_CONT
BLANK = comment_density_classify.BLANK
EXCLUDED = comment_density_classify.EXCLUDED
MIN_DENSITY = comment_density_classify.MIN_DENSITY
MIN_CODE_LINES = comment_density_classify.MIN_CODE_LINES

# La classification elle-meme : l'organe la RELIT dans le module.
classify_python = comment_density_classify.classify_python
classify_csharp = comment_density_classify.classify_csharp
verdict = comment_density_classify.verdict

# Seuils de l'axe lisibilite (spec #26782, point 3) : ils restent ici, ils ne
# servent qu'aux statistiques de l'organe.
LONG_LINE_CHARS = 120       # axe lisibilite, advisory
LONG_BLOCK_LINES = 60       # axe lisibilite, advisory

# Exclusions de livraison, comme check_output_failure_text.py.
EXCLUDE_MARKERS = ("/.ipynb_checkpoints/", "/archive/", "/_output/",
                   "/research/")

BS = "\\"

CODE = "CODE"
COMMENT = "COMMENT"
STRING_CONT = "STRING_CONT"
BLANK = "BLANK"
EXCLUDED = "EXCLUDED"

PY_LANGS = {"python", "python3", "ipykernel"}
CSHARP_LANGS = {"csharp", "c#", "cs"}
FSHARP_LANGS = {"fsharp", "f#", "fs"}


# ---------------------------------------------------------------------------
# Langue d'une cellule / d'un carnet.
# ---------------------------------------------------------------------------

def _norm(lang: str | None) -> str | None:
    if not lang:
        return None
    l = lang.strip().lower()
    if l in PY_LANGS or l.startswith("python"):
        return "python"
    if l in CSHARP_LANGS or "csharp" in l:
        return "csharp"
    if l in FSHARP_LANGS or "fsharp" in l:
        return "fsharp"
    return None


def cell_language(cell: dict, kernel_lang: str | None) -> str | None:
    """Langue d'une cellule : metadata, magie polyglot, puis kernel."""
    meta = cell.get("metadata") or {}
    lang = _norm(meta.get("language"))
    if lang:
        return lang
    src_lines = cell.get("source") or []
    first = ""
    for piece in src_lines:
        first = piece
        break
    m = re.match(r"^#!\s*(csharp|fsharp|python|pwsh)\b", first.strip().lower())
    if m:
        return _norm(m.group(1))
    return kernel_lang


def kernel_language(nb: dict) -> str | None:
    ks = (nb.get("metadata") or {}).get("kernelspec") or {}
    name = str(ks.get("name") or "").lower()
    display = str(ks.get("display_name") or "").lower()
    for blob in (name, display):
        lang = _norm(blob)
        if lang:
            return lang
        if ".net" in blob or "polyglot" in blob:
            # .NET Interactive, langue par cellule ; csharp par defaut.
            return "csharp"
    return None


# ---------------------------------------------------------------------------
# Statistiques d'un carnet.
# ---------------------------------------------------------------------------

def notebook_stats(nb: dict, forced_lang: str | None = None) -> dict:
    """Compte par langue + densite agregee du carnet.

    ``forced_lang`` sert a remesurer une base dont le noyau ne dit pas la
    langue (kernelspec absent ou vide) sous la langue de la tete : sans lui,
    ses cellules tombent toutes en ``unknown_language_cells`` et la base se
    lit « sans code » alors que son code est intact.
    """
    klang = kernel_language(nb) or _norm(forced_lang)
    per_lang: dict[str, dict] = {}
    long_lines = 0
    long_blocks = 0
    one_letter_hits = 0
    unknown_lang_cells = 0
    degraded_cells = 0
    for cell in nb.get("cells", []) or []:
        if cell.get("cell_type") != "code":
            continue
        source = "".join(cell.get("source") or [])
        if not source.strip():
            continue
        lang = cell_language(cell, klang)
        if lang is None:
            unknown_lang_cells += 1
            continue
        if lang == "python":
            fallbacks: list = []
            classes = classify_python(source, degraded=fallbacks)
            degraded_cells += 1 if fallbacks else 0
        else:
            classes = classify_csharp(source, fsharp=(lang == "fsharp"))
        bucket = per_lang.setdefault(
            lang, {"code": 0, "comment": 0, "cells": 0})
        bucket["cells"] += 1
        # Les COMPTES par classe sont rendus par le module de classification :
        # une ligne a commentaire de fin de ligne compte au numerateur ET
        # reste une ligne de code au denominateur (voir la docstring du
        # module).
        compte = comment_density_classify.count_lines(source, classes, lang)
        bucket["code"] += compte["code"]
        bucket["comment"] += compte["comment"]
        # Axe lisibilite (advisory) : calcule sur les memes classes.
        for line in source.splitlines():
            if len(line) > LONG_LINE_CHARS:
                long_lines += 1
        run = 0
        for c in classes:
            if c in (CODE, STRING_CONT):
                run += 1
                if run == LONG_BLOCK_LINES + 1:
                    long_blocks += 1
            elif c == COMMENT:
                run = 0
        one_letter_hits += _one_letter_count(source, lang)
    code_lines = sum(b["code"] for b in per_lang.values())
    comment_lines = sum(b["comment"] for b in per_lang.values())
    density = (comment_lines / code_lines) if code_lines else None
    return {
        "code_lines": code_lines,
        "comment_lines": comment_lines,
        "density": density,
        "per_language": per_lang,
        "unknown_language_cells": unknown_lang_cells,
        # Cellules Python mesurees par le repli (tokenize en echec) : la
        # mesure de ce carnet est approchee, et elle le DIT.
        "py_degraded": degraded_cells,
        "readability": {
            "long_lines": long_lines,
            "long_blocks": long_blocks,
            "one_letter_identifiers": one_letter_hits,
        },
    }


_LOOP_EXEMPT = re.compile(
    r"for\s+[A-Za-z_]\s*(?:,\s*[A-Za-z_]\s*)*in\b"       # python for
    r"|for\s*\(\s*[A-Za-z_][\w<>.]*\s+[A-Za-z_]\s*="      # csharp for init
    r"|foreach\s*\(\s*[\w<>.]+\s+[A-Za-z_]\s+in\b"        # csharp foreach
)

_IDENT = re.compile(r"\b[A-Za-z_]\b")


def _one_letter_count(source: str, lang: str) -> int:
    """Identifiants d'une lettre hors indices de boucle (heuristique).

    Exemptes : variables de boucle detectees par les motifs ``_LOOP_EXEMPT``
    sur la MEME cellule. Le compte restant est un signal de lisibilite,
    pas une analyse semantique -- advisory uniquement.
    """
    exempt = set(m.group(0) for m in _LOOP_EXEMPT.finditer(source))
    # Le motif capture la clause ; extraire les lettres seules.
    exempt_letters = set(re.findall(r"\b[A-Za-z_]\b", " ".join(exempt)))
    stripped = strip_comments(source, lang)
    hits = [m.group(0) for m in _IDENT.finditer(stripped)
            if m.group(0) not in exempt_letters]
    return len(hits)


def strip_comments(source: str, lang: str) -> str:
    """Source sans les commentaires (pour l'axe one-letter)."""
    if lang == "python":
        classes = classify_python(source)
    else:
        classes = classify_csharp(source, fsharp=(lang == "fsharp"))
    lines = source.splitlines()
    kept = [line for line, c in zip(lines, classes) if c != COMMENT]
    return "\n".join(kept)


# ---------------------------------------------------------------------------
# Git plumbing (convention check_output_failure_text.py).
# ---------------------------------------------------------------------------

def git(*args, cwd=None):
    try:
        out = subprocess.run(["git", "-c", "core.quotePath=false", *args], cwd=cwd, capture_output=True,
                             encoding="utf-8", errors="replace", check=False)
    except OSError:
        return None
    return out.stdout if out.returncode == 0 else None


def resolve_base(base, cwd=None):
    out = git("merge-base", base, "HEAD", cwd=cwd)
    return out.strip() if out and out.strip() else base


def diff_notebooks(base, head="HEAD", cwd=None):
    """Carnets changes : ``[(chemin_tete, chemin_origine)]``.

    ``--name-status -M -C`` rend ``R<score>``/``C<score>`` suivis du chemin
    d'ORIGINE puis du nouveau. ``--name-only`` ne rend que le nouveau : la
    base se lisait alors au nouveau chemin (absent a la base), le carnet
    passait pour un AJOUT et un ``git mv`` pur -- qui n'ajoute rien --
    rougissait. La base se lit desormais au chemin d'origine.
    """
    raw = git("diff", "--name-status", "-z", "-M", "-C",
              "--diff-filter=ACMR", base, head, "--", "*.ipynb", cwd=cwd)
    if raw is None:
        return []
    fields = raw.split("\0")
    pairs = []
    i = 0
    while i < len(fields):
        status = fields[i].strip()
        if not status:
            i += 1
            continue
        if status[0] in ("R", "C"):
            if i + 2 >= len(fields):
                break
            origin, target = fields[i + 1], fields[i + 2]
            i += 3
        else:
            if i + 1 >= len(fields):
                break
            origin = target = fields[i + 1]
            i += 2
        target_posix = target.strip().replace(BS, "/")
        origin_posix = origin.strip().replace(BS, "/")
        if not target_posix:
            continue
        if any(m in "/" + target_posix for m in EXCLUDE_MARKERS):
            continue
        if target_posix == GENERATED_EXEMPTION:
            # Uniquement l'artefact connu ; les autres restent juges.
            continue
        pairs.append((target_posix, origin_posix))
    return sorted(pairs)


def changed_notebooks(base, head="HEAD", cwd=None):
    """Chemins de TETE des carnets changes (compatibilite)."""
    return [target for target, _origin in diff_notebooks(base, head, cwd=cwd)]


def all_notebooks(cwd=None):
    out = git("ls-files", "*.ipynb", cwd=cwd)
    if out is None:
        return []
    paths = []
    for line in out.splitlines():
        posix = line.strip().replace(BS, "/")
        if posix and not any(m in "/" + posix for m in EXCLUDE_MARKERS):
            paths.append(posix)
    return sorted(paths)


def read_notebook_at(ref, path, cwd=None):
    if ref is None:
        try:
            # ``cwd`` n'est pas decoratif : sans lui la tete se lit relative
            # au cwd du PROCESSUS, pas a celui du depot mesure (un appel
            # depuis un autre repertoire rend « carnet absent »).
            file = Path(cwd) / path if cwd else Path(path)
            return json.loads(file.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return None
    raw = git("show", ref + ":" + path, cwd=cwd)
    if raw is None:
        return None
    try:
        return json.loads(raw)
    except ValueError:
        return None


# ---------------------------------------------------------------------------
# L'APPORT de la PR : les cellules AJOUTEES, pas le stock du carnet.
# ---------------------------------------------------------------------------


def _signature(cell: dict) -> tuple:
    """Identite de contenu d'une cellule : type + source concatenee."""
    return (cell.get("cell_type"), "".join(cell.get("source") or []))


def added_cells(base_nb: dict | None, head_nb: dict) -> list[dict]:
    """Cellules de la tete ABSENTES de la base : l'apport de la PR.

    Deux lectures, dans cet ordre :

    - quand les cellules portent un ``id`` (nbformat 4.5), l'id fait foi :
      une cellule MODIFIEE garde son id, elle n'est donc pas une cellule
      ajoutee ;
    - sans id, l'alignement des sources (``difflib``) distingue l'INSERTION
      d'une MODIFICATION : un bloc ``replace`` est une modification, pas un
      apport.

    Le stock herite n'entre jamais dans le resultat : c'est lui qui rendait
    l'apport de la PR invisible (#26782).
    """
    cells = list(head_nb.get("cells") or [])
    if base_nb is None:
        return cells
    base_cells = list(base_nb.get("cells") or [])
    base_ids = {c.get("id") for c in base_cells if c.get("id")}
    if base_ids and any(c.get("id") for c in cells):
        return [c for c in cells
                if c.get("id") and c["id"] not in base_ids]
    matcher = difflib.SequenceMatcher(
        a=[_signature(c) for c in base_cells],
        b=[_signature(c) for c in cells])
    ajoutes: list[dict] = []
    for tag, _i1, _i2, j1, j2 in matcher.get_opcodes():
        if tag == "insert":
            ajoutes.extend(cells[j1:j2])
    return ajoutes


def added_stats(base_nb: dict | None, head_nb: dict) -> dict | None:
    """Mesure des cellules ajoutees : lignes de code, commentaires, densite.

    ``None`` quand la PR n'ajoute aucune cellule : il n'y a alors rien a
    juger sur l'apport, et les regles du carnet entier s'appliquent seules.
    """
    cells = added_cells(base_nb, head_nb)
    if not cells:
        return None
    sous = {"cells": cells,
            "metadata": head_nb.get("metadata") or {},
            "nbformat": 4, "nbformat_minor": 5}
    stats = notebook_stats(sous)
    if not stats["code_lines"]:
        return None
    return {k: stats[k] for k in ("code_lines", "comment_lines", "density")}


def compare(base_ref, head_ref, paths, cwd=None):
    rows = []
    for entry in paths:
        # ``diff_notebooks`` rend (tete, origine) : la base se lit a
        # l'origine, sinon un renommage se lit comme un ajout.
        path, origin = entry if isinstance(entry, tuple) else (entry, entry)
        base_nb = read_notebook_at(base_ref, origin, cwd=cwd)
        head_nb = read_notebook_at(head_ref, path, cwd=cwd)
        if head_nb is None:
            continue
        base_stats = notebook_stats(base_nb) if base_nb is not None else None
        head_stats = notebook_stats(head_nb)
        # Base sans langue resoluble (kernelspec absent ou vide -- l'etat des
        # carnets qu'une PR de noyau dote) alors que la tete en a une : la base
        # n'est pas « sans code », elle est sans langue. On la remesure sous la
        # langue de la tete, sinon une dette heritee se lit comme un apport de
        # la PR et rougit la PR qui la rend seulement mesurable (#26782 : dette
        # heritee -> ALREADY_BELOW, jamais gate). Une base sans cellule code
        # reste « sans code » : le hint ne s'applique qu'aux cellules non
        # resolues.
        base_hint = None
        base_remeasure = None
        if base_stats is not None and base_stats["unknown_language_cells"] > 0:
            unknown = base_stats["unknown_language_cells"]
            if base_stats["code_lines"] == 0:
                langs = sorted(head_stats["per_language"])
                if len(langs) == 1:
                    base_hint = langs[0]
                    base_stats = notebook_stats(base_nb, forced_lang=base_hint)
                    left = base_stats["unknown_language_cells"]
                    base_remeasure = {
                        "status": "partial" if left else "measured",
                        "language": base_hint,
                        "unknown_language_cells": left,
                    }
                else:
                    # Tete polyglotte : aucune langue unique sous laquelle
                    # remesurer. L'absence de remesure se PUBLIE (#30625 R1).
                    base_remeasure = {
                        "status": "skipped",
                        "reason": "tete polyglotte",
                        "head_languages": langs,
                        "unknown_language_cells": unknown,
                    }
            else:
                # Base partiellement resolue : la densite publiee ne porte que
                # sur le sous-ensemble dont la langue est connue (#30625 R2).
                base_remeasure = {
                    "status": "partial",
                    "reason": "base partiellement resolue",
                    "measured_languages": sorted(base_stats["per_language"]),
                    "unknown_language_cells": unknown,
                }
        # L'APPORT : les cellules ajoutees par la PR, mesurees a part du
        # stock. Un carnet AJOUTE n'a pas de base : son apport est le
        # carnet lui-meme, et le message « carnet ajoute sous le seuil »
        # reste le plus juste.
        ajout = added_stats(base_nb, head_nb) if base_nb is not None else None
        v = verdict(base_stats, head_stats, base_remeasure, ajout)
        rows.append({
            "notebook": path,
            "added": base_nb is None,
            # Mesure de l'apport (cellules ajoutees) : publiee comme la
            # densite de la tete, elle aussi.
            "added_cells": ajout,
            "base": ({k: base_stats[k] for k in
                      ("code_lines", "comment_lines", "density")}
                     if base_stats else None),
            # Langue sous laquelle une base sans noyau a ete remesuree : le
            # JSON le dit, la sortie texte aussi (mesure declaree, pas cachee).
            "base_measured_with": base_hint,
            # Etat de la remesure, y compris son ABSENCE (#30625) : une tete
            # polyglotte ou une base partiellement resolue ne se lisent plus
            # comme « base sans code ».
            "base_remeasure": base_remeasure,
            "head": {k: head_stats[k] for k in
                     ("code_lines", "comment_lines", "density")},
            # Cellules Python mesurees par le repli : visible en JSON comme
            # en texte, la mesure approchee se DECLARE (review #26788 pt 2).
            "py_degraded": head_stats["py_degraded"],
            "readability": head_stats["readability"],
            **v,
        })
    return rows


# ---------------------------------------------------------------------------
# Self-test (pre-controle du garde : un detecteur qui ne tire pas est
# indiscernable d'un detecteur debranche).
# ---------------------------------------------------------------------------

PY_45_UNCOMMENTED = "\n".join(
    ["import math"] +
    [f"v{i} = math.sqrt({i}) + {i} * 2" for i in range(44)]) + "\n"

PY_20_PERCENT = "\n".join(
    ["# Cellule d'illustration du seuil"] +
    [line for i in range(20) for line in
     (f"x{i} = {i}", f"y{i} = x{i} + 1", f"# etape {i} : somme cumulee",
      f"z{i} = y{i} * 2")] +
    [f"w{i} = z{i} - 3" for i in range(20)]) + "\n"

CS_45_UNCOMMENTED = "\n".join(
    ["var acc = 0.0;"] +
    [f"var v{i} = Math.Sqrt({i}) + {i} * 2;" for i in range(44)]) + "\n"


def _nb(cells: list[tuple[str, str]], kernel: str = "python3") -> dict:
    return {
        "cells": [{"cell_type": "code", "execution_count": 1,
                   "metadata": {}, "outputs": [],
                   "source": src.splitlines(True)} for _, src in cells],
        "metadata": {"kernelspec": {"name": kernel,
                                    "display_name": kernel}},
        "nbformat": 4, "nbformat_minor": 5,
    }


def self_test() -> int:
    failures = []

    def check(name: str, ok: bool, detail: str = ""):
        print(f"  {'OK  ' if ok else 'ECHEC'} {name}"
              + (f"  ({detail})" if detail and not ok else ""))
        if not ok:
            failures.append(name)

    # --- Classification unitaire -------------------------------------
    classes = classify_python('s = "a # b"\nx = 1  # fin de ligne\n'
                              '# ligne entiere\n')
    check("python: # dans une chaine n'est pas un commentaire",
          classes[0] == CODE, str(classes))
    check("python: commentaire de fin de ligne compte",
          classes[1] == COMMENT, str(classes))
    check("python: ligne entiere commentaire",
          classes[2] == COMMENT, str(classes))

    classes = classify_python('"""\ndocstring ligne interieure\n"""\n')
    check("python: interieur de docstring ni code ni commentaire",
          classes[0] == CODE and classes[1] == STRING_CONT, str(classes))

    classes = classify_python("%matplotlib inline\n!pip install x\n"
                              '#r "NuGet: X, 1.0"\n#!csharp\nz = 1\n')
    check("python: magies et directives exclues",
          classes[0] == EXCLUDED and classes[1] == EXCLUDED
          and classes[2] == EXCLUDED and classes[3] == EXCLUDED, str(classes))

    classes = classify_csharp('var s = "# pas un commentaire";\n'
                              'var t = 1; // fin de ligne\n'
                              '// ligne entiere\n')
    check("csharp: # dans une chaine n'est pas un commentaire",
          classes[0] == CODE, str(classes))
    check("csharp: commentaire de fin de ligne compte",
          classes[1] == COMMENT, str(classes))
    check("csharp: ligne entiere commentaire",
          classes[2] == COMMENT, str(classes))

    classes = classify_csharp('var q = @"verbatim\ninterieur\n";\n'
                              'var z = q.Length;\n')
    check("csharp: interieur verbatim ni code ni commentaire",
          classes[0] == CODE and classes[1] == STRING_CONT
          and classes[2] == STRING_CONT and classes[3] == CODE, str(classes))

    classes = classify_csharp('/* bloc\nsuite */ var a = 1;\n#region X\n')
    check("csharp: interieur de bloc compte comme commentaire",
          classes[0] == COMMENT and classes[1] == COMMENT, str(classes))
    check("csharp: directive preprocesseur exclue",
          classes[2] == EXCLUDED, str(classes))

    # --- Densite et verdicts ------------------------------------------
    stats = notebook_stats(_nb([("py", PY_45_UNCOMMENTED)]))
    check("densite 0 % sur 45 lignes de code",
          stats["code_lines"] >= 40 and stats["density"] == 0,
          f"code={stats['code_lines']} dens={stats['density']}")
    v = verdict(None, stats)
    check("carnet AJOUTE sous le seuil -> RED",
          v["verdict"] == "RED", str(v))

    stats = notebook_stats(_nb([("cs", CS_45_UNCOMMENTED)],
                               kernel=".net-csharp"))
    check("csharp: densite 0 % sur 45 lignes",
          stats["code_lines"] >= 40 and stats["density"] == 0,
          f"code={stats['code_lines']} dens={stats['density']} "
          f"perlang={stats['per_language']}")

    # Base sans noyau (kernelspec vide) : ses cellules ne se resolvent pas
    # seules -- le hint de la tete les remesure, la dette reste heritee.
    kernelless = _nb([("py", PY_45_UNCOMMENTED)])
    kernelless["metadata"]["kernelspec"] = {"name": "", "display_name": ""}
    stats_k = notebook_stats(kernelless)
    check("base sans noyau : cellules non resolues",
          stats_k["code_lines"] == 0 and stats_k["unknown_language_cells"] > 0,
          str(stats_k))
    stats_k_hint = notebook_stats(kernelless, forced_lang="python")
    check("hint remesure la base sous la langue de la tete",
          stats_k_hint["code_lines"] >= 40 and stats_k_hint["density"] == 0,
          f"code={stats_k_hint['code_lines']} "
          f"dens={stats_k_hint['density']}")

    stats = notebook_stats(_nb([("py", PY_20_PERCENT)]))
    v = verdict(None, stats)
    check("controle negatif ~20 % -> OK",
          v["verdict"] == "OK" and stats["density"] >= 0.15,
          f"dens={stats['density']}")

    small = _nb([("py", "\n".join(f"x{i} = {i}" for i in range(30)) + "\n")])
    stats = notebook_stats(small)
    v = verdict(None, stats)
    check("moins de 40 lignes -> NOT_JUDGED",
          v["verdict"] == "NOT_JUDGED", str(v))

    base_stats = {"code_lines": 100, "comment_lines": 10, "density": 0.10}
    head_stats = {"code_lines": 100, "comment_lines": 2, "density": 0.02}
    v = verdict(base_stats, head_stats)
    check("modification qui passe sous le seuil -> RED",
          v["verdict"] == "RED", str(v))
    head_stats_ok = {"code_lines": 100, "comment_lines": 8, "density": 0.08}
    check("modification qui reste au-dessus -> OK",
          verdict(base_stats, head_stats_ok)["verdict"] == "OK")
    base_below = {"code_lines": 100, "comment_lines": 1, "density": 0.01}
    head_below = {"code_lines": 100, "comment_lines": 2, "density": 0.02}
    check("dette heritee sous le seuil -> ALREADY_BELOW (advisory)",
          verdict(base_below, head_below)["verdict"] == "ALREADY_BELOW")

    # --- Les cellules AJOUTEES sont jugees pour elles-memes -------------
    kv = {"kernelspec": {"name": "python3", "display_name": "python3"}}
    base_cells = [{"cell_type": "code", "execution_count": 1, "metadata": {},
                   "outputs": [], "id": "c0",
                   "source": PY_45_UNCOMMENTED.splitlines(True)}]
    sans_comment = {"cell_type": "code", "execution_count": 1, "metadata": {},
                    "outputs": [], "id": "c1",
                    "source": ("\n".join(f"w{i} = {i} * 3" for i in range(45))
                               + "\n").splitlines(True)}
    avec_comment = {"cell_type": "code", "execution_count": 1, "metadata": {},
                    "outputs": [], "id": "c2",
                    "source": ("\n".join([f"# etape {i} : produit" for i in range(45)]
                                         + [f"w{i} = {i} * 3" for i in range(45)])
                               + "\n").splitlines(True)}
    base_nb = {"cells": base_cells, "metadata": kv,
               "nbformat": 4, "nbformat_minor": 5}
    head_nb = {"cells": base_cells + [sans_comment], "metadata": kv,
               "nbformat": 4, "nbformat_minor": 5}
    apport = added_stats(base_nb, head_nb)
    check("apport mesure : la cellule ajoutee seule, pas le stock",
          apport is not None and apport["code_lines"] == 45
          and apport["density"] == 0, str(apport))
    v = verdict(notebook_stats(base_nb), notebook_stats(head_nb), None, apport)
    check("cellule ajoutee sans commentaire -> RED",
          v["verdict"] == "RED", str(v))
    head_ok = {"cells": base_cells + [avec_comment], "metadata": kv,
               "nbformat": 4, "nbformat_minor": 5}
    apport_ok = added_stats(base_nb, head_ok)
    v_ok = verdict(notebook_stats(base_nb), notebook_stats(head_ok), None,
                   apport_ok)
    check("cellule ajoutee commentee -> pas rouge sur l'apport",
          v_ok["verdict"] != "RED", str(v_ok))

    # Base sans code mesurable : le motif distingue « la PR l'introduit » d'une
    # remesure IMPOSSIBLE (tete polyglotte, #30625 R1).
    base_none = {"code_lines": 0, "comment_lines": 0, "density": None}
    check("base sans code, sans remesure -> motif d'apport",
          verdict(base_none, head_below)["reason"]
          == "code introduit sous le seuil (base sans code)",
          verdict(base_none, head_below)["reason"])
    v_poly = verdict(base_none, head_below,
                     {"status": "skipped", "reason": "tete polyglotte"})
    check("base sans code + tete polyglotte -> motif de remesure impossible",
          v_poly["verdict"] == "RED"
          and "remesure de la base impossible" in v_poly["reason"],
          str(v_poly))

    # --- Axe lisibilite -------------------------------------------------
    long_src = "x = 1  # " + "a" * 130 + "\n"
    stats = notebook_stats(_nb([("py", long_src)]))
    check("ligne > 120 caracteres comptee",
          stats["readability"]["long_lines"] == 1)
    block_src = "\n".join(["v = 1"] + [f"w{i} = {i}" for i in range(80)])
    stats = notebook_stats(_nb([("py", block_src)]))
    check("bloc > 60 lignes sans commentaire comptee",
          stats["readability"]["long_blocks"] >= 1,
          str(stats["readability"]))
    check("identifiant d'une lettre hors boucle compte",
          _one_letter_count("q = f(w)\nfor i in range(3):\n    pass\n",
                            "python") >= 1)
    check("indice de boucle exempt",
          _one_letter_count("for i in range(3):\n    acc = i\n",
                            "python") == 0)

    # Pas de f-string multi-lignes ici : PEP 701 (3.12+) seulement, le
    # runner CI est en 3.11 et la collection pytest y echoue (SyntaxError).
    # Le nom "verdict" designe deja une fonction de ce module : ne pas le masquer.
    selftest_msg = "PASS" if not failures else "%d ECHEC(S)" % len(failures)
    print("self-test: " + selftest_msg)
    return 1 if failures else 0


# ---------------------------------------------------------------------------
# CLI.
# ---------------------------------------------------------------------------

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        description="Ratchet: densite de commentaires du code des carnets "
                    "changes (base vs PR), #26782.")
    ap.add_argument("base", nargs="?",
                    help="Base git ref (CI: origin/<base branch>)")
    ap.add_argument("--all", action="store_true",
                    help="Sweep advisory du stock (table §I de #26782)")
    ap.add_argument("--readability", action="store_true",
                    help="Axe lisibilite seul (advisory, jamais gate)")
    ap.add_argument("--self-test", action="store_true",
                    help="Controles embarques positifs et negatifs")
    ap.add_argument("--json", action="store_true", dest="as_json")
    args = ap.parse_args(argv)

    if args.self_test:
        return self_test()

    if args.all:
        head = (git("rev-parse", "HEAD") or "?").strip()[:12]
        behind = (git("rev-list", "--count", "HEAD..origin/main")
                  or "?").strip()
        dirty = "dirty" if (git("status", "--porcelain", "--", "*.ipynb")
                            or "").strip() else "clean"
        provenance = ("tree HEAD " + head + " | " + behind
                      + " commit(s) behind origin/main | notebooks " + dirty)
        rows = []
        for path in all_notebooks():
            nb = read_notebook_at(None, path)
            if nb is None:
                continue
            s = notebook_stats(nb)
            if s["code_lines"] < MIN_CODE_LINES or s["density"] is None:
                continue
            if s["density"] < MIN_DENSITY:
                rows.append({"notebook": path,
                             "code_lines": s["code_lines"],
                             "comment_lines": s["comment_lines"],
                             "density": round(s["density"], 4),
                             "per_language": s["per_language"]})
        rows.sort(key=lambda r: r["density"])
        if args.as_json:
            print(json.dumps({"mode": "sweep", "provenance": provenance,
                              "below_threshold": len(rows),
                              "rows": rows}, indent=2, ensure_ascii=False))
        else:
            print("SWEEP §I [" + provenance + "] -- "
                  + str(len(rows)) + " carnets >= "
                  + str(MIN_CODE_LINES)
                  + " lignes de code sous "
                  + f"{MIN_DENSITY:.0%} (plan de remediation #26782)")
            for r in rows:
                print(f"  {r['density']:.1%}  "
                      f"{r['code_lines']:5d} lignes  {r['notebook']}")
        return 0

    if not args.base:
        ap.error("base ref required (or --all / --self-test)")

    base = resolve_base(args.base)
    paths = diff_notebooks(base)
    rows = compare(base, None, paths)
    if args.readability:
        findings = [(r["notebook"], r["readability"]) for r in rows
                    if any(r["readability"].values())]
        if args.as_json:
            print(json.dumps({"base_ref": args.base, "merge_base": base,
                              "changed": len(paths),
                              "advisory": "readability",
                              "rows": rows}, indent=2, ensure_ascii=False))
        else:
            print("ADVISORY lisibilite (jamais gate) -- base "
                  + str(args.base) + " -> " + base[:12] + " | "
                  + str(len(paths)) + " carnets changes")
            for path, rd in findings:
                print(f"  {path}  long_lines={rd['long_lines']} "
                      f"long_blocks={rd['long_blocks']} "
                      f"one_letter={rd['one_letter_identifiers']}")
            if not findings:
                print("  aucun finding lisibilite")
        return 0

    bad = [r for r in rows if r["verdict"] == "RED"]
    advisory = [r for r in rows if r["verdict"] == "ALREADY_BELOW"]
    if args.as_json:
        print(json.dumps({"base_ref": args.base, "merge_base": base,
                          "changed": len(paths), "red": len(bad),
                          "already_below": len(advisory),
                          "rows": rows}, indent=2, ensure_ascii=False))
    else:
        print("base " + str(args.base) + " -> merge-base " + base[:12]
              + " | " + str(len(paths)) + " carnets changes | "
              + str(len(bad)) + " rouge(s)")
        for r in rows:
            dens = (f"{r['head']['density']:.1%}"
                    if r["head"]["density"] is not None else "n/a")
            line = (f"  {r['verdict']:<13} {dens:>6} "
                    f"{r['head']['code_lines']:5d} lignes  {r['notebook']}")
            if r.get("py_degraded"):
                line += (f"  -- {r['py_degraded']} cellule(s) Python au repli "
                         "(tokenize en echec, mesure approchee)")
            if r.get("base_measured_with"):
                line += ("  -- base sans noyau : mesuree sous la langue de la "
                         "tete (" + r["base_measured_with"] + ")")
            remeasure = r.get("base_remeasure") or {}
            if remeasure.get("status") == "partial":
                line += ("  -- mesure de base PARTIELLE ("
                         + str(remeasure.get("reason") or "partielle") + " ; "
                         + str(remeasure.get("unknown_language_cells", "?"))
                         + " cellule(s) sans langue)")
            apport = r.get("added_cells")
            if apport:
                dens_apport = (f"{apport['density']:.1%}"
                               if apport["density"] is not None else "n/a")
                line += (f"  -- cellules ajoutees : {apport['code_lines']} "
                         f"lignes, {dens_apport}")
            if r.get("reason"):
                line += "  -- " + r["reason"]
            print(line)
        if bad:
            print("\nUn commentaire de remplissage ne suffit pas : le "
                  "reviewer verifie qu'un commentaire dit POURQUOI ou CE "
                  "QUE REPRESENTE une variable (spec #26782).")
        if advisory:
            print("\nADVISORY (dette heritee, plan §I, jamais gate) : "
                  + ", ".join(r["notebook"] for r in advisory))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
