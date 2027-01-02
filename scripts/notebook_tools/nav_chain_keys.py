#!/usr/bin/env python3
"""Primitives de cle et d'ancre -- socle partage du fixer nav-chain.

Ce module ne fait qu'une chose : repondre, a partir d'un carnet, aux
questions de **cle** (quelle notion ? quel ordinal ? quelle ancre de
navigation ?) et aux conditions de **lecture** qui commandent l'ecriture
d'un lien (le carnet est-il re-serialisable a l'octet pres ? porte-t-il
deja un cran d'aval ? est-ce un artefact genere ?).

Il ne propose aucun lien, ne simule aucune arete et n'ecrit aucun fichier.

Scission de `reparation/fix_nav_chain_orphans.py` (#29348) : le module d'entree
depassait le plafond des 800 lignes fixe pour un script neuf
(`scripts/ci/script_size_ceilings.d/`, `new_script_max_lines`). Le point
d'entree du fixer reste `reparation/fix_nav_chain_orphans.py`, ou la regle du donneur
(jumeau / reciproque / chaine) est decrite ; `nav_chain_plan.py` l'implemente.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_notebook_navlinks import LINK_PATTERN  # noqa: E402

# Suffixes de noyau : un carnet porte au plus UN suffixe de noyau en fin de
# nom. La cle de notion est le nom SANS ce suffixe -- et un nom qui n'en porte
# pas est sa propre cle (mesure du 2026-11-29 : `Search-01-StateSpace-Python.ipynb`
# et `Search-01-StateSpace-CSharp.ipynb` sont la meme notion).
LANG_SUFFIXES = ("Python", "CSharp", "Rust", "Lean", "Julia", "VBnet", "FSharp")

# Ordinal de serie : le premier nombre du nom. `GameTheory-15c-...` -> 15.
_ORDINAL_RE = re.compile(r"(\d+)")

# La ligne de navigation porte le marqueur **en debut de ligne** :
# `**Navigation** :`, `> **Navigation** :`, `- **Navigation** : ...`. Mesure du
# 2026-11-29 sur 2287 carnets : 1549 portent cette forme, 29 n'ont pas
# d'ancre exploitable. Le repli « premiere ligne porteuse d'un lien » est
# RETIRE : il selectionnait parfois une phrase de prose (orpheline
# Actuariat-03), ou le lien ecrit serait un corps de texte, pas une navigation.
# Un **titre** (`## Navigation`) n'est pas une ancre non plus : y ajouter un
# lien transformerait le titre en lien, et la section qui suit porte des
# noms en code, pas des liens.
NAV_LINE_RE = re.compile(
    r"^\s{0,4}(?:>\s*)*(?:[-*+]\s+)?(?:\*\*|__)?\s*navigation\b"
    r"\s*(?:\*\*|__)?\s*(?:[:：.]|\s|$)",
    re.IGNORECASE,
)

# Un lien de chaine vers l'AVAL : le libelle annonce un pas en avant.
# `Version C#` et `English →` ne sont PAS des liens de chaine : ils
# portent la VARIANTE, pas l'etape suivante.
FORWARD_LINK_RE = re.compile(r"(>>|suivant|next)", re.IGNORECASE)

# Un carnet GENERE n'a pas de place dans un fil pedagogique : il n'est pas un
# cran de chaine. Mesure du 2026-11-29 : `SL-12c-...-output-Python`,
# `SL-13-...-output-Python`, `Notebook-Generated`, `Notebook-Template`,
# `Workbook-Template`, `Workbook-Template-Python`. Le motif est volontairement
# etroit : `Texte-03-Structured_Outputs-Python` (carnet de cours) n'est PAS un artefact.
ARTIFACT_RE = re.compile(
    r"(?i)(?:^|[-_])output(?:$|[-_])"
    r"|(?:^|[-_])(?:notebook|workbook)[-_](?:template|generated)(?:$|[-_])"
)

# Noyaux -> libelle de variante. Le libelle annonce le RUNTIME de la cible,
# pas son suffixe de nom : mesure du 2026-11-29, `Search-01-StateSpace-Python.ipynb`
# (kernel `python3`) et `Search-01-StateSpace-CSharp.ipynb` (kernel
# `.net-csharp`) designent la meme notion, deux runtimes.
_LANG_BY_KERNEL = (
    (("csharp", "c#", ".net"), "C#"),
    (("rust",), "Rust"),
    (("julia",), "Julia"),
    (("lean",), "Lean"),
    (("python",), "Python"),
)


def notion_key(stem: str) -> str:
    """Cle de notion : nom du carnet sans son suffixe de noyau final.

    Deux familles de suffixe portent la MEME notion : le suffixe de **noyau**
    (`-CSharp`, `-Python`, ...) et le suffixe de **langue** (`_en`). Le
    suffixe `_en` designe une traduction, pas un noyau : c'est pourquoi le
    libelle du lien est `English →` et non `Version Python`.
    """
    if stem.endswith("_en"):
        return stem[:-3]
    parts = stem.split("-")
    if len(parts) > 1 and parts[-1] in LANG_SUFFIXES:
        return "-".join(parts[:-1])
    return stem


def ordinal_of(stem: str):
    """Ordinal de serie lu dans le nom. None si le nom n'en porte aucun.

    L'ordinal est le premier groupe de chiffres du nom : `GameTheory-15c` ->
    15, `SL-12b` -> 12, `Notebook-Template` -> None.
    """
    m = _ORDINAL_RE.search(stem)
    return int(m.group(1)) if m else None


# L'ordinal porte parfois une LETTRE d'accretion : `SL-01b` est l'accretion
# de `SL-01`. La lettre ne fait pas partie du NOM de la notion :
# `SL-01-LogicalLearning` (Python) et `SL-01b-LogicalLearning-Lean` (Lean)
# sont la meme notion dans deux runtimes -- le second se declare lui-meme
# « jumeau natif » du premier (cellule 0, lue le 2026-11-29). Sans cette
# distinction, la cle de notion ne voit pas le jumeau et le lien ecrit
# ment sur la direction.
_ORDINAL_TOKEN_RE = re.compile(r"(?<![0-9A-Za-z])(\d+)([a-z]?)(?![0-9A-Za-z])")


def topic_key(stem: str) -> str:
    """Cle de SUJET : le nom sans son ordinal (et sa lettre) ni son noyau.

    `SL-01-LogicalLearning` et `SL-01b-LogicalLearning-Lean` donnent la meme
    cle (`sl logicallearning`) : c'est ce qui permet de reconnaitre le
    jumeau que `notion_key` ne voit pas.
    """
    base = _ORDINAL_TOKEN_RE.sub(" ", notion_key(stem), count=1)
    return re.sub(r"[\s\-_]+", " ", base).strip().lower()


def language_of_path(path: Path) -> str:
    """Runtime annonce par le carnet sur disque. '' si le carnet est illisible."""
    try:
        nb = json.loads(path.read_bytes().decode("utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError):
        return ""
    return language_of(nb)


def is_variant_of(a: Path, b: Path) -> bool:
    """`a` et `b` sont-ils la meme notion dans deux runtimes ?

    Trois conditions, toutes necessaires :

    - le **sujet** est identique (`topic_key`) ;
    - l'**ordinal** est identique, lettre d'accretion ignoree (`01` et `01b`
      designent le meme rang de serie) ;
    - le **runtime** differe : sans cela, ce serait le meme carnet.
    """
    oa, ob = ordinal_of(a.stem), ordinal_of(b.stem)
    if oa is None or ob is None or oa != ob:
        return False
    if topic_key(a.stem) != topic_key(b.stem):
        return False
    return language_of_path(a) != language_of_path(b)


def has_letter_accretion(stem: str) -> bool:
    """Le token d'ordinal porte-t-il une lettre d'accretion (`SL-01b`) ?"""
    m = _ORDINAL_TOKEN_RE.search(notion_key(stem))
    return bool(m and m.group(2))


def ordinal_key(stem: str):
    """Cle d'ordre de serie : (ordinal, nom). Un carnet sans ordinal passe apres."""
    o = ordinal_of(stem)
    return (10 ** 6 if o is None else o, stem)


def language_of(nb: dict) -> str:
    """Runtime annonce par le carnet (metadonnees de noyau). '' si inconnu."""
    meta = nb.get("metadata", {}) or {}
    probe = (
        f"{meta.get('kernelspec', {}).get('name', '')} "
        f"{(meta.get('language_info', {}) or {}).get('name', '')}"
    ).lower()
    for needles, label in _LANG_BY_KERNEL:
        if any(n in probe for n in needles):
            return label
    return ""


def cell_text(cell: dict) -> str:
    """Texte d'une cellule (la source est une liste de chaines ou une chaine)."""
    src = cell.get("source", [])
    return src if isinstance(src, str) else "".join(src)


def _split_source(text: str) -> list:
    """Redecoupe un texte en liste de chaines, forme `nbformat` (une par ligne)."""
    return text.splitlines(keepends=True)


def find_nav_anchor(nb: dict):
    """Cellule + ligne ou un lien de navigation peut etre insere.

    Renvoie `(index_cellule, index_ligne)` ou `None`.

    La convention du depot (mesure du 2026-11-29 sur 2287 carnets) est une
    ligne dont le marqueur `**Navigation**` OUVRE la ligne, ses liens etant
    separes par ` | `. 1549 carnets portent cette forme ; les autres n'ont pas
    d'ancre exploitable et sont donc **refuses** : c'est la sortie honnete, la
    ou l'ancien repli « premiere ligne porteuse d'un lien » selectionnait une
    phrase de prose (l'orpheline Actuariat-03) et y ajoutait un lien.

    Une rangee de tableau (`| ... |`) n'est jamais une ancre : inserer un
    lien dans une rangee de tableau n'est pas mecanique. Un **titre**
    (`## Navigation`) non plus : la section qui suit porte des noms en code,
    pas des liens -- y ecrire un lien creerait un lien isole. Une ligne de
    navigation **sans lien** n'est pas une ancre non plus.
    """
    for i, cell in enumerate(nb.get("cells", [])):
        if cell.get("cell_type") != "markdown":
            continue
        lines = cell_text(cell).splitlines()
        for j, line in enumerate(lines):
            if line.lstrip().startswith("|"):
                continue
            if not NAV_LINE_RE.match(line):
                continue
            if not LINK_PATTERN.search(line):
                continue
            return i, j
    return None


def _canonical(raw: bytes, nb: dict) -> bool:
    """Le carnet se re-serialise-t-il a l'octet pres ? (garde anti-churn)"""
    try:
        rebuilt = json.dumps(nb, ensure_ascii=False, indent=1) + _trailing_newline(raw)
    except (TypeError, ValueError):
        return False
    return rebuilt == raw.decode("utf-8")


def _trailing_newline(raw: bytes) -> str:
    if raw.endswith(b"\r\n"):
        return "\r\n"
    if raw.endswith(b"\n"):
        return "\n"
    return ""


def writable_reason(path: Path) -> str:
    """Motif de refus d'ecriture chez ce donneur. '' si le carnet est writable.

    Un donneur est writable s'il est **canonique** (la re-serialisation redonne
    le fichier octet pour octet) et s'il porte une **cellule de navigation**
    exploitable. Le refus est motive, jamais muet.
    """
    try:
        raw = path.read_bytes()
        nb = json.loads(raw.decode("utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError) as exc:
        return f"donneur illisible: {exc}"
    if not _canonical(raw, nb):
        return "donneur non canonique (re-serialisation non identique)"
    if find_nav_anchor(nb) is None:
        return "donneur sans cellule de navigation exploitable"
    return ""


def nav_line_of(nb: dict) -> str:
    """La ligne d'ancre d'un carnet. '' si le carnet n'a pas d'ancre."""
    anchor = find_nav_anchor(nb)
    if anchor is None:
        return ""
    lines = cell_text(nb["cells"][anchor[0]]).splitlines()
    if anchor[1] >= len(lines):
        return ""
    return lines[anchor[1]]


def has_forward_link(path: Path) -> bool:
    """Le carnet porte-t-il deja un lien de chaine vers l'aval ?

    Un carnet qui porte deja `Suivant >>` a un cran d'aval : lui en ajouter un
    second rendrait la chaine ambigue. Mesure du 2026-11-29 : 5 donneurs du
    plan `chaine` etaient dans ce cas (`GameTheory-18-Capstone-Metajeux`,
    `Semantic-fleet-MultiConnector-Routing`, `QC-Py-28-Market-Regime-Detection-Python`,
    `QC-Py-27c-PaperTrading-IBKR-Python`).
    """
    try:
        nb = json.loads(path.read_bytes().decode("utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError):
        return False
    line = nav_line_of(nb)
    for m in LINK_PATTERN.finditer(line):
        if FORWARD_LINK_RE.search(m.group(1) or ""):
            return True
    return False


def is_artifact(path: Path) -> bool:
    """Le carnet est-il un artefact genere (gabarit, sortie) et non un cran ?

    Un gabarit ou une sortie `-output` n'a pas de place dans un fil
    pedagogique : le lier comme une etape de chaine-learn serait faux.
    """
    return bool(ARTIFACT_RE.search(path.stem))
