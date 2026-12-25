#!/usr/bin/env python3
"""Le mode STRICT du canon de nommage (#31801) — couche de décision PURE.

Voisin de `inventory_names_classify.py` : ce module ne lit rien, ne parle à
personne, ne rend aucun code de sortie. Il reçoit les DONNÉES DÉJÀ LUES (le
chemin d'un carnet, sa classe d'inventaire, le texte du registre d'exemptions)
et rend l'ÉCART AU CANON STRICT.

TROIS EXIGENCES, TROIS ÉCARTS
------------------------------
Le canon strict exige d'un carnet :

  1. un PRÉFIXE de série alphabétique (`PyDS-01-…`, pas `2.1-…`) ;
  2. un NUMÉRO PADDÉ — deux chiffres au moins, trois dès que le plus grand
     numéro de la série atteint 100 ;
  3. un SUFFIXE de noyau (`-Python` / `-CSharp` / `-Lean` / `-Lean-Python` /
     `-Rust`) à la CASSE canonique, toujours en dernier — seul un suffixe de
     langue `_<langue>` (jumeau traduit, `-Python_en`) peut le suivre.

Chaque exigence est jugée par l'organe natif qui la possède déjà : le mode
strict ne réinvente aucune grammaire, il COMPOSE les jugements existants.

  * préfixe et numéro → `naming_canon.parse_name`, le MÊME parseur que le
    garde de zéro-pad `check_series_zero_pad.py` (`len(number) == 1` y est
    le défaut) ;
  * suffixe et casse  → `check_kernel_suffix_canon.raw_kernel_suffix` et
    `KERNEL_CANONICAL`, le MÊME juge que le garde de casse (un carnet sans
    suffixe y est l'état `no_kernel_suffix`, un `-Csharp` y est hors canon) ;
  * largeur de padding → la règle générale de #31801 (2 chiffres ; 3 quand
    la numérotation atteint 100), appliquée au plus grand NUMÉRO de la série
    tel que MESURÉ sur le corpus. Le nombre de carnets n'entre pas en compte :
    jumeaux de noyau, traductions et annexes font dépasser 100 carnets à une
    série dont les numéros restent à deux chiffres.

Ce que le mode strict n'ajoute pas : il ne décide ni du renommage (l'outil
`rename_notebooks.py` propose), ni du merge (le coordinateur merge), ni du
contenu d'un carnet. Il COMPTE et PUBLIE, par série.

EXEMPTIONS — JAMAIS UN SKIP SILENCIEUX
---------------------------------------
Un carnet que le canon strict ne juge pas doit le dire, et dire pourquoi.
Deux sources d'exemption, jamais une troisième :

  * le registre `naming_canon_exceptions.json` — familles DÉCLARÉES et
    MOTIVÉES (outillage, noms imposés par une plateforme). Une exemption
    porte son glob ET sa note ; la note est publiée avec le chemin ;
  * la classe `exception` de l'inventaire lui-même (plateforme, témoin du
    notebook-runner, vendored, externe) — ces carnets sont hors corpus
    pédagogique PAR RÈGLE EXPLICITE, et le motif est celui de l'organe.

Un carnet exempté est COMPTÉ (`exempted`) et listé, jamais absorbé dans un
« conforme ». Un registre cassé (entrée sans `path_glob` ou sans `note`)
fait ÉCHOUER l'organe : une exemption non motivée ne peut pas passer.

CE QUE LE MODE STRICT NE MESURE PAS
-----------------------------------
Le contenu d'un carnet, la collision d'index (garde dédié
`check_duplicate_notebook_index.py`), la cohérence suffixe <-> noyau réel
(garde de casse) et le nom proposable. Un écart « prefixe » ne dit pas que
le nom est laid : il dit que le nom n'est pas dans le canon strict.
"""
from __future__ import annotations

import fnmatch
import json
import os

from scripts.notebook_tools.nommage.naming_canon import parse_name
from scripts.notebook_tools.check_kernel_suffix_canon import (
    KERNEL_CANONICAL,
    raw_kernel_suffix,
)

# Les quatre écarts, dans l'ordre où la sortie les publie.
GAP_PREFIX = "prefix"
GAP_PADDING = "padding"
GAP_SUFFIX = "suffix"
GAP_SUFFIX_CASE = "suffix_case"
GAPS = (GAP_PREFIX, GAP_PADDING, GAP_SUFFIX, GAP_SUFFIX_CASE)

# Largeur de padding exigée (#31801) : deux chiffres par défaut, trois dès
# qu'un numéro de la série atteint 100.
WIDTH_DEFAULT = 2
WIDTH_WIDE = 3
WIDE_THRESHOLD = 100

# Langues qu'un suffixe `_<langue>` peut declarer APRES le noyau : le pivot et
# les cibles de traduction. Source unique : `check_perimeter.ALL_LANGS`
# (#10109) — la recopie est refusee par `test_no_universe_literal_in_scripts`.
from scripts.translation.check_perimeter import ALL_LANGS as TRANSLATION_LANGS

# Cle du regroupement par PREFIXE de serie pour les carnets qui n'en portent
# pas : ils ne sont pas dans une serie, ils ne sont pas non plus absents du
# decompte (un registre muet serait un trou dans la mesure).
PREFIXE_ABSENT = "(sans prefixe)"

# Classe d'inventaire qui sortent du corpus pédagogique PAR RÈGLE EXPLICITE
# (cf `inventory_names_classify.CLASSIF_EXCEPTION`). Reprise telle quelle :
# le motif d'exemption reste celui de l'organe qui l'a posé.
CLASSIF_EXCEPTION = "exception"


class StrictRegistryError(ValueError):
    """Registre d'exemptions illisible ou non motivé — l'organe doit échouer."""


def load_exceptions(text: str | None) -> list[dict]:
    """Exemptions déclarées et motivées, lues dans un TEXTE JSON.

    Le texte vient de l'organe (le registre est lu DANS la révision mesurée,
    comme les carnets : une mesure reste une fonction de la révision seule).
    `None` ou un registre vide → AUCUNE exemption : c'est le mode fail-closed
    (plus d'écarts signalés, jamais moins).

    Une entrée sans `path_glob` ou sans `note` est refusée : une exemption
    non motivée ne peut pas passer en silence.
    """
    if not text or not text.strip():
        return []
    try:
        data = json.loads(text)
    except ValueError as e:
        raise StrictRegistryError("registre d'exemptions illisible : %s" % e)
    if not isinstance(data, dict):
        raise StrictRegistryError("registre d'exemptions : racine attendue JSON object")
    exceptions = data.get("exceptions", [])
    if not isinstance(exceptions, list):
        raise StrictRegistryError("registre d'exemptions : « exceptions » doit etre une liste")
    for exc in exceptions:
        if not isinstance(exc, dict):
            raise StrictRegistryError("exemption non objet : %r" % (exc,))
        if not exc.get("path_glob") or not exc.get("note"):
            raise StrictRegistryError(
                "exemption sans path_glob/note : %r" % (exc,))
    return exceptions


def find_exception(path: str, exceptions: list[dict]) -> dict | None:
    """L'exemption du registre qui couvre `path`, ou None.

    `fnmatchcase` (et non `fnmatch`) : la comparaison doit être identique
    sur Windows et sur Linux — sinon la mesure published differs selon la
    machine, ce qui la rend irreproductible.

    Un glob se lit sur le chemin RELATIF au dépôt, `/` séparateurs ; `*`
    traverse les `/` (comme dans `kernel_suffix_canon.json`).
    """
    for exc in exceptions:
        glob = exc.get("path_glob") or ""
        if fnmatch.fnmatchcase(path, glob):
            return exc
    return None


def series_key(path: str) -> str:
    """Le répertoire de la série : l'unité sur laquelle un renommage se planifie."""
    if "/" not in path:
        return ""
    return path.rsplit("/", 1)[0]


def strict_gaps(filename: str, width: int = WIDTH_DEFAULT) -> list[str]:
    """Les écarts au canon strict d'UN nom de carnet. Liste vide = conforme.

    `filename` est le NOM DU FICHIER (avec ou sans `.ipynb`). `width` est la
    largeur de padding exigée pour SA série.
    """
    parsed = parse_name(filename)
    gaps: list[str] = []
    if parsed.series is None:
        # Pas de préfixe de série : le numéro de série n'existe pas, donc le
        # padding ne s'applique pas (il est subsumé par l'écart de préfixe).
        gaps.append(GAP_PREFIX)
    elif parsed.number is not None and len(parsed.number) < width:
        gaps.append(GAP_PADDING)
    stem = parsed.stem
    base, sep, lang = stem.rpartition("_")
    if sep and lang in TRANSLATION_LANGS:
        stem = base
    raw = raw_kernel_suffix(stem)
    if raw is None:
        gaps.append(GAP_SUFFIX)
    else:
        # Suffixe présent : sa CASSE et sa famille sont jugées par le table
        # canonique du garde de casse (`KERNEL_CANONICAL`).
        bare = raw.lstrip("-_")
        canon = KERNEL_CANONICAL.get(bare.lower())
        if canon is None or bare != canon:
            gaps.append(GAP_SUFFIX_CASE)
    return gaps


def series_widths(paths: list[str]) -> dict[str, int]:
    """Largeur de padding exigée par préfixe de série, MESURÉE sur le corpus.

    Deux chiffres par défaut ; trois dès que le plus grand numéro de la série
    atteint `WIDE_THRESHOLD`. Un carnet sans numéro ne pèse pas. La mesure est
    faite sur les chemins déjà lus (une fonction pure du corpus), jamais sur
    l'arbre local.
    """
    highest: dict[str, int] = {}
    for path in paths:
        parsed = parse_name(os.path.basename(path))
        if parsed.series is None or parsed.number is None:
            continue
        highest[parsed.series] = max(highest.get(parsed.series, 0),
                                     int(parsed.number))
    return {serie: (WIDTH_WIDE if number >= WIDE_THRESHOLD else WIDTH_DEFAULT)
            for serie, number in highest.items()}


def strict_summary(entries: list[dict], exceptions: list[dict] | None = None) -> dict:
    """Résumé strict d'un inventaire.

    `entries` : les entrées de l'inventaire (chacune porte au moins `path` et
    `classification`). `exceptions` : les exemptions du registre.

    Sortie (clés stables, listes triées par chemin) :

      `total`            — carnets scannés (le dénominateur de l'inventaire) ;
      `judged`           — carnets effectivement jugés (total - exemptés) ;
      `conforme`         — jugés sans écart ;
      `off_canon`        — jugés avec au moins un écart ;
      `by_gap`           — décompte par écart (un carnet peut en porter
                           plusieurs : le total des écarts dépasse le nombre
                           de carnets non conformes) ;
      `by_series`        — le même décompte par répertoire de série (l'unité
                           sur laquelle un renommage se planifie) ;
      `by_prefix`        — le même décompte par préfixe de série (la série au
                           sens du renommage : `GameTheory`, `PyDS`, …), les
                           carnets sans préfixe sous `(sans prefixe)` ;
      `exempted`         — les carnets NON jugés, avec le motif de leur
                           exemption (jamais un skip silencieux) ;
      `off_canon_entries`— les carnets non conformes et LEURS écarts.
    """
    exceptions = list(exceptions or [])
    widths = series_widths([e.get("path") or "" for e in entries])
    out: dict = {
        "total": len(entries),
        "judged": 0,
        "conforme": 0,
        "off_canon": 0,
        "by_gap": {g: 0 for g in GAPS},
        "by_series": {},
        "by_prefix": {},
        "exempted": [],
        "off_canon_entries": [],
    }
    for entry in sorted(entries, key=lambda e: e.get("path") or ""):
        path = entry.get("path") or ""
        name = os.path.basename(path)
        exempt = _exemption_of(path, entry, exceptions)
        if exempt is not None:
            out["exempted"].append({"path": path,
                                    "note": exempt["note"],
                                    "source": exempt["source"]})
            continue
        out["judged"] += 1
        parsed = parse_name(name)
        width = widths.get(parsed.series, WIDTH_DEFAULT) if parsed.series else WIDTH_DEFAULT
        gaps = strict_gaps(name, width)
        serie = out["by_series"].setdefault(
            series_key(path),
            {"total": 0, "off_canon": 0, "by_gap": {g: 0 for g in GAPS}})
        prefixe = out["by_prefix"].setdefault(
            parsed.series or PREFIXE_ABSENT,
            {"total": 0, "off_canon": 0, "by_gap": {g: 0 for g in GAPS}})
        serie["total"] += 1
        prefixe["total"] += 1
        if not gaps:
            out["conforme"] += 1
            continue
        out["off_canon"] += 1
        serie["off_canon"] += 1
        prefixe["off_canon"] += 1
        for gap in gaps:
            out["by_gap"][gap] += 1
            serie["by_gap"][gap] += 1
            prefixe["by_gap"][gap] += 1
        out["off_canon_entries"].append({"path": path, "gaps": gaps})
    return out


def _exemption_of(path: str, entry: dict, exceptions: list[dict]) -> dict | None:
    """L'exemption qui couvre ce carnet, ou None. Motif ET source toujours."""
    found = find_exception(path, exceptions)
    if found is not None:
        return {"note": found.get("note") or "", "source": "registre"}
    if entry.get("classification") == CLASSIF_EXCEPTION:
        return {"note": entry.get("reason") or "exception declaree",
                "source": "inventaire"}
    return None
