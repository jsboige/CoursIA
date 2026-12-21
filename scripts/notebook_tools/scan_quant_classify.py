"""Detecteur quant-4-classes — triage des valeurs quantitatives ecrites en dur
dans les cellules markdown des notebooks.

Suite directe de l'EPIC #9434 (mandat « quantitatif tenu par le CI, pas par la
prose ») et de l'outillage Phase 1 #9768 (detecteurs D1+D3+D4+D5 trans-historique
et D5 v3 intra-revision, PRs #9791 + #9793 MERGED). Reutilise
`_extract_prose_numbers` et `_parse_fr_number` de `scan_d5_prose_outputs_alignment`.

## Les 4 classes (cf. issue #9434)

| Classe | Dérive? | Heuristique |
|---|---|---|
| **STRUCTUREL** | Non | Pas d'unite temporelle, pas de pattern `X.Y.Z` version, valeur theorique ou issue d'une formule |
| **MACHINE-DEP** | Oui (chaque re-exec, chaque machine) | Unite `ms`/`s`/`min`/`sec`/`us`/`ns` ou contexte `benchmark`/`perf`/`timing`/`runtime`/`execution` |
| **ENV-DEP** | Oui (chaque bump de version) | Pattern `X.Y.Z` (3 digits separes par `.`) avec contexte `version`/`numpy`/`python`/`pandas`/`library`/`package` |
| **STOCHASTIQUE-NON-SEEDEE** | Oui (chaque run) | Contexte `fitness`/`reward`/`accuracy`/`score`/`mean` sans mention `seed=` ni `random_state=` |

## Pourquoi ce triage plutot qu'une regle dogmatique

Toutes les valeurs quantitatives ne sont pas equivalentes. Une regle qui
interdirait TOUTES les valeurs en prose ferait perdre de la richesse
pedagogique (le speedup `2.78e24x` du App-11-Picross-Python est structurellement
stable ; le retirer = regression pedagogique). Une regle qui ne ferait rien
laisse la derive se reconstituer apres chaque correction (vague #8052 du
2026-08-04 : 4 PRs pour 4 notebooks, meme symptome). Le triage 4-classes
**applique la regle asymetriquement** : structurel = a garder ;
machine-dep / env-dep / stochastique = a deriver ou retirer.

## Cas ambigus

- `Durée estimée : 45 minutes` (effort etudiant, pacing pedagogique) = **TN structurel/pédagogique**, **hors scope drainage** (arbitrage 2026-08-06 ai-01, cf #9434 thread). Le classifier le classe STRUCTUREL grace au contexte `Durée estimée`.
- Posterieurs bayesiens en minutes (Infer-2 moyennes/variances de trajets) = donnees deterministes, **TN**, classes STRUCTUREL grace au contexte `posterior`/`moyenne`/`variance` — et depuis v8 par le **guard min-domaine** (fenetre elargie 120 + kws domaine `cluster`/`départ`/`fenêtre`), qui tient cette promesse la ou la fenetre 40 de la regle 1 echouait (mesure Infer-2 : 30/30 MACHINE-DEP = FP avant v8, 0 reel).

CLI `--check` avec exit codes 0/1/2 distincts (succes / finding / usage).

## Sortie

JSON structuré par notebook avec `quant_classes` (liste de findings par classe)
+ compteurs par classe. Permet le **recensement chiffre par famille** demande
par #9434 critere d'acceptation #1.

Cf. issue #9434 pour le scope exact et la veine drainage per-notebook CLOSE.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable

# Reutilisation du detecteur v3 (PR #9793 MERGED) pour l'extraction de nombres.
from scan_d5_prose_outputs_alignment import (
    _extract_prose_numbers,
    _parse_fr_number,
    iter_notebooks,
    DEFAULT_INCLUDE_GLOBS,
    DEFAULT_EXCLUDE_DIRS,
)

# Couche pure de classification des valeurs quantitatives (tranche T7 de #26364).
# Les noms sont reexportes ici : l'espace de noms observable de l'organe ne
# change pas (les tests et appelants importent depuis scan_quant_classify).
from quant_value_classify import (
    _TIME_UNITS,
    TIME_UNIT_RE,
    MIN_UNIT_RE,
    SEMVER_RE,
    MACHINE_DEP_KEYWORDS,
    _MACHINE_DEP_PATTERN,
    ENV_DEP_KEYWORDS,
    STOCH_KEYWORDS,
    STRUCT_KEYWORDS,
    MODELED_MINUTE_EXTRA_KEYWORDS,
    STRUCTURAL_LOCATIONS,
    STRUCTURAL_LOCATIONS_V4,
    DATA_LIST_MARKERS,
    SEED_KEYWORDS,
    GLOBAL_SEED_CALL_RE,
    QUANT_CLASSES,
    _extract_context,
    _is_modeled_minute,
    _classify_quant_value,
    render_text_report,
)


# --------------------------------------------------------------------------- #
#  Dataclasses
# --------------------------------------------------------------------------- #


# --------------------------------------------------------------------------- #
#  #13534 : un numero de section cite dans un lien n'est pas une mesure
# --------------------------------------------------------------------------- #

# Un renvoi inter-notebooks -- [2.6 clustering & acp](2.6-clustering-kmeans-pca.ipynb)
# -- porte un numero de SECTION, pas une grandeur susceptible de deriver d'une machine
# a l'autre : precisement ce que les classes drainables (MACHINE-DEP / ENV-DEP /
# STOCHASTIQUE-NON-SEEDEE) existent pour capturer. La classe (c) section-number du
# cablage v4 reconnait deja ces numeros HORS lien ; elle n'atteint pas l'interieur de
# la syntaxe [..](..), ou le meme numero apparait DEUX fois (label et cible).
#
# Mesure ai-01 2026-08-29 sur le corpus reel d'origin/main (49 notebooks) :
#   aucun filtre .......................... 210  -> franchit `< 209`, CI rouge
#   liens markdown seuls .................. 183  -> vert, marge 26
# Sur les 4 findings du notebook ajoute par #13006 qui ont fait franchir le cliquet,
# 2 sont des numeros de section dans des liens ; ce masque les retire.
#
# Deux regles voisines ont ete MESUREES puis ECARTEES, et ne doivent pas etre
# rajoutees sans nouvelle mesure :
#   - masquer les blocs ``` fermes : 183 aussi, exactement +0 finding.
#   - masquer les spans de code inline : descend a 157, mais masque de VRAIES mesures
#     que le scanner existe pour trouver -- p.ex. la divergence numpy/torch de
#     DL-03-Regularisation-Python, "fraction de zeros : 0.4014 (numpy) et 0.4007 (torch)", ou
#     les backticks sont de la TYPOGRAPHIE, pas du code.
#
# On masque AVANT la classification, sans toucher a la classification elle-meme.
_MD_LINK_RE = re.compile(r"\[[^\]\n]*\]\([^)\n]*\)")


def _non_measurement_spans(text: str) -> list[tuple[int, int]]:
    """Spans ou un nombre est une reference, jamais une mesure (#13534)."""
    return [(m.start(), m.end()) for m in _MD_LINK_RE.finditer(text)]


@dataclass
class QuantClassFinding:
    """Un cas de valeur quantitative classifie."""
    notebook: str
    cell_index: int
    cell_kind: str = "markdown"
    value: float = 0.0
    raw_match: str = ""
    quant_class: str = "UNKNOWN"
    context_prefix: str = ""
    context_suffix: str = ""
    rationale: str = ""


@dataclass
class NotebookQuantClasses:
    """Resultat d'analyse d'un notebook."""
    path: str
    total_findings: int = 0
    findings: list[QuantClassFinding] = field(default_factory=list)
    by_class: dict[str, int] = field(default_factory=dict)
    n_markdown_cells: int = 0
    n_code_cells: int = 0
    error: str | None = None


# --------------------------------------------------------------------------- #
#  Analyse notebook
# --------------------------------------------------------------------------- #


def analyze_notebook_quant(path: str | os.PathLike) -> NotebookQuantClasses:
    """Analyse les valeurs quantitatives d'un notebook et les classifie."""
    p = Path(path)
    result = NotebookQuantClasses(path=str(path))
    try:
        nb = json.loads(p.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, OSError) as exc:
        result.error = f"{type(exc).__name__}: {exc}"
        return result

    cells = nb.get("cells") or []
    result.n_markdown_cells = sum(1 for c in cells if c.get("cell_type") == "markdown")
    result.n_code_cells = sum(1 for c in cells if c.get("cell_type") == "code")

    findings: list[QuantClassFinding] = []
    by_class: dict[str, int] = {cls: 0 for cls in QUANT_CLASSES}

    # v7 (#9434, c.5316759237): première cellule code où un seed GLOBAL est
    # posé. Les valeurs stochastiques citées en prose APRÈS cette cellule sont
    # déterministes (exécution séquentielle du notebook) → seeded_upstream.
    # Condition temporelle stricte (seed_cell_index < i) : une prose AVANT le
    # seed commente une sortie produite sans lui.
    seeded_cell_index: int | None = None

    for i, c in enumerate(cells):
        source = c.get("source") or []
        text = "".join(source) if isinstance(source, list) else str(source)
        if not text:
            continue
        if c.get("cell_type") == "code":
            if seeded_cell_index is None and GLOBAL_SEED_CALL_RE.search(text):
                seeded_cell_index = i
            continue
        if c.get("cell_type") != "markdown":
            continue
        seeded_upstream = seeded_cell_index is not None and seeded_cell_index < i
        # Reutilisation de l'extraction D5 v3 (qui filtre les annees, #issues,
        # PRJ42, semver simplifie stricte, etc.) — mais on doit scanner le
        # texte brut pour les versions, donc on **re-scan** avec nos propres
        # regex par-dessus les nombres deja extraits.
        skip_spans = _non_measurement_spans(text)
        for m in re.finditer(
            r"(?<![A-Za-z0-9_])-?\d+(?:[.,]\d+)?(?:[eE][-+]?\d+)?(?![A-Za-z0-9_])",
            text,
        ):
            # #13534 : numero de section dans un lien -> pas une mesure.
            if any(s <= m.start() < e for s, e in skip_spans):
                continue
            raw = m.group(0)
            v = _parse_fr_number(raw)
            if v is None:
                continue
            # Skip les annees (4 chiffres) et autres bruits basiques.
            if re.fullmatch(r"\d{4}", raw) and 1900 <= v <= 2099:
                continue
            prefix, suffix = _extract_context(text, m.start(), m.end())
            # v8: fenetre elargie 120 chars pour le guard min-domaine — la
            # fenetre 40 de la regle 1 laisse « moyenne »/« clusters » hors
            # champ des posteriors bayesiens en minutes (lecon c.4).
            wide_prefix, wide_suffix = _extract_context(text, m.start(), m.end(), window=120)
            wide_context = f"{wide_prefix} {raw} {wide_suffix}"
            cls, rationale = _classify_quant_value(
                raw, v, prefix, suffix,
                seeded_upstream=seeded_upstream, wide_context=wide_context,
            )
            # Tronque le snippet pour le rapport.
            snippet = text.strip().splitlines()
            snippet_str = next((ln.strip() for ln in snippet if ln.strip()), "")[:120]
            findings.append(QuantClassFinding(
                notebook=str(path),
                cell_index=i,
                value=v,
                raw_match=raw,
                quant_class=cls,
                context_prefix=prefix[-40:],
                context_suffix=suffix[:40],
                rationale=rationale,
            ))
            by_class[cls] += 1

    result.findings = findings
    result.total_findings = len(findings)
    result.by_class = by_class
    return result


# --------------------------------------------------------------------------- #
#  Walk corpus (reutilise iter_notebooks du detecteur v3)
# --------------------------------------------------------------------------- #


def scan_corpus_quant(
    root: str | os.PathLike,
    include_globs: tuple[str, ...] = DEFAULT_INCLUDE_GLOBS,
    exclude_dirs: tuple[str, ...] = DEFAULT_EXCLUDE_DIRS,
) -> list[NotebookQuantClasses]:
    """Scan a corpus root, return list of NotebookQuantClasses."""
    root_path = Path(root)
    results: list[NotebookQuantClasses] = []
    for nb_path in iter_notebooks(root_path, include_globs, exclude_dirs):
        results.append(analyze_notebook_quant(nb_path))
    return results


# --------------------------------------------------------------------------- #
#  CLI
# --------------------------------------------------------------------------- #


def main(argv: Iterable[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--root", default="MyIA.AI.Notebooks",
        help="Racine du corpus a scanner (defaut: MyIA.AI.Notebooks).",
    )
    parser.add_argument(
        "--notebook", help="Cible un notebook precis (sinon full-corpus).",
    )
    parser.add_argument(
        "--json-out", help="Ecrire le rapport JSON a ce chemin.",
    )
    parser.add_argument(
        "--check", action="store_true",
        help="Mode CI : exit 1 si >= 1 valeur MACHINE-DEP/ENV-DEP/STOCHASTIQUE.",
    )
    parser.add_argument(
        "--limit", type=int, default=0,
        help="Limiter le nombre de notebooks analyses (0 = pas de limite).",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)
    root = Path(args.root)
    if not root.exists():
        print(f"ERREUR: racine '{root}' inexistante.", file=sys.stderr)
        return 2
    if args.notebook:
        nb_path = Path(args.notebook)
        if not nb_path.exists():
            print(f"ERREUR: notebook '{nb_path}' inexistant.", file=sys.stderr)
            return 2
        results = [analyze_notebook_quant(nb_path)]
    else:
        results = scan_corpus_quant(root)
        if args.limit > 0:
            results = results[:args.limit]

    if args.json_out:
        Path(args.json_out).write_text(json.dumps([
            {
                "path": r.path,
                "total_findings": r.total_findings,
                "by_class": r.by_class,
                "n_markdown_cells": r.n_markdown_cells,
                "n_code_cells": r.n_code_cells,
                "findings": [
                    {
                        "cell_index": f.cell_index,
                        "value": f.value,
                        "raw_match": f.raw_match,
                        "quant_class": f.quant_class,
                        "context_prefix": f.context_prefix,
                        "context_suffix": f.context_suffix,
                        "rationale": f.rationale,
                    }
                    for f in r.findings
                ],
                "error": r.error,
            }
            for r in results
        ], indent=2, ensure_ascii=False), encoding="utf-8")

    print(render_text_report(results))
    if args.check:
        drainable = sum(
            r.by_class.get("MACHINE-DEP", 0)
            + r.by_class.get("ENV-DEP", 0)
            + r.by_class.get("STOCHASTIQUE-NON-SEEDEE", 0)
            for r in results
        )
        if drainable > 0:
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
