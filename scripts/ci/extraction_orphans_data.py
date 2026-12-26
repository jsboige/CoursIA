#!/usr/bin/env python3
"""Les REGISTRES d'exemptions de la garde des orphelins, lus dans un DOSSIER.

#34505 : les trois listes que portait `extraction_orphans_coverage.py` — des
DONNEES pures, melangees au code — sont sorties du module vers
`scripts/ci/extraction_orphans.d/`, un fichier par PR ou par serie, chaque
entree gardant sa raison. Deux PR de renommage qui ajoutent chacune une
exemption ne se bloquent plus sur le meme fichier : c'est tout l'objet de
l'issue (les conflits de #33709 et #33726 remettaient le delai de fusion a
zero).

Ce module fait l'EFFET de lecture ; `extraction_orphans_coverage` ne fait que
la DECISION et recoit les registres en parametre (comme il recoit le jour
courant) : il reste PUR, sans disque ni reseau ni horloge.

Un fichier illisible ou mal forme n'est jamais IGNORE : il arrete l'organe
avec un message (`InstrumentFailure`, rc=2), comme une trame `git cat-file`
tronquee. Une entree sans raison non vide est refusée aussi : une exemption
sans motif n'est pas une exemption.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

try:
    from extraction_orphans_coverage import (  # noqa: E402
        InstrumentFailure,
        Registries,
        registries_from_documents,
    )
except ImportError:  # meme shim que l'organe (tests hors scripts/ci/)
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from extraction_orphans_coverage import (  # noqa: E402
        InstrumentFailure,
        Registries,
        registries_from_documents,
    )

DATA_DIR = Path(__file__).resolve().parent / "extraction_orphans.d"


def load_documents(directory: Path | None = None) -> dict[str, Any]:
    """Les documents JSON du dossier, PARSES, un par fichier.

    Un fichier illisible ou mal forme leve `InstrumentFailure` en nommant le
    fichier : l'organe s'arrete (rc=2) au lieu d'ignorer l'exemption.
    """
    directory = DATA_DIR if directory is None else Path(directory)
    if not directory.is_dir():
        raise InstrumentFailure(f"dossier des exemptions absent : {directory}")
    documents: dict[str, Any] = {}
    for path in sorted(directory.glob("*.json")):
        try:
            raw = path.read_text(encoding="utf-8")
        except OSError as exc:
            raise InstrumentFailure(
                f"exemption illisible : {path.name} ({exc})") from exc
        try:
            documents[path.name] = json.loads(raw)
        except (json.JSONDecodeError, ValueError) as exc:
            raise InstrumentFailure(
                f"exemption malformee : {path.name} ({exc})") from exc
    return documents


def load_registries(directory: Path | None = None) -> Registries:
    """Les trois registres d'exemptions, lus dans le dossier."""
    try:
        return registries_from_documents(load_documents(directory))
    except ValueError as exc:
        raise InstrumentFailure(f"exemption malformee : {exc}") from exc


_CACHE: Registries | None = None


def registries() -> Registries:
    """Les registres d'exemptions du depot, charges UNE FOIS.

    Le cache vit ici, dans le module qui LIT : l'organe n'a pas a porter
    d'etat global, et le module pur ne lit toujours aucun fichier.
    """
    global _CACHE
    if _CACHE is None:
        _CACHE = load_registries()
    return _CACHE
