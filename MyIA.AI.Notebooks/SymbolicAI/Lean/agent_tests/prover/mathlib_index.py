"""Consultation de l'index Mathlib local -- hors reseau (T4, #29828).

Le prover cherche aujourd'hui ses lemmes par trois canaux : sa base de
connaissances (specifique aux enonces deja traites), le serveur LSP Lean
(qui doit tourner) et LeanExplore (un service **reseau**). Quand le reseau
est coupe -- ou quand aucun serveur Lean ne tourne -- le prover n'a plus
aucun moyen de nommer une declaration Mathlib, son type ou sa docstring.

Ce module lit l'index construit par `scripts/lean/mathlib_decl_index.py` et
repond **hors reseau** : aucune socket, aucune invocation de Lean.

Il est **stdlib only**, comme `forensic_guards.py` et `size_guard.py` : ses
tests le chargent par chemin de fichier, sans `agent_framework` ni la pile
LLM. Le branchement dans `tools.py` (T1/T2 de po-2023) n'est pas fait ici.

L'index se trouve par :
1. l'argument `path` de `load_index()` ;
2. la variable d'environnement `MATHLIB_INDEX_PATH` ;
3. le chemin par defaut sous le profil de l'agent.

Si aucune source n'existe, `load_index()` leve `MathlibIndexError` avec la
commande de construction -- un index absent est un etat nomme, jamais un
resultat vide.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
from typing import Any, Dict, List, Optional

__all__ = [
    "INDEX_ENV_VAR",
    "MathlibIndex",
    "MathlibIndexError",
    "build_command",
    "default_index_path",
    "load_index",
    "load_records",
    "resolve_index_path",
]

#: Variable d'environnement qui designe l'index a lire.
INDEX_ENV_VAR = "MATHLIB_INDEX_PATH"

#: Ordre de priorite des correspondances dans `search`.
_RANK_EXACT = 0
_RANK_PREFIX = 1
_RANK_NAME = 2
_RANK_DOC = 3
_RANK_TYPE = 4


class MathlibIndexError(RuntimeError):
    """L'index est absent, illisible, ou vide."""


def build_command(index_path: Optional[Path] = None) -> str:
    """Commande de construction de l'index, citee dans les messages d'erreur."""
    target = str(index_path) if index_path else "<LOCALAPPDATA>/CoursIA/mathlib-index/mathlib-<rev>.jsonl"
    return (
        "python scripts/lean/mathlib_decl_index.py "
        "--mathlib-root <projet>/.lake/packages/mathlib "
        f"--out {target}"
    )


def default_index_path() -> Path:
    """Chemin par defaut de l'index : hors depot, sous le profil de l'agent."""
    base = os.environ.get("LOCALAPPDATA") or str(Path.home() / ".local" / "share")
    return Path(base) / "CoursIA" / "mathlib-index" / "mathlib-index.jsonl"


def resolve_index_path(path: Optional[Any] = None) -> Path:
    """Resout le chemin de l'index : argument, variable d'environnement, defaut."""
    if path is not None:
        return Path(path)
    env = os.environ.get(INDEX_ENV_VAR)
    if env:
        return Path(env)
    return default_index_path()


def load_records(path: Optional[Any] = None) -> List[Dict[str, Any]]:
    """Lit les enregistrements JSONL de l'index.

    Leve `MathlibIndexError` si l'index est absent ou illisible.
    """
    index_path = resolve_index_path(path)
    if not index_path.is_file():
        raise MathlibIndexError(
            f"index Mathlib absent : {index_path}\n"
            f"construction : {build_command(index_path)}")
    records: List[Dict[str, Any]] = []
    try:
        with index_path.open("r", encoding="utf-8") as handle:
            for number, line in enumerate(handle, start=1):
                line = line.strip()
                if not line:
                    continue
                try:
                    records.append(json.loads(line))
                except ValueError as error:
                    raise MathlibIndexError(
                        f"index illisible ligne {number} : {index_path} ({error})") from error
    except OSError as error:
        raise MathlibIndexError(
            f"index illisible : {index_path} ({error})") from error
    if not records:
        raise MathlibIndexError(
            f"index vide : {index_path}\n"
            f"construction : {build_command(index_path)}")
    return records


class MathlibIndex:
    """Index en memoire des declarations Mathlib, consultable hors reseau."""

    def __init__(self, records: List[Dict[str, Any]],
                 path: Optional[Path] = None) -> None:
        self._records = records
        self._by_name: Dict[str, Dict[str, Any]] = {}
        for record in records:
            name = record.get("name")
            if isinstance(name, str) and name:
                # En Lean un nom est unique ; un doublon vient d'une source
                # dupliquee : le premier enregistrement garde la place.
                self._by_name.setdefault(name, record)
        self.path = Path(path) if path is not None else None

    def __len__(self) -> int:
        return len(self._records)

    @property
    def records(self) -> List[Dict[str, Any]]:
        """Les enregistrements bruts, dans l'ordre de l'index."""
        return list(self._records)

    def get(self, name: str) -> Optional[Dict[str, Any]]:
        """Renvoie la declaration de ce nom exact, ou None."""
        return self._by_name.get(name)

    def search(self, query: str, limit: int = 10,
               kind: Optional[str] = None) -> List[Dict[str, Any]]:
        """Cherche des declarations par nom, docstring ou type.

        L'ordre est deterministe : nom exact, puis prefixe, puis nom
        contenant la requete, puis docstring, puis type.
        """
        needle = (query or "").strip()
        if not needle:
            return []
        lowered = needle.lower()
        scored: List[tuple] = []
        for record in self._records:
            if kind is not None and record.get("kind") != kind:
                continue
            name = record.get("name") or ""
            docstring = (record.get("docstring") or "").lower()
            type_text = (record.get("type") or "").lower()
            if name == needle:
                rank = _RANK_EXACT
            elif name.startswith(needle):
                rank = _RANK_PREFIX
            elif needle in name:
                rank = _RANK_NAME
            elif lowered in docstring:
                rank = _RANK_DOC
            elif lowered in type_text:
                rank = _RANK_TYPE
            else:
                continue
            scored.append((rank, name, record))
        scored.sort(key=lambda item: (item[0], item[1]))
        return [record for _rank, _name, record in scored[:max(0, limit)]]


_CACHE: Dict[str, MathlibIndex] = {}


def load_index(path: Optional[Any] = None) -> MathlibIndex:
    """Charge l'index (en cache par chemin) -- leve si l'index est absent."""
    index_path = resolve_index_path(path)
    key = str(index_path)
    cached = _CACHE.get(key)
    if cached is not None:
        return cached
    index = MathlibIndex(load_records(index_path), path=index_path)
    _CACHE[key] = index
    return index
