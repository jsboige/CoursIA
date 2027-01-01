#!/usr/bin/env python3
"""Patch CHIRURGICAL du tableau ``source`` des cellules d'un carnet (.ipynb).

Reecrire un carnet avec ``json.load`` puis ``json.dump`` change sa mise en
forme (indentation, echappements, ordre des cles) meme quand une seule cellule
bouge -- et les sorties de cellules sont alors reecrites avec. Ce module
reecrit UNIQUEMENT les litteraux JSON modifies d'un tableau ``source`` : le
reste du fichier (cellules de code, sorties, ``execution_count``, identifiants
de cellule, metadonnees) reste byte-identique.

Module PUR : ni reseau, ni disque, ni horloge, ni journal. Il recoit le texte
du carnet et rend le texte du carnet ; la decision de reecrire appartient a
l'appelant.

Usage :

    from notebook_source_patch import rewrite_sources

    out, resultats = rewrite_sources(
        texte, lambda source, numero: (source.replace("4.1", "CV-01"), numero)
    )
"""
from __future__ import annotations

import json
import json.decoder
from typing import Callable, Sequence, TypeVar

T = TypeVar("T")


def _skip_ws(text: str, index: int) -> int:
    while index < len(text) and text[index] in " \t\r\n":
        index += 1
    return index


def _skip_value(text: str, index: int) -> int:
    char = text[index]
    if char == '"':
        _, end = json.decoder.scanstring(text, index + 1)
        return end
    if char == "{":
        return _skip_object(text, index)
    if char == "[":
        return _skip_array(text, index)
    end = index
    while end < len(text) and text[end] not in ",}] \t\r\n":
        end += 1
    return end


def _skip_object(text: str, start: int) -> int:
    index = start + 1
    while True:
        index = _skip_ws(text, index)
        if text[index] == "}":
            return index + 1
        if text[index] == ",":
            index += 1
            continue
        _, index = json.decoder.scanstring(text, index + 1)
        index = _skip_ws(text, index)
        index = _skip_ws(text, index + 1)
        index = _skip_value(text, index)


def _skip_array(text: str, start: int) -> int:
    index = start + 1
    while True:
        index = _skip_ws(text, index)
        if text[index] == "]":
            return index + 1
        if text[index] == ",":
            index += 1
            continue
        index = _skip_value(text, index)


def _object_members(text: str, start: int) -> list[tuple[str, int, int]]:
    """Membres d'un objet JSON : (cle, debut de valeur, fin de valeur)."""
    members: list[tuple[str, int, int]] = []
    index = start + 1
    while True:
        index = _skip_ws(text, index)
        if text[index] == "}":
            return members
        if text[index] == ",":
            index += 1
            continue
        key, index = json.decoder.scanstring(text, index + 1)
        index = _skip_ws(text, index)
        index = _skip_ws(text, index + 1)
        value_start = index
        value_end = _skip_value(text, index)
        members.append((key, value_start, value_end))
        index = value_end


def notebook_source_spans(text: str) -> list[tuple[int, str, tuple[int, int] | None]]:
    """Rend ``(index de cellule, type, portee du tableau source)`` des cellules."""
    cells_span: tuple[int, int] | None = None
    for key, value_start, value_end in _object_members(text, 0):
        if key == "cells":
            cells_span = (value_start, value_end)
            break
    if cells_span is None:
        return []
    spans: list[tuple[int, str, tuple[int, int] | None]] = []
    index = cells_span[0] + 1
    number = 0
    while True:
        index = _skip_ws(text, index)
        if index >= len(text) or text[index] == "]":
            return spans
        if text[index] == ",":
            index += 1
            continue
        object_end = _skip_object(text, index)
        cell_type = ""
        source: tuple[int, int] | None = None
        for key, value_start, value_end in _object_members(text, index):
            if key == "cell_type":
                cell_type, _ = json.decoder.scanstring(text, value_start + 1)
            elif key == "source":
                source = (value_start, value_end)
        spans.append((number, cell_type, source))
        index = object_end
        number += 1


def _array_literals(array_text: str) -> list[tuple[int, int, str]]:
    """Litteraux d'un tableau JSON : (debut, fin, valeur)."""
    spans: list[tuple[int, int, str]] = []
    index = array_text.index("[") + 1
    while True:
        while index < len(array_text) and array_text[index] in " \t\r\n,":
            index += 1
        if index >= len(array_text) or array_text[index] == "]":
            return spans
        value, end = json.decoder.scanstring(array_text, index + 1)
        spans.append((index, end, value))
        index = end


def _encode_literal(value: str, template: str) -> str:
    """Reencode un litteral JSON en gardant l'echappement du fichier."""
    ensure_ascii = "\\u" in template
    return json.dumps(value, ensure_ascii=ensure_ascii)


def split_like(text: str, original: Sequence[str]) -> list[str]:
    """Redecoupe un texte en lignes qui gardent les fins de ligne d'origine."""
    parts = text.split("\n")
    lines: list[str] = []
    for number, source in enumerate(original):
        piece = parts[number] if number < len(parts) else ""
        if source.endswith("\n"):
            piece += "\n"
        lines.append(piece)
    return lines


def patch_array(array_text: str, original: Sequence[str], new_lines: Sequence[str]) -> str:
    """Reecrit uniquement les litteraux modifies d'un tableau ``source``."""
    literals = _array_literals(array_text)
    if len(literals) != len(original):
        raise ValueError("tableau source : %d litteraux pour %d lignes" % (len(literals), len(original)))
    pieces: list[str] = []
    last = 0
    for (start, end, value), new in zip(literals, new_lines):
        if value == new:
            continue
        pieces.append(array_text[last:start])
        pieces.append(_encode_literal(new, array_text[start:end]))
        last = end
    pieces.append(array_text[last:])
    return "".join(pieces)


def rewrite_sources(
    text: str, transform: Callable[[str, int], tuple[str, T]]
) -> tuple[str, list[T]]:
    """Reecrit le tableau ``source`` des cellules MARKDOWN, litteral par litteral.

    ``transform(texte_reconstitue, index_de_cellule)`` rend la nouvelle source et
    un resultat conserve par l'appelant. Une source inchangee ne produit aucun
    patch ; une cellule dont le ``source`` n'est pas une liste de chaines est
    ignoree. Les cellules de CODE ne sont jamais donnees a ``transform``.
    """
    patches: list[tuple[int, int, str]] = []
    results: list[T] = []
    for number, cell_type, source in notebook_source_spans(text):
        if cell_type != "markdown" or source is None:
            continue
        array_start, array_end = source
        array_text = text[array_start:array_end]
        try:
            lines = json.loads(array_text)
        except json.JSONDecodeError:
            continue
        if not isinstance(lines, list) or not all(isinstance(item, str) for item in lines):
            continue
        original = "".join(lines)
        new_text, result = transform(original, number)
        if new_text == original:
            continue
        new_lines = split_like(new_text, lines)
        patches.append((array_start, array_end, patch_array(array_text, lines, new_lines)))
        results.append(result)
    out = text
    for start, end, replacement in sorted(patches, key=lambda item: item[0], reverse=True):
        out = out[:start] + replacement + out[end:]
    return out, results
