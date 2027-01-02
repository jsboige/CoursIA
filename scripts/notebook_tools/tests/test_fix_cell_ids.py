"""Tests du fixer d'ids déterministe et byte-preserving (#25136)."""

import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import reparation.fix_cell_ids as fixer  # noqa: E402
from check_cell_id_invalid_ratchet import invalid_count  # noqa: E402


def make_nb():
    return {
        "nbformat": 4,
        "nbformat_minor": 5,
        "metadata": {"kernelspec": {"name": "python3"}},
        "cells": [
            {"cell_type": "code", "id": "ok1", "metadata": {}, "source": ["a = 1\n"], "outputs": [], "execution_count": 1},
            {"cell_type": "markdown", "id": "", "metadata": {}, "source": ["# Titre"]},
            {"cell_type": "markdown", "metadata": {}, "source": ["pas d id"]},
            {"cell_type": "code", "id": "bad.id!", "metadata": {}, "source": ["b = 2\n"], "outputs": [], "execution_count": 2},
            {"cell_type": "markdown", "id": "ok1", "metadata": {}, "source": ["doublon"]},
        ],
    }


def test_repair_changes_only_ids_and_preserves_valid_id(monkeypatch):
    monkeypatch.setattr(fixer, "_external_references", lambda *_: [])
    original = make_nb()
    raw = json.dumps(original, indent=1) + "\n"
    assert invalid_count(raw) == 4

    fixed = fixer.repair_text(raw, Path("nb.ipynb"))
    assert fixer.repair_text(fixed, Path("nb.ipynb")) == fixed
    assert invalid_count(fixed) == 0
    parsed = json.loads(fixed)
    strip_ids = lambda nb: [  # noqa: E731
        {key: value for key, value in cell.items() if key != "id"}
        for cell in nb["cells"]
    ]
    assert strip_ids(parsed) == strip_ids(original)
    assert parsed["metadata"] == original["metadata"]

    ids = [cell["id"] for cell in parsed["cells"]]
    assert ids[0] == "ok1"
    assert ids[3] != "bad.id!" and ids[4] != "ok1"
    assert all(re.fullmatch(r"[A-Za-z0-9_-]{1,64}", value) for value in ids)
    assert len(set(ids)) == len(ids)

    # Le formatage JSON hors des lignes d'id reste byte-identique, y compris
    # les sorties, execution_count, metadata et source.
    before_non_id = [line for line in raw.splitlines() if '"id":' not in line]
    after_non_id = [line for line in fixed.splitlines() if '"id":' not in line]
    assert after_non_id == before_non_id


def test_repair_text_is_read_only_and_does_not_write_its_input(tmp_path, monkeypatch):
    monkeypatch.setattr(fixer, "_external_references", lambda *_: [])
    path = tmp_path / "nb.ipynb"
    original = json.dumps(make_nb(), indent=1) + "\n"
    path.write_text(original, encoding="utf-8")

    repaired = fixer.repair_text(original, path)

    assert repaired != original
    assert path.read_text(encoding="utf-8") == original


def test_existing_invalid_id_with_external_reference_is_refused(monkeypatch):
    monkeypatch.setattr(
        fixer, "_external_references", lambda *_: ["translations.csv:1:bad.id!"]
    )
    raw = json.dumps(make_nb(), indent=1) + "\n"
    try:
        fixer.repair_text(raw, Path("nb.ipynb"))
    except ValueError as exc:
        assert "référencé hors du carnet" in str(exc)
    else:
        raise AssertionError("une référence externe doit empêcher le renommage")


def make_pair():
    """Une source et son jumeau : deux cellules ajoutées au même indice, ids distincts."""
    source = {
        "nbformat": 4,
        "nbformat_minor": 5,
        "metadata": {"kernelspec": {"name": "python3"}},
        "cells": [
            {"cell_type": "markdown", "id": "aaaa1111", "metadata": {}, "source": ["# Titre"]},
            {"cell_type": "markdown", "id": "bbbb2222", "metadata": {}, "source": ["## Déjà vu"]},
            {"cell_type": "code", "id": "cccc3333", "metadata": {}, "source": ["a = 1\n"], "outputs": [], "execution_count": 1},
            {"cell_type": "markdown", "id": "dddd4444", "metadata": {}, "source": ["## Fin"]},
        ],
    }
    translation = {
        "nbformat": 4,
        "nbformat_minor": 5,
        "metadata": {"kernelspec": {"name": "python3"}},
        "cells": [
            {"cell_type": "markdown", "id": "aaaa1111", "metadata": {}, "source": ["# Title"]},
            {"cell_type": "markdown", "id": "ffff5555", "metadata": {}, "source": ["## Already seen"]},
            {"cell_type": "code", "id": "cccc3333", "metadata": {}, "source": ["a = 1\n"], "outputs": [], "execution_count": 1},
            {"cell_type": "markdown", "id": "eeee6666", "metadata": {}, "source": ["## End"]},
        ],
    }
    return source, translation


def test_align_text_rewrites_only_divergent_ids(monkeypatch):
    monkeypatch.setattr(fixer, "_external_references", lambda *_: [])
    source, translation = make_pair()
    raw = json.dumps(translation, indent=1, ensure_ascii=False) + "\n"

    aligned = fixer.align_text(raw, source, Path("nb_en.ipynb"))

    assert aligned != raw
    assert fixer.align_text(aligned, source, Path("nb_en.ipynb")) == aligned
    assert [cell["id"] for cell in json.loads(aligned)["cells"]] == [
        "aaaa1111", "bbbb2222", "cccc3333", "dddd4444",
    ]
    # Deux lignes diffèrent : celles des ids. Tout le reste est byte-identique.
    changed = [
        i for i, (before, after) in enumerate(zip(raw.splitlines(), aligned.splitlines()))
        if before != after
    ]
    assert len(changed) == 2 and len(raw.splitlines()) == len(aligned.splitlines())
    before_non_id = [line for line in raw.splitlines() if '"id":' not in line]
    after_non_id = [line for line in aligned.splitlines() if '"id":' not in line]
    assert after_non_id == before_non_id
    # Les fins de ligne du carnet sont conservées.
    crlf = raw.replace("\n", "\r\n")
    assert fixer.align_text(crlf, source, Path("nb_en.ipynb")) == aligned.replace("\n", "\r\n")


def test_align_text_handles_two_ids_swapped(monkeypatch):
    monkeypatch.setattr(fixer, "_external_references", lambda *_: [])
    source, translation = make_pair()
    translation["cells"][0]["id"], translation["cells"][2]["id"] = "cccc3333", "aaaa1111"
    raw = json.dumps(translation, indent=1) + "\n"

    aligned = fixer.align_text(raw, source, Path("nb_en.ipynb"))

    assert [cell["id"] for cell in json.loads(aligned)["cells"]] == [
        "aaaa1111", "bbbb2222", "cccc3333", "dddd4444",
    ]


def test_align_text_is_refused_when_the_pair_cannot_be_aligned_positionally(monkeypatch):
    monkeypatch.setattr(fixer, "_external_references", lambda *_: [])
    source, translation = make_pair()

    def refusal(source_arg, translation_arg, expected):
        raw = json.dumps(translation_arg, indent=1) + "\n"
        try:
            fixer.align_text(raw, source_arg, Path("nb_en.ipynb"))
        except ValueError as exc:
            assert expected in str(exc)
        else:
            raise AssertionError(f"attendu : refus ({expected})")

    fewer = json.loads(json.dumps(translation))
    fewer["cells"].pop()
    refusal(source, fewer, "alignement refusé")

    retyped = json.loads(json.dumps(translation))
    retyped["cells"][2]["cell_type"] = "markdown"
    refusal(source, retyped, "alignement refusé")

    duplicated_source = json.loads(json.dumps(source))
    duplicated_source["cells"][3]["id"] = "aaaa1111"
    refusal(duplicated_source, translation, "en doublon")

    invalid_source = json.loads(json.dumps(source))
    invalid_source["cells"][3]["id"] = "bad.id!"
    refusal(invalid_source, translation, "invalide")


def test_align_text_keeps_an_id_referenced_outside_the_notebook(monkeypatch):
    source, translation = make_pair()
    monkeypatch.setattr(fixer, "_external_references", lambda *_: ["translations.csv:1:ffff5555"])
    raw = json.dumps(translation, indent=1) + "\n"
    try:
        fixer.align_text(raw, source, Path("nb_en.ipynb"))
    except ValueError as exc:
        assert "référencé hors du carnet" in str(exc)
    else:
        raise AssertionError("une référence externe doit empêcher l'alignement")


def test_main_align_to_writes_the_translation_and_not_the_source(tmp_path, monkeypatch):
    monkeypatch.setattr(fixer, "_external_references", lambda *_: [])
    source, translation = make_pair()
    source_path = tmp_path / "nb.ipynb"
    translation_path = tmp_path / "nb_en.ipynb"
    source_raw = json.dumps(source, indent=1) + "\n"
    source_path.write_text(source_raw, encoding="utf-8")
    translation_path.write_text(json.dumps(translation, indent=1) + "\n", encoding="utf-8")

    assert fixer.main(["--align-to", str(source_path), str(translation_path)]) == 0
    assert source_path.read_text(encoding="utf-8") == source_raw
    rewritten = json.loads(translation_path.read_text(encoding="utf-8"))
    assert [cell["id"] for cell in rewritten["cells"]] == [
        "aaaa1111", "bbbb2222", "cccc3333", "dddd4444",
    ]
    # Une seconde passe ne change plus rien.
    assert fixer.main(["--align-to", str(source_path), str(translation_path)]) == 0
    assert translation_path.read_text(encoding="utf-8") != json.dumps(translation, indent=1) + "\n"
