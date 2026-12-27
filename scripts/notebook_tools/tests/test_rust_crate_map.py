"""Contrat du registre des cibles Rust (rust_crate_map.d)."""
import json
import subprocess
import sys
from collections import Counter
from pathlib import Path

import pytest
import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import rust_crate_map as registry

NOTEBOOK = "MyIA.AI.Notebooks/Serie/Page-01-Rust.ipynb"
DOC = "docs/reference/rust-ecosystem-amorces.md"


def example(kind="crate", **changes):
    target = {"type": kind, "description": "Un usage.", "amorce": ':dep ndarray = "0.17.2"',
              "source": "docs/reference/rust-ecosystem-map.md"}
    if kind in registry.WITH_PROOF:
        target["preuve"] = NOTEBOOK
    if kind == "crate":
        target.update(crate="ndarray", version="0.17.2")
    target.update(changes)
    return {"bibliotheque": "numpy", "cote": "python", "cibles": [target]}


def write(directory, name, text):
    (directory / "_schema.yaml").write_text("# schéma\n", encoding="utf-8")
    (directory / name).write_text(text, encoding="utf-8")


def dump(entry):
    return yaml.safe_dump(entry, allow_unicode=True)


def test_real_registry_is_valid_and_unknown_library_has_no_target():
    entries = registry.load()
    assert "numpy" in entries
    assert "sklearn" not in entries  # à qualifier : le lecteur ne propose rien


@pytest.mark.parametrize("kind", sorted(registry.KINDS))
def test_each_kind_is_accepted_then_refused_without_starter(kind):
    assert registry.validate(example(kind)) == []
    assert registry.validate(example(kind, amorce=" ")) == ["amorce vide ou absent"]


@pytest.mark.parametrize("changes, message", [
    ({"version": "0.17"}, "version invalide"),
    ({"version": 0.17}, "version vide ou absent"),
    ({"crate": "nd array"}, "crate invalide"),
    ({"preuve": "MyIA.AI.Notebooks/Serie/Page-01-Python.ipynb"}, "preuve invalide"),
    ({"preuve": DOC}, "preuve invalide"),
    ({"preuve": "docs/reference/absent.md#x"}, "document absent"),
    ({"source": "https://example.org/"}, "source invalide"),
    ({"licence": "MIT"}, "champ de cible inconnu"),
    ({"type": "portage"}, "type de cible invalide"),
])
def test_bad_target_is_refused(changes, message):
    errors = registry.validate(example(**changes))
    assert errors and message in errors[0]


@pytest.mark.parametrize("entry", [
    None, [], {"bibliotheque": "x"}, {**example(), "cote": "java"}, {**example(), "cote": []},
    {**example(), "cibles": []}, {**example(), "cibles": ["ndarray"]}, {**example(), "note": ""},
    {**example(), "auteur": "x"},
])
def test_bad_entry_is_refused_without_exception(entry):
    assert registry.validate(entry)


def test_repeated_library_repeated_key_and_empty_registry_are_refused(tmp_path):
    with pytest.raises(ValueError, match="schéma absent"):
        registry.load(tmp_path)
    write(tmp_path, "a.yaml", dump(example()))
    assert list(registry.load(tmp_path)) == ["numpy"]
    write(tmp_path, "b.yaml", dump(example()))
    with pytest.raises(ValueError, match="bibliothèque répétée"):
        registry.load(tmp_path)
    write(tmp_path, "b.yaml", dump(example()) + "cote: csharp\n")
    with pytest.raises(ValueError, match="clé YAML invalide ou répétée"):
        registry.load(tmp_path)


def test_proof_must_carry_the_starter_in_a_cell_that_ran(tmp_path):
    def cell(source, kind="code", failed=False):
        out = {"cell_type": kind, "source": source.splitlines(keepends=True)}
        return out | ({"outputs": [{"output_type": "error"}] if failed else []} if kind == "code" else {})

    path = tmp_path / NOTEBOOK
    path.parent.mkdir(parents=True)
    line = ':dep ndarray = "0.17.2"'

    def errors(*cells):
        path.write_text(json.dumps({"cells": list(cells)}), encoding="utf-8")
        return registry.proof_errors({"numpy": example()}, tmp_path)

    assert errors(cell("use std::fmt;\n  " + line + "\n")) == []
    assert "amorce absente" in errors(cell(line, "markdown"))[0]
    assert "amorce absente" in errors(cell(line, failed=True))[0]
    assert "amorce absente" in errors(cell(':dep ndarray = "0.16"'))[0]
    path.unlink()
    assert "preuve illisible" in registry.proof_errors({"numpy": example()}, tmp_path)[0]


def test_proof_in_a_document_is_read_in_the_named_section_only(tmp_path):
    doc = tmp_path / DOC
    doc.parent.mkdir(parents=True)
    doc.write_text('## un\n:dep a = "1"\n## deux\n:dep b = "2"\n', encoding="utf-8")

    def errors(anchor, starter):
        return registry.proof_errors({"x": example(amorce=starter, preuve=f"{DOC}#{anchor}")}, tmp_path)

    assert errors("un", ':dep a = "1"') == []
    assert "amorce absente" in errors("un", ':dep b = "2"')[0]
    assert "section absente" in errors("trois", ':dep a = "1"')[0]


def test_coverage_separates_known_missing_and_vanished():
    entries = {"numpy": example(), "vieux": {**example(), "bibliotheque": "vieux"}}
    counts = Counter({("numpy", "python"): 5, ("sklearn", "python"): 3, ("numpy", "csharp"): 1})
    assert list(registry.coverage_lines(entries, counts)) == [
        "Couverture : 1/3 bibliothèques, 5/9 emplois",
        "hors recensement : vieux (python)",
        "à qualifier : sklearn (python) : 3",
        "à qualifier : numpy (csharp) : 1",
    ]


def test_command_line_check():
    result = subprocess.run([sys.executable, registry.__file__, "--check"],
                            capture_output=True, text=True, encoding="utf-8", timeout=60)
    assert result.returncode == 0, result.stderr
    assert result.stdout.startswith("Registre valide : ")
