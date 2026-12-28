#!/usr/bin/env python3
"""Tests du contrôle mécanique des cellules de code (#35372, étape 2).

Sans réseau : Python par ``ast``, autres langages par le lexeur de
``check_code_translation``. Contrôles positifs ET négatifs pour chaque moitié
de ``python_check`` et pour ``other_check`` (csharp, rust, lean), plus la CLI
sur des mini-notebooks et un CSV pivot temporaires.
"""
import csv
import json
import subprocess
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
TRANSLATION_DIR = HERE.parent
sys.path.insert(0, str(TRANSLATION_DIR))

import check_code_translation as cct  # noqa: E402


# --------------------------------------------------------------------------
# python_check — positif : ce qui DOIT pouvoir changer
# --------------------------------------------------------------------------

def test_python_comment_translated_is_ok():
    ok, errors = cct.python_check("# Bonjour, le monde\nx = 1",
                                  "# Hello, world\nx = 1")
    assert ok, errors


def test_python_print_string_translated_is_ok():
    ok, errors = cct.python_check('print("Bonjour")', 'print("Hello")')
    assert ok, errors


def test_python_display_and_logging_arguments_are_ok():
    assert cct.python_check('display("Bonjour")', 'display("Hello")')[0]
    assert cct.python_check('logging.info("démarré")',
                            'logging.info("started")')[0]
    assert cct.python_check('sys.stdout.write("Bonjour")',
                            'sys.stdout.write("Hello")')[0]
    assert cct.python_check('warnings.warn("attention")',
                            'warnings.warn("warning")')[0]
    assert cct.python_check('console.print("Bonjour")',
                            'console.print("Hello")')[0]
    assert cct.python_check('log(msg="Bonjour")', 'log(msg="Hello")')[0]


def test_python_docstring_translated_is_ok():
    before = 'def f():\n    """Calcule la somme."""\n    return 1'
    after = 'def f():\n    """Compute the sum."""\n    return 1'
    assert cct.python_check(before, after)[0]


def test_python_fstring_hole_intact_text_around_translated_is_ok():
    ok, errors = cct.python_check('print(f"Bonjour {nom} !")',
                                  'print(f"Hello {nom}!")')
    assert ok, errors


def test_python_reindentation_is_ok():
    before = "def f():\n    if True:\n        return 1\n    return 2"
    after = "def f():\n        if True:\n            return 1\n        return 2"
    assert cct.python_check(before, after)[0]


def test_python_non_string_constant_change_is_rejected():
    ok, errors = cct.python_check("x = 1", "x = 2")
    assert not ok and errors


def test_python_syntax_error_is_rejected():
    ok, errors = cct.python_check("x = (", "x = 1")
    assert not ok and errors[0].startswith("syntax-error")
    ok, errors = cct.python_check("x = 1", "def :")
    assert not ok and errors[0].startswith("syntax-error")


# --------------------------------------------------------------------------
# python_check — négatif : ce qui ne doit JAMAIS changer
# --------------------------------------------------------------------------

def test_python_dict_key_change_is_rejected():
    ok, errors = cct.python_check('d = {"age": 1}', 'd = {"years": 1}')
    assert not ok and any("string drift" in e for e in errors)


def test_python_variable_rename_is_rejected():
    ok, errors = cct.python_check("x = 1", "y = 1")
    assert not ok and errors


def test_python_call_change_is_rejected():
    ok, errors = cct.python_check("print(1)", "display(1)")
    assert not ok and errors


def test_python_non_display_string_change_is_rejected():
    ok, errors = cct.python_check('path = "data/entrée.csv"',
                                  'path = "data/input.csv"')
    assert not ok and any("string drift" in e for e in errors)


def test_python_fstring_hole_change_is_rejected():
    ok, errors = cct.python_check('print(f"Bonjour {nom}")',
                                  'print(f"Hello {name}")')
    assert not ok and errors


def test_python_fstring_hole_data_key_change_is_rejected():
    # Seul le texte autour du trou est affichable : la clé de données
    # d'un trou FormattedValue ne doit jamais changer.
    ok, errors = cct.python_check('print(f"Valeur: {d[\'cle\']}")',
                                  'print(f"Value: {d[\'key\']}")')
    assert not ok and any("string drift" in e for e in errors)


def test_python_fstring_text_around_hole_translated_is_ok():
    ok, errors = cct.python_check('print(f"Valeur: {d[\'cle\']}")',
                                  'print(f"Value: {d[\'cle\']}")')
    assert ok, errors


def test_python_fstring_format_spec_is_not_displayable():
    ok, errors = cct.python_check('print(f"{x:>10}")', 'print(f"{x:>11}")')
    assert not ok and errors
    ok, errors = cct.python_check('print(f"{x:>10}")', 'print(f"{x:<10}")')
    assert not ok and errors


def test_python_fstring_nested_in_hole_is_not_displayable():
    ok, errors = cct.python_check('print(f"{f(\'cle\')}")', 'print(f"{f(\'key\')}")')
    assert not ok and errors


def test_python_annotated_def_comment_translated_is_ok():
    before = "# Calcule la somme\ndef f(x: int) -> int:\n    return x"
    after = "# Compute the sum\ndef f(x: int) -> int:\n    return x"
    ok, errors = cct.python_check(before, after)
    assert ok, errors
    assert cct.detect_code_language(before) == "python"


def test_language_from_notebook_suffixes():
    assert cct.language_from_notebook("MyIA-AI-01-Python.ipynb") == "python"
    assert cct.language_from_notebook("dossier/MyIA-AI-01-CSharp.ipynb") == "csharp"
    assert cct.language_from_notebook("dossier/serie-RUST.ipynb") == "rust"
    assert cct.language_from_notebook("serie-Lean.ipynb") == "lean"
    assert cct.language_from_notebook("serie-python") == "python"
    assert cct.language_from_notebook("scratch.ipynb") is None
    assert cct.language_from_notebook("Recommenders.ipynb") is None
    assert cct.language_from_notebook("RDF.Net.ipynb") is None
    assert cct.language_from_notebook("") is None


def test_detect_code_language_python_arrow_and_fn_identifiers():
    assert cct.detect_code_language("def f(x: int) -> int:\n    return x") == "python"
    assert cct.detect_code_language("fn = 1\nprint(fn)") == "python"
    assert cct.detect_code_language("# -> flèche\nx = 1") == "python"
    assert cct.detect_code_language('x = 1  # #r "nuget: Paquet"') == "python"


def test_python_string_count_change_is_rejected():
    ok, errors = cct.python_check('print("a", "b")', 'print("a")')
    assert not ok and errors


def test_python_keyword_outside_display_list_is_rejected():
    ok, errors = cct.python_check('f(chemin="entrée.csv")',
                                  'f(chemin="input.csv")')
    assert not ok and any("string drift" in e for e in errors)


# --------------------------------------------------------------------------
# Lexeur non-Python
# --------------------------------------------------------------------------

def test_strip_comments_and_strings_csharp():
    out = cct.strip_comments_and_strings(
        "csharp", '// salut\nvar s = $"Bonjour {nom} !"; var t = @"a""b";')
    assert out == 'var s = «S»{nom}; var t = «S»;'


def test_strip_comments_and_strings_rust_nested_and_raw():
    out = cct.strip_comments_and_strings(
        "rust", '/* a /* b */ c */ let s = r#"a " b"#; let v = &\'a str;')
    assert out == 'let s = «S»; let v = &\'a str;'


def test_strip_comments_and_strings_lean_nested():
    out = cct.strip_comments_and_strings(
        "lean", '-- salut\n/- a /- b -/ c -/ def x := s!"hi {y}";')
    assert out == 'def x := «S»{y};'


def test_strip_comments_and_strings_generic():
    out = cct.strip_comments_and_strings("generic", '/* c */ x = "texte"; // fin')
    assert out == 'x = «S»;'


# --------------------------------------------------------------------------
# other_check — positif et négatif
# --------------------------------------------------------------------------

def test_other_check_csharp_comment_and_string_translated_is_ok():
    before = '// Salut\nConsole.WriteLine("Bonjour");'
    after = '// Hello\nConsole.WriteLine("Hello");'
    assert cct.other_check("csharp", before, after)[0]


def test_other_check_csharp_directive_change_is_rejected():
    before = '#r "nuget: Paquet"\nConsole.WriteLine("Bonjour");'
    after = '#r "nuget: Autre"\nConsole.WriteLine("Hello");'
    ok, errors = cct.other_check("csharp", before, after)
    assert not ok and any("directive drift" in e for e in errors)


def test_other_check_rust_comment_and_println_translated_is_ok():
    before = '// Salut\nfn f() -> i32 { println!("Bonjour"); 1 }'
    after = '// Hello\nfn f() -> i32 { println!("Hello"); 1 }'
    assert cct.other_check("rust", before, after)[0]


def test_other_check_rust_rename_is_rejected():
    ok, errors = cct.other_check("rust", "let mut x = 1;", "let mut y = 1;")
    assert not ok and errors


def test_other_check_rust_interpolation_hole_change_is_rejected():
    before = 'println!("{}", nom);'
    after = 'println!("{}", name);'
    ok, errors = cct.other_check("rust", before, after)
    assert not ok and errors


def test_other_check_lean_comment_translated_is_ok():
    before = '-- Salut\ntheorem t : True := by trivial'
    after = '-- Hello\ntheorem t : True := by trivial'
    assert cct.other_check("lean", before, after)[0]


def test_other_check_lean_import_change_is_rejected():
    ok, errors = cct.other_check("lean", "import Mathlib\nopen BigOperators",
                                 "import Autre\nopen BigOperators")
    assert not ok and any("directive drift" in e for e in errors)


def test_other_check_string_count_change_is_rejected():
    ok, errors = cct.other_check("csharp", 'var a = "x"; var b = "y";',
                                 'var a = "x";')
    assert not ok and any("string count drift" in e for e in errors)


def test_compare_code_cell_dispatches():
    assert cct.compare_code_cell("python", 'print("Bonjour")',
                                 'print("Hello")')[0]
    assert cct.compare_code_cell("csharp", 'Console.WriteLine("Bonjour");',
                                 'Console.WriteLine("Hello");')[0]


def test_detect_code_language():
    assert cct.detect_code_language('#r "nuget: X"\nConsole.WriteLine(1);') == "csharp"
    assert cct.detect_code_language('using System;') == "csharp"
    assert cct.detect_code_language('fn main() { let mut x = 1; }') == "rust"
    assert cct.detect_code_language('theorem t : True := by trivial') == "lean"
    assert cct.detect_code_language('import Mathlib\nopen BigOperators') == "lean"
    assert cct.detect_code_language('x = 1') == "python"
    assert cct.detect_code_language('def f(:') == "generic"


# --------------------------------------------------------------------------
# CLI — mini-notebooks et CSV pivot
# --------------------------------------------------------------------------

def _notebook(cells, language="python"):
    return {"cells": cells, "metadata": {"kernelspec": {"name": language,
                                                          "language": language}}}


def _code_cell(cell_id, source):
    return {"id": cell_id, "cell_type": "code", "source": source.splitlines(True)}


def _run_cli(*argv):
    return subprocess.run(
        [sys.executable, str(TRANSLATION_DIR / "check_code_translation.py"), *argv],
        capture_output=True, text=True, encoding="utf-8")


def test_cli_notebooks_ok(tmp_path):
    before = tmp_path / "avant.ipynb"
    after = tmp_path / "apres.ipynb"
    before.write_text(json.dumps(_notebook([
        _code_cell("a1", '# Salut\nprint("Bonjour")'),
        {"id": "m1", "cell_type": "markdown", "source": ["# Titre"]},
    ])), encoding="utf-8")
    after.write_text(json.dumps(_notebook([
        _code_cell("a1", '# Hello\nprint("Hello")'),
        {"id": "m1", "cell_type": "markdown", "source": ["# Title"]},
    ])), encoding="utf-8")
    result = _run_cli("--before", str(before), "--after", str(after))
    assert result.returncode == 0, result.stdout + result.stderr


def test_cli_notebooks_ko_reports_first_drift(tmp_path):
    before = tmp_path / "avant.ipynb"
    after = tmp_path / "apres.ipynb"
    before.write_text(json.dumps(_notebook([_code_cell("a1", 'd = {"age": 1}')])) ,
                      encoding="utf-8")
    after.write_text(json.dumps(_notebook([_code_cell("a1", 'd = {"years": 1}')])) ,
                     encoding="utf-8")
    result = _run_cli("--before", str(before), "--after", str(after))
    assert result.returncode == 1
    assert "KO" in result.stdout and "string drift" in result.stdout


def test_cli_notebooks_json(tmp_path):
    before = tmp_path / "avant.ipynb"
    after = tmp_path / "apres.ipynb"
    before.write_text(json.dumps(_notebook([_code_cell("a1", "x = 1")])), encoding="utf-8")
    after.write_text(json.dumps(_notebook([_code_cell("a1", "x = 1")])), encoding="utf-8")
    result = _run_cli("--before", str(before), "--after", str(after), "--json")
    assert result.returncode == 0
    assert json.loads(result.stdout)["ok"] is True


def test_cli_notebooks_missing_file_is_usage_error(tmp_path):
    result = _run_cli("--before", str(tmp_path / "absent.ipynb"),
                      "--after", str(tmp_path / "absent2.ipynb"))
    assert result.returncode == 2


def test_cli_csv_auto(tmp_path):
    pivot = tmp_path / "pivot.csv"
    with open(pivot, "w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=["notebook", "cell_id",
                                                     "cell_type", "text_fr",
                                                     "text_en"])
        writer.writeheader()
        writer.writerow({"notebook": "nb.ipynb", "cell_id": "c1", "cell_type": "code",
                         "text_fr": 'print("Bonjour")', "text_en": 'print("Hello")'})
        writer.writerow({"notebook": "nb.ipynb", "cell_id": "c2", "cell_type": "markdown",
                         "text_fr": "# Salut", "text_en": "# Hello"})
        writer.writerow({"notebook": "nb.ipynb", "cell_id": "c3", "cell_type": "code",
                         "text_fr": 'd = {"age": 1}', "text_en": 'd = {"years": 1}'})
    result = _run_cli("--csv", str(pivot), "--lang", "auto", "--to", "en")
    assert result.returncode == 1
    assert "string drift" in result.stdout


def test_cli_csv_missing_column_is_usage_error(tmp_path):
    pivot = tmp_path / "pivot.csv"
    pivot.write_text("notebook,cell_id,cell_type,text_fr\nnb.ipynb,c1,code,x\n",
                     encoding="utf-8")
    assert _run_cli("--csv", str(pivot)).returncode == 2


def test_cli_without_mode_is_usage_error():
    assert _run_cli().returncode == 2


# --------------------------------------------------------------------------
# Câblage moteur : consignes par type de cellule et garde avant écriture
# --------------------------------------------------------------------------

sys.path.insert(0, str(HERE))
import translate_batch as tb  # noqa: E402
import translate_csv as t3  # noqa: E402
import translate_prompts as tp  # noqa: E402
from _anthropic_fakes import (  # noqa: E402
    FAKE_KEY, ended_lot, lot_request, lot_state, no_network, no_sleep, ok_result,
    row as fake_row, stub_anthropic, write_csv as fake_write_csv,
)


@pytest.fixture(autouse=True)
def _no_network(monkeypatch):
    no_network(monkeypatch)


def test_messages_for_dispatches_on_cell_type():
    code = tp.messages_for("code", 'print("Bonjour")', "en")
    markdown = tp.messages_for("markdown", "# Salut", "en")
    assert code == tp.code_messages('print("Bonjour")', "en")
    assert markdown == tp.markdown_messages("# Salut", "en")
    assert tp.messages_for("autre", "# Salut", "en") == markdown
    assert "comments and user-facing strings" in code[1]
    assert "FRENCH CODE TO TRANSLATE" in code[1]
    assert "NEVER change" in code[1]


def test_build_batch_requests_uses_code_prompt_for_code_rows():
    rows = [fake_row("c1", cell_type="code", text_fr='print("Bonjour")'),
            fake_row("c2", text_fr="# Salut")]
    reqs = tb.build_batch_requests(rows, [(0, "en"), (1, "en")])
    assert reqs[0]["params"]["system"] == tp.code_messages(
        'print("Bonjour")', "en")[0]
    assert "FRENCH CODE TO TRANSLATE" in reqs[0]["params"]["messages"][0]["content"]
    assert reqs[1]["params"]["system"] == tp.markdown_messages("# Salut", "en")[0]


def test_run_translations_anthropic_accepts_conform_code_cell(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    no_sleep(monkeypatch)
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        stub_anthropic([], text='print("Hello")'))
    rows = [fake_row("c1", cell_type="code", text_fr='print("Bonjour")')]
    done, fails = t3.run_translations(rows, ["en"], True, str(tmp_path / "o.csv"),
                                      False, provider="anthropic")
    assert (done, fails) == (1, 0)
    assert rows[0]["text_en"] == 'print("Hello")'


def test_run_translations_anthropic_refuses_code_cell_that_changes_a_key(
        monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    no_sleep(monkeypatch)
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        stub_anthropic([], text='d = {"years": 1}'))
    rows = [fake_row("c1", cell_type="code", text_fr='d = {"age": 1}')]
    done, fails = t3.run_translations(rows, ["en"], True, str(tmp_path / "o.csv"),
                                      False, provider="anthropic")
    assert (done, fails) == (0, 1)
    assert rows[0]["text_en"] == ""


def test_batch_collect_refuses_code_cell_that_changes_a_key(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", 'd = {"years": 1}')])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([
        lot_request(0, "en", "c1", "h1")])), encoding="utf-8")
    rows = [fake_row("c1", cell_type="code", text_fr='d = {"age": 1}',
                     src_hash="h1")]
    assert tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv")) == (0, 1)
    assert rows[0]["text_en"] == ""


def test_batch_collect_accepts_conform_code_cell(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", 'print("Hello")')])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([
        lot_request(0, "en", "c1", "h1")])), encoding="utf-8")
    rows = [fake_row("c1", cell_type="code", text_fr='print("Bonjour")',
                     src_hash="h1")]
    assert tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv")) == (1, 0)
    assert rows[0]["text_en"] == 'print("Hello")'


def _csharp_lot(monkeypatch, tmp_path, text_en, text_fr):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", text_en)])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([
        lot_request(0, "en", "c1", "h1", notebook="serie-CSharp.ipynb")])),
        encoding="utf-8")
    rows = [fake_row("c1", cell_type="code", text_fr=text_fr,
                     notebook="serie-CSharp.ipynb", src_hash="h1")]
    return rows, state_path


def test_batch_collect_csharp_notebook_comment_translated_is_ok(monkeypatch, tmp_path):
    # `->` dans le commentaire : en rust le lexeur ne retirerait pas `#`,
    # la langue du carnet (-CSharp) prime sur l'heuristique du texte.
    rows, state_path = _csharp_lot(
        monkeypatch, tmp_path,
        '// Hello -> world\nConsole.WriteLine("Hello");',
        '// Bonjour -> monde\nConsole.WriteLine("Bonjour");')
    assert tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv")) == (1, 0)
    assert rows[0]["text_en"] == '// Hello -> world\nConsole.WriteLine("Hello");'


def test_batch_collect_csharp_notebook_interpolation_hole_change_is_rejected(
        monkeypatch, tmp_path):
    rows, state_path = _csharp_lot(
        monkeypatch, tmp_path,
        'Console.WriteLine($"Hello {name}");',
        'Console.WriteLine($"Bonjour {nom}");')
    assert tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv")) == (0, 1)
    assert rows[0]["text_en"] == ""


def test_run_translations_anthropic_csharp_notebook_uses_csharp(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    no_sleep(monkeypatch)
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        stub_anthropic([], text='Console.WriteLine("Hello");'))
    rows = [fake_row("c1", cell_type="code", notebook="serie-CSharp.ipynb",
                     text_fr='Console.WriteLine("Bonjour");')]
    done, fails = t3.run_translations(rows, ["en"], True, str(tmp_path / "o.csv"),
                                      False, provider="anthropic")
    assert (done, fails) == (1, 0)
    assert rows[0]["text_en"] == 'Console.WriteLine("Hello");'


if __name__ == "__main__":
    pytest.main([__file__, "-q"])
