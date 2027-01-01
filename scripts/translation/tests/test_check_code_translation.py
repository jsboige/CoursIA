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
    assert cct.python_check('logging.warning("attention")',
                            'logging.warning("warning")')[0]
    assert cct.python_check('logging.log(20, "Bonjour")',
                            'logging.log(20, "Hello")')[0]


@pytest.mark.parametrize("method", ["info", "debug", "warning", "error", "warn"])
def test_python_logging_format_arguments_are_not_translatable(method):
    before = f'logging.{method}("Bonjour %s", "age")'
    after = f'logging.{method}("Bonjour %s", "years")'
    ok, errors = cct.python_check(before, after)
    assert not ok and any("string drift" in error for error in errors)
    assert cct.python_check(
        f'logging.{method}("Bonjour", "age")',
        f'logging.{method}("Hello", "age")',
    )[0]


@pytest.mark.parametrize("call", ["logging.info", "warnings.warn"])
def test_python_auxiliary_keyword_is_not_translatable(call):
    before = f'{call}("Bonjour", text="age")'
    after = f'{call}("Hello", text="years")'
    ok, errors = cct.python_check(before, after)
    assert not ok and any("string drift" in error for error in errors)


@pytest.mark.parametrize("source", ["%matplotlib inline", "%%bash\nprintf hello", "!ls"])
def test_python_ipython_magic_is_explicitly_out_of_scope(source):
    ok, errors = cct.python_check(source, source)
    assert not ok and errors[0].startswith("unsupported:")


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


@pytest.mark.parametrize("receiver", ["handle", "data", "file", "sys.stdout.buffer"])
def test_python_persistent_write_string_change_is_rejected(receiver):
    before = f'{receiver}.write("age")'
    after = f'{receiver}.write("years")'
    ok, errors = cct.python_check(before, after)
    assert not ok and any("string drift" in error for error in errors)


@pytest.mark.parametrize("call", ["log", "info", "error", "warn"])
def test_python_ambiguous_named_sink_is_rejected(call):
    ok, errors = cct.python_check(f'{call}("age")', f'{call}("years")')
    assert not ok and any("string drift" in error for error in errors)


def test_python_warning_category_is_not_translatable():
    ok, errors = cct.python_check('warnings.warn("Bonjour", "age")',
                                  'warnings.warn("Hello", "years")')
    assert not ok and any("string drift" in error for error in errors)
    assert cct.python_check('warnings.warn("Bonjour", UserWarning)',
                            'warnings.warn("Hello", UserWarning)')[0]


@pytest.mark.parametrize("call", ["objet.log", "data.info", "console.print",
                                  "store.warning", "sink.display"])
def test_python_unknown_display_receiver_is_rejected(call):
    ok, errors = cct.python_check(f'{call}("age")', f'{call}("years")')
    assert not ok and any("string drift" in error for error in errors)


@pytest.mark.parametrize("suffix", [", file=f", ", **options"])
def test_python_redirected_display_string_change_is_rejected(suffix):
    ok, errors = cct.python_check(f'print("age"{suffix})',
                                  f'print("years"{suffix})')
    assert not ok and any("string drift" in error for error in errors)


@pytest.mark.parametrize("context", ["redirect_stdout(open('log.txt', 'w'))", "alias()"])
def test_python_context_redirect_may_persist_output(context):
    before = f'with {context}:\n    print("age")'
    after = f'with {context}:\n    print("years")'
    ok, errors = cct.python_check(before, after)
    assert not ok and any("string drift" in error for error in errors)
    assert cct.python_check(before, before)[0]


def test_python_stderr_write_string_translation_is_ok():
    assert cct.python_check('sys.stderr.write("Bonjour")',
                            'sys.stderr.write("Hello")')[0]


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


def test_python_displayed_numeric_segments_are_preserved():
    for before, after in [
        ('print("Seuil : 10 kg")', 'print("Threshold: 100 lb")'),
        ('print("20%")', 'print("20")'),
        ('print("value")', 'print("value 3")'),
        ('print(f"{x} vaut 2")', 'print(f"{x} equals 3")'),
    ]:
        ok, errors = cct.python_check(before, after)
        assert not ok and any("string drift" in error for error in errors)
    assert cct.python_check('print("Bonjour")', 'print("Hello")')[0]


def test_python_displayed_unit_after_interpolation_is_preserved():
    before = 'print(f"Masse : {x} kg")'
    assert cct.python_check(before, 'print(f"Mass: {x} kg")')[0]
    for after in ('print(f"Mass: {x} lb")', 'print(f"Mass: {x}")'):
        ok, errors = cct.python_check(before, after)
        assert not ok and errors
    assert not cct.python_check('print(f"{x}")', 'print(f"{x} kg")')[0]
    assert not cct.python_check('print("KG")', 'print("LB")')[0]
    assert not cct.python_check('print("°c")', 'print("°f")')[0]
    # The finite list does not claim to detect every unit.
    assert cct.python_check('print(f"{x} stone")', 'print(f"{x} tonne")')[0]


def test_python_print_file_keyword_is_not_translatable():
    before = 'print("Bonjour", file="data.csv")'
    after = 'print("Hello", file="input.csv")'
    ok, errors = cct.python_check(before, after)
    assert not ok and any("string drift" in error for error in errors)
    assert not cct.python_check(before, 'print("Hello", file="data.csv")')[0]
    assert cct.python_check(before, before)[0]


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


@pytest.mark.parametrize("language,before,after", [
    ("csharp", 'var key = "age";', 'var key = "years";'),
    ("csharp", '{"age",1}', '{"years",1}'),
    ("csharp", 'File.ReadAllText("data/a.csv")', 'File.ReadAllText("data/b.csv")'),
    ("rust", 'let p = "data/entree.csv";', 'let p = "data/input.csv";'),
    ("rust", 'println!("{x}");', 'println!("{y}");'),
    ("csharp", 'Console.WriteLine(Get("age"));',
     'Console.WriteLine(Get("years"));'),
    ("rust", 'let path = "data.csv";', 'let path = "other.csv";'),
    ("rust", 'println!("{}", map["age"]);',
     'println!("{}", map["years"]);'),
    ("lean", 'def key := "age"', 'def key := "years"'),
    ("generic", 'key = "age";', 'key = "years";'),
    ("csharp", 'Console.WriteLine("{0}");', 'Console.WriteLine("{1}");'),
    ("rust", 'println!("{0}");', 'println!("{1}");'),
    ("csharp", 'Console.WriteLine($"valeur {item,5:N2}");',
     'Console.WriteLine($"value {item,6:N2}");'),
    ("csharp", 'Console.WriteLine($"valeur {Get("age")}");',
     'Console.WriteLine($"value {Get("years")}");'),
    ("rust", 'println!("Bonjour {nom}", nom=x);',
     'println!("Hello {name}", nom=x);'),
    ("csharp", 'Console.WriteLine("Bonjour {0}", "age");',
     'Console.WriteLine("Hello {0}", "years");'),
    ("csharp", 'Console.WriteLine("Total: 100");',
     'Console.WriteLine("Total: 999");'),
    ("csharp", 'Console.WriteLine("Score: {0}/100", score);',
     'Console.WriteLine("Score: {0}/10", score);'),
    ("rust", 'println!("Valeur: 20% ");',
     'println!("Value: 20 ");'),
    ("csharp", 'Console.WriteLine("Bonjour {{nom}}");',
     'Console.WriteLine("Hello {{nom}}");'),
    ("rust", 'println!("Bonjour {", nom);',
     'println!("Hello {", nom);'),
    ("csharp", 'Console.WriteLine("T: -42");',
     'Console.WriteLine("T: 42");'),
    ("csharp", 'Console.WriteLine("1.5e+2");',
     'Console.WriteLine("1.5e-2");'),
    ("csharp", 'Console.WriteLine("0xFF");',
     'Console.WriteLine("0xFE");'),
    ("csharp", 'Console.WriteLine("2024-01-02");',
     'Console.WriteLine("2024/01/02");'),
    ("csharp", 'Console.WriteLine("₹100");',
     'Console.WriteLine("₺100");'),
    ("rust", 'println!("Mass: 100 kg");',
     'println!("Mass: 100 lb");'),
    ("csharp", 'Console.WriteLine("½ kg");',
     'Console.WriteLine("½ lb");'),
])
def test_other_check_data_string_change_is_rejected(language, before, after):
    ok, errors = cct.other_check(language, before, after)
    assert not ok and errors


@pytest.mark.parametrize("language,before,after", [
    ("csharp", 'Console.WriteLine($"valeur {item}");',
     'Console.WriteLine($"value {item}");'),
    ("csharp", 'Console.WriteLine($"valeur {item,5:N2}");',
     'Console.WriteLine($"value {item,5:N2}");'),
    ("csharp", 'Console.WriteLine("Bonjour {0}", nom);',
     'Console.WriteLine("Hello {0}", nom);'),
    ("rust", 'println!("Bonjour {}", nom);',
     'println!("Hello {}", nom);'),
    ("rust", 'println!("Bonjour {nom}", nom=x);',
     'println!("Hello {nom}", nom=x);'),
])
def test_other_check_display_text_with_unchanged_format_is_allowed(language, before, after):
    assert cct.other_check(language, before, after)[0]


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


def test_cli_auto_uses_notebook_suffix_and_skips_empty_translation(tmp_path):
    pivot = tmp_path / "pivot.csv"
    with pivot.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=["notebook", "cell_id", "cell_type", "text_fr", "text_en"])
        writer.writeheader()
        writer.writerow({"notebook": "exemple-CSharp.ipynb", "cell_id": "a", "cell_type": "code",
                         "text_fr": 'Console.WriteLine("Bonjour");',
                         "text_en": 'Console.WriteLine("Hello");'})
        writer.writerow({"notebook": "exemple-Python.ipynb", "cell_id": "b", "cell_type": "code",
                         "text_fr": 'print("Bonjour")', "text_en": ""})
    result = _run_cli("--csv", str(pivot), "--json")
    assert result.returncode == 0, result.stdout + result.stderr
    assert len(json.loads(result.stdout)["results"]) == 1


@pytest.mark.parametrize("kernel", [".net-csharp", "C#"])
def test_cli_notebook_dotnet_kernel(kernel, tmp_path):
    before = tmp_path / "avant.ipynb"
    after = tmp_path / "apres.ipynb"
    before.write_text(json.dumps(_notebook([_code_cell("a", 'Console.WriteLine("Bonjour");')], kernel)), encoding="utf-8")
    after.write_text(json.dumps(_notebook([_code_cell("a", 'Console.WriteLine("Hello");')], kernel)), encoding="utf-8")
    result = _run_cli("--before", str(before), "--after", str(after))
    assert result.returncode == 0, result.stdout + result.stderr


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
    rows = [fake_row("c1", cell_type="code", notebook="nb-Python.ipynb", text_fr='print("Bonjour")')]
    done, fails = t3.run_translations(rows, ["en"], True, str(tmp_path / "o.csv"),
                                      False, provider="anthropic")
    assert (done, fails) == (1, 0)
    assert rows[0]["text_en"] == 'print("Hello")'


def test_guard_refusal_does_not_call_fallback(monkeypatch, tmp_path, capsys):
    no_sleep(monkeypatch)
    monkeypatch.setattr(t3, "_provider_keys", lambda: [("first", "k", "url"), ("second", "k", "url")])
    calls = []

    def translate(*args, **kwargs):
        calls.append(args[2])
        return 'd = {"years": 1}', 0.1, 1

    monkeypatch.setattr(t3, "translate_markdown", translate)
    rows = [fake_row("c1", cell_type="code", notebook="nb-Python.ipynb", text_fr='d = {"age": 1}')]
    assert t3.run_translations(rows, ["en"], True, str(tmp_path / "o.csv"), False) == (0, 1)
    assert calls == ["first"]
    assert rows[0]["text_en"] == ""
    stderr = capsys.readouterr().err
    assert "[guard]" in stderr and "string drift" in stderr
    assert "all providers exhausted" not in stderr


def test_run_translations_anthropic_refuses_code_cell_that_changes_a_key(
        monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    no_sleep(monkeypatch)
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        stub_anthropic([], text='d = {"years": 1}'))
    rows = [fake_row("c1", cell_type="code", notebook="nb-Python.ipynb", text_fr='d = {"age": 1}')]
    done, fails = t3.run_translations(rows, ["en"], True, str(tmp_path / "o.csv"),
                                      False, provider="anthropic")
    assert (done, fails) == (0, 1)
    assert rows[0]["text_en"] == ""


def test_batch_collect_refuses_code_cell_that_changes_a_key(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", 'd = {"years": 1}')])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([
        lot_request(0, "en", "c1", "h1", notebook="nb-Python.ipynb", cell_type="code")])), encoding="utf-8")
    rows = [fake_row("c1", cell_type="code", notebook="nb-Python.ipynb",
                     text_fr='d = {"age": 1}', src_hash="h1")]
    assert tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv")) == (0, 1)
    assert rows[0]["text_en"] == ""


def test_batch_collect_accepts_conform_code_cell(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", 'print("Hello")')])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([
        lot_request(0, "en", "c1", "h1", notebook="nb-Python.ipynb", cell_type="code")])), encoding="utf-8")
    rows = [fake_row("c1", cell_type="code", notebook="nb-Python.ipynb",
                     text_fr='print("Bonjour")', src_hash="h1")]
    assert tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv")) == (1, 0)
    assert rows[0]["text_en"] == 'print("Hello")'


def _csharp_lot(monkeypatch, tmp_path, text_en, text_fr):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", text_en)])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([
        lot_request(0, "en", "c1", "h1", notebook="serie-CSharp.ipynb", cell_type="code")])),
        encoding="utf-8")
    rows = [fake_row("c1", cell_type="code", text_fr=text_fr,
                     notebook="serie-CSharp.ipynb", src_hash="h1")]
    return rows, state_path


def test_batch_collect_csharp_notebook_refused_before_fetch(monkeypatch, tmp_path):
    # Même une traduction conforme reste suspendue jusqu'à levée du refus.
    rows, state_path = _csharp_lot(
        monkeypatch, tmp_path,
        '// Hello -> world\nConsole.WriteLine("Hello");',
        '// Bonjour -> monde\nConsole.WriteLine("Bonjour");')
    monkeypatch.setattr(tb, "fetch_collected", lambda *a, **k: pytest.fail("appel inattendu"))
    with pytest.raises(ValueError, match="famille csharp"):
        tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv"))
    assert rows[0]["text_en"] == ""


def test_batch_collect_csharp_notebook_interpolation_hole_change_is_rejected(
        monkeypatch, tmp_path):
    rows, state_path = _csharp_lot(
        monkeypatch, tmp_path,
        'Console.WriteLine($"Hello {name}");',
        'Console.WriteLine($"Bonjour {nom}");')
    with pytest.raises(ValueError, match="famille csharp"):
        tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv"))
    assert rows[0]["text_en"] == ""


def test_run_translations_anthropic_csharp_refused_before_call(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    no_sleep(monkeypatch)
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        stub_anthropic([], text='Console.WriteLine("Hello");'))
    rows = [fake_row("c1", cell_type="code", notebook="serie-CSharp.ipynb",
                     text_fr='Console.WriteLine("Bonjour");')]
    with pytest.raises(ValueError, match="famille csharp"):
        t3.run_translations(rows, ["en"], True, str(tmp_path / "o.csv"),
                            False, provider="anthropic")
    assert rows[0]["text_en"] == ""


@pytest.mark.parametrize("notebook", ["nb-CSharp.ipynb", "nb-Rust.ipynb",
                                      "nb-Lean.ipynb", "unknown.ipynb"])
def test_unsupported_code_refused_before_plan_or_submission(notebook, tmp_path, monkeypatch):
    row = fake_row("c1", cell_type="code", notebook=notebook, text_fr="x = 1",
                   src_hash=t3.cell_hash("x = 1"))
    with pytest.raises(ValueError, match="temporairement refusée"):
        list(t3.translation_plan([row], ["en"], include_code=True))
    monkeypatch.setattr(tb, "create_batch", lambda *a, **k: pytest.fail("appel inattendu"))
    state = tmp_path / "state.json"
    with pytest.raises(ValueError, match="temporairement refusée"):
        tb.submit_batch([row], [(0, "en")], str(state), FAKE_KEY)
    assert not state.exists()


def test_mixed_plan_fails_before_first_request(tmp_path, monkeypatch):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        lambda *a, **k: pytest.fail("appel inattendu"))
    rows = [fake_row("m1", text_fr="Bonjour"),
            fake_row("c1", cell_type="code", notebook="nb-Rust.ipynb", text_fr="let x = 1;")]
    with pytest.raises(ValueError, match="famille rust"):
        t3.run_translations(rows, ["en"], True, str(tmp_path / "out.csv"),
                            False, provider="anthropic")
    assert all(not row["text_en"] for row in rows)
    assert not (tmp_path / "out.csv").exists()


def test_mixed_batch_refusal_preserves_all_rows_and_state(tmp_path, monkeypatch):
    notebook = "nb-Rust.ipynb"
    state = tmp_path / "state.json"
    state.write_text(json.dumps(lot_state([
        lot_request(0, "en", "m1", "hm"),
        lot_request(1, "en", "c1", "hc", notebook=notebook, cell_type="code")])), encoding="utf-8")
    before = state.read_bytes()
    rows = [fake_row("m1", text_fr="Bonjour", src_hash="hm"),
            fake_row("c1", cell_type="code", notebook=notebook,
                     text_fr="let x = 1;", src_hash="hc")]
    monkeypatch.setattr(tb, "fetch_collected", lambda *a, **k: pytest.fail("appel inattendu"))
    with pytest.raises(ValueError, match="famille rust"):
        tb.batch_collect(rows, str(state), str(tmp_path / "o.csv"), key=FAKE_KEY)
    assert state.read_bytes() == before
    assert all(not row["text_en"] for row in rows)
    assert not (tmp_path / "o.csv").exists()


@pytest.mark.parametrize("notebook", ["nb-CSharp.ipynb", "nb-Rust.ipynb", "nb-Lean.ipynb"])
def test_unsupported_code_batch_remains_uncollected(notebook, tmp_path, monkeypatch):
    state = tmp_path / "state.json"
    state.write_text(json.dumps(lot_state([
        lot_request(0, "en", "c1", "h1", notebook=notebook, cell_type="code")])), encoding="utf-8")
    before = state.read_bytes()
    row = fake_row("c1", cell_type="code", notebook=notebook, text_fr="x = 1", src_hash="h1")
    monkeypatch.setattr(tb, "fetch_collected", lambda *a, **k: pytest.fail("appel inattendu"))
    with pytest.raises(ValueError, match="temporairement refusée"):
        tb.batch_collect([row], str(state), str(tmp_path / "o.csv"), key=FAKE_KEY)
    assert state.read_bytes() == before
    assert row["text_en"] == ""
    assert not (tmp_path / "o.csv").exists()


@pytest.mark.parametrize("case", ["changed", "legacy", "duplicate"])
def test_batch_preflight_refuses_untrusted_identity(case, tmp_path, monkeypatch):
    request = lot_request(0, "en", "c1", "h1", notebook="nb-Rust.ipynb", cell_type="code")
    if case == "legacy":
        del request["cell_type"]
    state = tmp_path / "state.json"
    state.write_text(json.dumps(lot_state([request])), encoding="utf-8")
    before = state.read_bytes()
    rows = [fake_row("c1", cell_type="markdown", notebook="nb-Rust.ipynb",
                     text_fr="let x = 1;", src_hash="h1")]
    if case == "duplicate":
        rows.insert(0, fake_row("c1", cell_type="code", notebook="nb-Rust.ipynb",
                                text_fr="let x = 1;", src_hash="h1"))
    monkeypatch.setattr(tb, "fetch_collected", lambda *a, **k: pytest.fail("appel inattendu"))
    with pytest.raises(ValueError):
        tb.batch_collect(rows, str(state), str(tmp_path / "out.csv"), key=FAKE_KEY)
    assert state.read_bytes() == before
    assert not (tmp_path / "out.csv").exists()


if __name__ == "__main__":
    pytest.main([__file__, "-q"])
