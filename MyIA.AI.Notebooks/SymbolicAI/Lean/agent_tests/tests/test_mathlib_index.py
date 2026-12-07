"""Tests de l'index Mathlib local (T4, #29828).

Trois ceintes sont verifiees :

1. **le constructeur** (`scripts/lean/mathlib_decl_index.py`) lit les sources
   Lean et produit des enregistrements nommes (nom, type, docstring,
   fichier, ligne) ;
2. **le module de consultation** (`prover/mathlib_index.py`) repond hors
   reseau, avec un ordre de priorite deterministe, et **nomme** l'absence
   d'index au lieu de renvoyer un resultat vide ;
3. **l'absence de reseau** est verifiee par le code lui-meme : le module de
   consultation n'importe aucun module de reseau (controle AST), et le
   constructeur n'invoque ni `lake` ni `lean` (controle du source).

Le module est charge par chemin de fichier (comme `forensic_guards.py`) :
`prover/__init__.py` tire la pile LLM, inutile ici.
"""

from __future__ import annotations

import ast
import importlib.util
import json
import os
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[4]           # .../CoursIA
PROVER_DIR = HERE.parent / "prover"
BUILDER_PATH = REPO_ROOT / "scripts" / "lean" / "mathlib_decl_index.py"


def _load_module(path: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


builder = _load_module(BUILDER_PATH, "mathlib_decl_index_under_test")
index_mod = _load_module(PROVER_DIR / "mathlib_index.py", "mathlib_index_under_test")


# --------------------------------------------------------------------------
# 1. Constructeur
# --------------------------------------------------------------------------

SAMPLE_LEAN = '''
import Mathlib.Data.Nat.Basic

namespace Sample

/-- La commutativite de l'addition sur les naturels. -/
theorem add_comm' (a b : Nat) : a + b = b + a := Nat.add_comm a b

/-- Une definition avec un type un peu long.
    Elle tient sur plusieurs lignes. -/
def double (n : Nat) : Nat := 2 * n

structure Pair (α : Type) where
  fst : α
  snd : α

/-- Une instance anonyme : elle n'a pas de nom, donc elle n'est pas indexee. -/
instance : Inhabited Pair Nat := ⟨⟨0, 0⟩⟩

end Sample
'''


@pytest.fixture()
def sample_tree(tmp_path: Path) -> Path:
    root = tmp_path / "mathlib"
    (root / "Mathlib" / "Sample").mkdir(parents=True)
    (root / "Mathlib" / "Sample" / "Basic.lean").write_text(
        SAMPLE_LEAN, encoding="utf-8", newline="\n")
    return root


def test_builder_extracts_name_kind_type_and_docstring(sample_tree: Path):
    records = builder.parse_declarations(
        SAMPLE_LEAN, "Mathlib/Sample/Basic.lean")
    by_name = {record["name"]: record for record in records}
    assert "add_comm'" in by_name
    record = by_name["add_comm'"]
    assert record["kind"] == "theorem"
    assert record["docstring"] == "La commutativite de l'addition sur les naturels."
    assert "a + b = b + a" in record["type"]
    assert record["file"] == "Mathlib/Sample/Basic.lean"
    assert record["line"] > 0


def test_builder_reads_multiline_docstring(sample_tree: Path):
    records = builder.parse_declarations(
        SAMPLE_LEAN, "Mathlib/Sample/Basic.lean")
    by_name = {record["name"]: record for record in records}
    assert "Une definition avec un type un peu long." in by_name["double"]["docstring"]
    assert "Elle tient sur plusieurs lignes." in by_name["double"]["docstring"]


def test_builder_skips_anonymous_instance(sample_tree: Path):
    records = builder.parse_declarations(
        SAMPLE_LEAN, "Mathlib/Sample/Basic.lean")
    assert all(record["name"] for record in records)
    assert not any(record["kind"] == "instance" for record in records)


def test_builder_writes_sorted_jsonl_and_manifest(sample_tree: Path, tmp_path: Path):
    out = tmp_path / "index.jsonl"
    manifest = builder.build_index(sample_tree, out)
    assert manifest["files_scanned"] == 1
    assert manifest["declarations"] >= 3
    assert out.is_file()
    lines = out.read_text(encoding="utf-8").strip().splitlines()
    names = [json.loads(line)["name"] for line in lines]
    assert names == sorted(names)


def test_builder_is_reproducible(sample_tree: Path, tmp_path: Path):
    first = tmp_path / "a.jsonl"
    second = tmp_path / "b.jsonl"
    builder.build_index(sample_tree, first)
    builder.build_index(sample_tree, second)
    assert first.read_bytes() == second.read_bytes()


def test_builder_never_invokes_lean_or_lake():
    source = BUILDER_PATH.read_text(encoding="utf-8")
    tree = ast.parse(source)
    forbidden = {"subprocess", "socket", "urllib", "requests", "http"}
    imported = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imported.update(alias.name.split(".")[0] for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module:
            imported.add(node.module.split(".")[0])
    assert not (imported & forbidden), f"imports interdits : {imported & forbidden}"
    assert "lake " not in source and "lean " not in source


# --------------------------------------------------------------------------
# 2. Module de consultation
# --------------------------------------------------------------------------

def _write_index(tmp_path: Path, records: list) -> Path:
    path = tmp_path / "index.jsonl"
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        for record in records:
            handle.write(json.dumps(record, ensure_ascii=False) + "\n")
    return path


RECORDS = [
    {"name": "Nat.add_comm", "kind": "theorem", "type": "(a b : Nat) : a + b = b + a",
     "docstring": "Commutativite de l'addition sur les naturels.",
     "file": "Mathlib/Data/Nat/Defs.lean", "line": 42, "type_truncated": False},
    {"name": "Nat.add_assoc", "kind": "theorem", "type": "(a b c : Nat) : a + b + c = a + (b + c)",
     "docstring": "Associativite de l'addition.",
     "file": "Mathlib/Data/Nat/Defs.lean", "line": 50, "type_truncated": False},
    {"name": "Finset.sum_comm", "kind": "theorem", "type": "(s : Finset α) : ∑ x in s, f x = ∑ x in s, f x",
     "docstring": "La somme sur un ensemble fini ne depend pas de l'ordre.",
     "file": "Mathlib/Algebra/BigOperators/Group/Finset.lean", "line": 120,
     "type_truncated": False},
]


def test_search_finds_an_exact_name(tmp_path: Path):
    index = index_mod.MathlibIndex(RECORDS)
    results = index.search("Nat.add_comm")
    assert results
    assert results[0]["name"] == "Nat.add_comm"
    assert "a + b = b + a" in results[0]["type"]


def test_search_orders_exact_before_prefix_and_substring(tmp_path: Path):
    index = index_mod.MathlibIndex(RECORDS)
    names = [record["name"] for record in index.search("Nat.add", limit=10)]
    assert names[0] == "Nat.add_assoc"
    assert "Nat.add_comm" in names


def test_search_matches_the_docstring(tmp_path: Path):
    index = index_mod.MathlibIndex(RECORDS)
    results = index.search("ensemble fini")
    assert [record["name"] for record in results] == ["Finset.sum_comm"]


def test_get_returns_the_declaration(tmp_path: Path):
    index = index_mod.MathlibIndex(RECORDS)
    assert index.get("Nat.add_assoc")["file"].endswith("Defs.lean")
    assert index.get("Nat.unknown") is None


def test_search_honours_the_limit(tmp_path: Path):
    index = index_mod.MathlibIndex(RECORDS)
    assert len(index.search("Nat", limit=2)) == 2
    assert index.search("") == []


def test_missing_index_is_named_not_silent(tmp_path: Path):
    absent = tmp_path / "absent.jsonl"
    with pytest.raises(index_mod.MathlibIndexError) as error:
        index_mod.load_records(absent)
    message = str(error.value)
    assert "absent" in message
    assert "mathlib_decl_index.py" in message


def test_empty_index_is_an_error_not_an_empty_result(tmp_path: Path):
    empty = tmp_path / "empty.jsonl"
    empty.write_text("", encoding="utf-8")
    with pytest.raises(index_mod.MathlibIndexError):
        index_mod.load_records(empty)


def test_consultation_module_imports_no_network_module():
    source = (PROVER_DIR / "mathlib_index.py").read_text(encoding="utf-8")
    tree = ast.parse(source)
    imported = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imported.update(alias.name.split(".")[0] for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module:
            imported.add(node.module.split(".")[0])
    assert not (imported & {"socket", "urllib", "requests", "http", "subprocess"})


# --------------------------------------------------------------------------
# 3. Arbre Mathlib reel (si present sur la machine)
# --------------------------------------------------------------------------

def _real_mathlib_root() -> Path | None:
    """Racine Mathlib reelle : variable d'environnement, puis clones connus."""
    env = os.environ.get("MATHLIB_ROOT")
    if env and Path(env).is_dir():
        return Path(env)
    relatives = [
        Path("MyIA.AI.Notebooks/GameTheory/game_theory_lean/.lake/packages/mathlib"),
        Path("CoursIA/MyIA.AI.Notebooks/GameTheory/game_theory_lean/.lake/packages/mathlib"),
    ]
    bases = [REPO_ROOT, REPO_ROOT.parent]
    # Les clones voisins de la machine (D:/CoursIA*) sont des candidats
    # plausibles : c'est la que le lac est materialise, pas dans le clone
    # de travail.
    for drive_letter in ("D:/", "C:/"):
        try:
            bases.extend(sorted(Path(drive_letter).glob("CoursIA*")))
        except OSError:
            continue
    for base in bases:
        for relative in relatives:
            candidate = base / relative
            if candidate.is_dir():
                return candidate
    return None


def test_real_mathlib_returns_a_known_lemma_without_network(tmp_path: Path):
    """Le critere de la tranche : un lemme connu est rendu, hors reseau.

    La construction porte sur le sous-arbre `Mathlib/Data/Nat` (quelques
    dizaines de fichiers) : le lemme cherche doit y etre, avec sa
    docstring. Sans arbre Mathlib sur la machine, le test est **saute** --
    la mesure de reference est dans le corps de la PR.
    """
    root = _real_mathlib_root()
    if root is None:
        pytest.skip("aucun arbre Mathlib local (MATHLIB_ROOT non pose)")
    out = tmp_path / "index.jsonl"
    builder.build_index(root / "Mathlib" / "Data" / "Nat", out)
    index = index_mod.MathlibIndex(index_mod.load_records(out))
    results = index.search("Nat.cast_ofNat", limit=5)
    assert results, "Nat.cast_ofNat absent de l'index local"
    assert results[0]["name"] == "Nat.cast_ofNat"
    assert results[0]["docstring"], "docstring vide pour un lemme documente"
    assert results[0]["file"].endswith(".lean")
    assert len(index) > 1000, "sous-arbre Nat trop petit pour etre la bonne source"
