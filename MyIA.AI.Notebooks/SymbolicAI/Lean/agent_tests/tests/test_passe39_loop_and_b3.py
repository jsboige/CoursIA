"""#1453 passe 40 : detecteur de boucle sur arguments complets, et B3 sans IndexError.

Deux defauts mesurables de la passe 39 (trace folk discounted) :

* le detecteur de boucle hachait ``args_key`` TRONQUE a 80 caracteres
  (``new_content[:80]``, ``content[:80]``, ``replacement[:80]``) : deux
  textes distincts partageant un long prefixe etaient declares « 3x avec
  les memes arguments » et bloques ;
* ``CoordinatorTools.try_constructive_existential`` levait ``IndexError: no
  such group`` sur le motif 3 (``∃ x, P``, type infere, deux groupes) —
  ``tools.py:3277`` dans la trace, a t+91 s — et ``type_name.strip().split()
  [0]`` levait sur un type vide.

Les tests rejouent les deux cas hors ligne, sans pile LLM ni lake.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from prover.lean_utils import find_real_sorry_lines  # noqa: E402
from prover.state import ProofState, SorryContext  # noqa: E402
from prover.tools import CoordinatorTools, TacticTools  # noqa: E402

ONE_SORRY = "theorem t : True := by\n  sorry\n"


def _pad(body: str) -> str:
    head = "\n".join(f"-- comment line {i}" for i in range(50))
    tail = "\n".join(f"-- trailing line {i}" for i in range(50))
    return head + "\n" + body + tail + "\n"


def _tools_on_disk(tmp_path, body: str):
    fake = tmp_path / "Fake.lean"
    fake.write_text(body, encoding="utf-8")
    anchor = find_real_sorry_lines(body)[0]
    state = ProofState(theorem_statement="t")
    sctx = SorryContext(filepath=str(fake), sorry_line=anchor,
                        indentation=2, indent_str="  ", full_file=body)
    return fake, anchor, TacticTools(state, str(fake), sctx)


# ── detecteur de boucle : arguments complets ────────────────────────────────

def test_replace_sorry_texts_differing_after_char_80_are_not_a_loop(tmp_path):
    fake, anchor, tt = _tools_on_disk(tmp_path, _pad(ONE_SORRY))
    original = fake.read_text(encoding="utf-8")

    for i in range(3):
        fake.write_text(original, encoding="utf-8")
        replacement = "exact True.intro -- " + "x" * 70 + f" {i}"
        result = tt.file_replace_sorry(anchor, replacement, build_check=False)
        assert "LOOP_DETECTED" not in result, f"call {i} blocked: {result[:200]}"


def test_three_identical_replace_sorry_calls_still_trigger_the_loop(tmp_path):
    fake, anchor, tt = _tools_on_disk(tmp_path, _pad(ONE_SORRY))
    original = fake.read_text(encoding="utf-8")
    replacement = "exact True.intro -- " + "x" * 70 + " same"

    results = []
    for _ in range(3):
        fake.write_text(original, encoding="utf-8")
        results.append(tt.file_replace_sorry(anchor, replacement,
                                             build_check=False))

    assert "LOOP_DETECTED" not in results[0]
    assert "LOOP_DETECTED" not in results[1]
    assert "LOOP_DETECTED" in results[2]


def test_insert_lines_contents_differing_after_char_80_are_not_a_loop(tmp_path):
    fake, _anchor, tt = _tools_on_disk(tmp_path, _pad(ONE_SORRY))
    original = fake.read_text(encoding="utf-8")

    for i in range(3):
        fake.write_text(original, encoding="utf-8")
        content = ("lemma helper : True := by\n  trivial -- "
                   + "x" * 70 + f" {i}")
        result = tt.file_insert_lines(after_line=10, content=content,
                                      build_check=False)
        assert "LOOP_DETECTED" not in result, f"call {i} blocked: {result[:200]}"


def test_replace_lines_texts_differing_after_char_80_are_not_a_loop(tmp_path):
    fake, _anchor, tt = _tools_on_disk(tmp_path, _pad(ONE_SORRY))
    original = fake.read_text(encoding="utf-8")

    for i in range(3):
        fake.write_text(original, encoding="utf-8")
        new_content = "-- comment -- " + "x" * 70 + f" {i}"
        result = tt.file_replace_lines(10, 10, new_content, build_check=False)
        assert "LOOP_DETECTED" not in result, f"call {i} blocked: {result[:200]}"


def test_loop_detector_still_blocks_three_identical_full_args(tmp_path):
    _fake, _anchor, tt = _tools_on_disk(tmp_path, _pad(ONE_SORRY))
    key = "855:exact True.intro"

    assert tt._check_tool_loop("file_replace_sorry", key) is None
    assert tt._check_tool_loop("file_replace_sorry", key) is None
    assert "LOOP_DETECTED" in tt._check_tool_loop("file_replace_sorry", key)


# ── B3 : motif 3 sans type, et motifs 1/2 intacts ───────────────────────────

_B3_FILE = (
    "def witness : Nat := 0\n"
    "theorem witness_eq : witness = 0 := by\n"
    "  rfl\n"
)


def test_pattern_3_has_two_groups_and_b3_does_not_raise(tmp_path):
    """Documente la cause : le motif 3 n'a que deux groupes, m.group(3) levait."""
    patterns = [
        r"∃\s*(\w+)\s*:\s*(.+?)\s*,\s*(.+)",
        r"Exists\s+(\S+)\s+(.+)",
        r"∃\s*(\w+)\s*,\s*(.+)",
    ]
    m = re.search(patterns[2], "∃ x, x = x")
    assert m is not None and m.re.groups == 2

    f = tmp_path / "Fake.lean"
    f.write_text(_B3_FILE, encoding="utf-8")
    state = ProofState(theorem_statement="t", current_goal="∃ x, x = x")
    ct = CoordinatorTools(state, filepath=str(f), trace=None)

    result = ct.try_constructive_existential()

    assert "B3 constructive existential heuristic" in result
    assert "Variable: x" in result
    assert isinstance(state.b3_candidates, list) and state.b3_candidates


def test_pattern_1_with_type_still_parses(tmp_path):
    f = tmp_path / "Fake.lean"
    f.write_text(_B3_FILE, encoding="utf-8")
    state = ProofState(theorem_statement="t",
                       current_goal="∃ n : Nat, n = n")
    ct = CoordinatorTools(state, filepath=str(f), trace=None)

    result = ct.try_constructive_existential()

    assert "Type: Nat, Variable: n" in result
    # Le def `witness : Nat` est candidat constructeur pour le type Nat.
    assert "witness" in result


def test_pattern_2_exists_ascii_still_parses(tmp_path):
    f = tmp_path / "Fake.lean"
    f.write_text(_B3_FILE, encoding="utf-8")
    state = ProofState(theorem_statement="t",
                       current_goal="Exists Nat n = n")
    ct = CoordinatorTools(state, filepath=str(f), trace=None)

    result = ct.try_constructive_existential()

    assert "Type: Nat, Variable: _" in result
