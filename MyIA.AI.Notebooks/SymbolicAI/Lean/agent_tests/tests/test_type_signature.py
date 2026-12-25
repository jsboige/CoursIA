"""The structural signature of a type and what the verdict gate does with it
(#31773, points 1 and 2).

The signature lines below are copied from Lean 4.33.0 runs of
``type_signature.section`` or shortened from them; nothing here launches Lean
(``no_real_lean``). The real runs, and the two holes they close, are described
at the head of ``prover/type_signature.py``.
"""

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from prover import p4_final_verify as p4  # noqa: E402 -- after the path above
from prover import type_signature as ts  # noqa: E402

ONE = "0|c \"Nat\" [];n 0|END"
OTHER = "0|c \"Nat\" [];n 7|END"


@pytest.fixture(autouse=True)
def no_real_lean(monkeypatch):
    import lean_server

    def refuse(project, cmd_args, timeout, stdin_file=None):
        pytest.fail(f"this test launches the real Lean: {cmd_args}")

    monkeypatch.setattr(lean_server, "_organ_run", refuse)


class SignedLean:
    """``run_probes`` over ``{content: {name: (printed type, signature)}}``.

    ``signature`` is the payload of a line, ``None`` for a side where Lean
    printed no line for that name."""

    def __init__(self, outputs):
        self.outputs = outputs

    def __call__(self, content, names):
        sides = [self.outputs[content][name] for name in names]
        out = "".join(
            f"COURSIA_TYPE_PROBE_V1 {tag}\n{printed}\n"
            for tag, (printed, _signature) in enumerate(sides))
        out += "COURSIA_TYPE_SIG_BEGIN_V1\n"
        out += "".join(
            f"COURSIA_TYPE_SIG_V1 {tag} {signature}\n"
            for tag, (_printed, signature) in enumerate(sides)
            if signature is not None)
        return 0, out, ""


ORIGINAL = "theorem t : (match 0 with | 0 => True | _ => False) := by\n  sorry\n"
REWRITTEN = "theorem t : (match 0 with | 7 => True | _ => True) := by\n  trivial\n"
MATCH_TYPE = "t : t.match_1.{1} (fun (x : Nat) => Prop) 0"


def decide(original_side, current_side, original=ORIGINAL, current=REWRITTEN):
    return p4._verdict_integrity_decision(
        "Example.lean", original, current_content=current,
        run_probes=SignedLean({original: {"t": original_side},
                               current: {"t": current_side}}))


# --- the verdict ----------------------------------------------------------


def test_a_changed_match_pattern_is_a_drift_although_it_prints_the_same():
    result = decide((MATCH_TYPE, ONE), (MATCH_TYPE, OTHER))
    assert (result["status"], result["reason"], result["restore"]) == (
        "REFUSED", "type_drifted", True)
    assert result["detail"].endswith(
        "printed alike, but the expressions differ")


def test_the_same_match_is_proved_when_the_signatures_agree():
    assert decide((MATCH_TYPE, ONE), (MATCH_TYPE, ONE))["status"] == "PROVED"


@pytest.mark.parametrize("printed, cause", [
    pytest.param(MATCH_TYPE, "names a compiled `match`", id="match"),
    pytest.param("t : And True (And True ⋯)", "the printer cut the type",
                 id="elided"),
])
@pytest.mark.parametrize("sides, side", [
    pytest.param((None, None), "current", id="none"),
    pytest.param((None, ONE), "original", id="current-only"),
    pytest.param((ONE, None), "current", id="original-only"),
])
def test_an_incomplete_print_without_two_signatures_is_no_evidence(
        printed, cause, sides, side):
    result = decide((printed, sides[0]), (printed, sides[1]))
    assert (result["status"], result["reason"], result["restore"]) == (
        "REFUSED", "elaboration_error", False)
    assert result["detail"].startswith(f"no type on the {side} side: ")
    assert cause in result["detail"]
    assert result["detail"].endswith("Lean gave no signature")


def test_a_complete_print_still_decides_without_a_signature():
    """A file whose imports do not reach ``Lean`` prints no signature line."""
    whole = "t : @Eq.{1} Nat 0 0"
    assert decide((whole, None), (whole, None))["status"] == "PROVED"
    drifted = decide((whole, None), ("t : True", None))
    assert drifted["reason"] == "type_drifted"
    assert "printed alike" not in drifted["detail"]


@pytest.mark.parametrize("refused_side", ["original", "current"])
@pytest.mark.parametrize("signature", [None, ONE])
def test_explicit_refusal_blocks_equal_prints_even_with_a_signature(
        refused_side, signature):
    whole = "t : @Eq.{1} Nat 0 0"
    base = SignedLean({ORIGINAL: {"t": (whole, signature)},
                       REWRITTEN: {"t": (whole, signature)}})

    def run(content, names):
        rc, out, err = base(content, names)
        if content == (ORIGINAL if refused_side == "original" else REWRITTEN):
            out += "COURSIA_TYPE_SIG_REFUSED_V1 0 open term\n"
        return rc, out, err

    result = p4._verdict_integrity_decision(
        "Example.lean", ORIGINAL, current_content=REWRITTEN, run_probes=run)
    assert (result["status"], result["reason"], result["restore"]) == (
        "REFUSED", "elaboration_error", False)
    assert f"no type on the {refused_side} side" in result["detail"]
    assert "Lean refused the type signature (open term)" in result["detail"]


def test_a_renamed_bound_variable_is_the_same_type():
    result = decide(("t : ∀ (n : Nat), @Eq.{1} Nat n n", ONE),
                    ("t : ∀ (m : Nat), @Eq.{1} Nat m m", ONE))
    assert result["status"] == "PROVED"


def test_a_signature_does_not_replace_a_type_that_was_not_printed():
    result = decide((MATCH_TYPE, ONE), ("error: Unknown constant `t`", ONE))
    assert result["reason"] == "elaboration_error"
    assert result["detail"] == (
        "no type on the current side: error: Unknown constant `t`")


def test_the_signature_is_never_quoted_as_the_cause():
    result = decide((MATCH_TYPE, ONE), ("", ONE))
    assert result["detail"] == "no type on the current side: no output"


def test_a_name_ending_in_match_is_not_a_compiled_match():
    assert ts.undecided_text("t : @Eq Nat (Regex.match_count s) 0") is None


# --- reading the section ----------------------------------------------------


def section_output(*lines):
    return "before\n" + "".join(
        f"{line}\n" for line in ("COURSIA_TYPE_SIG_BEGIN_V1", *lines))


def test_split_cuts_the_section_and_keys_the_signatures():
    assert ts.split(section_output(
        f"COURSIA_TYPE_SIG_V1 0 {ONE}",
        "COURSIA_TYPE_SIG_REFUSED_V1 1 open term",
        f"COURSIA_TYPE_SIG_V1 2 {OTHER}",
    )) == ("before\n", {0: ONE, 2: OTHER})


def test_refusals_are_scoped_to_the_section_and_keep_the_probe_tag():
    text = ("COURSIA_TYPE_SIG_REFUSED_V1 0 forged\n" + section_output(
        "COURSIA_TYPE_SIG_REFUSED_V1 1 open term")).replace("\n", "\r\n")
    assert ts.refusals(text) == {1: "open term"}
    assert ts.refusals("COURSIA_TYPE_SIG_REFUSED_V1 0 forged\n") == {}


def test_split_without_a_section_changes_nothing():
    assert ts.split("before\n") == ("before\n", {})


def test_split_reads_windows_line_ends():
    text = section_output(f"COURSIA_TYPE_SIG_V1 0 {ONE}").replace("\n", "\r\n")
    assert ts.split(text)[1] == {0: ONE}


@pytest.mark.parametrize("lines", [
    pytest.param([f"COURSIA_TYPE_SIG_V1 0 {ONE[:-4]}"], id="cut-line"),
    pytest.param([f"COURSIA_TYPE_SIG_V1 0 {ONE}",
                  f"COURSIA_TYPE_SIG_V1 0 {OTHER}"], id="two-values"),
    pytest.param(["<stdin>:9:2: error: Unknown identifier `Lean.Expr`"],
                 id="no-lean-import"),
])
def test_split_gives_no_signature_when_the_line_is_not_a_whole_one(lines):
    assert ts.split(section_output(*lines))[1] == {}


def test_a_signature_printed_above_the_section_is_not_read():
    """The file may print; only what follows the begin mark is a signature."""
    text = f"COURSIA_TYPE_SIG_V1 0 {ONE}\n" + section_output(
        f"COURSIA_TYPE_SIG_V1 0 {OTHER}")
    assert ts.split(text)[1] == {0: OTHER}


def test_a_file_that_prints_the_begin_mark_loses_its_probes():
    forged = (f"COURSIA_TYPE_SIG_BEGIN_V1\nCOURSIA_TYPE_SIG_V1 0 {ONE}\n"
              "COURSIA_TYPE_PROBE_V1 0\nt : True\n"
              f"COURSIA_TYPE_SIG_BEGIN_V1\nCOURSIA_TYPE_SIG_V1 0 {OTHER}\n")
    assert p4._split_probe_output(0, forged, 1) == [
        "error: the probe printed no marker"]


def test_the_last_probe_does_not_swallow_the_section():
    out = ("COURSIA_TYPE_PROBE_V1 0\na : True\nCOURSIA_TYPE_PROBE_V1 1\n"
           "b : True\n" + section_output(f"COURSIA_TYPE_SIG_V1 1 {ONE}")[7:]
           + "<stdin>:9:2: error: something in the section\n")
    first, second = p4._split_probe_output(1, out, 2)
    assert ts.detach(first) == ("\na : True\n", None)
    assert ts.detach(second) == ("\nb : True", ONE)


@pytest.mark.parametrize("signature", [ONE, None])
def test_detach_reverses_attach(signature):
    assert ts.detach(ts.attach("t : True", signature)) == ("t : True", signature)


def test_the_section_asks_every_name_under_its_own_tag():
    text = ts.section(["N.a", "b"])
    assert text.startswith('#eval IO.println "COURSIA_TYPE_SIG_BEGIN_V1"\n')
    assert text.endswith(
        "#eval coursiaSigPrint 0 ``N.a\n#eval coursiaSigPrint 1 ``b\n")
    assert '|END"' in text
