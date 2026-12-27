"""Regression tests for the native-both registry scanner."""

import importlib.util
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "scan_native_both_drift.py"
SPEC = importlib.util.spec_from_file_location("scan_native_both_drift", SCRIPT)
scanner = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(scanner)


def test_classify_accepts_mapping_known_differences():
    entry = {
        "parity_level": "semantic",
        "bridge_verdict": "SOTA-OK",
        "bridge_verdict_reason": "The implementations are written from scratch.",
        "known_differences": [
            "A regular string.",
            {"Timing measurements differ": "bridge overhead applies"},
        ],
    }

    category, python_libs, csharp_libs, solver_free = scanner.classify(entry)

    assert category == "AMBIGUOUS"
    assert python_libs == []
    assert csharp_libs == []
    assert solver_free is False


def test_classify_detects_package_at_start_of_later_list_item():
    entry = {
        "parity_level": "semantic",
        "bridge_verdict": "SOTA-OK",
        "bridge_verdict_reason": "",
        "known_differences": ["First entry has no library.", "sympy is the Python witness."],
    }

    category, python_libs, csharp_libs, solver_free = scanner.classify(entry)

    assert category == "AMBIGUOUS"
    assert python_libs == ["sympy"]
    assert csharp_libs == []
    assert solver_free is False


def test_detect_libs_uses_package_boundaries():
    python_libs, csharp_libs = scanner.detect_libs(
        "The standard library is used; accord is a column name."
    )

    assert python_libs == []
    assert csharp_libs == []


def test_detect_libs_finds_exact_package_name():
    python_libs, csharp_libs = scanner.detect_libs("Uses sympy as an external witness.")

    assert python_libs == ["sympy"]
    assert csharp_libs == []


def test_detect_libs_finds_package_names_with_punctuation():
    python_libs, csharp_libs = scanner.detect_libs(
        "Uses cvxpy, scipy.optimize, and the Accord.MachineLearning namespace."
    )

    assert python_libs == ["cvxpy", "scipy.optimize"]
    assert csharp_libs == ["Accord.MachineLearning"]
