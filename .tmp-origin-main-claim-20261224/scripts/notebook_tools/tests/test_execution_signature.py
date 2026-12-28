"""Tests for standalone notebook execution attestations."""

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from check_execution_signature import is_dotnet_notebook, stamp_notebook  # noqa: E402
from execution_signature import (  # noqa: E402
    LEGACY_SCHEMA_VERSION,
    OUTPUTS_PERIMEES,
    SCHEMA_VERSION,
    SIGNATURE_ILLISIBLE,
    SIGNATURE_KEY,
    SIGNATURE_PERIMEE,
    compute_signature,
    legacy_source_digest,
    source_digest,
    stamp,
    verify,
)


def _notebook() -> dict:
    return {
        "cells": [
            {
                "cell_type": "code",
                "execution_count": 1,
                "source": ["print('first')\n"],
                "outputs": [
                    {"output_type": "stream", "name": "stdout", "text": ["first\n"]}
                ],
            }
        ],
        "metadata": {
            "kernelspec": {"name": "python3", "display_name": "Python 3"}
        },
    }


def _notebook_with_unexecuted_cell() -> dict:
    notebook = _notebook()
    notebook["cells"].append(
        {
            "cell_type": "code",
            "execution_count": None,
            "source": ["print('draft')\n"],
            "outputs": [],
        }
    )
    return notebook


def test_schema_2_records_reason_and_output_fingerprint():
    notebook = _notebook()
    signature = stamp(
        notebook,
        {"dotnet_sdk": "10.0.204"},
        "2026-12-14T12:00:00Z",
        "Papermill rerun on the declared kernel",
    )

    assert signature["schema"] == SCHEMA_VERSION == 2
    assert signature["reason"] == "Papermill rerun on the declared kernel"
    assert signature["outputs_digest"].startswith("sha256:")
    assert verify(notebook) == []


def test_changed_output_is_detected_without_source_change():
    notebook = _notebook()
    stamp(notebook, {}, "2026-12-14T12:00:00Z", "test output drift")
    notebook["cells"][0]["outputs"][0]["text"] = ["changed\n"]

    assert OUTPUTS_PERIMEES in {finding["code"] for finding in verify(notebook)}


def test_schema_2_requires_nonempty_reason():
    notebook = _notebook()
    stamp(notebook, {}, "2026-12-14T12:00:00Z", "valid reason")
    notebook["metadata"][SIGNATURE_KEY].pop("reason")

    assert SIGNATURE_ILLISIBLE in {finding["code"] for finding in verify(notebook)}


def test_legacy_schema_1_remains_verifiable():
    notebook = _notebook()
    signature = stamp(notebook, {}, "2026-12-14T12:00:00Z")

    assert signature["schema"] == LEGACY_SCHEMA_VERSION == 1
    assert verify(notebook) == []


def test_dotnet_tool_versions_are_named_explicitly():
    notebook = _notebook()
    signature = stamp(
        notebook,
        {"dotnet_sdk": "10.0.204"},
        "2026-12-14T12:00:00Z",
        "scope .NET",
    )

    assert signature["dotnet_tool_versions"] == {"dotnet_sdk": "10.0.204"}
    assert "tool_versions" not in signature


def test_python_notebook_stamp_records_no_dotnet_versions(tmp_path):
    path = tmp_path / "python.ipynb"
    path.write_text(json.dumps(_notebook()), encoding="utf-8")

    signature = stamp_notebook(
        path, executed_at="2026-12-14T12:00:00Z", reason="attestation Python"
    )

    assert signature["dotnet_tool_versions"] == {}
    assert "tool_versions" not in signature


def test_dotnet_kernel_is_classified():
    assert is_dotnet_notebook({"metadata": {"kernelspec": {"name": ".net-csharp"}}})
    assert is_dotnet_notebook({"metadata": {"kernelspec": {"name": "dotnet-interactive"}}})
    assert not is_dotnet_notebook(_notebook())


def test_schema_2_detects_changed_unexecuted_cell_source():
    notebook = _notebook_with_unexecuted_cell()
    stamp(notebook, {}, "2026-12-14T12:00:00Z", "attestation avec cellule brouillon")

    notebook["cells"][1]["source"] = ["print('draft edited')\n"]

    assert SIGNATURE_PERIMEE in {finding["code"] for finding in verify(notebook)}


def test_schema_2_execution_state_is_part_of_digest():
    notebook = _notebook()
    before = source_digest(notebook)
    notebook["cells"][0]["execution_count"] = None

    assert source_digest(notebook) != before


def test_schema_1_keeps_legacy_digest_for_existing_signatures():
    notebook = _notebook_with_unexecuted_cell()
    signature = stamp(notebook, {}, "2026-12-14T12:00:00Z")

    assert signature["schema"] == LEGACY_SCHEMA_VERSION
    assert signature["source_digest"] == legacy_source_digest(notebook)
    assert signature["source_digest"] != source_digest(notebook)
    assert SIGNATURE_PERIMEE not in {finding["code"] for finding in verify(notebook)}


def test_schema_1_legacy_digest_ignores_unexecuted_cell_edit():
    notebook = _notebook_with_unexecuted_cell()
    stamp(notebook, {}, "2026-12-14T12:00:00Z")
    notebook["cells"][1]["source"] = ["print('draft edited')\n"]

    assert SIGNATURE_PERIMEE not in {finding["code"] for finding in verify(notebook)}


def test_papermill_end_time_with_offset_and_fraction_is_normalized(tmp_path):
    notebook = _notebook()
    notebook["metadata"]["papermill"] = {
        "end_time": "2026-12-14T11:19:56.761811+00:00"
    }
    path = tmp_path / "papermill.ipynb"
    path.write_text(json.dumps(notebook), encoding="utf-8")

    signature = stamp_notebook(path, reason="attestation Papermill")

    assert signature["executed_at"] == "2026-12-14T11:19:56Z"


def test_non_utc_offset_is_converted_to_utc():
    signature = compute_signature(
        _notebook(),
        executed_at="2026-12-14T12:19:56+01:00",
        reason="offset",
    )

    assert signature["executed_at"] == "2026-12-14T11:19:56Z"


@pytest.mark.parametrize("raw", ["2026-12-14T11:19:56", "pas-une-date"])
def test_unzoned_or_invalid_executed_at_is_rejected(tmp_path, raw):
    path = tmp_path / "rejected.ipynb"
    original = json.dumps(_notebook())
    path.write_text(original, encoding="utf-8")

    with pytest.raises(ValueError):
        stamp_notebook(path, executed_at=raw, reason="rejet")

    assert path.read_text(encoding="utf-8") == original
