"""Tests for standalone notebook execution attestations."""

import sys
from pathlib import Path


sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from execution_signature import (  # noqa: E402
    LEGACY_SCHEMA_VERSION,
    OUTPUTS_PERIMEES,
    SCHEMA_VERSION,
    SIGNATURE_ILLISIBLE,
    SIGNATURE_KEY,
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


def test_schema_2_records_reason_and_output_fingerprint():
    notebook = _notebook()
    signature = stamp(
        notebook,
        {"python": "3.13.13"},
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
