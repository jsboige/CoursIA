"""Tests des classifications et des erreurs de lecture du census QC."""

import io
import json
import sys
import tarfile
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from qc_canon_census import _read_blobs, census, classify  # noqa: E402


def _notebook(version, source="", execution_count=1):
    return {
        "metadata": {
            "kernelspec": {"name": "python3"},
            "language_info": {"name": "python", "version": version},
        },
        "cells": [
            {
                "cell_type": "code",
                "source": source,
                "execution_count": execution_count,
                "outputs": [],
            }
        ],
    }


def test_canon_notebook_is_not_off_canon():
    row = classify("canon.ipynb", _notebook("3.13.2", "import QuantConnect"))
    assert row["hors_canon"] is False
    assert row["version_absente"] is False
    assert row["qc"] is True


def test_off_canon_quantbook_is_qc():
    row = classify("quantbook.ipynb", _notebook("3.11.14", "qb = QuantBook()"))
    assert row["hors_canon"] is True
    assert row["qc"] is True
    assert row["a"] is True
    assert row["b"] is True


def test_off_canon_without_quantbook_is_not_qc():
    row = classify("plain.ipynb", _notebook("3.11.14", "print('bonjour')"))
    assert row["hors_canon"] is True
    assert row["qc"] is False


def test_missing_version_is_unknown_and_off_canon():
    row = classify("unknown.ipynb", _notebook(None))
    assert row["version"] is None
    assert row["version_absente"] is True
    assert row["hors_canon"] is True


def test_census_keeps_qc_distribution_separate_and_reports_unreadable(monkeypatch):
    documents = {
        "canon.ipynb": _notebook("3.13.2"),
        "qc-a.ipynb": _notebook("3.11.14", "QuantBook()"),
        "qc-b.ipynb": _notebook("3.10.0", "import QuantConnect", execution_count=None),
        "plain.ipynb": _notebook("3.11.0"),
        "unknown.ipynb": _notebook(None, "AlgorithmImports"),
    }
    bodies = {
        path: json.dumps(doc) for path, doc in documents.items()
    }
    bodies["broken.ipynb"] = "{ceci n'est pas du JSON"
    monkeypatch.setattr(
        "qc_canon_census._list_notebooks", lambda ref, root: sorted(bodies)
    )
    monkeypatch.setattr(
        "qc_canon_census._read_blobs", lambda ref, paths: bodies
    )

    result = census("fixture", None)

    assert result["carnets"] == 5
    assert result["hors_canon"] == 4
    assert result["hors_canon_qc"] == 3
    assert result["inlisible"] == ["broken.ipynb"]
    assert result["versions_qc"] == {
        "3.11.14": 1,
        "3.10.0": 1,
        "(absente)": 1,
    }
    assert result["versions"] == {
        "3.11.14": 1,
        "3.10.0": 1,
        "(absente)": 1,
        "3.13.2": 1,
        "3.11.0": 1,
    }
    assert result["sans_execution"] == 1
    assert result["qc_sans_execution"] == 1
    assert sum(result["versions_qc"].values()) == result["hors_canon_qc"]


class _FailedArchive:
    """Flux git archive complet mais commande en echec : le code tranche."""

    def __init__(self):
        stdout = io.BytesIO()
        with tarfile.open(fileobj=stdout, mode="w"):
            pass
        self.stdout = io.BytesIO(stdout.getvalue())
        self.stderr = io.BytesIO(b"fatal: not a valid object name")

    def wait(self, timeout):
        return 128


def test_archive_failure_is_not_reported_as_empty_census(monkeypatch):
    monkeypatch.setattr(
        "qc_canon_census.subprocess.Popen", lambda *args, **kwargs: _FailedArchive()
    )
    with pytest.raises(RuntimeError, match="code 128.*not a valid object"):
        _read_blobs("ref-inexistante", ["carnet.ipynb"])
