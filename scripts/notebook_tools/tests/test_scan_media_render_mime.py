"""Jupyter output MIME bundles must count only rendered media.

The fixtures mirror papermill/Jupyter output structures from the media
reproductions: ``execute_result`` text representations, multi-MIME
``display_data`` bundles, and textual ``stream`` output.
"""

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from scan_media_render import scan_notebook  # noqa: E402


# Valid 1x1 PNG payload (the scanner verifies the decoded media magic).
PNG_BASE64 = (
    "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJ"
    "AAAADUlEQVR42mNk+M9QDwADhgGAWjR9awAAAABJRU5ErkJggg=="
)


def _scan_output(tmp_path, output):
    repo = tmp_path
    notebook = repo / "output.ipynb"
    notebook.write_text(
        json.dumps(
            {
                "nbformat": 4,
                "nbformat_minor": 5,
                "metadata": {},
                "cells": [
                    {
                        "cell_type": "code",
                        "execution_count": 1,
                        "source": ["display(Image('generated.png'))"],
                        "outputs": [output],
                    }
                ],
            }
        ),
        encoding="utf-8",
    )
    return scan_notebook(notebook, repo)


def test_execute_result_text_plain_data_uri_is_not_rendered(tmp_path):
    data_uri = f"data:image/png;base64,{PNG_BASE64}"
    result = _scan_output(
        tmp_path,
        {
            "output_type": "execute_result",
            "execution_count": 1,
            "metadata": {},
            "data": {"text/plain": [repr(data_uri)]},
        },
    )

    assert result.data_uris == {}
    assert result.mimes_separated == {}
    assert result.verdict() == "NO_MEDIA_RENDERED"


def test_html_and_plain_representations_of_one_bundle_count_one_uri(tmp_path):
    data_uri = f"data:image/png;base64,{PNG_BASE64}"
    result = _scan_output(
        tmp_path,
        {
            "output_type": "display_data",
            "metadata": {},
            "data": {
                "text/html": f'<img src="{data_uri}">',
                "text/plain": [repr(data_uri)],
            },
        },
    )

    assert result.data_uris == {"image": 1}
    assert result.mimes_separated == {}
    assert result.verdict() == "MEDIA_RENDERED"


def test_image_mime_bundle_counts_mime_once_and_no_uri(tmp_path):
    result = _scan_output(
        tmp_path,
        {
            "output_type": "display_data",
            "metadata": {},
            "data": {
                "image/png": PNG_BASE64,
                "text/plain": "<IPython.core.display.Image object>",
            },
        },
    )

    assert result.data_uris == {}
    assert result.mimes_separated == {"image/png": 1}
    assert result.verdict() == "MEDIA_RENDERED"


def test_stream_data_uri_text_is_not_rendered_media(tmp_path):
    data_uri = f"data:image/png;base64,{PNG_BASE64}"
    result = _scan_output(
        tmp_path,
        {
            "output_type": "stream",
            "name": "stdout",
            "text": [data_uri + "\n"],
        },
    )

    assert result.data_uris == {}
    assert result.mimes_separated == {}
    assert result.verdict() == "NO_MEDIA_RENDERED"
