"""Tests for scripts/notebook_tools/scan_media_render.py — media-render scan
(#10996) with the 5 measured predicate blind spots corrected (lecon L965:
29/30 false positives on the real corpus; the 5th blind spot measured on
mesurer-la-derive-dun-copilot).

Covers pure functions (scan_notebook verdicts) against synthetic notebooks
for each blind spot, plus a regression test over the 30 real notebooks of the
#10996 triage: the enriched predicate must flag none of them (the triage
concluded 29 FAUX POSITIFS + 1 REPARABLE, all carrying committed media or
widgets/import-only).
"""

import base64
import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from scan_media_render import (  # noqa: E402
    discover_tracked_notebooks,
    scan_notebook,
)

REPO = Path(__file__).resolve().parent.parent.parent.parent

# CLIQUET du controle positif `test_triage_30_legacy_still_flags_them`.
#
# Nombre de notebooks du tri #10996 encore signales par le predicat LEGACY.
# Il BAISSE a mesure que les tranches reparent les notebooks (une sortie
# `audio/*` apparait dans le JSON -> legacy cesse legitimement de signaler) :
#
#   30  au tri initial (#10996)
#   21  apres tranche B (#11166, 9 notebooks republies via audio_helpers.py)
#
# Le test assert `flagged <= CEILING` : il rougit quand le compte REMONTE
# (regression reelle), jamais quand il baisse (reparation reussie). Abaisser
# cette valeur est facultatif et se fait en nommant la tranche ; la RELEVER
# est interdit sans diagnostic — c'est le signal, pas le bruit.
LEGACY_FLAGGED_CEILING = 21

# Les 30 notebooks du tri #10996 (tranches A/B/C/D) — chemins exacts verifies
# sur main au tri (issuecomments 5299344909, 5299156801, 5299386143, 5299391278).
TRIAGE_30 = [
    # Tranche A — Audio/01-Foundation + 02-Advanced (10)
    "MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-1-OpenAI-TTS-Intro-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-2-OpenAI-Whisper-STT-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-4-Whisper-Local-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-5-TTS-Local-ONNX-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-01-TTS-Expressif-Controle-Emotion-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-02-Clonage-Vocal-Zero-Shot-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-03-Generation-Musicale-Autoregressive-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-05-Multi-Model-TTS-Gateway-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-06-MIDI-Generation-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-08-Expressive-TTS-Python.ipynb",
    # Tranche B — Audio/04-Applications (9)
    "MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-01-Educational-Audio-Content-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-11-Generation-TTS-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-12-Compilation-Audio-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-13-Audiobook-Agentique-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-02-Transcription-Pipeline-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-04-Audio-Video-Sync-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-05-LiveCoding-LLM-Music-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-06-Audiobook-Pipeline-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Voix/Audio-04-09-Voice-Casting-Python.ipynb",
    # Tranche C — Image + Video (4)
    "MyIA.AI.Notebooks/GenAI/Image/04-Applications/Image-04-1-Educational-Content-Generation-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Image/04-Applications/Image-04-3-Production-Integration-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-5-Video-Audio-Conjoint-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-09-Text-to-Song-Multilingue-Python.ipynb",
    # Tranche D — hors serie media (7)
    "MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-2-Docker-Services-Management-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/PostTraining/PT-06-eval_comparative-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/PostTraining/PT-11a-grpo_rlvr-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-10-NotebookMaker-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-10a-NotebookMaker-Batch-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-10b-NotebookMaker-Batch-Parameterized-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-13-Createur-Mail-Personnalise-Python.ipynb",
]


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _nb(code_sources, outputs_by_cell=None):
    """Notebook dict: code cells from code_sources, optional per-cell outputs."""
    outputs_by_cell = outputs_by_cell or {}
    cells = []
    for i, src in enumerate(code_sources):
        cells.append({
            "cell_type": "code",
            "execution_count": i + 1,
            "source": [src] if isinstance(src, str) else src,
            "outputs": outputs_by_cell.get(i, []),
        })
    return {"nbformat": 4, "nbformat_minor": 5, "metadata": {}, "cells": cells}


def _html_output(html):
    return {"data": {"text/html": html}, "metadata": {}, "output_type": "display_data"}


def _write_nb(tmp_path, code_sources, outputs_by_cell=None, name="nb.ipynb"):
    p = tmp_path / name
    p.write_text(json.dumps(_nb(code_sources, outputs_by_cell)), encoding="utf-8")
    return p

# Data-URIs reels (payloads COMPLETS) : la justesse verifie le magic binaire, un
# payload tronque (ex. "UklGRg==" = RIFF 6 octets) ne compte plus comme media.
PNG_1PX = "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR42mNk+M9QDwADhgGAWjR9awAAAABJRU5ErkJggg=="
WAV_MINIMAL = "UklGRiQAAABXQVZFZm10IBAAAAABAAEAQB8AAIA+AAACABAAZGF0YQAAAAA="


# ---------------------------------------------------------------------------
# Angle mort 1 : data-URI media dans text/html
# ---------------------------------------------------------------------------

def test_data_uri_in_html_counts_as_rendered(tmp_path):
    nb = _write_nb(
        tmp_path,
        ["audio = Audio(data, rate=22050)", "display(audio)"],
        outputs_by_cell={
            1: [_html_output(f'<audio><source src="data:audio/wav;base64,{WAV_MINIMAL}"></audio>')],
        },
    )
    r = scan_notebook(nb, tmp_path)
    assert r.data_uris == {"audio": 1}
    assert r.verdict() == "MEDIA_RENDERED"
    assert r.verdict(legacy=True) == "NO_MEDIA_RENDERED"  # l'ancien predicat ratait le data-URI


def test_data_uri_image_in_html(tmp_path):
    nb = _write_nb(
        tmp_path,
        ["display(Image('x.png'))"],
        outputs_by_cell={
            0: [_html_output(f'<img src="data:image/png;base64,{PNG_1PX}">')],
        },
    )
    r = scan_notebook(nb, tmp_path)
    assert r.data_uris == {"image": 1}
    assert r.verdict() == "MEDIA_RENDERED"


def test_plain_html_without_data_uri_is_not_media(tmp_path):
    nb = _write_nb(
        tmp_path,
        ["display(HTML('<b>Hello</b>'))"],
        outputs_by_cell={0: [_html_output("<b>Hello</b>")]},
    )
    r = scan_notebook(nb, tmp_path)
    assert r.data_uris == {}
    # display(HTML(...)) n'est pas une primitive media : aucun appel media.
    assert r.verdict() == "NO_MEDIA_PRIMITIVE"


def test_data_uri_in_text_plain_only_is_not_rendered(tmp_path):
    nb = _write_nb(
        tmp_path,
        ["display(Image('x.png'))"],
        outputs_by_cell={
            0: [{
                "data": {"text/plain": f"data:image/png;base64,{PNG_1PX}"},
                "metadata": {},
                "output_type": "display_data",
            }],
        },
    )
    r = scan_notebook(nb, tmp_path)
    assert r.data_uris == {}
    assert r.verdict() == "NO_MEDIA_RENDERED"


def test_data_uri_shared_by_html_and_text_plain_counted_once(tmp_path):
    nb = _write_nb(
        tmp_path,
        ["display(Image('x.png'))"],
        outputs_by_cell={
            0: [{
                "data": {
                    "text/html": f'<img src="data:image/png;base64,{PNG_1PX}">',
                    "text/plain": f"data:image/png;base64,{PNG_1PX}",
                },
                "metadata": {},
                "output_type": "display_data",
            }],
        },
    )
    r = scan_notebook(nb, tmp_path)
    assert r.data_uris == {"image": 1}


def test_separated_media_mime_is_still_counted_with_text_plain(tmp_path):
    nb = _write_nb(
        tmp_path,
        ["display(Image('x.png'))"],
        outputs_by_cell={
            0: [{
                "data": {
                    "image/png": [PNG_1PX],
                    "text/plain": f"data:image/png;base64,{PNG_1PX}",
                },
                "metadata": {},
                "output_type": "display_data",
            }],
        },
    )
    r = scan_notebook(nb, tmp_path)
    assert r.data_uris == {}
    assert r.mimes_separated == {"image/png": 1}
    assert r.verdict() == "MEDIA_RENDERED"


# ---------------------------------------------------------------------------
# Justesse (c.109, #10985) : un data-URI ne compte que si le payload decode en
# un media reel (magic binaire verifie). Mesure : 0 data-URI avec src= vs 175
# verifiables par magic dans GenAI (format papermill : pas d'attribut src).
# ---------------------------------------------------------------------------

def test_data_uri_without_src_counts(tmp_path):
    """Format reel committe par papermill : data-URI SANS attribut src. La
    detection doit le trouver, l'ancienne regex `src="data:` ne le voyait pas."""
    nb = _write_nb(
        tmp_path,
        ["display(audio)"],
        outputs_by_cell={
            0: [_html_output(f'<audio controls>data:audio/wav;base64,{WAV_MINIMAL}</audio>')],
        },
    )
    r = scan_notebook(nb, tmp_path)
    assert r.data_uris == {"audio": 1}
    assert r.verdict() == "MEDIA_RENDERED"


def test_data_uri_invalid_payload_not_counted(tmp_path):
    """Un data-URI dont le payload ne decode pas en un media reel (magic absent)
    ne compte pas comme media rendu — le predicat refuse les donnees tronquees."""
    junk = base64.b64encode(b"\x00" * 40).decode()
    nb = _write_nb(
        tmp_path,
        ["display(Image('x.png'))"],
        outputs_by_cell={0: [_html_output(f'<img src="data:image/png;base64,{junk}">')]},
    )
    r = scan_notebook(nb, tmp_path)
    assert r.data_uris == {}
    assert r.verdict() == "NO_MEDIA_RENDERED"  # primitive appelee, aucun media valide


def test_verify_media_payload_magics():
    """Magic binaires reconnus, payloads invalides rejetes (unitaire)."""
    from scan_media_render import _verify_media_payload

    # formats reels
    assert _verify_media_payload(PNG_1PX) == "image"
    assert _verify_media_payload(WAV_MINIMAL) == "audio"            # RIFF + WAVE
    assert _verify_media_payload(
        base64.b64encode(b"RIFF\x00\x00\x00\x04WEBP" + b"\x00" * 16).decode()
    ) == "image"                                                      # RIFF + WEBP
    assert _verify_media_payload(
        base64.b64encode(b"\xff\xd8\xff\xe0\x00\x10JFIF\x00\x01\x01\x00\x00").decode()
    ) == "image"                                                      # JPEG
    assert _verify_media_payload(
        base64.b64encode(b"\x89PNG\r\n\x1a\n" + b"\x00" * 12).decode()
    ) == "image"                                                      # PNG (padding)
    assert _verify_media_payload(
        base64.b64encode(b"\xff\xfb\x90\x00" + b"\x00" * 12).decode()
    ) == "audio"                                                      # MP3 frame sync
    assert _verify_media_payload(
        base64.b64encode(b"\x00\x00\x00\x18ftypisom\x00\x00\x00\x00isom").decode()
    ) == "video"                                                      # MP4 (ftyp)

    # payloads invalides / trop courts
    assert _verify_media_payload(
        base64.b64encode(b"\x00\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c\x0d\x0e\x0f").decode()
    ) is None
    assert _verify_media_payload(base64.b64encode(b"RIFF").decode()) is None   # 4 octets < 12
    assert _verify_media_payload("") is None
    assert _verify_media_payload("@@not-base64@@") is None


# ---------------------------------------------------------------------------
# Angle mort 2 : imports comptes comme appels
# ---------------------------------------------------------------------------

def test_import_only_not_flagged(tmp_path):
    nb = _write_nb(
        tmp_path,
        ["from IPython.display import Audio, display", "transcript = model.transcribe('x.mp3')"],
    )
    r = scan_notebook(nb, tmp_path)
    assert r.primitive_calls == []          # le import ne compte pas comme appel
    assert r.legacy_primitive is True       # mais l'ancien predicat le comptait
    assert r.verdict() == "NO_MEDIA_PRIMITIVE"


def test_import_then_real_call(tmp_path):
    nb = _write_nb(
        tmp_path,
        ["from IPython.display import Audio, display", "display(Audio('x.wav'))"],
        outputs_by_cell={1: [_html_output(f'<audio src="data:audio/wav;base64,{WAV_MINIMAL}">')]},
    )
    r = scan_notebook(nb, tmp_path)
    assert r.primitive_calls == ["display(Audio/Image/Video)"]
    assert r.verdict() == "MEDIA_RENDERED"


@pytest.mark.parametrize(("binding", "call"), [
    ("display_audio_bundle", "display_audio_bundle(audio_bytes)"),
    ("display_audio_file", "display_audio_file(kokoro_excerpt)"),
    ("display_audio_array", "display_audio_array(concat_data, concat_sr)"),
    ("display_audio_file as publish", "publish(kokoro_excerpt)"),
])
def test_audio_publisher_detects_loss_of_rendered_output(tmp_path, binding, call):
    # The Audio series imports the publishers during setup and calls them in later cells.
    sources = [f"from helpers.audio_helpers import (\n    {binding},\n)", call]
    output = _html_output(f'<audio src="data:audio/wav;base64,{WAV_MINIMAL}"></audio>')
    output["data"]["audio/wav"] = WAV_MINIMAL
    with_output = scan_notebook(_write_nb(tmp_path, sources, {1: [output]}), tmp_path)
    without_output = scan_notebook(_write_nb(tmp_path, sources), tmp_path)

    assert with_output.mimes_separated == {"audio/wav": 1}
    assert (with_output.verdict(), without_output.verdict()) == (
        "MEDIA_RENDERED", "NO_MEDIA_RENDERED",
    )
    assert with_output.primitive_calls == without_output.primitive_calls == [binding.split()[0]]
    assert with_output.verdict(legacy=True) == "NO_MEDIA_PRIMITIVE"
    assert without_output.verdict(legacy=True) == "NO_MEDIA_PRIMITIVE"


@pytest.mark.parametrize("sources", [
    ["from helpers.audio_helpers import display_audio_file"],
    ["from helpers.audio_helpers import display_audio_file", "# display_audio_file(path)"],
    ["from helpers.audio_helpers import display_audio_file", 'example = "display_audio_file(path)"'],
    ["def display_audio_file(path): return path", "display_audio_file(path)"],
    ["from other.audio_helpers import display_audio_file", "display_audio_file(path)"],
    ["from helpers.audio_helpers import display_audio_file", "other_module.display_audio_file(path)"],
    ["from helpers.audio_helpers import save_audio", "save_audio(samples, rate, path)"],
    ["from helpers.audio_helpers import display_audio_file", "%%bash\necho 'display_audio_file(path)'"],
    ["from helpers.audio_helpers import display_audio_file as publish",
     "publish = print", "publish(path)"],
    ["def setup():\n    from helpers.audio_helpers import display_audio_file as publish",
     "publish(path)"],
], ids=[
    "import-only", "comment", "string", "local-homonym",
    "other-import", "other-object", "non-publisher", "shell-cell",
    "reassigned-alias", "function-local-import",
])
def test_audio_publisher_requires_a_call_to_the_imported_helper(tmp_path, sources):
    result = scan_notebook(_write_nb(tmp_path, sources), tmp_path)
    assert result.primitive_calls == []
    assert result.verdict() == "NO_MEDIA_PRIMITIVE"


@pytest.mark.parametrize(("cells", "expected"), [
    pytest.param(
        ["[publish('x') for publish in [str]]"],
        "NO_MEDIA_PRIMITIVE", id="comprehension-local-call",
    ),
    pytest.param(
        ["[publish for publish in ['a']]", "publish('file.wav')"],
        "NO_MEDIA_RENDERED", id="comprehension-preserves-outer-alias",
    ),
    pytest.param(
        ["if True:\n    def publish(path): return path", "publish('file.wav')"],
        "NO_MEDIA_PRIMITIVE", id="definition-in-if",
    ),
    pytest.param(
        ["def demo():\n    def publish(path): return path\n    return publish('file.wav')", "demo()"],
        "NO_MEDIA_PRIMITIVE", id="nested-definition",
    ),
])
def test_audio_publisher_follows_python_scope(tmp_path, cells, expected):
    sources = ["from helpers.audio_helpers import display_audio_file as publish", *cells]
    assert scan_notebook(_write_nb(tmp_path, sources), tmp_path).verdict() == expected


def test_audio_publisher_ignores_non_python_notebook(tmp_path):
    nb = _nb(["from helpers.audio_helpers import display_audio_file", "display_audio_file(path)"])
    nb["metadata"]["language_info"] = {"name": "C#"}
    path = tmp_path / "example.ipynb"
    path.write_text(json.dumps(nb), encoding="utf-8")
    assert scan_notebook(path, tmp_path).verdict() == "NO_MEDIA_PRIMITIVE"


def test_audio_publisher_skips_csharp_cell_then_resumes_python(tmp_path):
    nb = _nb([
        "from helpers.audio_helpers import display_audio_file as publish",
        '#!csharp\npublish("demo.wav");',
        'publish("demo.wav")',
    ])
    nb["metadata"]["kernelspec"] = {"name": "python3", "language": "python"}
    nb["cells"][1]["metadata"] = {"polyglot_notebook": {"kernelName": "csharp"}}
    python_call = nb["cells"].pop()
    path = tmp_path / "polyglot.ipynb"
    path.write_text(json.dumps(nb), encoding="utf-8")
    assert scan_notebook(path, tmp_path).verdict() == "NO_MEDIA_PRIMITIVE"

    nb["cells"].append(python_call)
    path.write_text(json.dumps(nb), encoding="utf-8")
    assert scan_notebook(path, tmp_path).verdict() == "NO_MEDIA_RENDERED"


# ---------------------------------------------------------------------------
# Angle mort 3 : widgets ipywidgets exclus
# ---------------------------------------------------------------------------

def test_widgets_html_not_a_media_primitive(tmp_path):
    nb = _write_nb(
        tmp_path,
        ["display(widgets.HTML('<h3>Interface</h3>'))"],
        outputs_by_cell={0: [_html_output("<h3>Interface</h3>")]},
    )
    r = scan_notebook(nb, tmp_path)
    assert r.primitive_calls == []
    assert r.verdict() == "NO_MEDIA_PRIMITIVE"


# ---------------------------------------------------------------------------
# Angle mort 4 : media side-car (savefig → fichier tracke)
# ---------------------------------------------------------------------------

def _git_init_repo(tmp_path):
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    subprocess.run(
        ["git", "-C", str(tmp_path), "config", "user.email", "t@t"],
        check=True, capture_output=True,
    )
    subprocess.run(
        ["git", "-C", str(tmp_path), "config", "user.name", "t"],
        check=True, capture_output=True,
    )


def test_savefig_sidecar_tracked_counts_as_rendered(tmp_path):
    _git_init_repo(tmp_path)
    (tmp_path / "fig.png").write_bytes(b"\x89PNG\r\n\x1a\nfake")
    subprocess.run(["git", "-C", str(tmp_path), "add", "fig.png"], check=True)
    subprocess.run(["git", "-C", str(tmp_path), "commit", "-qm", "fig"], check=True)
    nb = _write_nb(
        tmp_path,
        ["plt.savefig('fig.png')", "plt.show()"],
    )
    r = scan_notebook(nb, tmp_path)
    assert r.sidecar_files == ["fig.png"]
    assert r.verdict() == "MEDIA_RENDERED"
    assert r.verdict(legacy=True) == "NO_MEDIA_RENDERED"  # side-car invisible a l'ancien predicat


def test_savefig_untracked_file_not_counted(tmp_path):
    _git_init_repo(tmp_path)
    (tmp_path / "fig.png").write_bytes(b"\x89PNG\r\n\x1a\nfake")  # cree mais non tracke
    nb = _write_nb(tmp_path, ["plt.savefig('fig.png')"])
    r = scan_notebook(nb, tmp_path)
    assert r.sidecar_files == []
    assert r.verdict() == "NO_MEDIA_RENDERED"


# ---------------------------------------------------------------------------
# Angle mort 5 : definition de fonction `def image(v)` n'est pas un appel
# ---------------------------------------------------------------------------

def test_function_definition_named_image_not_a_call(tmp_path):
    # `def image(v)` seul n'est pas un appel a la primitive IPython Image.
    nb = _write_nb(
        tmp_path,
        ["def image(v):", "    return v * 2"],
    )
    r = scan_notebook(nb, tmp_path)
    assert r.primitive_calls == []
    assert r.verdict() == "NO_MEDIA_PRIMITIVE"


# ---------------------------------------------------------------------------
# Vrai candidat : primitive appelee, aucun media rendu
# ---------------------------------------------------------------------------

def test_real_candidate_still_flagged(tmp_path):
    nb = _write_nb(
        tmp_path,
        ["display(Audio('missing.wav'))"],
    )
    r = scan_notebook(nb, tmp_path)
    assert r.primitive_calls == ["display(Audio/Image/Video)"]
    assert r.data_uris == {} and r.mimes_separated == {} and r.sidecar_files == []
    assert r.verdict() == "NO_MEDIA_RENDERED"


# ---------------------------------------------------------------------------
# Regression : les 30 du tri #10996 ne doivent plus etre signales
# ---------------------------------------------------------------------------

@pytest.mark.skipif(
    not (REPO / "MyIA.AI.Notebooks/GenAI").exists(),
    reason="corpus GenAI absent (hors depot racine)",
)
def test_triage_30_no_false_defect():
    missing = [p for p in TRIAGE_30 if not (REPO / p).exists()]
    assert not missing, f"chemins du tri introuvables: {missing}"
    flagged = []
    for p in TRIAGE_30:
        r = scan_notebook(REPO / p, REPO)
        if r.verdict() == "NO_MEDIA_RENDERED":
            flagged.append((p, r.primitive_calls))
    assert flagged == [], (
        f"le predicat enrichi re-signale des notebooks du tri #10996 "
        f"(30/30 classes FAUX POSITIF) : {flagged}"
    )


def test_triage_30_legacy_still_flags_them():
    """Controle positif : l'ancien predicat DOIT encore signaler une partie des 30.

    Ce test rend `test_triage_30_no_false_defect` NON VACUEUX : il prouve que le
    predicat enrichi (qui ne signale aucun des 30) dit bien autre chose que le
    predicat legacy sur ce meme corpus.

    Le compte n'est PAS fige a 30, et ne doit pas l'etre. Les tranches de #10996
    reparent reellement ces notebooks — quand une sortie `audio/*` apparait dans
    le JSON, le predicat legacy cesse legitimement de les signaler. Figer 30
    faisait donc echouer `main` a **chaque reparation reussie** (tranche B /
    #11166 : 9 notebooks republies via `audio_helpers.py`, 30 -> 21, `main` rouge
    sur le merge). Un controle qui rougit quand le depot s'ameliore mesure le
    contraire de ce qu'il annonce.

    L'invariant qui tient dans les deux sens :

    - le compte ne peut que **BAISSER** (une hausse = regression d'un notebook
      deja repare, ou erosion du predicat legacy — les deux sont de vrais bugs) ;
    - il doit rester **> 0** tant que #10996 n'est pas clos, sinon le controle
      est vacueux.

    Quand #10996 sera entierement livre, `flagged` tombera a 0 : ce test aura
    alors fait son office et devra etre **retire**, pas rafistole.
    """
    missing = [p for p in TRIAGE_30 if not (REPO / p).exists()]
    if missing:
        pytest.skip(f"corpus GenAI absent: {missing[:2]}")
    flagged = sum(
        1 for p in TRIAGE_30
        if scan_notebook(REPO / p, REPO).verdict(legacy=True) == "NO_MEDIA_RENDERED"
    )
    assert flagged <= LEGACY_FLAGGED_CEILING, (
        f"le predicat legacy signale {flagged} notebooks du tri #10996, contre "
        f"{LEGACY_FLAGGED_CEILING} au dernier relevé. Un compte qui REMONTE ne "
        f"peut venir que d'une regression : soit un notebook deja republie a "
        f"reperdu ses sorties media, soit le predicat legacy a change. "
        f"Ne PAS relever le plafond pour faire passer le test — diagnostiquer."
    )
    assert flagged > 0, (
        "le predicat legacy ne signale plus AUCUN des 30 : soit #10996 est "
        "entierement livre (retirer ce test, il est devenu vacueux), soit le "
        "predicat legacy a ete casse et ne signale plus rien"
    )



# ---------------------------------------------------------------------------
# Robustesse (ai-01 c.103, #10985) : fichier JSON invalide + discovery trackee
# ---------------------------------------------------------------------------

def test_malformed_json_returns_scan_error(tmp_path):
    """Un notebook illisible ne tue pas le run : scan_error + verdict SCAN_ERROR."""
    bad = tmp_path / "broken.ipynb"
    bad.write_text('{"cells": [', encoding="utf-8")
    r = scan_notebook(bad, tmp_path)
    assert r.scan_error, "le JSON invalide doit etre capture, pas leve"
    assert "JSONDecodeError" in r.scan_error
    assert r.verdict() == "SCAN_ERROR"
    assert r.verdict(legacy=True) == "SCAN_ERROR"
    assert r.primitive_calls == [] and r.data_uris == {}


def test_discover_tracked_excludes_untracked(tmp_path):
    """La decouverte par defaut scanne les notebooks SUIVIS, pas le disque :
    un .ipynb untracked (ex. research.ipynb invalide gitignore ESGF-2026)
    ne doit pas entrer dans le corpus."""
    _git_init_repo(tmp_path)
    tracked_dir = tmp_path / "MyIA.AI.Notebooks/GenAI/Audio/01-Foundation"
    tracked_dir.mkdir(parents=True)
    good = _write_nb(tracked_dir, ["display(Audio('a.wav'))"], name="01-1-ok.ipynb")
    subprocess.run(["git", "-C", str(tmp_path), "add", str(good)], check=True)
    subprocess.run(["git", "-C", str(tmp_path), "commit", "-qm", "nb"], check=True)

    # notebook untracked (invalide, comme ESGF research.ipynb) — hors git
    untracked = tmp_path / "MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/broken.ipynb"
    untracked.write_text('{"cells": [', encoding="utf-8")

    found = discover_tracked_notebooks(tmp_path)
    assert found == [good], f"decouverte trackee doit exclure l'untracked: {found}"
    # et le fichier untracked ne produit pas d'erreur en scan direct : il n'est pas scanne
    assert all(r.scan_error is None for r in [scan_notebook(good, tmp_path)])
