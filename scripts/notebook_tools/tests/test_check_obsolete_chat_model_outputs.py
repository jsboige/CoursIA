"""Tests de check_obsolete_chat_model_outputs.py -- issue #28606 volet 4.

Pins le contrat du garde des SORTIES commitees :

  * une sortie qui nomme un identifiant obsolete chat et provient d'un SITE
    D'APPEL chat est une attestation EXECUTION -- `--strict` rougit ;
  * la meme chaine imprimee par une cellule qui n'appelle pas de chat est une
    DOC_MENTION : advisory, sans effet sur l'exit ;
  * un carnet qui declare le marqueur documentaire (markdown compris) exempte
    ses attestations, et le rapport les COMPTE (jamais un skip muet) ;
  * l'appariement est exact : `gpt-4o-mini-tts`, `text-embedding-3-small` et
    les identifiants courants restent silencieux, `gpt-4o` n'accuse pas
    `gpt-4o-mini`, et une variante datee suit sa base ;
  * `--base` restreint aux carnets modifies, `--json` rend une structure
    stable, un carnet illisible est saute sans faire echouer le census.

Aucun reseau, aucun kernel.
"""
import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from check_obsolete_chat_model import OBSOLETE_CHAT_MODELS
from check_obsolete_chat_model_outputs import (CALL_SITE_RE,
                                               analyze_notebook_outputs,
                                               build_patterns, find_models,
                                               main)

PATTERNS = build_patterns(OBSOLETE_CHAT_MODELS)


def code(source, outputs=(), execution_count=1):
    return {"cell_type": "code", "id": "c", "source": source,
            "outputs": list(outputs), "execution_count": execution_count}


def md(source):
    return {"cell_type": "markdown", "id": "m", "source": source}


def stream(text):
    return {"output_type": "stream", "name": "stdout", "text": [text]}


def result(text):
    return {"output_type": "execute_result", "execution_count": 1,
            "data": {"text/plain": [text]}, "metadata": {}}


def write(tmp_path, name, cells):
    path = tmp_path / name
    path.write_text(json.dumps({"cells": cells, "metadata": {},
                                "nbformat": 4, "nbformat_minor": 5},
                               ensure_ascii=False), encoding="utf-8")
    return path


CALL = 'client.chat.completions.create(model="gpt-4o-mini", messages=[])\n'
CONFIG = 'print(f"Modele generation : {llm_model}")\n'


# --- appariement exact -----------------------------------------------------

def test_match_is_exact_not_prefix():
    assert find_models("gpt-4o-mini", PATTERNS) == {"gpt-4o-mini"}
    assert find_models("modele gpt-4o", PATTERNS) == {"gpt-4o"}
    # prefixe d'une famille SPECIFIQUE : jamais accuse
    assert find_models("gpt-4o-mini-tts", PATTERNS) == set()
    assert find_models("text-embedding-3-small", PATTERNS) == set()
    assert find_models("gpt-5.6-sol", PATTERNS) == set()


def test_dated_snapshot_matches_its_base():
    assert find_models("gpt-4o-mini-2024-07-18", PATTERNS) == {"gpt-4o-mini"}
    # `gpt-4o-2024-08-06` figure dans la liste a cote de `gpt-4o` : le rapport
    # rend l'identifiant le plus specifique, une seule fois.
    assert find_models("gpt-4o-2024-08-06", PATTERNS) == {"gpt-4o-2024-08-06"}
    assert find_models("gpt-4o", PATTERNS) == {"gpt-4o"}


def test_call_site_forms_are_recognised():
    for source in (CALL, "resp = client.responses.create(model='x')\n",
                   "ChatCompletion.create(model='x')\n",
                   "lm = dspy.LM('openai/x')\n",
                   "client = ChatOpenAI(model='x')\n",
                   'requests.post(url + "/chat/completions", json=body)\n'):
        assert CALL_SITE_RE.search(source), source


# --- classification -------------------------------------------------------

def test_execution_finding_when_call_site_output_names_model(tmp_path):
    path = write(tmp_path, "exec.ipynb", [
        code(CALL, [stream("reponse du modele gpt-4o-mini\n")]),
    ])
    report = analyze_notebook_outputs(path, PATTERNS)
    assert [f["class"] for f in report["execution"]] == ["EXECUTION"]
    finding = report["execution"][0]
    assert finding["model"] == "gpt-4o-mini"
    assert finding["cell"] == 0 and finding["output"] == 0
    assert "gpt-4o-mini" in finding["excerpt"]
    assert report["mentions"] == [] and report["exempted"] == []


def test_doc_mention_when_cell_is_not_a_call_site(tmp_path):
    path = write(tmp_path, "mention.ipynb", [
        code(CONFIG, [stream("Modele generation    : gpt-4o-mini\n")]),
    ])
    report = analyze_notebook_outputs(path, PATTERNS)
    assert report["execution"] == []
    assert [f["class"] for f in report["mentions"]] == ["DOC_MENTION"]


def test_execute_result_and_display_data_are_scanned(tmp_path):
    path = write(tmp_path, "rich.ipynb", [
        code(CALL, [result("'gpt-4o-mini'")]),
        code(CALL, [{"output_type": "display_data", "data": {
            "text/plain": ["<gpt-4.1 returned>"]}, "metadata": {}}]),
    ])
    report = analyze_notebook_outputs(path, PATTERNS)
    assert sorted(f["model"] for f in report["execution"]) == [
        "gpt-4.1", "gpt-4o-mini"]


def test_error_outputs_are_not_scanned(tmp_path):
    path = write(tmp_path, "err.ipynb", [
        code(CALL, [{"output_type": "error", "ename": "BadRequest",
                     "evalue": "model gpt-4o-mini refused",
                     "traceback": ["..."]}]),
    ])
    report = analyze_notebook_outputs(path, PATTERNS)
    assert report["execution"] == [] and report["mentions"] == []


def test_markdown_and_raw_cells_are_not_scanned(tmp_path):
    path = write(tmp_path, "prose.ipynb", [
        md(["Le modele `gpt-4o-mini` etait utilise avant la migration.\n"]),
        {"cell_type": "raw", "id": "r", "source": ["gpt-4o partout\n"],
         "metadata": {}},
    ])
    report = analyze_notebook_outputs(path, PATTERNS)
    assert report["execution"] == [] and report["mentions"] == []
    assert report["code_cells"] == 0


# --- exemption declaree ---------------------------------------------------

def test_doc_marker_exempts_but_stays_counted(tmp_path):
    path = write(tmp_path, "declared.ipynb", [
        md(["Sonde de compatibilite conservee pour la demonstration.\n",
            "# obsolescence: DOC\n"]),
        code(CALL, [stream("gpt-4o-mini    defaut        200   accepte\n")]),
    ])
    report = analyze_notebook_outputs(path, PATTERNS)
    assert report["declared_doc"] is True
    assert report["execution"] == []
    assert [f["class"] for f in report["exempted"]] == ["DOC"]


def test_marker_does_not_exempt_a_notebook_without_execution(tmp_path):
    path = write(tmp_path, "clean_declared.ipynb", [
        md(["# obsolescence: DOC\n"]),
        code(CONFIG, [stream("Modele generation : gpt-4o-mini\n")]),
    ])
    report = analyze_notebook_outputs(path, PATTERNS)
    assert report["declared_doc"] is True
    assert report["execution"] == [] and report["exempted"] == []
    assert len(report["mentions"]) == 1


# --- exit codes et CLI ----------------------------------------------------

def test_strict_exits_1_on_execution_and_0_without_strict(tmp_path, capsys):
    path = write(tmp_path, "exec.ipynb", [
        code(CALL, [stream("gpt-4o-mini\n")]),
    ])
    assert main([str(path)]) == 0
    assert main(["--strict", str(path)]) == 1
    out = capsys.readouterr().out
    assert "EXECUTION (attestations)   : 1" in out


def test_strict_stays_green_on_mention_and_exempted(tmp_path):
    mention = write(tmp_path, "m.ipynb", [
        code(CONFIG, [stream("gpt-4o-mini\n")]),
    ])
    exempted = write(tmp_path, "e.ipynb", [
        md(["# obsolescence: DOC\n"]),
        code(CALL, [stream("gpt-4o-mini\n")]),
    ])
    assert main(["--strict", str(mention)]) == 0
    assert main(["--strict", str(exempted)]) == 0


def test_json_output_is_stable(tmp_path, capsys):
    path = write(tmp_path, "exec.ipynb", [
        code(CALL, [stream("gpt-4o-mini\n")]),
        code(CONFIG, [stream("config gpt-4.1\n")]),
    ])
    assert main(["--json", str(path)]) == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["tool"] == "check_obsolete_chat_model_outputs"
    assert payload["stats"]["notebooks"] == 1
    assert payload["stats"]["code_cells"] == 2
    assert [f["model"] for f in payload["execution"]] == ["gpt-4o-mini"]
    assert [f["model"] for f in payload["doc_mentions"]] == ["gpt-4.1"]
    assert payload["skipped"] == []


def test_unreadable_notebook_is_skipped_not_fatal(tmp_path, capsys):
    (tmp_path / "broken.ipynb").write_text("{not json", encoding="utf-8")
    assert main([str(tmp_path)]) == 0
    captured = capsys.readouterr()
    assert "SAUTE" in captured.err
    assert "Carnets scannes            : 0" in captured.out


def test_obsolete_flag_adds_an_identifier(tmp_path):
    path = write(tmp_path, "custom.ipynb", [
        code(CALL, [stream("maison-medium-1\n")]),
    ])
    assert main([str(path)]) == 0
    assert main(["--strict", "--obsolete", "maison-medium-1", str(path)]) == 1
