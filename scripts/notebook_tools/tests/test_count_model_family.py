"""Tests de count_model_family.py -- organe de mesure de la section 10.

Pins le contrat : le compte se fait en OCCURRENCES (et non en cellules ni en
lignes), sur deux surfaces distinctes (cellules de code, sorties commises), les
cellules markdown comptees a part ; le compte est SENSIBLE A LA CASSE par
defaut ; les alternatives d'une famille sont comptees en une passe (une
variante qui contient une autre n'est pas double-comptee) ; la variante
``text/html`` d'une sortie n'est pas recomptee ; la section 10 absente d'un
document n'est pas une erreur ; un chiffre cite qui ne se reproduit pas sort
en exit 1 avec la valeur mesuree.

Aucun reseau, aucun kernel : tout se joue sur des carnets de fixture.
"""
import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from count_model_family import (Citation, Counts, count_notebook_text,
                                 count_occurrences, main, parse_citations,
                                 resolve_notebook, section_body)


def code_cell(source, outputs=None):
    return {
        "cell_type": "code",
        "source": source,
        "outputs": outputs or [],
        "execution_count": 1,
    }


def md_cell(source):
    return {"cell_type": "markdown", "source": source}


def stream_output(text):
    return {"output_type": "stream", "name": "stdout", "text": [text]}


def execute_result(text, html=None):
    data = {"text/plain": [text]}
    if html is not None:
        data["text/html"] = [html]
    return {"output_type": "execute_result", "data": data, "execution_count": 1}


def notebook(*cells):
    return {"cells": list(cells), "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


def test_le_comptage_est_sensible_a_la_casse():
    payload = json.dumps(
        notebook(
            code_cell("model = 'Kokoro-82M'"),
            code_cell("model = 'kokoro-onnx'"),
        )
    )
    sensible = count_notebook_text(payload, "Kokoro")
    insensible = count_notebook_text(payload, "Kokoro", ignore_case=True)
    assert sensible.code == 1
    assert insensible.code == 2


def test_les_alternatives_ne_sont_pas_double_comptees():
    payload = json.dumps(
        notebook(code_cell("a = 'Qwen-Image-Edit'\nb = 'qwen_image_edit_2509'"))
    )
    compte = count_notebook_text(payload, ("Qwen-Image-Edit", "qwen_image_edit"))
    assert compte.code == 2


def test_le_html_dune_sortie_nest_pas_recompte():
    payload = json.dumps(
        notebook(
            code_cell(
                "run()",
                outputs=[execute_result("Kokoro loaded", html="<b>Kokoro loaded</b>")],
            )
        )
    )
    compte = count_notebook_text(payload, "Kokoro")
    assert compte.outputs == 1


def test_les_cellules_markdown_sont_comptees_a_part():
    payload = json.dumps(
        notebook(
            md_cell("Le modele Kokoro est execute."),
            code_cell("m = 'Kokoro-82M'"),
        )
    )
    compte = count_notebook_text(payload, "Kokoro")
    assert compte.markdown == 1
    assert compte.code == 1


def test_le_compte_vide_est_zero():
    payload = json.dumps(notebook(code_cell("x = 1")))
    compte = count_notebook_text(payload, "Kokoro")
    assert compte == Counts(code=0, markdown=0, outputs=0)


def test_le_motif_est_echappe():
    assert count_occurrences("a.b et axb", "a.b", False) == 1


SECTION = """## 10. Familles a poids ouverts

Mesure du 2026-12-28 sur `origin/main@2a38dc03f4a`, par carnet.

| Famille | Modeles | Etat | Carnet qui l'execute | Note |
|---|---|---|---|---|
| Kokoro | Kokoro-82M | CUR | `Audio/01-Foundation/Audio-01-5-TTS-Python.ipynb` | 34 en code, 12 en sortie ; aussi `Audio/04-Applications/Audio-04-11-Generation-TTS-Python.ipynb` (36 en code, 22 en sortie) |
| Sora | sora-2 | CUR | `Video/04-Applications/Video-04-3-Generation-Video-Cloud-API-Python.ipynb` | 32 en code, 7 en sortie |

## 11. Suite

Rien.
"""


def test_la_section_10_est_extraite_jusqua_la_suivante():
    body = section_body(SECTION, 10)
    assert body is not None
    assert "Kokoro" in body
    assert "Rien." not in body


def test_une_section_absente_renvoie_none():
    assert section_body(SECTION, 9) is None


def test_les_citations_principale_et_secondaire_sont_extraites():
    citations = parse_citations(section_body(SECTION, 10))
    assert len(citations) == 3
    principale = citations[0]
    assert principale.family == "Kokoro"
    assert principale.notebook == "Audio/01-Foundation/Audio-01-5-TTS-Python.ipynb"
    assert (principale.cited_code, principale.cited_outputs) == (34, 12)
    secondaire = citations[1]
    assert secondaire.notebook == "Audio/04-Applications/Audio-04-11-Generation-TTS-Python.ipynb"
    assert (secondaire.cited_code, secondaire.cited_outputs) == (36, 22)


def test_un_carnet_secondaire_resolu_depuis_le_dossier_du_principal(tmp_path):
    dossier = tmp_path / "MyIA.AI.Notebooks" / "GenAI" / "Image" / "01-Foundation"
    dossier.mkdir(parents=True)
    (dossier / "Image-01-5-Prompt-Python.ipynb").write_text("{}", encoding="utf-8")
    resolu = resolve_notebook(tmp_path, "Image-01-5-Prompt-Python.ipynb", "Image/01-Foundation")
    assert resolu.name == "Image-01-5-Prompt-Python.ipynb"
    assert resolu.exists()


def test_une_section_absente_ne_rogit_pas(tmp_path, capsys):
    document = tmp_path / "model-mapping.md"
    document.write_text("# Modeles\n\n## 1. Perimetre\n\nRien.\n", encoding="utf-8")
    code = main(["--section-10", "--doc", str(document), "--root", str(tmp_path)])
    assert code == 0
    assert "section 10 absente" in capsys.readouterr().out


def test_un_chiffre_cite_qui_ne_se_reproduit_pas_rougit(tmp_path, capsys):
    """Temoin : le document cite une valeur que la mesure contredit -> exit 1."""
    racine = tmp_path / "MyIA.AI.Notebooks" / "GenAI" / "Audio" / "01-Foundation"
    racine.mkdir(parents=True)
    carnet = racine / "Audio-01-5-TTS-Python.ipynb"
    carnet.write_text(
        json.dumps(
            notebook(
                code_cell("m = 'Kokoro-82M'"),
                code_cell("print('Kokoro')", outputs=[stream_output("Kokoro")]),
            )
        ),
        encoding="utf-8",
    )
    document = tmp_path / "model-mapping.md"
    document.write_text(
        "## 10. Familles\n\n"
        "| Famille | Modeles | Etat | Carnet | Note |\n"
        "|---|---|---|---|---|\n"
        "| Kokoro | Kokoro-82M | CUR | `Audio/01-Foundation/Audio-01-5-TTS-Python.ipynb` "
        "| 7 en code, 3 en sortie |\n",
        encoding="utf-8",
    )
    code = main(["--section-10", "--doc", str(document), "--root", str(tmp_path)])
    assert code == 1
    sortie = capsys.readouterr().out
    assert "MISMATCH" in sortie
    assert "1 non reproductible" in sortie


def test_un_chiffre_cite_qui_se_reproduit_est_vert(tmp_path, capsys):
    racine = tmp_path / "MyIA.AI.Notebooks" / "GenAI" / "Audio" / "01-Foundation"
    racine.mkdir(parents=True)
    carnet = racine / "Audio-01-5-TTS-Python.ipynb"
    carnet.write_text(
        json.dumps(
            notebook(
                code_cell("m = 'Kokoro-82M'"),
                code_cell("print('Kokoro')", outputs=[stream_output("Kokoro")]),
            )
        ),
        encoding="utf-8",
    )
    document = tmp_path / "model-mapping.md"
    document.write_text(
        "## 10. Familles\n\n"
        "| Famille | Modeles | Etat | Carnet | Note |\n"
        "|---|---|---|---|---|\n"
        "| Kokoro | Kokoro-82M | CUR | `Audio/01-Foundation/Audio-01-5-TTS-Python.ipynb` "
        "| 2 en code, 1 en sortie |\n",
        encoding="utf-8",
    )
    code = main(["--section-10", "--doc", str(document), "--root", str(tmp_path)])
    assert code == 0
    assert "0 non reproductible" in capsys.readouterr().out


def test_une_citation_sans_carnet_est_signalee(tmp_path):
    citation = Citation(
        family="Kokoro",
        notebook="absent.ipynb",
        pattern=("Kokoro",),
        cited_code=1,
        error="carnet introuvable",
    )
    assert citation.ok is False


def test_le_compte_par_defaut_ne_depend_pas_du_casse():
    assert count_occurrences("Kokoro kokoro", "Kokoro", False) == 1


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__]))
