"""Sorties ecrites par l'executeur QC-Py : flux conserves, y compris sur echec.

Deux defauts distincts sont couverts ici, tous deux mesures sur #22181 :

1. `_stream_output` decoupait le texte d'un flux sans garder ses fins de ligne
   (`text.split("\\n")`), ce qui recollait un rapport multiligne en une seule
   ligne (#21836, QC-Py-27) ;
2. la branche d'echec de `execute_notebook` ne construisait ses sorties
   qu'a partir des entrees `error` : un `timeout` n'en emet aucune, donc la
   cellule sortait avec un `execution_count` conserve et `outputs == []`,
   l'aspect exact d'une sortie effacee a la main (QC-Py-32, cellule de boucle
   DQN : 1337 -> 0 caracteres, reproduit aux defauts de 120 s puis de 900 s).
"""

from __future__ import annotations

import sys
from pathlib import Path
from unittest.mock import MagicMock

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
# L'executeur importe `_papermill_meta` en voisin de fichier : son dossier doit
# etre sur le chemin quand pytest importe le module depuis la racine du depot.
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

# L'executeur importe `websocket` et `requests` au sommet du fichier ; ces tests
# ne portent que des fonctions pures (sorties construites depuis les entrees du
# noyau). Sans doublon, la collecte echoue sur un couloir ou la dependance
# n'est pas installee (voie rapide de #35370). Meme patron que le jumeau
# scripts/tests/test_execute_qcpy_docker.py (#2871) : doublon pose avant
# l'import, retire apres, pour ne pas fuiter sur les suites voisines.
_mocked_optional_deps = {}
for _mod_name in ("websocket", "requests"):
    if _mod_name not in sys.modules:
        _mocked_optional_deps[_mod_name] = None
        sys.modules[_mod_name] = MagicMock()

from scripts.notebook_tools.execute_qcpy_docker import (  # noqa: E402
    _build_outputs,
    _stream_output,
    _summarize_cell,
)

for _mod_name in list(_mocked_optional_deps):
    sys.modules.pop(_mod_name, None)


def _result(streams=(), errors=(), result=None, display_data=()):
    return {
        "status": "ok",
        "streams": list(streams),
        "errors": list(errors),
        "result": result,
        "display_data": list(display_data),
    }


def test_stream_output_keeps_line_endings():
    out = _stream_output("ligne 1\nligne 2\n")
    assert out["output_type"] == "stream"
    assert out["text"] == ["ligne 1\n", "ligne 2\n"]


def test_timeout_keeps_streams_captured_before_interruption():
    """Le cas mesure : un timeout n'emet pas d'erreur, ses flux doivent rester."""
    res = _result(streams=["Entrainement DQN: 200 episodes\n", "Ep 20 | reward=-68.23\n"])
    res["status"] = "timeout"
    outs = _build_outputs(res, exec_count=8)
    assert len(outs) == 2
    assert "".join(outs[0]["text"]).startswith("Entrainement DQN")


def test_error_keeps_streams_and_error_entries():
    res = _result(
        streams=["avant l'exception\n"],
        errors=[{"ename": "ValueError", "evalue": "boom", "traceback": ["tb"]}],
    )
    outs = _build_outputs(res, exec_count=3)
    assert [o["output_type"] for o in outs] == ["stream", "error"]
    assert outs[1]["ename"] == "ValueError"


def test_success_includes_result_and_display_data():
    res = _result(
        streams=["ok\n"],
        result={"text/plain": ["42"]},
        display_data=[{"image/png": "aGVsbG8="}],
    )
    outs = _build_outputs(res, exec_count=1)
    assert [o["output_type"] for o in outs] == [
        "stream",
        "execute_result",
        "display_data",
    ]
    assert outs[1]["execution_count"] == 1


def test_outputs_count_counts_display_data():
    """`outputs_count` derive du constructeur, `display_data` compris.

    Reserve du contre-audit NanoClaw sur #22181 : la metrique du rapport etait
    une somme recomposee a la main, donc aveugle aux `display_data`. Elle vaut
    desormais la longueur de la MEME liste que celle ecrite dans la cellule.
    """
    res = _result(streams=["a"], result={"text/plain": "1"},
                  display_data=[{"image/png": "iVBOR"}, {"text/html": "<b>x</b>"}])
    outputs, summary = _summarize_cell(7, res, 3)

    assert summary["outputs_count"] == len(outputs) == 4
    assert [o["output_type"] for o in outputs] == [
        "stream", "execute_result", "display_data", "display_data"
    ]
    assert summary["cell_index"] == 7
    assert summary["exec_count"] == 3
    assert summary["status"] == "ok"


def test_outputs_count_on_timeout_still_matches_written_outputs():
    """Sur un timeout, le rapport annonce ce qui a ete ecrit -- pas zero."""
    res = _result(streams=["debut"])
    res["status"] = "timeout"
    outputs, summary = _summarize_cell(25, res, 8)

    assert summary["status"] == "error"
    assert summary["outputs_count"] == len(outputs) == 1
