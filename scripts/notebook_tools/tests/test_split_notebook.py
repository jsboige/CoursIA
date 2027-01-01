"""Tests de split_notebook.py : conservation, identite, refus du code neuf."""

import hashlib
import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import reparation.split_notebook as sn  # noqa: E402

CODE = {
    "cell_type": "code",
    "id": "c0",
    "execution_count": 3,
    "metadata": {},
    "outputs": [{"name": "stdout", "output_type": "stream", "text": ["41\n"]}],
    "source": ["print(41)\n"],
}
MD = {"cell_type": "markdown", "id": "m1", "metadata": {}, "source": ["# Titre\n"]}
TAIL = {
    "cell_type": "markdown",
    "id": "m2",
    "metadata": {"papermill": {"duration": 1.0}},
    "source": ["fin\n"],
}


def _write(tmp_path: Path, nb: dict) -> Path:
    path = tmp_path / "src" / "carnet.ipynb"
    path.parent.mkdir()
    path.write_bytes(json.dumps(nb, indent=1, ensure_ascii=False).encode("utf-8"))
    return path


def _nb() -> dict:
    return {"cells": [MD, CODE, TAIL], "metadata": {"kernelspec": {"name": "python3"}},
            "nbformat": 4, "nbformat_minor": 5}


def _plan(tmp_path: Path, outputs: list, dropped: list | None = None) -> Path:
    payload = {"source": "src/carnet.ipynb", "outputs": outputs}
    if dropped:
        payload["dropped"] = dropped
    path = tmp_path / "plan.json"
    path.write_text(json.dumps(payload), encoding="utf-8")
    return path


def test_roundtrip_moves_cells_byte_identically(tmp_path, capsys):
    _write(tmp_path, _nb())
    ident = hashlib.sha256("nav".encode()).hexdigest()[:12]
    plan = _plan(tmp_path, [
        {"path": "out/a.ipynb", "cells": [{"from": [0, 1]}, {"markdown": "nav"}]},
        {"path": "out/b.ipynb", "cells": [{"from": [2, 2]}]},
    ])
    assert sn.main([str(plan)]) == 0
    assert not (tmp_path / "out").exists(), "le dry-run n'ecrit rien"
    assert sn.main([str(plan), "--apply"]) == 0
    a = json.loads((tmp_path / "out/a.ipynb").read_text(encoding="utf-8"))
    assert a["cells"][0] == MD and a["cells"][1] == CODE
    assert a["cells"][2] == {"cell_type": "markdown", "id": f"split-{ident}", "metadata": {}, "source": ["nav"]}
    assert a["metadata"] == {"kernelspec": {"name": "python3"}}
    assert json.dumps(a, indent=1, ensure_ascii=False).encode() == (tmp_path / "out/a.ipynb").read_bytes()
    b = json.loads((tmp_path / "out/b.ipynb").read_text(encoding="utf-8"))
    assert b["cells"] == [TAIL]


@pytest.mark.parametrize(
    "outputs,dropped,needle",
    [
        ([{"path": "o.ipynb", "cells": [{"from": [0, 1]}]}], None, "cellule 2 sans destination"),
        ([{"path": "o.ipynb", "cells": [{"from": [0, 2]}, {"from": [1, 1]}]}], None, "en double"),
        ([{"path": "o.ipynb", "cells": [{"from": [0, 1]}]}], [2], "sans --allow-drop"),
    ],
)
def test_conservation_failures(tmp_path, capsys, outputs, dropped, needle):
    _write(tmp_path, _nb())
    plan = _plan(tmp_path, outputs, dropped)
    assert sn.main([str(plan)]) == 2
    assert needle in capsys.readouterr().out
    assert not list(tmp_path.glob("o.ipynb"))


def test_drop_needs_a_stated_motive(tmp_path, capsys):
    _write(tmp_path, _nb())
    plan = _plan(tmp_path, [{"path": "o.ipynb", "cells": [{"from": [0, 2]}]}], [1])
    assert sn.main([str(plan), "--apply", "--allow-drop", "cellule de test abandonnee"]) == 0
    out = json.loads((tmp_path / "o.ipynb").read_text(encoding="utf-8"))
    assert out["cells"] == [MD, TAIL]


def test_new_code_cell_is_refused(tmp_path, capsys):
    _write(tmp_path, _nb())
    plan = _plan(tmp_path, [{"path": "o.ipynb", "cells": [{"from": [0, 2]}, {"code": "print(1)"}]}])
    assert sn.main([str(plan)]) == 2
    assert "code neuf est refuse" in capsys.readouterr().out


def test_source_that_would_be_reformatted_is_refused(tmp_path, capsys):
    path = _write(tmp_path, _nb())
    path.write_text(json.dumps(_nb(), indent=2), encoding="utf-8")
    plan = _plan(tmp_path, [{"path": "o.ipynb", "cells": [{"from": [0, 2]}]}])
    assert sn.main([str(plan), "--apply"]) == 2
    assert "identite JSON non verifiee" in capsys.readouterr().out
    assert not (tmp_path / "o.ipynb").exists()


def test_rewritten_markdown_cell_and_code_refusal(tmp_path, capsys):
    _write(tmp_path, _nb())
    path = tmp_path / "plan.json"
    payload = {"source": "src/carnet.ipynb", "rewritten": {"0": "## Plan neuf"},
               "outputs": [{"path": "o.ipynb", "cells": [{"from": [0, 2]}]}]}
    path.write_text(json.dumps(payload), encoding="utf-8")
    assert sn.main([str(path), "--apply"]) == 0
    out = json.loads((tmp_path / "o.ipynb").read_text(encoding="utf-8"))
    assert out["cells"][0] == {"cell_type": "markdown", "id": "m1", "metadata": {}, "source": ["## Plan neuf"]}
    assert out["cells"][1] == CODE and out["cells"][2] == TAIL
    payload["rewritten"] = {"1": "faux"}
    path.write_text(json.dumps(payload), encoding="utf-8")
    assert sn.main([str(path)]) == 2
    assert "seules les cellules markdown se reecrivent" in capsys.readouterr().out


def test_out_of_range_bounds_are_refused(tmp_path, capsys):
    _write(tmp_path, _nb())
    plan = _plan(tmp_path, [{"path": "o.ipynb", "cells": [{"from": [0, 7]}]}])
    assert sn.main([str(plan)]) == 2
    assert "hors du carnet" in capsys.readouterr().out


def test_refuses_to_write_over_the_source(tmp_path, capsys):
    _write(tmp_path, _nb())
    plan = _plan(tmp_path, [{"path": "src/carnet.ipynb", "cells": [{"from": [0, 1]}]}])
    assert sn.main([str(plan), "--apply"]) == sn.RC_FINDINGS
    assert "carnet source" in capsys.readouterr().out
    assert json.loads((tmp_path / "src" / "carnet.ipynb").read_text(encoding="utf-8"))["cells"] == _nb()["cells"]


def test_in_place_needs_a_motif_and_says_so(tmp_path, capsys):
    _write(tmp_path, _nb())
    plan = _plan(tmp_path, [{"path": "src/carnet.ipynb", "cells": [{"from": [0, 1]}]},
                            {"path": "out/b.ipynb", "cells": [{"from": [2, 2]}]}])
    assert sn.main([str(plan), "--apply", "--allow-in-place", "capstone"]) == sn.RC_OK
    assert "ECRASE le carnet source" in capsys.readouterr().out
    left = json.loads((tmp_path / "src" / "carnet.ipynb").read_text(encoding="utf-8"))["cells"]
    assert left == [MD, CODE]


def test_refuses_existing_output_unless_overwrite(tmp_path, capsys):
    _write(tmp_path, _nb())
    plan = _plan(tmp_path, [{"path": "out/a.ipynb", "cells": [{"from": [0, 2]}]}])
    (tmp_path / "out").mkdir()
    (tmp_path / "out" / "a.ipynb").write_text("ancien", encoding="utf-8")
    assert sn.main([str(plan), "--apply"]) == sn.RC_FINDINGS
    assert "existe deja" in capsys.readouterr().out
    assert (tmp_path / "out" / "a.ipynb").read_text(encoding="utf-8") == "ancien"
    assert sn.main([str(plan)]) == sn.RC_OK
    assert "ECRASE un fichier existant" in capsys.readouterr().out
    assert sn.main([str(plan), "--apply", "--overwrite", "relance"]) == sn.RC_OK
    assert len(json.loads((tmp_path / "out" / "a.ipynb").read_text(encoding="utf-8"))["cells"]) == 3


def test_refuses_two_outputs_on_one_path(tmp_path, capsys):
    _write(tmp_path, _nb())
    plan = _plan(tmp_path, [{"path": "out/a.ipynb", "cells": [{"from": [0, 0]}]},
                            {"path": "./out/a.ipynb", "cells": [{"from": [1, 2]}]}])
    assert sn.main([str(plan), "--apply"]) == sn.RC_FINDINGS
    assert "chemin de sortie en double" in capsys.readouterr().out
    assert not (tmp_path / "out").exists()


def test_identity_failure_leaves_every_target_untouched(tmp_path, capsys, monkeypatch):
    """Garantie 6 : l'in-place passe en dernier, un echec ne tronque pas la source."""
    src = _write(tmp_path, _nb())
    before = src.read_bytes()
    plan = _plan(tmp_path, [{"path": "src/carnet.ipynb", "cells": [{"from": [0, 1]}]},
                            {"path": "out/b.ipynb", "cells": [{"from": [2, 2]}]}])
    real = sn._serialize

    def corrupt(nb):  # altere la cellule TAIL dans la sortie b seulement
        if nb["cells"] == [TAIL]:
            nb = {**nb, "cells": [{**TAIL, "source": ["autre\n"]}]}
        return real(nb)

    monkeypatch.setattr(sn, "_serialize", corrupt)
    assert sn.main([str(plan), "--apply", "--allow-in-place", "capstone"]) == sn.RC_FINDINGS
    out = capsys.readouterr().out
    assert "IDENTITE" in out and "aucune cible remplacee" in out
    assert src.read_bytes() == before, "la source n'est pas tronquee"
    assert not (tmp_path / "out" / "b.ipynb").exists()
    assert not list(tmp_path.rglob("*.split-tmp")), "les fichiers d'attente sont retires"


def test_final_newline_is_tolerated_and_preserved(tmp_path, capsys):
    """`NotebookHelper.save()` termine par un saut de ligne : tolere, et reproduit."""
    path = _write(tmp_path, _nb())
    path.write_bytes(json.dumps(_nb(), indent=1, ensure_ascii=False).encode("utf-8") + b"\n")
    plan = _plan(tmp_path, [{"path": "src/carnet.ipynb", "cells": [{"from": [0, 1]}]},
                            {"path": "out/b.ipynb", "cells": [{"from": [2, 2]}]}])
    assert sn.main([str(plan), "--allow-in-place", "capstone"]) == sn.RC_OK, capsys.readouterr().out
    assert sn.main([str(plan), "--apply", "--allow-in-place", "capstone"]) == sn.RC_OK
    assert (tmp_path / "src" / "carnet.ipynb").read_bytes().endswith(b"\n")
    assert (tmp_path / "out" / "b.ipynb").read_bytes().endswith(b"\n")
    b = json.loads((tmp_path / "out" / "b.ipynb").read_text(encoding="utf-8"))
    assert b["cells"] == [TAIL]


def test_dry_run_announces_overwrite_without_writing(tmp_path, capsys):
    """Garantie 5 : les motifs se donnent en dry-run, ou ils n'ecrivent rien."""
    src = _write(tmp_path, _nb())
    before = src.read_bytes()
    (tmp_path / "out").mkdir()
    (tmp_path / "out" / "b.ipynb").write_text("ancien", encoding="utf-8")
    plan = _plan(tmp_path, [{"path": "src/carnet.ipynb", "cells": [{"from": [0, 1]}]},
                            {"path": "out/b.ipynb", "cells": [{"from": [2, 2]}]}])
    assert sn.main([str(plan), "--allow-in-place", "capstone", "--overwrite", "relance"]) == sn.RC_OK
    out = capsys.readouterr().out
    assert "ECRASE le carnet source" in out and "ECRASE un fichier existant" in out
    assert "dry-run : rien ecrit" in out
    assert src.read_bytes() == before
    assert (tmp_path / "out" / "b.ipynb").read_text(encoding="utf-8") == "ancien"


def test_yaml_plan_rewrites_markdown_cells(tmp_path, capsys):
    """En YAML, `rewritten: 0: |` donne une cle entiere : la reecriture doit porter."""
    pytest.importorskip("yaml")
    _write(tmp_path, _nb())
    plan = tmp_path / "plan.yaml"
    plan.write_text(
        "source: src/carnet.ipynb\n"
        "rewritten:\n"
        "  0: |\n"
        "    ## Plan neuf\n"
        "outputs:\n"
        "  - path: o.ipynb\n"
        "    cells:\n"
        "      - from: [0, 2]\n",
        encoding="utf-8",
    )
    assert sn.main([str(plan), "--apply"]) == sn.RC_OK, capsys.readouterr().out
    out = json.loads((tmp_path / "o.ipynb").read_text(encoding="utf-8"))
    assert out["cells"][0]["source"] == ["## Plan neuf"]
    assert out["cells"][1] == CODE and out["cells"][2] == TAIL


def _nb44() -> dict:
    strip = [{k: v for k, v in c.items() if k != "id"} for c in (MD, CODE, TAIL)]
    return {"cells": strip, "metadata": {}, "nbformat": 4, "nbformat_minor": 4}


def test_nbformat_44_source_gets_no_cell_ids(tmp_path, capsys):
    _write(tmp_path, _nb44())
    plan = _plan(tmp_path, [{"path": "o.ipynb", "cells": [{"from": [0, 2]}, {"markdown": "nav"}]}])
    assert sn.main([str(plan), "--apply"]) == sn.RC_OK
    out = json.loads((tmp_path / "o.ipynb").read_text(encoding="utf-8"))
    assert out["nbformat_minor"] == 4
    assert out["cells"][:3] == _nb44()["cells"]
    assert out["cells"][3] == {"cell_type": "markdown", "metadata": {}, "source": ["nav"]}
    assert not any("id" in c for c in out["cells"])


def test_nbformat_44_refuses_an_explicit_plan_id(tmp_path, capsys):
    _write(tmp_path, _nb44())
    plan = _plan(tmp_path, [{"path": "o.ipynb", "cells": [{"from": [0, 2]}, {"markdown": "nav", "id": "n1"}]}])
    assert sn.main([str(plan)]) == sn.RC_FINDINGS
    assert "identifiants a partir de 4.5" in capsys.readouterr().out
