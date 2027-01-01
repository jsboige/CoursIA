"""Tests de l'organe de mesure des libelles de liens perimes (#35398).

`scripts/notebook_tools/check_stale_index_labels.py` lit le registre des
renommages et signale les liens dont le libelle porte encore l'index de
l'ancien nom d'un carnet renomme. Les series ci-dessous pinne le contrat du
module : lecture du registre, predicat du libelle, balayage d'un arbre fictif
(prose et cellules markdown d'un carnet), et controle negatif.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parent.parent

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import check_stale_index_labels as org  # noqa: E402

TARGET = "DL-09-Compression-Quantization-FP-Python.ipynb"
MAPPING = {TARGET: ["3.9-Compression-Quantization-FP.ipynb"]}


def test_ledger_new_to_old(tmp_path: Path) -> None:
    ledger = tmp_path / "ledger"
    ledger.mkdir()
    (ledger / "a.tsv").write_text(
        "ancien\tnouveau\tdate\tlane\n"
        "MyIA.AI.Notebooks/A/3.9-C.ipynb\tMyIA.AI.Notebooks/A/DL-09-C-Python.ipynb\t2026-12-21\tlane\n",
        encoding="utf-8",
    )
    (ledger / "sans_entete.tsv").write_text("x\ny\n", encoding="utf-8")
    assert org.load_rename_chains(ledger) == {"DL-09-C-Python.ipynb": ["3.9-C.ipynb"]}
    assert org.load_rename_chains(tmp_path / "absent") == {}


def test_ledger_keeps_old_index_across_later_move(tmp_path: Path) -> None:
    ledger = tmp_path / "ledger"
    ledger.mkdir()
    (ledger / "2026-12-20-rename.tsv").write_text(
        "ancien\tnouveau\tdate\tlane\n"
        "A/4.1-Conv.ipynb\tA/CV-01-Conv-Python.ipynb\t2026-12-20\tlane\n",
        encoding="utf-8",
    )
    (ledger / "2026-12-22-move.tsv").write_text(
        "ancien\tnouveau\tdate\tlane\n"
        "B/CV-01-Conv-Python.ipynb\tC/CV-01-Conv-Python.ipynb\t2026-12-22\tlane\n",
        encoding="utf-8",
    )
    assert org.load_rename_chains(ledger) == {"CV-01-Conv-Python.ipynb": ["4.1-Conv.ipynb"]}


def test_ledger_follows_rename_chain(tmp_path: Path) -> None:
    ledger = tmp_path / "ledger"
    ledger.mkdir()
    (ledger / "a.tsv").write_text(
        "ancien\tnouveau\tdate\tlane\n"
        "4.1-Conv.ipynb\tCV-01-Conv.ipynb\t2026-12-20\tlane\n"
        "CV-01-Conv.ipynb\tCV-01-Conv-Python.ipynb\t2026-12-21\tlane\n",
        encoding="utf-8",
    )
    assert org.load_rename_chains(ledger) == {
        "CV-01-Conv.ipynb": ["4.1-Conv.ipynb"],
        "CV-01-Conv-Python.ipynb": ["4.1-Conv.ipynb"],
    }


def test_ledger_remonte_la_chaine_jusqu_a_la_racine(tmp_path: Path) -> None:
    """Trois maillons : la chaine entiere est connue, racine comprise (#35398).

    Cas releve le 29/12 : `03_CRF` -> `05_CRF` -> `NLP-05`. Un lecteur qui
    remonte depuis `NLP-05` doit voir `03`, pas s'arreter a `05` ; et un
    libelle qui porte encore `05` est perime lui aussi.
    """
    ledger = tmp_path / "ledger"
    ledger.mkdir()
    (ledger / "a.tsv").write_text(
        "ancien\tnouveau\tdate\tlane\n"
        "NLP/03_CRF_Etiquetage_Sequentiel.ipynb\tNLP/05_CRF_Etiquetage_Sequentiel.ipynb\t2026-12-13\tlane\n"
        "NLP/05_CRF_Etiquetage_Sequentiel.ipynb\tNLP/NLP-05-CRF_Etiquetage_Sequentiel-Python.ipynb\t2026-12-26\tlane\n",
        encoding="utf-8",
    )
    chains = org.load_rename_chains(ledger)
    assert chains == {
        "05_CRF_Etiquetage_Sequentiel.ipynb": ["03_CRF_Etiquetage_Sequentiel.ipynb"],
        "NLP-05-CRF_Etiquetage_Sequentiel-Python.ipynb": [
            "05_CRF_Etiquetage_Sequentiel.ipynb",
            "03_CRF_Etiquetage_Sequentiel.ipynb",
        ],
    }
    assert org.chain_indexes(
        chains["NLP-05-CRF_Etiquetage_Sequentiel-Python.ipynb"]
    ) == ["05", "03"]

    # La mesure voit l'index de la racine, pas celui du maillon intermediaire.
    findings = org.scan_text(
        "[03 - CRF](NLP-05-CRF_Etiquetage_Sequentiel-Python.ipynb)",
        "t.md",
        chains,
    )
    assert [finding["old_index"] for finding in findings] == ["03"]
    assert [finding["new_index"] for finding in findings] == ["NLP-05"]

    # Le maillon intermediaire reste mesure : la chaine entiere compte.
    findings = org.scan_text(
        "[05 - CRF](NLP-05-CRF_Etiquetage_Sequentiel-Python.ipynb)",
        "t.md",
        chains,
    )
    assert [finding["old_index"] for finding in findings] == ["05"]
    assert findings[0]["old_indexes"] == ["05", "03"]


def test_registre_boucle_ne_boucle_pas(tmp_path: Path) -> None:
    """Un registre qui se renvoie sur lui-meme ne doit pas boucler l'organe."""
    ledger = tmp_path / "ledger"
    ledger.mkdir()
    (ledger / "a.tsv").write_text(
        "ancien\tnouveau\tdate\tlane\n"
        "A/3.1-X.ipynb\tA/4.1-X.ipynb\t2026-12-13\tlane\n"
        "A/4.1-X.ipynb\tA/3.1-X.ipynb\t2026-12-14\tlane\n",
        encoding="utf-8",
    )
    chains = org.load_rename_chains(ledger)
    assert chains, "le registre produit une table"
    for name, chain in chains.items():
        assert chain, "chaque entree garde au moins un ancetre"
        assert name not in chain, "aucune entree ne doit se auto-referencer"
        for ancestor in chain:
            assert ancestor in chains, "le parcours s'arrete sur un maillon connu"


def test_indexes_of_names() -> None:
    assert org.old_index_of("3.9-Compression.ipynb") == "3.9"
    assert org.old_index_of("2.3b-Naive-Bayes.ipynb") == "2.3b"
    assert org.old_index_of("04-Filters.ipynb") == "04"
    assert org.old_index_of("03_CRF_Etiquetage_Sequentiel.ipynb") == "03"
    assert org.old_index_of("10h_Roofline_Memory_Bandwidth.ipynb") == "10h"
    assert org.old_index_of("DL-09-C.ipynb") is None
    assert org.old_index_of("3D_CNN.ipynb") is None
    assert org.new_index_of(TARGET) == "DL-09"
    assert org.new_index_of("MLC-03b-Naive-Bayes-Python.ipynb") == "MLC-03b"
    assert org.new_index_of("3.9-C.ipynb") is None
    assert org.new_index_of("DL.ipynb") is None


def test_label_carries_old_index() -> None:
    assert org.label_carries("3.9", "3.9")
    assert org.label_carries("3.9 — Compression", "3.9")
    assert org.label_carries("`3.9`", "3.9")
    assert not org.label_carries("3.9d", "3.9")
    assert not org.label_carries("13.9", "3.9")
    assert not org.label_carries("ML-Cours-3.9-C", "3.9")
    assert not org.label_carries("Compression", "3.9")


def test_scan_text_positive_and_negative() -> None:
    positive = "voir [3.9](%s) puis [3.9 — Compression](%s)" % (TARGET, TARGET)
    findings = org.scan_text(positive, "t.md", MAPPING)
    assert [finding["new_index"] for finding in findings] == ["DL-09", "DL-09"]
    assert all(finding["old_index"] == "3.9" for finding in findings)

    negative = [
        "[DL-09](%s)" % TARGET,
        "[3.9d](%s)" % TARGET,
        "[13.9](%s)" % TARGET,
        "[3.9](Autre-Carnet.ipynb)",
        "[Compression](%s)" % TARGET,
    ]
    for text in negative:
        assert org.scan_text(text, "t.md", MAPPING) == [], text


def test_series_prefix_with_space_is_aligned() -> None:
    rag = {"RAG-01-Hands-On-Grounding-Python.ipynb": ["01-Hands-On-Grounding.ipynb"]}
    assert org.scan_text("[RAG 01 — Hands-On](RAG-01-Hands-On-Grounding-Python.ipynb)", "t.md", rag) == []
    assert len(org.scan_text("[01 — Hands-On](RAG-01-Hands-On-Grounding-Python.ipynb)", "t.md", rag)) == 1


def test_scan_tree_reads_prose_and_markdown_cells_only(tmp_path: Path) -> None:
    (tmp_path / "MyIA.AI.Notebooks").mkdir()
    (tmp_path / "MyIA.AI.Notebooks" / "README.md").write_text(
        "[3.1](DL-01-Retropropagation-Python.ipynb)\n", encoding="utf-8"
    )
    notebook = {
        "cells": [
            {"cell_type": "markdown", "source": ["voir [3.1](", "DL-01-Retropropagation-Python.ipynb)"]},
            {"cell_type": "code", "source": ["print('[3.1](DL-01-Retropropagation-Python.ipynb)')"], "outputs": []},
        ]
    }
    (tmp_path / "MyIA.AI.Notebooks" / "nb.ipynb").write_text(json.dumps(notebook), encoding="utf-8")
    (tmp_path / "node_modules").mkdir()
    (tmp_path / "node_modules" / "x.md").write_text("[3.1](DL-01-Retropropagation-Python.ipynb)\n", encoding="utf-8")

    chains = {"DL-01-Retropropagation-Python.ipynb": ["3.1-Retropropagation.ipynb"]}
    findings = org.scan(tmp_path, chains)
    origins = sorted(finding["origin"] for finding in findings)
    assert origins == ["MyIA.AI.Notebooks/README.md", "MyIA.AI.Notebooks/nb.ipynb#cell0"]
    summary = org.summarize(findings)
    assert summary["count"] == 2
    assert summary["files"] == 2
    assert summary["families"] == {"DL": 2}


def test_worktree_sous_un_dossier_exclu_est_mesure(tmp_path: Path) -> None:
    """Un worktree loge sous ``.tmp/`` se mesure : seuls comptent les dossiers DANS la racine."""
    racine = tmp_path / ".tmp" / "wt"
    (racine / "docs").mkdir(parents=True)
    (racine / "docs" / "a.md").write_text("[3.1](DL-01-X-Python.ipynb)\n", encoding="utf-8")
    (racine / ".tmp").mkdir()
    (racine / ".tmp" / "b.md").write_text("[3.1](DL-01-X-Python.ipynb)\n", encoding="utf-8")
    vus = sorted(p.relative_to(racine).as_posix() for p in org.iter_scannable(racine))
    assert vus == ["docs/a.md"]


def test_cli_fail_exit_code(monkeypatch) -> None:
    monkeypatch.setattr(org, "scan", lambda: [{"origin": "a.md", "new_index": "DL-09"}])
    assert org.main(["--fail"]) == 1
    monkeypatch.setattr(org, "scan", lambda: [])
    assert org.main(["--fail"]) == 0
