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

    # Forme large : l'index d'une serie a prefixe est le couple serie-index.
    # La forme etroite (``old_index_of``) reste celle de l'organe de reecriture.
    assert org.old_index_of("ICT-18-ArrowOfTime.ipynb") is None
    assert org.series_index_of("ICT-18-ArrowOfTimeReversibilization-CSharp.ipynb") == "ICT-18"
    assert org.series_index_of("GameTheory-23b-Capstone-X.ipynb") == "GameTheory-23b"
    assert org.series_index_of("3.9-Compression.ipynb") is None
    assert org.series_index_of("3D_CNN.ipynb") is None
    assert org.series_index_of("DL.ipynb") is None
    assert org.series_index_of("ICT-18b-Fleche.ipynb") == "ICT-18b"
    assert org.legacy_index_of("ICT-18-ArrowOfTime.ipynb") == "ICT-18"
    assert org.legacy_index_of("03_CRF_Etiquetage_Sequentiel.ipynb") == "03"
    assert org.legacy_index_of("Compression.ipynb") is None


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


def test_ledger_lit_les_anciens_noms_a_prefixe_de_serie(tmp_path: Path) -> None:
    """Une serie qui preface ses carnets garde la chaine de ses renumerotations.

    L'index etait lu sur le premier segment du nom seul : ``ICT`` n'est pas
    un nombre, la chaine restait vide et la mesure rendait zero sur toute la
    famille (28 carnets d'ICT-Series apres la bande G4, #34189).
    """
    ledger = tmp_path / "ledger"
    ledger.mkdir()
    (ledger / "g4.tsv").write_text(
        "ancien\tnouveau\tdate\tlane\n"
        "ICT/ICT-18-ArrowOfTime.ipynb\tICT/ICT-14-ArrowOfTime.ipynb\t2026-12-23\tlane\n"
        "ICT/ICT-14-FreeEnergySurprise-Python.ipynb\tICT/ICT-10-FreeEnergySurprise-Python.ipynb\t2026-12-23\tlane\n",
        encoding="utf-8",
    )
    chains = org.load_rename_chains(ledger)
    assert chains == {
        "ICT-14-ArrowOfTime.ipynb": ["ICT-18-ArrowOfTime.ipynb"],
        "ICT-10-FreeEnergySurprise-Python.ipynb": ["ICT-14-FreeEnergySurprise-Python.ipynb"],
    }
    assert org.chain_indexes(chains["ICT-10-FreeEnergySurprise-Python.ipynb"]) == ["ICT-14"]


def test_changement_de_titre_a_index_constant_ne_cree_pas_de_dette(tmp_path: Path) -> None:
    """L'ancetre qui porte deja l'index canonique n'entre pas dans la chaine.

    Dans une serie a prefixe tout nom porte un index : un changement de titre
    (``ICT-14-ArrowOfTime -> ICT-14-ArrowOfTimeReversibilization-Python``) ne
    laisse aucun index perime. Le parcours continue vers les ancetres plus
    anciens, eux, porteurs d'un autre index.
    """
    ledger = tmp_path / "ledger"
    ledger.mkdir()
    (ledger / "g4.tsv").write_text(
        "ancien\tnouveau\tdate\tlane\n"
        "ICT/ICT-18-ArrowOfTime.ipynb\tICT/ICT-14-ArrowOfTime.ipynb\t2026-12-23\tlane\n",
        encoding="utf-8",
    )
    (ledger / "titre.tsv").write_text(
        "ancien\tnouveau\tdate\tlane\n"
        "ICT/ICT-14-ArrowOfTime.ipynb\tICT/ICT-14-ArrowOfTimeReversibilization-Python.ipynb\t2026-12-30\tlane\n",
        encoding="utf-8",
    )
    chains = org.load_rename_chains(ledger)
    assert chains == {
        "ICT-14-ArrowOfTime.ipynb": ["ICT-18-ArrowOfTime.ipynb"],
        "ICT-14-ArrowOfTimeReversibilization-Python.ipynb": ["ICT-18-ArrowOfTime.ipynb"],
    }

    seul = tmp_path / "seul"
    seul.mkdir()
    (seul / "titre.tsv").write_text(
        "ancien\tnouveau\tdate\tlane\n"
        "ICT/ICT-14-ArrowOfTime.ipynb\tICT/ICT-14-ArrowOfTimeReversibilization-Python.ipynb\t2026-12-30\tlane\n",
        encoding="utf-8",
    )
    chains = org.load_rename_chains(seul)
    assert chains == {"ICT-14-ArrowOfTimeReversibilization-Python.ipynb": []}
    target = "ICT-14-ArrowOfTimeReversibilization-Python.ipynb"
    assert org.scan_text("[ICT-14 — Flèche du temps](%s)" % target, "t.md", chains) == []


def test_serie_a_prefixe_le_prefixe_ne_masque_pas_un_index_perime() -> None:
    """Le prefixe figure dans tout libelle de la serie : il ne prouve rien.

    Un index y se recycle : ``ICT-14`` a designe l'energie libre (devenue
    ``ICT-10``) avant de designer la fleche du temps (ancienne ``ICT-18``).
    Seule la CIBLE dit quel index est perime.
    """
    chains = {
        "ICT-14-ArrowOfTimeReversibilization-Python.ipynb": [
            "ICT-18-ArrowOfTimeReversibilization-Python.ipynb"
        ],
        "ICT-10-FreeEnergySurprise-Python.ipynb": ["ICT-14-FreeEnergySurprise-Python.ipynb"],
    }
    arrow = "ICT-14-ArrowOfTimeReversibilization-Python.ipynb"
    free = "ICT-10-FreeEnergySurprise-Python.ipynb"

    perimes = "voir [ICT-18 — Flèche du temps](%s) puis [ICT-14 — Énergie libre](%s)" % (arrow, free)
    findings = org.scan_text(perimes, "t.md", chains)
    assert [(f["old_index"], f["new_index"]) for f in findings] == [
        ("ICT-18", "ICT-14"),
        ("ICT-14", "ICT-10"),
    ]

    alignes = [
        "[ICT-14 — Flèche du temps](%s)" % arrow,
        "[ICT-10 — Énergie libre](%s)" % free,
        "[ICT-14b — Budget de réversibilité](%s)" % arrow,
        "[ICT 14 — flèche du temps](%s)" % arrow,
        "[Flèche du temps](%s)" % arrow,
        "[14 — Flèche du temps](%s)" % arrow,
    ]
    for text in alignes:
        assert org.scan_text(text, "t.md", chains) == [], text

    # La forme courte ne vaut que pour l'index courant : le numero ancien en
    # tete reste une dette.
    restes = org.scan_text("[18 — Flèche du temps](%s)" % arrow, "t.md", chains)
    assert [finding["old_index"] for finding in restes] == ["ICT-18"]


def test_serie_a_prefixe_long_forme_courte_et_provenance_annoncee() -> None:
    """``05b — Ondelettes 1D (ex WS-00a)`` est a jour ; ``WS-00a — …`` ne l'est pas.

    La serie passe d'un prefixe court (``WS``) a un prefixe long
    (``SignalProcessing``) et affiche le numero seul. L'ancien index y est une
    provenance annoncee, pas un identifiant que le lecteur suivrait.
    """
    target = "SignalProcessing-05b-Ondelettes-1D-From-Scratch-Python.ipynb"
    chains = {target: ["WS-00a-Ondelettes-1D-Python.ipynb"]}
    alignes = [
        "[05b — Ondelettes 1D (ex WS-00a)](%s)" % target,
        "[SignalProcessing 05b — Ondelettes 1D (ex WS-00a)](%s)" % target,
        "[SignalProcessing-05b — Ondelettes 1D](%s)" % target,
    ]
    for text in alignes:
        assert org.scan_text(text, "t.md", chains) == [], text

    restes = org.scan_text("[WS-00a — Ondelettes 1D](%s)" % target, "t.md", chains)
    assert [(finding["old_index"], finding["new_index"]) for finding in restes] == [
        ("WS-00a", "SignalProcessing-05b")
    ]


def test_chaine_mixte_index_puis_prefixe_de_serie() -> None:
    """``13-Epsilon -> ICT-13-Epsilon -> ICT-09-EpsilonMachine`` : les deux index se lisent."""
    chains = {
        "ICT-09-EpsilonMachine-Python.ipynb": [
            "ICT-13-Epsilon.ipynb",
            "13-Epsilon.ipynb",
        ]
    }
    target = "ICT-09-EpsilonMachine-Python.ipynb"
    assert org.chain_indexes(chains[target]) == ["ICT-13", "13"]
    assert [f["old_index"] for f in org.scan_text("[ICT-13](%s)" % target, "t.md", chains)] == ["ICT-13"]
    assert [f["old_index"] for f in org.scan_text("[13](%s)" % target, "t.md", chains)] == ["13"]
    for text in ["[ICT-09 — machine epsilon](%s)" % target, "[ICT 09](%s)" % target]:
        assert org.scan_text(text, "t.md", chains) == [], text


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
