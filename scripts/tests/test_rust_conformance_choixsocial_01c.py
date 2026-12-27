#!/usr/bin/env python3
"""Temoins de l'entree de registre ChoixSocial-01c (#30490, tranche F2).

L'entree `choixsocial-01c-paradoxe-nonparticipation-noshow.yaml` declare dix
grandeurs, comparees sur les trois cotes du triplet (Python, C#, Rust), avec
quatre cotes declares ABSENT et motives. Ces tests sont les temoins de
l'entree :

- **positif** : l'entree est conforme, et chaque cote ABSENT porte un motif ;
- **negatif** : une sortie alteree est detectee ;
- **negatif** : une absence DEMENTIE est detectee -- une declaration
  d'absence ne peut pas servir a cacher une divergence.

Run: python -m pytest scripts/tests/test_rust_conformance_choixsocial_01c.py -q
"""
import json
import shutil
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "scripts" / "notebook_tools"))

import check_rust_conformance as crc  # noqa: E402

REGISTRY = ROOT / "scripts" / "notebook_tools" / "rust_conformance.d"
BASE = ("MyIA.AI.Notebooks/GameTheory/SocialChoice/"
        "ChoixSocial-01c-Paradoxe-NonParticipation-NoShow-")
PY = BASE + "Python.ipynb"
CS = BASE + "CSharp.ipynb"
RS = BASE + "Rust.ipynb"

#: Les grandeurs mesurees sur les TROIS cotes (les autres en mesurent deux).
TRIPARTITES = ("c4_profils_total", "c4_no_show_borda", "c7_verdict",
                "c13_ex2", "c14_ex3")

#: L'entree de registre, dont on lit les index de cellule.
FICHIER_ENTREE = "choixsocial-01c-paradoxe-nonparticipation-noshow.yaml"


def _entree() -> dict:
    """L'entree de registre (le fichier YAML est une liste d'entrees)."""
    data = yaml.safe_load((REGISTRY / FICHIER_ENTREE).read_text(encoding="utf-8"))
    return data[0] if isinstance(data, list) else data


def _cellule(mesure_id: str, side: str) -> int:
    """L'index de cellule declare pour une grandeur et un cote.

    L'index est lu dans le registre et jamais ecrit en dur : l'ajout d'une
    cellule en tete d'un jumeau (une vignette) decale les index, et un temoin
    qui garderait un index fige testerait une cellule vide au lieu de la
    grandeur annoncee.
    """
    mesure = next(m for m in _entree()["measures"] if m["id"] == mesure_id)
    return mesure["sides"][side]["cell"]


def _entry(report: dict) -> dict:
    return next(e for e in report["entries"]
                if (e["source"] or "").startswith("choixsocial-01c"))


def _copier(repo: Path) -> None:
    """Copie les trois carnets du triplet dans un depot jetable."""
    for rel in (PY, CS, RS):
        target = repo / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / rel, target)


def _ecrire_sortie(notebook: Path, cell_index: int, ancien: str, nouveau: str) -> None:
    """Remplace un fragment de texte dans la sortie d'une cellule de code."""
    nb = json.loads(notebook.read_text(encoding="utf-8"))
    cell = nb["cells"][cell_index]
    trouve = False
    for output in cell.get("outputs") or []:
        if "text" in output:
            trouve = trouve or any(ancien in str(part) for part in output["text"])
            output["text"] = [str(part).replace(ancien, nouveau)
                              for part in output["text"]]
        data = output.get("data") or {}
        if "text/plain" in data:
            trouve = trouve or any(ancien in str(part) for part in data["text/plain"])
            data["text/plain"] = [str(part).replace(ancien, nouveau)
                                  for part in data["text/plain"]]
    assert trouve, f"le fragment {ancien!r} n'est pas dans la cellule {cell_index}"
    notebook.write_text(json.dumps(nb, ensure_ascii=False, indent=1),
                         encoding="utf-8")


def _recopier_sortie(source: Path, source_cell: int,
                     cible: Path, cible_cell: int) -> None:
    """Recopie les sorties d'une cellule dans une autre cellule d'un autre carnet.

    Sert a contrer une declaration d'absence : on dote le cote declare ABSENT
    des sorties de la reference, sans toucher au reste du carnet.
    """
    src = json.loads(source.read_text(encoding="utf-8"))
    dst = json.loads(cible.read_text(encoding="utf-8"))
    sorties = src["cells"][source_cell].get("outputs") or []
    assert sorties, f"la cellule {source_cell} de {source.name} n'a pas de sortie"
    dst["cells"][cible_cell]["outputs"] = sorties
    cible.write_text(json.dumps(dst, ensure_ascii=False, indent=1),
                     encoding="utf-8")


def test_l_entree_est_conforme():
    """POSITIF : l'entree declaree est conforme sur les cotes mesures."""
    rc, report = crc.run(REGISTRY, ROOT, "choixsocial-01c")
    assert rc == 0, json.dumps(report, ensure_ascii=False)
    entry = _entry(report)
    assert entry["status"] == "OK"
    assert len(entry["measures"]) == 10
    assert all(m["status"] == "OK" for m in entry["measures"])


def test_les_cotes_absents_sont_declares_et_motives():
    """POSITIF : chaque cote ABSENT porte un motif, et les grandeurs
    tripartites portent bien trois valeurs mesurees."""
    rc, report = crc.run(REGISTRY, ROOT, "choixsocial-01c")
    assert rc == 0
    entry = _entry(report)
    for mesure in entry["measures"]:
        for side, motif in mesure["absent"].items():
            assert motif.strip(), f"cote ABSENT sans motif : {mesure['id']}/{side}"
    for ident in TRIPARTITES:
        mesure = next(m for m in entry["measures"] if m["id"] == ident)
        assert set(mesure["values"]) == {"python", "csharp", "rust"}, (ident, mesure["values"])


def test_une_sortie_alteree_est_detectee(tmp_path):
    """NEGATIF : le nombre de profils altere doit etre signale.

    Le materiau est le triplet reel (copie dans un depot jetable) : on change
    un seul chiffre de la sortie Python, et l'organe doit signaler la
    divergence sur la grandeur concernee.
    """
    repo = tmp_path / "repo"
    _copier(repo)
    _ecrire_sortie(repo / PY, _cellule("c4_profils_total", "python"),
                   "2,779,920", "2,779,921")

    rc, report = crc.run(REGISTRY, repo, "choixsocial-01c")
    assert rc == 1
    entry = _entry(report)
    assert entry["status"] == "DIVERGENCE"
    assert any("c4_profils_total" in f for f in entry["findings"]), entry["findings"]


def test_une_absence_dementie_est_detectee(tmp_path):
    """NEGATIF : une absence declaree puis contredite doit echouer.

    On dote la cellule Rust declaree ABSENT des sorties de la reference (la
    figure rendue par le jumeau Python) : le cote Rust porte alors
    exactement la valeur de la reference, et l'absence declaree sur ce cote
    est MENTIE. L'organe doit le signaler -- declarer une absence ne peut
    pas servir a cacher une divergence.
    """
    repo = tmp_path / "repo"
    _copier(repo)
    _recopier_sortie(repo / PY, _cellule("c9_figure", "python"),
                      repo / RS, _cellule("c9_figure", "rust"))

    rc, report = crc.run(REGISTRY, repo, "choixsocial-01c")
    assert rc == 1
    entry = _entry(report)
    assert entry["status"] == "DIVERGENCE"
    assert any("absence dementie" in f for f in entry["findings"]), entry["findings"]
