#!/usr/bin/env python3
"""Temoins de l'entree de registre ChoixSocial-10 (#30490, tranche F1).

L'entree `choixsocial-10-manipulation-strategique-multiwinner.yaml` declare dix
grandeurs, comparees sur les cotes du triplet (Python, C#, Rust). Neuf grandeurs
comparent le Python et le Rust (identiques au caractere pres), le cote C# y etant
declare ABSENT avec sa divergence mesuree (convention de texte differente : accents,
sans ` (top-k)`, comites en lettres separees par `|`); la dixieme (la validation
croisee force brute / Z3) n'existe que sur le cote C# (reference: csharp, les cellules
correspondantes Python et Rust etant des stubs d'exercice vides). Ces tests sont les
temoins de l'entree :

- **positif** : l'entree est conforme, et chaque cote ABSENT porte un motif ;
- **negatif** : une sortie alteree est detectee ;
- **negatif** : une absence DEMENTIE est detectee -- une declaration d'absence ne peut
  pas servir a cacher une divergence.

Run: python -m pytest scripts/tests/test_rust_conformance_choixsocial_10.py -q
"""
import json
import shutil
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "scripts" / "notebook_tools"))

import check_rust_conformance as crc  # noqa: E402

REGISTRY = ROOT / "scripts" / "notebook_tools" / "rust_conformance.d"
BASE = ("MyIA.AI.Notebooks/GameTheory/SocialChoice/"
        "ChoixSocial-10-Manipulation-Strategique-MultiWinner-")
PY = BASE + "Python.ipynb"
CS = BASE + "CSharp.ipynb"
RS = BASE + "Rust.ipynb"


def _entry(report: dict) -> dict:
    return next(e for e in report["entries"]
                if (e["source"] or "").startswith("choixsocial-10"))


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


def _sortie_cell(notebook: Path, cell_index: int) -> str:
    """Texte complet des sorties d'une cellule de code (parties concatenees)."""
    nb = json.loads(notebook.read_text(encoding="utf-8"))
    parts = []
    for output in nb["cells"][cell_index].get("outputs") or []:
        if "text" in output:
            parts.append("".join(output["text"]))
        data = output.get("data") or {}
        if "text/plain" in data:
            parts.append("".join(data["text/plain"]))
    return "".join(parts)


def _imposer_sortie(notebook: Path, cell_index: int, texte: str) -> None:
    """Remplace TOUTES les sorties d'une cellule de code par un unique stream.

    Le jumeau C# stocke ses sorties en morceaux caracter par caracter (le kernel
    .NET Interactive n'emette pas de blocs) : on ne peut pas y faire un
    remplacement de fragment. On ecrase donc la cellule en bloc avec le texte
    exact voulu (ici, celui du cote de reference).
    """
    nb = json.loads(notebook.read_text(encoding="utf-8"))
    nb["cells"][cell_index]["outputs"] = [
        {"output_type": "stream", "name": "stdout", "text": [texte]}]
    notebook.write_text(json.dumps(nb, ensure_ascii=False, indent=1),
                        encoding="utf-8")


def test_l_entree_est_conforme():
    """POSITIF : l'entree declaree est conforme sur les cotes mesures."""
    rc, report = crc.run(REGISTRY, ROOT, "choixsocial-10")
    assert rc == 0, json.dumps(report, ensure_ascii=False)
    entry = _entry(report)
    assert entry["status"] == "OK"
    assert len(entry["measures"]) == 10
    assert all(m["status"] == "OK" for m in entry["measures"])


def test_les_cotes_absents_sont_declares_et_motives():
    """POSITIF : chaque cote ABSENT porte un motif ; les grandeurs Python/Rust
    portent bien deux valeurs mesurees ; la grandeur propre au C# est referencee
    du cote csharp."""
    rc, report = crc.run(REGISTRY, ROOT, "choixsocial-10")
    assert rc == 0
    entry = _entry(report)
    n_absent = 0
    for mesure in entry["measures"]:
        for side, motif in mesure["absent"].items():
            assert motif.strip(), f"cote ABSENT sans motif : {mesure['id']}/{side}"
            n_absent += 1
    # neuf grandeurs declarent le C# ABSENT, la dixieme declare Python et Rust ABSENT
    assert n_absent == 11, n_absent
    # les grandeurs comparees Python <-> Rust portent bien les deux valeurs mesurees
    for ident in ("c2_temoins_borda", "c4_points_sinceres", "c10_espace_m3",
                  "c12_pluralite_36", "c14_borda_7080", "c16_comite_cc"):
        mesure = next(m for m in entry["measures"] if m["id"] == ident)
        assert set(mesure["values"]) == {"python", "rust"}, (ident, mesure["values"])
    # la grandeur propre au C# (concordance force brute / Z3) est referencee du cote csharp
    c25 = next(m for m in entry["measures"] if m["id"] == "c25_concordance")
    assert c25["reference"] == "csharp"
    assert set(c25["values"]) == {"csharp"}, c25["values"]


def test_une_sortie_alteree_est_detectee(tmp_path):
    """NEGATIF : la taille de l'espace exhaustif alteree doit etre signalee.

    Le materiau est le triplet reel (copie dans un depot jetable) : on change un
    seul chiffre de la sortie Rust, et l'organe doit signaler la divergence sur
    la grandeur concernee.
    """
    repo = tmp_path / "repo"
    _copier(repo)
    _ecrire_sortie(repo / RS, 10, "216 profils", "217 profils")

    rc, report = crc.run(REGISTRY, repo, "choixsocial-10")
    assert rc == 1
    entry = _entry(report)
    assert entry["status"] == "DIVERGENCE"
    assert any("c10_espace_m3" in f for f in entry["findings"]), entry["findings"]


def test_une_absence_dementie_est_detectee(tmp_path):
    """NEGATIF : une absence declaree puis contredite doit echouer.

    On fait porter au cote C# (declare ABSENT sur la grandeur des points sinceres)
    EXACTEMENT la valeur de reference Python : l'organe doit signaler l'absence
    dementie -- declarer une absence ne peut pas servir a cacher une divergence.
    """
    repo = tmp_path / "repo"
    _copier(repo)
    # on fait porter au cote C# (declare ABSENT sur les grandeurs de la cellule 4
    # Python) le texte EXACT de la cellule 4 Python : l'organe retrouve alors la
    # valeur de reference sur le cote declare absent.
    _imposer_sortie(repo / CS, 7, _sortie_cell(repo / PY, 4))

    rc, report = crc.run(REGISTRY, repo, "choixsocial-10")
    assert rc == 1
    entry = _entry(report)
    assert entry["status"] == "DIVERGENCE"
    assert any("absence dementie" in f for f in entry["findings"]), entry["findings"]
