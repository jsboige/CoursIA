"""Verifie la provenance des corpus declares par le schema coursia_corpus_provenance_v1.

Le carnet InformationTheory-01b lit le corpus ``data/alice_en.txt`` (Alice's
Adventures in Wonderland, domaine public). Le fichier
``data/alice_en.provenance.json`` declare son empreinte sha256 et ses mesures
(octets, caracteres, lignes) ; rien ne verifiait jusqu'ici que le corpus sur le
disque tient ces declarations.

Le test balaie le depot a la recherche de chaque ``*.provenance.json`` portant
le schema ``coursia_corpus_provenance_v1`` et compare, pour chaque source :
empreinte sha256, octets, caracteres, lignes. Un temoin negatif altere d'un
seul octet une copie du corpus et verifie que le meme controle detecte
l'ecart (l'empreinte devient fausse).
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

import pytest

SCHEMA = "coursia_corpus_provenance_v1"
REPO_ROOT = Path(__file__).resolve().parents[2]
NOTEBOOKS_ROOT = REPO_ROOT / "MyIA.AI.Notebooks"
INFORMATION_THEORY_DATA = (
    NOTEBOOKS_ROOT
    / "SciencesCalcul"
    / "Informatique"
    / "InformationTheory"
    / "data"
)


def mesurer(contenu: bytes) -> dict[str, int | str]:
    """Empreinte et mesures d'un contenu de corpus (meme unite que le manifeste)."""
    texte = contenu.decode("utf-8")
    return {
        "sha256": hashlib.sha256(contenu).hexdigest(),
        "octets": len(contenu),
        "caracteres": len(texte),
        "lignes": len(texte.splitlines()),
    }


def controler_source(base_dir: Path, source: dict[str, Any]) -> list[str]:
    """Ecart entre la provenance declaree et le fichier sur le disque.

    Rend une liste vide si tout concorde. Le meme controle sert au temoin
    negatif : c'est lui qui doit detecter une copie alteree.
    """
    chemin = base_dir / source["path"]
    if not chemin.is_file():
        return [f"{source['path']} : fichier absent"]
    mesures = mesurer(chemin.read_bytes())
    ecarts: list[str] = []
    if mesures["sha256"] != source["sha256"]:
        ecarts.append(
            f"{source['path']} : sha256 {mesures['sha256']} != declare {source['sha256']}"
        )
    declarees = source["mesures"]
    for cle in ("octets", "caracteres", "lignes"):
        if mesures[cle] != declarees[cle]:
            ecarts.append(
                f"{source['path']} : {cle} {mesures[cle]} != declare {declarees[cle]}"
            )
    return ecarts


def trouver_manifestes() -> list[Path]:
    """Tous les *.provenance.json du depot portant le schema v1."""
    manifestes: list[Path] = []
    if not NOTEBOOKS_ROOT.is_dir():
        return manifestes
    for chemin in sorted(NOTEBOOKS_ROOT.rglob("*.provenance.json")):
        try:
            donnees = json.loads(chemin.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            continue
        if isinstance(donnees, dict) and donnees.get("schema") == SCHEMA:
            manifestes.append(chemin)
    return manifestes


def test_au_moins_un_manifeste_v1_du_corpus_alice() -> None:
    """Le corpus lu par InformationTheory-01b est declare au schema v1."""
    manifeste = INFORMATION_THEORY_DATA / "alice_en.provenance.json"
    assert manifeste.is_file(), f"manifeste attendu absent : {manifeste}"
    donnees = json.loads(manifeste.read_text(encoding="utf-8"))
    assert donnees["schema"] == SCHEMA
    chemins = [source["path"] for source in donnees["sources"]]
    assert "data/alice_en.txt" in chemins


def test_chaque_provenance_v1_concorde_avec_le_corpus() -> None:
    """Empreinte, octets, caracteres et lignes de chaque source concordent."""
    manifestes = trouver_manifestes()
    assert manifestes, "aucun manifeste coursia_corpus_provenance_v1 trouve"
    ecarts: list[str] = []
    sources_vues = 0
    for manifeste in manifestes:
        donnees = json.loads(manifeste.read_text(encoding="utf-8"))
        # Le manifeste vit dans data/ et declare "data/alice_en.txt" : le chemin
        # se resout depuis le dossier de la serie (parent de data/), comme le
        # code_notebook declare dans la meme entree.
        repertoire = manifeste.parent
        for candidat in (manifeste.parent, manifeste.parent.parent):
            if any((candidat / s["path"]).exists() for s in donnees.get("sources", [])):
                repertoire = candidat
                break
        for source in donnees.get("sources", []):
            sources_vues += 1
            ecarts.extend(
                f"{manifeste.relative_to(REPO_ROOT)} : {ecart}"
                for ecart in controler_source(repertoire, source)
            )
    assert sources_vues > 0, "les manifestes v1 ne declarent aucune source"
    assert not ecarts, "ecarts de provenance :\n" + "\n".join(ecarts)


def test_temoin_negatif_copie_alteree_d_un_octet(tmp_path: Path) -> None:
    """Une copie alteree d'un octet fait echouer le meme controle."""
    manifeste = INFORMATION_THEORY_DATA / "alice_en.provenance.json"
    donnees = json.loads(manifeste.read_text(encoding="utf-8"))
    source = next(s for s in donnees["sources"] if s["path"] == "data/alice_en.txt")
    original = (INFORMATION_THEORY_DATA / "alice_en.txt").read_bytes()

    # Copie conforme dans la meme arborescence relative que le corpus du depot
    # (data/alice_en.txt depuis le dossier de la serie = tmp_path) : le controle passe.
    copie_saine = tmp_path / "data" / "alice_en.txt"
    copie_saine.parent.mkdir(parents=True)
    copie_saine.write_bytes(original)
    assert controler_source(tmp_path, source) == []

    # Un seul octet change (la premiere lettre du recit) : l'empreinte differe.
    altere = bytearray(original)
    position = original.index(b"Down the Rabbit-Hole")
    altere[position] = ord("d") if altere[position] == ord("D") else ord("D")
    assert altere[position] != original[position]
    copie_alteree = tmp_path / "data" / "alice_en.txt"
    copie_alteree.write_bytes(bytes(altere))
    ecarts = controler_source(tmp_path, source)
    assert any("sha256" in ecart for ecart in ecarts), (
        "la copie alteree d'un octet doit faire echouer le controle d'empreinte"
    )
    assert len(bytes(altere)) == len(original), "le temoin ne change que la valeur d'un octet"


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(pytest.main([__file__, "-q"]))
