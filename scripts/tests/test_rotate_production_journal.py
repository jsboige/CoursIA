"""Temoins de la rotation du journal de production (#32481, tranche 2).

Chaque temoin doit **echouer avant** et **passer apres** la correction.
Le plus exigeant d'entre eux (`test_une_archive_tronquee_invalide_la_preuve`)
**mord** : il fabrique une archive tronquee et exige que la preuve la
refuse -- sans lui, un script qui compterait ses propres lignes pourrait
rendre un succes sur un journal amputé.
"""

from __future__ import annotations

import gzip
import json
import os
import sys
from pathlib import Path

import pytest

_COORD_DIR = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "coordination"
)
if _COORD_DIR not in sys.path:
    sys.path.insert(0, _COORD_DIR)

import rotate_production_journal as organe  # noqa: E402


def ecrire_journal(chemin: Path, lignes: int = 12) -> None:
    """Un journal de `lignes` lignes JSON."""
    chemin.parent.mkdir(parents=True, exist_ok=True)
    with chemin.open("w", encoding="utf-8", newline="\n") as flux:
        for index in range(lignes):
            flux.write(json.dumps({"pr": 1000 + index, "verdict": "merged"}) + "\n")


def _executer(journal: Path, tmp_path: Path, **kwargs) -> tuple[int, dict]:
    code, rapport = organe.executer(
        journal,
        force=True,
        sandbox=tmp_path / "sandbox",
        manifeste=tmp_path / "manifeste.json",
        quiet_seconds=0.0,
        **kwargs,
    )
    return code, rapport


def test_le_chemin_du_journal_produit_est_celui_de_merge_ready():
    """Le script vise le MEME journal que l'organe `merge_ready`.

    Deux derives du chemin feraient tourner un journal qui n'est pas lu par
    l'organe : la preuve porterait alors sur le mauvais fichier.
    """
    try:
        import merge_ready
    except Exception:  # pragma: no cover - dependances larges de l'organe
        pytest.skip("merge_ready n'est pas importable dans cet environnement")

    assert organe.default_journal_path() == merge_ready.default_journal_path()


def test_la_rotation_preserve_le_nombre_de_lignes(tmp_path):
    """Une rotation sur un journal de travail : les lignes sont laes.

    L'archive porte les lignes, le journal courant est neuf, et le total
    des pieces -- ce que lisent les lecteurs de l'organe -- est inchange.
    """
    journal = tmp_path / "journal.jsonl"
    ecrire_journal(journal, 12)

    code, rapport = _executer(journal, tmp_path)

    assert code == 0, rapport["raison"]
    assert rapport["rotated"] is True
    assert rapport["preuve"]["avant"]["lignes"] == 12
    assert rapport["preuve"]["lignes_apres"] == 12
    assert rapport["preuve"]["delta_concurrent"] == 0
    archive = Path(rapport["preuve"]["archive"]["chemin"])
    assert archive.exists()
    assert organe._total_lignes(journal) == 12


def test_le_manifest_repose_la_preuve(tmp_path):
    """Le manifeste porte les preuves chiffrees de la rotation."""
    journal = tmp_path / "journal.jsonl"
    ecrire_journal(journal, 7)

    code, rapport = _executer(journal, tmp_path)

    assert code == 0, rapport["raison"]
    manifeste = json.loads((tmp_path / "manifeste.json").read_text(encoding="utf-8"))
    assert manifeste["rotated"] is True
    preuve = manifeste["preuve"]
    assert preuve["avant"]["lignes"] == 7
    assert preuve["lignes_apres"] == 7
    assert preuve["prefixe_ok"] is True
    assert len(preuve["archive"]["sha256"]) == 64
    assert preuve["archive"]["sha256"] == preuve["prefixe_sha256"]


def test_une_archive_tronquee_invalide_la_preuve(tmp_path, monkeypatch):
    """Une archive amputee doit faire ECHOUER la preuve.

    C'est le temoin qui mord : il fabrique une archive qui a perdu des
    octets et exige que la procedure refuse (sortie 1) au lieu d'annoncer
    une reussite. Sans lui, un compte de lignes qui ne verifie rien
    declarerait le journal intact.
    """
    journal = tmp_path / "journal.jsonl"
    ecrire_journal(journal, 20)
    reel = organe.rotate

    def rotate_tronque(chemin, **kwargs):
        rapport = reel(chemin, **kwargs)
        if Path(chemin) != journal:
            # L'exercice sur copie passe : seule l'archive de production
            # est amputee -- c'est la preuve de PRODUCTION qui doit mordre.
            return rapport
        archive = Path(rapport["archive"])
        donnees = gzip.decompress(archive.read_bytes())
        # On garde la moitie des lignes : la ligne-perimee disparue.
        archive.write_bytes(gzip.compress(donnees[: len(donnees) // 2]))
        return rapport

    monkeypatch.setattr(organe, "rotate", rotate_tronque)

    code, rapport = _executer(journal, tmp_path)

    assert code == 1, "une archive tronquee ne peut pas valider la preuve"
    assert "preuve" in rapport["raison"]
    assert rapport["preuve"]["prefixe_ok"] is False


def test_un_journal_en_ecriture_est_refuse(tmp_path, monkeypatch):
    """Un journal qui bouge n'est pas tourne : la preuve porterait ailleurs."""
    journal = tmp_path / "journal.jsonl"
    ecrire_journal(journal, 5)
    avant = journal.read_bytes()
    monkeypatch.setattr(organe, "_journal_calme", lambda *a, **k: False)

    code, rapport = _executer(journal, tmp_path)

    assert code == 1
    assert "ecriture" in rapport["raison"]
    assert journal.read_bytes() == avant


def test_le_dry_run_ne_deplace_rien(tmp_path):
    """Le dry-run mesure et decrit ; aucune piece ne bouge."""
    journal = tmp_path / "journal.jsonl"
    ecrire_journal(journal, 4)
    avant = journal.read_bytes()

    code, rapport = organe.executer(
        journal, dry_run=True, sandbox=tmp_path / "sandbox", quiet_seconds=0.0
    )

    assert code == 0
    assert rapport["rotated"] is False
    assert journal.read_bytes() == avant
    assert organe.archive_paths(journal) == []
