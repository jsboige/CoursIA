"""Tests de la rotation du journal de ``merge_ready`` (#32481).

Le journal de production (``%LOCALAPPDATA%/CoursIA/merge_ready/journal.jsonl``)
pesait 202 462 788 octets au 2026-12-16 13:16Z. Ce module le fait tourner en
une archive compressee, et les lecteurs doivent voir **un seul journal**.

Ce que ces tests verrouillent, et pourquoi :

- la rotation **ne perd aucune ligne** : le compte et l'ordre des lignes sont
  les memes avant et apres ;
- l'archive est **transparente** pour le lecteur qui segmentation les
  passages (``merge_ready_pass_timing``) : les memes lignes, les memes
  verdicts ;
- une ligne **a cheval** sur deux pieces (la rotation a intervene entre deux
  ecritures d'une ligne) est recollee, jamais coupee en deux ;
- la queue du journal se lit dans l'archive quand le fichier courant est vide
  -- sinon un journal frais se lirait comme un organe muet (**faux rouge**) ;
- une archive **illisible** est dite, jamais silentlyeusement remplacée par un
  journal vide ;
- le declencheur est **desactive par defaut** : la rotation du journal de
  production est un geste explicite.

Aucun reseau, aucun journal reel : chaque test ecrit son propre JSONL dans
``tmp_path``.
"""

from __future__ import annotations

import gzip
import importlib.util
import json
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
COORD = HERE.parent / "coordination"
JOURNAL_PATH = COORD / "merge_ready_journal.py"
TIMING_PATH = COORD / "merge_ready_pass_timing.py"
INSTALL_PATH = COORD / "install_merge_ready_task.py"


def _charger(path: Path, nom: str):
    """Charge un module par chemin (les modules voisins ne sont pas des paquets)."""
    spec = importlib.util.spec_from_file_location(nom, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[nom] = module
    spec.loader.exec_module(module)
    return module


journal = _charger(JOURNAL_PATH, "merge_ready_journal_under_test")
timing = _charger(TIMING_PATH, "merge_ready_pass_timing_under_test")
install = _charger(INSTALL_PATH, "install_merge_ready_task_under_test")

T0 = datetime(2026, 12, 15, 21, 30, 0, tzinfo=timezone.utc)


def ecrire_journal(path: Path, lignes: int = 5) -> list[str]:
    """Ecrit un journal synthetique et rend ses lignes."""
    contenus = []
    for i in range(lignes):
        charge = {
            "ts": (T0 + timedelta(seconds=60 * i)).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "pr": 1000 + i,
            "verdict": "would-merge" if i % 2 == 0 else "skipped",
            "reason": "duree" if i % 2 else "",
        }
        contenus.append(json.dumps(charge, ensure_ascii=False))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(contenus) + "\n", encoding="utf-8")
    return contenus


# --- la rotation ---------------------------------------------------------------


def test_la_rotation_produit_une_archive_et_un_journal_neuf(tmp_path):
    chemin = tmp_path / "journal.jsonl"
    ecrire_journal(chemin, 4)

    rapport = journal.rotate(chemin, force=True)

    assert rapport["rotated"] is True
    archives = journal.archive_paths(chemin)
    assert len(archives) == 1
    assert archives[0].name.endswith(".jsonl.gz")
    assert chemin.exists()
    assert chemin.stat().st_size == 0


def test_la_rotation_ne_perd_aucune_ligne(tmp_path):
    chemin = tmp_path / "journal.jsonl"
    avant = ecrire_journal(chemin, 7)

    journal.rotate(chemin, force=True)

    apres = [ligne.rstrip("\n") for ligne in journal.iter_journal_lines(chemin)]
    assert apres == avant


def test_les_octets_archives_sont_ceux_du_journal(tmp_path):
    chemin = tmp_path / "journal.jsonl"
    ecrire_journal(chemin, 3)
    # les octets **du fichier** (la fin de ligne reelle, CRLF ou LF), pas
    # ceux que le test croit avoir ecrit
    contenu = chemin.read_bytes().decode("utf-8")

    journal.rotate(chemin, force=True)

    archive = journal.archive_paths(chemin)[0]
    with gzip.open(archive, "rb") as handle:
        assert handle.read().decode("utf-8") == contenu


def test_la_rotation_ne_se_declenche_pas_sans_motif(tmp_path):
    chemin = tmp_path / "journal.jsonl"
    ecrire_journal(chemin, 3)

    rapport = journal.rotate(chemin)

    assert rapport["rotated"] is False
    assert journal.archive_paths(chemin) == []
    assert chemin.stat().st_size > 0


def test_le_seuil_de_taille_declenche_la_rotation(tmp_path):
    chemin = tmp_path / "journal.jsonl"
    ecrire_journal(chemin, 3)

    raison = journal.rotation_due(chemin, max_bytes=10)

    assert raison is not None and "taille" in raison


def test_le_changement_de_mois_declenche_la_rotation(tmp_path):
    chemin = tmp_path / "journal.jsonl"
    ecrire_journal(chemin, 3)
    dans_un_mois = T0 + timedelta(days=32)

    raison = journal.rotation_due(chemin, moment=dans_un_mois)

    assert raison is not None and "mois" in raison


def test_le_dry_run_ne_deplace_rien(tmp_path):
    chemin = tmp_path / "journal.jsonl"
    avant = ecrire_journal(chemin, 3)

    rapport = journal.rotate(chemin, force=True, dry_run=True)

    assert rapport["rotated"] is False
    assert journal.archive_paths(chemin) == []
    assert chemin.read_text(encoding="utf-8").splitlines() == avant


def test_une_rotation_impossible_le_dit_sans_perdre_le_journal(tmp_path, monkeypatch):
    chemin = tmp_path / "journal.jsonl"
    ecrire_journal(chemin, 3)

    def _echec(*args, **kwargs):
        raise OSError("fichier ouvert par un autre processus")

    monkeypatch.setattr(journal.os, "replace", _echec)

    rapport = journal.rotate(chemin, force=True)

    assert rapport["rotated"] is False
    assert "impossible" in rapport["raison"]
    assert chemin.exists() and chemin.stat().st_size > 0


# --- la lecture ----------------------------------------------------------------


def test_le_lecteur_voit_le_meme_journal_apres_rotation(tmp_path):
    chemin = tmp_path / "journal.jsonl"
    ecrire_journal(chemin, 6)

    lignes_avant, illisibles_avant = timing.read_journal(chemin)
    journal.rotate(chemin, force=True)
    lignes_apres, illisibles_apres = timing.read_journal(chemin)

    assert illisibles_avant == illisibles_apres == 0
    assert [ligne.pr for ligne in lignes_avant] == [ligne.pr for ligne in lignes_apres]
    assert [ligne.verdict for ligne in lignes_avant] == [ligne.verdict for ligne in lignes_apres]
    assert [ligne.index for ligne in lignes_avant] == [ligne.index for ligne in lignes_apres]


def test_une_ligne_a_cheval_sur_deux_pieces_est_recollee(tmp_path):
    chemin = tmp_path / "journal.jsonl"
    charge = {"ts": "2026-12-15T21:30:00Z", "pr": 7, "verdict": "would-merge", "reason": ""}
    brut = json.dumps(charge, ensure_ascii=False)
    coupure = len(brut) // 2
    # l'archive porte la premiere moitie, le fichier courant la seconde
    archive = tmp_path / "journal-20261215T213000Z.jsonl.gz"
    with gzip.open(archive, "wt", encoding="utf-8") as handle:
        handle.write(brut[:coupure])
    chemin.write_text(brut[coupure:] + "\n", encoding="utf-8")

    lignes = [ligne.rstrip("\n") for ligne in journal.iter_journal_lines(chemin)]

    assert len(lignes) == 1
    assert json.loads(lignes[0])["pr"] == 7


def test_la_queue_lit_l_archive_quand_le_fichier_courant_est_vide(tmp_path):
    chemin = tmp_path / "journal.jsonl"
    ecrire_journal(chemin, 5)
    journal.rotate(chemin, force=True)

    queue = journal.journal_tail(chemin, limit=3)

    assert len(queue) == 3
    assert queue[-1].endswith("}")


def test_une_archive_illisible_est_dite_pas_videe(tmp_path):
    chemin = tmp_path / "journal.jsonl"
    archive = tmp_path / "journal-20261215T213000Z.jsonl.gz"
    archive.write_bytes(b"ceci n'est pas un gzip")
    chemin.write_text('{"ts": "2026-12-15T21:30:00Z"}\n', encoding="utf-8")

    with pytest.raises(OSError):
        list(journal.iter_journal_lines(chemin))


def test_l_etat_decrit_les_pieces_et_signale_une_archive_illisible(tmp_path):
    chemin = tmp_path / "journal.jsonl"
    archive = tmp_path / "journal-20261215T213000Z.jsonl.gz"
    archive.write_bytes(b"pas un gzip")
    chemin.write_text('{"ts": "2026-12-15T21:30:00Z"}\n', encoding="utf-8")

    etat = journal.decrire(chemin)

    assert len(etat["pieces"]) == 2
    assert any(piece["illisible"] for piece in etat["pieces"])


def test_le_curseur_de_reprise_survit_a_la_rotation(tmp_path):
    """Le curseur est **a cote** du journal, jamais dedans : il survit.

    Il porte un numero de PR, pas un numero de ligne -- la rotation ne le
    rend donc pas invalide. Le curseur n'est pas relu par ce module (il
    appartient a ``merge_ready``, qui n'est pas importe ici : ses dependances
    sont plus larges que ce test ne les veut) ; on verifie donc ce qui est
    verifiable ici : le fichier du curseur est **intact** et porte toujours
    la meme valeur.
    """
    chemin = tmp_path / "journal.jsonl"
    ecrire_journal(chemin, 3)
    curseur = tmp_path / "pass_cursor.json"
    curseur.write_text(json.dumps({"after": 4242}), encoding="utf-8")

    journal.rotate(chemin, force=True)

    assert json.loads(curseur.read_text(encoding="utf-8"))["after"] == 4242
    assert curseur.exists()


# --- le declencheur ------------------------------------------------------------


def test_le_declencheur_est_desactive_par_defaut(tmp_path, monkeypatch):
    monkeypatch.delenv("MERGE_READY_JOURNAL_ROTATION", raising=False)
    chemin = tmp_path / "journal.jsonl"
    ecrire_journal(chemin, 3)

    class _Journal:
        def write(self, _texte):
            raise AssertionError("le journal de la tache ne doit pas etre touche")

        def flush(self):
            pass

    rapport = install.rotation_du_journal(chemin, _Journal())

    assert rapport is None
    assert journal.archive_paths(chemin) == []


def test_le_declencheur_tourne_quand_la_variable_l_autorise(tmp_path, monkeypatch):
    monkeypatch.setenv("MERGE_READY_JOURNAL_ROTATION", "1")
    chemin = tmp_path / "journal.jsonl"
    ecrire_journal(chemin, 3)

    ecrits: list[str] = []

    class _Journal:
        def write(self, texte):
            ecrits.append(texte)

        def flush(self):
            pass

    rapport = install.rotation_du_journal(chemin, _Journal())

    assert rapport is not None
    assert ecrits and "rotation du journal" in ecrits[0]
