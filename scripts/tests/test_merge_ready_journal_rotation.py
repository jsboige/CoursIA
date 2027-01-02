"""Tests de la rotation du journal de ``merge_ready`` (#32481).

Le journal de production (``%LOCALAPPDATA%/CoursIA/merge_ready/journal.jsonl``)
pesait 205 803 607 octets au 2026-12-18 00:24Z. Ce module le fait tourner en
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
  production est un geste explicite ;
- les six reserves de la revue structurelle (NanoClaw 6384103643) sont
  verrouillees : une branche d'echec ne rend pas le journal invisible, une
  ecriture posterieure a la preuve n'est pas perdue, l'ordre des pieces
  reste chronologique apres une collision d'horodatage, le chemin par defaut
  est verrouille contre ``merge_ready``, la fenetre des PRs differees voit
  les pieces, et le recit du module porte la mesure et l'ordre du code.

Aucun reseau, aucun journal reel : chaque test ecrit son propre JSONL dans
``tmp_path``.
"""

from __future__ import annotations

import gzip
import importlib.util
import json
import os
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
COORD = HERE.parent / "coordination"
JOURNAL_PATH = COORD / "merge_ready_journal.py"
TIMING_PATH = COORD / "merge_ready_pass_timing.py"
INSTALL_PATH = COORD / "install_merge_ready_task.py"
MERGE_READY_PATH = COORD / "merge_ready.py"
SESSION_HYGIENE_PATH = COORD / "session_hygiene.py"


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
merge_ready = _charger(MERGE_READY_PATH, "merge_ready_under_test")
session_hygiene = _charger(SESSION_HYGIENE_PATH, "session_hygiene_under_test")

T0 = datetime(2026, 12, 15, 21, 30, 0, tzinfo=timezone.utc)


def ecrire_journal(path: Path, lignes: int = 5, base: int = 1000) -> list[str]:
    """Ecrit un journal synthetique et rend ses lignes.

    `base` distingue deux ecritures successives : sans lui, deux passages
    se ressembleraient et l'**ordre** des pieces serait indiscernable.
    """
    contenus = []
    for i in range(lignes):
        charge = {
            "ts": (T0 + timedelta(seconds=60 * i)).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "pr": base + i,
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
    # Le mois du fichier se lit sur son mtime reel : sous freezeclock,
    # le mois de l'horloge gelee differe et declenche une rotation
    # fantome (#36374). Recalage sur l'horloge du processus.
    now = datetime.now(timezone.utc)
    os.utime(chemin, (now.timestamp(), now.timestamp()))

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
    # Le mois du journal se lit sur la date du FICHIER : elle est posee a T0,
    # sinon le test compare T0 + 32 jours au mois ou la suite tourne, et echoue
    # pendant tout ce mois-la (janvier 2027).
    os.utime(chemin, (T0.timestamp(), T0.timestamp()))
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


# --- les reserves de la revue structurelle (NanoClaw 6384103643) ----------------
#
# Ces tests verrouillent les six points releves par la revue. Chacun est un
# temoin : il **echoue** sur le code d'avant et **passe** sur celui-ci.


def test_un_echec_tardif_ne_rend_pas_le_journal_invisible(tmp_path, monkeypatch):
    """P2-a : une branche d'echec tardive ne rend pas le journal invisible.

    L'echec concerne le renommage de l'ancien inode. Le journal courant
    doit rester en place, lisible, et complet : un lecteur ne doit pas voir
    un journal vide apres un echec de rotation.
    """
    chemin = tmp_path / "journal.jsonl"
    avant = ecrire_journal(chemin, 5)

    replace_reel = journal.os.replace
    appels = {"n": 0}

    def _replace(src, dst):
        appels["n"] += 1
        if appels["n"] == 2:
            raise OSError("fichier ouvert par un autre processus")
        return replace_reel(src, dst)

    monkeypatch.setattr(journal.os, "replace", _replace)

    rapport = journal.rotate(chemin, force=True)

    assert rapport["rotated"] is False
    assert "impossible" in rapport["raison"], rapport["raison"]
    assert chemin.exists()
    lignes = [ligne.rstrip("\n") for ligne in journal.iter_journal_lines(chemin)]
    assert lignes == avant


def test_un_journal_neuf_impossible_restaure_le_journal_courant(tmp_path, monkeypatch):
    """P2-a : si le journal neuf ne peut pas s'ecrire, le courant revient.

    Le journal courant n'est deplace qu'a la toute fin du geste ; s'il est
    retire de son inode et que le journal neuf echoue, il doit revenir.
    """
    chemin = tmp_path / "journal.jsonl"
    avant = ecrire_journal(chemin, 5)

    def _touch(self, *args, **kwargs):
        raise OSError("acces refuse")

    monkeypatch.setattr(journal.Path, "touch", _touch)

    rapport = journal.rotate(chemin, force=True)

    assert rapport["rotated"] is False
    assert chemin.exists()
    lignes = [ligne.rstrip("\n") for ligne in journal.iter_journal_lines(chemin)]
    assert lignes == avant


def test_une_ecriture_apres_la_preuve_n_est_pas_perdue(tmp_path, monkeypatch):
    """P2-b : une ecriture entre la preuve et la suppression n'est pas perdue.

    Elle ne peut pas disparaitre en silence avec un rapport qui dit
    ``rotated: true`` : soit elle est dans l'archive, soit le fichier plain
    est conserve et fait foi.
    """
    chemin = tmp_path / "journal.jsonl"
    ecrire_journal(chemin, 4)

    taille_reelle = journal._taille
    injectees: list[str] = []

    def _taille_instrumentee(cible: Path) -> int:
        taille = taille_reelle(cible)
        if cible.name.startswith("journal-") and cible.name.endswith(".jsonl"):
            # le redacteur tient encore l'ancien inode : il ecrit
            marqueur = json.dumps(
                {
                    "ts": "2026-12-15T22:00:00Z",
                    "pr": 99999,
                    "verdict": "skipped",
                    "reason": "timeout",
                },
                ensure_ascii=False,
            )
            with cible.open("a", encoding="utf-8") as handle:
                handle.write(marqueur + "\n")
            injectees.append(marqueur)
        return taille

    monkeypatch.setattr(journal, "_taille", _taille_instrumentee)

    rapport = journal.rotate(chemin, force=True)

    lues = "\n".join(ligne.rstrip("\n") for ligne in journal.iter_journal_lines(chemin))
    assert injectees, "le redacteur n'a pas ecrit"
    for marqueur in injectees:
        assert marqueur in lues, "une ecriture du redacteur a ete perdue"
    assert rapport["rotated"] is False
    assert "plain" in rapport["raison"], rapport["raison"]


def test_l_ordre_des_pieces_est_chronologique_apres_une_collision(
    tmp_path, monkeypatch
):
    """P3-1 : deux rotations dans la meme seconde se lisent dans l'ordre.

    Le nom porte un numero de sequence : le tri des pieces reste
    chronologique. Le lecteur trie par la **cle lue dans le nom**, pas par
    la ponctuation du separateur.
    """
    chemin = tmp_path / "journal.jsonl"
    monkeypatch.setattr(
        journal, "_horodatage_utc", lambda moment=None: "20261215T213000Z"
    )

    premieres = ecrire_journal(chemin, 3, base=1000)
    journal.rotate(chemin, force=True)
    deuxiemes = ecrire_journal(chemin, 3, base=2000)
    journal.rotate(chemin, force=True)

    archives = [p for p in journal.journal_parts(chemin) if p.name.endswith(".jsonl.gz")]
    assert len(archives) == 2
    lues = [ligne.rstrip("\n") for ligne in journal.iter_journal_lines(chemin)]
    assert lues == premieres + deuxiemes


def test_default_journal_path_matches_merge_ready():
    """P3-2 : le chemin par defaut est celui de ``merge_ready``.

    Le module fait une **recopie** de la fonction (les dependances de
    ``merge_ready`` sont plus larges que ce module ne les veut) : cette
    recopie est donc verrouillee par ce test, qui compare les DEUX
    resultats. Le docstring du module cite ce test : il doit exister.
    """
    assert journal.default_journal_path() == merge_ready.default_journal_path()


def test_les_prs_differees_restent_visibles_apres_rotation(tmp_path):
    """P3-3 : la fenetre des PRs differees voit les pieces, pas le seul courant.

    Apres une rotation, la memoire des PRs differees ne doit pas repartir
    vide : la queue vit dans l'archive.
    """
    chemin = tmp_path / "journal.jsonl"
    ecrire_journal(chemin, 3)
    with chemin.open("a", encoding="utf-8") as handle:
        handle.write(
            json.dumps(
                {
                    "ts": "2026-12-15T22:00:00Z",
                    "pr": 4242,
                    "verdict": "skipped",
                    "reason": "mergeable-state:timeout",
                },
                ensure_ascii=False,
            )
            + "\n"
        )

    journal.rotate(chemin, force=True)

    differees = merge_ready.read_pass_deferred(chemin, window_s=7200.0)
    assert 4242 in differees


def test_le_recit_du_module_suit_le_code():
    """P3-4 : le docstring porte la mesure et l'ordre reellement executes.

    Le chiffre de la taille du journal de production est une **mesure** :
    le docstring et le corps de la PR doivent porter le meme. L'ordre des
    gestes (compression, archive, delta, preuve re-mesuree) doit etre dit.
    """
    doc = journal.__doc__ or ""
    assert "205 803 607" in doc
    assert "202 462 788" not in doc
    assert "202 463 686" not in doc
    assert "re-mesuree" in doc


def test_le_lecteur_de_vivacite_suit_la_rotation(tmp_path):
    """``session_hygiene`` lit la queue par pieces, comme les autres lecteurs.

    C'est le fichier que la **fusion avec ``main``** a conflicté (``main`` y a
    scinde la couche de controle en ``session_hygiene_checks``) : le
    routage par pieces y est donc verifie par un temoin a part entiere, et
    pas seulement par le fait que le module l'importe.

    Sans ce routage, un journal fraichement tourne se lirait comme un
    organe muet -- un **faux rouge** de vivacite.
    """
    chemin = tmp_path / "journal.jsonl"
    ecrire_journal(chemin, 5)
    avant = session_hygiene._journal_tail(chemin, limit=3)

    journal.rotate(chemin, force=True)
    apres = session_hygiene._journal_tail(chemin, limit=3)

    assert len(avant) == len(apres) == 3
    assert apres == avant


def test_un_fichier_plain_remplace_son_archive(tmp_path):
    """Une rotation interrompue : le plain fait foi, l'archive n'est pas relue.

    Le fichier plain et son archive portent les **memes** octets : les lire
    tous les deux compterait chaque ligne deux fois.
    """
    chemin = tmp_path / "journal.jsonl"
    ecrire_journal(chemin, 2)
    archive = tmp_path / "journal-20261215T213000Z-01.jsonl.gz"
    with gzip.open(archive, "wt", encoding="utf-8") as handle:
        handle.write('{"ts": "2026-12-15T21:30:00Z", "pr": 777}\n')
    plain = tmp_path / "journal-20261215T213000Z-01.jsonl"
    plain.write_text('{"ts": "2026-12-15T21:31:00Z", "pr": 2}\n', encoding="utf-8")

    parties = journal.journal_parts(chemin)

    assert plain in parties
    assert archive not in parties
    lues = [ligne.rstrip("\n") for ligne in journal.iter_journal_lines(chemin)]
    # la ligne du plain est la, celle de son archive (meme donnee) n'y est pas
    assert '{"ts": "2026-12-15T21:31:00Z", "pr": 2}' in lues
    assert not any('"pr": 777' in ligne for ligne in lues)


@pytest.mark.parametrize("contenu", [
    b"pas un gzip",
    gzip.compress(b"hello\n")[:-4],
    gzip.compress(b"hello")[:10] + b"\x07" + gzip.compress(b"hello")[11:],
    b"",
], ids=["entete", "tronque", "deflate", "zero"])
@pytest.mark.parametrize("courant", ["", "courant\n"])
def test_archive_corrompue_lecteurs_et_cli(tmp_path, capsys, contenu, courant):
    chemin = tmp_path / "journal.jsonl"
    ancien = tmp_path / "journal-20261214T213000Z.jsonl.gz"
    archive = tmp_path / "journal-20261215T213000Z.jsonl.gz"
    ancien.write_bytes(gzip.compress(b"ancien\n"))
    archive.write_bytes(contenu)
    chemin.write_text(courant, encoding="utf-8")

    with pytest.raises(OSError) as erreur:
        timing.read_journal(chemin)
    assert str(archive) in str(erreur.value)
    assert erreur.value.__cause__ is not None

    etat = journal.decrire(chemin)
    assert [piece["illisible"] for piece in etat["pieces"]] == [False, True, False]
    assert journal.journal_tail(chemin, limit=3) == ["ancien"] + courant.splitlines()
    diagnostic = capsys.readouterr().err
    assert str(archive) in diagnostic and "partielle" in diagnostic

    assert timing.main(["--journal", str(chemin)]) == 2
    sortie = capsys.readouterr()
    assert str(archive) in sortie.err and "lecture impossible" in sortie.err


def test_archive_gzip_vide_valide_et_queue_suffisante(tmp_path, capsys):
    chemin = tmp_path / "journal.jsonl"
    archive = tmp_path / "journal-20261215T213000Z.jsonl.gz"
    archive.write_bytes(gzip.compress(b""))
    chemin.write_text("courant\n", encoding="utf-8")
    assert list(journal.iter_journal_lines(chemin)) == ["courant\n"]
    assert not journal.decrire(chemin)["pieces"][0]["illisible"]
    archive.write_bytes(b"invalide")
    assert journal.journal_tail(chemin, limit=1) == ["courant"]
    assert capsys.readouterr().err == ""
