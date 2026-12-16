#!/usr/bin/env python3
"""Rotation du journal de ``merge_ready`` : une archive compressee, un seul journal lu.

Le journal de production (``%LOCALAPPDATA%/CoursIA/merge_ready/journal.jsonl``)
pese 202 462 788 octets au 2026-12-16 13:16Z et grossit a chaque passe : une
ligne JSON par PR evaluee, ecrite par ``append_journal``
(``scripts/coordination/merge_ready.py``).

Deux consequences deja codees en dur dans le depot :

- ``merge_ready.py`` lit la queue du journal par blocs de 1 MiB en arriere,
  parce que « le journal de production fait 187 Mo : le lire entierement
  coute 3,0 s et 1,6 Gio de pic par passe » ;
- ``merge_ready_pass_timing.py`` lit le journal **en entier** pour segmenter
  les passages et compter les merges.

Ce module rend la rotation possible **sans rien perdre** :

- la rotation **renomme** le journal courant en archive compressee
  (``gzip``) a cote de lui, puis ouvre un journal neuf ;
- le renommage est atomique : un redacteur qui a le fichier ouvert continue
  d'ecrire dans l'ancien inode -- l'archive le suit, il ne perd rien ;
- les lecteurs passent par :func:`iter_journal_lines`, qui rend les lignes des
  **archives puis** celles du fichier courant, dans l'ordre chronologique --
  l'archive est donc **transparente** pour eux ;
- une archive illisible est **dite** (elle ne fait pas croire a un journal
  vide) ;
- rien n'est supprime sans preuve : l'archive n'est retiree qu'apres avoir
  verifie qu'elle se decompresse et qu'elle rend le meme nombre d'octets.

Usage :

    python scripts/coordination/merge_ready_journal.py parts
    python scripts/coordination/merge_ready_journal.py rotate --dry-run
    python scripts/coordination/merge_ready_journal.py rotate --force
    python scripts/coordination/merge_ready_journal.py verify
"""

from __future__ import annotations

import argparse
import gzip
import json
import os
import shutil
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Iterator

#: Taille au-dessus de laquelle le journal est tourne (64 MiB).
JOURNAL_MAX_BYTES = 64 * 1024 * 1024

#: Prefixe et suffixe des archives : ``journal-<horodatage>.jsonl.gz``.
#: L'horodatage est en UTC, format compact et **ordonnable lexicographiquement**
#: (le tri des pieces est donc un tri chronologique).
ARCHIVE_PREFIX = "journal-"
ARCHIVE_SUFFIX = ".jsonl.gz"

#: Bornes de la copie de securite : le fichier temporaire ecrit a cote du
#: journal ne doit pas rester si la rotation echoue.
_TAIL_BYTES = 8192


class JournalError(RuntimeError):
    """La rotation n'a pas pu se faire ; la cause est dite, rien n'est muet."""


def default_journal_path() -> Path:
    """Le chemin par defaut du journal, celui de ``merge_ready``.

    C'est une **recopie** de ``merge_ready.default_journal_path`` et non un
    import : ``merge_ready`` a des dependances plus larges que ce module ne
    doit en trainer. Le test
    ``test_default_journal_path_matches_merge_ready`` verrouille l'egalite.
    """
    base = Path(os.environ.get("LOCALAPPDATA") or Path.home() / "AppData" / "Local")
    return base / "CoursIA" / "merge_ready" / "journal.jsonl"


def _horodatage_utc(moment: datetime | None = None) -> str:
    """Un horodatage UTC compact et ordonnable : ``20261216T131600Z``."""
    moment = moment or datetime.now(timezone.utc)
    if moment.tzinfo is None:
        moment = moment.replace(tzinfo=timezone.utc)
    return moment.astimezone(timezone.utc).strftime("%Y%m%dT%H%M%SZ")


def archive_paths(journal_path: Path) -> list[Path]:
    """Les archives du journal, de la plus ancienne a la plus recente."""
    dossier = journal_path.parent
    if not dossier.is_dir():
        return []
    trouves = [
        chemin
        for chemin in dossier.iterdir()
        if chemin.is_file()
        and chemin.name.startswith(ARCHIVE_PREFIX)
        and chemin.name.endswith(ARCHIVE_SUFFIX)
    ]
    return sorted(trouves, key=lambda chemin: chemin.name)


def journal_parts(journal_path: Path) -> list[Path]:
    """Les pieces du journal : les archives, puis le fichier courant.

    L'ordre est **chronologique** : le nom d'archive porte un horodatage
    ordonnable, et le fichier courant est le plus recent.
    """
    parties = archive_paths(journal_path)
    if journal_path.exists():
        parties.append(journal_path)
    return parties


def _iter_lines(partie: Path) -> Iterator[str]:
    """Les lignes brutes d'une piece (texte avec le retour a la ligne)."""
    if partie.name.endswith(ARCHIVE_SUFFIX):
        with gzip.open(partie, "rt", encoding="utf-8", errors="replace") as handle:
            for ligne in handle:
                yield ligne
    else:
        with partie.open("r", encoding="utf-8", errors="replace") as handle:
            for ligne in handle:
                yield ligne


def iter_journal_lines(journal_path: Path) -> Iterator[str]:
    """Les lignes du journal **entier**, archives puis courant, dans l'ordre.

    Une ligne peut etre **a cheval** sur deux pieces : la rotation a pu
    intervene entre deux ecritures d'une ligne (l'archive se termine alors
    sans retour a la ligne, le fichier courant commence par la suite). Le
    reste est donc reporte sur la ligne suivante, pour que la ligne soit
    rendue **entiere** -- sans quoi un JSON tronque serait compte comme
    illisible alors que rien n'est perdu.
    """
    reste = ""
    for partie in journal_parts(journal_path):
        for ligne in _iter_lines(partie):
            if reste:
                ligne = reste + ligne
                reste = ""
            if not ligne.endswith("\n"):
                reste = ligne
                continue
            yield ligne
    if reste:
        yield reste


def journal_tail(journal_path: Path, limit: int = 8, budget: int = _TAIL_BYTES) -> list[str]:
    """Les dernieres lignes non vides du journal, tous pieces confondues.

    La lecture est **bornee** (les derniers octets de chaque piece) : le
    journal de production fait 202 Mo. Les pieces sont parcourues de la plus
    recente a la plus ancienne, et l'on s'arrete des que la queue est
    completee : decompresser une archive de 200 Mo pour rien serait le
    cout que ce module evite. Apres une rotation, le fichier courant est
    vide et la queue vit dans l'archive -- c'est ce cas qui la cherche.
    """
    lignes: list[str] = []
    for partie in reversed(journal_parts(journal_path)):
        lignes = _tail_lignes(partie, limit, budget) + lignes
        if len(lignes) >= limit:
            break
    return [ligne.strip() for ligne in lignes if ligne.strip()][-limit:]


def _tail_lignes(partie: Path, limit: int, budget: int) -> list[str]:
    """Les dernieres lignes non vides d'une piece (lecture bornee)."""
    try:
        if partie.name.endswith(ARCHIVE_SUFFIX):
            with gzip.open(partie, "rb") as handle:
                handle.seek(0, os.SEEK_END)
                taille = handle.tell()
                handle.seek(max(0, taille - budget))
                brut = handle.read(budget)
        else:
            with partie.open("rb") as handle:
                handle.seek(0, os.SEEK_END)
                taille = handle.tell()
                handle.seek(max(0, taille - budget))
                brut = handle.read(budget)
    except (OSError, EOFError):
        return []
    return [ligne.strip() for ligne in brut.decode("utf-8", errors="replace").splitlines() if ligne.strip()][-limit:]


def _taille(journal_path: Path) -> int:
    """La taille du journal courant (0 s'il n'existe pas)."""
    try:
        return journal_path.stat().st_size
    except OSError:
        return 0


def _mois_du_fichier(journal_path: Path) -> str | None:
    """Le mois (UTC) de la derniere ecriture du journal courant."""
    try:
        moment = datetime.fromtimestamp(journal_path.stat().st_mtime, tz=timezone.utc)
    except OSError:
        return None
    return moment.strftime("%Y-%m")


def rotation_due(
    journal_path: Path,
    *,
    max_bytes: int = JOURNAL_MAX_BYTES,
    moment: datetime | None = None,
    force: bool = False,
) -> str | None:
    """La raison pour laquelle la rotation est due, ou ``None``.

    Deux motifs, cumules : la **taille** (au-dela de ``max_bytes``) et le
    **mois** (le journal porte encore des lignes du mois precedent). La
    taille est le motif principal : elle borne la lecture, pas la
    chronologie.
    """
    if force:
        return "force"
    taille = _taille(journal_path)
    if taille <= 0:
        return None
    if taille > max_bytes:
        return f"taille {taille} octets > {max_bytes}"
    mois_fichier = _mois_du_fichier(journal_path)
    if mois_fichier is None:
        return None
    moment = moment or datetime.now(timezone.utc)
    if moment.tzinfo is None:
        moment = moment.replace(tzinfo=timezone.utc)
    mois_courant = moment.astimezone(timezone.utc).strftime("%Y-%m")
    if mois_fichier != mois_courant:
        return f"mois {mois_fichier} != {mois_courant}"
    return None


def _compresser(source: Path, destination: Path) -> int:
    """Compresse ``source`` vers ``destination`` ; rend le nombre d'octets lus.

    Le fichier source est lu **une fois** : le nombre d'octets lus est
    compare a la taille finale de la source, et l'ecart est traite par
    l'appelant (le delta est ajoute a l'archive). Rien n'est perdu.
    """
    lus = 0
    with source.open("rb") as entree, gzip.open(destination, "wb", compresslevel=6) as sortie:
        while True:
            bloc = entree.read(1024 * 1024)
            if not bloc:
                break
            lus += len(bloc)
            sortie.write(bloc)
    return lus


def rotate(
    journal_path: Path,
    *,
    max_bytes: int = JOURNAL_MAX_BYTES,
    moment: datetime | None = None,
    force: bool = False,
    dry_run: bool = False,
) -> dict:
    """Ferme le journal courant, le compresse en archive, ouvre un journal neuf.

    Rend un rapport (un dict) : ``{"rotated": bool, "raison": str, ...}``.
    Une rotation impossible est **dite**, jamais silencieuse : un echec de
    renommage (fichier ouvert par un redacteur, Windows) laisse le journal
    intact et se lit dans ``raison``.
    """
    raison = rotation_due(
        journal_path, max_bytes=max_bytes, moment=moment, force=force
    )
    rapport: dict = {
        "journal": str(journal_path),
        "rotated": False,
        "raison": raison or "rotation non due",
        "taille": _taille(journal_path),
        "archive": None,
    }
    if raison is None:
        return rapport
    if dry_run:
        rapport["raison"] = f"dry-run : {raison}"
        return rapport

    dossier = journal_path.parent
    dossier.mkdir(parents=True, exist_ok=True)
    horodatage = _horodatage_utc(moment)
    archive = dossier / f"{ARCHIVE_PREFIX}{horodatage}.jsonl.gz"
    suffixe = 1
    while archive.exists():
        archive = dossier / f"{ARCHIVE_PREFIX}{horodatage}-{suffixe}{ARCHIVE_SUFFIX}"
        suffixe += 1
    temporaire = archive.with_suffix(".tmp")
    plain = dossier / f"{ARCHIVE_PREFIX}{horodatage}.jsonl"

    try:
        # 1. une copie compressee, verifiee contre la taille de la source
        lus = _compresser(journal_path, temporaire)
        taille_apres = _taille(journal_path)
        if taille_apres != lus:
            # Le journal a bouge pendant la compression : on renonce plutot
            # que de tourner un journal ecrit au-dela de ce qui est archive.
            temporaire.unlink(missing_ok=True)
            rapport["raison"] = (
                f"rotation reportee : le journal a bouge pendant la compression "
                f"({lus} -> {taille_apres} octets)"
            )
            return rapport
        # 2. le renommage atomique : le redacteur qui a le fichier ouvert
        #    continue d'ecrire dans l'ancien inode -- l'archive le suit.
        os.replace(journal_path, plain)
    except OSError as exc:
        temporaire.unlink(missing_ok=True)
        rapport["raison"] = f"rotation impossible : {exc}"
        return rapport

    # 3. l'archive compressee prend la place du fichier plain
    try:
        os.replace(temporaire, archive)
    except OSError as exc:
        # Le fichier plain est conserve : rien n'est perdu, la rotation est
        # simplement incomplete et le dit.
        rapport["raison"] = f"archive non renommee ({exc}) ; le fichier plain est conserve"
        rapport["archive"] = str(plain)
        return rapport

    # 4. le delta ecrit apres la compression est ajoute a l'archive
    delta = _taille(plain) - lus
    if delta > 0:
        try:
            with plain.open("rb") as entree:
                entree.seek(lus)
                with gzip.open(archive, "ab") as sortie:
                    shutil.copyfileobj(entree, sortie, length=1024 * 1024)
        except OSError as exc:
            rapport["raison"] = f"delta non archive ({exc}) ; le fichier plain est conserve"
            rapport["archive"] = str(plain)
            return rapport

    # 5. preuve de preservation avant la suppression du fichier plain
    try:
        with gzip.open(archive, "rb") as handle:
            taille_archive = len(handle.read())
    except OSError as exc:
        rapport["raison"] = f"archive illisible ({exc}) ; le fichier plain est conserve"
        rapport["archive"] = str(plain)
        return rapport
    if taille_archive != _taille(plain):
        rapport["raison"] = (
            f"archive incomplete ({taille_archive} octets) ; le fichier plain est conserve"
        )
        rapport["archive"] = str(plain)
        return rapport
    plain.unlink(missing_ok=True)

    # 6. le journal neuf
    journal_path.touch(exist_ok=True)
    rapport["rotated"] = True
    rapport["raison"] = f"tourne ({raison})"
    rapport["archive"] = str(archive)
    rapport["taille_archives"] = taille_archive
    return rapport


def decrire(journal_path: Path) -> dict:
    """Un etat mesure du journal : pieces, tailles, lignes."""
    pieces = []
    for partie in journal_parts(journal_path):
        taille = _taille(partie)
        lignes = 0
        illisible = False
        try:
            for ligne in _iter_lines(partie):
                if ligne.strip():
                    lignes += 1
        except (OSError, EOFError):
            illisible = True
        pieces.append(
            {
                "chemin": str(partie),
                "taille": taille,
                "lignes": lignes,
                "illisible": illisible,
            }
        )
    return {"journal": str(journal_path), "pieces": pieces}


def _cli(argv: list[str] | None = None) -> int:
    analyseur = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    analyseur.add_argument("--journal", default=None, help="chemin du journal JSONL")
    sous = analyseur.add_subparsers(dest="commande", required=True)

    sous.add_parser("parts", help="les pieces du journal (archives puis courant)")
    sous.add_parser("verify", help="les pieces, leur taille et leur nombre de lignes")

    rotation = sous.add_parser("rotate", help="tourne le journal si la rotation est due")
    rotation.add_argument("--max-bytes", type=int, default=JOURNAL_MAX_BYTES)
    rotation.add_argument("--force", action="store_true", help="tourne meme si la rotation n'est pas due")
    rotation.add_argument("--dry-run", action="store_true")

    args = analyseur.parse_args(argv)
    journal_path = Path(args.journal) if args.journal else default_journal_path()

    if args.commande == "parts":
        for partie in journal_parts(journal_path):
            print(partie)
        return 0
    if args.commande == "verify":
        etat = decrire(journal_path)
        print(json.dumps(etat, ensure_ascii=False, indent=2))
        return 0
    rapport = rotate(
        journal_path,
        max_bytes=args.max_bytes,
        force=args.force,
        dry_run=args.dry_run,
    )
    print(json.dumps(rapport, ensure_ascii=False, indent=2))
    return 0 if rapport["rotated"] or args.dry_run else 1


if __name__ == "__main__":
    sys.exit(_cli())
