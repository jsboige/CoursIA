#!/usr/bin/env python3
"""Rotation du journal de ``merge_ready`` : une archive compressee, un seul journal lu.

Le journal de production (``%LOCALAPPDATA%/CoursIA/merge_ready/journal.jsonl``)
pese 205 803 607 octets au 2026-12-18 00:24Z et grossit a chaque passe : une
ligne JSON par PR evaluee, ecrite par ``append_journal``
(``scripts/coordination/merge_ready.py``).

Deux consequences deja codees en dur dans le depot :

- ``merge_ready.py`` lit la queue du journal par blocs de 1 MiB en arriere,
  parce que « le journal de production fait 187 Mo : le lire entierement
  coute 3,0 s et 1,6 Gio de pic par passe » ;
- ``merge_ready_pass_timing.py`` lit le journal **en entier** pour segmenter
  les passages et compter les merges.

Ce module rend la rotation possible **sans rien perdre**. L'ordre des gestes
est celui **execute dans le code** -- le recit suit le code, pas l'inverse :

1. le journal courant est **compresse** dans un fichier temporaire, a cote de
   lui ; le journal courant **reste en place** et reste lisible pendant toute
   l'operation ;
2. sa taille est **re-mesuree** : s'il a bouge pendant la compression, la
   rotation est **reportee** et rien n'est deplace ;
3. le temporaire **devient l'archive** (``gzip``), nommee
   ``journal-<horodatage>-<sequence>.jsonl.gz`` ;
4. le **delta** ecrit apres la compression (le redacteur qui a le fichier
   ouvert continue d'ecrire dans l'ancien inode) est **absorbe** dans
   l'archive ;
5. la **preuve de preservation** est **re-mesuree** : l'archive decompressee
   doit rendre **exactement** le nombre d'octets du journal courant. Si le
   journal bouge encore, le delta est absorbe a nouveau ; a la fin, la
   rotation est **reportee** plutot que de tourner un journal incomplet ;
6. le journal courant est alors **renomme** en fichier plain
   (``journal-<horodatage>-<sequence>.jsonl``) et un **journal neuf** est
   installe. Une ecriture qui se ferait entre ces deux gestes reste
   lisible : le fichier plain est une piece du journal ;
7. la taille du fichier plain est **re-mesuree juste avant sa suppression** :
   s'il a grossi (le redacteur tient encore l'ancien inode), le delta est
   absorbe dans l'archive ; si la preuve ne tient toujours pas, le fichier
   plain est **conserve** -- il est alors la piece qui fait foi.

Les lecteurs passent par :func:`iter_journal_lines`, qui rend les lignes des
**archives puis** celles du fichier courant, dans l'ordre chronologique --
l'archive est donc **transparente** pour eux. Un fichier plain (rotation
interrompue) **remplace** l'archive de meme nom : il en est la version la
plus recente, jamais une copie a cote.

Ce qui n'est **pas** promis : une ecriture **posterieure** a la suppression du
fichier plain (le redacteur qui ecrit dans un inode retire) est perdue. La
fenetre est sub-milliseconde ; elle est **dite** ici plutot que promise.

Une archive illisible est **dite** (elle ne fait pas croire a un journal
vide). Rien n'est supprime sans preuve : le fichier **plain** (l'ancien inode)
n'est retire qu'apres avoir verifie que l'archive se decompresse et rend le
meme nombre d'octets -- et apres une **re-mesure** de cette preuve, juste
avant la suppression.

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
import re
import shutil
import sys
import zlib
from datetime import datetime, timezone
from pathlib import Path
from typing import Iterator

#: Taille au-dessus de laquelle le journal est tourne (64 MiB).
JOURNAL_MAX_BYTES = 64 * 1024 * 1024

#: Prefixe et suffixe des archives : ``journal-<horodatage>-<sequence>.jsonl.gz``.
#: L'horodatage est en UTC, format compact ; la sequence est un entier sur
#: deux chiffres. Toutes les pieces portent la **forme** : le tri des noms
#: est donc un tri chronologique. Le lecteur ne s'y fie pas : il trie par la
#: **cle lue dans le nom** (horodatage, puis sequence).
ARCHIVE_PREFIX = "journal-"
ARCHIVE_SUFFIX = ".jsonl.gz"
#: Suffixe du fichier **plain** : le journal retire de son inode par une
#: rotation interrompue. Il porte le meme nom que l'archive, sans ``.gz``.
SPOOL_SUFFIX = ".jsonl"

#: Nombre de re-mesures de la preuve de preservation avant abandon.
MAX_TENTATIVES_PREUVE = 5

#: Bornes de la copie de securite : le fichier temporaire ecrit a cote du
#: journal ne doit pas rester si la rotation echoue.
_TAIL_BYTES = 8192

#: Le nom d'une piece : ``journal-<horodatage>[-<sequence>].jsonl[.gz]``.
_PIECE_RE = re.compile(
    r"^journal-(?P<ts>\d{8}T\d{6}Z)(?:-(?P<seq>\d+))?\.jsonl(?P<gz>\.gz)?$"
)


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


def _cle_piece(nom: str) -> tuple[str, int] | None:
    """La cle de tri d'une piece : (horodatage, sequence)."""
    trouve = _PIECE_RE.match(nom)
    if trouve is None:
        return None
    return (trouve.group("ts"), int(trouve.group("seq") or 0))


def _pieces_du_dossier(dossier: Path) -> list[tuple[tuple[str, int], Path, bool]]:
    """Les pieces d'un dossier : (cle, chemin, est_compressee), triees par cle.

    La cle est **lue dans le nom** : le tri ne depend pas de l'ordre du
    systeme de fichiers, ni de la ponctuation du separateur.
    """
    if not dossier.is_dir():
        return []
    trouvees: list[tuple[tuple[str, int], Path, bool]] = []
    for chemin in dossier.iterdir():
        if not chemin.is_file():
            continue
        cle = _cle_piece(chemin.name)
        if cle is None:
            continue
        trouvees.append((cle, chemin, chemin.name.endswith(ARCHIVE_SUFFIX)))
    trouvees.sort(key=lambda entree: entree[0])
    return trouvees


def archive_paths(journal_path: Path) -> list[Path]:
    """Les archives compressees du journal, de la plus ancienne a la plus recente.

    Une archive **remplacee** par un fichier plain de meme nom (rotation
    interrompue) n'est pas listee : le plain en est la version la plus
    recente, jamais une copie a cote.
    """
    pieces = _pieces_du_dossier(journal_path.parent)
    cles_plain = {cle for cle, chemin, compresse in pieces if not compresse}
    return [
        chemin
        for cle, chemin, compresse in pieces
        if compresse and cle not in cles_plain
    ]


def spool_paths(journal_path: Path) -> list[Path]:
    """Les fichiers **plain** : le journal retire de son inode, non supprime."""
    return [
        chemin
        for cle, chemin, compresse in _pieces_du_dossier(journal_path.parent)
        if not compresse
    ]


def journal_parts(journal_path: Path) -> list[Path]:
    """Les pieces du journal : les archives, puis le fichier courant.

    L'ordre est **chronologique** : la cle de chaque piece est lue dans son
    nom (horodatage puis sequence), et le fichier courant est le plus recent.
    Un fichier plain **remplace** l'archive de meme cle : c'est la meme
    donnee, plus recente -- jamais une seconde copie.
    """
    par_cle: dict[tuple[str, int], Path] = {}
    for cle, chemin, compresse in _pieces_du_dossier(journal_path.parent):
        if compresse and cle in par_cle:
            continue  # le plain de meme cle est deja retenu : il fait foi
        par_cle[cle] = chemin
    parties = [par_cle[cle] for cle in sorted(par_cle)]
    if journal_path.exists():
        parties.append(journal_path)
    return parties


def _iter_lines(partie: Path) -> Iterator[str]:
    """Les lignes brutes d'une piece (texte avec le retour a la ligne)."""
    if partie.name.endswith(ARCHIVE_SUFFIX):
        try:
            if partie.stat().st_size == 0:
                raise OSError("archive gzip de zero octet")
            with gzip.open(partie, "rt", encoding="utf-8", errors="replace") as handle:
                for ligne in handle:
                    yield ligne
        except (OSError, EOFError, zlib.error) as exc:
            raise OSError(f"archive illisible {partie} : {exc}") from exc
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


def tail_lignes(partie: Path, limit: int = 64, budget: int = _TAIL_BYTES) -> list[str]:
    """Les dernieres lignes non vides **d'une piece** (lecture bornee).

    Point d'entree public : un lecteur qui doit parcourir les pieces du
    journal (une queue dans une archive compressee, par exemple) lit la
    queue de la piece sans decompresser le reste -- sauf que la
    decompression d'un gzip est sequentielle : le cout de la lecture bornee
    d'une archive est celui de sa decompression complete. C'est dit ici
    plutot que masque.
    """
    return _tail_lignes(partie, limit, budget)


def _tail_lignes(partie: Path, limit: int, budget: int) -> list[str]:
    """Les dernieres lignes non vides d'une piece (lecture bornee)."""
    try:
        if partie.name.endswith(ARCHIVE_SUFFIX):
            if partie.stat().st_size == 0:
                raise OSError("archive gzip de zero octet")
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
    except (OSError, EOFError, zlib.error) as exc:
        if partie.name.endswith(ARCHIVE_SUFFIX):
            print(f"queue partielle : archive illisible {partie} : {exc}", file=sys.stderr)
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


def _prochain_numero(dossier: Path, horodatage: str) -> int:
    """Le premier numero libre pour cet horodatage (1, 2, 3...).

    Deux rotations dans la **meme seconde** ne doivent pas porter le meme
    nom ; le numero les distingue et les ordonne.
    """
    utilises = {
        cle[1]
        for cle, chemin, compresse in _pieces_du_dossier(dossier)
        if cle[0] == horodatage
    }
    numero = 1
    while numero in utilises:
        numero += 1
    return numero


def _taille_decompressee(archive: Path) -> int:
    """Le nombre d'octets que rend l'archive decompressee."""
    with gzip.open(archive, "rb") as handle:
        return len(handle.read())


def _absorber(archive: Path, source: Path, offset: int) -> None:
    """Les octets de ``source`` a partir de ``offset`` sont ajoutes a l'archive.

    L'archive est un gzip **multi-membres** : le membre existant est
    conserve, le delta est un second membre. La decompression rend la
    concatenation, dans l'ordre.
    """
    with source.open("rb") as entree:
        entree.seek(offset)
        with gzip.open(archive, "ab") as sortie:
            shutil.copyfileobj(entree, sortie, length=1024 * 1024)


def _rejetter_archive(
    archive: Path, journal_path: Path, rapport: dict, raison: str
) -> None:
    """La rotation est renoncee : l'archive (une **copie**) est retiree.

    Le journal courant porte tous les octets : la copie peut partir. Le
    journal courant n'a pas ete deplace a ce stade, donc il reste lisible
    -- c'est le point : aucune branche d'echec ne rend le journal invisible.
    """
    archive.unlink(missing_ok=True)
    rapport["raison"] = raison
    rapport["archive"] = None


def _restaurer(plain: Path, journal_path: Path) -> bool:
    """Le journal courant est remis en place apres un echec de rotation."""
    try:
        os.replace(plain, journal_path)
        return True
    except OSError:
        return False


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

    Le journal courant **reste en place** jusqu'a la preuve de preservation :
    aucune branche d'echec ne le rend invisible. Le seul instant ou il
    disparait est entre le renommage de l'ancien inode et l'installation
    du journal neuf -- et une exception dans cet intervalle le restaure.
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
    numero = _prochain_numero(dossier, horodatage)
    stem = f"{ARCHIVE_PREFIX}{horodatage}-{numero:02d}"
    archive = dossier / f"{stem}{ARCHIVE_SUFFIX}"
    plain = dossier / f"{stem}{SPOOL_SUFFIX}"
    temporaire = dossier / f"{stem}.tmp"

    # 1. une copie compressee, verifiee contre la taille de la source.
    #    Le journal courant n'est PAS deplace : il reste lisible.
    try:
        lus = _compresser(journal_path, temporaire)
    except OSError as exc:
        temporaire.unlink(missing_ok=True)
        rapport["raison"] = f"rotation impossible : {exc}"
        return rapport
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

    # 2. le temporaire devient l'archive ; le journal courant reste en place.
    try:
        os.replace(temporaire, archive)
    except OSError as exc:
        temporaire.unlink(missing_ok=True)
        rapport["raison"] = f"rotation impossible : {exc}"
        return rapport

    # 3. le delta ecrit apres la compression est absorbe dans l'archive.
    delta = _taille(journal_path) - lus
    if delta > 0:
        try:
            _absorber(archive, journal_path, lus)
        except OSError as exc:
            _rejetter_archive(
                archive,
                journal_path,
                rapport,
                f"delta non archive ({exc}) ; le journal courant est conserve",
            )
            return rapport

    # 4. preuve de preservation, RE-MESUREE : l'archive decompressee doit
    #    rendre exactement le nombre d'octets du journal courant. Le journal
    #    peut encore bouger : le delta est alors absorbe a nouveau.
    taille_archive = _taille_decompressee(archive)
    for _ in range(MAX_TENTATIVES_PREUVE):
        taille_vive = _taille(journal_path)
        if taille_archive == taille_vive:
            break
        if taille_vive < taille_archive:
            _rejetter_archive(
                archive,
                journal_path,
                rapport,
                f"rotation reportee : le journal a change de taille "
                f"({taille_archive} -> {taille_vive} octets)",
            )
            return rapport
        try:
            _absorber(archive, journal_path, taille_archive)
        except OSError as exc:
            _rejetter_archive(
                archive,
                journal_path,
                rapport,
                f"delta non archive ({exc}) ; le journal courant est conserve",
            )
            return rapport
        taille_archive = _taille_decompressee(archive)
    if taille_archive != _taille(journal_path):
        _rejetter_archive(
            archive,
            journal_path,
            rapport,
            "rotation reportee : le journal bouge encore ; le journal courant est conserve",
        )
        return rapport

    # 5. l'ancien inode est retire : le journal courant est renomme en
    #    fichier plain, puis un journal neuf est installe. Le fichier plain
    #    reste une piece lisible du journal : rien n'est invisible, meme
    #    si le processus meurt entre les deux gestes.
    try:
        os.replace(journal_path, plain)
    except OSError as exc:
        _rejetter_archive(
            archive,
            journal_path,
            rapport,
            f"rotation impossible : {exc} ; le journal courant est conserve",
        )
        return rapport
    try:
        journal_path.touch(exist_ok=True)
    except OSError as exc:
        restaure = _restaurer(plain, journal_path)
        _rejetter_archive(
            archive,
            journal_path,
            rapport,
            f"journal neuf impossible ({exc}) ; "
            + ("le journal courant est restaure" if restaure else "le fichier plain est conserve"),
        )
        if not restaure:
            rapport["archive"] = str(plain)
        return rapport

    # 6. le redacteur qui tenait l'ancien inode peut encore ecrire : la
    #    taille du fichier plain est RE-MESUREE juste avant sa suppression.
    for _ in range(MAX_TENTATIVES_PREUVE):
        taille_plain = _taille(plain)
        taille_archive = _taille_decompressee(archive)
        if taille_plain == taille_archive:
            break
        try:
            _absorber(archive, plain, taille_archive)
        except OSError as exc:
            rapport["raison"] = (
                f"delta final non archive ({exc}) ; le fichier plain est conserve"
            )
            rapport["archive"] = str(archive)
            return rapport
    else:
        rapport["raison"] = (
            "le fichier plain a continue de grossir ; il est conserve et fait foi"
        )
        rapport["archive"] = str(archive)
        return rapport

    # 7. dernier controle, immediatement avant la suppression : si le plain
    #    et l'archive ne portent plus le meme nombre d'octets, le plain est
    #    conserve (il fait foi) plutot que perdu.
    if _taille(plain) != _taille_decompressee(archive):
        rapport["raison"] = (
            "preuve de preservation invalide au dernier moment ; "
            "le fichier plain est conserve"
        )
        rapport["archive"] = str(archive)
        return rapport
    plain.unlink(missing_ok=True)

    rapport["rotated"] = True
    rapport["raison"] = f"tourne ({raison})"
    rapport["archive"] = str(archive)
    rapport["taille_archives"] = _taille_decompressee(archive)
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
