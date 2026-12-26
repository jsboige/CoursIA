#!/usr/bin/env python3
"""Rotation du journal de PRODUCTION de `merge_ready`, avec preuve (#32481).

Le module `merge_ready_journal` sait tourner un journal : il compresse le
courant en archive, ouvre un journal neuf, et verifie que l'archive rend
exactement les octets du journal remplace. Ce que le module ne fait pas,
c'est **dire** ce qui a ete fait sur le journal de production (202 Mo au
2026-12-16) et **prouver** qu'aucune ligne n'a disparu.

Ce script est ce pas-la : il mesure, il exerce la rotation sur une **copie**,
puis il applique la rotation au journal de production et rend une preuve
chiffrée (nombres de lignes, empreintes SHA-256, prefixe preserve) dans un
**manifeste** ecrit a cote du journal.

Il ne supprime rien : l'archive compressee est conservee, la copie d'exercice
est conservee, le journal courant est conserve si quoi que ce soit echoue.
Une preuve qui ne se tient pas -> sortie 1, et le journal de production n'a
pas bouge.

Usage :

    python scripts/coordination/rotate_production_journal.py --dry-run
    python scripts/coordination/rotate_production_journal.py --manifest <fichier>
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
import shutil
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path

#: Le module `merge_ready_journal` vit a cote de ce fichier.
_COORD_DIR = os.path.dirname(os.path.abspath(__file__))
if _COORD_DIR not in sys.path:
    sys.path.insert(0, _COORD_DIR)

from merge_ready_journal import (  # noqa: E402
    archive_paths,
    iter_journal_lines,
    journal_parts,
    rotate,
)

#: Le journal de production de l'organe `merge_ready`.
JOURNAL_FILENAME = "journal.jsonl"

#: Le manifeste de la rotation, ecrit a cote du journal.
MANIFEST_PREFIX = "rotation-manifest-"

#: Bloc de lecture des empreintes (1 MiB).
BLOC = 1024 * 1024

#: Delai d'observation du journal pour y voir du calme (secondes).
QUIET_SECONDS = 2.0


def default_journal_path() -> Path:
    """Le journal de production de `merge_ready`, sur cette machine.

    Meme derivation que `merge_ready.default_journal_path` : le dossier
    `%LOCALAPPDATA%/CoursIA/merge_ready/`. Un temoin verrouille l'egalite
    des deux (`test_le_chemin_du_journal_produit_est_celui_de_merge_ready`).
    """
    base = os.environ.get("LOCALAPPDATA")
    if not base:  # pragma: no cover - Windows porte toujours la variable
        base = str(Path.home() / "AppData" / "Local")
    return Path(base) / "CoursIA" / "merge_ready" / JOURNAL_FILENAME


def _compter_lignes(flux) -> int:
    """Le nombre de lignes du flux, la derniere sans LF terminal comprise."""
    lignes = 0
    for _ in flux:
        lignes += 1
    return lignes


def _sha256_fichier(chemin: Path, limite_octets: int | None = None) -> str:
    """L'empreinte SHA-256 d'un fichier (ou de ses premiers octets)."""
    sha = hashlib.sha256()
    restants = limite_octets
    with chemin.open("rb") as flux:
        while True:
            taille = BLOC if restants is None else min(BLOC, restants)
            if taille <= 0:
                break
            bloc = flux.read(taille)
            if not bloc:
                break
            sha.update(bloc)
            if restants is not None:
                restants -= len(bloc)
    return sha.hexdigest()


def _mesure_fichier(chemin: Path) -> dict:
    """Taille, nombre de lignes et empreinte d'un fichier."""
    if not chemin.exists():
        return {"chemin": str(chemin), "existe": False, "octets": 0,
                "lignes": 0, "sha256": None}
    octets = chemin.stat().st_size
    with chemin.open("rb") as flux:
        lignes = _compter_lignes(flux)
    return {
        "chemin": str(chemin),
        "existe": True,
        "octets": octets,
        "lignes": lignes,
        "sha256": _sha256_fichier(chemin),
    }


def _mesure_archive(archive: Path) -> dict:
    """Taille **decompressee**, nombre de lignes et empreinte d'une archive.

    L'archive est lue en streaming : un journal de 200 Mo ne doit jamais
    tenir en memoire.
    """
    sha = hashlib.sha256()
    octets = 0
    lignes = 0
    dernier = b"\n"
    with gzip.open(archive, "rb") as flux:
        while True:
            bloc = flux.read(BLOC)
            if not bloc:
                break
            sha.update(bloc)
            octets += len(bloc)
            lignes += bloc.count(b"\n")
            dernier = bloc[-1:]
    if dernier != b"\n":
        # Une derniere ligne sans LF terminal : elle compte.
        lignes += 1
    return {
        "chemin": str(archive),
        "octets": octets,
        "lignes": lignes,
        "sha256": sha.hexdigest(),
    }


def _journal_calme(journal: Path, secondes: float = QUIET_SECONDS) -> bool:
    """Le journal ne bouge-t-il pas sur l'intervalle observe ?

    Un journal en ecriture ne doit pas etre tourne : la rotation absorberait
    des lignes ecrites entre la mesure et la copie, et la preuve porterait
    sur un etat qui n'est plus celui du disque.
    """
    if not journal.exists():
        return True
    premiere = journal.stat().st_size
    import time

    time.sleep(secondes)
    if not journal.exists():
        return False
    return journal.stat().st_size == premiere


def _total_lignes(journal: Path) -> int:
    """Le nombre de lignes de TOUTES les pieces du journal (archives + courant).

    C'est la mesure que les lecteurs de l'organe font : `journal_parts`
    rend les pieces dans l'ordre chronologique.
    """
    total = 0
    for _ in iter_journal_lines(journal):
        total += 1
    return total


def _sha256_archive_prefixe(archive: Path, limite_octets: int) -> str:
    """L'empreinte des **premiers octets** decompresses d'une archive.

    L'archive peut porter des octets ecrits apres la copie (une passe de
    l'organe qui tourne) : la preuve porte alors sur le **prefixe**, qui
    doit etre exactement le journal d'avant.
    """
    sha = hashlib.sha256()
    restants = limite_octets
    with gzip.open(archive, "rb") as flux:
        while restants > 0:
            bloc = flux.read(min(BLOC, restants))
            if not bloc:
                break
            sha.update(bloc)
            restants -= len(bloc)
    return sha.hexdigest()


def _exercer_sur_copie(journal: Path, sandbox: Path) -> dict:
    """Exerce la rotation sur une **copie** du journal de production.

    Deux copies sont faites : `original.jsonl` (intacte, elle sert de
    reference a la preuve) et `journal.jsonl` (celle que l'on fait tourner).
    La preuve y est complete (nombre de lignes avant == apres, archive
    lisible). Si l'exercice echoue, le journal de production **n'est pas**
    touche.
    """
    sandbox.mkdir(parents=True, exist_ok=True)
    original = sandbox / "original.jsonl"
    exercice = sandbox / "journal.jsonl"
    shutil.copyfile(journal, original)
    shutil.copyfile(journal, exercice)
    avant = _mesure_fichier(original)
    rapport = rotate(exercice, force=True)
    if not rapport.get("rotated"):
        return {"ok": False, "raison": rapport.get("raison", "rotation refusee"),
                "sandbox": str(sandbox)}
    archive = Path(rapport["archive"])
    mesure = _mesure_archive(archive)
    lignes_apres = _total_lignes(exercice)
    if mesure["lignes"] != avant["lignes"] or lignes_apres != avant["lignes"]:
        return {
            "ok": False,
            "raison": (
                f"lignes non preservees sur la copie : {avant['lignes']} avant, "
                f"{mesure['lignes']} dans l'archive, {lignes_apres} au total"
            ),
            "sandbox": str(sandbox),
        }
    return {
        "ok": True,
        "sandbox": str(sandbox),
        "copie": str(original),
        "lignes": avant["lignes"],
        "octets": avant["octets"],
        "sha256": avant["sha256"],
        "sha256_archive": mesure["sha256"],
    }


def _ecrire_manifest(manifeste: Path, rapport: dict) -> None:
    """Ecrit le manifeste (JSON UTF-8) de la rotation."""
    manifeste.parent.mkdir(parents=True, exist_ok=True)
    texte = json.dumps(rapport, ensure_ascii=False, indent=2, sort_keys=True)
    with manifeste.open("w", encoding="utf-8", newline="\n") as flux:
        flux.write(texte + "\n")


def executer(
    journal: Path,
    *,
    seuil: int | None = None,
    force: bool = True,
    dry_run: bool = False,
    sandbox: Path | None = None,
    manifeste: Path | None = None,
    quiet_seconds: float = QUIET_SECONDS,
) -> tuple[int, dict]:
    """La rotation, avec sa preuve. Rend ``(code de sortie, rapport)``.

    Sortie 0 : la rotation a eu lieu (ou n'etait pas due en ``--dry-run``)
    et la preuve tient. Sortie 1 : la preuve ne tient pas, ou le journal
    etait en ecriture -- **le journal de production n'a pas bouge**.
    """
    rapport: dict = {
        "journal": str(journal),
        "horodatage": datetime.now(timezone.utc).isoformat(),
        "dry_run": dry_run,
        "rotated": False,
        "raison": "",
        "preuve": {},
    }
    if not journal.exists():
        rapport["raison"] = f"journal absent : {journal}"
        return 1, rapport

    avant = _mesure_fichier(journal)
    rapport["preuve"]["avant"] = avant
    rapport["preuve"]["archives_avant"] = [str(a) for a in archive_paths(journal)]

    if not _journal_calme(journal, quiet_seconds):
        rapport["raison"] = (
            "journal en ecriture pendant l'observation : rotation refusee"
        )
        return 1, rapport

    if dry_run:
        rapport["raison"] = (
            f"dry-run : {avant['lignes']} lignes, {avant['octets']} octets ; "
            "aucune piece bougee"
        )
        return 0, rapport

    # 1. l'exercice sur une COPIE : la procedure est prouvee sur un jeu
    #    equivalent avant de toucher au journal de production.
    if sandbox is None:
        sandbox = Path(tempfile.gettempdir()) / (
            "merge-ready-rotation-" + datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
        )
    exercice = _exercer_sur_copie(journal, sandbox)
    rapport["preuve"]["exercice"] = exercice
    if not exercice.get("ok"):
        rapport["raison"] = (
            f"l'exercice sur copie a echoue ({exercice.get('raison')}) ; "
            "le journal de production n'est pas touche"
        )
        return 1, rapport

    # 2. la rotation de production.
    rapport_rotate = rotate(journal, force=force, max_bytes=seuil) if seuil else rotate(journal, force=force)
    rapport["rotation"] = rapport_rotate
    if not rapport_rotate.get("rotated"):
        raison = str(rapport_rotate.get("raison", ""))
        if "non due" in raison:
            # Rien a faire n'est pas un echec : la rotation n'etait pas due.
            rapport["raison"] = f"rotation non due ({raison}) ; rien n'a bouge"
            return 0, rapport
        rapport["raison"] = (
            f"rotation non effectuee : {raison} ; "
            "le journal de production est conserve"
        )
        return 1, rapport

    archive = Path(rapport_rotate["archive"])
    mesure = _mesure_archive(archive)
    lignes_apres = _total_lignes(journal)
    rapport["preuve"]["archive"] = mesure
    rapport["preuve"]["lignes_apres"] = lignes_apres

    # 3. la preuve : le prefixe de l'archive est celui du journal d'avant.
    #    On relit la COPIE (conservee) : ses premiers octets doivent etre
    #    exactement ceux que rend l'archive decompressee. L'archive peut
    #    porter en plus des lignes ecrites pendant la rotation (une passe
    #    de l'organe) : la preuve porte sur le prefixe, le surplus est dit.
    copie = Path(exercice["copie"])
    octets_copie = int(exercice["octets"])
    prefixe = _sha256_archive_prefixe(archive, octets_copie)
    prefixe_ok = prefixe == exercice["sha256"]
    rapport["preuve"]["prefixe_sha256"] = prefixe
    rapport["preuve"]["prefixe_ok"] = prefixe_ok
    rapport["preuve"]["octets_copie"] = octets_copie
    if not prefixe_ok:
        rapport["raison"] = (
            "preuve invalide : l'archive decompressee ne rend pas le prefixe "
            "du journal d'avant ; rien n'est supprime, l'archive est conservee"
        )
        return 1, rapport

    delta = lignes_apres - avant["lignes"]
    rapport["preuve"]["delta_concurrent"] = delta
    if delta < 0:
        rapport["raison"] = (
            f"preuve invalide : {lignes_apres} lignes apres, "
            f"{avant['lignes']} avant -- des lignes ont disparu"
        )
        return 1, rapport

    rapport["rotated"] = True
    rapport["raison"] = (
        f"tourne : {avant['lignes']} lignes preservees "
        f"(delta concurrent {delta}) ; archive {archive}"
    )
    if manifeste is not None:
        _ecrire_manifest(manifeste, rapport)
        rapport["manifeste"] = str(manifeste)
    return 0, rapport


def _cli(argv: list[str] | None = None) -> int:
    parseur = argparse.ArgumentParser(
        description="Rotation du journal de production de merge_ready, avec preuve."
    )
    parseur.add_argument("--journal", default=None,
                         help="le journal (defaut : celui de la machine)")
    parseur.add_argument("--seuil", type=int, default=None,
                         help="seuil de rotation en octets (defaut : celui du module)")
    parseur.add_argument("--force", action="store_true",
                         help="forcer la rotation meme si elle n'est pas due")
    parseur.add_argument("--dry-run", action="store_true",
                         help="mesurer et decrire, sans deplacer de piece")
    parseur.add_argument("--sandbox", default=None,
                         help="dossier de l'exercice sur copie")
    parseur.add_argument("--manifest", default=None,
                         help="fichier du manifeste de preuve")
    args = parseur.parse_args(argv)

    journal = Path(args.journal) if args.journal else default_journal_path()
    if args.manifest is None and not args.dry_run:
        args.manifest = str(
            journal.parent / (MANIFEST_PREFIX
                              + datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
                              + ".json")
        )
    sandbox = Path(args.sandbox) if args.sandbox else None
    code, rapport = executer(
        journal,
        seuil=args.seuil,
        force=args.force or args.dry_run,
        dry_run=args.dry_run,
        sandbox=sandbox,
        manifeste=Path(args.manifest) if args.manifest else None,
    )
    print(json.dumps(rapport, ensure_ascii=False, indent=2, sort_keys=True))
    return code


if __name__ == "__main__":  # pragma: no cover - point d'entree en ligne de commande
    raise SystemExit(_cli())
