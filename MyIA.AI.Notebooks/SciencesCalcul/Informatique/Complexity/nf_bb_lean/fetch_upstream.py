#!/usr/bin/env python3
"""Matérialise l'amont NF185 épinglé pour le lac `nf_bb_lean`.

Pourquoi cet organe existe
---------------------------

Le lac consomme le paquet Lean `jpointcalibration` publié par
`wlad-svennik/notes`, **sans le vendoriser** (aucune licence détectée au
niveau du dépôt amont). L'amont ne livre pas ce paquet comme un répertoire
lisible par Lake : il le publie sous forme d'archive
`nf-bb185/NF_Eight_Row_185_Verification.zip`, à une révision donnée. Un
`require … from git … / "sous-répertoire"` ne peut donc rien lire, et le
contenu ne doit pas entrer dans le dépôt.

Cet organe fait ce que Lake ne fait pas ici : il télécharge l'archive à la
révision épinglée, la confronte à une empreinte SHA-256 écrite ici, n'en
extrait que les sources Lean et leur table d'épinglage, puis vérifie chaque
fichier extrait contre cette table. Tout s'écrit sous
`<lac>/.lake/upstream/`, répertoire ignoré par git.

L'archive est une donnée non fiable : aucun de ses scripts n'est exécuté,
aucun chemin n'est suivi hors de la cible, et l'extraction est bornée
(nombre de membres, volume total).

Ce que cet organe ne prouve PAS
-------------------------------

Il ne prouve rien sur NF ni sur la correction du théorème : il garantit
seulement que les sources compilées sont celles que l'amont a publiées.

Usage
-----

    python3 nf_bb_lean/fetch_upstream.py              # télécharge, vérifie, extrait
    python3 nf_bb_lean/fetch_upstream.py --archive A  # archive déjà téléchargée
    python3 nf_bb_lean/fetch_upstream.py --check      # vérifie la cible, n'écrit rien

Le mode par défaut ne touche pas au réseau quand la cible est déjà
conforme. Codes de sortie :

    0 : conforme (cible en place, ou mise en place)
    1 : non-conformité (empreinte fausse, membre refusé, épinglage en échec)
    2 : erreur d'outil (réseau indisponible, archive locale absente)
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import re
import shutil
import sys
import tempfile
import urllib.error
import urllib.request
import zipfile
from pathlib import Path, PurePosixPath
from typing import Dict, List, Optional

# --- Épinglage de l'artefact amont -------------------------------------------
# Le pin est un commit : l'URL brute correspondante est immuable.
UPSTREAM_REPO = "wlad-svennik/notes"
UPSTREAM_REV = "604f0f54fd564de283a92776e3c874ed9b529f9c"
ARCHIVE_PATH = "nf-bb185/NF_Eight_Row_185_Verification.zip"
# Empreinte de l'archive à cette révision (conforme au SHA256SUMS de l'amont).
ARCHIVE_SHA256 = "baf0832f57f361ea6dfa74e00152421c5eae6a01ae708a6b63892929b54080a4"
ARCHIVE_ROOT = "NF_Eight_Row_185"

# Table d'épinglage des sources, publiée par l'amont dans l'archive.
PINS_MEMBER = f"{ARCHIVE_ROOT}/source-sha256.json"
SRC_PREFIX = f"{ARCHIVE_ROOT}/src/"

# Cible : tout vit sous `<lac>/.lake/`, ignoré par git.
LAKE_DIRNAME = "nf_bb_lean"
TARGET = Path(".lake") / "upstream" / "nf185"

# Bornes de l'extraction (l'archive épinglée : 314 membres, 5,1 Mio extraits).
MAX_MEMBERS = 1000
MAX_TOTAL_BYTES = 64 * 1024 * 1024
MAX_DOWNLOAD_BYTES = 32 * 1024 * 1024

_USER_AGENT = "coursia-nf-bb-lean-fetch"
_COMPONENT = re.compile(r"[A-Za-z0-9_']+")
_SHA256 = re.compile(r"[0-9a-f]{64}")
_REGULAR = (0, 0o100000)


class FetchToolError(Exception):
    """Erreur d'outil : le verdict de conformité n'a pas pu être produit."""


class ArtifactError(Exception):
    """Non-conformité de l'artefact : empreinte, membre ou épinglage."""


def raw_url(repo: str, rev: str, path: str) -> str:
    """URL brute et immuable d'un fichier au commit épinglé."""
    return f"https://raw.githubusercontent.com/{repo}/{rev}/{path}"


def download(url: str, limit: int) -> bytes:
    """Télécharge `url` en mémoire, borné à `limit` octets."""
    request = urllib.request.Request(url, headers={"User-Agent": _USER_AGENT})
    chunks: List[bytes] = []
    total = 0
    try:
        with urllib.request.urlopen(request, timeout=120) as response:
            while True:
                chunk = response.read(1 << 20)
                if not chunk:
                    break
                total += len(chunk)
                if total > limit:
                    raise FetchToolError(f"réponse de {url} au-delà de {limit} octets")
                chunks.append(chunk)
    except (urllib.error.URLError, OSError) as exc:
        raise FetchToolError(f"échec du téléchargement de {url} : {exc}") from exc
    return b"".join(chunks)


def module_file(module: str) -> PurePosixPath:
    """Chemin `src/` du module épinglé ; `ArtifactError` s'il est mal formé."""
    parts = module.split(".")
    if not module or any(not _COMPONENT.fullmatch(part) for part in parts):
        raise ArtifactError(f"nom de module mal formé dans la table d'épinglage : {module!r}")
    return PurePosixPath(*parts).with_suffix(".lean")


def read_pins(data: bytes) -> Dict[str, str]:
    """Lit `source-sha256.json` : {module: sha256} ; tout autre forme est refusée."""
    try:
        pins = json.loads(data.decode("utf-8"))
    except (UnicodeDecodeError, ValueError) as exc:
        raise ArtifactError(f"{PINS_MEMBER} illisible : {exc}") from exc
    if not isinstance(pins, dict) or not pins:
        raise ArtifactError(f"{PINS_MEMBER} n'est pas une table module -> sha256")
    for name, digest in pins.items():
        if not isinstance(name, str) or not isinstance(digest, str) \
                or not _SHA256.fullmatch(digest.strip().lower()):
            raise ArtifactError(f"épinglage mal formé pour {name!r}")
    return {name: digest.strip().lower() for name, digest in pins.items()}


def verify_pins(src: Path, pins: Dict[str, str]) -> int:
    """Vérifie `src` contre la table : tout fichier épinglé présent, aucun autre.

    Renvoie le nombre de fichiers vérifiés ; lève `ArtifactError` sinon.
    """
    expected = {module_file(name): digest for name, digest in pins.items()}
    if len(expected) != len(pins):
        raise ArtifactError("deux modules épinglés désignent le même fichier")
    present = {PurePosixPath(path.relative_to(src).as_posix())
               for path in src.rglob("*.lean")}
    missing = sorted(p.as_posix() for p in expected if p not in present)
    extra = sorted(p.as_posix() for p in present if p not in expected)
    if missing:
        raise ArtifactError(f"fichiers épinglés absents : {missing[:5]}")
    if extra:
        raise ArtifactError(f"fichiers non épinglés présents : {extra[:5]}")
    for relative, digest in expected.items():
        if hashlib.sha256((src / Path(*relative.parts)).read_bytes()).hexdigest() != digest:
            raise ArtifactError(f"empreinte fausse pour src/{relative.as_posix()}")
    return len(expected)


def safe_members(archive: zipfile.ZipFile) -> List[zipfile.ZipInfo]:
    """Fichiers réguliers de l'archive, après contrôle des chemins et des bornes."""
    members: List[zipfile.ZipInfo] = []
    total = 0
    for info in archive.infolist():
        name = info.filename
        mode = (info.external_attr >> 16) & 0o170000
        if name.startswith(("/", "\\")) or "\\" in name or ":" in name \
                or ".." in name.split("/"):
            raise ArtifactError(f"membre refusé dans l'archive : {name!r}")
        if info.is_dir():
            continue
        if mode not in _REGULAR or info.flag_bits & 0x1:
            raise ArtifactError(f"membre refusé dans l'archive : {name!r}")
        total += info.file_size
        members.append(info)
    if len(members) > MAX_MEMBERS:
        raise ArtifactError(f"archive au-delà de {MAX_MEMBERS} membres : {len(members)}")
    if total > MAX_TOTAL_BYTES:
        raise ArtifactError(f"archive au-delà de {MAX_TOTAL_BYTES} octets : {total}")
    return members


def extract(data: bytes, target: Path) -> int:
    """Extrait sources et table d'épinglage vers `target`, puis vérifie.

    L'extraction a lieu dans un répertoire voisin ; la cible n'est remplacée
    qu'après vérification complète, pour qu'un échec ne laisse rien à moitié.
    """
    staging = Path(tempfile.mkdtemp(prefix=f".{target.name}.tmp-", dir=target.parent))
    try:
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            members = safe_members(archive)
            names = [info.filename for info in members]
            if PINS_MEMBER not in names:
                raise ArtifactError(f"{PINS_MEMBER} absent de l'archive")
            pins = read_pins(archive.read(PINS_MEMBER))
            root = staging / ARCHIVE_ROOT
            (root / "src").mkdir(parents=True)
            for name in sorted(names):
                if name.startswith(SRC_PREFIX) and name.endswith(".lean"):
                    destination = staging / Path(*PurePosixPath(name).parts)
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    destination.write_bytes(archive.read(name))
            (root / "source-sha256.json").write_bytes(archive.read(PINS_MEMBER))
        checked = verify_pins(root / "src", pins)
        _swap(root, target)
    except BaseException:
        shutil.rmtree(staging, ignore_errors=True)
        raise
    staging.rmdir()
    return checked


def _swap(staged: Path, target: Path) -> None:
    """Remplace `target` par `staged` (répertoires voisins, même système de fichiers)."""
    previous: Optional[Path] = None
    if target.is_symlink() or target.exists():
        if target.is_symlink() or not target.is_dir():
            raise ArtifactError(f"la cible n'est pas un répertoire ordinaire : {target}")
        previous = target.with_name(f"{target.name}.old-{os.getpid()}")
        target.rename(previous)
    try:
        staged.rename(target)
    except OSError:
        if previous is not None:
            previous.rename(target)
        raise
    if previous is not None:
        shutil.rmtree(previous, ignore_errors=True)


def load_archive(args: argparse.Namespace, cache: Path) -> bytes:
    """Octets de l'archive : fichier local demandé, copie en cache, ou réseau."""
    if args.archive is not None:
        source: Path = args.archive
        if not source.is_file():
            raise FetchToolError(f"archive locale introuvable : {source}")
        return source.read_bytes()
    if cache.is_file():
        cached = cache.read_bytes()
        if hashlib.sha256(cached).hexdigest() == ARCHIVE_SHA256:
            return cached
    if args.check:
        raise FetchToolError(
            "cible non conforme et archive absente du cache : relancer sans --check")
    return download(raw_url(UPSTREAM_REPO, UPSTREAM_REV, ARCHIVE_PATH), MAX_DOWNLOAD_BYTES)


def materialize(args: argparse.Namespace) -> str:
    """Met en place (ou vérifie) la cible et rend une ligne de compte rendu."""
    lake = Path(__file__).resolve().parent
    if lake.name != LAKE_DIRNAME:
        raise FetchToolError(
            f"script attendu dans un répertoire nommé {LAKE_DIRNAME}, lu : {lake.name}")
    target = lake / TARGET
    upstream = target.parent
    cache = upstream / PurePosixPath(ARCHIVE_PATH).name
    marker = target / ".archive-sha256"

    if marker.is_file() and marker.read_text(encoding="utf-8").strip() == ARCHIVE_SHA256:
        try:
            checked = verify_pins(target / "src",
                                  read_pins((target / "source-sha256.json").read_bytes()))
        except (ArtifactError, OSError):
            checked = 0
        if checked:
            return f"déjà en place : {checked} sources épinglées vérifiées ({target})"
    if args.check:
        raise ArtifactError(f"cible absente ou non conforme : {target}")

    data = load_archive(args, cache)
    digest = hashlib.sha256(data).hexdigest()
    if digest != ARCHIVE_SHA256:
        raise ArtifactError(
            f"empreinte de l'archive : attendue {ARCHIVE_SHA256}, calculée {digest}")
    upstream.mkdir(parents=True, exist_ok=True)
    if not cache.is_file():
        cache.write_bytes(data)
    checked = extract(data, target)
    marker.write_text(ARCHIVE_SHA256 + "\n", encoding="utf-8")
    return f"mis en place : {checked} sources épinglées vérifiées ({target})"


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--archive", type=Path, default=None,
                        help="archive déjà téléchargée (vérifiée comme le téléchargement)")
    parser.add_argument("--check", action="store_true",
                        help="vérifier la cible sans écrire ni télécharger")
    args = parser.parse_args(argv)
    try:
        print(materialize(args))
    except ArtifactError as exc:
        print(f"NON CONFORME : {exc}", file=sys.stderr)
        return 1
    except (FetchToolError, zipfile.BadZipFile, OSError) as exc:
        print(f"ERREUR OUTIL : {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
