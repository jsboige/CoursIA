#!/usr/bin/env python3
"""Fabrique l'artefact DifferentialGeometry publie pour la CI Poincaré.

L'amont `qinz1yang/differential-geometry` (tag v0.1.3, révision
`7a48598d35109aa99d1cc678e2724c213cdf4ff3`) compile en 14 198 modules : la
jambe CI du lac `differential_poincare_lean` ne finit pas dans le temps du
runner (#29465). Les `.olean` déjà compilés sont donc publiés hors du cache
Actions, dans une release GitHub, puis restaurés par
`restore_differential_poincare_artifact.py` avant `lake build`.

Ce script est le PRODUIT de l'artefact : il collecte les fichiers de build
utiles, les archive, les découpe en parts (limite GitHub : 2 Go par asset) et
écrit le manifeste `coursia-lean-artifact/1` qui épingle le tout. La
publication dans la release GitHub se fait par ce même script avec
`--release-tag` : la commande `gh release create` est inscrite ici, avec
`--latest=false`, pour qu'une publication ne prenne jamais la bannière
« Latest » du dépôt (elle est réservée au programme de cours).

Usage
-----

    python3 publish_differential_poincare_artifact.py \
        --lake-dir <racine du lac> --out-dir <dossier de sortie>

    # publication (release deduitee, bannière « Latest » préservée) :
    python3 publish_differential_poincare_artifact.py \
        --lake-dir <racine du lac> --out-dir <dossier de sortie> \
        --release-tag <tag> --repo <propre/cible>

Le dossier du lac doit contenir `.lake/packages/DifferentialGeometry/.lake/
build/lib/lean/DifferentialGeometry` : c'est là que Lake compile les modules
DU PAQUET (et non dans le `.lake/build` du lac qui le requiert).

Codes de sortie :
    0 : artefact et manifeste écrits
    1 : artefact non conforme (jeu de fichiers incomplet, suffixes inattendus)
    2 : erreur d'outil (tar, zstd, disque)
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path, PurePosixPath
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

import restore_differential_poincare_artifact as restorer  # noqa: E402

ARTIFACT_ROOT = restorer.ARTIFACT_ROOT
PART_NAME_TEMPLATE = "differential-poincare-7a48598d3510.tar.zst.part{number:04d}"
DEFAULT_PART_BYTES = 1_900_000_000
CHUNK = 4 * 1024 * 1024


class PublishArtifactError(Exception):
    """L'artefact à publier ne satisfait pas le contrat épinglé."""


class PublishToolError(Exception):
    """Un outil externe (tar, zstd, disque) a échoué."""


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(CHUNK), b""):
            digest.update(chunk)
    return digest.hexdigest()


def collect_files(lake_dir: Path) -> list[tuple[PurePosixPath, Path]]:
    """Artefacts de build utiles du paquet amont, triés par chemin.

    Seuls `.olean`, `.ilean`, `.trace` et `.hash` sont publiés : ce sont les
    fichiers que Lake relit pour déclarer un module à jour (le `.olean.hash`
    porte l'empreinte des entrées, le `.trace` les dépendances). Les autres
    fichiers du `.lake/build` (`ir`, `server`, `sig`) ne sont pas des
    artefacts de reconstruction.

    Le parcours se fait par `os.scandir` : sur un montage Windows vu depuis
    WSL, l'appel `stat` de chaque entrée (ce que fait `Path.rglob`) coûte
    une seconde par arbre de 70 000 fichiers.
    """
    root = lake_dir / Path(*ARTIFACT_ROOT.parts)
    if not root.is_dir():
        raise PublishToolError(f"racine d'artefacts absente : {root}")
    found: list[tuple[PurePosixPath, Path]] = []
    stack = [root]
    while stack:
        current = stack.pop()
        with os.scandir(current) as entries:
            for entry in entries:
                if entry.is_dir(follow_symlinks=False):
                    stack.append(Path(entry.path))
                    continue
                if not entry.is_file(follow_symlinks=False):
                    continue
                if Path(entry.name).suffix not in restorer.ALLOWED_SUFFIXES:
                    continue
                path = Path(entry.path)
                found.append((PurePosixPath(*path.relative_to(lake_dir).parts), path))
    if not found:
        raise PublishArtifactError(f"aucun artefact de build dans {root}")
    found.sort(key=lambda item: item[0].as_posix())
    return found


def write_listing(files: list[tuple[PurePosixPath, Path]], target: Path) -> None:
    with target.open("w", encoding="utf-8", newline="\n") as stream:
        for relative, _path in files:
            stream.write(relative.as_posix() + "\n")


def tar_command(lake_dir: Path, listing: Path) -> list[str]:
    """Commande tar qui produit l'archive des fichiers listés.

    L'ordre des options compte : GNU tar traite tout ce qui suit `-T <liste>`
    comme positionnel, et refuse alors l'option placée après (message
    « These options are positional and affect only arguments that follow
    them »). La liste ne contient que des FICHIERS (voir `collect_files`),
    donc aucune récursion n'est possible : pas de `--no-recursion`, qui n'aurait
    de toute façon aucun effet ici et faisait sortir tar en erreur.
    """
    tar = shutil.which("tar")
    if tar is None:
        raise PublishToolError("tar est requis")
    return [tar, "-cf", "-", "-C", str(lake_dir), "-T", str(listing)]


def build_archive(lake_dir: Path, listing: Path, archive: Path, level: int) -> None:
    """Archive les fichiers listés, compressés en zstd, dans `archive`."""
    zstd = shutil.which("zstd")
    if zstd is None:
        raise PublishToolError("zstd est requis")
    try:
        with archive.open("wb") as out:
            producer = subprocess.Popen(
                tar_command(lake_dir, listing),
                stdout=subprocess.PIPE,
            )
            assert producer.stdout is not None
            try:
                compressor = subprocess.Popen(
                    [zstd, f"-{level}", "-T0", "-c"], stdin=producer.stdout,
                    stdout=out,
                )
            finally:
                producer.stdout.close()
            code = compressor.wait()
            producer_code = producer.wait()
    except OSError as exc:
        raise PublishToolError(f"échec de la construction de l'archive : {exc}") from exc
    if producer_code != 0 or code != 0:
        raise PublishToolError(
            f"tar/zstd en échec (tar={producer_code}, zstd={code})")


def split_archive(archive: Path, out_dir: Path, part_bytes: int) -> tuple[list[dict[str, Any]], int, str]:
    """Découpe l'archive en parts et rend (parts, taille totale, sha256 global)."""
    parts: list[dict[str, Any]] = []
    digest = hashlib.sha256()
    total = 0
    number = 0
    handle = None
    part_digest = hashlib.sha256()
    part_size = 0
    try:
        with archive.open("rb") as stream:
            while True:
                chunk = stream.read(CHUNK)
                if not chunk:
                    break
                total += len(chunk)
                digest.update(chunk)
                view = memoryview(chunk)
                while view:
                    if handle is None:
                        name = PART_NAME_TEMPLATE.format(number=number)
                        handle = (out_dir / name).open("wb")
                        part_digest = hashlib.sha256()
                        part_size = 0
                    take = min(len(view), part_bytes - part_size)
                    handle.write(view[:take])
                    part_digest.update(view[:take])
                    part_size += take
                    view = view[take:]
                    if part_size == part_bytes:
                        handle.close()
                        parts.append({
                            "name": (out_dir / PART_NAME_TEMPLATE.format(number=number)).name,
                            "size": part_size,
                            "sha256": part_digest.hexdigest(),
                        })
                        handle = None
                        number += 1
        if handle is not None:
            name = PART_NAME_TEMPLATE.format(number=number)
            handle.close()
            parts.append({
                "name": name,
                "size": part_size,
                "sha256": part_digest.hexdigest(),
            })
    except OSError as exc:
        raise PublishToolError(f"échec du découpage : {exc}") from exc
    return parts, total, digest.hexdigest()


def build_manifest(files: list[tuple[PurePosixPath, Path]], parts: list[dict[str, Any]],
                   archive_bytes: int, archive_sha256: str) -> dict[str, Any]:
    entries = []
    for relative, path in files:
        entries.append({
            "path": relative.as_posix(),
            "size": path.stat().st_size,
            "sha256": sha256_file(path),
        })
    return {
        "schema": "coursia-lean-artifact/1",
        "repository": restorer.REPOSITORY,
        "release_tag": restorer.RELEASE_TAG,
        "dependency_rev": restorer.DEPENDENCY_REV,
        "upstream": {
            "url": restorer.UPSTREAM_URL,
            "tag": restorer.DEPENDENCY_TAG,
            "license": "Apache-2.0",
        },
        "artifact_root": ARTIFACT_ROOT.as_posix(),
        "archive_bytes": archive_bytes,
        "archive_sha256": archive_sha256,
        "parts": parts,
        "files": entries,
    }


def publish_release(tag: str, repository: str, out_dir: Path,
                    parts: list[dict[str, Any]], manifest_path: Path) -> None:
    """Publie les parts et le manifeste dans une release GitHub.

    La commande est inscrite ici, avec `--latest=false` : une release
    d'artefact ne doit pas prendre la bannière « Latest » du dépôt, qui
    appartient au programme de cours. La bannière se demonstration par
    `--latest=false`, pas par une correction manuelle apres coup.
    """
    assets = [str(out_dir / part["name"]) for part in parts]
    assets.append(str(manifest_path))
    command = [
        "gh", "release", "create", tag,
        *assets,
        "--repo", repository,
        "--title", tag,
        "--notes",
        f"Artefact DifferentialGeometry epingle sur {restorer.DEPENDENCY_REV} "
        f"(tag {restorer.DEPENDENCY_TAG}), publie hors du cache Actions "
        f"pour la jambe CI du lac {restorer.PROJECT_RELATIVE}.",
        "--latest=false",
    ]
    try:
        subprocess.run(command, check=True, capture_output=True, text=True,
                       encoding="utf-8", errors="replace", timeout=3600)
    except subprocess.CalledProcessError as exc:
        detail = (exc.stderr or "").strip().splitlines()
        raise PublishToolError(
            f"échec de la publication de la release {tag}: {exc} — "
            f"{detail[-1] if detail else 'cause non rapportée'}"
        ) from exc
    except (OSError, subprocess.SubprocessError) as exc:
        raise PublishToolError(f"échec de la publication de la release {tag}: {exc}") from exc


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--lake-dir", type=Path, required=True,
                        help="racine du lac differential_poincare_lean")
    parser.add_argument("--out-dir", type=Path, required=True,
                        help="dossier de sortie (parts + manifeste)")
    parser.add_argument("--part-bytes", type=int, default=DEFAULT_PART_BYTES,
                        help="taille maximale d'une part (limite GitHub : 2 Go)")
    parser.add_argument("--level", type=int, default=10,
                        help="niveau zstd")
    parser.add_argument("--keep-archive", action="store_true",
                        help="conserver l'archive complète après découpage")
    parser.add_argument("--release-tag", default=None,
                        help="publier les parts et le manifeste dans cette release "
                             "(`gh release create … --latest=false`)")
    parser.add_argument("--repo", default=restorer.REPOSITORY,
                        help="cible de la release (défaut : dépôt du restaurateur)")
    args = parser.parse_args(argv)
    lake_dir = args.lake_dir.resolve()
    out_dir = args.out_dir.resolve()
    if not lake_dir.is_dir():
        print(f"ERREUR OUTIL : lac absent : {lake_dir}", file=sys.stderr)
        return 2
    out_dir.mkdir(parents=True, exist_ok=True)
    listing = out_dir / "files.list"
    archive = out_dir / "artifact.tar.zst"
    try:
        files = collect_files(lake_dir)
        write_listing(files, listing)
        build_archive(lake_dir, listing, archive, args.level)
        parts, archive_bytes, archive_sha256 = split_archive(
            archive, out_dir, args.part_bytes)
        manifest = build_manifest(files, parts, archive_bytes, archive_sha256)
        manifest_path = out_dir / restorer.MANIFEST_ASSET
        manifest_path.write_text(
            json.dumps(manifest, ensure_ascii=False, sort_keys=True),
            encoding="utf-8",
        )
    except PublishArtifactError as exc:
        print(f"ARTEFACT REFUSÉ : {exc}", file=sys.stderr)
        return 1
    except PublishToolError as exc:
        print(f"ERREUR OUTIL : {exc}", file=sys.stderr)
        return 2
    finally:
        listing.unlink(missing_ok=True)
        if not args.keep_archive:
            archive.unlink(missing_ok=True)
    print(f"fichiers publiés : {len(files)}")
    print(f"archive : {archive_bytes} octets, sha256 {archive_sha256}")
    for part in parts:
        print(f"part : {part['name']} {part['size']} octets {part['sha256']}")
    print(f"manifeste : {manifest_path.name} sha256 {sha256_file(manifest_path)}")
    if args.release_tag:
        try:
            publish_release(args.release_tag, args.repo, out_dir, parts, manifest_path)
        except PublishToolError as exc:
            print(f"ERREUR OUTIL : {exc}", file=sys.stderr)
            return 2
        print(f"release publiée : {args.release_tag} (Latest préservé)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
