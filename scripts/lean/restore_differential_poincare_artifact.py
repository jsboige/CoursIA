#!/usr/bin/env python3
"""Restaure les artefacts compilés DifferentialGeometry depuis une release épinglée.

La release contient un manifeste authentifié par empreinte dans ce fichier et
une archive zstd découpée en assets GitHub Release (limite GitHub par asset).
Aucun cache Actions n'est utilisé. Le code téléchargé n'est jamais exécuté.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request
from pathlib import Path, PurePosixPath
from typing import Any

REPOSITORY = "jsboige/CoursIA"
RELEASE_TAG = "differential-poincare-7a48598d3510"
DEPENDENCY_REV = "7a48598d35109aa99d1cc678e2724c213cdf4ff3"
DEPENDENCY_TAG = "v0.1.3"
UPSTREAM_URL = "https://github.com/qinz1yang/differential-geometry"
MANIFEST_ASSET = "differential-poincare-manifest.json"
# Empreinte du manifeste publie dans la release `differential-poincare-7a48598d3510`,
# mesuree hors du producteur (sha256sum sur la copie publiee) le 2027-01-01.
MANIFEST_SHA256 = "816164a747e5b0a184e1d796b6af118eacd0753cba39b726f4ff6fdbc7f08e5d"
PROJECT_RELATIVE = Path(
    "MyIA.AI.Notebooks/SymbolicAI/Lean/differential_poincare_lean"
)
# Le paquet amont est une dépendance GIT : Lake le clone dans
# `.lake/packages/<nom>`, et c'est dans LE `.lake/build` DE CE PAQUET que
# ses modules sont compilés — pas dans le `.lake/build` du lac qui le
# requiert. La racine des artefacts suit le paquet, donc.
PACKAGE_RELATIVE = PurePosixPath(".lake/packages/DifferentialGeometry")
ARTIFACT_ROOT = PACKAGE_RELATIVE / ".lake/build/lib/lean/DifferentialGeometry"
ALLOWED_SUFFIXES = {".olean", ".ilean", ".trace", ".hash"}
MAX_MANIFEST_BYTES = 64 * 1024 * 1024
MAX_ASSET_BYTES = 2_000_000_000
USER_AGENT = "CoursIA-Lean-artifact-restorer/1"
SHA256_RE = re.compile(r"[0-9a-f]{64}")


class ArtifactError(Exception):
    """L'artefact publié ne satisfait pas le contrat épinglé."""


class ToolError(Exception):
    """Le téléchargement ou l'outil d'extraction a échoué."""


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _download_to(url: str, destination: Path, limit: int) -> int:
    request = urllib.request.Request(
        url,
        headers={"Accept": "application/vnd.github+json", "User-Agent": USER_AGENT},
    )
    total = 0
    try:
        with urllib.request.urlopen(request, timeout=120) as response:
            with destination.open("wb") as output:
                while True:
                    chunk = response.read(1024 * 1024)
                    if not chunk:
                        break
                    total += len(chunk)
                    if total > limit:
                        raise ArtifactError(f"asset au-delà de la limite: {url}")
                    output.write(chunk)
    except (urllib.error.URLError, OSError) as exc:
        raise ToolError(f"échec du téléchargement: {exc}") from exc
    return total


def _json_from_url(url: str, limit: int = MAX_MANIFEST_BYTES) -> dict[str, Any]:
    request = urllib.request.Request(
        url,
        headers={"Accept": "application/vnd.github+json", "User-Agent": USER_AGENT},
    )
    try:
        with urllib.request.urlopen(request, timeout=60) as response:
            raw = response.read(limit + 1)
    except (urllib.error.URLError, OSError) as exc:
        raise ToolError(f"échec de lecture de {url}: {exc}") from exc
    if len(raw) > limit:
        raise ArtifactError("réponse JSON au-delà de la limite")
    try:
        value = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ArtifactError(f"JSON illisible: {exc}") from exc
    if not isinstance(value, dict):
        raise ArtifactError("la réponse JSON n'est pas un objet")
    return value


def _asset_url(release: dict[str, Any], name: str) -> str:
    assets = release.get("assets")
    if not isinstance(assets, list):
        raise ArtifactError("liste d'assets absente de la release")
    matches = [asset for asset in assets if isinstance(asset, dict)
               and asset.get("name") == name]
    if len(matches) != 1:
        raise ArtifactError(f"asset absent ou dupliqué: {name}")
    url = matches[0].get("browser_download_url")
    prefix = f"https://github.com/{REPOSITORY}/releases/download/{RELEASE_TAG}/"
    if not isinstance(url, str) or not url.startswith(prefix):
        raise ArtifactError(f"URL d'asset inattendue: {name}")
    return url


def validate_manifest(manifest: dict[str, Any]) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    if manifest.get("schema") != "coursia-lean-artifact/1":
        raise ArtifactError("version de manifeste inconnue")
    if manifest.get("repository") != REPOSITORY or manifest.get("release_tag") != RELEASE_TAG:
        raise ArtifactError("dépôt ou release différent de l'épinglage")
    if manifest.get("dependency_rev") != DEPENDENCY_REV:
        raise ArtifactError("révision DifferentialGeometry différente de l'épinglage")
    root = manifest.get("artifact_root")
    if root is not None and root != ARTIFACT_ROOT.as_posix():
        raise ArtifactError(f"racine d'artefact différente de l'épinglage: {root!r}")
    parts = manifest.get("parts")
    files = manifest.get("files")
    if not isinstance(parts, list) or not parts or not isinstance(files, list) or not files:
        raise ArtifactError("liste de parts ou de fichiers absente")

    names: set[str] = set()
    for part in parts:
        if not isinstance(part, dict):
            raise ArtifactError("entrée de part invalide")
        name, size, digest = part.get("name"), part.get("size"), part.get("sha256")
        if (not isinstance(name, str) or not re.fullmatch(
                r"differential-poincare-7a48598d3510\.tar\.zst\.part[0-9]{4}", name)
                or name in names):
            raise ArtifactError(f"nom de part refusé ou dupliqué: {name!r}")
        if not isinstance(size, int) or size <= 0 or size > MAX_ASSET_BYTES:
            raise ArtifactError(f"taille de part invalide: {name}")
        if not isinstance(digest, str) or not SHA256_RE.fullmatch(digest):
            raise ArtifactError(f"empreinte de part invalide: {name}")
        names.add(name)

    seen: set[str] = set()
    for item in files:
        if not isinstance(item, dict):
            raise ArtifactError("entrée de fichier invalide")
        name, size, digest = item.get("path"), item.get("size"), item.get("sha256")
        if not isinstance(name, str):
            raise ArtifactError("chemin d'artefact non textuel")
        path = PurePosixPath(name)
        if (path.is_absolute() or ".." in path.parts or path.as_posix() != name
                or not path.is_relative_to(ARTIFACT_ROOT)
                or path.suffix not in ALLOWED_SUFFIXES or name in seen):
            raise ArtifactError(f"chemin d'artefact refusé ou dupliqué: {name!r}")
        if not isinstance(size, int) or size < 0:
            raise ArtifactError(f"taille d'artefact invalide: {name}")
        if not isinstance(digest, str) or not SHA256_RE.fullmatch(digest):
            raise ArtifactError(f"empreinte d'artefact invalide: {name}")
        seen.add(name)
    return parts, files


def _release_and_manifest() -> tuple[dict[str, Any], dict[str, Any]]:
    if not SHA256_RE.fullmatch(MANIFEST_SHA256):
        raise ToolError("empreinte de manifeste non configurée après publication")
    release_url = (
        f"https://api.github.com/repos/{REPOSITORY}/releases/tags/{RELEASE_TAG}"
    )
    release = _json_from_url(release_url)
    if (release.get("tag_name") != RELEASE_TAG or release.get("draft")
            or release.get("prerelease")):
        raise ArtifactError("release absente, brouillon ou préversion")
    manifest_url = _asset_url(release, MANIFEST_ASSET)
    with tempfile.TemporaryDirectory(prefix="poincare-manifest-") as temp:
        path = Path(temp) / MANIFEST_ASSET
        _download_to(manifest_url, path, MAX_MANIFEST_BYTES)
        if sha256_file(path) != MANIFEST_SHA256:
            raise ArtifactError("empreinte du manifeste différente de l'épinglage")
        try:
            manifest = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            raise ArtifactError(f"manifeste illisible: {exc}") from exc
    if not isinstance(manifest, dict):
        raise ArtifactError("le manifeste n'est pas un objet")
    validate_manifest(manifest)
    return release, manifest


def _download_archive(release: dict[str, Any], manifest: dict[str, Any], target: Path) -> None:
    parts, _files = validate_manifest(manifest)
    expected_size = manifest.get("archive_bytes")
    expected_hash = manifest.get("archive_sha256")
    if (not isinstance(expected_size, int) or expected_size <= 0
            or not isinstance(expected_hash, str) or not SHA256_RE.fullmatch(expected_hash)):
        raise ArtifactError("empreinte ou taille globale de l'archive invalide")
    total = 0
    digest = hashlib.sha256()
    try:
        with target.open("wb") as combined:
            for part in parts:
                name = part["name"]
                downloaded = target.with_name(name)
                try:
                    size = _download_to(_asset_url(release, name), downloaded, part["size"])
                    if size != part["size"] or sha256_file(downloaded) != part["sha256"]:
                        raise ArtifactError(f"part altérée: {name}")
                    with downloaded.open("rb") as source:
                        for chunk in iter(lambda: source.read(1024 * 1024), b""):
                            total += len(chunk)
                            digest.update(chunk)
                            combined.write(chunk)
                finally:
                    downloaded.unlink(missing_ok=True)
    except OSError as exc:
        raise ToolError(f"échec d'assemblage de l'archive: {exc}") from exc
    if total != expected_size or digest.hexdigest() != expected_hash:
        raise ArtifactError("taille ou SHA-256 de l'archive assemblée incorrecte")


def _safe_archive_paths(archive: Path, expected_files: list[dict[str, Any]]) -> list[str]:
    try:
        result = subprocess.run(
            ["tar", "--zstd", "-tf", str(archive)], check=True,
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=300,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        raise ToolError(f"impossible de lire la table de l'archive: {exc}") from exc
    # L'ensemble des chemins declarés est construit UNE FOIS : le reconstruire
    # a chaque membre rend la verification quadratique (825 s sur 70 998
    # fichiers). Le cout passe a 0,03 s.
    declared = {file["path"] for file in expected_files}
    members: list[str] = []
    for line in result.stdout.splitlines():
        raw = line.removesuffix("/")
        path = PurePosixPath(raw)
        if (not raw or path.is_absolute() or ".." in path.parts
                or path.as_posix() != raw or not path.is_relative_to(ARTIFACT_ROOT)):
            raise ArtifactError(f"membre d'archive refusé: {line!r}")
        if raw not in declared:
            raise ArtifactError(f"membre non déclaré dans le manifeste: {raw}")
        members.append(raw)
    if len(members) != len(set(members)) or set(members) != declared:
        raise ArtifactError("les membres de l'archive ne correspondent pas au manifeste")
    return members


def _verify_extracted(root: Path, files: list[dict[str, Any]]) -> None:
    for item in files:
        relative = PurePosixPath(item["path"])
        path = root.joinpath(*relative.parts)
        if not path.is_file() or path.stat().st_size != item["size"]:
            raise ArtifactError(f"artefact absent ou de taille incorrecte: {relative}")
        if sha256_file(path) != item["sha256"]:
            raise ArtifactError(f"empreinte d'artefact incorrecte: {relative}")


def _git(args: list[str], cwd: Path | None = None, timeout: int = 1800) -> str:
    command = ["git"]
    if cwd is not None:
        # Sur un volume qui n'enregistre pas les droits (exFAT, SMB), Git
        # refuse toute commande dans le depot par la protection « dubious
        # ownership ». L'exception est portee par la commande elle-meme
        # (`-c safe.directory=...`), sans ecriture dans la configuration
        # globale de la machine.
        command += ["-c", f"safe.directory={Path(cwd).resolve()}"]
    command += args
    try:
        result = subprocess.run(
            command, cwd=str(cwd) if cwd else None, check=True,
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=timeout,
        )
    except subprocess.CalledProcessError as exc:
        # La sortie d'erreur porte la CAUSE (réseau, limite de débit, tag
        # absent) : sans elle, l'échec n'est qu'un code de sortie.
        detail = (exc.stderr or "").strip().splitlines()
        raise ToolError(
            f"échec de la commande git {' '.join(args)} : {exc} — "
            f"{detail[-1] if detail else 'cause non rapportée'}"
        ) from exc
    except (OSError, subprocess.SubprocessError) as exc:
        raise ToolError(f"échec de la commande git {' '.join(args)}: {exc}") from exc
    return result.stdout.strip()


def _head_revision(package: Path) -> str | None:
    """Révision HEAD du dépôt, ou None si le répertoire n'est pas un dépôt."""
    if not (package / ".git").is_dir():
        return None
    try:
        return _git(["rev-parse", "HEAD"], cwd=package, timeout=120)
    except ToolError:
        return None


def _exclude_build_dir(package: Path) -> None:
    """Ignore `.lake/` dans le dépôt du paquet : le build n'est pas une source.

    Sans cela, `git status` du paquet signale des fichiers non suivis, et Lake
    avertit « repository has local changes » alors que le dépôt est intact.
    """
    exclude = package / ".git" / "info" / "exclude"
    try:
        exclude.parent.mkdir(parents=True, exist_ok=True)
        content = exclude.read_text(encoding="utf-8") if exclude.is_file() else ""
        if ".lake/" not in content:
            exclude.write_text(content + ".lake/\n", encoding="utf-8")
    except OSError:
        pass


def _force_remove_tree(path: Path) -> None:
    """Supprime un arbre en forcant les droits, comme le fait Git sur ses packs.

    Un clone Git marque ses fichiers `pack` en lecture seule : sur Windows,
    `shutil.rmtree` echoue alors sur ces fichiers et laisse l'arriere-plan
    derriere, ce qui fait echouer le clone suivant sur « destination path
    already exists » — une cause masquee par une autre. Chaque fichier est
    donc rendu inscriptible avant d'etre supprime.
    """
    def _on_error(function, path_to_fix, _exc_info):
        try:
            os.chmod(path_to_fix, stat.S_IWRITE)
        except OSError:
            pass
        try:
            function(path_to_fix)
        except OSError:
            pass

    if path.exists():
        shutil.rmtree(path, onerror=_on_error)


def materialize_package(project: Path) -> Path:
    """Rend le paquet amont disponible à la révision épinglée.

    Lake clone un paquet git absent, mais il REMPLACE un répertoire existant
    qui n'est pas un dépôt git, et il nettoie les fichiers non suivis quand la
    révision change : dans les deux cas les artefacts pré-publies seraient
    effacés. Le paquet est donc matérialisé ici, à la révision exacte du
    manifeste du lac, et HEAD est vérifié avant toute installation.

    Aucun effacement n'est possible : un répertoire non-git non vide est
    refusé, et un dépôt à une autre révision est corrigé sur place.
    """
    package = project / PACKAGE_RELATIVE
    head = _head_revision(package)
    if head == DEPENDENCY_REV:
        _exclude_build_dir(package)
        return package
    if package.exists():
        if head is None:
            raise ToolError(
                f"répertoire de paquet présent sans dépôt git : {package} — "
                "effacement refusé, retirez-le à la main"
            )
        _git(["fetch", "--tags", "origin"], cwd=package, timeout=1800)
        _git(["checkout", "--detach", DEPENDENCY_REV], cwd=package, timeout=1800)
    else:
        package.parent.mkdir(parents=True, exist_ok=True)
        staging = package.parent / f"{package.name}.staging"
        _force_remove_tree(staging)
        try:
            _git(["clone", "--depth", "1", "--branch", DEPENDENCY_TAG,
                  UPSTREAM_URL, str(staging)], timeout=3600)
            shallow_head = _head_revision(staging)
            if shallow_head != DEPENDENCY_REV:
                raise ToolError(
                    "le clone superficiel ne porte pas la révision épinglée : "
                    f"HEAD vaut {shallow_head!r} "
                    "(HEAD illisible : le clone n'a pas abouti) "
                    f"au lieu de {DEPENDENCY_REV}"
                )
        except ToolError:
            _force_remove_tree(staging)
            _git(["clone", UPSTREAM_URL, str(staging)], timeout=3600)
            _git(["checkout", "--detach", DEPENDENCY_REV], cwd=staging, timeout=1800)
        head = _head_revision(staging)
        if head != DEPENDENCY_REV:
            raise ToolError(
                f"révision du paquet inattendue : {head!r} au lieu de {DEPENDENCY_REV}"
            )
        staging.rename(package)
    head = _head_revision(package)
    if head != DEPENDENCY_REV:
        raise ToolError(f"révision du paquet inattendue : {head!r}")
    _exclude_build_dir(package)
    return package


def _check_lake_pin(project: Path) -> None:
    """Vérifie que le lac consomme bien la révision épinglée.

    Sans cette lecture, un lac dont le manifeste a bougé verrait installer
    des artefacts d'une autre révision : le build serait rouge, ou pire,
    vert avec des modules qui ne correspondent pas aux sources.
    """
    manifest_path = project / "lake-manifest.json"
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise ToolError(f"manifeste du lac illisible: {exc}") from exc
    packages = manifest.get("packages") if isinstance(manifest, dict) else None
    if not isinstance(packages, list):
        raise ToolError("liste de paquets absente du manifeste du lac")
    for entry in packages:
        if isinstance(entry, dict) and entry.get("name") == "DifferentialGeometry":
            if entry.get("rev") != DEPENDENCY_REV:
                raise ArtifactError(
                    "le lac ne consomme pas la révision épinglée : "
                    f"{entry.get('rev')!r} au lieu de {DEPENDENCY_REV}"
                )
            return
    raise ArtifactError("le manifeste du lac ne déclare pas le paquet DifferentialGeometry")


def _install_extracted(project: Path, staging: Path,
                       files: list[dict[str, Any]]) -> None:
    """Deplace les artefacts verifies du staging vers le lac.

    Le deplacement (`os.replace`) et non la copie : le staging et la
    destination sont sur le meme volume (`.lake/build` du meme projet), donc
    chaque fichier n'est ecrit qu'une fois. Une copie ferait ecrire le
    fichier deux fois et doublerait l'occupation du disque du runner.
    """
    for item in files:
        relative = PurePosixPath(item["path"])
        source = staging.joinpath(*relative.parts)
        destination = project.joinpath(*relative.parts)
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.exists():
            if (not destination.is_file() or destination.stat().st_size != item["size"]
                    or sha256_file(destination) != item["sha256"]):
                raise ArtifactError(f"artefact local différent, refus d'écraser: {relative}")
            continue
        try:
            os.replace(source, destination)
        except OSError:
            # Volume different : la copie reste possible, au prix d'un
            # second passage sur les donnees.
            shutil.copyfile(source, destination)
            source.unlink(missing_ok=True)


def _install_archive(project: Path, work: Path, archive: Path,
                     files: list[dict[str, Any]]) -> None:
    """Verifie l'archive, l'extrait, l'efface, puis installe les artefacts.

    L'archive (plusieurs Go) est effacee des la verification de l'extraction
    reussie : le runner ne porte jamais l'archive ET l'arbre extrait en meme
    temps.
    """
    _safe_archive_paths(archive, files)
    staging = work / "staging"
    staging.mkdir()
    try:
        subprocess.run(
            ["tar", "--zstd", "-xf", str(archive), "-C", str(staging),
             "--no-same-owner", "--no-same-permissions"],
            check=True, capture_output=True, text=True, encoding="utf-8",
            errors="replace", timeout=900,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        raise ToolError(f"échec d'extraction vérifiée: {exc}") from exc
    _verify_extracted(staging, files)
    archive.unlink(missing_ok=True)
    _install_extracted(project, staging, files)


def restore(project: Path) -> int:
    """Télécharge, vérifie et installe les artefacts dans le lake de la CI."""
    release, manifest = _release_and_manifest()
    _parts, files = validate_manifest(manifest)
    project = project.resolve()
    if not project.is_dir():
        raise ToolError(f"racine de lake absente: {project}")
    _check_lake_pin(project)
    materialize_package(project)
    build_root = project / ".lake" / "build"
    build_root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="poincare-restore-", dir=build_root) as temp:
        work = Path(temp)
        archive = work / "artifact.tar.zst"
        _download_archive(release, manifest, archive)
        _install_archive(project, work, archive, files)
    return len(files)


def main() -> int:
    project = Path(__file__).resolve().parents[2] / PROJECT_RELATIVE
    try:
        count = restore(project)
    except ArtifactError as exc:
        print(f"ARTEFACT REFUSÉ : {exc}", file=sys.stderr)
        return 1
    except ToolError as exc:
        print(f"ERREUR RESTAURATION : {exc}", file=sys.stderr)
        return 2
    print(f"DifferentialGeometry restauré : {count} artefacts vérifiés au pin {DEPENDENCY_REV}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
