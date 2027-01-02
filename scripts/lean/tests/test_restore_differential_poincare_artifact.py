"""Tests sans réseau des contrôles de l'artefact Poincaré."""

from __future__ import annotations

import hashlib
import json
import subprocess
import time
from pathlib import Path, PurePosixPath
from types import SimpleNamespace
from urllib.parse import urlparse

import pytest

from scripts.lean import publish_differential_poincare_artifact as publisher
from scripts.lean import restore_differential_poincare_artifact as organ


ARTIFACT = (
    ".lake/packages/DifferentialGeometry/.lake/build/lib/lean/DifferentialGeometry"
    "/Core.olean"
)
PART = "differential-poincare-7a48598d3510.tar.zst.part0001"
DIGEST = hashlib.sha256(b"artifact").hexdigest()


def _manifest() -> dict:
    return {
        "schema": "coursia-lean-artifact/1",
        "repository": organ.REPOSITORY,
        "release_tag": organ.RELEASE_TAG,
        "dependency_rev": organ.DEPENDENCY_REV,
        "archive_bytes": 7,
        "archive_sha256": DIGEST,
        "parts": [{"name": PART, "size": 7, "sha256": DIGEST}],
        "files": [{"path": ARTIFACT, "size": 8, "sha256": DIGEST}],
    }


def test_manifest_pinned_is_accepted():
    parts, files = organ.validate_manifest(_manifest())
    assert parts[0]["name"] == PART
    assert files[0]["path"] == ARTIFACT


def test_manifest_refuses_wrong_dependency_pin():
    manifest = _manifest()
    manifest["dependency_rev"] = "0" * 40
    with pytest.raises(organ.ArtifactError, match="révision"):
        organ.validate_manifest(manifest)


@pytest.mark.parametrize(
    "path",
    [
        "../outside.olean",
        ".lake/packages/DifferentialGeometry/.lake/build/lib/lean/Other/Module.olean",
        ARTIFACT + ".private",
        ".lake/packages/DifferentialGeometry/.lake/build/lib/lean/"
        "DifferentialGeometry/../../outside.hash",
        # La racine du lac n'est pas la racine du paquet : ce chemin ne doit
        # jamais passer (le paquet compile dans SON .lake/build).
        ".lake/build/lib/lean/DifferentialGeometry/Core.olean",
    ],
)
def test_manifest_refuses_unsafe_or_out_of_scope_paths(path):
    manifest = _manifest()
    manifest["files"][0]["path"] = path
    with pytest.raises(organ.ArtifactError):
        organ.validate_manifest(manifest)


def test_manifest_refuses_duplicate_parts():
    manifest = _manifest()
    manifest["parts"].append(dict(manifest["parts"][0]))
    with pytest.raises(organ.ArtifactError, match="dupliqué"):
        organ.validate_manifest(manifest)


def test_manifest_refuses_asset_over_release_limit():
    manifest = _manifest()
    manifest["parts"][0]["size"] = organ.MAX_ASSET_BYTES + 1
    with pytest.raises(organ.ArtifactError, match="taille de part"):
        organ.validate_manifest(manifest)


def test_asset_url_is_built_on_the_pinned_release_without_the_api():
    """L'adresse du fichier se construit : elle ne passe pas par l'API, dont la
    limite anonyme est partagee par tous les runners (#36568)."""
    url = organ._asset_url(PART)
    assert url == (
        f"https://github.com/{organ.REPOSITORY}/releases/download/"
        f"{organ.RELEASE_TAG}/{PART}"
    )
    assert urlparse(url).hostname != "api.github.com"


def test_asset_url_refuses_a_name_that_could_leave_the_release():
    for nom in ("../evil", "sous/dossier", "asset?x=1", "asset;rm", ""):
        with pytest.raises(organ.ArtifactError, match="nom d'asset invalide"):
            organ._asset_url(nom)


def test_archive_table_must_match_manifest_exactly(monkeypatch, tmp_path):
    expected = _manifest()["files"]
    monkeypatch.setattr(
        organ,
        "_run_tar_over_zstd",
        lambda *args, **kwargs: SimpleNamespace(stdout=ARTIFACT + "\n", stderr=""),
    )
    assert organ._safe_archive_paths(tmp_path / "archive.tar.zst", expected) == [ARTIFACT]

    monkeypatch.setattr(
        organ,
        "_run_tar_over_zstd",
        lambda *args, **kwargs: SimpleNamespace(
            stdout=ARTIFACT + "\n.lake/packages/DifferentialGeometry/.lake/build/lib/"
            "lean/DifferentialGeometry/../../escape\n",
            stderr="",
        ),
    )
    with pytest.raises(organ.ArtifactError, match="membre d'archive refusé"):
        organ._safe_archive_paths(tmp_path / "archive.tar.zst", expected)


def test_extracted_file_must_match_size_and_sha256(tmp_path):
    item = _manifest()["files"][0]
    target = tmp_path.joinpath(*Path(item["path"]).parts)
    target.parent.mkdir(parents=True)
    target.write_bytes(b"artifact")
    item["sha256"] = hashlib.sha256(b"artifact").hexdigest()
    organ._verify_extracted(tmp_path, [item])

    target.write_bytes(b"tamper")
    with pytest.raises(organ.ArtifactError, match="taille"):
        organ._verify_extracted(tmp_path, [item])


def test_restore_refuses_unconfigured_manifest_pin(monkeypatch):
    monkeypatch.setattr(organ, "MANIFEST_SHA256", "PENDING_RELEASE_PUBLICATION")
    with pytest.raises(organ.ToolError, match="non configurée"):
        organ._release_and_manifest()


def test_download_archive_checks_each_part_and_global_digest(monkeypatch, tmp_path):
    payload = b"archive"

    class Response:
        def __init__(self, data: bytes):
            self.data = data

        def __enter__(self):
            return self

        def __exit__(self, *_args):
            return None

        def read(self, size: int = -1):
            if not self.data:
                return b""
            result, self.data = self.data[:size], self.data[size:]
            return result

    monkeypatch.setattr(organ.urllib.request, "urlopen", lambda *_a, **_kw: Response(payload))
    monkeypatch.setattr(organ, "_asset_url", lambda *_a: "https://github.com/pinned")
    digest = hashlib.sha256(payload).hexdigest()
    manifest = _manifest()
    manifest["archive_bytes"] = len(payload)
    manifest["archive_sha256"] = digest
    manifest["parts"] = [{"name": PART, "size": len(payload), "sha256": digest}]
    output = tmp_path / "archive.tar.zst"
    organ._download_archive(manifest, output)
    assert output.read_bytes() == payload

    manifest["parts"][0]["sha256"] = "0" * 64
    with pytest.raises(organ.ArtifactError, match="part altérée"):
        organ._download_archive(manifest, output)


def test_restore_never_opens_an_address_of_the_api(monkeypatch, tmp_path):
    """La restauration ne passe pas par l'API GitHub : la limite anonyme est
    partagee par tous les runners de la flotte (#36568). Le temoin observe
    toutes les adresses ouvertes pendant la restauration (manifeste puis
    morceaux)."""
    payload = b"archive"
    digest = hashlib.sha256(payload).hexdigest()
    manifest = _manifest()
    manifest["archive_bytes"] = len(payload)
    manifest["archive_sha256"] = digest
    manifest["parts"] = [{"name": PART, "size": len(payload), "sha256": digest}]
    manifeste = json.dumps(manifest).encode("utf-8")
    ouvertes: list[str] = []

    def fake_download(url, destination, limit):
        ouvertes.append(url)
        destination.write_bytes(manifeste if url.endswith(".json") else payload)
        return destination.stat().st_size

    def urlopen_interdit(request, *_args, **_kwargs):
        url = getattr(request, "full_url", str(request))
        ouvertes.append(url)
        raise AssertionError(f"la restauration a ouvert {url}")

    monkeypatch.setattr(organ, "_download_to", fake_download)
    monkeypatch.setattr(organ.urllib.request, "urlopen", urlopen_interdit)
    monkeypatch.setattr(organ, "MANIFEST_SHA256", hashlib.sha256(manifeste).hexdigest())

    lu = organ._release_and_manifest()
    assert lu["release_tag"] == organ.RELEASE_TAG
    organ._download_archive(lu, tmp_path / "archive.tar.zst")

    assert ouvertes, "la restauration n'a ouvert aucune adresse : le temoin ne prouve rien"
    assert not [url for url in ouvertes if urlparse(url).hostname == "api.github.com"]
    assert all(
        urlparse(url).hostname == "github.com" and urlparse(url).scheme == "https"
        for url in ouvertes
    )


def test_la_lecture_ne_depend_pas_de_l_option_tar_zstd():
    """Le consommateur ne doit pas exiger l'option `tar --zstd`.

    Temoin du rouge du 2027-01-02 (job « tests des modules modifies » du
    runner) : `tar --zstd -cf ...` y sortait en 2, et le producteur comme le
    consommateur passaient par le binaire `zstd`. L'option `--zstd` exige un
    tar qui la connait (GNU tar 1.31 et plus) ; le runner ne le garantit pas.
    """
    source = Path(organ.__file__).read_text(encoding="utf-8")
    assert "--zstd" not in source, (
        "la restauration ne doit pas appeler tar avec --zstd : "
        "le runner n'a pas cette garantie")


def test_tar_command_errors_are_not_accepted(tmp_path):
    """Une archive illisible ne doit pas etre prise pour une table conforme.

    Temoin reel (pas de mock) : l'archive contient des octets qui ne sont pas
    une archive zstd, donc la lecture echoue et l'echec est refuse.
    """
    archive = tmp_path / "archive.tar.zst"
    archive.write_bytes(b"ceci n'est pas une archive")
    with pytest.raises(organ.ToolError, match="table de l'archive"):
        organ._safe_archive_paths(archive, _manifest()["files"])


def _lake_manifest(rev: str) -> dict:
    return {
        "packages": [
            {"name": "DifferentialGeometry", "rev": rev, "inputRev": "v0.1.3"},
        ]
    }


def test_lake_pin_must_match_the_pinned_revision(tmp_path):
    (tmp_path / "lake-manifest.json").write_text(
        json.dumps(_lake_manifest(organ.DEPENDENCY_REV)), encoding="utf-8"
    )
    organ._check_lake_pin(tmp_path)

    (tmp_path / "lake-manifest.json").write_text(
        json.dumps(_lake_manifest("0" * 40)), encoding="utf-8"
    )
    with pytest.raises(organ.ArtifactError, match="révision épinglée"):
        organ._check_lake_pin(tmp_path)


def test_lake_pin_refuses_a_manifest_without_the_package(tmp_path):
    (tmp_path / "lake-manifest.json").write_text(
        json.dumps({"packages": [{"name": "mathlib", "rev": "0" * 40}]}),
        encoding="utf-8",
    )
    with pytest.raises(organ.ArtifactError, match="DifferentialGeometry"):
        organ._check_lake_pin(tmp_path)


def test_package_at_the_pinned_revision_is_kept_without_git(monkeypatch, tmp_path):
    package = tmp_path / ".lake" / "packages" / "DifferentialGeometry"
    (package / ".git").mkdir(parents=True)
    monkeypatch.setattr(organ, "_head_revision", lambda _path: organ.DEPENDENCY_REV)

    def forbidden(*_args, **_kwargs):
        raise AssertionError("git ne doit pas être appelé")

    monkeypatch.setattr(organ, "_git", forbidden)
    assert organ.materialize_package(tmp_path) == package


def test_existing_package_directory_is_never_deleted(monkeypatch, tmp_path):
    package = tmp_path / ".lake" / "packages" / "DifferentialGeometry"
    package.mkdir(parents=True)
    marker = package / "precious.txt"
    marker.write_text("ne pas effacer", encoding="utf-8")
    monkeypatch.setattr(organ, "_head_revision", lambda _path: None)

    with pytest.raises(organ.ToolError, match="effacement refusé"):
        organ.materialize_package(tmp_path)
    assert marker.read_text(encoding="utf-8") == "ne pas effacer"


def test_archive_table_check_stays_linear_on_a_large_manifest(monkeypatch, tmp_path):
    """Le coût de la vérification de table ne doit pas croître quadratiquement.

    Témoin : 20 000 membres. Avant la correction (ensemble des chemins
    déclarés reconstruit à chaque membre), la même table prenait ~60 s ;
    le seuil de 10 s est franchi par le correctif et rompu par le code
    d'origine.
    """
    count = 20_000
    paths = [
        f"{organ.ARTIFACT_ROOT.as_posix()}/Module{index}/File{index}.olean"
        for index in range(count)
    ]
    expected = [{"path": path, "size": 1, "sha256": DIGEST} for path in paths]
    monkeypatch.setattr(
        organ,
        "_run_tar_over_zstd",
        lambda *args, **kwargs: SimpleNamespace(stdout="\n".join(paths), stderr=""),
    )
    start = time.monotonic()
    members = organ._safe_archive_paths(tmp_path / "archive.tar.zst", expected)
    elapsed = time.monotonic() - start
    assert len(members) == count
    assert elapsed < 10.0, f"vérification de table trop lente : {elapsed:.1f} s"


def _build_archive(tmp_path: Path, payloads: dict[str, bytes]) -> tuple[Path, list[dict]]:
    """Construit une archive tar.zst réelle et son manifeste de fichiers.

    L'archive est produite par l'ORGANE DU PRODUCTEUR
    (`publish_differential_poincare_artifact.build_archive`) : la fixture porte
    alors exactement la forme que la restauration doit lire. Le producteur
    ecrit par le binaire `zstd` (`zstd -c` alimente par `tar -cf -`), pas par
    l'option `tar --zstd` : sur le runner de CI, cette option fait sortir tar
    en 2 (mesure du 2027-01-02, job « tests des modules modifies »).
    """
    root = tmp_path / "source"
    files = []
    entries = []
    for relative, payload in payloads.items():
        path = root.joinpath(*Path(relative).parts)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(payload)
        files.append({
            "path": relative,
            "size": len(payload),
            "sha256": hashlib.sha256(payload).hexdigest(),
        })
        entries.append((PurePosixPath(relative), path))
    # Les membres doivent porter EXACTEMENT les chemins du manifeste
    # (`.lake/packages/...`), sans prefixe `./` et sans membre repertoire :
    # c'est ce que `_safe_archive_paths` exige (le producteur archive une
    # liste de fichiers, pas une arborescence).
    listing = tmp_path / "files.list"
    publisher.write_listing(entries, listing)
    archive = tmp_path / "artifact.tar.zst"
    publisher.build_archive(root, listing, archive, level=3)
    return archive, files


def test_archive_is_dropped_and_artifacts_are_moved_not_copied(tmp_path):
    """L'archive est effacée après extraction vérifiée, les artefacts déplacés.

    Le déplacement (`os.replace`) se lit dans l'absence du fichier source
    après installation : une copie le laisserait en place et ferait écrire
    chaque fichier deux fois sur le disque du runner.
    """
    payloads = {
        ARTIFACT: b"olean-core",
        f"{organ.ARTIFACT_ROOT.as_posix()}/Other.olean": b"olean-other",
    }
    archive, files = _build_archive(tmp_path, payloads)
    project = tmp_path / "lake"
    project.mkdir()
    work = tmp_path / "work"
    work.mkdir()

    organ._install_archive(project, work, archive, files)

    assert not archive.exists(), "l'archive doit être effacée après extraction vérifiée"
    for item in files:
        destination = project.joinpath(*Path(item["path"]).parts)
        assert destination.is_file()
        assert destination.read_bytes() == payloads[item["path"]]
        source = work / "staging" / Path(item["path"])
        assert not source.exists(), "l'artefact doit être déplacé, pas copié"


def test_install_refuses_to_overwrite_a_different_local_artifact(tmp_path):
    payloads = {ARTIFACT: b"olean-core"}
    archive, files = _build_archive(tmp_path, payloads)
    project = tmp_path / "lake"
    destination = project.joinpath(*Path(ARTIFACT).parts)
    destination.parent.mkdir(parents=True)
    destination.write_bytes(b"autre-version")
    work = tmp_path / "work"
    work.mkdir()

    with pytest.raises(organ.ArtifactError, match="refus d'écraser"):
        organ._install_archive(project, work, archive, files)


def test_staging_tree_is_removed_even_when_git_marked_it_read_only(tmp_path):
    """Un clone Git marque ses packs en lecture seule : l'effacement force.

    Sans ce traitement, l'effacement echoue sur Windows, laisse l'arriere-plan
    en place, et le clone suivant echoue sur « destination path already
    exists » — une cause masquee par une autre.
    """
    staging = tmp_path / "DifferentialGeometry.staging"
    pack = staging / ".git" / "objects" / "pack"
    pack.mkdir(parents=True)
    blob = pack / "pack-0123456789.pack"
    blob.write_bytes(b"contenu")
    blob.chmod(0o444)

    organ._force_remove_tree(staging)

    assert not staging.exists()


def test_git_carries_the_safe_directory_exception_on_its_own_command(monkeypatch, tmp_path):
    """Sur un volume qui n'enregistre pas les droits, Git refuse tout.

    L'exception est portee par la commande (`-c safe.directory=...`) et
    n'ecrit rien dans la configuration globale de la machine.
    """
    captured: dict[str, list[str]] = {}

    def fake_run(command, **_kwargs):
        captured["command"] = list(command)
        return SimpleNamespace(stdout="7a48598d35109aa99d1cc678e2724c213cdf4ff3", stderr="")

    monkeypatch.setattr(organ.subprocess, "run", fake_run)
    organ._git(["rev-parse", "HEAD"], cwd=tmp_path)

    command = captured["command"]
    assert command[0] == "git"
    assert f"safe.directory={tmp_path.resolve()}" in command
    assert command[-2:] == ["rev-parse", "HEAD"]
