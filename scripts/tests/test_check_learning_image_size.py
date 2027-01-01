"""Tests du garde-fou de taille de l'image d'apprentissage (#27547).

L'organe compare la taille decompressee de l'image construite au plafond
declare dans `learning_image_policy.json`. Les tests n'invoquent pas Docker :
la mesure est injectee, la decision est pure, et la lecture des exports est
exercee sur des archives `docker save` SYNTHETIQUES, dans les deux formats
que Docker produit (docker classique et OCI/containerd).
"""
from __future__ import annotations

import gzip
import hashlib
import io
import json
import sys
import tarfile
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(RACINE / "scripts" / "ci"))

import check_learning_image_size as cis  # noqa: E402

GIB = cis.GIB


def _politique(tmp_path: Path, corps: dict) -> Path:
    chemin = tmp_path / "politique.json"
    chemin.write_text(json.dumps(corps), encoding="utf-8")
    return chemin


def test_sous_le_plafond_le_verdict_est_positif():
    ok, message = cis.verdict(9 * GIB, 10 * GIB)
    assert ok
    assert "10.00 Gio" in message


def test_au_dessus_du_plafond_le_verdict_est_negatif_et_dit_quoi_faire():
    ok, message = cis.verdict(12 * GIB, 10 * GIB)
    assert not ok
    # le message nomme le depassement et les deux voies
    assert "2.00 Gio" in message
    assert "Dockerfile" in message
    assert "learning_image_policy.json" in message


def test_la_borne_du_plafond_est_acceptee():
    ok, _ = cis.verdict(10 * GIB, 10 * GIB)
    assert ok


def test_le_plafond_se_lit_dans_la_politique(tmp_path):
    chemin = _politique(tmp_path, {"taille": {"plafond_octets": 42, "motif": "m", "source": "s"}})
    plafond, section = cis.lire_plafond(chemin)
    assert plafond == 42
    assert section["motif"] == "m"


def test_une_politique_sans_plafond_est_une_erreur(tmp_path):
    chemin = _politique(tmp_path, {"taille": {"motif": "m"}})
    with pytest.raises(ValueError):
        cis.lire_plafond(chemin)


def test_la_politique_du_depot_declare_un_plafond_avec_motif_et_source():
    """Le plafond du depot doit etre chiffre, motive et source."""
    plafond, section = cis.lire_plafond()
    assert plafond > 0
    assert section.get("motif"), "le plafond doit porter un motif"
    assert section.get("source"), "le plafond doit porter une source"


def test_le_message_mentionne_le_ceiling_en_gib():
    ok, message = cis.verdict(10 * GIB, 4 * GIB)
    assert not ok
    assert "4.00 Gio" in message


# --------------------------------------------------------------------------
# Deux images, deux plafonds : `taille` (learning) et `taille_codespaces`
# --------------------------------------------------------------------------

def test_le_plafond_codespaces_se_lit_dans_sa_section(tmp_path):
    """L'image `:codespaces` a son propre plafond, sous une autre cle."""
    chemin = _politique(tmp_path, {
        "taille": {"plafond_octets": 42, "motif": "m", "source": "s"},
        "taille_codespaces": {"plafond_octets": 7, "motif": "mc", "source": "sc"},
    })
    assert cis.lire_plafond(chemin)[0] == 42
    plafond, section = cis.lire_plafond(chemin, "taille_codespaces")
    assert plafond == 7
    assert section["motif"] == "mc"


def test_une_section_absente_est_une_erreur_pas_un_repli(tmp_path):
    """Pas de repli silencieux sur `taille` : une cle absente est une erreur."""
    chemin = _politique(tmp_path, {"taille": {"plafond_octets": 42}})
    with pytest.raises(ValueError, match="taille_codespaces"):
        cis.lire_plafond(chemin, "taille_codespaces")


def test_le_message_d_echec_nomme_la_section_visee():
    """Le remede doit viser le bon bloc de la politique."""
    ok, message = cis.verdict(10 * GIB, 4 * GIB, "taille_codespaces")
    assert not ok
    assert "taille_codespaces" in message


def test_la_politique_du_depot_declare_un_plafond_codespaces():
    """Le plafond de `:codespaces` doit etre chiffre, motive et source."""
    plafond, section = cis.lire_plafond(section="taille_codespaces")
    assert plafond > 0
    assert section.get("motif"), "le plafond codespaces doit porter un motif"
    assert section.get("source"), "le plafond codespaces doit porter une source"
    # les deux plafonds sont distincts : celui de Codespaces est le plus serre
    plafond_learning, _ = cis.lire_plafond()
    assert plafond < plafond_learning


def test_le_cli_rend_le_verdict_de_la_section_demandee(tmp_path, monkeypatch, capsys):
    chemin = _politique(tmp_path, {
        "taille": {"plafond_octets": 10 * GIB},
        "taille_codespaces": {"plafond_octets": 6 * GIB},
    })
    monkeypatch.setattr(cis, "taille_image", lambda image, timeout=900: 7 * GIB)
    rc = cis.main(["--image", "x:y", "--politique", str(chemin),
                   "--section", "taille_codespaces"])
    assert rc == cis.EXIT_DEPASSE
    assert "6.00 Gio" in capsys.readouterr().out
    # meme image, l'autre section : elle passe
    assert cis.main(["--image", "x:y", "--politique", str(chemin)]) == cis.EXIT_OK


# --------------------------------------------------------------------------
# La mesure : lecture d'un export `docker save`, dans les deux formats
# --------------------------------------------------------------------------

def _couche(fichiers: dict) -> bytes:
    """Un tar de couche : {chemin: contenu}."""
    tampon = io.BytesIO()
    with tarfile.open(fileobj=tampon, mode="w") as tar:
        for chemin, contenu in fichiers.items():
            donnees = contenu.encode()
            info = tarfile.TarInfo(chemin)
            info.size = len(donnees)
            tar.addfile(info, io.BytesIO(donnees))
    return tampon.getvalue()


def _ajouter(tar: tarfile.TarFile, nom: str, donnees: bytes) -> None:
    info = tarfile.TarInfo(nom)
    info.size = len(donnees)
    tar.addfile(info, io.BytesIO(donnees))


def _export_classique(chemin: Path, couches: list) -> Path:
    with tarfile.open(chemin, "w") as tar:
        noms = []
        for index, donnees in enumerate(couches):
            nom = "couche%d/layer.tar" % index
            _ajouter(tar, nom, donnees)
            noms.append(nom)
        _ajouter(tar, "manifest.json",
                 json.dumps([{"Config": "cfg.json", "RepoTags": ["x:y"],
                              "Layers": noms}]).encode())
    return chemin


def _export_oci(chemin: Path, couches: list) -> Path:
    """Un export OCI (containerd) : blobs gzippes + index.json + oci-layout."""
    with tarfile.open(chemin, "w") as tar:
        entrees = []
        for donnees in couches:
            blob = gzip.compress(donnees)
            digest = hashlib.sha256(blob).hexdigest()
            _ajouter(tar, "blobs/sha256/" + digest, blob)
            entrees.append({
                "mediaType": "application/vnd.oci.image.layer.v1.tar+gzip",
                "digest": "sha256:" + digest,
                "size": len(blob),
            })
        manifeste = json.dumps({"schemaVersion": 2, "layers": entrees}).encode()
        digest_manifeste = hashlib.sha256(manifeste).hexdigest()
        _ajouter(tar, "blobs/sha256/" + digest_manifeste, manifeste)
        _ajouter(tar, "index.json", json.dumps({
            "schemaVersion": 2,
            "manifests": [{
                "mediaType": "application/vnd.oci.image.manifest.v1+json",
                "digest": "sha256:" + digest_manifeste,
                "size": len(manifeste),
            }],
        }).encode())
        _ajouter(tar, "oci-layout", b'{"imageLayoutVersion":"1.0.0"}')
    return chemin


def test_l_export_docker_classique_donne_la_taille_decompressee(tmp_path):
    couches = [_couche({"a.txt": "x" * 1000}), _couche({"b.txt": "y" * 4000})]
    archive = _export_classique(tmp_path / "img.tar", couches)
    assert cis.taille_export(archive) == 5000


def test_l_export_oci_compresse_donne_la_meme_grandeur(tmp_path):
    """Le point du #27547 : sous containerd, le blob est COMPRESSE.

    La taille du blob (celle que rend `.Size`) n'est PAS la taille extraite ;
    l'organe doit decompresser en flux et rendre la meme grandeur que pour
    l'export classique.
    """
    couches = [_couche({"a.txt": "x" * 1000}), _couche({"b.txt": "y" * 4000})]
    archive = _export_oci(tmp_path / "img-oci.tar", couches)
    mesure = cis.taille_export(archive)
    assert mesure == 5000
    # controle negatif : la taille du fichier exporte n'est pas la mesure
    assert archive.stat().st_size != 5000


def test_une_couche_compressee_dix_fois_plus_grosse_est_mesuree(tmp_path):
    """Un rapport de compression eleve ne doit pas faire mentir la mesure."""
    donnees = _couche({"gros.bin": "0" * 200000})
    archive = _export_oci(tmp_path / "gros.tar", [donnees])
    assert cis.taille_export(archive) == 200000
    assert archive.stat().st_size < 20000


def test_une_archive_qui_nest_pas_un_docker_save_est_refusee(tmp_path):
    chemin = tmp_path / "autre.tar"
    with tarfile.open(chemin, "w") as tar:
        _ajouter(tar, "bonjour.txt", b"bonjour")
    with pytest.raises(ValueError):
        cis.taille_export(chemin)


def test_une_couche_absente_de_l_export_est_refusee(tmp_path):
    chemin = tmp_path / "incomplet.tar"
    with tarfile.open(chemin, "w") as tar:
        _ajouter(tar, "manifest.json",
                 json.dumps([{"Layers": ["absent/layer.tar"]}]).encode())
    with pytest.raises(ValueError):
        cis.taille_export(chemin)


def _export_containerd_avec_attestation(chemin: Path, couches: list,
                                        avec_manifest_json: bool) -> Path:
    """Ce que rend `docker save` d'une image TIREE d'un registre.

    `index.json` pointe un index de plates-formes (image + attestation de
    provenance), et les couches portent le type docker `.tar.gzip`.
    """
    with tarfile.open(chemin, "w") as tar:
        def poser(donnees: bytes) -> str:
            digest = hashlib.sha256(donnees).hexdigest()
            _ajouter(tar, "blobs/sha256/" + digest, donnees)
            return "sha256:" + digest

        blobs = [poser(gzip.compress(c)) for c in couches]
        image = poser(json.dumps({"layers": [
            {"mediaType": "application/vnd.docker.image.rootfs.diff.tar.gzip", "digest": d}
            for d in blobs]}).encode())
        attestation = poser(json.dumps({"layers": [
            {"mediaType": "application/vnd.in-toto+json", "digest": blobs[0]}]}).encode())
        plateformes = poser(json.dumps({"manifests": [
            {"mediaType": "application/vnd.oci.image.manifest.v1+json",
             "digest": attestation, "platform": {"os": "unknown", "architecture": "unknown"}},
            {"mediaType": "application/vnd.oci.image.manifest.v1+json",
             "digest": image, "platform": {"os": "linux", "architecture": "amd64"}},
        ]}).encode())
        _ajouter(tar, "index.json", json.dumps({"manifests": [
            {"mediaType": "application/vnd.oci.image.index.v1+json",
             "digest": plateformes}]}).encode())
        _ajouter(tar, "oci-layout", b'{"imageLayoutVersion":"1.0.0"}')
        if avec_manifest_json:
            _ajouter(tar, "manifest.json", json.dumps([{"Layers": [
                "blobs/sha256/" + d.split(":", 1)[1] for d in blobs]}]).encode())
    return chemin


@pytest.mark.parametrize("avec_manifest_json", [True, False])
def test_l_image_tiree_du_registre_se_mesure_malgre_l_attestation(tmp_path, avec_manifest_json):
    """Le job qui publie mesure l'image tiree : index imbrique, type docker."""
    couches = [_couche({"a.txt": "x" * 1000}), _couche({"b.txt": "y" * 4000})]
    archive = _export_containerd_avec_attestation(
        tmp_path / "tiree.tar", couches, avec_manifest_json)
    assert cis.taille_export(archive) == 5000


def test_une_couche_zstd_est_refusee_en_le_disant(tmp_path):
    """Une couche que l'organe ne sait pas lire ne compte jamais pour zero."""
    archive = _export_classique(tmp_path / "zstd.tar", [cis.MAGIE_ZSTD + b"0" * 64])
    with pytest.raises(ValueError, match="zstd"):
        cis.taille_export(archive)
