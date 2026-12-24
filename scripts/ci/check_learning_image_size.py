"""Garde-fou de taille de l'image d'apprentissage (#27547).

Classe d'echec couverte
-----------------------
Quand l'image d'apprentissage est trop grosse, la **plate-forme Codespaces**
echoue a l'extraction de la couche (`no space left on device`) et ouvre un
**conteneur de recovery** vide : ni Jupyter, ni noyau, ni .NET. L'apprenant
voit un Codespace « Available » sans environment (mesure du 2026-12-24 dans
un Codespace reel, `rapport.md` du dossier de mesure).

Ce garde-fou compare la **taille decompressee** de l'image construite au
**plafond declare** dans
`docker-configurations/notebook-runner/learning_image_policy.json` (section
`taille`). Au-dessus du plafond : exit 1, avec un message qui dit quoi faire.

La grandeur mesuree
-------------------
Ce qui sature le disque d'un Codespace, c'est l'**extraction** des couches, pas
leur telechargement : la mesure pertinente est la somme des donnees de couches
**non compressees** (le tar de chaque couche).

Ni `docker image inspect --format '{{.Size}}'` ni la taille du `docker save`
ne donnent cette grandeur de facon fiable. Mesure du 2026-12-24 sur l'image
publiee, reconstruite et chargee par `buildx --load` sous le stockeur
**containerd** (`io.containerd.snapshotter.v1`, Docker 29.7) :

| grandeur | valeur |
| --- | --- |
| `.Size` | 4 185 098 800 octets (3,90 Gio) |
| archive `docker save` | 4 185 126 912 octets |
| somme des couches decompressees | 12 219 720 704 octets (11,38 Gio) |

Sous containerd, `.Size` est la **somme des blobs COMPRESSES** du manifeste,
et `docker save` produit un **export OCI** (`blobs/sha256/*` gzippes +
`index.json` + `oci-layout`), pas le format docker classique aux couches
`*.tar` non compressees. Un garde base sur l'un ou l'autre laisserait donc
passer une image qui echoue dans un Codespace.

L'organe mesure donc chaque couche en **decompressant son blob EN FLUX** et en
lisant les seuls en-tetes du tar (`tarfile` en mode `r|*`) : la grandeur est
celle de l'extraction, quel que soit le driver de stockage, et la mesure ne
charge jamais les donnees en memoire. Elle accepte les DEUX formats d'export
(OCI et docker classique). Le `docker save` est borne par `--timeout`
(defaut 900 s).

La decision (le plafond, son motif, sa source) n'est pas ici : elle est
declaree dans la politique, comme les exclusions de paquets. L'organe ne fait
que la lire et la comparer.

USAGE
-----
    python scripts/ci/check_learning_image_size.py --image ghcr.io/jsboige/coursia-learning:smoke
    python scripts/ci/check_learning_image_size.py --image ... --json
    # Mesure seule, sans verdict (utile pour le journal de construction) :
    python scripts/ci/check_learning_image_size.py --image ... --mesure-seule
    # Mesurer une archive deja exportee (sans appeler Docker) :
    python scripts/ci/check_learning_image_size.py --archive /tmp/image.tar --mesure-seule
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parents[2]

POLITIQUE = (
    REPO_ROOT / "docker-configurations" / "notebook-runner" / "learning_image_policy.json"
)

EXIT_OK = 0
EXIT_DEPASSE = 1
EXIT_INSTRUMENT = 2

GIB = 1024 ** 3


def lire_plafond(politique: Path = POLITIQUE) -> Tuple[int, Dict[str, str]]:
    """Le plafond declare (en octets) et les champs qui l'expliquent.

    Le champ `plafond_octets` est obligatoire : une politique sans plafond
    est une omission, pas une declaration.
    """
    donnees = json.loads(politique.read_text(encoding="utf-8"))
    section = donnees.get("taille") or {}
    plafond = section.get("plafond_octets")
    if not isinstance(plafond, int) or plafond <= 0:
        raise ValueError(
            "la politique %s ne declare pas de taille.plafond_octets" % politique)
    return plafond, section


def _lire_json(tar: tarfile.TarFile, nom: str) -> object:
    extrait = tar.extractfile(nom)
    if extrait is None:
        raise ValueError("membre illisible : %s" % nom)
    return json.loads(extrait.read())


def _couches_docker_classique(tar: tarfile.TarFile) -> List[Tuple[str, bool]]:
    """Export docker classique : chaque couche est un `*.tar` NON compresse."""
    manifeste = _lire_json(tar, "manifest.json")
    if not manifeste:
        raise ValueError("manifest.json vide : pas d'image dans l'export")
    couches = manifeste[0].get("Layers") or []
    if not couches:
        raise ValueError("manifest.json sans couche : export illisible")
    return [(nom, False) for nom in couches]


def _couches_oci(tar: tarfile.TarFile) -> List[Tuple[str, bool]]:
    """Export OCI : les couches sont des blobs, le plus souvent gzippes.

    L'index nomme le manifeste de l'image ; celui-ci porte, par couche, son
    `digest` (qui donne le chemin du blob) et son `mediaType`, qui dit si la
    couche est compressee (`+gzip`, `+zstd`) ou non (`.tar`).
    """
    index = _lire_json(tar, "index.json")
    entrees = index.get("manifests") or []
    if not entrees:
        raise ValueError("index.json sans manifeste")
    manifeste = None
    for entree in entrees:
        if entree.get("mediaType") in (
                "application/vnd.oci.image.manifest.v1+json",
                "application/vnd.docker.distribution.manifest.v2+json"):
            digest = entree.get("digest", "")
            if digest.startswith("sha256:"):
                manifeste = _lire_json(tar, "blobs/sha256/" + digest.split(":", 1)[1])
                break
    if manifeste is None:
        raise ValueError("aucun manifeste d'image dans l'index OCI")
    couches: List[Tuple[str, bool]] = []
    for couche in manifeste.get("layers") or []:
        digest = couche.get("digest", "")
        if not digest.startswith("sha256:"):
            raise ValueError("digest de couche illisible : %r" % digest)
        media = couche.get("mediaType", "")
        compressee = media.endswith("+gzip") or "+zstd" in media
        if not compressee and not media.endswith(".tar"):
            raise ValueError("mediaType de couche inconnu : %r" % media)
        couches.append(("blobs/sha256/" + digest.split(":", 1)[1], compressee))
    if not couches:
        raise ValueError("manifeste OCI sans couche")
    return couches


def _taille_couche(tar: tarfile.TarFile, nom: str, compressee: bool) -> int:
    """Taille decompressee d'une couche : en-tetes du tar, donnees ignorees.

    Le flux est decompresse au vol (`r|gz` / `r|`) : la memoire ne porte
    jamais une couche entiere, et les blocs de donnees des fichiers sont
    sautes par `tarfile` (on itere les membres, on ne les extrait pas). La
    somme des `size` est la taille occupee par les fichiers a l'extraction,
    hors en-tetes du tar (environ 0,5 %) et hors liens durs, comme `du`.
    """
    brut = tar.extractfile(nom)
    if brut is None:
        raise ValueError("couche illisible : %s" % nom)
    mode = "r|gz" if compressee else "r|"
    with tarfile.open(fileobj=brut, mode=mode) as couche:
        return sum(m.size for m in couche)


def taille_export(archive: Path) -> int:
    """Somme des donnees de couches NON compressees d'un `docker save`.

    Accepte l'export docker classique (couches `*.tar`) et l'export OCI
    (couches `blobs/sha256/*`, compressees ou non).
    """
    with tarfile.open(archive, "r") as tar:
        noms = set(tar.getnames())
        if "oci-layout" in noms and "index.json" in noms:
            couches = _couches_oci(tar)
        elif "manifest.json" in noms:
            couches = _couches_docker_classique(tar)
        else:
            raise ValueError("archive sans manifest.json ni index.json : pas un docker save")
        total = 0
        for nom, compressee in couches:
            if nom not in noms:
                raise ValueError("couche absente de l'export : %s" % nom)
            total += _taille_couche(tar, nom, compressee)
        return total


def tailles_par_couche(archive: Path) -> List[Tuple[str, int]]:
    """La taille decompressee de CHAQUE couche (journal de construction).

    L'ordre est celui du manifeste : la couche qui pese est alors nommee,
    ce qui sert a reduire l'image au bon endroit.
    """
    with tarfile.open(archive, "r") as tar:
        noms = set(tar.getnames())
        if "oci-layout" in noms and "index.json" in noms:
            couches = _couches_oci(tar)
        elif "manifest.json" in noms:
            couches = _couches_docker_classique(tar)
        else:
            raise ValueError("archive sans manifest.json ni index.json : pas un docker save")
        return [(nom, _taille_couche(tar, nom, compressee))
                for nom, compressee in couches]


def taille_image(image: str, timeout: int = 900) -> int:
    """La taille non compressee de l'image, en octets, via `docker save`.

    Le `docker save` produit une archive sur disque : on la jette apres la
    mesure. La sortie n'est pas lue en memoire (12 Go).
    """
    with tempfile.TemporaryDirectory(prefix="coursia-taille-") as dossier:
        cible = Path(dossier) / "image.tar"
        resultat = subprocess.run(
            ["docker", "save", image, "-o", str(cible)],
            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
            timeout=timeout)
        if resultat.returncode != 0:
            raise RuntimeError("docker save a echoue : %s"
                               % resultat.stderr.decode("utf-8", "replace")[:300])
        return taille_export(cible)


def taille_inspect(image: str) -> int:
    """La valeur de `docker image inspect .Size` (depend du driver).

    Conservee pour le JOURNAL (comparaison avec la taille decompressee), pas
    pour le verdict : sous containerd, c'est la somme des blobs compresses.
    """
    resultat = subprocess.run(
        ["docker", "image", "inspect", "--format", "{{.Size}}", image],
        capture_output=True, text=True, encoding="utf-8", errors="replace")
    if resultat.returncode != 0:
        raise RuntimeError("docker image inspect a echoue : %s"
                           % (resultat.stderr or resultat.stdout).strip()[:300])
    texte = resultat.stdout.strip()
    try:
        return int(texte)
    except ValueError:
        raise RuntimeError("taille d'image illisible : %r" % texte)


def verdict(taille: int, plafond: int) -> Tuple[bool, str]:
    """L'image tient-elle sous le plafond ? (oui/non, message).

    Message d'echec : il dit quoi faire, pas seulement ce qui est mesure.
    """
    if taille <= plafond:
        return True, ("taille decompressee %.2f Gio <= plafond %.2f Gio"
                      % (taille / GIB, plafond / GIB))
    return False, (
        "image trop grosse : %.2f Gio decompresses > plafond declare %.2f Gio "
        "(depassement %.2f Gio). "
        "Deux voies : (1) reduire l'image (caches uv/pip/conda, toolchain Lean, "
        "paquets hors verrou) dans "
        "docker-configurations/notebook-runner/Dockerfile ; (2) si la place "
        "reellement disponible dans un Codespace a change, declarer un nouveau "
        "plafond dans learning_image_policy.json (section `taille`), avec un "
        "motif et une source. Sans plafond juge, une image trop grosse ne "
        "sera vue qu'a l'ouverture d'un Codespace, en conteneur de recovery."
        % (taille / GIB, plafond / GIB, (taille - plafond) / GIB))


def main(argv: Optional[Sequence[str]] = None) -> int:
    parseur = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parseur.add_argument("--image", default="ghcr.io/jsboige/coursia-learning:smoke",
                          help="image construite a mesurer")
    parseur.add_argument("--politique", default=str(POLITIQUE))
    parseur.add_argument("--timeout", type=int, default=900,
                          help="plafond de la mesure `docker save`, en secondes")
    parseur.add_argument("--archive", default=None,
                          help="mesurer une archive `docker save` deja exportee")
    parseur.add_argument("--mesure-seule", action="store_true",
                          help="rendre la mesure sans la comparer au plafond")
    parseur.add_argument("--json", action="store_true", help="rendre le verdict en JSON")
    args = parseur.parse_args(argv)

    try:
        if args.archive:
            taille = taille_export(Path(args.archive))
        else:
            taille = taille_image(args.image, timeout=args.timeout)
    except (RuntimeError, subprocess.TimeoutExpired, OSError,
            tarfile.TarError, ValueError) as exc:
        print("instrument casse : %s" % exc, file=sys.stderr)
        return EXIT_INSTRUMENT
    if args.mesure_seule:
        print("taille_decompressee_octets=%d (%.3f Gio)" % (taille, taille / GIB))
        return EXIT_OK

    try:
        plafond, section = lire_plafond(Path(args.politique))
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        print("instrument casse : %s" % exc, file=sys.stderr)
        return EXIT_INSTRUMENT

    ok, message = verdict(taille, plafond)
    if args.json:
        print(json.dumps({
            "image": args.image,
            "taille_octets": taille,
            "plafond_octets": plafond,
            "verdict": "OK" if ok else "TROP_GROSSE",
            "message": message,
            "motif": section.get("motif", ""),
            "source": section.get("source", ""),
        }, indent=1, ensure_ascii=False))
    else:
        print(message)
    return EXIT_OK if ok else EXIT_DEPASSE


if __name__ == "__main__":
    sys.exit(main())

