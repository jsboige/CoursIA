#!/usr/bin/env python3
"""Mesure hors-ligne du volume de checkout et du contrat miroir d'un hote de runners.

Deux modes, tous deux en lecture seule et sans reseau :

Le "sans reseau" est un contrat, pas une intention. Il tient sur TOUTE version
de git : chaque appel git passe par un delai maximal, et la lecture des
objets passe par l'**inventaire local** (`cat-file --batch-all-objects`),
qui ne declenche jamais de fetch paresseux. Sans cela, une lecture d'un objet
absent dans un clone partiel (`--filter=blob:none`) declenchait un **fetch
paresseux** des objets manquants : l'organe sortait en reseau et pouvait
rester bloque (mesure le 28/11 sur ce siege : 5 h 40 sans sortie).
`GIT_NO_LAZY_FETCH=1` (git >= 2.45) reste pose comme garde supplementaire,
mais il ne porte plus le contrat a lui seul : la variable est IGNOREE sur un
git plus ancien, et le runner CI tourne git 2.43 (mesure du 02/12).
Sur un clone partiel, l'organe le dit et renonce a mesurer l'historique
complet du distant, qui n'est pas mesurable hors-ligne.

- mode clone (defaut) : mesure, sur un clone local, du poids qu'un job
  telemetry doit telecharger pour un checkout, puis derive le tableau
  avant/apres des octets recus par job (regime `fetch-depth: 0` sans filtre
  contre regime `fetch-depth: 0` + `filter: blob:none`, puis contre un
  checkout limite aux chemins d'outillage).
- mode miroir (`--mirror`) : mesure l'etat d'un miroir bare d'hote (taille,
  nombre de refs, fraicheur, `gc.auto`, alternates) et, si `--gitconfig` est
  fourni, verifie que le miroir est reellement branche sur les checkouts
  (une section `url.<miroir>.insteadOf`).

Contexte : issue #26383 (roo-extensions#4376, volet CoursIA). Les criteres
"tableau avant/apres des octets recus par job" et "tableau hote par hote"
n'etaient mesures par aucun outil du depot ; ils etaient donc rediges a la
main, sans etat verifie.

Usage :
    python scripts/ci/measure_checkout_volume.py --path .
    python scripts/ci/measure_checkout_volume.py --path . --git-timeout-s 900
    python scripts/ci/measure_checkout_volume.py --mirror /home/<user>/.../objects-mirror.git \
        --gitconfig /home/<user>/.gitconfig --json
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Any

BIG_BLOB_DEFAULT_MIB = 5.0
MIB = 1024 * 1024
GIB = 1024 * MIB

# Delai maximal d'un appel git : un blocage devient une erreur lisible au lieu
# de figer l'organe (mesure le 28/11 sur ce siege : 5 h 40 sans sortie).
#
# Le delai reste un PLAFOND, mais il doit etre reglable : sur un magasin de
# 64,5 M objets, l'inventaire local (`cat-file --batch-all-objects`) depasse
# 120 s et l'organe rendait une erreur au lieu d'une mesure (mesure du 14/12
# sur ce siege, sur le clone principal). Deux portes, dans cet ordre :
# l'option `--git-timeout-s`, puis la variable d'environnement
# `COURSIA_GIT_TIMEOUT_S`. Une valeur illisible ou non positive retombe sur
# le defaut : on ne desarme jamais le garde-fou du 28/11.
GIT_TIMEOUT_S_DEFAULT = 120
GIT_TIMEOUT_ENV = "COURSIA_GIT_TIMEOUT_S"


def _timeout_depuis_environnement() -> int:
    """Delai maximal lu dans l'environnement, ou le defaut si la valeur est illisible."""
    brute = os.environ.get(GIT_TIMEOUT_ENV, "").strip()
    if not brute:
        return GIT_TIMEOUT_S_DEFAULT
    try:
        valeur = int(brute)
    except ValueError:
        return GIT_TIMEOUT_S_DEFAULT
    return valeur if valeur > 0 else GIT_TIMEOUT_S_DEFAULT


GIT_TIMEOUT_S = _timeout_depuis_environnement()

# Chemins d'outillage : ce qu'un garde CI materialise reellement (scripts de
# validation, workflows, documentation referencee, configuration du harnais).
OUTILLAGE_PATHS = ("scripts/", ".github/", "docs/", ".claude/", "docker-configurations/")


# Variables GIT_* heritees qui peuvent fausser ou bloquer un appel git.
# - redirection de depot : l'appel porterait sur un AUTRE depot que celui
#   demande ;
# - configuration injectee : `GIT_CONFIG_COUNT` (avec `GIT_CONFIG_KEY_*` /
#   `GIT_CONFIG_VALUE_*`) ajoute des clefs a la configuration heritee ;
# - invite de credentials : `GIT_ASKPASS` peut lancer un programme qui attend
#   une saisie.
_GIT_ENV_DROP = (
    "GIT_DIR",
    "GIT_WORK_TREE",
    "GIT_INDEX_FILE",
    "GIT_OBJECT_DIRECTORY",
    "GIT_COMMON_DIR",
    "GIT_ALTERNATE_OBJECT_DIRECTORIES",
    "GIT_QUARANTINE_PATH",
    "GIT_NAMESPACE",
    "GIT_CONFIG_COUNT",
    "GIT_ASKPASS",
)


def _git_env(hermetique: bool = True) -> dict[str, str]:
    """Environnement des appels git : hors-ligne, sans redirection, hermetique.

    Dans un clone partiel (`--filter=blob:none`), git peut aller chercher les
    objets manquants sur le distant pendant une simple lecture d'objets : le
    contrat « hors-ligne » de l'organe etait donc rompu, et l'appel pouvait
    rester bloque sur le reseau. `GIT_NO_LAZY_FETCH=1` (git >= 2.45) interdit
    ce fetch ; sur un git plus ancien la variable est ignoree, et le delai
    maximal prend le relais.

    #26383 -- trois fuites d'environnement corrigees ici :

    - **redirection de depot** : `GIT_DIR`, `GIT_WORK_TREE`, `GIT_INDEX_FILE`
      et voisines font porter les appels sur un AUTRE depot que celui demande.
      L'organe mesure LE depot qu'on lui donne, jamais celui que
      l'environnement ambiant impose.
    - **invite de credentials** : `GIT_ASKPASS` ou une invite terminal
      laissaient l'appel attendre une saisie, jusqu'au delai maximal.
      `GIT_TERMINAL_PROMPT=0` rend l'echec immediat et nomme.
    - **configuration globale et systeme** : l'organe mesure un depot, pas la
      machine qui l'execute. Or la configuration heritee peut *casser* l'appel
      (un `include.path` vers un fichier absent fait echouer git net) ou le
      *ralentir* (une configuration hote sur un volume lent bloque l'appel
      jusqu'au delai maximal). Mesure du 02/12 sur les journaux de CI : le
      test `test_the_measurement_stays_offline_even_without_the_lazy_fetch_guard`
      bloquait 120 s sur le runner `myia-po-2027-linux-docker-1` (job
      143467056433) et passait sur `myia-ai-01-linux-main-1`, a git identique
      (2.43.0) ; la lecture de l'inventaire etait celle de l'organe, qui
      lisait alors la configuration du runner. L'instrument est donc
      hermetique : configuration globale ET systeme neutralisees.

    `hermetique=False` est reserve a la mesure d'un MIROIR, ou la
    configuration globale de l'hote EST l'objet mesure (`gc.auto`,
    `insteadOf`) : la neutraliser y effacerait la ligne a remplir du tableau
    hote par hote de #26383.
    """
    env = {k: v for k, v in os.environ.items() if k not in _GIT_ENV_DROP}
    env["GIT_NO_LAZY_FETCH"] = "1"
    env["GIT_TERMINAL_PROMPT"] = "0"
    if hermetique:
        env["GIT_CONFIG_GLOBAL"] = os.devnull
        env["GIT_CONFIG_SYSTEM"] = os.devnull
        env["GIT_CONFIG_NOSYSTEM"] = "1"
    return env


def _git(repo: Path, *args: str, hermetique: bool = True) -> str:
    try:
        proc = subprocess.run(
            ["git", "-c", "core.quotePath=false", "-c", "safe.directory=*", "-C", str(repo), *args],
            capture_output=True,
            text=True,
            check=False,
            encoding="utf-8",
            errors="replace",
            env=_git_env(hermetique),
            timeout=GIT_TIMEOUT_S,
        )
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError(
            f"git {' '.join(args)} a depasse {GIT_TIMEOUT_S} s : lecture bloquee "
            "(clone partiel et fetch paresseux ?)"
        ) from exc
    if proc.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} a echoue : {proc.stderr.strip()}")
    return proc.stdout


def _config_get(repo: Path, key: str) -> str | None:
    """Valeur d'une cle de configuration git, ou None si elle est absente.

    Un **timeout leve** : un timeout n'est pas une absence. L'avaler faisait
    disparaitre le marqueur de partialite (mesure Hermes 29/11 sur ce siege :
    le mode partiel passait a « historique complet » et l'avertissement
    « clone partiel » avec lui), et l'organe presentait alors la masse d'un
    magasin partiel comme celle d'un historique complet.
    """
    try:
        proc = subprocess.run(
            ["git", "-c", "safe.directory=*", "-C", str(repo), "config", "--get", key],
            capture_output=True,
            text=True,
            check=False,
            encoding="utf-8",
            errors="replace",
            env=_git_env(),
            timeout=GIT_TIMEOUT_S,
        )
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError(
            f"git config --get {key} a depasse {GIT_TIMEOUT_S} s : "
            "l'etat du depot est inconnu, il ne peut pas etre lu comme « absent »"
        ) from exc
    if proc.returncode != 0:
        return None
    return proc.stdout.strip() or None


def _parse_human_size(text: str) -> int:
    """Convertit la taille humaine de `git count-objects -vH` en octets."""
    text = text.strip()
    if not text or text.lower() == "none":
        return 0
    units = {"kib": 1024, "mib": MIB, "gib": GIB, "tib": 1024 * GIB}
    parts = text.split()
    try:
        value = float(parts[0])
    except (IndexError, ValueError):
        return 0
    if len(parts) > 1 and parts[1].lower() in units:
        value *= units[parts[1].lower()]
    return int(value)


def history_breakdown(repo: Path) -> dict[str, int]:
    """Repartition (nombre, octets disque) des objets du depot, par type.

    C'est le contenu du pack : c'est ce qu'un fetch d'historique complet
    transfere, et la soustraction des blobs donne exactement le poids d'un
    fetch `filter: blob:none`.
    """
    out = _git(repo, "cat-file", "--batch-all-objects", "--batch-check=%(objecttype) %(objectsize:disk)")
    stats: dict[str, list[int]] = {}
    for line in out.splitlines():
        parts = line.split()
        if len(parts) != 2:
            continue
        otype, size = parts[0], parts[1]
        try:
            bucket = stats.setdefault(otype, [0, 0])
            bucket[0] += 1
            bucket[1] += int(size)
        except ValueError:
            continue
    return {otype: {"objects": values[0], "bytes": values[1]} for otype, values in stats.items()}


def head_blobs(repo: Path) -> list[tuple[str, int, int]]:
    """Blobs materialises par un checkout de HEAD : (chemin, octets, octets disque).

    `octets` est la taille decompressee (ce que le checkout ecrit sur le disque
    de travail) ; `octets disque` est la taille stockee (ce que le reseau
    transfere). Les deux sont distincts : les carnets a sorties embarquees
    compressent mal, les blobs de zeros compressent trop bien.

    #26383 -- la lecture se fait par l'**inventaire local**
    (`cat-file --batch-all-objects`), croise avec `ls-tree`. L'inventaire
    enumere le magasin local et ne declenche JAMAIS de fetch paresseux ;
    l'ancienne lecture (`cat-file --batch-check <chemins>`) partait chercher
    l'objet absent sur le distant des que `GIT_NO_LAZY_FETCH=1` etait ignoree
    -- c'est-a-dire sur tout git < 2.45, dont le runner CI (git 2.43).
    Mesure du 02/12 : sur ce siege (git 2.48, garde neutralise pour simuler le
    git ancien), l'ancienne lecture ramenait le blob distant DANS le magasin
    local -- le contrat hors-ligne de l'organe etait rompu en silence, et la
    mesure annoncait un HEAD que le disque local ne portait pas.
    Un objet absent du magasin local n'est donc plus lu : il n'est pas
    materialise, il n'est pas comptabilise, et il n'a pas ete telecharge.
    """
    out = _git(repo, "ls-tree", "-r", "HEAD")
    paths: dict[str, str] = {}
    for line in out.splitlines():
        meta, _, path = line.partition("\t")
        parts = meta.split()
        if len(parts) != 3 or parts[1] != "blob":
            continue
        paths[parts[2]] = path
    if not paths:
        return []

    inventaire = _git(
        repo, "cat-file", "--batch-all-objects",
        "--batch-check=%(objectname) %(objectsize) %(objectsize:disk)",
    )
    rows: list[tuple[str, int, int]] = []
    for line in inventaire.splitlines():
        parts = line.split()
        if len(parts) != 3:
            continue
        sha, size, disk = parts
        if sha not in paths:
            continue
        try:
            rows.append((paths[sha], int(size), int(disk)))
        except ValueError:
            continue
    return rows


def _top_level(path: str) -> str:
    head = path.split("/", 1)[0]
    return head if "/" in path else "(racine)"


def _count_refs(repo: Path, prefix: str) -> int:
    """Nombre de refs sous un prefixe (`refs/heads`, `refs/remotes`, ...)."""
    out = _git(repo, "for-each-ref", "--format=%(refname)", prefix)
    return len([line for line in out.splitlines() if line])


def measure_clone(repo: Path, big_blob_mib: float = BIG_BLOB_DEFAULT_MIB) -> dict[str, Any]:
    """Mesure le poids d'un checkout et derive le tableau avant/apres."""
    head = _git(repo, "rev-parse", "HEAD").strip()
    avertissements: list[str] = []

    # Partialite : trois etats, jamais deux. « indetermine » est le troisieme
    # et il compte -- on ne peut pas le confondre avec « complet ».
    try:
        promisor = _config_get(repo, "remote.origin.promisor")
        partialclone = _config_get(repo, "extensions.partialclone")
        partial = bool(promisor or partialclone)
        partialite = "partiel" if partial else "complet"
    except RuntimeError as exc:
        promisor = partialclone = None
        partial = None
        partialite = "indetermine"
        avertissements.append(
            f"partialite indeterminee ({exc}) : l'organe ne sait pas si ce depot est un "
            "clone partiel, donc il ne publie aucun chiffre 'apres' : dans un clone "
            "partiel ces lignes ne sont pas mesurables, et les publier ferait lire "
            "« le filtre ne coute rien » la ou un job 'filter: blob:none' telecharge "
            "les blobs de HEAD"
        )
    try:
        filtre = _config_get(repo, "remote.origin.partialclonefilter")
    except RuntimeError as exc:
        filtre = None
        avertissements.append(f"filtre de partialite illisible ({exc}) : filtre inconnu")

    refs_total = _count_refs(repo, "refs")
    refs_remotes = _count_refs(repo, "refs/remotes")
    if partial:
        avertissements.append(
            f"clone partiel (promisor={promisor or partialclone}, filtre {filtre or 'inconnu'}) : "
            "les objets absents du magasin local ne sont pas comptes et ne sont pas "
            "telecharges (lecture hors-ligne imposee), donc le chiffre 'avant' couvre les "
            "seuls objets presents sur ce disque -- l'historique complet du distant n'est "
            "pas mesurable ici"
        )
    if refs_remotes:
        avertissements.append(
            f"magasin multi-branches : {refs_remotes} branches distantes suivies "
            f"(refs/remotes), {refs_total} refs au total -- la masse 'avant' est celle "
            "de CE magasin, branches comprise ; elle ne vaut pas le volume d'un job qui "
            "ne clone qu'une branche. Pour le regime 'fetch-depth: 0' (toutes les "
            "branches), la reference est le magasin complet de l'hote (mode --mirror)"
        )
    breakdown = history_breakdown(repo)
    blobs = head_blobs(repo)

    big_limit = int(big_blob_mib * MIB)
    big = sorted(
        [(path, size) for path, size, _disk in blobs if size >= big_limit],
        key=lambda item: item[1],
        reverse=True,
    )

    by_dir: dict[str, dict[str, int]] = {}
    for path, size, disk in blobs:
        bucket = by_dir.setdefault(_top_level(path), {"files": 0, "bytes": 0, "disk_bytes": 0})
        bucket["files"] += 1
        bucket["bytes"] += size
        bucket["disk_bytes"] += disk

    outillage_bytes = sum(disk for path, _size, disk in blobs if path.startswith(OUTILLAGE_PATHS))

    history_bytes = sum(entry["bytes"] for entry in breakdown.values())
    blob_bytes = breakdown.get("blob", {}).get("bytes", 0)
    sans_blobs_bytes = history_bytes - blob_bytes
    head_blobs_disk = sum(disk for _path, _size, disk in blobs)
    head_blobs_size = sum(size for _path, size, _disk in blobs)

    # Deux choses, deux regles distinctes.
    #
    # 1. Les lignes « apres » decrivent ce que coutait *un job* qui clone avec
    #    `filter: blob:none`. Depuis un depot deja partiel, elles ne sont pas
    #    mesurables : « avant » ne couvre que les objets presents sur ce
    #    disque, « apres » supposerait un magasin distant dont on ignore la
    #    taille. Les deux lignes ne partagent donc pas la meme base de mesure,
    #    et leur delta annoncerait une economie qui n'est pas mesuree.
    #
    # 2. Les chiffres « poids de HEAD » et « blobs volumineux » se mesurent
    #    sur le local -- ils sont justes **si** les blobs de HEAD sont
    #    presents dans le magasin local. Dans un clone partiel non
    #    materialise, ils sont vides *par construction* : les afficher comme
    #    « 0 o » ferait croire a un HEAD vide, pas a une absence de mesure.
    mesurable = partialite == "complet"
    head_mesurable = bool(blobs)

    return {
        "repo": str(repo),
        "head": head,
        "clone_partiel": partial,
        "partialite": partialite,
        "filtre_partiel": filtre,
        "refs": {"total": refs_total, "distantes": refs_remotes},
        "avertissements": avertissements,
        "history": {
            "total_bytes": history_bytes,
            "by_type": breakdown,
        },
        "head_blobs": {
            "files": len(blobs),
            "bytes": head_blobs_size,
            "disk_bytes": head_blobs_disk,
            "by_top_dir": dict(sorted(by_dir.items(), key=lambda kv: kv[1]["disk_bytes"], reverse=True)),
        },
        "big_blobs": {
            "threshold_mib": big_blob_mib,
            "count": len(big),
            "bytes": sum(size for _path, size in big),
            "top": [{"path": path, "bytes": size} for path, size in big[:10]],
        },
        "before_after": {
            "mesurable": mesurable,
            "avant_octets_par_job": history_bytes,
            "avant_libelle": (
                "objets presents localement (clone partiel : l'historique complet du "
                "distant n'est pas mesurable hors-ligne)"
                if partial
                else (
                    "objets presents localement (etat du depot indetermine : la "
                    "partialite n'a pas pu etre lue, l'historique complet du "
                    "distant n'est pas mesurable hors-ligne)"
                    if partialite == "indetermine"
                    else "historique complet (fetch-depth: 0 sans filtre)"
                )
            ),
            # En mode partiel (ou indeterminate), le « apres » n'est pas mesurable :
            # les blobs de HEAD sont absents du magasin local, donc le tableau
            # afficherait « -0,0 % » et ferait lire « le filtre ne coute rien » la
            # ou un job `filter: blob:none` telecharge bel et bien les blobs de HEAD.
            # Une valeur absente se rend « non mesurable » : c'est plus honnete
            # qu'un chiffre fake.
            "apres_blob_none_octets": (sans_blobs_bytes + head_blobs_disk) if mesurable else None,
            "apres_blob_none_libelle": (
                "historique sans blobs (filter: blob:none) + blobs de HEAD telecharges"
                if mesurable
                else "non mesurable depuis un clone partiel : 'avant' et 'apres' ne "
                "partagent pas la meme base de mesure"
            ),
            "apres_outillage_octets": (sans_blobs_bytes + outillage_bytes) if mesurable else None,
            "apres_outillage_libelle": (
                "historique sans blobs + seuls les chemins d'outillage materialises"
                if mesurable
                else "non mesurable depuis un clone partiel : 'avant' et 'apres' ne "
                "partagent pas la meme base de mesure"
            ),
            "delta_blob_none_octets": (
                history_bytes - (sans_blobs_bytes + head_blobs_disk) if mesurable else None
            ),
            "delta_outillage_octets": (
                history_bytes - (sans_blobs_bytes + outillage_bytes) if mesurable else None
            ),
            "part_reelle_blobs_octets": head_blobs_size if head_mesurable else None,
            "outillage_paths": list(OUTILLAGE_PATHS),
            "outillage_octets": outillage_bytes if head_mesurable else None,
            "head_mesurable": head_mesurable,
        },
    }


def measure_mirror(mirror: Path, gitconfig: Path | None = None) -> dict[str, Any]:
    """Mesure l'etat d'un miroir bare et son branchement eventuel sur les checkouts."""
    if not (mirror / "objects").is_dir():
        raise RuntimeError(f"{mirror} n'est pas un depot git bare (objects/ absent)")

    breakdown = history_breakdown(mirror)
    pack_bytes = sum(entry["bytes"] for entry in breakdown.values())

    refs = [line for line in _git(mirror, "for-each-ref", "--format=%(refname)").splitlines() if line]
    backup_refs = [ref for ref in refs if ref.startswith("refs/backup/")]

    # La configuration globale de l'hote est ici l'OBJET MESURE (c'est elle
    # qui porte `gc.auto` et le branchement `insteadOf` du miroir) : elle est
    # donc lue telle quelle, sans neutralisation. Les autres appels de cette
    # fonction (inventaire, refs) restent hermetiques.
    config = _git(mirror, "config", "--list", hermetique=False)
    gc_auto = None
    for line in config.splitlines():
        if line.startswith("gc.auto="):
            gc_auto = line.split("=", 1)[1]

    alternates_path = mirror / "objects" / "info" / "alternates"
    alternates = alternates_path.read_text(encoding="utf-8", errors="replace").strip() if alternates_path.is_file() else None

    pack_dir = mirror / "objects" / "pack"
    newest_pack = None
    newest_pack_mtime = None
    if pack_dir.is_dir():
        packs = [p for p in pack_dir.glob("*.pack") if p.is_file()]
        if packs:
            newest_pack = max(packs, key=lambda p: p.stat().st_mtime)
            newest_pack_mtime = newest_pack.stat().st_mtime

    wiring_evidence: list[str] = []
    wired = None
    if gitconfig is not None:
        if gitconfig.is_file():
            text = gitconfig.read_text(encoding="utf-8", errors="replace")
            for line in text.splitlines():
                stripped = line.strip()
                if "insteadof" in stripped.lower():
                    wiring_evidence.append(stripped)
        wired = bool(wiring_evidence)

    return {
        "mirror": str(mirror),
        "pack_bytes": pack_bytes,
        "by_type": breakdown,
        "refs": len(refs),
        "backup_refs": len(backup_refs),
        "gc_auto": gc_auto,
        "alternates": alternates,
        "newest_pack": str(newest_pack) if newest_pack else None,
        "newest_pack_mtime": newest_pack_mtime,
        "gitconfig": str(gitconfig) if gitconfig else None,
        "wired_instead_of": wired,
        "wiring_evidence": wiring_evidence,
    }


def _fmt_bytes(value: int) -> str:
    if value >= GIB:
        return f"{value / GIB:.2f} GiB"
    if value >= MIB:
        return f"{value / MIB:.1f} MiB"
    if value >= 1024:
        return f"{value / 1024:.1f} KiB"
    return f"{value} o"


def _pct(part: int, whole: int) -> str:
    if whole <= 0:
        return "-"
    return f"{100.0 * part / whole:.1f} %"


def render_clone(report: dict[str, Any]) -> str:
    ba = report["before_after"]
    head = report["head_blobs"]
    lines = [
        f"Depot   : {report['repo']}",
        f"HEAD    : {report['head']}",
        f"Refs    : {report['refs']['total']} au total ({report['refs']['distantes']} distantes)",
    ]
    for avertissement in report.get("avertissements", []):
        lines.append(f"ATTENTION : {avertissement}")
    lines += [
        "",
        "Octets recus par job (mesure locale, hors-ligne)",
        f"  avant  (historique complet, sans filtre)          : {_fmt_bytes(ba['avant_octets_par_job'])}",
    ]
    if ba.get("mesurable", True):
        lines += [
            f"  apres  (filter: blob:none + blobs de HEAD)         : {_fmt_bytes(ba['apres_blob_none_octets'])}"
            f"  (-{_pct(ba['delta_blob_none_octets'], ba['avant_octets_par_job'])})",
            f"  apres  (filter: blob:none + chemins d'outillage)    : {_fmt_bytes(ba['apres_outillage_octets'])}"
            f"  (-{_pct(ba['delta_outillage_octets'], ba['avant_octets_par_job'])})",
        ]
    else:
        lines += [
            "  apres  (filter: blob:none + blobs de HEAD)         : non mesurable"
            " (clone partiel : 'avant' et 'apres' ne partagent pas la meme base)",
            "  apres  (filter: blob:none + chemins d'outillage)    : non mesurable"
            " (clone partiel : 'avant' et 'apres' ne partagent pas la meme base)",
        ]
    if ba.get("head_mesurable", True):
        lines += [
            f"  part reelle (blobs materialises par le checkout)   : {_fmt_bytes(ba['part_reelle_blobs_octets'])}",
            f"  chemins d'outillage materialises                   : {_fmt_bytes(ba['outillage_octets'])}",
        ]
    else:
        lines += [
            "  part reelle (blobs materialises par le checkout)   : non mesurable"
            " (les blobs de HEAD sont absents du magasin local)",
            "  chemins d'outillage materialises                   : non mesurable"
            " (les blobs de HEAD sont absents du magasin local)",
        ]
    lines += [
        "",
        "Poids de HEAD par repertoire de premier niveau (octets transferes)",
    ]
    if ba.get("head_mesurable", True):
        lines.append(f"  {len(head['by_top_dir'])} repertoires, {_fmt_bytes(head['disk_bytes'])} au total")
        for name, entry in list(head["by_top_dir"].items())[:10]:
            lines.append(
                f"    {_fmt_bytes(entry['disk_bytes']):>10}"
                f"  ({_pct(entry['disk_bytes'], head['disk_bytes']):>6})  {name}"
            )
    else:
        lines.append(
            "  non mesurable (les blobs de HEAD sont absents du magasin local, le "
            "poids par repertoire serait vide par construction)"
        )
    lines += [
        "",
        "Blobs volumineux dans HEAD",
    ]
    if ba.get("head_mesurable", True):
        lines.append(
            f"  seuil {report['big_blobs']['threshold_mib']} MiB : {report['big_blobs']['count']} blobs, "
            f"{_fmt_bytes(report['big_blobs']['bytes'])}"
        )
        for item in report["big_blobs"]["top"]:
            lines.append(f"    {_fmt_bytes(item['bytes']):>10}  {item['path']}")
    else:
        lines.append(
            "  non mesurable (les blobs de HEAD sont absents du magasin local, la "
            "liste serait vide par construction)"
        )
    return "\n".join(lines)


def render_mirror(report: dict[str, Any]) -> str:
    lines = [
        f"Miroir  : {report['mirror']}",
        f"Taille  : {_fmt_bytes(report['pack_bytes'])}",
        f"Refs    : {report['refs']} (dont {report['backup_refs']} refs/backup/)",
        f"gc.auto : {report['gc_auto'] if report['gc_auto'] is not None else 'absent (defaut git)'}",
        f"Alternates : {report['alternates'] if report['alternates'] else 'aucun'}",
        f"Pack le plus recent : {report['newest_pack']}",
        f"Branche sur les checkouts (insteadOf) : {report['wired_instead_of']}",
    ]
    for item in report["wiring_evidence"]:
        lines.append(f"    {item}")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    global GIT_TIMEOUT_S
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--path", default=".", help="clone local a mesurer (mode clone)")
    parser.add_argument("--mirror", default=None, help="miroir bare a mesurer (mode miroir)")
    parser.add_argument("--gitconfig", default=None, help="fichier gitconfig a inspecter (mode miroir)")
    parser.add_argument("--big-blob-mib", type=float, default=BIG_BLOB_DEFAULT_MIB)
    parser.add_argument("--git-timeout-s", type=int, default=None,
                        help="delai maximal d'un appel git, en secondes "
                             "(defaut : variable %s ou %d)"
                             % (GIT_TIMEOUT_ENV, GIT_TIMEOUT_S_DEFAULT))
    parser.add_argument("--json", action="store_true", help="sortie JSON")
    args = parser.parse_args(argv)

    if args.git_timeout_s is not None:
        if args.git_timeout_s <= 0:
            print("ERREUR : --git-timeout-s doit etre strictement positif", file=sys.stderr)
            return 1
        GIT_TIMEOUT_S = args.git_timeout_s

    try:
        if args.mirror:
            report = measure_mirror(Path(args.mirror), Path(args.gitconfig) if args.gitconfig else None)
            rendered = render_mirror(report)
        else:
            report = measure_clone(Path(args.path).resolve(), args.big_blob_mib)
            rendered = render_clone(report)
    except (RuntimeError, OSError) as exc:
        print(f"ERREUR : {exc}", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        print(rendered)
    return 0


if __name__ == "__main__":
    sys.exit(main())
