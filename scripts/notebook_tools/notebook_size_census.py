"""Measure notebook source size at a Git ref without checking out the tree."""
from __future__ import annotations

import argparse
import json
import math
import re
import subprocess
import sys
from pathlib import PurePosixPath
from typing import Any

DEFAULT_ROOT = "MyIA.AI.Notebooks/"
#: Vendored third-party trees that live under the notebooks root: they are
#: course material, not notebooks authored by this repository.
VENDORED_TREES = (
    "MyIA.AI.Notebooks/QuantConnect/partner-course-quant-trading/",
)
#: The default perimeter is the notebooks root alone. Paths outside it are
#: opt-in, one by one, through --include-path.
DEFAULT_EXTRA_PATHS: tuple[str, ...] = ()
EXCLUSION_RULES = (
    "Notebook twins ending -CSharp, -Rust, or _en",
    "QuantConnect/{projects,research,ML-Training-Pipeline,kelly_lean}",
    "QuantConnect/partner-course-quant-trading (vendored course tree)",
    "Template directories and canonical Template/Notebook-Template/Workbook-Template names, bare or series-prefixed (Series-NN-), with optional Python/CSharp/Rust suffixes, gateway, _probes, archives, and _output.ipynb",
    "All other repository paths are excluded unless listed by --include-path.",
    "Behemoth, large, and small criteria are independent and may overlap.",
    "A notebook belongs to at most one primary class, by priority behemoth > large > small.",
    "Small means source load <= median / small ratio OR cells <= small cells; --small-cells -1 disables the cell criterion.",
)


def included(path: str, root: str, extra_paths: tuple[str, ...]) -> bool:
    normalized = path.replace("\\", "/")
    if any(normalized.startswith(tree) for tree in VENDORED_TREES):
        return False
    if normalized.startswith(root):
        parts = PurePosixPath(normalized).parts
        lowered = tuple(part.lower() for part in parts)
        if any(part in {"template", "gateway", "_probes", "_archive", "archives"} for part in lowered):
            return False
        if normalized.endswith("_output.ipynb"):
            return False
        stem = PurePosixPath(normalized).stem
        # Canon #31806 : les gabarits portes par une serie portent son nom
        # (`SemanticKernel-90-Notebook-Template-Python`). Le prefixe optionnel
        # est borne a `Serie-NN[a]?-` : un titre de cours finissant par le mot
        # Template (ex. `How-To-Use-A-Template`, test L92) reste INCLUS.
        if re.fullmatch(r"(?:[A-Za-z][A-Za-z0-9]*-\d{1,3}[a-z]?-)?"
                        r"(?:Template|Notebook-Template|Workbook-Template)"
                        r"(?:-(?:Python|CSharp|Rust))?",
                        stem, flags=re.IGNORECASE):
            return False
        if (len(parts) > 2 and tuple(part.lower() for part in parts[:2])
                == ("myia.ai.notebooks", "quantconnect") and any(
                    part.lower() in {"projects", "research", "ml-training-pipeline", "kelly_lean"}
                    for part in parts[2:]
                )):
            return False
        if stem.endswith(("-CSharp", "-Rust", "_en")):
            return False
        return True
    return any(normalized.startswith(prefix) if prefix.endswith("/") else normalized == prefix
               for prefix in extra_paths)


def git_bytes(args: list[str], *, input_bytes: bytes | None = None,
              cwd: str | None = None) -> bytes:
    result = subprocess.run(["git", "-c", "core.quotePath=false", *args], input=input_bytes, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, check=False, cwd=cwd)
    if result.returncode:
        raise RuntimeError(result.stderr.decode("utf-8", "replace").strip())
    return result.stdout


def source(cell: dict[str, Any]) -> str:
    value = cell.get("source", "")
    return "".join(value) if isinstance(value, list) else str(value)


def read_notebooks(ref: str, root: str, repository: str = ".",
                   extra_paths: tuple[str, ...] = DEFAULT_EXTRA_PATHS) -> list[dict[str, Any]]:
    tree = git_bytes(["ls-tree", "-r", "-z", ref], cwd=repository).split(b"\0")
    blobs: list[tuple[str, str]] = []
    for record in tree:
        if not record:
            continue
        metadata, raw_path = record.split(b"\t", 1)
        mode, kind, oid = metadata.decode("ascii").split()
        path = raw_path.decode("utf-8", "surrogateescape")
        if kind == "blob" and path.endswith(".ipynb") and included(path, root, extra_paths):
            blobs.append((oid, path))

    if not blobs:
        return []
    payload = b"".join(oid.encode("ascii") + b"\n" for oid, _ in blobs)
    stream = subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=repository)
    output, errors = stream.communicate(payload)
    if stream.returncode:
        raise RuntimeError(errors.decode("utf-8", "replace").strip())

    rows: list[dict[str, Any]] = []
    cursor = 0
    for oid, path in blobs:
        end_header = output.find(b"\n", cursor)
        if end_header < 0:
            raise RuntimeError(f"Incomplete cat-file header for {oid}")
        header = output[cursor:end_header].split()
        if len(header) != 3 or header[1] != b"blob":
            raise RuntimeError(f"Unexpected cat-file response for {oid}")
        size = int(header[2])
        start = end_header + 1
        end = start + size
        if end >= len(output) or output[end:end + 1] != b"\n":
            raise RuntimeError(f"Incomplete cat-file blob for {path}")
        cursor = end + 1
        try:
            notebook = json.loads(output[start:end])
        except (json.JSONDecodeError, UnicodeDecodeError) as exc:
            raise RuntimeError(f"Invalid notebook JSON at {path}: {exc}") from exc
        cells = notebook.get("cells", [])
        markdown = [source(cell) for cell in cells if cell.get("cell_type") == "markdown"]
        code = [source(cell) for cell in cells if cell.get("cell_type") == "code"]
        md_words = sum(len(re.findall(r"\w+", text, flags=re.UNICODE)) for text in markdown)
        code_lines = sum(sum(bool(line.strip()) for line in text.splitlines()) for text in code)
        h2 = sum(len(re.findall(r"(?m)^## ", text)) for text in markdown)
        rows.append({
            "path": path,
            "cells": len(cells),
            "markdown_cells": len(markdown),
            "code_cells": len(code),
            "markdown_words": md_words,
            "code_lines": code_lines,
            "h2_titles": h2,
            "source_load": md_words + 8 * code_lines,
            "blob_bytes": size,
        })
    return rows


def percentile(values: list[int], fraction: float) -> int:
    """Return the nearest-rank percentile used by the census."""
    ordered = sorted(values)
    return ordered[max(0, math.ceil(fraction * len(ordered)) - 1)]


def is_behemoth(row: dict[str, Any], median: int, giant_ratio: float,
                giant_cells: int) -> bool:
    return row["source_load"] >= giant_ratio * median or row["cells"] >= giant_cells


def is_large(row: dict[str, Any], p95: int, large_cells: int) -> bool:
    return row["source_load"] >= p95 or row["cells"] >= large_cells


def is_small(row: dict[str, Any], median: int, small_ratio: float,
              small_cells: int) -> bool:
    """Small means low source load or few cells.

    A negative cell threshold disables that branch and preserves historical
    charge-only behavior; zero remains an inclusive cell-count threshold.
    """
    return (is_small_by_load(row, median, small_ratio)
            or is_small_by_cells(row, small_cells))


def is_small_by_load(row: dict[str, Any], median: int, small_ratio: float) -> bool:
    return row["source_load"] <= median / small_ratio


def is_small_by_cells(row: dict[str, Any], small_cells: int) -> bool:
    return small_cells >= 0 and row["cells"] <= small_cells


# ---------------------------------------------------------------------------
# La CROISSANCE : ce que la semaine ajoute a l'historique (#33009)
# ---------------------------------------------------------------------------
#
# Le census decrit la TAILLE DES SOURCES a une ref. Il ne dit pas ce que
# l'historique GROSSIT : c'est la mesure demandee par #33009, parce que
# l'historique heberge (5,41 Go au 19/12) est le seul ecart entre le depot
# tel qu'il est distribue et le depot tel qu'il est archive.
#
# Ce que la mesure compte : les octets de BLOBS AJOUTES entre deux refs.
# `git rev-list --objects since..head` approche les objets que la
# fenetre apporte (ceux qui ne sont pas atteignables depuis `since`), et
# `git cat-file --batch-check` en donne la taille decompressee. Un meme chemin peut
# apparaitre plusieurs fois : chaque version ajoute ses octets a
# l'historique, et c'est precisement ce qu'on veut nommer -- la
# re-execution d'un carnet a sorties lourdes se voit ici.
#
# La TAILLE HEBERGEE (le champ `size` de l'API GitHub) n'est PAS lue ici :
# elle se mesure chez GitHub, pas dans le depot. Le code Python n'ouvre aucun
# acces reseau : sur un clone partiel (`--filter=blob:none`), c'est GIT qui va
# chercher un blob absent, par un fetch paresseux -- UN PAR OBJET. C'est ce
# cout que `preload_missing_objects` (facultatif) borne en une seule requete.


def _blob_sizes(oids: list[str], repository: str = ".") -> dict[str, int]:
    """Taille de chaque objet demande, dans l'ordre des demandes.

    `git cat-file --batch-check` repond une ligne par objet demande :
    `<oid> SP <type> <size>`. Un objet absent repond `<oid> missing` et
    n'est pas compte.
    """
    if not oids:
        return {}
    payload = b"".join(oid.encode("ascii") + b"\n" for oid in oids)
    listing = git_bytes(["cat-file", "--batch-check"], input_bytes=payload,
                         cwd=repository).decode("utf-8", "replace").splitlines()
    sizes: dict[str, int] = {}
    for index, line in enumerate(listing):
        parts = line.split()
        if len(parts) < 3 or index >= len(oids):
            continue
        if parts[1] != "blob":
            continue
        try:
            sizes[oids[index]] = int(parts[2])
        except ValueError:
            continue
    return sizes


def _parse_rev_list_objects(raw: str) -> list[tuple[str, str]]:
    """Decoupe la sortie de `git rev-list --objects -z` en couples (oid, chemin).

    DEUX formats coexistent, et ils ne se distinguent pas par le SEPARATEUR
    d'enregistrement mais par la FORME de la ligne :

    * forme moderne (git 2.50.1 du poste de dev) : l'objet est suivi d'un
      enregistrement `path=<chemin>` -> `<oid>\\0path=<chemin>\\0` ;
    * forme des runners CI (git 2.43.0) : **l'option `-z` n'a aucun effet**
      sur la liste des objets. La sortie reste `<oid>` puis un ESPACE puis
      `<chemin>`, suivie d'un RETOUR LIGNE, un enregistrement par ligne.

    Mesure 2026-12-20, decisive : jouee sur le WSL de ce siege, dont le git
    est 2.43.0 -- la version exacte des runners CI. La sortie mesuree de
    `git rev-list --objects -z` y est identique a celle de la forme sans
    `-z` : `af1c3085...\\n71fc63c5...\\n0b0753c6... a.txt\\n...`. Un
    parseur qui coupait sur `\\0` lisait donc UN SEUL enregistrement, y
    prenait tout le texte avant le premier espace comme un oid -- un oid
    qui n'existe pas. `git cat-file --batch-check` y repondait `missing`,
    et la mesure rendait **0 blob et 0 chemin** : les trois tests de
    croissance de #33078 echouaient sur le runner (`assert 0 == (30 + 20)`)
    alors qu'ils passaient en local.

    Le parseur lit donc les DEUX formes, sans jamais deduire l'une de
    l'autre :

    * une ligne qui porte un ESPACE donne l'oid et le chemin dans le meme
      enregistrement (l'oid est hex, il ne contient jamais d'espace : le
      premier espace est donc le separateur) ;
    * un champ `path=...` delimite par NUL est le chemin de l'objet qui le
      precede -- dans la forme moderne, l'enregistrement de l'oid vient juste
      avant -- et il est pris VERBATIM jusqu'au NUL. Un chemin peut porter un
      saut de ligne (mesure 2026-12-21, git 2.50.1 :
      `path=notebooks/saut\\na\\nb.ipynb\\0`) : le decouper sur `\\n` tronquait
      le nom a `notebooks/saut` et fabriquait un faux oid par ligne restante
      (`a`, `b.ipynb`) ;
    * une ligne qui n'est ni l'un ni l'autre est un oid sans chemin (un
      commit, ou la racine de l'arbre).

    Le chemin reste verbatim : `core.quotePath=false` est passe a git pour
    qu'un accent ne soit pas echappe en octal, et le format NUL de la forme
    moderne garantit qu'aucun espace ni saut de ligne ne separe jamais deux
    champs. Dans la forme ancienne, c'est GIT lui-meme qui coupe le nom au
    premier saut de ligne (mesure 2026-12-21, git 2.43.0 : le chemin sort
    `notebooks/saut`, et rien apres) : le parseur rend ce que git ecrit, sans
    rien fabriquer a sa place.
    """
    entries: list[tuple[str, str]] = []
    for chunk in raw.split("\0"):
        if chunk.startswith("path="):
            # La forme moderne : le champ NUL ENTIER est le chemin, verbatim.
            # Ce test passe AVANT tout decoupage : un chemin peut contenir un
            # espace (`path=modele accentue.ipynb`) ou un saut de ligne. La
            # forme ancienne n'a pas de NUL : son bloc unique commence par un
            # oid, jamais par `path=`. Un chemin sans objet ne doit pas
            # exister ; on l'ignore alors plutot que de l'accrocher au mauvais
            # objet.
            if entries:
                oid, _ = entries[-1]
                entries[-1] = (oid, chunk[len("path="):])
            continue
        for line in chunk.split("\n"):
            # `rstrip("\r")` ne porte que sur les LIGNES de la forme ancienne
            # (une fin de ligne CRLF ne fait pas partie du chemin) ; un champ
            # NUL peut finir par un `\r` qui, lui, en fait partie.
            line = line.rstrip("\r")
            if not line:
                continue
            if " " in line:
                oid, _, path = line.partition(" ")
                entries.append((oid, path))
                continue
            entries.append((line, ""))
    return entries


def growth(since: str, head: str, repository: str = ".", top: int = 20,
           depth: int = 2) -> dict[str, Any]:
    """Les octets de blobs AJOUTES a l'historique entre `since` et `head`.

    Mesure des tailles decompressees : chaque objet de la fenetre est lu dans
    le magasin d'objets, et chaque chemin recoit la somme des octets de ses
    versions successives.

    `depth` regle le regroupement par racine : 2 donne
    `MyIA.AI.Notebooks/GenAI`, 1 donne `MyIA.AI.Notebooks`.
    """
    raw = git_bytes(["-c", "core.quotePath=false", "rev-list", "--objects", "-z",
                     f"{since}..{head}"],
                    cwd=repository).decode("utf-8", "replace")
    entries = _parse_rev_list_objects(raw)
    sizes = _blob_sizes([oid for oid, _ in entries], repository)

    per_path: dict[str, dict[str, int]] = {}
    total = 0
    blobs = 0
    for oid, path in entries:
        size = sizes.get(oid)
        if size is None:
            continue
        total += size
        blobs += 1
        key = path or "(racine)"
        entry = per_path.setdefault(key, {"bytes": 0, "objects": 0})
        entry["bytes"] += size
        entry["objects"] += 1

    def racine(path: str) -> str:
        """Regroupement par repertoires : le nom de fichier n'en fait pas partie.

        `depth=2` donne `MyIA.AI.Notebooks/GenAI` pour un carnet de
        `MyIA.AI.Notebooks/GenAI/00-.../notebook.ipynb`, et `scripts` pour
        `scripts/check_lane_claim.py`.
        """
        directories = path.split("/")[:-1]
        return "/".join(directories[:depth]) if directories else "(racine)"

    per_root: dict[str, int] = {}
    notebooks = 0
    for path, entry in per_path.items():
        per_root[racine(path)] = per_root.get(racine(path), 0) + entry["bytes"]
        if path.endswith(".ipynb"):
            notebooks += entry["bytes"]

    top_paths = [
        {"path": path, "bytes": entry["bytes"], "objects": entry["objects"]}
        for path, entry in sorted(per_path.items(), key=lambda kv: (-kv[1]["bytes"], kv[0]))[:top]
    ]
    return {
        "since": since,
        "head": head,
        "total_bytes": total,
        "blob_count": blobs,
        "path_count": len(per_path),
        "notebook_bytes": notebooks,
        "notebook_share": round(notebooks / total, 4) if total else 0.0,
        "top_paths": top_paths,
        "by_root": [
            {"path": path, "bytes": size}
            for path, size in sorted(per_root.items(), key=lambda kv: (-kv[1], kv[0]))
        ],
        "measure": (
            "Tailles DECOMPRESSEES des blobs AJOUTES entre les deux refs : "
            "`git rev-list --objects since..head` puis `git cat-file --batch-check`. "
            "La taille HEBERGEE (`size` de l'API GitHub) est relevee par le "
            "workflow, dans growth-hosted-size.json, le resume et l'artefact ; "
            "le code Python n'ouvre aucun acces reseau."
        ),
    }


def growth_line(report: dict[str, Any]) -> str:
    """La ligne courte du releve de croissance, pour un dashboard."""
    roots = report["by_root"][:3]
    detail = " · ".join(f"{r['path']} {r['bytes'] / (1024 * 1024):.1f} Mio" for r in roots)
    return (
        f"croissance {report['since']}..{report['head']} : "
        f"{report['total_bytes'] / (1024 * 1024):.1f} Mio de blobs "
        f"({report['blob_count']} objets, {report['path_count']} chemins) · "
        f"carnets {report['notebook_share'] * 100:.0f} % · {detail}"
    )


def growth_text(report: dict[str, Any], top: int = 10) -> str:
    """La ligne courte, le compte des chemins, puis les N plus gros chemins.

    Chaque chemin porte sa somme de tailles decompressees en Mio et son
    nombre de versions dans la fenetre. `--growth-from-json` rejoue la meme
    forme depuis le rapport mesure, sans relancer la mesure.
    """
    lines = [growth_line(report), f"Chemins distincts : {report['path_count']}"]
    for entry in report["top_paths"][:top]:
        lines.append(
            f"- {entry['path']} : {entry['bytes'] / (1024 * 1024):.2f} Mio "
            f"({entry['objects']} version{'s' if entry['objects'] != 1 else ''})"
        )
    return "\n".join(lines)


_OID = re.compile(r"[0-9a-f]{40}|[0-9a-f]{64}")


def _missing_oids(listing: str) -> list[str]:
    """Les oids que `git rev-list --missing=print` a signales absents (`?<oid>`).

    Seul un oid hexa de 40 (SHA-1) ou 64 (SHA-256) caracteres est garde : rien
    d'autre ne part vers `git fetch --stdin`, ou une ligne qui porterait un
    chemin y serait lue comme une refspec.
    """
    oids: list[str] = []
    for line in listing.splitlines():
        token = line[1:].strip() if line.startswith("?") else ""
        if token and _OID.fullmatch(token):
            oids.append(token)
    return oids


def preload_missing_objects(since: str, head: str, repository: str = ".",
                            remote: str = "origin") -> dict[str, Any]:
    """Charge en UNE requete les blobs de la fenetre absents d'un clone partiel.

    Sur un clone `--filter=blob:none` (celui que laisse `actions/checkout`
    avec `filter: blob:none`), la mesure demande chaque blob absent a la
    demande, par un fetch paresseux PAR blob : le listing `git rev-list
    --objects` sans `--missing=print` (mesure 2026-12-21 : 2 blobs absents
    -> 2 packs de plus, git 2.43.0 du runner comme git 2.50.1) et `git
    cat-file --batch-check` (un pack par blob, les deux gits). Les absents
    sont ici demandes en bloc, avec les options que git passe lui-meme a
    son fetch paresseux (promisor-remote.c) :

        git rev-list --objects --missing=print --filter=object:type=blob SINCE..HEAD \\
          | sed -n 's/^?//p' \\
          | git -c fetch.negotiationAlgorithm=noop fetch origin --no-tags \\
                --no-write-fetch-head --recurse-submodules=no \\
                --filter=blob:none --stdin

    * `--missing=print` signale un absent en `?<oid>`, sans le demander ;
    * `--filter=object:type=blob` borne la liste aux BLOBS -- les seuls
      objets qu'un clone `blob:none` n'a pas : jamais un oid de commit ou
      d'arbre ne part vers le fetch ;
    * des oids sans refspec de destination, `--no-write-fetch-head` et
      `--no-tags` : aucune ref n'est modifiee, aucun FETCH_HEAD n'est ecrit.

    Mesure 2026-12-21 (meme depot-labo, les deux gits) : 2 blobs absents
    font 2 packs sans prechargement, 1 pack avec ; les blobs absents HORS
    fenetre restent absents. Sans aucun absent -- fenetre vide, clone
    complet -- aucun fetch n'est lance. Renvoie
    `{"missing": <nombre>, "fetched": <un fetch a eu lieu>}`.
    """
    listing = git_bytes(["rev-list", "--objects", "--missing=print",
                         "--filter=object:type=blob", f"{since}..{head}"],
                        cwd=repository).decode("utf-8", "replace")
    oids = _missing_oids(listing)
    if not oids:
        return {"missing": 0, "fetched": False}
    git_bytes(["-c", "fetch.negotiationAlgorithm=noop", "fetch", remote,
               "--no-tags", "--no-write-fetch-head", "--recurse-submodules=no",
               "--filter=blob:none", "--stdin"],
              input_bytes=b"".join(oid.encode("ascii") + b"\n" for oid in oids),
              cwd=repository)
    return {"missing": len(oids), "fetched": True}


def census(ref: str, root: str, verdict_path: str | None,
           giant_ratio: float, giant_cells: int, large_percentile: float,
           large_cells: int, small_ratio: float, small_cells: int,
           repository: str = ".", extra_paths: tuple[str, ...] = DEFAULT_EXTRA_PATHS) -> dict[str, Any]:
    rows = read_notebooks(ref, root, repository, extra_paths)
    loads = [row["source_load"] for row in rows]
    median = int(statistics_median(loads)) if loads else 0
    p95 = percentile(loads, large_percentile) if loads else 0
    verdicts = load_verdicts(ref, verdict_path, repository) if verdict_path else {}
    for row in rows:
        row["classes"] = classify(row, median, p95, giant_ratio, giant_cells,
                                   large_cells, small_ratio, small_cells)
        row["verdict"] = verdicts.get(row["path"])
    summary = {}
    for label in ("behemoth", "large", "small"):
        matching = [row for row in rows if row["classes"][label]]
        summary[label] = {"count": len(matching), "without_verdict": sum(not row["verdict"] for row in matching)}

    # Une seule classe par carnet, par priorite behemoth > large > small :
    # c'est cette repartition que l'Epic compte, un carnet ne peut pas
    # etre a la fois un behemoth et un carnet trop petit.
    for row in rows:
        classes = row["classes"]
        if classes["behemoth"]:
            row["primary_class"] = "behemoth"
        elif classes["large"]:
            row["primary_class"] = "large"
        elif classes["small"]:
            row["primary_class"] = "small"
        else:
            row["primary_class"] = None
    primary = {}
    for label in ("behemoth", "large", "small"):
        matching = [row for row in rows if row["primary_class"] == label]
        primary[label] = {"count": len(matching), "without_verdict": sum(not row["verdict"] for row in matching)}
    by_cells = [row for row in rows if row["classes"]["small_by_cells"]]
    return {
        "ref": ref,
        "root": root,
        "extra_paths": list(extra_paths),
        "notebook_count": len(rows),
        "median_source_load": median,
        "p95_source_load": p95,
        "thresholds": {
            "behemoth_ratio": giant_ratio, "behemoth_cells": giant_cells,
            "large_percentile": large_percentile, "large_cells": large_cells,
            "small_ratio": small_ratio, "small_cells": small_cells,
        },
        "class_rule": "Independent threshold criteria; a notebook may belong to multiple classes.",
        "primary_class_rule": "For clients requiring one label: behemoth > large > small.",
        "exclusions": list(EXCLUSION_RULES),
        "verdict_file": verdict_path,
        "classes": summary,
        "classes_primary": primary,
        "small_by_cells": {
            "count": len(by_cells),
            "without_verdict": sum(not row["verdict"] for row in by_cells),
            "paths": [row["path"] for row in by_cells],
        },
        "small_by_load": {
            "count": sum(row["classes"]["small_by_load"] for row in rows),
            "without_verdict": sum(not row["verdict"] for row in rows
                                    if row["classes"]["small_by_load"]),
            "paths": [row["path"] for row in rows if row["classes"]["small_by_load"]],
        },
        "notebooks": rows,
    }


def statistics_median(values: list[int]) -> float:
    """Return the median; an even population averages its two central values.

    The caller truncates the result to an integer (see `census`), so an even
    population keeps the floor of that average. The truncation is a deliberate,
    documented rule: the thresholds are compared against integer loads, and a
    half-unit shift is immaterial next to the 3x / 1/3x ratios. The rule is
    stable for a given population: the same set of loads always yields the
    same median, whatever the parity of the set.
    """
    ordered = sorted(values)
    middle = len(ordered) // 2
    if len(ordered) % 2:
        return float(ordered[middle])
    return (ordered[middle - 1] + ordered[middle]) / 2


def classify(row: dict[str, Any], median: int, p95: int, giant_ratio: float,
             giant_cells: int, large_cells: int, small_ratio: float,
             small_cells: int) -> dict[str, bool]:
    """Return each independently met class criterion; classes can overlap."""
    small_by_load = is_small_by_load(row, median, small_ratio)
    small_by_cells = is_small_by_cells(row, small_cells)
    return {
        "behemoth": is_behemoth(row, median, giant_ratio, giant_cells),
        "large": is_large(row, p95, large_cells),
        "small": is_small(row, median, small_ratio, small_cells),
        "small_by_load": small_by_load,
        "small_by_cells": small_by_cells,
    }


def ref_has_path(ref: str, path: str, repository: str = ".") -> bool:
    """Return True when `path` is present in the tree of `ref`.

    The probe reads the tree instead of git's error wording: a missing path
    yields an empty listing whatever the wording of the git version in use.
    """
    listing = git_bytes(["ls-tree", "-r", ref, "--", path], cwd=repository)
    return bool(listing.strip())


def load_verdicts(ref: str, path: str | None, repository: str = ".") -> dict[str, str]:
    if not path:
        return {}
    if not ref_has_path(ref, path, repository):
        return {}
    raw = git_bytes(["show", f"{ref}:{path}"], cwd=repository).decode("utf-8")
    try:
        import yaml
    except ImportError as exc:
        raise RuntimeError("PyYAML is required to read notebook_size_verdicts.yaml") from exc
    data = yaml.safe_load(raw) or {}
    entries = data.get("verdicts", data) if isinstance(data, dict) else {}
    result: dict[str, str] = {}
    for notebook_path, value in entries.items():
        if not isinstance(value, dict):
            continue
        accepted = [f"{key}: {value[key]}" for key in ("garde", "decoupe", "fusion", "etoffe") if value.get(key)]
        if accepted:
            result[str(notebook_path)] = "; ".join(accepted)
    return result


def dashboard_line(report: dict[str, Any]) -> str:
    classes = report["classes_primary"]
    return (
        f"taille : béhémoths {classes['behemoth']['count']} "
        f"(sans verdict {classes['behemoth']['without_verdict']}) · "
        f"gros {classes['large']['count']} "
        f"(sans verdict {classes['large']['without_verdict']}) · "
        f"trop petits {classes['small']['count']} "
        f"(sans verdict {classes['small']['without_verdict']}) · "
        f"médiane {report['median_source_load']} · "
        f"p95 {report['p95_source_load']} · "
        f"carnets {report['notebook_count']}"
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", default="origin/main")
    parser.add_argument("--root", default=DEFAULT_ROOT)
    parser.add_argument("--repository", default=".", help="Git repository containing the ref")
    parser.add_argument("--include-path", action="append", default=None,
                        help="Extra repository-relative path (directory prefix or exact file), repeatable")
    parser.add_argument("--json", action="store_true", help="Print the full JSON report")
    parser.add_argument("--dashboard-line", action="store_true")
    parser.add_argument("--verdicts", default="scripts/notebook_tools/notebook_size_verdicts.yaml")
    parser.add_argument("--behemoth-ratio", type=float, default=3.0)
    parser.add_argument("--behemoth-cells", type=int, default=100)
    parser.add_argument("--large-percentile", type=float, default=0.95)
    parser.add_argument("--large-cells", type=int, default=75)
    parser.add_argument("--small-ratio", type=float, default=3.0)
    parser.add_argument("--small-cells", type=int, default=12)
    parser.add_argument("--growth-since", default=None,
                        help="Mesure de la CROISSANCE : octets de blobs ajoutes entre "
                             "cette ref et --ref. Active le mode croissance.")
    parser.add_argument("--growth-depth", type=int, default=2,
                        help="Profondeur de regroupement par racine dans le mode croissance")
    parser.add_argument("--preload-missing", action="store_true",
                        help="Mode croissance : demander en UNE requete les blobs de la "
                             "fenetre absents d'un clone partiel (`--filter=blob:none`), "
                             "avant la mesure ; sans ce drapeau, git les demande un par un")
    parser.add_argument("--preload-remote", default="origin", metavar="NOM",
                        help="Remote promisor du prechargement (defaut : origin)")
    parser.add_argument("--growth-from-json", default=None, metavar="FICHIER",
                        help="Rejouer le releve texte depuis un rapport JSON deja mesure "
                             "(la sortie de --json), sans relancer la mesure")
    args = parser.parse_args(argv)

    if args.growth_from_json is not None:
        try:
            with open(args.growth_from_json, encoding="utf-8") as handle:
                report = json.load(handle)
            text = growth_text(report)
        except (OSError, ValueError, KeyError, TypeError) as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 1
        print(text)
        return 0

    if args.growth_since is not None:
        try:
            preload = None
            if args.preload_missing:
                preload = preload_missing_objects(args.growth_since, args.ref,
                                                  args.repository, args.preload_remote)
            report = growth(args.growth_since, args.ref, args.repository,
                            depth=args.growth_depth)
        except (RuntimeError, OSError) as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 1
        if preload is not None:
            # La cle n'existe que quand le prechargement a ete demande : le
            # rapport par defaut reste byte a byte ce qu'il etait.
            report["preload"] = preload
            print("Prechargement : {} objet(s) absent(s) dans la fenetre, {}.".format(
                preload["missing"],
                "1 requete" if preload["fetched"] else "aucune requete"), file=sys.stderr)
        if args.dashboard_line:
            print(growth_line(report))
        if args.json:
            print(json.dumps(report, ensure_ascii=False, indent=2))
        if not args.dashboard_line and not args.json:
            print(growth_text(report))
        return 0

    if not 0 < args.large_percentile <= 1 or args.behemoth_ratio <= 0 or args.small_ratio <= 0:
        parser.error("ratio parameters and percentile must be positive; percentile must be <= 1")
    extra_paths = tuple(args.include_path) if args.include_path is not None else DEFAULT_EXTRA_PATHS
    try:
        report = census(args.ref, args.root, args.verdicts, args.behemoth_ratio,
                        args.behemoth_cells, args.large_percentile, args.large_cells,
                        args.small_ratio, args.small_cells, args.repository, extra_paths)
    except (RuntimeError, OSError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1
    if args.dashboard_line:
        print(dashboard_line(report))
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    if not args.dashboard_line and not args.json:
        print(dashboard_line(report))
        print(f"Carnets dans le périmètre : {report['notebook_count']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
