#!/usr/bin/env python3
"""Rattache les lignes CSV de traductions aux carnets deplaces (#30716).

Les CSV de `translations/**` rattachent chaque ligne a un **chemin complet de
carnet** (colonne `notebook`) et a un `cell_id`. La reorganisation des series
(#29556, #28764) deplace beaucoup de carnets ; les CSV ne suivent pas ces
deplacements de facon systematique, et les traductions deja faites
pointent alors vers des chemins disparus.

Deux modes, un seul principe : **sec par defaut**, et **tout ou rien**.

Mode 1 -- renommages (defaut)
    Detecte les renommages de carnets entre deux revisions
    (`git diff -M --name-status <base>...<head>`, statut `R`), reecrit la
    colonne `notebook` des lignes concernees dans `translations/**/*.csv`, et
    deplace le jumeau `_<lang>.ipynb` s'il existe encore.

Mode 2 -- `--repair-main`
    Rattache les orphelins **deja presents** : pour chaque chemin de carnet
    disparu, retrouve son nouveau chemin dans l'historique (`git log
    --diff-filter=R --name-status`), en suivant la chaine des renommages
    jusqu'a un chemin qui existe. Ce qui ne se laisse pas rattacher est
    **liste a part, avec sa cause** -- rien n'est devine.

Garde d'ecriture (issue #30716) : l'ecriture n'a lieu que si le round-trip
CSV est **byte-identique** sur chaque fichier concerne. Un fichier dont la
serialisation en place n'est pas reproductible est **refuse**, et le refus
porte sur l'ensemble : `--apply` n'ecrit alors **rien** du tout.

Usage :
    # mesure seule (rien n'est ecrit)
    python scripts/translation/remap_renamed_notebooks.py --base origin/main
    # application du remappage des renommages
    python scripts/translation/remap_renamed_notebooks.py --base origin/main --apply
    # etat des orphelins deja presents, avec leur cause
    python scripts/translation/remap_renamed_notebooks.py --repair-main
    # rapport JSON
    python scripts/translation/remap_renamed_notebooks.py --repair-main --json

Codes de retour : 0 = mesure faite, rien a ecrire (ou ecrit) ; 1 = refus
(round-trip non byte-identique, ecriture impossible, jumeau en conflit) ;
2 = usage invalide.
"""

from __future__ import annotations

import argparse
import csv
import io
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]

# Langues cibles du CSV de traductions : **source unique de verite**
# (`check_perimeter.TARGET_LANGS`, #10109). Le litteral des 7 langues est
# interdit hors de cette source -- garde `test_no_universe_literal_in_scripts`.
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_perimeter import TARGET_LANGS  # noqa: E402  -- single source of truth

# Un jumeau de traduction est le carnet source suivi de `_<lang>.ipynb`.
TWIN_RE = re.compile(r"^(?P<stem>.+)_(?P<lang>[a-z]{2})\.ipynb$")

MAX_RENAME_HOPS = 20


class RemapError(RuntimeError):
    """Refus nomme : l'ecriture est impossible sur l'ensemble."""


# ---------------------------------------------------------------- utilitaires


def serialize(rows: list[list[str]]) -> str:
    """Serialise des lignes CSV comme le fait `dedup_cells_csv.py`."""
    buffer = io.StringIO(newline="")
    csv.writer(buffer, lineterminator="\n").writerows(rows)
    return buffer.getvalue()


def parse_rows_from_string(text: str) -> list[list[str]]:
    return list(csv.reader(io.StringIO(text, newline="")))


def read_csv(path: Path) -> tuple[str, list[list[str]]]:
    with io.open(path, encoding="utf-8", newline="") as handle:
        raw = handle.read()
    return raw, parse_rows_from_string(raw)


def run_git(repo: Path, *args: str) -> str:
    result = subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if result.returncode != 0:
        raise RemapError(
            f"git {' '.join(args)} a echoue ({result.returncode}) : "
            f"{result.stderr.strip()[:400]}"
        )
    return result.stdout


def list_files(repo: Path, rev: str) -> set[str]:
    out = run_git(repo, "ls-tree", "-r", "--name-only", rev)
    return {line for line in out.splitlines() if line}


def csv_paths(repo: Path, rev: str, translations_dir: str) -> list[str]:
    out = run_git(repo, "ls-tree", "-r", "--name-only", rev, "--", translations_dir)
    return sorted(p for p in out.splitlines() if p.endswith(".csv"))


# ------------------------------------------------------------ mode 1 : renommages


def detect_renames(repo: Path, base: str, head: str) -> list[tuple[str, str]]:
    """Renommages de carnets entre `base` et `head` (statut `R` de git).

    Renvoie la liste (ancien, nouveau) des seuls `.ipynb`, dans l'ordre ou
    git les donne.
    """
    out = run_git(repo, "diff", "-M", "--name-status", f"{base}...{head}")
    renames: list[tuple[str, str]] = []
    for line in out.splitlines():
        if not line.strip():
            continue
        parts = line.split("\t")
        if parts[0].startswith("R") and len(parts) >= 3:
            old, new = parts[1], parts[2]
            if old.endswith(".ipynb") and new.endswith(".ipynb"):
                renames.append((old, new))
    return renames


def build_rename_map(renames: list[tuple[str, str]]) -> dict[str, str]:
    """Table ancien chemin -> nouveau chemin (source FR des CSV)."""
    mapping: dict[str, str] = {}
    for old, new in renames:
        mapping.setdefault(old, new)
    return mapping


def twin_moves(
    renames: list[tuple[str, str]], files_head: set[str]
) -> tuple[list[tuple[str, str]], list[str]]:
    """Jumeaux `_<lang>.ipynb` restant a deplacer, et conflits.

    Un jumeau restant en place est deplace vers le nom derive du nouveau
    chemin du source. Si la destination existe deja, c'est un conflit : rien
    n'est devine.
    """
    moves: list[tuple[str, str]] = []
    conflicts: list[str] = []
    for old, new in renames:
        for lang in TARGET_LANGS:
            old_twin = old[: -len(".ipynb")] + f"_{lang}.ipynb"
            if old_twin not in files_head:
                continue
            new_twin = new[: -len(".ipynb")] + f"_{lang}.ipynb"
            if new_twin in files_head:
                conflicts.append(
                    f"{old_twin} existe encore et sa cible {new_twin} existe deja"
                )
                continue
            moves.append((old_twin, new_twin))
    return moves, conflicts


def _cell_hash_at(row: list[str], src_index: int | None) -> str:
    """Valeur de `src_hash` d'une ligne, ou ``''`` si la colonne est absente."""
    if src_index is None or src_index >= len(row):
        return ""
    return row[src_index]


def _merge_same_version(
    kept: list[str], row: list[str], content_cols: list[int]
) -> None:
    """Comble les champs vides de `kept` avec ceux de `row` (même version)."""
    for ci in content_cols:
        if (
            ci < len(kept)
            and not kept[ci].strip()
            and ci < len(row)
            and row[ci].strip()
        ):
            kept[ci] = row[ci]


def _collision(
    key: tuple[str, str],
    kept_hash: str,
    inc_hash: str,
    current_hash: str | None,
    cause: str,
) -> dict:
    notebook, cell_id = key
    return {
        "notebook": notebook,
        "cell_id": cell_id,
        "kept_src_hash": kept_hash,
        "incoming_src_hash": inc_hash,
        "current_hash": current_hash,
        "cause": cause,
    }


def remap_rows(
    rows: list[list[str]],
    mapping: dict[str, str],
    current_hashes: dict[tuple[str, str], str] | None = None,
) -> tuple[list[list[str]], int, list[dict], int]:
    """Reecrit la colonne `notebook` des lignes dont le chemin a bouge.

    Renvoie ``(lignes, nb reecrites, collisions non resolues, nb lignes
    ecartees par dedoublonnage)``. Seule la colonne `notebook` est reecrite :
    les autres colonnes (textes, hashes) restent intactes.

    Dedoublonnage des cles (#30716, garde `check_duplicate_keys`) : une cle
    ``(notebook, cell_id)`` ne porte qu'une ligne. Quand le re-mappage d'une
    ligne la met en collision avec une ligne deja presente, la ligne gardee
    est decidee par le **hash**, pas par l'ordre de lecture dans le fichier :

    - la ligne gardée est celle dont `src_hash` égale le **hash courant** de la
      cellule (celui du carnet sur disque, fourni par `current_hashes`) ;
      l'autre est ecartée **sans fusion** (deux versions distinctes ne se
      melangent pas) ;
    - si les deux portent le même `src_hash`, c'est un vrai doublon : on garde
      une ligne et on comble les champs vides de la presente avec ceux de
      l'orpheline (fusion sûre, même version) ;
    - si aucune ne correspond au hash courant (ou que celui-ci est
      indisponible) et que les `src_hash` divergent, l'organe **n'en invente
      pas** : la collision est listée avec sa cause, à trancher par l'humain ;
      la première ligne lue est conservée pour ne pas créer de cle en double.
    """
    if not rows:
        return rows, 0, [], 0
    header = rows[0]
    try:
        nb_index = header.index("notebook")
    except ValueError as exc:
        raise RemapError("colonne `notebook` absente du CSV") from exc
    cid_index = header.index("cell_id") if "cell_id" in header else None
    src_index = header.index("src_hash") if "src_hash" in header else None
    # Colonnes de contenu fusionnables : toutes sauf les cles notebook/cell_id.
    content_cols = [
        i for i, h in enumerate(header) if h not in ("notebook", "cell_id")
    ]
    out: list[list[str]] = [header]
    key_to_idx: dict[tuple[str, str], int] = {}
    collisions: list[dict] = []
    changed = 0
    dropped = 0
    for row in rows[1:]:
        if len(row) <= nb_index:
            out.append(row)
            continue
        new_path = mapping.get(row[nb_index])
        if new_path is None:
            final_nb = row[nb_index]
            row = list(row)
        else:
            final_nb = new_path
            row = list(row)
            row[nb_index] = new_path
            changed += 1
        if cid_index is not None and len(row) > cid_index:
            key = (final_nb, row[cid_index])
            if key in key_to_idx:
                dropped += 1
                kept = out[key_to_idx[key]]
                kept_hash = _cell_hash_at(kept, src_index)
                inc_hash = _cell_hash_at(row, src_index)
                current_hash = (
                    current_hashes.get(key)
                    if current_hashes is not None
                    else None
                )
                if current_hash is None:
                    # Hash courant indisponible : la fusion n'est sûre qu'a
                    # src_hash egal, sinon la collision est listee, pas devinee.
                    if kept_hash == inc_hash:
                        _merge_same_version(kept, row, content_cols)
                    else:
                        collisions.append(
                            _collision(
                                key,
                                kept_hash,
                                inc_hash,
                                None,
                                "hash courant indisponible et src_hash "
                                "divergents (ou colonne src_hash absente)",
                            )
                        )
                    continue
                kept_current = kept_hash == current_hash
                inc_current = inc_hash == current_hash
                if inc_current and not kept_current:
                    # L'orpheline est la version courante : elle remplace la
                    # ligne presente (stale). Pas de fusion (versions distinctes).
                    out[key_to_idx[key]] = row
                    continue
                if kept_current:
                    if inc_current:
                        # Même version courante des deux cotes : vrai doublon.
                        _merge_same_version(kept, row, content_cols)
                    # Sinon la presente est courante : on la garde et on
                    # ecarte l'orpheline (stale), sans fusion.
                    continue
                # Ni la presente ni l'orpheline ne correspond au hash courant.
                if kept_hash == inc_hash:
                    _merge_same_version(kept, row, content_cols)
                else:
                    collisions.append(
                        _collision(
                            key,
                            kept_hash,
                            inc_hash,
                            current_hash,
                            "aucune ligne ne correspond au hash courant de la "
                            "cellule (cellule editee depuis les deux "
                            "extractions ?)",
                        )
                    )
                continue
            key_to_idx[key] = len(out)
        out.append(row)
    return out, changed, collisions, dropped


# ------------------------------------------------------- mode 2 : orphelins


def rename_history_map(repo: Path, head: str, limit: int = 5000) -> dict[str, str]:
    """Table ancien chemin -> nouveau chemin, tiree de l'historique.

    Les renommages sont lus du plus recent au plus ancien ; la premiere
    entree trouvee pour un chemin gagne.
    """
    out = run_git(
        repo,
        "log",
        "--diff-filter=R",
        "--name-status",
        "--format=%x1e%H",
        f"-n{limit}",
        head,
    )
    mapping: dict[str, str] = {}
    for block in out.split("\x1e"):
        for line in block.splitlines():
            parts = line.split("\t")
            if parts[0].startswith("R") and len(parts) >= 3:
                old, new = parts[1], parts[2]
                if old.endswith(".ipynb") and new.endswith(".ipynb"):
                    mapping.setdefault(old, new)
    return mapping


def resolve_orphan(
    old_path: str,
    history: dict[str, str],
    files_head: set[str],
) -> tuple[str | None, str]:
    """Retrouve le chemin actuel d'un carnet disparu.

    Renvoie (nouveau chemin ou None, cause du non-rattachement).
    """
    current = old_path
    seen = {current}
    for _ in range(MAX_RENAME_HOPS):
        nxt = history.get(current)
        if nxt is None:
            return None, (
                "aucun renommage de ce chemin dans l'historique "
                "(fusion ou decoupe de carnet ?)"
            )
        if nxt in seen:
            return None, "chaine de renommages circulaire"
        seen.add(nxt)
        current = nxt
        if current in files_head:
            return current, ""
    return None, "chaine de renommages trop longue (garde de securite)"


# ------------------------------------------------- preuve par identifiant de cellule


def collect_orphan_cell_ids(
    repo: Path, head: str, translations_dir: str, files_head: set[str]
) -> dict[str, set[str]]:
    """Identifiants de cellule des lignes CSV dont le carnet a disparu.

    Le `cell_id` est l'identifiant stable de cellule nbformat : il survit a
    un deplacement de carnet. C'est une **preuve**, pas une ressemblance.
    """
    orphans: dict[str, set[str]] = {}
    for rel in csv_paths(repo, head, translations_dir):
        raw, rows = read_csv(repo / rel)
        if not rows:
            continue
        try:
            nb_index = rows[0].index("notebook")
            cid_index = rows[0].index("cell_id")
        except ValueError:
            continue
        for row in rows[1:]:
            if len(row) <= max(nb_index, cid_index):
                continue
            nb = row[nb_index].strip()
            cid = row[cid_index].strip()
            if nb and cid and nb not in files_head:
                orphans.setdefault(nb, set()).add(cid)
    return orphans


def notebook_cell_ids(repo: Path, rel: str) -> set[str]:
    """Identifiants de cellule d'un carnet (lecture du carnet sur disque)."""
    path = repo / rel
    try:
        with io.open(path, encoding="utf-8") as handle:
            notebook = json.load(handle)
    except (OSError, ValueError):
        return set()
    ids: set[str] = set()
    for cell in notebook.get("cells", []) or []:
        cid = cell.get("id")
        if isinstance(cid, str) and cid:
            ids.add(cid)
    return ids


def current_cell_hashes(
    repo: Path, rel_paths: set[str]
) -> dict[tuple[str, str], str]:
    """Hash courant (carnet sur disque) de chaque cellule des carnets donnes.

    Cles `(chemin carnet, cell_id)` -> `src_hash`. Reutilise `extract_notebook`
    pour que le hash soit **identique** a celui du pipeline de synchro. Un
    carnet absent de disque ou illisible ne produit pas d'entree : l'appelant
    traite alors la collision comme « hash courant indisponible ».
    """
    from extract_cells_to_csv import PIVOT_LANG, extract_notebook

    hashes: dict[tuple[str, str], str] = {}
    for rel in sorted(rel_paths):
        path = repo / rel
        if not path.is_file():
            continue
        for row in extract_notebook(path, repo, PIVOT_LANG):
            hashes[(row["notebook"], row["cell_id"])] = row["src_hash"]
    return hashes


def attach_by_cell_ids(
    repo: Path,
    head: str,
    orphan_ids: dict[str, set[str]],
    files_head: set[str],
) -> tuple[dict[str, tuple[str, int]], dict[str, str]]:
    """Rattache un orphelin par la preuve de ses identifiants de cellule.

    Un orphelin est rattache a l'unique carnet courant qui porte ses
    identifiants de cellule. Si deux carnets se partagent ces identifiants,
    le carnet a ete **decoupe** : rien n'est tranche, l'orphelin est liste
    avec sa cause.
    """
    attached: dict[str, tuple[str, int]] = {}
    reasons: dict[str, str] = {}
    all_ids = sorted({cid for ids in orphan_ids.values() for cid in ids})
    if not all_ids:
        return attached, reasons

    # Un seul passage de grep sur l'arbre : les fichiers qui portent au moins
    # un des identifiants. Le tri des candidats par nombre d'identifiants
    # communs est fait ensuite, fichier par fichier.
    handle, patterns_name = tempfile.mkstemp(prefix="remap-cell-ids-", suffix=".txt")
    try:
        with io.open(handle, "w", encoding="utf-8", newline="") as pattern_file:
            pattern_file.write("\n".join(all_ids) + "\n")
        out = run_git(
            repo, "grep", "-l", "-F", "-f", patterns_name, head, "--", "*.ipynb"
        )
    finally:
        try:
            os.unlink(patterns_name)
        except OSError:
            pass

    candidates = sorted(
        {line.split(":", 1)[1] for line in out.splitlines() if ":" in line}
    )
    cache: dict[str, set[str]] = {}
    for rel in candidates:
        if rel in files_head:
            cache[rel] = notebook_cell_ids(repo, rel)

    for orphan, ids in orphan_ids.items():
        exact = [
            (rel, len(ids))
            for rel, cell_ids in cache.items()
            if ids and ids.issubset(cell_ids)
        ]
        if len(exact) == 1:
            attached[orphan] = exact[0]
            continue
        if len(exact) > 1:
            reasons[orphan] = (
                "plusieurs carnets courants portent tous les identifiants de "
                "cellule de ces lignes (rattachement ambigu)"
            )
            continue
        partial = [rel for rel, cell_ids in cache.items() if ids & cell_ids]
        if partial:
            reasons[orphan] = (
                "les identifiants de cellule se repartissent sur plusieurs "
                "carnets ou ne sont portés que partiellement (decoupe de "
                "carnet) -- " + ", ".join(partial)
            )
        else:
            reasons[orphan] = (
                "aucun carnet courant ne porte les identifiants de cellule "
                "de ces lignes (cellules editees ou carnet supprime)"
            )
    return attached, reasons


# ------------------------------------------------------------------ ecriture


def plan_file_update(
    raw: str,
    rows: list[list[str]],
    mapping: dict[str, str],
    current_hashes: dict[tuple[str, str], str] | None = None,
) -> tuple[list[list[str]], int, list[dict], int] | None:
    """Prepare la reecriture d'un CSV, ou None si rien n'y change."""
    if serialize(rows) != raw:
        raise RemapError(
            "round-trip csv non byte-identique sur ce fichier : refus "
            "(le writer ne reproduit pas la serialisation en place)"
        )
    remapped, changed, collisions, dropped = remap_rows(
        rows, mapping, current_hashes
    )
    if changed == 0:
        return None
    rewritten = serialize(remapped)
    if parse_rows_from_string(rewritten) != remapped:
        raise RemapError("relecture de la sortie diverge : refus")
    return remapped, changed, collisions, dropped


def write_all(updates: list[tuple[Path, str]]) -> None:
    """Ecrit tous les fichiers, ou restaure ceux deja ecrits.

    `updates` est une liste de (chemin, contenu). Si une ecriture echoue en
    cours de route, les fichiers deja ecrits sont restaures a leur contenu
    d'origine : l'operation reste « tout ou rien ».
    """
    originals: list[tuple[Path, bytes]] = []
    try:
        for path, content in updates:
            originals.append((path, path.read_bytes()))
            with io.open(path, "w", encoding="utf-8", newline="") as handle:
                handle.write(content)
    except OSError:
        for path, data in originals:
            with io.open(path, "wb") as handle:
                handle.write(data)
        raise


def move_twin(repo: Path, old: str, new: str) -> None:
    run_git(repo, "mv", "--", old, new)


# --------------------------------------------------------------------- main


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Rattache les lignes CSV de traductions aux carnets deplaces."
    )
    parser.add_argument(
        "--repo", type=Path, default=REPO_ROOT, help="racine du depot"
    )
    parser.add_argument(
        "--base", default="origin/main", help="revision de base du diff des renommages"
    )
    parser.add_argument(
        "--head", default="HEAD", help="revision tete du diff des renommages"
    )
    parser.add_argument(
        "--repair-main",
        action="store_true",
        help="rattache les orphelins deja presents au lieu de traiter les renommages",
    )
    parser.add_argument(
        "--apply", action="store_true", help="ecrit les CSV (defaut : sec)"
    )
    parser.add_argument(
        "--translations-dir", default="translations", help="racine des CSV"
    )
    parser.add_argument("--json", action="store_true", help="rapport JSON sur stdout")
    parser.add_argument(
        "--report", type=Path, default=None, help="ecrit le rapport JSON dans ce fichier"
    )
    return parser


def plan_csv_updates(
    repo: Path, head: str, translations_dir: str, mapping: dict[str, str]
) -> tuple[dict[str, int], list[tuple[Path, str]], list[dict], int]:
    """Prepare la reecriture des CSV concernes par une table de renommage."""
    # Hash courant de chaque cellule, pour trancher les collisions de cle par
    # la version reelle (carnet sur disque) et non par l'ordre de lecture.
    nb_paths: set[str] = set()
    for rel in csv_paths(repo, head, translations_dir):
        _raw, rows = read_csv(repo / rel)
        if not rows:
            continue
        try:
            nb_index = rows[0].index("notebook")
        except ValueError:
            continue
        for row in rows[1:]:
            if len(row) > nb_index:
                nb_paths.add(mapping.get(row[nb_index], row[nb_index]))
    current_hashes = current_cell_hashes(repo, nb_paths)

    per_csv: dict[str, int] = {}
    updates: list[tuple[Path, str]] = []
    collisions: list[dict] = []
    dropped = 0
    for rel in csv_paths(repo, head, translations_dir):
        path = repo / rel
        raw, rows = read_csv(path)
        planned = plan_file_update(raw, rows, mapping, current_hashes)
        if planned is None:
            continue
        remapped, changed, file_collisions, file_dropped = planned
        per_csv[rel] = changed
        updates.append((path, serialize(remapped)))
        collisions.extend(file_collisions)
        dropped += file_dropped
    return per_csv, updates, collisions, dropped


def run_repair(repo: Path, head: str, translations_dir: str) -> dict:
    """Mesure (et prepare) le rattachement des orphelins presents."""
    files_head = list_files(repo, head)
    history = rename_history_map(repo, head)
    orphans: dict[str, int] = {}
    for rel in csv_paths(repo, head, translations_dir):
        raw, rows = read_csv(repo / rel)
        for row in rows[1:]:
            if not row:
                continue
            nb = row[0].strip()
            if nb and nb not in files_head:
                orphans[nb] = orphans.get(nb, 0) + 1

    attached: dict[str, str] = {}
    sources: dict[str, str] = {}
    unattached: list[dict] = []
    reasons: dict[str, str] = {}

    # La preuve stable par identifiants de cellule prime sur la similarite
    # heuristique de l'historique Git : une decoupe peut sembler un renommage.
    cell_ids = collect_orphan_cell_ids(repo, head, translations_dir, files_head)
    if cell_ids:
        by_cells, cell_reasons = attach_by_cell_ids(
            repo, head, cell_ids, files_head
        )
        for nb, (rel, overlap) in by_cells.items():
            attached[nb] = rel
            sources[nb] = f"identifiants-de-cellule ({overlap} ids communs)"
        for nb, cause in cell_reasons.items():
            reasons[nb] = cause

    # L'historique reste un repli pour les anciennes lignes sans cell_id
    # exploitable. Une ambiguite de decoupe ne peut jamais etre contournee.
    for nb in sorted(orphans):
        if nb in attached or nb in reasons:
            continue
        new_path, cause = resolve_orphan(nb, history, files_head)
        if new_path:
            attached[nb] = new_path
            sources[nb] = "renommage-historique"
        else:
            reasons[nb] = cause

    for nb, count in sorted(orphans.items()):
        if nb not in attached:
            unattached.append(
                {
                    "notebook": nb,
                    "rows": count,
                    "cause": reasons.get(nb, "cause inconnue"),
                }
            )

    total_rows = sum(orphans.values())
    attached_rows = sum(
        count for nb, count in orphans.items() if nb in attached
    )
    moves, conflicts = twin_moves(
        [(nb, new) for nb, new in attached.items()], files_head
    )
    per_csv, updates, collisions, dropped = plan_csv_updates(
        repo, head, translations_dir, attached
    )
    return {
        "mode": "repair-main",
        "head": head,
        "orphan_notebooks": len(orphans),
        "orphan_rows": total_rows,
        "attached_notebooks": len(attached),
        "attached_rows": attached_rows,
        "unattached": unattached,
        "remaining_rows": total_rows - attached_rows,
        "sources": sources,
        "rows_rewritten": sum(per_csv.values()),
        "per_csv": per_csv,
        "dedup_dropped": dropped,
        "collisions": collisions,
        "twin_moves": [{"old": old, "new": new} for old, new in moves],
        "twin_conflicts": conflicts,
        "_updates": updates,
    }


def run_remap(
    repo: Path,
    base: str,
    head: str,
    translations_dir: str,
) -> dict:
    """Prepare le remappage des renommages detectes entre base et head."""
    files_head = list_files(repo, head)
    renames = detect_renames(repo, base, head)
    mapping = build_rename_map(renames)
    moves, conflicts = twin_moves(renames, files_head)
    per_csv, updates, collisions, dropped = plan_csv_updates(
        repo, head, translations_dir, mapping
    )
    return {
        "mode": "remap-renames",
        "base": base,
        "head": head,
        "renames": [{"old": old, "new": new} for old, new in renames],
        "twin_moves": [{"old": old, "new": new} for old, new in moves],
        "twin_conflicts": conflicts,
        "rows_rewritten": sum(per_csv.values()),
        "per_csv": per_csv,
        "dedup_dropped": dropped,
        "collisions": collisions,
        "_updates": updates,
    }


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    repo: Path = args.repo
    report: dict
    updates: list[tuple[Path, str]] = []

    try:
        if args.repair_main:
            report = run_repair(repo, args.head, args.translations_dir)
        else:
            report = run_remap(repo, args.base, args.head, args.translations_dir)
        updates = report.pop("_updates", [])
    except RemapError as exc:
        print(f"ERREUR: {exc}", file=sys.stderr)
        return 1

    conflicts = report.get("twin_conflicts") or []
    if conflicts:
        for conflict in conflicts:
            print(f"ERREUR: {conflict}", file=sys.stderr)
        print(
            "ERREUR: jumeaux en conflit : rien n'est ecrit (le deplacement "
            "serait devine)",
            file=sys.stderr,
        )
        return 1

    if args.apply:
        if updates:
            try:
                write_all(updates)
            except OSError as exc:
                print(f"ERREUR: ecriture impossible : {exc}", file=sys.stderr)
                return 1
        for move in report.get("twin_moves", []):
            try:
                move_twin(repo, move["old"], move["new"])
            except RemapError as exc:
                print(f"ERREUR: {exc}", file=sys.stderr)
                return 1

    printable = {k: v for k, v in report.items() if k != "mapping"}
    if args.json:
        payload = json.dumps(printable, ensure_ascii=False, indent=2)
        print(payload)
    else:
        print(f"mode: {report.get('mode')}")
        if report.get("mode") == "repair-main":
            print(
                f"orphelins: {report['orphan_notebooks']} carnets / "
                f"{report['orphan_rows']} lignes"
            )
            print(
                f"rattaches: {report['attached_notebooks']} carnets / "
                f"{report['attached_rows']} lignes -- "
                f"restant: {report['remaining_rows']} lignes"
            )
            by_source: dict[str, int] = {}
            for source in report.get("sources", {}).values():
                key = source.split(" (")[0]
                by_source[key] = by_source.get(key, 0) + 1
            for source, count in sorted(by_source.items()):
                print(f"  {count:4d} carnets rattaches par {source}")
            for item in report["unattached"]:
                print(
                    f"  NON RATTACHE {item['notebook']} "
                    f"({item['rows']} lignes) : {item['cause']}"
                )
        else:
            print(
                f"renommages detectes: {len(report['renames'])} -- "
                f"lignes reecrites: {report['rows_rewritten']}"
            )
            for rel, count in report["per_csv"].items():
                print(f"  {count:6d}  {rel}")
        if report.get("dedup_dropped"):
            print(
                f"lignes ecartees par dedoublonnage de cle : "
                f"{report['dedup_dropped']}"
            )
        collisions = report.get("collisions") or []
        if collisions:
            print(
                f"collisions de cle non resolues (a trancher a la main) : "
                f"{len(collisions)}"
            )
            for item in collisions:
                print(
                    f"  {item['notebook']} :: {item['cell_id']} : "
                    f"{item['cause']} "
                    f"(presente {item['kept_src_hash']}, "
                    f"re-mappee {item['incoming_src_hash']}, "
                    f"courant {item['current_hash'] or '?'})"
                )
        for move in report.get("twin_moves", []):
            print(f"  jumeau a deplacer: {move['old']} -> {move['new']}")
        written = args.apply and bool(
            updates or report.get("twin_moves")
        )
        print(f"ecrit: {'oui' if written else 'non (sec)'}")

    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        with io.open(args.report, "w", encoding="utf-8", newline="") as handle:
            handle.write(json.dumps(printable, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
