#!/usr/bin/env python3
"""Decision pure du re-mappage des lignes CSV de traductions (#30716).

Module extrait de `remap_renamed_notebooks.py` : la decision du re-mappage
(`remap_rows`) et ses auxiliaires prives, **sans aucune entree/sortie**
(ni git, ni fichier, ni reseau). Le script orchestrateur l'importe et la
compose avec la detection des deplacements et l'ecriture des CSV.

La decision tranche, pour chaque cle `(notebook, cell_id)` en collision,
quelle ligne garder **par le hash** (jamais par l'ordre de lecture dans le
fichier) : c'est le point sur lequel les tests cibles portent.
"""

from __future__ import annotations


class RemapError(RuntimeError):
    """Refus nomme : l'ecriture est impossible sur l'ensemble."""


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
