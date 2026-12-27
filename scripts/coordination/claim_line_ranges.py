#!/usr/bin/env python3
"""#32290 -- les plages de lignes des collisions du mode `--paths`.

Le mode `--paths` de `scripts/check_lane_claim.py` mesure la collision au
FICHIER : deux PRs qui touchent le meme chemin sont en collision, meme si
leurs patchs ne se recouvrent pas. Mesure du 2026-12-15 (sur
`check_kernel_drift.py`) : cinq PRs ouvertes d'autres lanes, quatre
MECANIQUEMENT mergables (deux patchs disjoints, deux patchs identiques octet
pour octet), une seule reellement conflictuelle -- et le rapport ne publiait
que `files_intersecting` : il n'a pas l'information.

Ce module porte la LECTURE des plages (fonction pure) ; l'appel `gh` reste
dans l'organe, dont le seau de lecture est un contrat du depot (cf.
`scripts/tests/test_check_lane_claim_read_layer.py`). Le VERDICT ne change
pas : la jambe reste fail-CLOSED (BLOCKED). Ce qui change est le rapport : il
dit OU se trouve la collision, et quelles PRs se recouvrent ligne a ligne.

Un patch **tronque** par l'API ne vaut PAS preuve d'absence de recouvrement :
il est signale (`complete: false`), et le recouvrement reste INCONNU.
"""
import re

#: En-tete de hunk unified : `@@ -a,b +c,d @@`.
_HUNK_HEADER_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")


def patch_line_ranges(patch):
    """Plages de lignes NOUVELLES d'un patch unified + lignes changees vues.

    Les plages sont cote `+` (la forme du fichier resultant). Un hunk de pure
    suppression (`+c,0`) ne touche aucune ligne neuve : il est ignore (il ne
    peut pas entrer en collision avec une ligne, seulement avec le contexte
    qu'il retire).

    Returns `(ranges, changed)` : `ranges` = liste de `[debut, fin]`,
    `changed` = nombre de lignes `+`/`-` vues dans le patch.
    """
    ranges = []
    changed = 0
    if not patch:
        return ranges, changed
    for line in patch.splitlines():
        m = _HUNK_HEADER_RE.match(line)
        if m:
            start = int(m.group(3))
            count = 1 if m.group(4) is None else int(m.group(4))
            if count > 0:
                ranges.append([start, start + count - 1])
            continue
        if line.startswith("+++") or line.startswith("---"):
            continue
        if line.startswith("+") or line.startswith("-"):
            changed += 1
    return ranges, changed


def ranges_overlap(a, b):
    """Intersection de deux listes de plages (vide = aucun recouvrement)."""
    out = []
    for a0, a1 in a:
        for b0, b1 in b:
            lo, hi = max(a0, b0), min(a1, b1)
            if lo <= hi:
                out.append([lo, hi])
    return out


def pr_line_ranges(pr_number, wanted, fetch):
    """Plages de lignes touchees par une PR, par fichier interet.

    `fetch(pr_number)` rend la liste des fichiers de la PR (REST, avec le
    champ `patch`). La source des plages est le champ `patch` : les en-tetes
    `@@ -a,b +c,d @@` donnent les plages.

    Returns `{chemin: {"ranges": [...], "complete": bool,
    "changed_lines_seen": int, "changed_lines_expected": int}}`. Un patch
    tronque par l'API porte `complete: false` : le recouvrement est alors
    inconcluant, jamais « absent ».
    """
    out = {}
    wanted_set = set(wanted)
    for entry in fetch(pr_number):
        name = entry.get("filename")
        if name not in wanted_set:
            continue
        patch = entry.get("patch")
        ranges, changed = patch_line_ranges(patch)
        expected = (entry.get("additions") or 0) + (entry.get("deletions") or 0)
        out[name] = {
            "ranges": ranges,
            "complete": bool(patch) and expected == changed,
            "changed_lines_seen": changed,
            "changed_lines_expected": expected,
        }
    return out


def line_collisions(entries):
    """Fichiers ou les PRs en collision se recouvrent LIGNE par LIGNE.

    `entries` = liste de `(numero_de_pr, line_ranges)`.

    Chaque entree du resultat porte `overlaps` (les paires de PRs et les
    plages communes mesurees) et `unknown` (un patch tronque ou illisible rend
    le recouvrement INCONCLUANT).
    """
    by_file = {}
    for number, line_ranges in entries:
        if not line_ranges:
            continue
        for path, info in line_ranges.items():
            by_file.setdefault(path, []).append((
                number,
                info.get("ranges") or [],
                bool(info.get("complete")),
            ))
    out = []
    for path, prs in sorted(by_file.items()):
        if len(prs) < 2:
            continue
        overlaps = []
        unknown = False
        for i in range(len(prs)):
            for j in range(i + 1, len(prs)):
                n1, r1, c1 = prs[i]
                n2, r2, c2 = prs[j]
                if not c1 or not c2:
                    unknown = True
                    continue
                inter = ranges_overlap(r1, r2)
                if inter:
                    overlaps.append({"prs": [n1, n2], "ranges": inter})
        out.append({
            "path": path,
            "prs": sorted({e[0] for e in prs if e[0] is not None}),
            "overlaps": overlaps,
            "unknown": unknown,
        })
    return out
