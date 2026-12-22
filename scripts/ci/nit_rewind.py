"""Évaluer les levées de réserve qui citent un commit absent de la PR.

La garde B.0 fournit les données GitHub déjà lues et les règles appliquées
au texte. Une citation rattachée à la PR doit encore être vérifiable après
une réécriture de son historique (#13639, #15556).
"""
from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass
from datetime import datetime


@dataclass(frozen=True)
class Contexte:
    """Règles que la garde partage avec la résolution des commits absents."""

    cited_shas: Callable[[str], set[str]]
    in_lift_claim: Callable[[str, str], bool]
    dates_reserve: Callable[[str, str], bool]
    message_refs_pr: Callable[[str, set[str]], bool]
    rebase_blob_state: Callable[[list, dict], str]
    preserved: str


_SHA_CITED = re.compile(r"\b[0-9a-f]{7,40}\b")

# Les identifiants de machine et de cellule peuvent eux aussi être hexadécimaux
# (#16876, #19132). « id » seul peut qualifier un véritable commit.
_HOST_QUALIFIED = re.compile(r"\bhost\s*:?\s*$")

_CELL_QUALIFIED = re.compile(r"\b(?:cellule|cell_id|cell)\b\s*:?\s*[`'«]?\s*$")


def _cited_shas(body: str) -> set[str]:
    """Retenir les SHA plausibles, avec au moins une lettre et un chiffre (#16103)."""
    out: set[str] = set()
    low = (body or "").lower()
    for m in _SHA_CITED.finditer(low):
        tok = m.group(0)
        if (any(ch in "abcdef" for ch in tok)
                and any(ch.isdigit() for ch in tok)
                and not _HOST_QUALIFIED.search(low[:m.start()])
                and not _CELL_QUALIFIED.search(low[:m.start()])):
            out.add(tok)
    return out


# #16764. « Réserve posée sur <sha> » date la réserve. « Corrigée en <sha> »
# désigne le commit qui doit encore justifier la levée.
_SHA_GOVERNOR_WINDOW = 60
_SHA_DATING_HEAD = re.compile(
    r"\bhead\b[ \t]*(?:anterieur|precedent|courant|actuel)?[ \t]*[`'«]?\s*$")
_SHA_DATING_POSED = re.compile(
    r"\b(?:posee?|posees|emise?|emises)\s+(?:sur|dans|au)\b[ \t]*[`'«]?\s*$")
_SHA_DATING_RESERVE = re.compile(
    r"\b(?:reserve|nit|constat|concern|review|verdict)\b[^.\n]{0,40}?"
    r"\b(?:sur|dans|de)\b[ \t]*[`'«]?\s*$")
# « Traitée sur le head antérieur <sha> » désigne la preuve du correctif.
# Le verbe suivi d'une préposition écarte la lecture comme simple date.
_SHA_DATING_COLLIDES = re.compile(
    r"\b(?:traite|traites|traitee|traitees|corrige|corriges|corrigee|"
    r"corrigees|adresse|adresses|adressee|adressees|livre|livres|livree|"
    r"livrees|repondu|repondue|reponse|fixe|fixes|fixee|fixees)\w*\s+"
    r"(?:en|par|dans|avec|sur)\b[^.\n]{0,25}$")


def _sha_dates_reserve(lift_body: str, sha: str, _unaccent: Callable[[str], str]) -> bool:
    """Examiner les mots qui précèdent chaque occurrence du SHA."""
    norm = _unaccent(lift_body or "").lower()
    start = 0
    while (i := norm.find(sha, start)) != -1:
        window = norm[max(0, i - _SHA_GOVERNOR_WINDOW):i]
        if not _SHA_DATING_COLLIDES.search(window):
            if (_SHA_DATING_HEAD.search(window)
                    or _SHA_DATING_POSED.search(window)
                    or _SHA_DATING_RESERVE.search(window)):
                return True
        start = i + len(sha)
    return False


# Distance maximale en caractères entre une levée et sa preuve.
_LIFT_SHA_PROXIMITY = 150


def _sha_in_lift_claim(lift_body: str, sha: str, _unaccent: Callable[[str], str],
                       _live_lift_positions: Callable[[str], list[int]]) -> bool:
    """Chercher le SHA près d'une levée dans le même texte normalisé (#13639)."""
    norm = _unaccent(lift_body or "")
    markers = _live_lift_positions(norm)
    if not markers:
        return False
    low = norm.lower()
    start = 0
    while (i := low.find(sha, start)) != -1:
        if min(abs(i - p) for p in markers) <= _LIFT_SHA_PROXIMITY:
            return True
        start = i + 1
    return False


def _message_refs_pr(message: str, pr_refs: set[str]) -> bool:
    """Comparer les numéros entiers pour distinguer par exemple #42 et #420."""
    if not message or not pr_refs:
        return False
    cited = {m.group(1) for m in re.finditer(r"#(\d+)", message)}
    return bool(cited & pr_refs)


def filtrer_levees(
    pr_data: dict, explicit_lifts: list[tuple[datetime, str, str]], ctx: Contexte,
) -> tuple[list[tuple[datetime, str, str]], list[dict], list[dict], list[dict]]:
    """Rendre les levées retenues, les refus, les avertissements et les artefacts.

    Sans identifiants de commit, le préfiltre de l'audit conserve toutes les
    levées. Pour chaque levée, dans l'ordre des SHA triés, le premier refus
    prime sur le premier artefact, qui prime sur le dernier avertissement.
    """
    commit_oids = [(c.get("oid") or "").lower()
                   for c in (pr_data.get("commits") or []) if c.get("oid")]
    voided_lifts: list[dict] = []
    absent_sha_warnings: list[dict] = []
    rewind_artifacts: list[dict] = []
    if not commit_oids:
        return explicit_lifts, voided_lifts, absent_sha_warnings, rewind_artifacts

    pr_refs: set[str] = set()
    if pr_data.get("number") is not None:
        pr_refs.add(str(pr_data["number"]))
    for m in re.finditer(r"#(\d+)", (pr_data.get("title") or "")
                         + "\n" + (pr_data.get("body") or "")):
        pr_refs.add(m.group(1))
    pr_refs.discard("")
    resolved = pr_data.get("_absent_sha_messages") or {}
    rewound_trees = pr_data.get("_absent_sha_trees") or {}
    rewound_files_map = pr_data.get("_absent_sha_files") or {}
    head_tree = pr_data.get("_head_tree")
    head_blobs = pr_data.get("_head_blobs") or {}
    sha_symbols_map = pr_data.get("_absent_sha_symbols") or {}
    kept_lifts = []
    for t, lifter, lift_body in explicit_lifts:
        warned = None
        artifact = None
        for sha in sorted(ctx.cited_shas(lift_body)):
            if any(oid.startswith(sha) for oid in commit_oids):
                continue
            if not ctx.in_lift_claim(lift_body, sha):
                continue
            if ctx.dates_reserve(lift_body, sha):
                continue
            message = resolved.get(sha)
            if not message or not ctx.message_refs_pr(message, pr_refs):
                warned = sha
                continue

            # Le commit a disparu. Son contenu peut survivre à un amendement
            # (même arbre), à un rebase (mêmes fichiers) ou à une modification
            # ultérieure (tous les symboles introduits sont encore présents).
            tree = rewound_trees.get(sha)
            if tree and head_tree and tree == head_tree:
                artifact = artifact or (sha, "same_tree")
                continue
            blob_state = ctx.rebase_blob_state(rewound_files_map.get(sha) or [], head_blobs)
            if blob_state == ctx.preserved:
                artifact = artifact or (sha, "rebase_preserved")
                continue
            symbols = sha_symbols_map.get(sha) or {}
            if symbols.get("verdict") == "all_survive":
                artifact = artifact or (sha, "symbols_survive")
                continue

            # Une preuve rattachée à la PR qui ne peut plus être confirmée
            # invalide la levée, y compris si la comparaison est impossible.
            voided_lifts.append({
                "author": lifter, "at": t.isoformat(), "sha": sha,
                "tree_differs": bool(tree and head_tree),
                "blob_state": blob_state, "symbols": symbols or None,
            })
            break
        else:
            kept_lifts.append((t, lifter, lift_body))
            if artifact:
                rewind_artifacts.append(
                    {"author": lifter, "at": t.isoformat(),
                     "sha": artifact[0], "reason": artifact[1]})
            elif warned:
                absent_sha_warnings.append(
                    {"author": lifter, "at": t.isoformat(), "sha": warned})

    return kept_lifts, voided_lifts, absent_sha_warnings, rewind_artifacts
