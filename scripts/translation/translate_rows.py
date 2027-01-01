#!/usr/bin/env python3
"""Contrat des lignes CSV du moteur T3 de traduction (#35372, étape 1).

Schéma (``CSV_COLUMNS``), empreinte d'une cellule (``cell_hash``), lecture /
écriture du CSV (``load_csv``, ``write_csv``) et lignes ``verbatim``
(``verbatim_copies``). Sorti de ``translate_csv.py``, qui le réexporte, pour
que le lot (``translate_batch.py``) écrive les lignes traduites sans dépendre
du module portant la CLI.
"""
from __future__ import annotations

import csv
import hashlib


# ----------------------------------------------------------------------------
# Hash contract — identique à T1 (extract_cells_to_csv.py) et T2
# (check_translation_sync.py). Maintenir la cohérence : hash_<lang> posé par T3
# doit matcher ce que T2 recompute. NE PAS diverger.
# ----------------------------------------------------------------------------
def normalize(text: str) -> str:
    """Normalisation du drift-detection : rstrip chaque ligne + strip newline final.

    Évite les faux-drift cosmétiques (trailing whitespace / CRLF vs LF) tout en
    préservant le contenu sémantique. Byte-identique à T1/T2.
    """
    lines = [line.rstrip() for line in text.splitlines()]
    return "\n".join(lines).strip("\n")


def cell_hash(text: str) -> str:
    """sha256 (16 hex) du texte normalisé — invariant drift-detection intradépôt."""
    return hashlib.sha256(normalize(text).encode("utf-8")).hexdigest()[:16]


# ----------------------------------------------------------------------------
# I/O CSV — RFC 4180, utf-8 BOM toléré en lecture, LF en écriture.
# ----------------------------------------------------------------------------
CSV_COLUMNS = [
    "notebook", "cell_id", "cell_type", "src_lang", "src_hash",
    "text_fr", "text_en", "text_es", "text_ar", "text_fa", "text_zh", "text_ru", "text_pt",
    "hash_fr", "hash_en", "hash_es", "hash_ar", "hash_fa", "hash_zh", "hash_ru", "hash_pt",
    # src_hash_<lang> (#20836) : trace par langue cible du ``src_hash`` sur
    # lequel la traduction a été faite. Posée ici (T3) au moment de la
    # traduction, recopiée verbatim par T1 --update. Lue par T2 pour
    # distinguer ``IN_SYNC`` de ``STALE_TRAD`` (voir check_translation_sync).
    # Schéma rétro-compatible : load_csv avec DictReader fill missing → les
    # anciens CSV sans la colonne se lisent comme ``""`` (legacy, jamais
    # signalés comme ``STALE_TRAD`` car ``src_hash_<lang>`` vide court-circuite
    # le verdict).
    "src_hash_en", "src_hash_es", "src_hash_ar", "src_hash_fa",
    "src_hash_zh", "src_hash_ru", "src_hash_pt",
    # translate_policy (#10326): per-row translation policy. Empty = default
    # (translate if target empty or drifted). ``verbatim`` = never translate,
    # ``text_<lang> := text_fr`` is preserved as-is (no LLM call) -- for cells
    # whose pedagogical value is the source text itself (literary citation,
    # idiomatic example, prompt/completion to reproduce verbatim). Declared on
    # the source notebook cell (metadata) and carried through T1 --update; T3
    # short-circuits before the eligibility test so an empty target on a
    # verbatim row is never sent to the LLM. Backward compatible: a CSV without
    # the column reads as empty (DictReader) = default translate.
    "translate_policy",
]

# Recognised translate_policy values (#10326). ``verbatim`` is honored by T3 in
# this slice; ``verbatim-with-gloss`` (preserve FR + add a translated note) is a
# follow-up (needs T4 renderer changes) and currently falls back to default.
VERBATIM_POLICY = "verbatim"


def load_csv(path: str) -> list[dict]:
    with open(path, encoding="utf-8-sig", newline="") as f:
        reader = csv.DictReader(f, strict=True)
        columns = reader.fieldnames or []
        if len(columns) != len(set(columns)):
            raise ValueError("colonnes dupliquées : lecture suspendue pour préserver le CSV")
        return list(reader)


def write_csv(path: str, rows: list[dict]) -> None:
    """Réécrit le CSV en préservant l'ordre des colonnes canonique (LF endings)."""
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        w = csv.DictWriter(f, fieldnames=CSV_COLUMNS, lineterminator="\n")
        w.writeheader()
        for row in rows:
            # Garde-fou : ne perdre aucune colonne canonique, ignore les extras.
            w.writerow({col: row.get(col, "") for col in CSV_COLUMNS})


def validate_verbatim_sources(rows: list[dict], langs: list[str]) -> None:
    """Refuse une provenance verbatim incohérente sans modifier les lignes."""
    for row in rows:
        if (row.get("translate_policy", "").strip() == VERBATIM_POLICY
                and not row.get("src_hash")
                and any(row.get(f"src_hash_{lang}") for lang in langs)):
            raise ValueError("empreinte source absente pour une copie verbatim : "
                             "anciennes métadonnées conservées")


def verbatim_copies(rows: list[dict], langs: list[str]) -> list[dict]:
    """Pose ``text_<lang> := text_fr`` sur les lignes ``verbatim`` et les retourne.

    La source FR est le livrable de ces cellules pour toute langue (#10326) :
    aucun appel au modèle. La passe unitaire (``translate_csv.run_translations``)
    et la relève d'un lot (``translate_batch.batch_collect``) écrivent ainsi le
    même résultat.
    """
    kept = [r for r in rows if r.get("translate_policy", "").strip() == VERBATIM_POLICY]
    # Vérifier toutes les lignes avant la première mutation.
    validate_verbatim_sources(kept, langs)
    for r in kept:
        fr_text = r.get("text_fr", "")
        fr_hash = r.get("hash_fr") or cell_hash(fr_text)
        # src_hash courant : la copie verbatim est coherente avec le pivot
        # actuel, donc on pose src_hash_<lang> = r["src_hash"] (#20836).
        current_src_hash = r.get("src_hash", "")
        for lang in langs:
            r[f"text_{lang}"] = fr_text
            r[f"hash_{lang}"] = fr_hash
            if current_src_hash:
                r[f"src_hash_{lang}"] = current_src_hash
    return kept
