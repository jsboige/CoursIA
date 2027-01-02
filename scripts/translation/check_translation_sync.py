#!/usr/bin/env python3
"""Detect translation drift between notebooks and the sync CSV (Epic #4957 / #1650).

Implements the T2 deliverable of issue #4957 : un script NON-BLOQUANT qui detecte
quand un notebook source ou une de ses traductions est desynchronise du CSV
maintenu par `extract_cells_to_csv.py` (T1). Concu pour tourner en CI
(`.github/workflows/translation-drift.yml`) a la maniere de `catalog-drift.yml` :
read-only, signale sous forme de rapport + annotation, n'ecrit jamais sur la branche.

Verdicts par ligne CSV (cf. #4957 §2) :

    IN_SYNC      src_hash et hash_<lang> matchent les notebooks courants
    SRC_DRIFT    le notebook source a bouge depuis la derniere synchro
                 (current src hash != CSV src_hash) -> retraduction requise
    TRAD_DRIFT   une traduction a ete editee a la main sans repercussion
                 (current <lang> hash != CSV hash_<lang>)
    MISSING_LANG le notebook xxx_<lang>.ipynb n'existe plus alors qu'un hash
                 etait depose dans le CSV
    ORPHAN_ROW   la ligne CSV reference un cell_id absent du notebook source
                 (cellule supprimee)
    FR_CONTAM    la traduction xxx_<lang>.ipynb est IDENTIQUE au source fr
                 (non traduite, francais leaké dans la colonne en/es/pt/...).
                 Miroir Argumentum multilingual-drift-audit.py : val == fr_val,
                 garde len >= 4 (#6949 harmonisation 5-classes, 4e classe).
    PIVOT_HASH_MISMATCH  l'invariant de construction du pivot est violé :
                 hash_<src_lang> != src_hash, ou cell_hash(text_<src_lang>)
                 != hash_<src_lang>. extract_cells_to_csv.py (T1) pose les
                 trois égaux par construction ; un verdict était nécessaire
                 car SRC_DRIFT compare src_hash à la source notebook et la
                 boucle TARGET_LANGS saute le pivot : hash_fr n'était lu par
                 personne (#17677, mesuré sur #17649 — un resync manuel aux
                 colonnes décalées passait tous les checks au vert).
    STALE_TRAD   (#20836) la traduction <lang> est cohérente avec son notebook
                 (hash_<lang> = hash de la cellule _<lang>) mais date d'un
                 source antérieur : ``src_hash_<lang>`` (posé par T3 au moment
                 de la traduction) diffère du ``src_hash`` pivot courant. La
                 retraduction est sémantiquement requise, mais le verdict
                 SRC_DRIFT ne le voit pas (il compare au notebook source, pas
                 à la trace par langue). Légendaire : la traduction est
                 techniquement IN_SYNC avec son _<lang>.ipynb mais
                 sémantiquement obsolète par rapport au FR source actuel.

    Note taxonomie Argumentum (#6949) : la 5e classe COGNATE (noms propres /
    faux-amis legitiment repetes, kind == "name", informationnelle — hors
    total_drift dans le fork) n'a pas d'equivalent ici : notre modele est
    cell-based (pas de distinction name/prose), donc N/A par construction.

En phase POC (T1, seule la colonne pivot est remplie), le script ne remonte
que du SRC_DRIFT eventuel ; l'absence de traductions deposees n'est pas un drift
(c'est l'etat attendu pre-T3).

Usage :
    python scripts/translation/check_translation_sync.py translations/<famille>/<serie>.csv
    python scripts/translation/check_translation_sync.py translations/   # tous les CSV
    python scripts/translation/check_translation_sync.py translations/ --check   # exit 0 toujours (CI)

Sortie : rapport lisible sur stderr + JSON sur stdout (consommable par la CI).
Exit code : 0 si --check (non-bloquant), sinon 1 si un drift detecte.
"""

from __future__ import annotations

import argparse
import contextlib
import csv
import hashlib
import json
import math
import re
import sys
from collections import Counter
from pathlib import Path

# Doit rester coherent avec extract_cells_to_csv.py (T1) ET check_perimeter.py
# (source unique de l'univers des langues, #10109) -- pas de copie locale.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_perimeter import ALL_LANGS, PIVOT_LANG, TARGET_LANGS  # noqa: E402

# Plages Unicode du script attendu pour les langues cibles non-Latines.
# Une cellule text_<lang> deposee dont le contenu ne porte AUCUN caractere de
# son script attendu (en ignorant ASCII = ponctuation/chiffres/espaces/markup
# markdown) est un WRONG_SCRIPT : typiquement un copier-coller de FR ou d'EN
# dans la colonne text_ar / text_zh / text_ru / text_fa. Detection deterministe,
# zero faux-positif (une vraie traduction arabe/chinoise/russe CONTIENT au moins
# un caractere de son script). Les langues Latines (en/es/pt) ne sont PAS couvertes
# ici : la contamination FR de ces langues est la classe heuristique FR_CONTAM
# (taxonomie Argumentum 5-classes), hors scope de ce check deterministe (#6949).
# Source des plages : Unicode UCD (Arabic 0600-06FF, Cyrillic 0400-04FF,
# CJK Unified Ideographs 4E00-9FFF, etc.).
LANG_SCRIPT_RANGES: dict[str, list[tuple[int, int]]] = {
    "ar": [(0x0600, 0x06FF), (0x0750, 0x077F), (0x08A0, 0x08FF)],  # Arabic block
    "fa": [(0x0600, 0x06FF), (0x0750, 0x077F), (0xFB50, 0xFDFF), (0xFE70, 0xFEFF)],  # Arabic + Presentation forms (Persian)
    "zh": [(0x4E00, 0x9FFF), (0x3400, 0x4DBF), (0xF900, 0xFAFF), (0x3000, 0x303F)],  # CJK Unified + Ext A + CJK symbols/punct
    "ru": [(0x0400, 0x04FF), (0x0500, 0x052F), (0x2DE0, 0x2DFF), (0xA640, 0xA69F)],  # Cyrillic + ext + supplement
}


def normalize(text: str) -> str:
    """Meme normalisation que extract_cells_to_csv.py (anti faux-drift cosmétique)."""
    lines = [line.rstrip() for line in text.splitlines()]
    return "\n".join(lines).strip("\n")


def cell_hash(text: str) -> str:
    return hashlib.sha256(normalize(text).encode("utf-8")).hexdigest()[:16]


@contextlib.contextmanager
def large_csv_fields():
    """Relève, le temps d'une lecture, la limite de taille de champ du lecteur CSV.

    Une colonne de texte d'une cellule peut dépasser les 131 072 caractères que
    le module ``csv`` accepte par défaut (#36669 : 140 979 caractères pour la
    cellule ``cell-004`` de ``ICT-05c-AnalogCognitionWaves-CSharp``). Au-delà,
    ``csv.DictReader`` lève ``_csv.Error: field larger than field limit`` et la
    garde ne mesure plus le CSV. La limite est restaurée en sortie, quoi qu'il
    arrive — même geste que ``check_pivot_coverage.py``.
    """
    previous_limit = csv.field_size_limit()
    csv.field_size_limit(max(previous_limit, 2**31 - 1))
    try:
        yield
    finally:
        csv.field_size_limit(previous_limit)


def _scrub_machine_paths(text: str) -> str:
    """Meme scrub que ``extract_cells_to_csv.py`` (T1) — doivent rester
    byte-identiques (``/home/<user>`` -> ``<USER_HOME>``, markdown seulement).

    Sans cette symétrie, le hash pivot (scrubbé par T1 au dépôt) ne coïnciderait
    plus avec le hash courant (T2) sur une cellule prose porteuse d'un chemin
    machine, et chaque telle cellule rendrait un faux SRC_DRIFT /
    PIVOT_HASH_MISMATCH.
    """
    return re.sub(r"/home/[\w.-]+", "<USER_HOME>", text)


def _has_expected_script(lang: str, text: str) -> bool:
    """True si text contient au moins un caractere du script attendu pour lang.

    Langues Latines (en/es/pt, absentes de LANG_SCRIPT_RANGES) : retourne True
    (pas de verdict WRONG_SCRIPT -- la contamination FR de ces langues est la
    classe heuristique FR_CONTAM, hors scope). Texte vide : True (rien a checker,
    etat attendu pre-T3). Sinon on scanne les caracteres non-ASCII : s'il en
    existe au moins un dans une plage attendue de lang, c'est OK ; si AUCUN
    caractere non-ASCII n'appartient au script attendu, retourne False -> WRONG_SCRIPT.

    Une traduction legitime arabe/chinoise/russe contient du code ou des nombres
    (ASCII) MAIS doit aussi contenir au moins un caractere du script cible.
    """
    ranges = LANG_SCRIPT_RANGES.get(lang)
    if not ranges or not text:
        return True
    for ch in text:
        cp = ord(ch)
        if cp < 0x0080:  # ASCII : ponctuation, chiffres, espaces, markup markdown (*_#-`).
            continue
        if any(lo <= cp <= hi for lo, hi in ranges):
            return True
    return False


def _is_fr_contam(src_text: str, lang_text: str) -> bool:
    """FR_CONTAM (taxonomie Argumentum 5-classes, 4e) : une traduction dont le
    texte normalisé EST IDENTIQUE au source français (non traduite — le français
    a fuité tel quel dans la colonne ``en``/``es``/``pt``/...).

    Miroir fidèle de ``multilingual-drift-audit.py`` (fork Argumentum @7e72f3e) :
    ``val == fr_val`` post-normalisation, garde ``len(val) >= 4`` pour supprimer
    les correspondances triviales (token unique, chiffre, ponctuation, markup).
    Déterministe, zéro liste de mots — l'égalité exacte post-normalisation
    suffit. Les faux-amis cognates (noms propres legitiment repetes) relevent
    de la 5e classe COGNATE (informationnelle, hors de notre modele cell-based).
    """
    norm_lang = normalize(lang_text)
    return norm_lang == normalize(src_text) and len(norm_lang) >= 4


def load_notebook_cells(nb_path: Path) -> dict[str, str] | None:
    """Retourne {cell_id: hash} pour un notebook, ou None si illisible."""
    try:
        nb = json.loads(nb_path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    cells: dict[str, str] = {}
    for cell in nb.get("cells", []):
        cid = cell.get("id")
        if not cid or cell.get("cell_type") not in ("markdown", "code"):
            continue
        src = "".join(cell.get("source", []))
        if cell.get("cell_type") == "markdown":
            src = _scrub_machine_paths(src)
        cells[cid] = cell_hash(src)
    return cells


def load_notebook_cell_texts(nb_path: Path) -> dict[str, str] | None:
    """Retourne {cell_id: texte_source} pour un notebook, ou None si illisible.

    Miroir de ``load_notebook_cells`` mais conserve le texte brut (non haché) —
    sert au verdict ``FR_CONTAM`` qui compare le texte traduit au texte source
    (garde ``len >= 4``). Chargeur lazy : appelé uniquement quand un candidat
    FR_CONTAM est détecté via égalité de hash (sha256 collision-free), pour
    éviter de charger les textes de tout notebook sauf candidat.
    """
    try:
        nb = json.loads(nb_path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    texts: dict[str, str] = {}
    for cell in nb.get("cells", []):
        cid = cell.get("id")
        if not cid or cell.get("cell_type") not in ("markdown", "code"):
            continue
        src = "".join(cell.get("source", []))
        if cell.get("cell_type") == "markdown":
            src = _scrub_machine_paths(src)
        texts[cid] = src
    return texts


def translated_notebook_path(source_path: str, lang: str, repo_root: Path) -> Path:
    """`dir/foo.ipynb` + lang `en` -> `dir/foo_en.ipynb` (#1650 convention notebooks)."""
    p = repo_root / source_path
    return p.with_name(p.stem + f"_{lang}.ipynb")


def check_csv(csv_path: Path, repo_root: Path) -> list[dict]:
    """Verifie un CSV de synchro contre les notebooks courants. Retourne les anomalies."""
    anomalies: list[dict] = []
    with large_csv_fields(), csv_path.open(encoding="utf-8") as f:
        reader = csv.DictReader(f)
        rows = list(reader)
        source_cache: dict[str, dict[str, str] | None] = {}
        source_text_cache: dict[str, dict[str, str] | None] = {}
        trad_text_cache: dict[str, dict[str, str] | None] = {}

        # DUPLICATE_KEY (#21489) : la resync T1 ne rafraichit que la PREMIERE
        # occurrence d'une cle (notebook, cell_id) -- les suivantes conservent
        # un pivot d'une autre version de la cellule, et chaque ligne reste
        # "valide" isolee : le doublon ne se revele que par cette passe par
        # fichier, avant les verifications par ligne.
        key_counts: Counter[tuple[str, str]] = Counter(
            (row.get("notebook", ""), row.get("cell_id", ""))
            for row in rows
            if row.get("notebook") and row.get("cell_id")
        )
        for (nb_dup, cid_dup), n_dup in sorted(key_counts.items()):
            if n_dup > 1:
                anomalies.append(
                    {"csv": str(csv_path), "notebook": nb_dup, "cell_id": cid_dup,
                     "verdict": "DUPLICATE_KEY",
                     "detail": f"{n_dup} occurrences de la cle -- la resync T1 ne rafraichit "
                               f"que la premiere, les autres gardent un pivot perime (#21489)"}
                )

        for row in rows:
            nb_rel = row.get("notebook", "")
            cell_id = row.get("cell_id", "")
            if not nb_rel or not cell_id:
                continue

            csv_src_hash = row.get("src_hash", "")

            # PIVOT_HASH_MISMATCH (#17677) : invariant de construction du pivot.
            # T1 pose row[hash_{src_lang}] = row["src_hash"] et
            # row[text_{src_lang}] = text (avec src_hash = cell_hash(text)) : les
            # trois doivent coïncider. Vérification ROW-INTERNE, placée AVANT le
            # chargement du notebook : elle ne dépend ni de sa présence ni de sa
            # lisibilité (une ligne corrompue reste signalée même en ORPHAN_ROW).
            # Sans elle, hash_fr n'était lu par aucun verdict — SRC_DRIFT compare
            # src_hash à la source, et la boucle TARGET_LANGS saute le pivot.
            row_lang = row.get("src_lang", "") or PIVOT_LANG
            csv_pivot_hash = row.get(f"hash_{row_lang}", "") or ""
            pivot_text = row.get(f"text_{row_lang}", "") or ""
            if csv_pivot_hash and csv_src_hash and csv_pivot_hash != csv_src_hash:
                anomalies.append(
                    {"csv": str(csv_path), "notebook": nb_rel, "cell_id": cell_id,
                     "verdict": "PIVOT_HASH_MISMATCH",
                     "detail": f"hash_{row_lang}={csv_pivot_hash} != src_hash={csv_src_hash} "
                               f"(invariant de construction violé — resync manuel décalé ?)"}
                )
            elif pivot_text and csv_pivot_hash and cell_hash(pivot_text) != csv_pivot_hash:
                anomalies.append(
                    {"csv": str(csv_path), "notebook": nb_rel, "cell_id": cell_id,
                     "verdict": "PIVOT_HASH_MISMATCH",
                     "detail": f"cell_hash(text_{row_lang})={cell_hash(pivot_text)} "
                               f"!= hash_{row_lang}={csv_pivot_hash} (texte pivot incohérent "
                               f"avec son hash déclaré)"}
                )

            # Notebook source (cache par chemin).
            if nb_rel not in source_cache:
                source_cache[nb_rel] = load_notebook_cells(repo_root / nb_rel)
            src_cells = source_cache[nb_rel]
            if src_cells is None:
                anomalies.append(
                    {"csv": str(csv_path), "notebook": nb_rel, "cell_id": cell_id,
                     "verdict": "ORPHAN_ROW", "detail": "notebook source illisible/absent"}
                )
                continue
            if cell_id not in src_cells:
                anomalies.append(
                    {"csv": str(csv_path), "notebook": nb_rel, "cell_id": cell_id,
                     "verdict": "ORPHAN_ROW", "detail": "cell_id absent du notebook source (cellule supprimée)"}
                )
                continue

            # SRC_DRIFT : le source a-t-il bougé depuis la dernière synchro ?
            current_src = src_cells[cell_id]
            if csv_src_hash and current_src != csv_src_hash:
                anomalies.append(
                    {"csv": str(csv_path), "notebook": nb_rel, "cell_id": cell_id,
                     "verdict": "SRC_DRIFT",
                     "detail": f"source modifié (csv={csv_src_hash} <> actuel={current_src}) -> retraduction requise"}
                )

            # TRAD_DRIFT / MISSING_LANG / WRONG_SCRIPT par langue cible.
            # Le pivot (fr) EST le notebook source (xxx.ipynb, pas xxx_fr.ipynb) :
            # sa cohérence est déjà vérifiée par SRC_DRIFT ci-dessus -> on le skippe.
            for lang in TARGET_LANGS:
                # WRONG_SCRIPT : le contenu depose text_<lang> est-il dans le bon
                # script ? (detection Unicode deterministe ; Latin langs exclus.)
                trad_text = row.get(f"text_{lang}", "")
                if trad_text and not _has_expected_script(lang, trad_text):
                    anomalies.append(
                        {"csv": str(csv_path), "notebook": nb_rel, "cell_id": cell_id, "lang": lang,
                         "verdict": "WRONG_SCRIPT",
                         "detail": f"text_{lang} depose sans aucun caractere du script attendu (copier-coller FR/EN dans la mauvaise colonne ?)"}
                    )
                csv_hash = row.get(f"hash_{lang}", "")
                if not csv_hash:
                    continue  # rien déposé = attendu pre-T3, pas un drift.
                trad_path = translated_notebook_path(nb_rel, lang, repo_root)
                if not trad_path.exists():
                    anomalies.append(
                        {"csv": str(csv_path), "notebook": nb_rel, "cell_id": cell_id, "lang": lang,
                         "verdict": "MISSING_LANG",
                         "detail": f"{trad_path.name} absent alors qu'un hash était déposé"}
                    )
                    continue
                trad_cells = load_notebook_cells(trad_path)
                if trad_cells is None or cell_id not in trad_cells:
                    anomalies.append(
                        {"csv": str(csv_path), "notebook": nb_rel, "cell_id": cell_id, "lang": lang,
                         "verdict": "MISSING_LANG",
                         "detail": f"cell_id {cell_id} absent de {trad_path.name}"}
                    )
                    continue
                if trad_cells[cell_id] != csv_hash:
                    anomalies.append(
                        {"csv": str(csv_path), "notebook": nb_rel, "cell_id": cell_id, "lang": lang,
                         "verdict": "TRAD_DRIFT",
                         "detail": f"traduction {lang} éditée (csv={csv_hash} <> actuel={trad_cells[cell_id]})"}
                    )

                # STALE_TRAD (#20836) : la traduction est cohérente avec son
                # _<lang>.ipynb (hash_<lang> = hash cellule) mais date d'un
                # ancien source. ``src_hash_<lang>`` est posé par T3 (translate_csv)
                # au moment de la traduction ; s'il diffère du ``src_hash``
                # pivot courant, la retraduction est sémantiquement requise.
                # On ne signale que les lignes où ``text_<lang>`` est non vide
                # (sinon c'est l'état pré-T3, attendu). Une ligne legacy sans
                # ``src_hash_<lang>`` (colonne absente des anciens CSV) reste
                # IN_SYNC — rétro-compatibilité, le fix ne réveille pas des
                # années de stock en un cycle.
                csv_src_hash_for_lang = row.get(f"src_hash_{lang}", "") or ""
                if (csv_src_hash_for_lang
                        and csv_src_hash
                        and csv_src_hash_for_lang != csv_src_hash):
                    anomalies.append(
                        {"csv": str(csv_path), "notebook": nb_rel, "cell_id": cell_id, "lang": lang,
                         "verdict": "STALE_TRAD",
                         "detail": f"traduction {lang} date d'un source anterieur "
                                   f"(src_hash_{lang}={csv_src_hash_for_lang} <> src_hash={csv_src_hash}) "
                                   f"-> retraduction requise pour coherence avec le FR actuel"}
                    )

                # FR_CONTAM (Argumentum 5-classes, 4e, #6949) : la traduction
                # est-elle IDENTIQUE au source fr (non traduite) ? Pre-check par
                # égalité de hash (sha256 collision-free -> hash égal = texte
                # identique) pour ne charger les textes que sur candidat, puis
                # _is_fr_contam confirme via la garde len >= 4 (miroir fork).
                if trad_cells[cell_id] == current_src:
                    if nb_rel not in source_text_cache:
                        source_text_cache[nb_rel] = load_notebook_cell_texts(repo_root / nb_rel)
                    if trad_path not in trad_text_cache:
                        trad_text_cache[trad_path] = load_notebook_cell_texts(trad_path)
                    src_txts = source_text_cache[nb_rel] or {}
                    trad_txts = trad_text_cache[trad_path] or {}
                    if _is_fr_contam(src_txts.get(cell_id, ""), trad_txts.get(cell_id, "")):
                        anomalies.append(
                            {"csv": str(csv_path), "notebook": nb_rel, "cell_id": cell_id, "lang": lang,
                             "verdict": "FR_CONTAM",
                             "detail": f"traduction {lang} identique au source fr (non traduite)"}
                        )
    return anomalies


def csv_fill_stats(csv_path: Path) -> dict[str, dict[str, int]]:
    """Taux de remplissage par langue cible d'un CSV de synchro (#6949 point 1).

    Rend visible le signal honnête que le compte de drift seul masque : un
    ``SRC_DRIFT=0`` sur une table où ``text_en..text_pt`` sont vides se lit à
    tort comme « à jour », alors qu'aucune traduction n'a été déposée (discipline
    #6949 : un compteur nu se périmé ; un compteur avec son dénominateur se
    contredit tout seul).

    Compte, pour chaque langue cible (``TARGET_LANGS`` + le pivot ``fr``), les
    cellules où ``text_<lang>`` est non-vide, sur le dénominateur des lignes
    bien formées (``notebook`` + ``cell_id`` renseignés). Lecture CSV seule,
    aucun chargement de notebook (I/O minime) — les ``ORPHAN_ROW`` rares
    restent dans le dénominateur (signal honnête : « sur les N cellules que ce
    CSV référence, X% sont traduites »).

    Retourne ``{lang: {"filled": int, "total": int}}`` (total = dénominateur
    commun, identique pour toutes les langues).
    """
    stats: dict[str, dict[str, int]] = {}
    total = 0
    filled: dict[str, int] = {lang: 0 for lang in ALL_LANGS}
    with large_csv_fields(), csv_path.open(encoding="utf-8") as f:
        for row in csv.DictReader(f):
            if not row.get("notebook") or not row.get("cell_id"):
                continue
            total += 1
            for lang in ALL_LANGS:
                if row.get(f"text_{lang}", "").strip():
                    filled[lang] += 1
    for lang in ALL_LANGS:
        stats[lang] = {"filled": filled[lang], "total": total}
    return stats


def find_out_of_scope_notebooks(
    notebooks_root: Path,
    known_notebooks: set[str],
) -> list[dict]:
    """Scanne ``MyIA.AI.Notebooks/**/*.ipynb`` et identifie les notebooks FR
    pivots qui ne sont référencés dans aucun CSV de ``translations/``.

    Un notebook FR pivot = fichier ``.ipynb`` qui n'a pas de suffixe ``_<xx>``
    ET dont le basename ne contient pas de marqueur de langue cible.

    Cette fonction implémente l'étape 5 de #10329 : détecter la dérive
    HORS-PÉRIMÈTRE — c'est-à-dire les notebooks FR qui ont été créés ou
    modifiés sans qu'un run incrémental du pipeline T1 n'ait eu lieu (ex :
    PR mergée directement sur ``main`` qui ajoute un notebook sans
    déclencher le trigger ``push: paths: [MyIA.AI.Notebooks/**/*.ipynb]``
    du workflow ``translation-sync``, ou notebooks d'une série qui n'est
    couverte par AUCUN CSV).

    Retourne une liste de ``{"notebook": str, "verdict": "MISSING_FROM_CSV"}``
    pour chaque notebook FR pivot non-référencé.
    """
    SUFFIX_PATTERN = re.compile(
        r"_(?:" + "|".join(sorted(ALL_LANGS, key=len, reverse=True)) + r")\.ipynb$",
        re.IGNORECASE,
    )
    EXCLUDE_SUFFIXES = ("_output", "_agent", "-checkpoint", "_checkpoints")

    out: list[dict] = []
    if not notebooks_root.exists():
        return out
    notebooks_root = notebooks_root.resolve()
    for nb_path in notebooks_root.rglob("*.ipynb"):
        # Exclure les outputs / agents / checkpoints (cf iter_notebooks()).
        if any(s in nb_path.stem for s in EXCLUDE_SUFFIXES):
            continue
        # Exclure les notebooks traduits (suffixe _xx).
        if SUFFIX_PATTERN.search(nb_path.name):
            continue
        # Chemin RELATIF a notebooks_root (posix). Le caller (main) est
        # responsable de la mise en correspondance avec ``known_notebooks``
        # qui contient des paths relatifs au repo root.
        try:
            rel = nb_path.relative_to(notebooks_root).as_posix()
        except ValueError:
            rel = nb_path.as_posix()
        if rel not in known_notebooks:
            out.append({"notebook": rel, "verdict": "MISSING_FROM_CSV"})
    return out


def _fill_pct(filled: int, total: int) -> float:
    """Pourcentage floored à 1 décimale — jamais arrondi vers le haut.

    Discipline #6949 (ai-01 c.33) : un compteur ne doit pas affirmer faussement
    la complétude. ``round(99.996, 1)`` vaut ``100.0`` pour ``24469/24470``, ce
    qui réintroduit, un ordre de grandeur plus bas, le défaut que cet outil
    dénonce (un ``SRC_DRIFT=0`` lu comme « à jour »). On floor donc : ``100.0``
    n'apparaît que si ``filled == total`` exactement ; sinon le pct reste sous
    le seuil de complétude. ``filled``/``total`` bruts restent disponibles à
    côté du pct pour la précision exacte.
    """
    if not total:
        return 0.0
    return math.floor((100.0 * filled / total) * 10) / 10


def _format_fill_line(stats: dict[str, dict[str, int]]) -> str:
    """Ligne lisible stderr : 'en=0.0% es=0.0% ... — AUCUNE traduction déposée'.

    N'inclut que les langues cibles (le pivot ``fr`` est à 100% par construction,
    l'afficher n'apporte rien). Le suffixe ``AUCUNE traduction déposée`` est
    ajouté quand toutes les cibles sont à 0% — il rend explicite que le compte de
    drift est non-informatif sur une table vide.
    """
    total = next(iter(stats.values()))["total"] if stats else 0
    parts = []
    for lang in TARGET_LANGS:
        s = stats.get(lang, {"filled": 0, "total": 0})
        pct = _fill_pct(s["filled"], s["total"])
        parts.append(f"{lang}={pct:.1f}%")
    line = f"REMPLISSAGE TRADUCTION ({total} cellules, {len(TARGET_LANGS)} langues cibles) : " + " ".join(parts)
    if total and all(stats[lang]["filled"] == 0 for lang in TARGET_LANGS):
        line += " — AUCUNE traduction déposée (le compte de drift est non-informatif tant que 0%)"
    return line


def iter_csvs(target: Path) -> list[Path]:
    if target.is_file():
        return [target]
    return sorted(target.rglob("*.csv"))


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Détecte le drift de traduction vs le CSV de synchro (non-bloquant, #4957 T2)."
    )
    parser.add_argument("input", type=Path, help="Fichier CSV ou répertoire `translations/`.")
    parser.add_argument(
        "--repo-root", type=Path, default=None, help="Racine du dépôt (défaut : cwd)."
    )
    parser.add_argument(
        "--check", action="store_true",
        help="Mode CI non-bloquant : exit 0 même si drift détecté (le rapport va sur stderr/JSON).",
    )
    parser.add_argument(
        "--report-out-of-scope", action="store_true",
        help="Étend le rapport avec un scan des notebooks FR dans "
        "MyIA.AI.Notebooks/ qui ne sont référencés dans aucun CSV "
        "(MISSING_FROM_CSV, étape 5 de #10329). Sortie JSON additionnelle, "
        "non-bloquante : le verdict MISSING_FROM_COV n'influe pas sur exit code.",
    )
    parser.add_argument(
        "--notebooks-root", type=Path, default=None,
        help="Racine de scan des notebooks (défaut : <repo_root>/MyIA.AI.Notebooks).",
    )
    parser.add_argument(
        "--no-json", action="store_true",
        help=(
            "Ne pas ecrire le rapport JSON sur stdout. Pour un siege dont le "
            "resume de check-run est tronque (voie rapide) : le JSON y occupe "
            "la place entiere et ecrase les lignes de signal (REMPLISSAGE, "
            "DRIFT DETECTE). Le signal stderr reste integral."
        ),
    )
    parser.add_argument(
        "--json-out", type=Path, default=None,
        help="Ecrire le rapport JSON dans ce fichier au lieu de stdout.",
    )
    args = parser.parse_args()

    if args.no_json and args.json_out is not None:
        print("ERROR : --no-json et --json-out sont exclusifs.", file=sys.stderr)
        return 2

    if not args.input.exists():
        print(f"ERROR : {args.input} introuvable.", file=sys.stderr)
        return 2

    repo_root = (args.repo_root or Path.cwd()).resolve()
    csvs = iter_csvs(args.input)
    if not csvs:
        # Pas de CSV = phase pre-T1, rien a verifier. CI verte.
        print(f"INFO : aucun CSV sous {args.input} (phase pre-T1). Rien à vérifier.", file=sys.stderr)
        if not args.no_json:
            print(json.dumps({"csvs_checked": 0, "anomalies": [], "anomaly_count": 0}))
        return 0

    all_anomalies: list[dict] = []
    fill_by_csv: dict[str, dict[str, dict[str, int]]] = {}
    known_notebooks: set[str] = set()
    for csv_path in csvs:
        all_anomalies.extend(check_csv(csv_path, repo_root))
        fill_by_csv[str(csv_path)] = csv_fill_stats(csv_path)
        # Collecte des notebooks référencés (pour l'étape 5 : out-of-scope
        # detection). On lit rapidement le CSV sans relancer check_csv.
        with large_csv_fields(), csv_path.open(encoding="utf-8") as f:
            for row in csv.DictReader(f):
                nb = row.get("notebook", "")
                if nb:
                    known_notebooks.add(nb)

    # Agrégation du taux de remplissage (#6949 point 1) : somme des filled/total
    # sur tous les CSV, pour un signal global honnête. Le pivot fr est à 100% par
    # construction (c'est le notebook source) — on l'inclut dans le JSON pour
    # auditabilité mais on ne l'affiche pas (cf ``_format_fill_line``).
    global_fill: dict[str, dict[str, int]] = {
        lang: {"filled": 0, "total": 0} for lang in ALL_LANGS
    }
    for stats in fill_by_csv.values():
        for lang in ALL_LANGS:
            global_fill[lang]["filled"] += stats[lang]["filled"]
            global_fill[lang]["total"] += stats[lang]["total"]

    def _with_pct(stats: dict[str, dict[str, int]]) -> dict[str, dict[str, object]]:
        out: dict[str, dict[str, object]] = {}
        for lang in ALL_LANGS:
            s = stats.get(lang, {"filled": 0, "total": 0})
            out[lang] = {
                "filled": s["filled"],
                "total": s["total"],
                "pct": _fill_pct(s["filled"], s["total"]),
            }
        return out

    fill_report = {
        "global": _with_pct(global_fill),
        "by_csv": {path: _with_pct(stats) for path, stats in fill_by_csv.items()},
    }

    # Rapport lisible (stderr) + JSON (stdout, consommable CI).
    report = {
        "csvs_checked": len(csvs),
        "anomalies": all_anomalies,
        "anomaly_count": len(all_anomalies),
        "fill_rate": fill_report,
    }

    # Étape 5 de #10329 : scan out-of-scope (option --report-out-of-scope).
    # Ce scan n'est PAS bloquant (exit code inchangé) — c'est un signal
    # diagnostique : les notebooks FR jamais indexés dans un CSV apparaissent
    # ici, ce qui signifie qu'aucun T1 incrémental ne les a vus passer (créés
    # hors trigger push, ou série non couverte par un CSV).
    if args.report_out_of_scope:
        notebooks_root = args.notebooks_root or (repo_root / "MyIA.AI.Notebooks")
        # Normalisation : les chemins scannés sont relatifs à ``notebooks_root``,
        # mais les consommateurs (dashboard, audit) s'attendent à des chemins
        # relatifs au repo root. On préfixe.
        if notebooks_root.is_absolute():
            try:
                rel_root = notebooks_root.relative_to(repo_root).as_posix()
            except ValueError:
                rel_root = None
        else:
            rel_root = notebooks_root.as_posix()
        # Bug #4208 (mesuré 2026-10-22) : ``find_out_of_scope_notebooks``
        # compare ses chemins (relatifs à ``notebooks_root``) contre
        # ``known_notebooks`` (relatifs au repo root). Sans alignement, la
        # comparaison ne matche jamais et TOUT pivot FR était rapporté
        # MISSING_FROM_CSV — 1591/1591 sur main@5d177839f90b, chiffre
        # structurellement inutilisable. On retire le préfixe de ``known``
        # AVANT l'appel (le docstring de la fonction délègue déjà cette mise
        # en correspondance au caller).
        prefix = f"{rel_root}/" if rel_root and rel_root not in (".", "") else ""
        known_rel = {
            p[len(prefix):] if prefix and p.startswith(prefix) else p
            for p in known_notebooks
        }
        oos = find_out_of_scope_notebooks(notebooks_root, known_rel)
        if prefix:
            for entry in oos:
                entry["notebook"] = f"{rel_root}/{entry['notebook']}"
        report["out_of_scope"] = oos
        report["out_of_scope_count"] = len(oos)

    payload = json.dumps(report, ensure_ascii=False, indent=2)
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(payload, encoding="utf-8")
        print(f"JSON : rapport ecrit dans {args.json_out}", file=sys.stderr)
    elif not args.no_json:
        print(payload)

    # Signal honnête stderr : le taux de remplissage à côté du compte de drift,
    # pour qu'un SRC_DRIFT=0 sur une table 0% traduite ne se lise plus comme
    # « à jour » (discipline #6949 : compteur nu se périmé ; avec dénominateur,
    # se contredit tout seul).
    if global_fill[PIVOT_LANG]["total"]:
        print(_format_fill_line(global_fill), file=sys.stderr)

    if not all_anomalies:
        print(f"OK : {len(csvs)} CSV vérifié(s), 0 drift.", file=sys.stderr)
        if args.report_out_of_scope and report.get("out_of_scope_count", 0) > 0:
            print(
                f"  -> {report['out_of_scope_count']} notebook(s) FR hors-périmètre "
                f"(MISSING_FROM_CSV). Pas de blocage mais signal d'attention.",
                file=sys.stderr,
            )
        return 0

    # Regroupement par verdict pour le rapport stderr.
    from collections import Counter

    by_verdict = Counter(a["verdict"] for a in all_anomalies)
    summary = ", ".join(f"{v}={n}" for v, n in by_verdict.items())
    print(f"DRIFT DETECTE ({len(all_anomalies)} anomalie(s) sur {len(csvs)} CSV) : {summary}", file=sys.stderr)
    for a in all_anomalies[:20]:
        print(
            f"  [{a['verdict']}] {a.get('notebook', '?')} cell={a.get('cell_id', '?')[:10]}"
            f"{(' lang=' + a['lang']) if 'lang' in a else ''} : {a['detail']}",
            file=sys.stderr,
        )
    if len(all_anomalies) > 20:
        if args.no_json or args.json_out is not None:
            print(
                f"  ... et {len(all_anomalies) - 20} autres "
                f"(resume limite aux 20 premieres lignes ; rapport JSON "
                f"{'non demande (--no-json)' if args.no_json else 'ecrit dans ' + str(args.json_out)}).",
                file=sys.stderr,
            )
        else:
            print(f"  ... et {len(all_anomalies) - 20} autres (voir JSON stdout).", file=sys.stderr)

    return 0 if args.check else 1


if __name__ == "__main__":
    sys.exit(main())
