#!/usr/bin/env python3
"""Extract notebook cells into the translation-sync CSV (Epic #4957 / #1650).

Implements the T1 deliverable of issue #4957 : produire le CSV initial (langue pivot)
pour une série de notebooks, avec les hashes bidirectionnels qui rendent la
désynchronisation détectable mécaniquement (cf. check_translation_sync.py, T2).

Schéma CSV (ratifié #4957 §1) :

    notebook    chemin relatif du notebook source (langue pivot)
    cell_id     id nbformat stable de la cellule
    cell_type   markdown | code  (code -> seuls les commentaires sont traduits)
    src_lang    langue pivot de la cellule (normalement fr, cf. #1650 Phase 0.5)
    src_hash    hash du texte source au moment de la dernière synchro
    text_fr ... une colonne par langue vivante côté Argumentum
    hash_<lang> hash du texte déposé dans le notebook xxx_<lang>.ipynb à la dernière synchro

En extraction initiale (T1), seule la colonne pivot est remplie ; les colonnes des
autres langues sont vides (remplies par le moteur Argumentum lors de la resync, T3).

Usage :
    python scripts/translation/extract_cells_to_csv.py <notebook.ipynb | dir/> [-o CSV]
    python scripts/translation/extract_cells_to_csv.py MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/

    # Mode --update : met à jour un CSV EXISTANT pour les notebooks donnés, sans
    # écraser les autres entrées ni perdre les colonnes remplies par T3 (moteur
    # Argumentum : text_en, hash_en, ...). Les colonnes cibles non-pivot sont
    # préservées verbatim si la ligne (notebook, cell_id) existe déjà.
    python scripts/translation/extract_cells_to_csv.py notebook.ipynb --update existing.csv

Le CSV est écrit par défaut sur stdout (rediriger vers translations/<famille>/<série>.csv).
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import re
import sys
from pathlib import Path, PurePosixPath

# Langues vivantes côté Argumentum (8 langues, #4957 §1).
# Le pivot (fr en Phase 0.5) est la source ; les autres sont cibles de traduction.
# L'univers ordonné des cibles vient de la source unique ``check_perimeter`` (#10109).
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_perimeter import PIVOT_LANG, TARGET_LANGS  # noqa: E402

# Colonnes du CSV, dans l'ordre ratifié #4957 §1.
COLUMNS = ["notebook", "cell_id", "cell_type", "src_lang", "src_hash"]
COLUMNS += [f"text_{lang}" for lang in [PIVOT_LANG] + TARGET_LANGS]
COLUMNS += [f"hash_{lang}" for lang in [PIVOT_LANG] + TARGET_LANGS]
# src_hash_<lang> (#20836) : trace par langue cible du ``src_hash`` sur lequel
# la traduction a été faite. Posée par T3 (translate_csv.py) au moment de la
# traduction. Lue par T2 (check_translation_sync.py) pour distinguer
# ``IN_SYNC`` (traduction à jour) de ``STALE_TRAD`` (traduction cohérente avec
# son notebook mais datant d'un ancien source — voir verdict STALE_TRAD
# ajouté dans le module T2).
# Quand T1 --update change ``src_hash`` (le pivot), ces colonnes sont préservées
# verbatim — comme ``text_<lang>`` et ``hash_<lang>`` — pour qu'une retraduction
# future sache qu'elle doit traiter la cible. Pour les lignes nouvelles et les
# langues cibles non encore traduites, la valeur est vide.
COLUMNS += [f"src_hash_{lang}" for lang in TARGET_LANGS]
# translate_policy (#10326): per-row translation policy declared on the source
# notebook cell (metadata) and carried through the pipeline. Empty = default
# (translate if target empty or drifted); ``verbatim`` = never translate (the
# source FR is the deliverable for every lang -- literary citation, idiomatic
# example, prompt to reproduce -- so no LLM call). T1 reads it from
# ``cell.metadata.translate`` (tranche 2) and writes it into the CSV; T3
# honors it (see translate_csv.py VERBATIM_POLICY). Trailing column pour
# rester rétro-compatible avec les CSV legacy (DictReader fill missing avec
# ``""`` via load_existing_csv.setdefault).
COLUMNS += ["translate_policy"]


def normalize(text: str) -> str:
    """Normalise le texte d'une cellule avant hash.

    On strip l'indentation de fin de ligne et les lignes vides de tête/queue pour
    qu'une édition cosmétique (espace en fin de ligne, newline terminal) ne déclenche
    pas un faux drift. Le contenu sémantique est préservé.
    """
    lines = [line.rstrip() for line in text.splitlines()]
    return "\n".join(lines).strip("\n")


def cell_hash(text: str) -> str:
    """Hash sha256 (16 hex chars) du texte normalisé.

    16 hex = 64 bits, largement suffisant pour du drift-detection intradépôt
    (birthday bound à ~4e9 cellules).
    """
    return hashlib.sha256(normalize(text).encode("utf-8")).hexdigest()[:16]


def _scrub_machine_paths(text: str) -> str:
    """Neutralise un chemin machine absolu ``/home/<user>`` dans le texte.

    Un carnet de ``main`` peut porter, dans une cellule **prose**, un chemin
    d'accueil local concret (ex. ``/home/jesse/...``) recopie lors d'une
    re-execution ; le déposé verbatim du pivot ``text_fr`` propagerait
    l'identité machine dans le CSV committé. On masque l'identifiant
    (``/home/<user>`` -> ``<USER_HOME>``) en préservant le reste du chemin.

    Scope borné : ne réécrit QUE les segments littéraux ``[\\w.-]+`` — un
    placeholder déjà en place (``/home/<user>``, ``/home/{var}``) n'est PAS
    touché (``<`` et ``{`` sont hors classe), et l'appelant n'applique ce
    scrub qu'aux cellules **markdown** : une cellule **code** qui construit un
    chemin (f-string ``f"/home/{user}"/...``) est du code légitime, pas une
    fuite. Doit rester byte-identique au scrub de ``check_translation_sync.py``
    (T2) pour que le hash pivot et le hash courant coïncident (SRC_DRIFT /
    PIVOT_HASH_MISMATCH).
    """
    return re.sub(r"/home/[\w.-]+", "<USER_HOME>", text)


def _read_translate_policy(cell: dict) -> str:
    """Lit la politique de traduction déclarée dans ``cell.metadata``.

    Convention (#10326, tranche 2) : la politique vit dans ``cell.metadata.translate``
    du notebook source — pas dans le CSV dérivé — pour survivre aux régénérations
    T1. Une seule valeur reconnue à ce jour : ``"verbatim"`` (texte source
    préservé, jamais traduit). Toute autre valeur (clé absente, valeur vide,
    autre chaîne) = politique par défaut (traduire si cible vide ou driftée).

    Le design accepte délibérément des valeurs inconnues (cf test
    ``test_extract_unknown_policy_value_falls_back_to_default``) : ajouter une
    nouvelle politique ne casse pas les anciens extractions. T3 et T4 sont
    responsables de la sémantique exacte — T1 ne fait que transporter le
    marqueur.
    """
    meta = cell.get("metadata") or {}
    policy = meta.get("translate")
    if not isinstance(policy, str):
        return ""
    return policy.strip()


def extract_notebook(nb_path: Path, repo_root: Path, src_lang: str) -> list[dict]:
    """Extrait les cellules d'un notebook en lignes CSV.

    Saute les cellules sans id nbformat stable (cell_id vide = non traduisible de
    façon fiable). Les cellules vides sont incluses (leur texte peut être traduit).

    Chaque cellule peut porter une **politique de traduction** déclarée dans
    ``cell.metadata.translate`` (#10326, tranche 2) — ex. ``"verbatim"`` pour les
    citations Hugo de ``FT-02-QLoRA-Quantization``. La politique est recopiée
    dans la colonne CSV ``translate_policy`` et propagée à T3 (qui honore
    ``verbatim`` court-circuitant l'éligibilité) puis à T4 (qui rend ``text_fr``
    inchangé pour les cellules verbatim). Défaut : ``""`` = traduire.
    """
    rows = []
    try:
        nb = json.loads(nb_path.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, UnicodeDecodeError) as exc:
        print(f"WARNING: {nb_path} ignoré (JSON illisible: {exc})", file=sys.stderr)
        return rows

    rel = nb_path.relative_to(repo_root).as_posix()
    for cell in nb.get("cells", []):
        cell_id = cell.get("id")
        if not cell_id:
            # Pas d'id stable = on ne peut pas suivre la cellule à travers les éditions.
            continue
        cell_type = cell.get("cell_type", "unknown")
        if cell_type not in ("markdown", "code"):
            continue
        text = "".join(cell.get("source", []))
        if cell_type == "markdown":
            # Un chemin machine absolu (/home/<user>) peut s'être glisse dans une
            # cellule prose lors d'une re-exec locale ; on le masque avant de
            # déposer le pivot (hash ET texte) pour ne pas propager l'identité
            # machine dans le CSV committé. Cellules code : jamais scrubbé.
            text = _scrub_machine_paths(text)
        row = {col: "" for col in COLUMNS}
        row["notebook"] = rel
        row["cell_id"] = cell_id
        row["cell_type"] = cell_type
        row["src_lang"] = src_lang
        row["src_hash"] = cell_hash(text)
        row["translate_policy"] = _read_translate_policy(cell)
        # Pivot : on dépose le texte + son hash dans la colonne pivot. À l'extraction
        # initiale (T1) le pivot EST la source, donc hash_{src_lang} == src_hash par
        # construction (c'est intentionnel, pas une invariance à tester). Les vrais
        # invariants sont : (a) déterminisme byte-identique sur re-run, (b) en T2,
        # hash_{src_lang} != hash_{autre_lang} quand les textes diffèrent.
        row[f"text_{src_lang}"] = text
        row[f"hash_{src_lang}"] = row["src_hash"]
        rows.append(row)
    return rows


# Rendus T4 vivant a cote de la source FR (ex. ``01-1-..._en.ipynb``) : ce ne
# sont PAS des sources -- les re-extraire pollue le CSV pivot de lignes miroir
# que chaque refresh re-surcharge (mesure c.1495, tranche Image 01-Foundation :
# 67 lignes ``_en`` ajoutees au deuxieme refresh). Les langues = colonnes
# ``text_<lang>`` du schema CSV (#4957 par. 1). Meme garde ``endswith`` que
# ``_output``/``_agent`` : un stem legitime finissant par ``_en`` n'existe pas
# dans ce depot (le FR est la source par convention, sans suffixe).
_RENDER_SUFFIXES = (
    "_en.ipynb", "_es.ipynb", "_ar.ipynb", "_fa.ipynb",
    "_zh.ipynb", "_ru.ipynb", "_pt.ipynb",
)


def iter_notebooks(targets: list[Path]) -> list[Path]:
    """Résout une liste de chemins (notebooks .ipynb et/ou répertoires) en
    liste triée et dédupliquée de notebooks.

    Exclut les artefacts `_output.ipynb` (sorties Papermill), les variantes
    `_agent.ipynb` (auto-générées, hors périmètre traduction) et les rendus
    ``_<lang>.ipynb`` (T4, régénérés depuis le CSV -- les extraire comme
    source créerait des lignes miroir). On utilise `endswith` (et non un
    substring `in`) pour ne pas exclure par erreur un notebook légitime
    comme `foo_output.ipynb`.
    """
    seen: set[Path] = set()
    out: list[Path] = []
    for target in targets:
        if target.is_file():
            if target not in seen:
                seen.add(target)
                out.append(target)
        elif target.is_dir():
            for p in sorted(target.rglob("*.ipynb")):
                if p in seen:
                    continue
                if p.name.endswith("_output.ipynb") or p.name.endswith("_agent.ipynb"):
                    continue
                if p.name.endswith(_RENDER_SUFFIXES):
                    continue
                seen.add(p)
                out.append(p)
        else:
            print(f"WARNING : {target} introuvable, ignoré.", file=sys.stderr)
    return out


def load_existing_csv(csv_path: Path) -> list[dict]:
    """Charge un CSV existant en liste de dicts (préserve l'ordre des lignes).

    Le CSV doit employer le schéma ratifié (#4957 §1). Si une ligne n'a pas
    toutes les colonnes (CSV créé par une version antérieure du script), les
    clés manquantes sont remplies avec la chaîne vide pour rester compatible
    avec DictWriter.
    """
    with csv_path.open(encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        rows = []
        for row in reader:
            for col in COLUMNS:
                row.setdefault(col, "")
            rows.append(row)
    return rows


CORPUS_ROOT = "MyIA.AI.Notebooks"


def derive_series_bound(
    notebook_paths: list[str],
) -> tuple[tuple[str, ...] | None, list[tuple[str, int]]]:
    """Dérive la racine de série d'un CSV à partir des carnets qu'il référence.

    Descend depuis la racine du dépôt le long de l'unique groupe d'enfants qui
    porte des lignes, et s'arrête au **premier nœud où deux groupes distincts
    apparaissent**. Ce nœud est l'ancêtre commun le plus profond de tous les
    carnets du CSV : il couvre donc, par construction, chacun de leurs
    répertoires — une série propre ne perd aucune clé (témoin négatif).

    Le défaut fermé en #21514 venait d'une autre dérivation : la borne était
    l'**union des répertoires parents trouvés dans le CSV**. Un CSV déjà
    contaminé par un run antérieur héritait donc de la contamination comme
    borne, et le run suivant l'élargissait encore — la contamination se
    perpétuait au lieu d'être bornée. Ici un CSV contaminé fait diverger la
    descente en haut de l'arbre, et l'appelant **échoue fermé** au lieu de
    scanner : c'est `iit.csv` (IIT 2840 lignes, puis GenAI, ML et
    InformationCalcul) qui a servi de contrôle positif.

    Args:
        notebook_paths: chemins POSIX relatifs au dépôt, tels que portés par
            la colonne ``notebook`` du CSV.

    Returns:
        ``(bound_parts, competitors)``. ``bound_parts`` est le chemin de la
        racine de série découpé en segments (``None`` si aucune ligne
        exploitable). ``competitors`` liste les ``(segment, nb_lignes)`` du
        nœud d'arrêt, du plus lourd au plus léger — c'est ce que le message
        d'échec nomme.
    """
    dirs = [
        PurePosixPath(p).parent.parts
        for p in notebook_paths
        if p
    ]
    if not dirs:
        return None, []

    node: tuple[str, ...] = ()
    while True:
        groups: dict[str, int] = {}
        for parts in dirs:
            if parts[: len(node)] != node:
                continue
            if len(parts) == len(node):
                groups["."] = groups.get(".", 0) + 1
            else:
                seg = parts[len(node)]
                groups[seg] = groups.get(seg, 0) + 1
        if len(groups) != 1:
            return node, sorted(groups.items(), key=lambda kv: (-kv[1], kv[0]))
        (only,) = groups
        if only == ".":
            # Toutes les lignes sont directement dans ``node`` : aucune
            # descente supplémentaire n'est possible. Si ``node`` est la racine
            # du dépôt, c'est qu'aucune ligne ne porte de répertoire parent —
            # il n'y a donc AUCUNE borne dérivable (l'appelant replie sur
            # l'input CLI, comportement documenté et pinné par
            # test_full_mode_falls_back_to_cli_input_without_derivable_bound).
            if not node:
                return None, [(".", groups["."])]
            return node, [(".", groups["."])]
        node = node + (only,)


def update_existing_csv(
    existing_rows: list[dict],
    fresh_rows: list[dict],
    target_notebooks: set[str] | None,
) -> tuple[list[dict], dict]:
    """Met à jour les lignes existantes pour les notebooks cibles, sans toucher
    aux autres entrées du CSV.

    Stratégie :
    - Indexation par (notebook, cell_id) -> ligne existante.
    - Pour chaque ligne fraîche du/des notebooks cibles, on update les champs
      pivot (`src_hash`, `text_fr`, `hash_fr`, `cell_type` au cas où il aurait
      changé). Les autres colonnes (text_en, hash_en, ..., src_hash_en,
      src_hash_es, ...) sont **préservées** si la ligne existait déjà — c'est
      crucial : T3 (moteur Argumentum) aura pu déposer des traductions qu'on
      ne veut PAS écraser. La trace `src_hash_<lang>` (#20836) doit aussi
      être préservée pour que `STALE_TRAD` puisse signaler les traductions
      qui datent d'un source antérieur.
    - Si une cellule fraîche n'a pas de ligne correspondante, on **append** en
      fin (cas légitime : nouvelle cellule ajoutée au notebook depuis la
      dernière extraction).
    - Les lignes existantes pour des notebooks HORS cible sont conservées
      verbatim (octet pour octet sur les champs texte).
    - Les lignes existantes pour les notebooks cibles qui n'ont PAS de
      cellule fraîche correspondante sont **conservées** aussi (cellule
      supprimée -> ORPHAN_ROW ; le check_translation_sync.py le signalera,
      on ne détruit pas la ligne sans décision humaine).

    Le rapport `stats` est calculé en **pré-update** (vrai diff contre l'état
    initial du CSV) pour donner une lecture actionable : "12 lignes ont
    effectivement changé de src_hash" plutôt que "0 ligne modifiée" après le
    passage qui les a justement toutes mises à jour.

    Returns (rows_updated, stats) où stats détaille :
      updated     : nb de lignes existantes dont au moins un champ pivot a
                    effectivement changé (calculé en pré-update)
      unchanged   : nb de lignes cibles déjà in-sync (cas idem-pas-de-diff)
      appended    : nb de nouvelles lignes ajoutées en fin
      kept_other  : nb de lignes d'autres notebooks conservées verbatim
      kept_orphan : nb de lignes cibles dont la cellule n'a pas été
                    retrouvée dans le notebook
    """
    # Index existant par (notebook, cell_id) -> position dans la liste
    index: dict[tuple[str, str], int] = {}
    for i, row in enumerate(existing_rows):
        key = (row.get("notebook", ""), row.get("cell_id", ""))
        if key not in index:
            # En cas de doublon (ne devrait pas arriver avec un CSV propre),
            # on garde la première occurrence.
            index[key] = i

    # Champs pivot : toute mutation dans le notebook source DOIT se propager
    # dans le CSV à l'extraction suivante (sans attendre T3).
    # ``translate_policy`` (#10326) rejoint le groupe : un auteur qui ajoute
    # ``metadata.translate = "verbatim"`` dans le notebook veut voir la
    # politique prendre effet immédiatement, pas rester cachée derrière un
    # ``""`` legacy. Les colonnes cibles T3 (text_en, hash_en, ...) restent
    # quant à elles préservées entre deux extractions.
    PIVOT_COLS = (
        "src_lang", "src_hash", "text_fr", "hash_fr", "cell_type",
        "translate_policy",
    )

    # 1) Calculer le diff en PRÉ-update (avant de muter existing_rows).
    pre_updated = 0
    pre_unchanged = 0
    for fresh in fresh_rows:
        key = (fresh["notebook"], fresh["cell_id"])
        if key in index:
            existing = existing_rows[index[key]]
            if any(existing.get(c) != fresh[c] for c in PIVOT_COLS):
                pre_updated += 1
            else:
                pre_unchanged += 1

    # 2) Appliquer les updates (mute existing_rows in place).
    fresh_keys: set[tuple[str, str]] = set()
    appended = 0
    for fresh in fresh_rows:
        key = (fresh["notebook"], fresh["cell_id"])
        fresh_keys.add(key)
        if key in index:
            existing = existing_rows[index[key]]
            for pivot_col in PIVOT_COLS:
                if existing.get(pivot_col) != fresh[pivot_col]:
                    existing[pivot_col] = fresh[pivot_col]
        else:
            existing_rows.append(fresh)
            appended += 1

    # 3) Compteurs finaux (post-update).
    # target_notebooks=None (mode --full, #10329 etape 2) : on considere
    # toutes les lignes comme cibles. kept_orphan = toute ligne existante
    # qui n'a pas de cellule correspondante dans le scan courant.
    if target_notebooks is None:
        kept_orphan = sum(
            1
            for r in existing_rows
            if (r.get("notebook", ""), r.get("cell_id", "")) not in fresh_keys
        )
        kept_other = 0
    else:
        kept_orphan = sum(
            1
            for r in existing_rows
            if r.get("notebook") in target_notebooks
            and (r.get("notebook", ""), r.get("cell_id", "")) not in fresh_keys
        )
        kept_other = sum(
            1 for r in existing_rows if r.get("notebook") not in target_notebooks
        )

    stats = {
        "updated": pre_updated,
        "unchanged": pre_unchanged,
        "appended": appended,
        "kept_other": kept_other,
        "kept_orphan": kept_orphan,
    }
    return existing_rows, stats


def write_csv(rows: list[dict], output: Path | None) -> str:
    """Écrit les lignes au format CSV. Retourne le sink pour le rapport stderr.

    Politique d'encodage/newlines (cf L268 — LF-only strict dépôt) :
    - `newline=""` est l'invariant CSV (laissée à csv.writer) MAIS on interdit
      ensuite tout `\r` dans le flux final. `csv.writer` écrit `\r\n` sur
      toute plateforme (cf doc Python) → on convertit en `\n` APRÈS écriture
      pour garantir LF-only. Le quoting CSV échappe les `"` mais PAS les
      fins de ligne : la conversion normalise donc aussi les `\r\n`/`\r` à
      l'intérieur des champs (vérifié empiriquement, 0 CR survivant).
    - stdout passe par `sys.stdout.reconfigure` (Python 3.7+) plutôt qu'un
      binaire intermédiaire, ce qui préserve le rendu côté utilisateur.
    """
    sink_path: object = None
    if output is None:
        # Mode stdout : on essaie de forcer LF si possible.
        try:
            sys.stdout.reconfigure(newline="\n")  # type: ignore[attr-defined]
        except (AttributeError, ValueError):
            pass
        out: object = sys.stdout
        sink = "stdout"
    else:
        output.parent.mkdir(parents=True, exist_ok=True)
        # Binaire pour pouvoir normaliser LF après écriture (cf politique ci-dessus).
        out = output.open("wb")
        sink_path = output
        sink = str(output)

    try:
        # Encodage en utf-8 sans BOM côté fichier (BOM casserait les parseurs CSV).
        text_buf = io.StringIO()
        writer = csv.DictWriter(text_buf, fieldnames=COLUMNS, quoting=csv.QUOTE_MINIMAL)
        writer.writeheader()
        writer.writerows(rows)
        text = text_buf.getvalue()
        # Convertit les fins de ligne en LF uniquement (politique dépôt L268).
        text_lf = text.replace("\r\n", "\n").replace("\r", "\n")
        if sink_path is not None:
            out.write(text_lf.encode("utf-8"))
        else:
            out.write(text_lf)
    finally:
        if sink_path is not None:
            out.close()  # type: ignore[attr-defined]
        else:
            try:
                sys.stdout.reconfigure(newline=None)  # type: ignore[attr-defined]
            except (AttributeError, ValueError):
                pass
    return sink


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Extrait les cellules de notebooks vers le CSV de synchro traduction (#4957)."
    )
    parser.add_argument(
        "input",
        type=Path,
        nargs="+",
        help="Un ou plusieurs chemins : notebook .ipynb ou répertoire de série "
        "(extraction récursive).",
    )
    parser.add_argument(
        "-o", "--output", type=Path, default=None, help="Fichier CSV de sortie (défaut : stdout)."
    )
    parser.add_argument(
        "--src-lang",
        default=PIVOT_LANG,
        choices=[PIVOT_LANG] + TARGET_LANGS,
        help=f"Langue pivot des notebooks source (défaut : {PIVOT_LANG}).",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=None,
        help="Racine du dépôt pour calculer les chemins relatifs (défaut : cwd).",
    )
    parser.add_argument(
        "--update",
        type=Path,
        default=None,
        metavar="CSV",
        help="Met à jour un CSV existant au lieu d'écraser : préserve les lignes "
        "d'autres notebooks et les colonnes cibles (text_en/hash_en/...) remplies "
        "par T3. Les champs pivot (src_hash, text_fr, hash_fr, src_lang, cell_type) "
        "sont rafraîchis pour les notebooks donnés en input.",
    )
    parser.add_argument(
        "--full",
        action="store_true",
        help="Mode plein périmètre (étape 2 #10329). Quand combiné avec --update, "
        "rafraîchit TOUS les notebooks référencés dans le CSV, même ceux dont la "
        "dernière modif git est antérieure au dernier run. Le scan est BORNÉ à la "
        "RACINE DE SÉRIE du CSV, dérivée de ses lignes (#21514, durci #21490) : "
        "tout nouveau notebook FR trouvé là est appendé, mais aucun notebook d'une "
        "autre série ne l'est. Si les lignes du CSV divergent en haut de l'arbre "
        "(CSV contaminé par un run antérieur), le run ÉCHOUE FERMÉ en nommant les "
        "séries concurrentes, au lieu de scanner un corpus trop large. Les chemins "
        "passés en input ne servent que de repli, quand aucune borne n'est "
        "dérivable du CSV. Sans --full, seuls les notebooks passés en input sont "
        "rafraîchis.",
    )
    parser.add_argument(
        "--series-dir",
        type=Path,
        action="append",
        default=None,
        metavar="DIR",
        help="Déclare explicitement la racine de série du CSV, en remplacement de "
        "la borne dérivée de ses lignes (répétable). À n'employer que pour un CSV "
        "dont la contamination est assumée le temps de sa régénération : la borne "
        "déclarée est la seule scannée, et les lignes du CSV qui tombent en dehors "
        "sont listées sur stderr. Sans cette option, la borne est dérivée "
        "(comportement par défaut).",
    )
    args = parser.parse_args()

    # `input` est une liste (nargs="+"). On accepte des chemins individuels ou
    # des répertoires (récursif). Les chemins inexistants sont écartés du
    # traitement mais LISTÉS en warning (#21006 : l'écart silencieux a masqué
    # des invocations aux chemins pollués — seuls les compteurs restaient, et
    # un traitement partiel se lisait comme un traitement complet). Le run
    # échoue (exit 2) si AUCUN input n'est valide.
    dropped_inputs = [p for p in args.input if not p.exists()]
    if dropped_inputs:
        print(
            "WARNING : input(s) inexistant(s), écarté(s) du traitement : "
            + ", ".join(str(p) for p in dropped_inputs),
            file=sys.stderr,
        )
    existing_inputs = [p for p in args.input if p.exists()]
    if not existing_inputs:
        print(f"ERROR : aucun chemin d'input valide (reçus : {args.input}).", file=sys.stderr)
        return 2

    # Mode --full : on élargit la zone de scan pour rafraîchir TOUS les
    # notebooks FR référencés (étape 2 de #10329). Sans --full, seul `input`
    # est scanné (mode incrémental = comportement historique, post-#4957).
    repo_root = (args.repo_root or Path.cwd()).resolve()
    if args.full and args.update is not None:
        # La borne du scan --full est la RACINE DE SÉRIE du CSV (#21514) — et
        # non plus l'union des répertoires parents de ses lignes. Cette union
        # se perpétuait : un CSV contaminé par un run antérieur portait la
        # contamination dans sa propre borne, et le run suivant l'élargissait
        # encore. Mesuré sur iit.csv (#21490) : il absorbait complexity,
        # ml-datascience et genai/posttraining, d'où 8 565 clés en double
        # entre CSV (deux CSV sources pour une même cellule).
        existing_csv_rows = load_existing_csv(args.update)
        nb_paths = [row["notebook"] for row in existing_csv_rows if row["notebook"]]
        bounded_inputs: list[Path] = []

        if args.series_dir:
            # Borne DÉCLARÉE : elle seule est scannée. Les lignes du CSV qui
            # tombent dehors ne sont pas perdues (elles restent dans le CSV,
            # update_existing_csv les conserve verbatim) — elles ne sont
            # simplement plus des racines de scan, et on les nomme.
            for declared in args.series_dir:
                abs_d = declared if declared.is_absolute() else (repo_root / declared)
                abs_d = abs_d.resolve()
                if not abs_d.is_dir():
                    print(
                        f"ERROR : --series-dir déclaré introuvable : {declared} "
                        f"(résolu : {abs_d}). Rien n'a été scanné.",
                        file=sys.stderr,
                    )
                    return 2
                if abs_d not in bounded_inputs:
                    bounded_inputs.append(abs_d)
            outside = [
                p
                for p in nb_paths
                if not any(
                    b in (repo_root / p).resolve().parents or (repo_root / p).resolve() == b
                    for b in bounded_inputs
                )
            ]
            if outside:
                print(
                    f"NOTE : --series-dir déclaré ; {len(outside)} ligne(s) du "
                    "CSV hors de la borne déclarée ne sont pas scannées : "
                    + ", ".join(outside[:5])
                    + (" ..." if len(outside) > 5 else ""),
                    file=sys.stderr,
                )
        else:
            bound_parts, competitors = derive_series_bound(nb_paths)
            bound_rel = "/".join(bound_parts) if bound_parts else ""
            if bound_parts is not None and (bound_parts == () or bound_rel == CORPUS_ROOT):
                # Les lignes du CSV divergent en haut de l'arbre : le CSV est
                # contaminé (il référence des carnets d'autres séries). Scanner
                # l'ancêtre commun ferait absorber tout le corpus — c'est le
                # défaut de #21514 (compression.csv : 31 -> 49 978 lignes).
                # Échec fermé, et l'erreur NOMME les séries concurrentes.
                print(
                    f"ERROR : les lignes de {args.update.name} ne se rattachent "
                    "pas à une seule série ; leur ancêtre commun est "
                    f"{(bound_rel or 'la racine du dépôt')}, et elles se "
                    "répartissent entre "
                    + ", ".join(f"{seg} ({n} lignes)" for seg, n in competitors)
                    + ". Rien n'a été scanné. Ce CSV est contaminé : retirer les "
                    "lignes des séries étrangères (décision b) de #21490), ou "
                    "déclarer la série à scanner avec --series-dir.",
                    file=sys.stderr,
                )
                return 2
            if bound_parts:
                abs_bound = (repo_root / bound_rel).resolve()
                if not abs_bound.is_dir():
                    # #22212 : la borne EST dérivable, mais n'existe pas sur
                    # disque -- la série a été déplacée ou renommée. Replier sur
                    # l'input CLI ferait absorber tout le corpus par un CSV de
                    # série périmé : échec fermé, en nommant la borne.
                    print(
                        f"ERROR : la racine de série dérivée du CSV n'existe pas "
                        f"sur disque : {bound_rel} (racine : {repo_root}). Rien "
                        "n'a été scanné : replier sur l'input CLI ferait absorber "
                        "tout le corpus par ce CSV (#21514). Mettre à jour les "
                        "chemins 'notebook' du CSV (série déplacée ou renommée), "
                        "puis relancer.",
                        file=sys.stderr,
                    )
                    return 2
                bounded_inputs = [abs_bound]
            else:
                # Aucune ligne exploitable : le CSV ne porte aucun notebook, il
                # n'y a donc rien à borner. L'input CLI reste le repli documenté.
                print(
                    "NOTE : aucune borne dérivable de "
                    f"{args.update.name} (colonne 'notebook' vide) ; l'input CLI "
                    "sert de racine de scan.",
                    file=sys.stderr,
                )

        if bounded_inputs:
            def _covered_by_bound(p: Path) -> bool:
                # Un input égal à une borne, ou situé DESSOUS, voit ses carnets
                # scannés via cette borne : l'annoncer « ignoré » serait faux
                # (#21518). Seul un input hors de toute borne est réellement
                # écarté comme racine de scan.
                rp = p.resolve()
                return any(rp == b or b in rp.parents for b in bounded_inputs)

            unused_roots = [str(p) for p in existing_inputs if not _covered_by_bound(p)]
            if unused_roots:
                print(
                    "NOTE : scan --full borné aux répertoires de série du CSV ; "
                    "input(s) CLI non utilisé(s) comme racine de scan : "
                    + ", ".join(unused_roots)
                    + " (leurs carnets ne sont lus que s'ils tombent dans une borne)",
                    file=sys.stderr,
                )
            existing_inputs = bounded_inputs

    notebooks = iter_notebooks(existing_inputs)
    if not notebooks:
        print(f"ERROR : aucun notebook trouvé dans {existing_inputs}.", file=sys.stderr)
        return 2

    rows: list[dict] = []
    for nb in notebooks:
        rows.extend(extract_notebook(nb.resolve(), repo_root, args.src_lang))

    if not rows:
        print(f"WARNING : 0 cellules extraites de {len(notebooks)} notebook(s).", file=sys.stderr)
        return 1

    if args.update is not None:
        # Mode --update : on charge le CSV existant et on merge en préservant
        # les autres entrées / colonnes cibles.
        if not args.update.exists():
            print(f"ERROR : --update CSV introuvable : {args.update}", file=sys.stderr)
            return 2
        existing = load_existing_csv(args.update)
        # --full : on rafraîchit TOUTES les lignes du CSV existant (mode plein
        # périmètre #10329 etape 2), pas seulement celles des notebooks passés
        # en input. Sans --full, on cible uniquement les notebooks du scan
        # courant (= ceux dont le notebook est dans `rows`).
        if args.full:
            target_notebooks = None  # signal "tout rafraîchir"
        else:
            target_notebooks = {row["notebook"] for row in rows}
        updated_rows, stats = update_existing_csv(existing, rows, target_notebooks)
        sink = write_csv(updated_rows, args.update)
        print(
            f"OK (--update{' --full' if args.full else ''}) : "
            f"{stats['updated']} ligne(s) rafraîchie(s), "
            f"{stats['unchanged']} déjà in-sync, "
            f"{stats['appended']} ajoutée(s), "
            f"{stats['kept_orphan']} orpheline(s) "
            f"potentielle(s), {stats['kept_other']} ligne(s) d'autres notebooks "
            f"préservées -> {sink}",
            file=sys.stderr,
        )
        if stats["kept_orphan"] > 0:
            print(
                f"WARNING : {stats['kept_orphan']} ligne(s) du CSV cible n'ont "
                f"pas de cellule correspondante dans le notebook (cellules "
                f"supprimées ?). Le check_translation_sync.py les signalera en "
                f"ORPHAN_ROW.",
                file=sys.stderr,
            )
        return 0

    sink = write_csv(rows, args.output)
    print(
        f"OK : {len(rows)} cellules extraites de {len(notebooks)} notebook(s) -> {sink}",
        file=sys.stderr,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
