#!/usr/bin/env python3
"""Generate student learning paths (parcours) from the notebook catalog.

Reads COURSE_CATALOG.generated.json and filters notebooks into 5 pedagogical
paths, outputting structured markdown pages under docs/curriculum/.

Usage:
    python generate_parcours.py                       # Generate all parcours
    python generate_parcours.py --check               # Verify coverage
    python generate_parcours.py --parcours ia-classique  # Single path
    python generate_parcours.py --dry-run             # Preview without writing
    python generate_parcours.py --manifest branches.json --branch search --accretion csp

Composition manifest (explicit catalog paths, no automatic numbering inference):
    {"branches": [{"id": "search", "notebooks": ["Search/Part1/Search-1.ipynb"]}],
     "accretions": [{"id": "csp", "branch": "search",
                     "notebooks": ["Search/Part2/CSP-1.ipynb"]}]}
    Each group may specify "prerequisites": ["another-selected-id"]. Composition
    writes JSON to stdout and never modifies the five generated curriculum pages.

Parcours definitions:
    ia-classique    — Search/CSP/Sudoku + heuristics + classical algorithms
    ia-symbolique   — Lean/Tweety/SemanticWeb/Planning/SmartContracts
    genai           — GenAI Image/Audio/Video/Text + Vibe-Coding
    trading         — QuantConnect + ML training + Probas
    recherche       — Probas (Infer/Pyro) + IIT + RL + advanced topics
"""

import argparse
import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path
from urllib.parse import quote

from generate_catalog import (
    EXCLUDE_ALWAYS,
    EXCLUDE_PEDAGOGICAL,
    code_source_sha,
    extract_title,
    truncate_at_word,
)

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
CATALOG_PATH = REPO_ROOT / "COURSE_CATALOG.generated.json"
PARCOURS_DIR = REPO_ROOT / "docs" / "curriculum"

# Ancre de code d'un carnet sans aucune cellule de code : deux carnets
# purement markdown partageraient ce digest, il ne prouve aucune identite.
_EMPTY_CODE_SHA = hashlib.sha256(b"").hexdigest()

# Fail-closed (#15882): docs/curriculum/ mixes generated pages (ids of the
# PARCOURS dict, rewritten daily by catalog-cron.yml) with manual pages, and
# nothing in the name tells them apart. A target that exists WITHOUT this
# marker in its opening lines is presumed manual and must never be
# overwritten -- the regen refuses instead. The scan window is limited to the
# head of the file: generated pages carry the marker as their opening comment
# block, and a manual page quoting the phrase mid-body must not opt in by
# accident.
GENERATED_MARKER = "FICHIER GENERE"
GENERATED_MARKER_SCAN_LINES = 15

PARCOURS = {
    "ia-classique": {
        "title": "IA Classique",
        "subtitle": "Recherche, CSP et résolution de problèmes",
        "description": (
            "Algorithmes de recherche classique, satisfaction de contraintes (CSP), "
            "résolution de Sudoku, planification classique. De A* aux heuristiques "
            "avancées, en passant par les solveurs SAT/SMT."
        ),
        "series": ["Search", "Sudoku"],
        "sous_series_keywords": ["CSP", "Classical", "SAT"],
        "maturity_filter": ["PRODUCTION", "BETA"],
        "icon": "search",
    },
    "ia-symbolique": {
        "title": "IA Symbolique",
        "subtitle": "Preuves formelles, logique et planification",
        "description": (
            "Preuves formelles en Lean 4, logique probabiliste avec Tweety, "
            "web sémantique, planification classique et avancée, contrats intelligents. "
            "Du raisonnement déductif à la vérification formelle."
        ),
        "series": ["SymbolicAI"],
        # Serie deplacee sous une autre racine (#17417 geste B) : ses carnets
        # gardent leur matiere mais changent de serie racine ("ML"). Le
        # parcours les suit par leur sous-serie, pas par leur racine.
        "sub_series": ["ML/ApprentissageSymbolique"],
        "maturity_filter": ["PRODUCTION", "BETA", "ALPHA"],
        "icon": "symbolic",
    },
    "genai": {
        "title": "GenAI Multimodale",
        "subtitle": "Génération d'images, audio, vidéo et texte",
        "description": (
            "Génération d'images (DALL-E, Stable Diffusion, Qwen, ComfyUI), "
            "synthèse vocale, génération musicale, vidéo, et orchestration de modèles. "
            "Inclut les workflows Vibe-Coding et les pipelines de production."
        ),
        "series": ["GenAI"],
        "maturity_filter": ["PRODUCTION", "BETA", "ALPHA"],
        "icon": "genai",
    },
    "trading": {
        "title": "Trading Algorithmique",
        "subtitle": "QuantConnect, ML appliqué et probabilités",
        "description": (
            "Stratégies de trading algorithmique avec QuantConnect, pipeline ML "
            "(Transformer, DQN, LSTM), indicateurs techniques avancés, et modèles "
            "probabilistes. Du backtesting basique au reinforcement learning."
        ),
        "series": ["QuantConnect", "ML", "Probas"],
        # "ML" est une racine large : les sous-series deplacees sous ML par
        # #17417 (gestes A et B) appartiennent a d'autres parcours et ne sont
        # pas du trading.
        "excluded_sub_series": [
            "ML/ApprentissageParRenforcement",
            "ML/ApprentissageSymbolique",
        ],
        "maturity_filter": ["PRODUCTION", "BETA", "ALPHA"],
        "icon": "trading",
    },
    "recherche": {
        "title": "Recherche Avancée",
        "subtitle": "Inférence probabiliste, IIT et RL avancée",
        "description": (
            "Inférence probabiliste (Infer.NET, Pyro, PyMC), théorie de l'information "
            "intégrée (IIT), reinforcement learning avancé, théorie des jeux "
            "(OpenSpiel). Pour étudiants en master/recherche."
        ),
        # "RL" reste listee tant que le catalogue peut preceder le deplacement
        # (#17417 geste A) : une entree encore assise sur "RL/" reste dans le
        # parcours. Une fois le catalogue regenere, la sous-serie prend le
        # relais.
        "series": ["Probas", "IIT", "RL", "GameTheory"],
        "sub_series": ["ML/ApprentissageParRenforcement"],
        # #34557 : SignalProcessing vit sous SciencesCalcul/Informatique/ ;
        # la cle de deux segments `SciencesCalcul/Informatique` attirerait
        # aussi Complexity, Compression, Automata, InformationTheory et
        # Cryptography. La sous-serie imbriquee est donc rattachee par
        # prefixe de repertoire complet, les autres sous-series Informatique
        # restant exclues.
        "nested_sub_series": ["SciencesCalcul/Informatique/SignalProcessing"],
        "maturity_filter": ["PRODUCTION", "BETA", "ALPHA"],
        "icon": "research",
    },
}

# Les seances jouables. Elles ne sont pas des carnets : ni le catalogue ni le
# filtrage de parcours ne les voient, et sans ce registre la page
# `docs/curriculum/recherche.md` ne peut pas lesmentionner (#35767).
#
# La liste est EXPLICITE : une page de parcours ne decouvre pas le disque, et
# un fichier absent ne doit pas produire un lien mort dans une page regeneree
# chaque jour. Une entree dont le fichier manque est donc omise de la page.
SEANCES = {
    "recherche": [
        {
            "titre": "Un bon score, deux histoires",
            "duree": "90 minutes",
            "href": "seances/un-bon-score-deux-histoires.md",
            "etudiant": "seances/un-bon-score-deux-histoires-etudiant.md",
        },
    ],
}



def _carries_generated_marker(path: Path) -> bool:
    """True si le fichier existant porte l'en-tete de page generee en tete.

    Un echec de lecture (fichier verrouille, illisible) vaut False : ne pas
    pouvoir prouver l'en-tete, c'est ne pas pouvoir ecraser (fail-closed).
    """
    try:
        text = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return False
    head = text.splitlines()[:GENERATED_MARKER_SCAN_LINES]
    return any(GENERATED_MARKER in line for line in head)


def load_catalog() -> list[dict]:
    if not CATALOG_PATH.exists():
        print(f"Error: {CATALOG_PATH} not found. Run generate_catalog.py first.")
        sys.exit(1)
    return json.loads(CATALOG_PATH.read_text(encoding="utf-8"))


def _code_anchor(entry: dict) -> str:
    """Ancre de code portee par l'entree du catalogue ('' si absente)."""
    return (entry.get("scientific_review_detail") or {}).get("code_sha", "") or ""


def _is_indexed_candidate(parts: tuple[str, ...], stem: str) -> bool:
    """Memes exclusions que generate_catalog.scan_all_notebooks.

    Un carnet d'archive ou de recherche ne peut pas devenir la nouvelle cible
    d'une entree : le catalogue ne l'indexe pas non plus.
    """
    if any(part in EXCLUDE_ALWAYS or part.startswith(".") for part in parts):
        return False
    if stem.endswith("_executed"):
        return False
    inside_series = "/".join(parts[1:])
    return not any(exc in inside_series for exc in EXCLUDE_PEDAGOGICAL)


def resolve_moved_entries(entries: list[dict], root: Path | None = None) -> list[dict]:
    """Repointe les entrees dont le carnet a ete deplace sur disque.

    Un renommage pose sur `main` laisse l'entree du catalogue en retard : son
    chemin n'existe plus, et la page degradait le lien en libelle nu avec le
    titre perime du catalogue (#14880). Le carnet est retrouve a son emplacement
    reel par son ancre de CODE (`code_source_sha`, l'ancre que le catalogue
    utilise pour suivre un carnet a travers ses modifications markdown) : un
    carnet que le catalogue n'indexe pas encore, au code identique, et unique,
    en est le nouvel emplacement. Le titre est alors celui du carnet lui-meme,
    comme la regeneration du catalogue l'aurait calcule.

    Pas d'historique git ni de registre : la sortie ne depend ni de la
    profondeur du clone ni d'un fichier de renommage incomplet. Sans
    correspondance unique, l'entree reste telle quelle (libelle nu).
    """
    root = root if root is not None else REPO_ROOT / "MyIA.AI.Notebooks"
    moved = [e for e in entries if not (root / e["path"]).exists()]
    if not moved:
        return entries

    indexed = {e["path"] for e in entries}
    by_code: dict[str, list[tuple[str, str]]] = {}
    for nb_path in sorted(root.rglob("*.ipynb")):
        rel_parts = nb_path.relative_to(root).parts
        rel = "/".join(rel_parts)
        if rel in indexed or not _is_indexed_candidate(rel_parts, nb_path.stem):
            continue
        try:
            notebook = json.loads(nb_path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        sha = code_source_sha(notebook)
        if sha != _EMPTY_CODE_SHA:
            by_code.setdefault(sha, []).append(
                (rel, extract_title(notebook) or nb_path.stem)
            )

    # Deux entrees manquantes au meme code = pas d'attribution fiable : aucune.
    moved_counts = Counter(_code_anchor(e) for e in moved)

    resolved = []
    for e in entries:
        if (root / e["path"]).exists():
            resolved.append(e)
            continue
        anchor = _code_anchor(e)
        hits = by_code.get(anchor, []) if anchor else []
        if len(hits) != 1 or moved_counts[anchor] != 1:
            resolved.append(e)
            continue
        new_path, new_title = hits[0]
        resolved.append({**e, "path": new_path, "title": new_title})
    return resolved


def sub_series_key(path: str) -> str:
    """Cle `<serie>/<sous-serie>` d'un chemin de carnet, ou `<serie>` seul.

    Meme partition que le catalogue : `serie` est le premier segment du
    chemin, `sous_serie` le deuxieme quand le carnet est range dans un
    sous-dossier de la serie. Un deplacement sous une autre racine (#17417,
    geste A : `RL/` -> `ML/ApprentissageParRenforcement/`) change la serie
    sans changer la sous-serie : la cle est lue sur le chemin, que
    `resolve_moved_entries` repointe deja, et non sur les seuls champs
    `serie`/`sous_serie` d'un catalogue qui peut etre en retard.
    """
    parts = path.split("/")
    if not parts or not parts[0]:
        return ""
    if len(parts) > 2 and parts[1]:
        return f"{parts[0]}/{parts[1]}"
    return parts[0]


def _dir_prefix(path: str) -> str:
    """Prefixe de repertoire d'un chemin de carnet (tous les segments sauf le nom).

    `SciencesCalcul/Informatique/SignalProcessing/SP-1.ipynb` donne
    `SciencesCalcul/Informatique/SignalProcessing` : la profondeur complete
    que `sub_series_key` (deux segments) ne peut pas exprimer.
    """
    parts = path.split("/")
    return "/".join(parts[:-1]) if len(parts) > 1 else ""


def _under_any_prefix(dir_prefix: str, prefixes) -> bool:
    """True si `dir_prefix` est un prefixe (ou sous-prefixe) de `prefixes`."""
    return any(dir_prefix == prefix or dir_prefix.startswith(prefix + "/")
               for prefix in prefixes)


def filter_for_parcours(entries: list[dict], parcours_id: str) -> list[dict]:
    """Filter catalog entries for a specific parcours.

    Un carnet est retenu quand sa serie racine appartient a `series`, que sa
    cle `serie/sous-serie` appartient a `sub_series`, ou que son prefixe de
    repertoire complet est sous une entree de `nested_sub_series` (sous-serie
    imbriquee, #34557), puis qu'il n'est pas dans `excluded_sub_series`
    (l'exclusion l'emporte sur l'inclusion), sa maturite etant admise et son
    statut non BROKEN.
    """
    config = PARCOURS[parcours_id]
    series_set = set(config["series"])
    maturity_set = set(config["maturity_filter"])
    sub_series_set = set(config.get("sub_series", []))
    nested_set = config.get("nested_sub_series", [])
    excluded_set = set(config.get("excluded_sub_series", []))
    keywords = config.get("sous_series_keywords", [])

    filtered = []
    for entry in entries:
        key = sub_series_key(entry.get("path", ""))
        if (key.split("/")[0] not in series_set and key not in sub_series_set
                and not _under_any_prefix(_dir_prefix(entry.get("path", "")), nested_set)):
            continue
        if key in excluded_set:
            continue
        if entry.get("maturity") not in maturity_set:
            continue
        if entry.get("status") == "BROKEN":
            continue
        filtered.append(entry)

    return filtered


def generate_parcours_page(
    parcours_id: str,
    entries: list[dict],
    unresolved: list[str] | None = None,
    notebooks_root: Path | None = None,
) -> str:
    """Generate markdown page for a single parcours.

    ``unresolved`` (optional) collects the ``path`` of every catalog entry whose
    notebook is absent from disk even after resolve_moved_entries(); such stale
    entries are SKIPPED entirely -- not counted in the stats, not emitted as a
    row. A stale catalogue (famine-delayed cron regen merging on ``main`` after
    a rename, #20552) would otherwise re-inject a ghost row on every
    regeneration and drift the page away from the committed tree.

    ``notebooks_root`` (optional) overrides the disk root the existence checks
    run against (same contract as ``resolve_moved_entries``); tests materialize
    their fixture entries under a tmp_path instead of relying on the real tree.
    """
    root = notebooks_root if notebooks_root is not None else REPO_ROOT / "MyIA.AI.Notebooks"
    # #14880 hardened the emission (bare label, no 404ing href); #20552 showed
    # the bare row itself is the non-idempotence: the committed page carries no
    # row for the ghost notebook, so every regen from the stale catalogue
    # produces a +1 diff. Skip absent entries BEFORE the stats block so counts
    # and rows stay consistent with what the page actually emits.
    present: list[dict] = []
    for e in entries:
        if (root / e["path"]).exists():
            present.append(e)
        elif unresolved is not None:
            unresolved.append(e["path"])
    entries = present

    config = PARCOURS[parcours_id]
    lines = [
        "<!--",
        "  FICHIER GENERE — ne pas editer a la main.",
        "  Cette page de parcours est derivee du catalogue de notebooks par",
        "  scripts/notebook_tools/generate_parcours.py, puis regeneree chaque jour",
        "  sur `main` par .github/workflows/catalog-cron.yml. Toute edition manuelle",
        "  sera silencieusement ecrasee au prochain passage du cron. Pour corriger",
        "  une derive (comptes, enumerations), corriger la SOURCE (le catalogue /",
        "  les metadonnees de notebook) ou le generateur — jamais cette page.",
        "  Cf .claude/rules/catalog-pr-hygiene.md (les artefacts generes",
        "  appartiennent a l'automatisation).",
        "-->",
        "",
        f"# {config['title']}",
        "",
        f"**{config['subtitle']}**",
        "",
        config["description"],
        "",
    ]

    by_serie = {}
    for e in entries:
        s = e["serie"]
        ss = e.get("sous_serie", "")
        key = f"{s}/{ss}" if ss else s
        by_serie.setdefault(key, []).append(e)

    total = len(entries)
    prod = sum(1 for e in entries if e.get("maturity") == "PRODUCTION")
    beta = sum(1 for e in entries if e.get("maturity") == "BETA")
    alpha = sum(1 for e in entries if e.get("maturity") == "ALPHA")

    lines.extend([
        f"## Statistiques",
        "",
        f"| Métrique | Valeur |",
        f"|----------|--------|",
        f"| Notebooks | {total} |",
        f"| PRODUCTION | {prod} |",
        f"| BETA | {beta} |",
        f"| ALPHA | {alpha} |",
        "",
    ])

    # Les seances jouables (#35767) : la page les porte, l'automatisation les
    # regenere chaque jour. Une seance dont la fiche n'est pas sur le disque
    # est omise plutot que d'emettre un lien mort.
    rangees_seances = []
    for seance in SEANCES.get(parcours_id, []):
        if not (PARCOURS_DIR / seance["href"]).exists():
            continue
        if seance.get("etudiant") and (PARCOURS_DIR / seance["etudiant"]).exists():
            feuille = f"[feuille étudiante]({seance['etudiant']})"
        else:
            feuille = "—"
        rangees_seances.append(
            f"| {seance['titre']} | {seance['duree']} | "
            f"[fiche de l'enseignant]({seance['href']}) | {feuille} |"
        )
    if rangees_seances:
        lines.extend([
            "## Séances",
            "",
            "| Séance | Durée | Fiche | Feuille |",
            "|---|---|---|---|",
            *rangees_seances,
            "",
        ])

    for key, items in sorted(by_serie.items()):
        lines.extend([
            f"## {key} ({len(items)} notebooks)",
            "",
            f"| # | Notebook | Maturité | Exécutable |",
            f"|---|----------|----------|------------|",
        ])
        for i, e in enumerate(items, 1):
            name = truncate_at_word(e["title"], 55)
            # Escaped brackets keep titles like "int[][]" from breaking the
            # link label; quote() percent-encodes spaces/accents in paths
            # (e.g. "Créateur de mail personnalisé.ipynb") for markdown hrefs.
            label = name.replace("[", "\\[").replace("]", "\\]")
            maturity = e.get("maturity", "?")
            exe = "Oui" if e.get("executable_locally") else "Non"
            # Defense in depth (#14880): absent-path entries are skipped before
            # the stats block (top of function), so this guard should not fire
            # on catalogue entries; it still covers a path vanishing between
            # the partition and the emission.
            if (root / e["path"]).exists():
                href = quote(f"../../MyIA.AI.Notebooks/{e['path']}")
                cell = f"[{label}]({href})"
            else:
                cell = label
                if unresolved is not None:
                    unresolved.append(e["path"])
            lines.append(f"| {i} | {cell} | {maturity} | {exe} |")
        lines.append("")

    return "\n".join(lines)


def check_coverage(entries: list[dict]) -> None:
    """Check that all PRODUCTION/BETA non-BROKEN notebooks are covered."""
    prod_beta = [
        e for e in entries
        if e.get("maturity") in ("PRODUCTION", "BETA")
        and e.get("status") != "BROKEN"
    ]

    covered = set()
    for pid in PARCOURS:
        for e in filter_for_parcours(entries, pid):
            covered.add(e["path"])

    uncovered = [e for e in prod_beta if e["path"] not in covered]
    total_pb = len(prod_beta)

    print(f"Coverage: {len(covered)}/{total_pb} PRODUCTION/BETA non-BROKEN notebooks")
    if uncovered:
        print(f"\nUncovered ({len(uncovered)}):")
        for e in uncovered:
            print(f"  {e['path']} ({e.get('maturity')}, {e.get('serie')})")
    else:
        print("100% PRODUCTION/BETA covered!")


def compile_parcours(
    entries: list[dict], manifest: dict, branches: list[str],
    accretions: list[str] | None = None,
) -> dict:
    """Compose an explicit subset of canonical branches and optional accretions.

    The manifest owns pedagogical grouping and prerequisites: filename numbering
    alone cannot distinguish twins, missing bases or cross-series dependencies.
    Missing catalog metadata remains unknown rather than being inferred.
    """
    accretions = accretions or []
    if not isinstance(manifest, dict):
        raise TypeError("Manifest must be a JSON object")
    if (not branches or len(branches) != len(set(branches))
            or len(accretions) != len(set(accretions))):
        raise ValueError("Select at least one branch, without duplicate selections")

    groups: dict[str, dict] = {}
    for kind in ("branches", "accretions"):
        definitions = manifest.get(kind, [])
        if not isinstance(definitions, list):
            raise TypeError(f"Manifest {kind} must be a list")
        for group in definitions:
            if not isinstance(group, dict) or not isinstance(group.get("id"), str):
                raise TypeError(f"Invalid {kind} definition")
            group_id = group["id"]
            if not group_id or group_id in groups:
                raise ValueError(f"Duplicate or empty group id: {group_id!r}")
            paths = group.get("notebooks")
            if not isinstance(paths, list) or not paths or any(
                not isinstance(path, str) or not path for path in paths
            ) or len(paths) != len(set(paths)):
                raise ValueError(f"Group {group_id} needs distinct explicit notebook paths")
            prerequisites = group.get("prerequisites", [])
            if not isinstance(prerequisites, list) or any(
                not isinstance(dep, str) for dep in prerequisites
            ):
                raise ValueError(f"Invalid prerequisites for {group_id}")
            groups[group_id] = {**group, "kind": kind}

    selected = branches + accretions
    for group_id in selected:
        if group_id not in groups or (groups[group_id]["kind"] == "branches") != (group_id in branches):
            raise ValueError(f"Unknown or misclassified selection: {group_id}")
    for group_id in accretions:
        parent = groups[group_id].get("branch")
        if parent not in branches:
            raise ValueError(f"Accretion {group_id} requires selected branch {parent}")

    catalog = {entry["path"]: entry for entry in entries}
    if len(catalog) != len(entries):
        raise ValueError("Duplicate paths in catalog")
    seen_paths: set[str] = set()
    ordered: list[str] = []
    visiting: set[str] = set()

    def visit(group_id: str) -> None:
        if group_id in visiting:
            raise ValueError(f"Prerequisite cycle at {group_id}")
        if group_id in ordered:
            return
        visiting.add(group_id)
        group = groups[group_id]
        dependencies = group.get("prerequisites", [])
        if group["kind"] == "accretions":
            dependencies = [group["branch"], *dependencies]
        for dep in dependencies:
            if dep not in selected:
                raise ValueError(f"Missing selected prerequisite {dep} for {group_id}")
            visit(dep)
        visiting.remove(group_id)
        ordered.append(group_id)

    for group_id in selected:
        visit(group_id)

    result = []
    total_minutes = 0
    duration_known = True
    for group_id in ordered:
        group = groups[group_id]
        notebooks = []
        for path in group["notebooks"]:
            if not isinstance(path, str) or path not in catalog:
                raise ValueError(f"Notebook absent from catalog: {path!r}")
            if path in seen_paths:
                raise ValueError(f"Notebook selected twice: {path}")
            seen_paths.add(path)
            entry = catalog[path]
            if entry.get("status") == "BROKEN":
                raise ValueError(f"Broken notebook selected: {path}")
            duration = entry.get("duree_estimee")
            match = (
                re.fullmatch(r"(\d+)\s*min|(\d+)h(?:(\d{1,2}))?", duration.strip(),
                             re.IGNORECASE)
                if isinstance(duration, str) else None
            )
            minutes = (
                int(match[1]) if match[1] else 60 * int(match[2]) + int(match[3] or 0)
            ) if match else None
            if minutes is None:
                duration_known = False
            else:
                total_minutes += minutes
            notebooks.append({
                "path": path,
                "title": entry.get("title", path),
                "duration_minutes": minutes,
                "kernel": entry.get("kernel"),
                "execution_constraints": {
                    key: entry.get(key) for key in (
                        "requires_api", "requires_gpu", "requires_cloud", "requires_wsl",
                        "executable_locally",
                    )
                },
            })
        result.append({
            "id": group_id,
            "kind": group["kind"],
            "prerequisites": ([group["branch"]] if group["kind"] == "accretions" else [])
            + group.get("prerequisites", []),
            "notebooks": notebooks,
        })
    return {"groups": result, "duration_minutes": total_minutes if duration_known else None,
            "known_duration_minutes": total_minutes}


def main():
    parser = argparse.ArgumentParser(
        description="Generate CoursIA student learning paths (parcours)"
    )
    parser.add_argument(
        "--check", action="store_true",
        help="Check coverage of PRODUCTION/BETA notebooks",
    )
    parser.add_argument(
        "--parcours", type=str, default=None,
        choices=list(PARCOURS.keys()),
        help="Generate only a specific parcours",
    )
    parser.add_argument(
        "--dry-run", action="store_true",
        help="Preview output without writing files",
    )
    parser.add_argument(
        "--manifest", type=Path,
        help="JSON manifest defining canonical branches and optional accretions",
    )
    parser.add_argument(
        "--branch", action="append", default=[],
        help="Canonical branch id to include (repeat for multiple branches)",
    )
    parser.add_argument(
        "--accretion", action="append", default=[],
        help="Optional accretion id to include (repeat as needed)",
    )
    args = parser.parse_args()

    if args.manifest or args.branch or args.accretion:
        if not args.manifest or not args.branch or args.check or args.parcours or args.dry_run:
            parser.error("Composition requires --manifest and --branch; incompatible with legacy options")
        entries = load_catalog()
        try:
            manifest = json.loads(args.manifest.read_text(encoding="utf-8"))
            result = compile_parcours(entries, manifest, args.branch, args.accretion)
        except (OSError, ValueError, TypeError, json.JSONDecodeError) as exc:
            parser.error(str(exc))
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return

    entries = load_catalog()

    if args.check:
        check_coverage(entries)
        return

    targets = [args.parcours] if args.parcours else list(PARCOURS.keys())

    refused: list[Path] = []
    unresolved: list[str] = []
    located = resolve_moved_entries(entries)
    for pid in targets:
        filtered = filter_for_parcours(located, pid)
        page = generate_parcours_page(pid, filtered, unresolved)

        if args.dry_run:
            print(f"\n{'='*60}")
            print(f"  {pid} ({len(filtered)} notebooks)")
            print(f"{'='*60}")
            print(page[:500] + "..." if len(page) > 500 else page)
        else:
            PARCOURS_DIR.mkdir(parents=True, exist_ok=True)
            out_path = PARCOURS_DIR / f"{pid}.md"
            if out_path.exists() and not _carries_generated_marker(out_path):
                refused.append(out_path)
                print(
                    f"REFUS (fail-closed, #15882): {out_path} existe sans "
                    f"l'en-tete '{GENERATED_MARKER}' -- page presumee "
                    "MANUELLE, regeneration refusee. Renommer la page "
                    "manuelle, ou lui faire porter l'en-tete si elle doit "
                    "etre generee.",
                    file=sys.stderr,
                )
                continue
            # newline="\n" forces LF: on Windows, Path.write_text's default
            # text mode translates "\n" -> "\r\n", polluting the committed LF
            # files (docs/curriculum/*.md are LF per .gitattributes) with a
            # 100%+ line churn on every regen. Force LF so regen is byte-clean.
            out_path.write_text(page, encoding="utf-8", newline="\n")
            print(f"  {pid}: {out_path} ({len(filtered)} notebooks)")

    if unresolved:
        print(
            "WARNING: catalog entries whose notebook path is absent from disk "
            f"(skipped from pages and stats, {len(set(unresolved))} unique):",
            file=sys.stderr,
        )
        for p in sorted(set(unresolved)):
            print(f"  {p}", file=sys.stderr)

    if refused:
        print(
            f"{len(refused)} page(s) presumee(s) manuelle(s) refusee(s) par "
            "la regen: " + ", ".join(str(p) for p in refused),
            file=sys.stderr,
        )
        sys.exit(2)

    if not args.dry_run and not args.parcours:
        print(f"\nGenerated {len(targets)} parcours pages in {PARCOURS_DIR}")


if __name__ == "__main__":
    main()
