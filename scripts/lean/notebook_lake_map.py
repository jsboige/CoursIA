#!/usr/bin/env python3
"""Table carnet -> lake : quel lake ouvrir pour executer un carnet Lean (#24913, defaut D).

Le kernel `lean4-wsl` demarre depuis la racine d'un lake -- le dossier qui porte un
`lakefile.lean` ou un `lakefile.toml` (`scripts/notebook_tools/wsl_papermill.py`,
`_wsl_lake_root`). Presque tous les carnets qui declarent un kernel Lean sont ranges
hors de leur lake, dans le dossier de leur serie : le lake a passer a `--cwd` etait
decidable, mais il n'etait ecrit nulle part. Cette page l'ecrit, et elle est MESUREE
sur l'arbre suivi -- jamais recopiee a la main.

Quatre signaux, du plus fort au plus faible ; le premier qui parle nomme le lake :

`ancetre`
    un lakefile au-dessus du carnet : le lanceur le trouve seul, pas de `--cwd` ;
`import`
    le carnet importe (`import <Module>`) un fichier `.lean` d'un lake du depot ;
`nom`
    le nom d'un lake du depot apparait, mot entier, dans les cellules de code ;
`aucun`
    rien ne le rattache : le carnet n'importe que des paquets (`Mathlib`...), ou rien.

Un second tableau liste les carnets compagnons -- kernel Python, C# ou Rust -- dont
le code cite le nom d'un lake : ils n'ont pas besoin de `--cwd`, mais le lake cite
doit etre construit pour qu'ils tournent.

Le generateur ne lit que l'ARBRE (`git ls-files`, `git grep`, fichiers suivis),
jamais l'historique : son verdict vaut aussi sur un clone peu profond. Il ne build
rien et n'execute aucun carnet.

Usage :
    python scripts/lean/notebook_lake_map.py              # page sur stdout
    python scripts/lean/notebook_lake_map.py --json       # mesure machine
    python scripts/lean/notebook_lake_map.py --write      # ecrit la page
    python scripts/lean/notebook_lake_map.py --check      # 0 si la page est a jour
    python scripts/lean/notebook_lake_map.py --self-test  # temoins des fonctions pures

Codes de sortie : 0 ok ; 1 page absente ou perimee (`--check`), temoin echoue
(`--self-test`) ; 2 mesure impossible -- un `git` muet, un carnet illisible, une
population vide -- et alors ni `--write` ni `--check` ne s'executent : une page
mesuree a moitie serait une page fausse.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from lean_material_map import (  # noqa: E402
    NOTEBOOK_IMPORT_RE,
    NOT_LEAN_NAMES,
    REPO_ROOT,
    UNMEASURABLE_RC,
    VENDORED_MARKERS,
    MesureIndisponible,
    _declared_lakes,
    _git,
    _git_paths,
)

PAGE = REPO_ROOT / "docs" / "reference" / "lean-notebook-lake-map.md"
GENERATED_HEADER = (
    "<!-- fichier généré par scripts/lean/notebook_lake_map.py — "
    "ne pas éditer à la main ; relancer le générateur -->"
)
NOTEBOOKS_ROOT = "MyIA.AI.Notebooks/"
LAKEFILES = ("lakefile.lean", "lakefile.toml")
MATHLIB_STACK = "mathlib"
#: Racines de module fournies par la toolchain elle-meme, par aucun manifeste.
TOOLCHAIN_ROOTS = frozenset({"Init", "Lean", "Lake", "Std"})
#: Le seul nom de kernel pour lequel `wsl_papermill.py` remonte a la racine du lake.
WRAPPER_KERNEL = "lean4-wsl"

SIGNAL_ANCETRE = "ancetre"
SIGNAL_IMPORT = "import"
SIGNAL_NOM = "nom"
SIGNAL_AUCUN = "aucun"
SIGNALS = (SIGNAL_ANCETRE, SIGNAL_IMPORT, SIGNAL_NOM, SIGNAL_AUCUN)
SIGNAL_LABELS = {
    SIGNAL_ANCETRE: "ancêtre",
    SIGNAL_IMPORT: "import",
    SIGNAL_NOM: "nom",
    SIGNAL_AUCUN: "aucun",
}

#: Candidats a kernel Lean : toute ligne de kernelspec dont la valeur contient
#: `lean`. Le JSON tranche ensuite -- un markdown qui cite un kernelspec n'est
#: qu'un candidat, jamais un carnet a kernel Lean.
LEAN_KERNEL_CANDIDATES = (
    "grep", "-l", "-i", "-a", "-E",
    '"(name|language)"[[:space:]]*:[[:space:]]*"[^"]*lean',
    "--", "*.ipynb",
)


# --- geometrie des chemins ---------------------------------------------------


def _dir(path: str) -> str:
    """Le dossier d'un chemin suivi (`.` pour la racine du depot)."""
    return path.rsplit("/", 1)[0] if "/" in path else "."


def _base(path: str) -> str:
    """Le dernier segment d'un chemin suivi."""
    return path.rsplit("/", 1)[-1]


def _join(directory: str, name: str) -> str:
    return name if directory == "." else f"{directory}/{name}"


def _short(path: str) -> str:
    """Chemin ramene a `MyIA.AI.Notebooks/` quand il y vit, tel quel sinon."""
    return path[len(NOTEBOOKS_ROOT):] if path.startswith(NOTEBOOKS_ROOT) else path


def nearest_ancestor(directory: str, roots: list[str]) -> str | None:
    """La racine la plus profonde qui contient `directory` (elle-meme comprise).

    La profondeur decide : un lake range dans un autre lake (`a/b/lakefile.toml`
    sous `a/lakefile.lean`) possede ses propres modules -- le rattacher au lake
    parent effacerait sa theorie sans qu'aucun temoin ne le dise.
    """
    best: str | None = None
    for root in roots:
        # La racine du depot (`.`) contient tout.
        inside = root == "." or directory == root or directory.startswith(root + "/")
        if inside and (best is None or len(root) > len(best)):
            best = root
    return best


def toolchain_label(content: str) -> str:
    """`leanprover/lean4:v4.33.0` -> `v4.33.0` ; un tag nu reste tel quel."""
    text = content.strip()
    return text.rsplit(":", 1)[-1] if ":" in text else text


# --- lecture de l'arbre suivi ------------------------------------------------


def read_tracked(rel: str, tracked: set[str]) -> str:
    """Lit un fichier suivi. Absent du suivi ou illisible = mesure impossible."""
    if rel not in tracked:
        raise MesureIndisponible(f"{rel} n'est pas un fichier suivi")
    try:
        return (REPO_ROOT / rel).read_text(encoding="utf-8")
    except OSError as exc:
        raise MesureIndisponible(f"{rel} illisible : {exc}") from exc


def collect_lakes(
    lakefiles: list[str],
    tracked_toolchains: set[str],
    tracked_manifests: set[str],
    declared: dict[str, dict],
) -> dict[str, dict]:
    """Un enregistrement par lake, indexe par son dossier."""
    lakes: dict[str, dict] = {}
    for lakefile in lakefiles:
        lake = _dir(lakefile)
        entry = lakes.setdefault(
            lake,
            {
                "lake": lake,
                "lakefiles": [],
                "vendored": False,
                "ci": lake in declared,
                "toolchain": "",
                "packages": [],
            },
        )
        entry["lakefiles"].append(_base(lakefile))
        # Vendu, pas a nous : un lakefile sous `reference_docs/` est du code tiers
        # de reference, aucun carnet du depot ne s'y rattache.
        entry["vendored"] = entry["vendored"] or any(m in lakefile for m in VENDORED_MARKERS)
    for lake, entry in lakes.items():
        entry["lakefiles"].sort()
        toolchain = _join(lake, "lean-toolchain")
        if toolchain in tracked_toolchains:
            entry["toolchain"] = toolchain_label(read_tracked(toolchain, tracked_toolchains))
        manifest = _join(lake, "lake-manifest.json")
        if manifest in tracked_manifests:
            try:
                data = json.loads(read_tracked(manifest, tracked_manifests))
            except json.JSONDecodeError as exc:
                raise MesureIndisponible(f"{manifest} illisible : {exc}") from exc
            names = set()
            for package in data.get("packages", []) if isinstance(data, dict) else []:
                if isinstance(package, dict) and package.get("name"):
                    names.add(str(package["name"]).lower())
            entry["packages"] = sorted(names)
    return lakes


def index_modules(lean_files: list[str], lake_dirs: list[str]) -> dict[str, set[str]]:
    """`{module: {lacs proprietaires}}` -- module = chemin relatif a son lac.

    Nomme par des points a la place des `/`, sans l'extension : c'est la forme
    d'une ligne `import`, et la convention de `lean_material_map.py`. Un module
    appartient au lake le plus profond qui le CONTIENT ; les fichiers vendus, le
    `Dockerfile.lean` du runner et les lakefiles eux-memes ne sont pas des modules.
    """
    owners: dict[str, set[str]] = {}
    for path in lean_files:
        name = _base(path)
        if name in LAKEFILES or name.startswith(NOT_LEAN_NAMES):
            continue
        if any(marker in path for marker in VENDORED_MARKERS):
            continue
        lake = nearest_ancestor(_dir(path), lake_dirs)
        if lake is None:
            continue
        relative = path[len(lake) + 1:] if lake != "." else path
        owners.setdefault(relative[:-5].replace("/", "."), set()).add(lake)
    return owners


def load_notebook(rel: str) -> dict:
    """Le JSON d'un carnet suivi ; illisible = mesure impossible, jamais saute."""
    try:
        return json.loads(read_tracked(rel, {rel}))
    except json.JSONDecodeError as exc:
        raise MesureIndisponible(f"{rel} illisible : {exc}") from exc


def kernelspec(nb: dict) -> tuple[str, str]:
    """(nom, langage) declares par le kernelspec.

    `metadata.language_info.name` ne sert qu'a un kernelspec muet sur les deux
    champs : un carnet Python qui rend compte d'une session Lean porte un
    `language_info` Lean sans que son kernel le soit.
    """
    meta = nb.get("metadata") or {}
    spec = meta.get("kernelspec") or {}
    name = str(spec.get("name") or "")
    language = str(spec.get("language") or "")
    if not name and not language:
        language = str((meta.get("language_info") or {}).get("name") or "")
    return name, language


def is_lean_kernel(name: str, language: str) -> bool:
    """Vrai pour un kernel Lean : langage declare `lean*`, ou, langage muet, nom `lean*`."""
    if language:
        return language.lower().startswith("lean")
    return name.lower().startswith("lean")


def cell_sources(nb: dict, cell_type: str) -> str:
    """Les sources des cellules d'un type, concatenees par des sauts de ligne."""
    parts: list[str] = []
    for cell in nb.get("cells", []):
        if not isinstance(cell, dict) or cell.get("cell_type") != cell_type:
            continue
        source = cell.get("source", "")
        if isinstance(source, list):
            source = "".join(str(line) for line in source)
        parts.append(str(source))
    return "\n".join(parts)


def name_regex(lake_names: list[str]) -> re.Pattern[str] | None:
    """Le motif des noms de lakes, mot entier ; None sans aucun nom."""
    if not lake_names:
        return None
    # Le plus long d'abord : `lean_game_defs` doit perdre devant `lean_game_defs_ext`.
    alternation = "|".join(re.escape(n) for n in sorted(lake_names, key=len, reverse=True))
    return re.compile(r"(?<![A-Za-z0-9_])(?:" + alternation + r")(?![A-Za-z0-9_])")


def name_eligible(lake: str, entry: dict) -> bool:
    """Un lake reconnaissable par son nom : non vendu, et `lean` dans son nom.

    Un nom commun (`upstream`, `build-evidence-...`) se lit dans du code sans
    parler du lake : le signal `nom` le laisserait passer pour une attribution.
    Ces lakes restent reconnus par leurs imports.
    """
    return not entry["vendored"] and "lean" in _base(lake).lower()


# --- decision ----------------------------------------------------------------


def resolve(
    ancestor: str | None,
    import_lakes: Counter[str],
    mentioned: list[str],
) -> tuple[str, list[str], bool]:
    """(signal, lakes, ambigu) : le premier signal qui parle nomme les lakes.

    `ambigu` vaut quand deux lakes ont meme force -- deux lacs ex aequo sur le
    nombre de modules importes, ou plusieurs lacs cites par leur nom. La table
    le montre au lieu de trancher a la place du carnet.
    """
    if ancestor is not None:
        return SIGNAL_ANCETRE, [ancestor], False
    if import_lakes:
        ranked = sorted(import_lakes.items(), key=lambda kv: (-kv[1], kv[0]))
        tie = len(ranked) > 1 and ranked[1][1] == ranked[0][1]
        return SIGNAL_IMPORT, [lake for lake, _ in ranked], tie
    if mentioned:
        return SIGNAL_NOM, list(mentioned), len(mentioned) > 1
    return SIGNAL_AUCUN, [], False


def compatible_lakes(
    lakes: dict[str, dict], anchor_toolchain: str, packages: list[str],
) -> list[str]:
    """Lacs non vendus qui fournissent `packages`, a la toolchain de l'ancre si elle existe.

    C'est le candidat par defaut d'un carnet que rien ne rattache : il lui faut
    une racine de lake pour demarrer, et n'importe lequel convient des qu'il
    declare les paquets importes. Un paquet inconnu de tous les lacs rend la
    liste vide -- et c'est alors la lecture du carnet qui tranche.
    """
    out: list[str] = []
    for lake, entry in lakes.items():
        if entry["vendored"]:
            continue
        if anchor_toolchain and entry["toolchain"] != anchor_toolchain:
            continue
        provided = set(entry["packages"]) | {root.lower() for root in TOOLCHAIN_ROOTS}
        if all(root.lower() in provided for root in packages):
            out.append(lake)
    return sorted(out)


def collect() -> dict:
    """La mesure entiere : lacs, carnets a kernel Lean, compagnons, ancres."""
    lakefiles = _git_paths("*lakefile.lean", "*lakefile.toml")
    lean_files = _git_paths("*.lean")
    tracked_toolchains = set(_git_paths("*lean-toolchain"))
    tracked_manifests = set(_git_paths("*lake-manifest.json"))
    # `core.quotepath=false` : sans lui, git encadre entre guillemets un chemin
    # qui porte un accent et l'ecrit en octal -- le carnet deviendrait introuvable.
    candidates = _git("-c", "core.quotepath=false", *LEAN_KERNEL_CANDIDATES).splitlines()
    # Des populations vides ne sont pas des pages disant « rien » : c'est l'organe
    # qui n'a rien vu. On refuse la mesure plutot que d'ecrire un tableau vide.
    if not lakefiles:
        raise MesureIndisponible("aucun lakefile suivi : la mesure des lacs est vide")
    if not lean_files:
        raise MesureIndisponible("aucun fichier .lean suivi : l'index des modules est vide")
    if not tracked_toolchains or not tracked_manifests:
        raise MesureIndisponible("aucun lean-toolchain ni lake-manifest.json suivi")
    if not candidates:
        raise MesureIndisponible("aucun candidat a kernel Lean : le pre-filtre git grep est muet")

    lakes = collect_lakes(lakefiles, tracked_toolchains, tracked_manifests, _declared_lakes())
    lake_dirs = sorted(lakes, key=len, reverse=True)
    owners = index_modules(lean_files, lake_dirs)
    toolchains = {_dir(t): t for t in tracked_toolchains}

    # Le nom de chaque lake, une fois : le signal `nom` et la population des
    # compagnons (pre-filtre `git grep -F`) lisent la meme liste.
    names: dict[str, str] = {}
    for lake, entry in lakes.items():
        if name_eligible(lake, entry):
            names[_base(lake)] = lake
    finder = name_regex(list(names))

    lean_rows: list[dict] = []
    lean_notebooks: set[str] = set()
    for rel in sorted(candidates):
        nb = load_notebook(rel)
        name, language = kernelspec(nb)
        if not is_lean_kernel(name, language):
            continue
        lean_notebooks.add(rel)
        directory = _dir(rel)
        code = cell_sources(nb, "code")
        imports = sorted(set(NOTEBOOK_IMPORT_RE.findall(code)))
        import_lakes: Counter[str] = Counter()
        for module in imports:
            for lake in owners.get(module, ()):
                import_lakes[lake] += 1
        mentioned = [names[m.group(0)] for m in finder.finditer(code)] if finder else []
        # Un lake cite deux fois n'apparait qu'une fois, a sa premiere citation.
        mentioned = list(dict.fromkeys(mentioned))
        ancestor = nearest_ancestor(directory, lake_dirs)
        anchor = nearest_ancestor(directory, sorted(toolchains, key=len, reverse=True))
        signal, resolved, ambiguous = resolve(ancestor, import_lakes, mentioned)
        packages = sorted({m.split(".")[0] for m in imports if m not in owners})
        # L'ancre ne parle que pour un carnet sans lake : c'est la toolchain de
        # sa serie, et le filtre des lacs candidats.
        anchor_toolchain = ""
        if anchor and signal == SIGNAL_AUCUN:
            anchor_toolchain = toolchain_label(
                read_tracked(toolchains[anchor], {toolchains[anchor]}))
        lean_rows.append({
            "notebook": rel,
            "kernel": name or language,
            "language": language,
            "signal": signal,
            "lakes": resolved,
            "ambiguous": ambiguous,
            "import_counts": [[lake, n] for lake, n in sorted(import_lakes.items(), key=lambda kv: (-kv[1], kv[0]))],
            "mentioned": mentioned,
            "ancestor": ancestor,
            "anchor": anchor,
            "anchor_toolchain": anchor_toolchain,
            "packages": packages,
            "candidates": compatible_lakes(lakes, anchor_toolchain, packages),
        })

    companion_args: list[str] = ["grep", "-l", "-a", "-F"]
    for lake_name in sorted(names):
        companion_args += ["-e", lake_name]
    companion_args += ["--", "*.ipynb"]
    companion_rows: list[dict] = []
    companion_hits = (
        _git("-c", "core.quotepath=false", *companion_args).splitlines() if names else [])
    for rel in sorted(companion_hits):
        if rel in lean_notebooks:
            continue
        nb = load_notebook(rel)
        name, language = kernelspec(nb)
        mentioned = [names[m.group(0)] for m in finder.finditer(cell_sources(nb, "code"))]
        mentioned = list(dict.fromkeys(mentioned))
        if not mentioned:
            continue
        companion_rows.append({"notebook": rel, "kernel": name or language, "lakes": mentioned})

    check_invariants(lakes, lean_rows, companion_rows, toolchains)
    counts = Counter(row["signal"] for row in lean_rows)
    return {
        "lakes": [lakes[lake] for lake in sorted(lakes)],
        "lean_kernel_notebooks": lean_rows,
        "companions": companion_rows,
        # Ancres hors lake : un `lean-toolchain` qui ne pend a aucun lakefile.
        "anchors": [
            {"dir": directory, "toolchain": toolchain_label(read_tracked(rel, {rel}))}
            for directory, rel in sorted(toolchains.items())
            if directory not in lakes
        ],
        "totals": {
            "lakes": len(lakes),
            "vendored_lakes": sum(1 for entry in lakes.values() if entry["vendored"]),
            "lean_kernel_notebooks": len(lean_rows),
            "companions": len(companion_rows),
            "signals": {signal: counts.get(signal, 0) for signal in SIGNALS},
        },
    }


def check_invariants(
    lakes: dict[str, dict], lean_rows: list[dict], companion_rows: list[dict],
    toolchains: dict[str, str],
) -> None:
    """Ce que la mesure promet ; une promesse rompue est une mesure impossible."""
    for row in lean_rows:
        if row["signal"] not in SIGNALS:
            raise MesureIndisponible(f"{row['notebook']} : signal inconnu {row['signal']!r}")
        for lake in row["lakes"] + row["candidates"]:
            if lake not in lakes:
                raise MesureIndisponible(f"{row['notebook']} : lake inconnu {lake}")
        if row["signal"] == SIGNAL_ANCETRE and row["lakes"] != [row["ancestor"]]:
            raise MesureIndisponible(f"{row['notebook']} : l'ancetre n'est pas le lake retenu")
        if row["signal"] != SIGNAL_ANCETRE and row["ancestor"] is not None:
            raise MesureIndisponible(f"{row['notebook']} : ancetre mesure mais non retenu")
        if row["signal"] != SIGNAL_AUCUN and not row["lakes"]:
            raise MesureIndisponible(f"{row['notebook']} : signal {row['signal']} sans lake")
    for row in companion_rows:
        for lake in row["lakes"]:
            if lake not in lakes:
                raise MesureIndisponible(f"{row['notebook']} : lake inconnu {lake}")
    for entry in lakes.values():
        if entry["toolchain"] and entry["lake"] not in toolchains:
            raise MesureIndisponible(f"{entry['lake']} : toolchain lue hors du suivi")


# --- page --------------------------------------------------------------------


def _toolchains_of(lakes: dict[str, dict], paths: list[str]) -> str:
    labels: list[str] = []
    for path in paths:
        label = lakes[path]["toolchain"] or "sans toolchain suivie"
        if label not in labels:
            labels.append(label)
    return ", ".join(f"`{label}`" for label in labels)


def _lake_cell(row: dict) -> str:
    lake = row["lakes"][0]
    counts = row["import_counts"]
    if row["signal"] == SIGNAL_IMPORT:
        ranked = [f"`{_short(l)}` ({n})" for l, n in counts]
        if row["ambiguous"]:
            return "ex æquo : " + ", ".join(ranked)
        return ranked[0] + (" ; aussi " + ", ".join(ranked[1:]) if len(ranked) > 1 else "")
    if row["ambiguous"]:
        return "à départager : " + " ; ".join(f"`{_short(l)}`" for l in row["lakes"])
    return f"`{_short(lake)}`"


def render(data: dict) -> str:
    """La page entiere, sous forme de texte (fins de ligne `\\n`)."""
    lakes = {entry["lake"]: entry for entry in data["lakes"]}
    lean_rows = data["lean_kernel_notebooks"]
    companions = data["companions"]
    totals = data["totals"]
    signals = totals["signals"]
    attached = [row for row in lean_rows if row["signal"] != SIGNAL_AUCUN]
    unattached = [row for row in lean_rows if row["signal"] == SIGNAL_AUCUN]
    other_kernels = sorted({
        row["kernel"] for row in lean_rows if row["kernel"] != WRAPPER_KERNEL
    })
    lean_per_lake = Counter(lake for row in lean_rows for lake in row["lakes"])
    companion_per_lake = Counter(lake for row in companions for lake in row["lakes"])

    lines: list[str] = []
    lines.append(GENERATED_HEADER)
    lines.append("")
    lines.append("# Quel lake ouvrir pour chaque notebook Lean")
    lines.append("")
    lines.append(
        "Le kernel `lean4-wsl` démarre depuis la racine d'un lake — le dossier qui porte un "
        "`lakefile.lean` ou un `lakefile.toml`. Un notebook rangé dans son lake trouve cette "
        "racine sans rien faire ; un notebook rangé ailleurs, dans le dossier de sa série, "
        "ne la trouve que si on la lui donne : c'est le `<lake>` de "
        "`python scripts/notebook_tools/notebook_tools.py execute <notebook.ipynb> --cwd <lake>` "
        "([setup-linux-macos.md](setup-linux-macos.md)). Cette page dit lequel, notebook par "
        "notebook. Chaque ligne est mesurée sur les fichiers suivis par git, par "
        "`scripts/lean/notebook_lake_map.py` ; aucune n'est une exécution constatée."
    )
    lines.append("")
    lines.append("Les chemins sont relatifs à `MyIA.AI.Notebooks/`.")
    lines.append("")
    lines.append("## Comment lire la table")
    lines.append("")
    lines.append("Quatre signaux, lus du plus fort au plus faible ; le premier qui parle nomme le lake.")
    lines.append("")
    lines.append("| Signal | Ce qu'il dit | Ce qu'il faut faire |")
    lines.append("|---|---|---|")
    lines.append(
        f"| `{SIGNAL_LABELS[SIGNAL_ANCETRE]}` | Un lakefile est au-dessus du notebook : "
        "le lanceur le trouve seul. | Rien : pas de `--cwd`. |"
    )
    lines.append(
        f"| `{SIGNAL_LABELS[SIGNAL_IMPORT]}` | Le notebook importe un module `.lean` d'un lake "
        "du dépôt. Entre parenthèses : le nombre de modules importés. | `--cwd <lake>`, et "
        "construire ce lake. |"
    )
    lines.append(
        f"| `{SIGNAL_LABELS[SIGNAL_NOM]}` | Le nom d'un lake apparaît dans les cellules de code, "
        "sans qu'aucun module ne soit importé. | Lire le notebook : le nom cité n'est pas "
        "toujours le lake d'exécution. |"
    )
    lines.append(
        f"| `{SIGNAL_LABELS[SIGNAL_AUCUN]}` | Rien ne rattache le notebook à un lake : il "
        "n'importe que des paquets (`Mathlib`), ou rien. | N'importe quel lake convenant "
        "(voir sa ligne). |"
    )
    lines.append("")
    if other_kernels:
        lines.append(
            "Kernels déclarés autres que `" + WRAPPER_KERNEL + "` : "
            + ", ".join(f"`{k}`" for k in other_kernels)
            + ". Seul le kernel nommé exactement `" + WRAPPER_KERNEL + "` est arrêté par "
            "`wsl_papermill.py` quand aucun lakefile ne se trouve au-dessus du notebook ; les "
            "autres démarrent depuis le dossier d'exécution — celui du notebook, ou celui de "
            "`--cwd` — où le wrapper lit le `lean-toolchain` le plus proche et refuse de démarrer "
            "s'il n'en trouve aucun. Certains de ces kernels "
            "sont propres à une machine ([setup-linux-macos.md](setup-linux-macos.md))."
        )
        lines.append("")
    lines.append(
        "## Notebooks à kernel Lean rattachés à un lake"
    )
    lines.append("")
    lines.append(
        f"Mesure : {totals['lean_kernel_notebooks']} notebooks suivis déclarent un kernel Lean. "
        f"{signals[SIGNAL_ANCETRE]} sont rangés dans leur lake ; "
        f"{signals[SIGNAL_IMPORT]} habitent ailleurs et importent les modules d'un lake ; "
        f"{signals[SIGNAL_NOM]} citent le nom d'un lake sans en importer les modules ; "
        f"{signals[SIGNAL_AUCUN]} n'importent aucun module d'un lake (tableau suivant)."
    )
    lines.append("")
    lines.append("| Notebook | Kernel déclaré | Lake | Signal | Toolchain du lake |")
    lines.append("|---|---|---|---|---|")
    for row in attached:
        lines.append(
            f"| `{_short(row['notebook'])}` | `{row['kernel']}` | {_lake_cell(row)} | "
            f"`{SIGNAL_LABELS[row['signal']]}` | {_toolchains_of(lakes, row['lakes'])} |"
        )
    lines.append("")
    lines.append("## Notebooks à kernel Lean qu'aucun lake ne retient")
    lines.append("")
    lines.append(
        "Ces notebooks n'importent aucun module d'un lake du dépôt. Le lanceur leur demande "
        "tout de même une racine de lake : « Lacs candidats » compte les lacs non vendus qui "
        "déclarent les paquets importés — à la toolchain de l'ancre quand le notebook en a "
        "une au-dessus de lui (le `lean-toolchain` le plus proche). Un compte nul dit "
        "qu'aucun lake du dépôt ne fournit ces paquets."
    )
    lines.append("")
    lines.append("| Notebook | Kernel déclaré | Paquets importés | Ancre de toolchain | Lacs candidats |")
    lines.append("|---|---|---|---|---|")
    for row in unattached:
        packages = ", ".join(f"`{p}`" for p in row["packages"]) or "aucun import"
        anchor = (
            f"`{row['anchor_toolchain']}` (`{_short(row['anchor'])}/lean-toolchain`)"
            if row["anchor"] else "aucune"
        )
        lines.append(
            f"| `{_short(row['notebook'])}` | `{row['kernel']}` | {packages} | {anchor} | "
            f"{len(row['candidates'])} |"
        )
    lines.append("")
    lines.append("## Notebooks compagnons qui citent un lake")
    lines.append("")
    lines.append(
        f"{totals['companions']} notebooks dont le kernel n'est pas Lean citent, dans leurs "
        "cellules de code, le nom d'un lake du dépôt. Ils ne passent pas par la remontée du "
        "kernel Lean : leur code désigne lui-même un lake — qu'il faut avoir construit. Celui qui "
        "en compare plusieurs en cite plusieurs ; la colonne les donne dans leur ordre "
        "d'apparition."
    )
    lines.append("")
    lines.append("| Notebook | Kernel déclaré | Lake(s) cité(s) dans le code | Toolchain |")
    lines.append("|---|---|---|---|")
    for row in companions:
        cited = " ; ".join(f"`{_short(lake)}`" for lake in row["lakes"])
        lines.append(
            f"| `{_short(row['notebook'])}` | `{row['kernel']}` | {cited} | "
            f"{_toolchains_of(lakes, row['lakes'])} |"
        )
    lines.append("")
    lines.append("## Ancres de toolchain hors lake")
    lines.append("")
    lines.append(
        "Un `lean-toolchain` suivi qui ne pend à aucun lakefile épingle la toolchain d'une "
        "série. Le wrapper du kernel lit la toolchain la plus proche de son dossier "
        "d'exécution : celle du lake quand `--cwd` lui en donne un, sinon l'ancre au-dessus "
        "du notebook."
    )
    lines.append("")
    lines.append("| Dossier | Toolchain |")
    lines.append("|---|---|")
    for anchor in data["anchors"]:
        lines.append(f"| `{_short(anchor['dir'])}/lean-toolchain` | `{anchor['toolchain']}` |")
    lines.append("")
    lines.append("## Lakes du dépôt")
    lines.append("")
    vendored = [_short(entry["lake"]) for entry in data["lakes"] if entry["vendored"]]
    sold = (
        f" ; {len(vendored)} lake(s) vendu(s), hors de cette table et de la mesure : "
        + ", ".join(f"`{name}`" for name in vendored)
        if vendored else ""
    )
    lines.append(
        f"{totals['lakes'] - totals['vendored_lakes']} lacs suivis portent un `lakefile.lean` "
        f"ou un `lakefile.toml`{sold}. "
        "« CI » dit si le lake est déclaré dans `scripts/lean/ci_lakes.json` ; la carte "
        "complète des lacs et de leurs modules est dans "
        "[lean-material-map.md](lean-material-map.md)."
    )
    lines.append("")
    lines.append(
        "| Lake | Lakefile | Toolchain | Mathlib | CI | Notebooks à kernel Lean | Compagnons |"
    )
    lines.append("|---|---|---|---|---|---|---|")
    for entry in data["lakes"]:
        if entry["vendored"]:
            continue
        lake = entry["lake"]
        files = ", ".join(f"`{name}`" for name in entry["lakefiles"])
        mathlib = "oui" if MATHLIB_STACK in entry["packages"] else "non"
        lines.append(
            f"| `{_short(lake)}` | {files} | `{entry['toolchain'] or 'sans toolchain suivie'}` | "
            f"{mathlib} | {'oui' if entry['ci'] else 'non'} | {lean_per_lake.get(lake, 0)} | "
            f"{companion_per_lake.get(lake, 0)} |"
        )
    lines.append("")
    lines.append("## Limites de la mesure")
    lines.append("")
    lines.append(
        "- Le signal `import` lit une ligne `import <Module>` dont le module est un fichier "
        "`.lean` suivi d'un lake. Les imports de paquets (`Mathlib`) ne rattachent à aucun "
        "lake ; un nom importé par une cellule non Lean peut tomber sur un homonyme."
    )
    plain = [
        f"`{_short(entry['lake'])}`" for entry in data["lakes"]
        if not entry["vendored"] and not name_eligible(entry["lake"], entry)
    ]
    lines.append(
        "- Le signal `nom` ne reconnaît que les lacs non vendus dont le nom contient `lean`"
        + (f" : un notebook ne peut donc se rattacher à {', '.join(plain)} que par ses imports."
           if plain else ".")
    )
    lines.append(
        "- La table ne dit ni si un lake est construit (`lake build`, `lake exe cache get`), "
        "ni si le binaire REPL de sa toolchain existe : deux conditions d'exécution, "
        "mesurées par le lanceur au démarrage du kernel."
    )
    lines.append(
        "- Un lake déplacé ou un notebook renommé change la table au commit qui les déplace : "
        "c'est le but. Une ligne recopiée à la main, elle, resterait juste jusqu'au premier "
        "merge."
    )
    lines.append("")
    lines.append("## Regénérer cette page")
    lines.append("")
    lines.append("```bash")
    lines.append("python scripts/lean/notebook_lake_map.py --write   # réécrit la page")
    lines.append("python scripts/lean/notebook_lake_map.py --check  # 0 si elle est à jour")
    lines.append("python scripts/lean/notebook_lake_map.py --json   # la mesure, sans la prose")
    lines.append("```")
    lines.append("")
    return "\n".join(lines).rstrip() + "\n"


def page_verdict(page: str, current: str | None) -> tuple[str, int]:
    """(message, code de sortie) du `--check` ; `current` vaut `None` si la page manque."""
    if current is None:
        return f"ABSENTE : {PAGE} n'existe pas -- lancer --write", 1
    if current != page:
        return (
            f"PERIMEE : {PAGE} diverge de l'arbre -- relancer --write"
            " (le generateur est proprietaire de la page)",
            1,
        )
    return f"A JOUR : {PAGE}", 0


# --- temoins -----------------------------------------------------------------


def _self_test() -> int:
    """Des temoins synthetiques, jamais des noms du depot : un renommage de notebook
    ne doit pas casser un temoin de fonction."""
    failures: list[str] = []

    def witness(label: str, condition: bool) -> None:
        print(("ok   " if condition else "FAIL ") + label)
        if not condition:
            failures.append(label)

    witness("ancetre direct", nearest_ancestor("S/Lake/sub", ["S/Lake", "S"]) == "S/Lake")
    witness("le plus profond gagne", nearest_ancestor("S/A/B", ["S/A", "S/A/B"]) == "S/A/B")
    witness("le lake lui-meme", nearest_ancestor("S/Lake", ["S/Lake"]) == "S/Lake")
    witness("hors de tout lake", nearest_ancestor("S/nb", ["S/Lake"]) is None)
    witness("racine du depot", nearest_ancestor(".", ["."]) == ".")
    witness("la racine contient tout", nearest_ancestor("S/nb", ["."]) == ".")

    owners = index_modules(
        ["S/Lake/src/A/B.lean", "S/Lake/lakefile.lean", "S/Lake/Dockerfile.lean",
         "S/Other/.lake/packages/pkg/M.lean", "S/orphan.lean"],
        ["S/Lake", "S/Other"],
    )
    witness("module = chemin relatif au lake", owners == {"src.A.B": {"S/Lake"}})

    witness("l'ancetre prime sur l'import", resolve("S/Lake", Counter({"S/X": 9}), ["S/Y"]) == ("ancetre", ["S/Lake"], False))
    witness("l'import prime sur le nom", resolve(None, Counter({"S/X": 1, "S/Y": 3}), ["S/Z"]) == ("import", ["S/Y", "S/X"], False))
    witness("ex aequo signale", resolve(None, Counter({"S/X": 2, "S/Y": 2}), []) == ("import", ["S/X", "S/Y"], True))
    witness("le nom quand rien n'est importe", resolve(None, Counter(), ["S/Y"]) == ("nom", ["S/Y"], False))
    witness("plusieurs noms = ambigu", resolve(None, Counter(), ["S/Y", "S/X"]) == ("nom", ["S/Y", "S/X"], True))
    witness("aucun signal", resolve(None, Counter(), []) == ("aucun", [], False))

    witness("langage lean", is_lean_kernel("k", "lean4") and is_lean_kernel("k", "Lean"))
    witness("langage muet, nom lean", is_lean_kernel("lean4-wsl", ""))
    witness("kernel python non lean", not is_lean_kernel("leandojo-v2", "python"))
    witness("kernelspec muet sur language_info", kernelspec({"metadata": {"language_info": {"name": "lean4"}}}) == ("", "lean4"))
    witness("kernelspec parle, language_info ignore", kernelspec({"metadata": {"kernelspec": {"name": "p", "language": "python"}, "language_info": {"name": "lean4"}}}) == ("p", "python"))

    finder = name_regex(["game_theory_lean", "lean_game_defs", "lean_game_defs_ext"])
    assert finder is not None
    witness("nom entier reconnu", [m.group(0) for m in finder.finditer('cd game_theory_lean && lake build')] == ["game_theory_lean"])
    witness("le plus long gagne", [m.group(0) for m in finder.finditer("lean_game_defs_ext/lakefile.toml")] == ["lean_game_defs_ext"])
    witness("prefixe refuse", not finder.search("mygame_theory_lean"))
    witness("suffixe refuse", not finder.search("game_theory_lean_ext"))
    witness("sans nom, pas de motif", name_regex([]) is None)
    witness(
        "nom commun non eligible",
        name_eligible("S/upstream", {"vendored": False}) is False
        and name_eligible("S/mathlib_examples", {"vendored": False}) is False
        and name_eligible("S/game_theory_lean", {"vendored": False}) is True
        and name_eligible("S/x_lean", {"vendored": True}) is False,
    )

    witness("toolchain nue", toolchain_label("leanprover/lean4:v4.33.0\n") == "v4.33.0")
    witness("tag nu", toolchain_label("v4.33.0-rc1") == "v4.33.0-rc1")
    witness(
        "cellules d'un seul type",
        cell_sources(
            {"cells": [
                {"cell_type": "code", "source": ["import ", "Mathlib"]},
                {"cell_type": "markdown", "source": "import Mathlib"},
                {"cell_type": "code", "source": "#check Nat"},
            ]},
            "code",
        ) == "import Mathlib\n#check Nat",
    )

    lakes = {
        "S/a_lean": {"vendored": False, "toolchain": "v4.33.0", "packages": ["mathlib"]},
        "S/b_lean": {"vendored": False, "toolchain": "v4.35.0", "packages": ["mathlib"]},
        "S/c_lean": {"vendored": False, "toolchain": "v4.33.0", "packages": []},
        "S/upstream": {"vendored": True, "toolchain": "v4.33.0", "packages": ["mathlib"]},
    }
    witness("candidats : paquets et toolchain de l'ancre", compatible_lakes(lakes, "v4.33.0", ["Mathlib"]) == ["S/a_lean"])
    witness("sans ancre, toute toolchain", compatible_lakes(lakes, "", ["Mathlib"]) == ["S/a_lean", "S/b_lean"])
    witness("racine de toolchain fournie partout", compatible_lakes(lakes, "v4.33.0", ["Lean"]) == ["S/a_lean", "S/c_lean"])
    witness("paquet inconnu : liste vide", compatible_lakes(lakes, "v4.33.0", ["Pantograph"]) == [])

    witness("page absente", page_verdict("x", None)[1] == 1)
    witness("page perimee", page_verdict("x", "y") == ("PERIMEE : %s diverge de l'arbre -- relancer --write (le generateur est proprietaire de la page)" % PAGE, 1))
    witness("page a jour", page_verdict("x", "x")[1] == 0)

    print("%d temoin(s) en echec" % len(failures))
    return 1 if failures else 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="sortie machine")
    parser.add_argument("--write", action="store_true", help="ecrit la page")
    parser.add_argument("--check", action="store_true", help="0 si la page est a jour")
    parser.add_argument(
        "--self-test", action="store_true",
        help="temoins synthetiques des fonctions pures ; ne lit pas l'arbre",
    )
    args = parser.parse_args(argv)

    if args.self_test:
        return _self_test()

    try:
        data = collect()
    except MesureIndisponible as exc:
        # Ni --write ni --check ne s'executent : une page mesuree a moitie
        # serait une page fausse, et la page sur disque n'est pas touchee.
        print("MESURE INCONNUE : la page derivee ne peut pas etre certifiee.")
        print("Ni --write ni --check ne sont executes : la page sur disque n'est pas modifiee.")
        # La cause en DERNIER : le garde des pages derivees lit la derniere ligne.
        print("Cause : %s" % exc)
        return UNMEASURABLE_RC

    if args.json:
        _emit(json.dumps(data, indent=1, ensure_ascii=False) + "\n")
        return 0

    page = render(data)
    if args.write:
        PAGE.parent.mkdir(parents=True, exist_ok=True)
        PAGE.write_text(page, encoding="utf-8", newline="\n")
        print("ecrit : %s (%d carnets a kernel Lean, %d compagnons)" % (
            PAGE, len(data["lean_kernel_notebooks"]), len(data["companions"])))
        return 0

    if args.check:
        message, code = page_verdict(
            page, PAGE.read_text(encoding="utf-8") if PAGE.exists() else None)
        print(message)
        return code

    _emit(page)
    return 0


def _emit(text: str) -> None:
    """Ecrit du texte sur stdout en UTF-8, console ou tube : la page porte des accents."""
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    sys.stdout.write(text)


if __name__ == "__main__":
    raise SystemExit(main())
