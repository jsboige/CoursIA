"""Genere la page d'index des outils de premier niveau de scripts/notebook_tools.

La page `docs/reference/notebook-tools-index.md` est une page derivee : elle est
ecrite par ce script et jamais a la main (meme modele que les pages Lean derivees
et le census Pyodide). Elle repond a la remarque du mainteneur du 29/12 sur
#35651 : un controle CI qui vire au rouge nomme un script que ni l'agent ni le
lecteur ne peut trouver.

Une ligne par outil de premier niveau (les `.py` du dossier, hors nom commencant
par `_`), avec :

* le role -- premiere ligne de la docstring du module ;
* les fichiers de CI qui citent son nom (workflow, `scripts/ci/`, pre-commit),
  ou `aucun` -- une mention dans un commentaire compte : c'est une citation,
  pas un cablage effectif (relecture #35685) ;
* les autres outils du dossier dont le texte contient son identifiant.

Controle negatif : un outil SANS docstring n'est jamais absent de la page -- il
apparait avec la mention `(pas de docstring)`. Une page qui perdrait des lignes
serait un mensonge, pas un index.

Usage :

    python scripts/notebook_tools/notebook_tools_index.py --write
    python scripts/notebook_tools/notebook_tools_index.py --check
"""

from __future__ import annotations

import argparse
import ast
import difflib
import re
import sys
from pathlib import Path

TOOLS_DIR = Path("scripts") / "notebook_tools"
DEFAULT_OUT = Path("docs") / "reference" / "notebook-tools-index.md"

NO_DOCSTRING = "(pas de docstring)"
NO_CALLER = "aucun"
MAX_ROLE_CHARS = 140
MAX_REFS = 3
MAX_SCANNED_BYTES = 2_000_000

IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")

CI_ROOTS = (
    Path(".github") / "workflows",
    Path("scripts") / "ci",
)
CI_FILES = (Path(".pre-commit-config.yaml"),)

# Artefacts de build local : ils ne sont pas des citations de CI. La collecte
# parcourait *tout* fichier des racines CI, donc les `__pycache__/*.pyc`
# produits par un simple `python` local etaient comptes comme des citations --
# et la page derivee devenait dependante de la machine (le `--check` echouait
# sur un poste ayant execute Python, jamais sur le runner propre du cron).
DOSSIERS_ARTIFACTS = ("__pycache__",)
SUFFIXES_ARTIFACTS = frozenset({".pyc", ".pyo"})


def _est_artifact_local(path: Path) -> bool:
    """Un artefact de build local n'est jamais une citation de CI."""
    if any(part in DOSSIERS_ARTIFACTS for part in path.parts):
        return True
    return path.suffix in SUFFIXES_ARTIFACTS


def find_root(start: Path | None = None) -> Path:
    """Racine du depot (deux niveaux au-dessus de ce fichier)."""
    here = (start or Path(__file__).resolve()).resolve()
    for candidate in [here, *here.parents]:
        if (candidate / TOOLS_DIR).is_dir() and (candidate / "docs").is_dir():
            return candidate
    raise SystemExit("racine du depot introuvable : aucun dossier scripts/notebook_tools")


def list_tools(root: Path) -> list[Path]:
    """Outils de premier niveau, tries par nom."""
    folder = root / TOOLS_DIR
    return sorted(
        (p for p in folder.glob("*.py") if not p.name.startswith("_")),
        key=lambda p: p.name,
    )


def first_docstring_line(path: Path) -> str | None:
    """Premiere ligne utile de la docstring du module, ou None si absente."""
    try:
        tree = ast.parse(path.read_text(encoding="utf-8"))
    except (OSError, SyntaxError):
        return None
    doc = ast.get_docstring(tree)
    if not doc:
        return None
    for line in doc.strip().splitlines():
        cleaned = line.strip()
        if cleaned:
            return cleaned
    return None


def _read(path: Path) -> str:
    try:
        if path.stat().st_size > MAX_SCANNED_BYTES:
            return ""
        return path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""


def _scan(files: list[Path], stems: dict[str, str], labels: dict[Path, str]) -> dict[str, list[str]]:
    """ associe chaque outil aux fichiers qui le mentionnent (identifiant ou nom de fichier). """
    hits: dict[str, list[str]] = {}
    for path in files:
        text = _read(path)
        if not text:
            continue
        label = labels.get(path, path.name)
        found: set[str] = set()
        for token in IDENTIFIER.findall(text):
            name = stems.get(token)
            # Un fichier se cite lui-meme (son propre nom, sa docstring) : ce
            # n'est pas une reference, c'est son identite.
            if name and name == path.name:
                continue
            if name and name not in found:
                found.add(name)
        for name in found:
            hits.setdefault(name, [])
            if label not in hits[name]:
                hits[name].append(label)
    return hits


def _scan_by_filename(files: list[Path], names: list[str], labels: dict[Path, str]) -> dict[str, list[str]]:
    """References par NOM DE FICHIER litteral -- la methode du corps de #35660.

    Elle est rejouable telle quelle par le lecteur :

        git grep -l -F "<nom_du_script>" -- .github/workflows scripts/ci .pre-commit-config.yaml

    On la reproduit ici sans dependre de `git` (la page doit pouvoir etre regeneree
    sur un arbre qui n'est pas un depot), sur les memes trois arbres et le meme
    type de fichier : tout fichier, quelle que soit son extension.
    """
    hits: dict[str, list[str]] = {}
    for path in files:
        text = _read(path)
        if not text:
            continue
        label = labels.get(path, path.name)
        for name in names:
            if name in text:
                # Un fichier porte son propre nom : ce n'est pas un appel.
                if Path(label).name == name:
                    continue
                bucket = hits.setdefault(name, [])
                if label not in bucket:
                    bucket.append(label)
    return hits


def collect_references(root: Path, tools: list[Path]) -> tuple[dict[str, list[str]], dict[str, list[str]]]:
    """References CI et references entre outils, par nom d'outil."""
    stems = {p.stem: p.name for p in tools}

    ci_files: list[Path] = []
    ci_labels: dict[Path, str] = {}
    for sub in CI_ROOTS:
        base = root / sub
        if not base.exists():
            continue
        for path in sorted(base.rglob("*")):
            if path.is_file() and not _est_artifact_local(path):
                ci_files.append(path)
                ci_labels[path] = path.relative_to(root).as_posix()
    for rel in CI_FILES:
        path = root / rel
        if path.is_file():
            ci_files.append(path)
            ci_labels[path] = rel.as_posix()

    tool_files = [p for p in tools if p.name != Path(__file__).name]
    tool_labels = {p: f"{TOOLS_DIR.as_posix()}/{p.name}" for p in tool_files}

    ci_hits = _scan_by_filename(ci_files, [p.name for p in tools], ci_labels)
    tool_hits = _scan(tool_files, stems, tool_labels)
    return ci_hits, tool_hits


def _cell(text: str) -> str:
    """Cellule de tableau : un seul texte, echappe, tronque."""
    flat = " ".join(text.split())
    flat = flat.replace("|", "\\|")
    if len(flat) > MAX_ROLE_CHARS:
        flat = flat[: MAX_ROLE_CHARS - 1].rstrip() + "…"
    return flat


def _refs_cell(labels: list[str]) -> str:
    if not labels:
        return NO_CALLER
    shown = ", ".join(f"`{label}`" for label in labels[:MAX_REFS])
    if len(labels) > MAX_REFS:
        shown += f" (+{len(labels) - MAX_REFS})"
    return shown


def render(root: Path) -> tuple[str, dict[str, int]]:
    """Rend la page et les compteurs de la mesure."""
    tools = list_tools(root)
    ci_hits, tool_hits = collect_references(root, tools)

    rows: list[tuple[str, str, str, str]] = []
    without_doc = 0
    cited_by_ci = 0
    for tool in tools:
        role = first_docstring_line(tool)
        if role is None:
            role = NO_DOCSTRING
            without_doc += 1
        ci_refs = ci_hits.get(tool.name, [])
        if ci_refs:
            cited_by_ci += 1
        rows.append(
            (
                tool.name,
                _cell(role),
                _refs_cell(ci_refs),
                _refs_cell(tool_hits.get(tool.name, [])),
            )
        )

    lines = [
        "<!-- FICHIER GÉNÉRÉ par scripts/notebook_tools/notebook_tools_index.py"
        " -- ne pas éditer à la main. -->",
        "",
        "# Index des outils de `scripts/notebook_tools`",
        "",
        "**Méthode.** « Cité par (CI) » compte les fichiers de "
        "`.github/workflows`, `scripts/ci/` et `.pre-commit-config.yaml` dont le "
        "texte contient le nom de l'outil — une mention dans un commentaire "
        "compte : c'est une citation, pas un câblage effectif. « Appelé par "
        "(autres outils) » compte les autres outils du dossier dont le texte "
        "contient l'identifiant de l'outil (un import, le plus souvent).",
        "",
        "Page dérivée : elle est régénérée par "
        "`python scripts/notebook_tools/notebook_tools_index.py --write`, "
        "puis `--check` (exit 1 dès que la page et l'arbre divergent). "
        "Elle est livrée par le cron `derived-pages-cron.yml`, jamais par une "
        "PR de contenu.",
        "",
        "Elle répond à la remarque du mainteneur du 29/12 sur #35651 : un "
        "contrôle CI qui vire au rouge nomme un script que ni l'agent ni le "
        "lecteur ne pouvait trouver. Les deux catalogues "
        "(`scripts/notebook_tools/README.md` et "
        "`docs/reference/scripts-reference.md`) en donnent une version courte "
        "et choisie ; cette page est la version exhaustive et mécanique.",
        "",
        "## Couverture",
        "",
        f"- Outils de premier niveau : **{len(tools)}**",
        f"- Dont cités par au moins un contrôle CI : **{cited_by_ci}**",
        f"- Sans docstring (mentionnés comme tels, jamais effacés) : **{without_doc}**",
        "",
        "## Table des outils",
        "",
        "| Outil | Rôle (1re ligne de la docstring) | Cité par (CI) | Appelé par (autres outils) |",
        "|---|---|---|---|",
    ]
    for name, role, ci_refs, tool_refs in rows:
        lines.append(f"| `{name}` | {role} | {ci_refs} | {tool_refs} |")
    lines.append("")

    stats = {
        "outils": len(tools),
        "cites_par_ci": cited_by_ci,
        "sans_docstring": without_doc,
    }
    return "\n".join(lines), stats


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, default=None, help="racine du depot")
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT, help="chemin de la page")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true", help="ecrit la page")
    group.add_argument("--check", action="store_true", help="verifie la page commitee")
    args = parser.parse_args(argv)

    root = args.root.resolve() if args.root else find_root()
    out = args.out if args.out.is_absolute() else root / args.out

    page, stats = render(root)

    if args.write:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(page, encoding="utf-8", newline="\n")
        print(
            f"ecrit {out.relative_to(root)} : {stats['outils']} outils, "
            f"{stats['cites_par_ci']} cites par un controle CI, "
            f"{stats['sans_docstring']} sans docstring"
        )
        return 0

    if args.check:
        if not out.exists():
            print(f"ECHEC : {out} est absent -- lancer --write")
            return 1
        committed = out.read_text(encoding="utf-8")
        if committed == page:
            print(
                f"CONFORME : {out.relative_to(root)} -- {stats['outils']} outils, "
                f"{stats['cites_par_ci']} cites par un controle CI, "
                f"{stats['sans_docstring']} sans docstring"
            )
            return 0
        diff = list(
            difflib.unified_diff(
                committed.splitlines(),
                page.splitlines(),
                fromfile=f"{out.name} (commite)",
                tofile=f"{out.name} (genere)",
                lineterm="",
                n=1,
            )
        )
        print("ECHEC : la page commitee diverge de l'arbre")
        print("\n".join(diff[:60]))
        return 1

    print(page, end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
