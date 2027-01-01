#!/usr/bin/env python3
"""Contrat des carnets Rust — `:dep` en tête, C.1, C.2 (Pli 3 #27098, point 5).

Un carnet Rust s'exécute sous `evcxr`, un kernel Jupyter qui **compile chaque
cellule**. Trois contraintes en découlent, et chacune a un coût concret déjà
mesuré (`docs/reference/kernels-runtime.md` § Rust) :

1. **`:dep` en tête de carnet.** Un `:dep` ajouté plus bas **recompile tout** et
   **efface les variables typées** des cellules précédentes. Les dépendances se
   déclarent donc dans la **première cellule de code**, et nulle part ailleurs.
   Ce que l'organe refuse : un `:dep` hors de la tête. Ce qu'il ne refuse pas :
   un carnet **sans** aucune dépendance (il n'y a rien à placer) — une absence
   n'est pas un défaut, un `:dep` tardif en est un.

2. **C.1 — pas d'erreur volontaire.** Les équivalents Rust des trois motifs
   Python (`raise NotImplementedError`, `assert False`, `1/0`) sont
   `panic!`, `unimplemented!()`, `todo!()`, `unreachable!()`. Un stub qui
   `panic!()` n'est pas exécutable de bout en bout : le carnet doit tourner
   même avec les exercices non complétés. Sauf que `panic!` porte aussi les
   gardes d'entrée : un `panic!` avec message de diagnostic dans un contrôle
   (`match`, `if`) est légitime — le chemin normal ne le traverse pas — et
   n'est pas signalé (#35283). `todo!` / `unimplemented!` / `unreachable!`
   restent des stubs en toute occurrence.

3. **C.2 — exécution complète committée.** Chaque cellule de code porte un
   `execution_count` (un entier). Une cellule **sans** sortie n'est pas un
   défaut : sous `evcxr`, une cellule de déclarations (`use`, `:dep`, `fn`)
   n'affiche rien. C'est `execution_count == null` qui trahit une cellule
   jamais exécutée.

Le suffixe `-Rust` et le kernelspec canonique `rust` sont déjà reconnus par le
canon (`naming_canon.KERNEL_LANG_SUFFIXES`) : le point 4 du pli est fait. Cet
organe couvre les points 1, 2 et 3 de la liste « les validateurs ».

Sorties : `0` conforme, `1` au moins un finding (nommé), `2` **panne de
l'instrument** (carnet illisible, diff illisible) — jamais un vert muet.

Usage :

    python scripts/notebook_tools/check_rust_notebook_contract.py <carnet> ...
    python scripts/notebook_tools/check_rust_notebook_contract.py --diff origin/main...HEAD
    python scripts/notebook_tools/check_rust_notebook_contract.py --diff origin/main...HEAD --json
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any, Iterator

REPO_ROOT = Path(__file__).resolve().parents[2]

# --- Ce qui fait un carnet Rust ---------------------------------------------

RUST_SUFFIX = "-Rust.ipynb"


def is_rust_notebook(path: Path, notebook: dict[str, Any] | None = None) -> bool:
    """Vrai si le carnet est un carnet Rust (suffixe canonique ou kernelspec)."""
    if path.name.endswith(RUST_SUFFIX):
        return True
    if notebook is None:
        return False
    kernelspec = notebook.get("metadata", {}).get("kernelspec", {}) or {}
    return kernelspec.get("language") == "rust" or kernelspec.get("name") == "rust"


# --- Les trois contrôles -----------------------------------------------------

# Une ligne `:dep` : début de ligne, espaces possibles, puis `:dep` et au moins
# un espace. Le commentaire `//` est retiré avant (voir _strip_line_comments).
DEP_LINE = re.compile(r"^\s*:dep\s+\S")

# Les marqueurs d'erreur volontaire côté Rust, hors `panic!` : les trois autres
# sont des macros d'echec compile-time, toujours des stubs. `panic!` est juge
# occurrence par occurrence par `_is_stub_panic` (#35283) : un `panic!` muni
# d'un message de diagnostic, place dans un controle (`match`, `if`), est une
# garde d'entree legitime ; `panic!()` vide, un message de stub, ou un corps
# reduit au seul `panic!` reste un stub C.1.
C1_RUST_PATTERNS: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"\bunimplemented!"), "unimplemented!()"),
    (re.compile(r"\btodo!"), "todo!()"),
    (re.compile(r"\bunreachable!"), "unreachable!()"),
)

PANIC_CALL = re.compile(r"\bpanic!\s*\(")

# Marques d'un message de stub, cherchees en minuscules dans le premier
# litteral de la garde. Un message diagnostique ("caractere invalide",
# "racine du depot introuvable") ne les porte pas.
STUB_MESSAGE_MARKERS: tuple[str, ...] = (
    "todo", "not implemented", "notimplemented", "à compléter", "a completer",
    "en cours", "pas encore", "exercise", "exercice", "stub", "à faire",
)


def _panic_invocations(lines: list[str]) -> list[tuple[int, int, str]]:
    """Invocations `panic!(...)` de la source deja sans commentaires.

    Renvoie (ligne de debut, ligne de fin, arguments bruts) en respectant les
    parenthèses imbriquées et les litteraux de chaîne. Une invocation non
    fermée remonte jusqu'à la fin de la source : fail-closed, le juge la
    traitera comme un stub.
    """
    invocations: list[tuple[int, int, str]] = []
    i = 0
    while i < len(lines):
        match = PANIC_CALL.search(lines[i])
        if not match:
            i += 1
            continue
        depth, in_string, escaped = 1, False, False
        args: list[str] = []
        j, k = i, match.end()
        closed = False
        while j < len(lines):
            line = lines[j]
            while k < len(line):
                ch = line[k]
                if in_string:
                    if escaped:
                        escaped = False
                    elif ch == "\\":
                        escaped = True
                    elif ch == '"':
                        in_string = False
                elif ch == '"':
                    in_string = True
                elif ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0:
                        closed = True
                        break
                args.append(ch)
                k += 1
            if closed:
                break
            args.append("\n")
            j += 1
            k = 0
        invocations.append((i, j, "".join(args)))
        i = j + 1
    return invocations


def _first_string_literal(args: str) -> str | None:
    """Premier litteral de chaîne des arguments, ou None si l'argument n'en est pas un."""
    text = args.lstrip()
    if not text.startswith('"'):
        return None
    out: list[str] = []
    escaped = False
    for ch in text[1:]:
        if escaped:
            out.append(ch)
            escaped = False
        elif ch == "\\":
            escaped = True
        elif ch == '"':
            return "".join(out)
        else:
            out.append(ch)
    return None


def _enclosing_block(lines: list[str], start: int, end: int) -> tuple[int, int] | None:
    """Bornes (ligne d'ouverture, ligne de fermeture) du bloc `{ ... }` contenant
    l'intervalle [start, end], par equilibrage des accolades. None si l'appel
    n'est dans aucun bloc."""
    depth = 0
    open_line: int | None = None
    for j in range(start - 1, -1, -1):
        depth += lines[j].count("}") - lines[j].count("{")
        if depth < 0:
            open_line = j
            break
    if open_line is None:
        return None
    depth = 0
    for j in range(open_line, len(lines)):
        depth += lines[j].count("{") - lines[j].count("}")
        if depth == 0:
            return open_line, j
    return None


def _is_stub_panic(lines: list[str], start: int, end: int, args: str) -> bool:
    """Vrai si cet appel `panic!` est un stub d'exercice, pas une garde d'entree.

    Stub si : arguments vides (`panic!()`), premier argument non litteral
    (fail-closed : un garde qui diagnostique nomme son message), message
    portant une marque de stub, ou appel seul dans sa cellule / dans son bloc
    `{ ... }` (un corps reduit a `panic!` n'est pas un controle). Sinon, c'est
    une garde d'entree legitime : le chemin normal ne la traverse pas.
    """
    if not args.strip():
        return True
    message = _first_string_literal(args)
    if message is None:
        return True
    lowered = message.lower()
    if any(marker in lowered for marker in STUB_MESSAGE_MARKERS):
        return True
    if all(not lines[k].strip() for k in range(len(lines)) if k not in range(start, end + 1)):
        return True
    block = _enclosing_block(lines, start, end)
    if block is not None:
        open_line, close_line = block
        inner = [lines[k].strip() for k in range(open_line + 1, close_line)
                 if k not in range(start, end + 1) and lines[k].strip()]
        if not inner:
            return True
    return False


def _strip_line_comments(source: str) -> str:
    """Retire les commentaires de ligne Rust (`// ...`).

    Un motif cité dans un commentaire n'est pas une erreur : `// TODO etudiant :
    // ne pas panic!()` est un commentaire, pas un appel. Les commentaires de
    bloc (`/* ... */`) sont retires aussi, ligne par ligne, pour la meme raison.
    """
    without_block = re.sub(r"/\*.*?\*/", " ", source, flags=re.DOTALL)
    lines = []
    for line in without_block.splitlines():
        idx = line.find("//")
        lines.append(line if idx < 0 else line[:idx])
    return "\n".join(lines)


def _code_cells(notebook: dict[str, Any]) -> Iterator[tuple[int, dict[str, Any]]]:
    for index, cell in enumerate(notebook.get("cells", []) or []):
        if cell.get("cell_type") == "code":
            yield index, cell


def _cell_source(cell: dict[str, Any]) -> str:
    source = cell.get("source", "")
    if isinstance(source, list):
        return "".join(source)
    return str(source)


def check_notebook(path: Path) -> list[dict[str, Any]]:
    """Renvoie les findings d'un carnet (liste vide = conforme)."""
    findings: list[dict[str, Any]] = []
    try:
        notebook = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return [{
            "notebook": str(path),
            "code": "NOTEBOOK_ILLISIBLE",
            "cell": None,
            "message": "carnet illisible ({}) : l'instrument ne peut pas juger, "
                       "ce n'est pas un vert".format(exc),
        }]

    if not is_rust_notebook(path, notebook):
        return findings

    # 1. `:dep` en tete, et nulle part ailleurs.
    dep_cells: list[int] = []
    for index, cell in _code_cells(notebook):
        source = _strip_line_comments(_cell_source(cell))
        if any(DEP_LINE.match(line) for line in source.splitlines()):
            dep_cells.append(index)
    if dep_cells:
        first_code = next((i for i, _ in _code_cells(notebook)), None)
        if dep_cells[0] != first_code:
            findings.append({
                "notebook": str(path),
                "code": "DEP_TARDIVE",
                "cell": dep_cells[0],
                "message": "`:dep` dans la cellule {} alors que la premiere cellule "
                           "de code est la cellule {} : un `:dep` tardif recompile "
                           "tout et efface les variables typees.".format(
                               dep_cells[0], first_code),
            })
        for index in dep_cells[1:]:
            findings.append({
                "notebook": str(path),
                "code": "DEP_TARDIVE",
                "cell": index,
                "message": "`:dep` dans la cellule {} : les dependances se "
                           "declarent dans la premiere cellule de code, une "
                           "seule fois.".format(index),
            })

    # 2. C.1 -- pas d'erreur volontaire. `todo!` / `unimplemented!` /
    # `unreachable!` sont des stubs en toute occurrence ; `panic!` est juge
    # occurrence par occurrence (#35283) : garde d'entree legitime quand il
    # porte un message de diagnostic et vit dans un controle, stub sinon.
    for index, cell in _code_cells(notebook):
        source = _strip_line_comments(_cell_source(cell))
        for pattern, label in C1_RUST_PATTERNS:
            if pattern.search(source):
                findings.append({
                    "notebook": str(path),
                    "code": "C1_RUST",
                    "cell": index,
                    "message": "`{}` dans la cellule {} : equivalent Rust de "
                               "`raise NotImplementedError` (C.1) -- un stub "
                               "d'exercice ne doit pas faire echouer le carnet "
                               "au moment de l'execution.".format(label, index),
                })
        lines = source.splitlines()
        for start, end, args in _panic_invocations(lines):
            if _is_stub_panic(lines, start, end, args):
                findings.append({
                    "notebook": str(path),
                    "code": "C1_RUST",
                    "cell": index,
                    "message": "`panic!` (ligne {} de la cellule {}) : stub "
                               "d'exercice (C.1) -- un stub ne doit pas faire "
                               "echouer le carnet au moment de l'execution. Un "
                               "`panic!` de garde d'entree porte un message de "
                               "diagnostic et vit dans un controle.".format(
                                   start + 1, index),
                })

    # 3. C.2 -- execution complete commitee.
    for index, cell in _code_cells(notebook):
        if cell.get("execution_count") is None:
            findings.append({
                "notebook": str(path),
                "code": "C2_EXEC",
                "cell": index,
                "message": "cellule {} sans `execution_count` : elle n'a pas ete "
                           "executee (C.2/H.3).".format(index),
            })

    return findings


def _changed_notebooks(diff_range: str, repo_root: Path) -> list[Path]:
    """Carnets `.ipynb` touches par un range de diff (ajouts et modifications)."""
    proc = subprocess.run(
        ["git", "diff", "--name-only", "-z", "--diff-filter=AM",
         diff_range, "--", "*.ipynb"],
        capture_output=True, cwd=str(repo_root), text=True,
        encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        raise RuntimeError("git diff illisible pour le range {!r} : {}".format(
            diff_range, proc.stderr.strip() or "code {}".format(proc.returncode)))
    names = [n for n in proc.stdout.split("\0") if n]
    return [repo_root / name for name in names]


def run(notebooks: list[Path], repo_root: Path = REPO_ROOT) -> tuple[int, dict[str, Any]]:
    """Controle un lot de carnets. Retourne (rc, rapport)."""
    findings: list[dict[str, Any]] = []
    errors: list[dict[str, Any]] = []
    checked = 0
    for path in notebooks:
        try:
            exists = path.exists()
        except OSError as exc:  # pragma: no cover - acces refuse
            errors.append({"notebook": str(path), "message": str(exc)})
            continue
        if not exists:
            errors.append({"notebook": str(path),
                           "message": "carnet absent du disque"})
            continue
        checked += 1
        findings.extend(check_notebook(path))
    report = {
        "checked": checked,
        "findings": findings,
        "errors": errors,
        "rc": 1 if findings else (2 if errors else 0),
    }
    return report["rc"], report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("notebooks", nargs="*", help="carnets a controler")
    parser.add_argument("--diff", help="range de diff (ex. origin/main...HEAD)")
    parser.add_argument("--repo-root", default=str(REPO_ROOT),
                        help="racine du depot (pour le diff)")
    parser.add_argument("--json", action="store_true", help="sortie machine")
    args = parser.parse_args(argv)

    repo_root = Path(args.repo_root).resolve()
    notebooks = [Path(n) for n in args.notebooks]
    if args.diff:
        try:
            notebooks.extend(_changed_notebooks(args.diff, repo_root))
        except RuntimeError as exc:
            print(json.dumps({"rc": 2, "error": str(exc)}, ensure_ascii=False))
            return 2
    if not notebooks:
        print(json.dumps({"rc": 0, "checked": 0, "findings": [], "errors": [],
                          "note": "aucun carnet a controler"},
                         ensure_ascii=False))
        return 0

    rc, report = run(notebooks, repo_root=repo_root)
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        for finding in report["findings"]:
            print("[{code}] {notebook} (cellule {cell}) : {message}".format(
                code=finding["code"], notebook=finding["notebook"],
                cell=finding["cell"], message=finding["message"]))
        for error in report["errors"]:
            print("[ERREUR] {notebook} : {message}".format(
                notebook=error["notebook"], message=error["message"]))
        print("{checked} carnet(s) controle(s), {n} finding(s), {e} erreur(s)".format(
            checked=report["checked"], n=len(report["findings"]),
            e=len(report["errors"])))
    return rc


if __name__ == "__main__":
    sys.exit(main())
