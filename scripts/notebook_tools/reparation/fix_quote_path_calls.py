"""Reparateur deterministe des appels `git` qui citent les chemins (issue #30957).

Le classificateur `quote_path_lint` dit quels litteraux d'argv emettent des
chemins sans desactiver le citement. Ce reparateur applique la correction
canonique -- inserer `-c core.quotePath=false` juste apres la chaine `git` du
litteral, ce qui reste valide quelle que soit la position de la sous-commande :

    ["git", "ls-files"]                    -> ["git", "-c", "core.quotePath=false", "ls-files"]
    ["git", "-C", repo, "ls-tree", "-r"]   -> ["git", "-c", "core.quotePath=false", "-C", repo, "ls-tree", "-r"]

Les options globales de `git` se placent avant la sous-commande, donc insérer
en tete d'argv est sur dans les deux cas.

Deux natures de faute ne sont PAS auto-reparees :
- `runner` : le corps du runner doit injecter le drapeau lui-meme (le changer
  d'office changerait son contrat) ;
- les litteraux exemptes par un runner (`INJECTING_RUNNERS`) ne sont jamais
  touches, puisque le classificateur ne les signale pas.

Usage :
    python scripts/notebook_tools/reparation/fix_quote_path_calls.py            # plan seulement
    python scripts/notebook_tools/reparation/fix_quote_path_calls.py --apply    # ecrit
"""
from __future__ import annotations

import argparse
import ast
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from quote_path_lint import (
    INJECTING_RUNNERS,
    Offense,
    audit_source,
)

SCRIPTS_ROOT = Path(__file__).resolve().parent.parent.parent
ORGANS_DIR = Path(__file__).resolve().parent.parent
# Meme perimetre que l'organe (`tests/test_quote_path_notebook_organs.py`) :
# les repertoires entiers plus la racine de `scripts/`. Une liste de noms
# s'arreterait la ou le recensement du jour s'est arrete.
INVARIANT_DIRS = [
    ORGANS_DIR,
    SCRIPTS_ROOT / "ci",
    SCRIPTS_ROOT / "lean",
    SCRIPTS_ROOT / "coordination",
    SCRIPTS_ROOT / "audit",
]
SKIP_DIRS = {"__pycache__", "venv", ".venv", "node_modules"}

FLAG = ', "-c", "core.quotePath=false"'


def invariant_files() -> list[Path]:
    """Tout `.py` du perimetre de l'invariant."""
    files: list[Path] = []
    for base in INVARIANT_DIRS:
        if base.exists():
            files.extend(sorted(
                p for p in base.rglob("*.py")
                if not any(part in SKIP_DIRS for part in p.parts)))
    files.extend(sorted(
        p for p in SCRIPTS_ROOT.glob("*.py")
        if not any(part in SKIP_DIRS for part in p.parts)))
    return files


def _read(path: Path) -> str:
    """Lecture sans traduction de fins de ligne (CRLF preserve)."""
    with path.open("r", encoding="utf-8", newline="") as fh:
        return fh.read()


def _write(path: Path, text: str) -> None:
    with path.open("w", encoding="utf-8", newline="") as fh:
        fh.write(text)


def comparison_literals(tree: ast.AST) -> set[int]:
    """Identite des litteraux utilises comme OPERANDES de comparaison.

    Un litteral d'argv sert a lancer git ; le meme litteral peut aussi servir
    de MOTIF de reconnaissance (`cmd[:2] == ["git", "ls-tree"]`). Inserer le
    drapeau dans un motif change la comparaison au lieu de l'appel : le
    reparateur refuse ces sites et les signale pour une reecriture a la main
    (cas rencontre sur `tests/test_twin_registry_integrity.py`).
    """
    ids: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Compare):
            for operand in [node.left, *node.comparators]:
                if isinstance(operand, (ast.List, ast.Tuple)):
                    ids.add(id(operand))
    return ids


def plan_for(path: Path) -> tuple[list[Offense], list[tuple[int, int]], list[str]]:
    """Les fautes d'un fichier, les insertions a y faire, les sites manuels.

    Une insertion est `(ligne, colonne_de_fin)` du premier element (`"git"`)
    du litteral ; `ast` exprime ces colonnes en OCTETS de la ligne encodee en
    UTF-8, pas en caracteres.
    """
    text = _read(path)
    tree = ast.parse(text, filename=str(path))
    offenses = audit_source(
        text, filename=path.name, runner=INJECTING_RUNNERS.get(path.name))
    patterns = comparison_literals(tree)
    insertions: list[tuple[int, int]] = []
    manual: list[str] = []
    for off in offenses:
        if off.kind not in {"literal", "helper"} or off.node is None:
            continue
        if id(off.node) in patterns:
            manual.append(
                f"{off.message} : litteral de comparaison, reecrire le motif "
                f"(`cmd[:2] == [\"git\", \"-c\"] and \"<sous-commande>\" in cmd`)")
            continue
        first = off.node.elts[0]
        if not isinstance(first, ast.Constant):
            continue
        insertions.append((first.end_lineno, first.end_col_offset))
    return offenses, sorted(set(insertions), reverse=True), manual


def apply_insertions(text: str, insertions: list[tuple[int, int]]) -> str:
    """Insere le drapeau, de la fin du fichier vers le debut (offsets stables)."""
    lines = text.split("\n")
    for lineno, col in insertions:
        raw = lines[lineno - 1].encode("utf-8")
        head, tail = raw[:col], raw[col:]
        lines[lineno - 1] = (head + FLAG.encode("utf-8") + tail).decode("utf-8")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--apply", action="store_true",
                        help="ecrit les corrections (defaut : plan seulement)")
    parser.add_argument("--only", nargs="*", default=None,
                        help="restreindre a ces chemins (tests, mise au point)")
    args = parser.parse_args(argv)

    targets = invariant_files()
    if args.only:
        wanted = {Path(o).as_posix() for o in args.only}
        targets = [p for p in targets
                   if p.name in wanted or p.as_posix().endswith(tuple(wanted))]

    total = 0
    touched = 0
    unfixable: list[str] = []
    for path in targets:
        offenses, insertions, manual = plan_for(path)
        if not offenses:
            continue
        unfixable.extend(
            f"{path.relative_to(SCRIPTS_ROOT).as_posix()} : {o.message}"
            for o in offenses if o.kind not in {"literal", "helper"})
        unfixable.extend(
            f"{path.relative_to(SCRIPTS_ROOT).as_posix()} : {m}" for m in manual)
        if not insertions:
            continue
        touched += 1
        total += len(insertions)
        rel = path.relative_to(SCRIPTS_ROOT).as_posix()
        print(f"{rel} : {len(insertions)} insertion(s) "
              f"ligne(s) {[ln for ln, _ in insertions]}")
        if args.apply:
            text = _read(path)
            new = apply_insertions(text, insertions)
            remaining = audit_source(
                new, filename=path.name,
                runner=INJECTING_RUNNERS.get(path.name))
            if remaining:
                print(f"  RESTE {[o.message for o in remaining]}")
                return 2
            _write(path, new)

    print(f"\n{touched} fichier(s), {total} insertion(s)"
          f"{' ecrites' if args.apply else ' a ecrire'}")
    if unfixable:
        print("non auto-reparables :")
        for line in unfixable:
            print("  " + line)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
