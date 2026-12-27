"""Index local des declarations Mathlib -- construction hors reseau (T4, #29828).

Le prover (`agent_tests/prover/tools.py::search_mathlib_lemmas`) interroge
aujourd'hui trois sources : sa base de connaissances, le serveur LSP Lean, et
LeanExplore -- un service **reseau**. Aucune de ces sources ne repond quand le
reseau est coupe ou qu'aucun serveur Lean ne tourne ; la premiere est
specifique aux enonces deja traites.

Cet organe construit, a partir des **sources** de la Mathlib epinglee, un
index JSONL des declarations (nom, type, docstring, fichier, ligne) que
n'importe quel outil peut interroger sans reseau et sans Lean.

La construction est un **scan statique** des fichiers `.lean` : aucun `lake`,
aucun `#print`, aucun reseau. Le resultat ne depend que du contenu des
sources epinglees ; deux constructions sur le meme commit donnent le meme
index (les enregistrements sont tries, l'ordre de parcours ne change rien).

Usage :

    python scripts/lean/mathlib_decl_index.py \
        --mathlib-root "<projet>/.lake/packages/mathlib" \
        --out "<LOCALAPPDATA>/CoursIA/mathlib-index/<rev>.jsonl"

L'index **n'est pas** un artefact de depot : au-dela de 512 Ko il reste hors
depot, et le chemin est cite dans le corps de la PR (#29828 T4).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import time
from pathlib import Path
from typing import Iterator, Optional

SCRIPT_VERSION = "1.0.0"

#: Mots-cles de declaration retenus. `variable`, `notation`, `namespace`,
#: `section`, `open`, `import` et `set_option` ne produisent pas de
#: declaration nommable : ils sont ignores.
DECL_KEYWORDS = (
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "instance",
    "structure",
    "class",
    "inductive",
    "opaque",
    "axiom",
    "example",
)

#: Modificateurs qui peuvent preceder le mot-cle de declaration.
_MODIFIERS = (
    "private",
    "protected",
    "noncomputable",
    "scoped",
    "local",
    "unsafe",
    "partial",
    "mutual",
    "nonrec",
    "inline",
    "monadic",
)

_DECL_RE = re.compile(
    r"^(?P<attrs>@\[[^\]]*\]\s*)?"
    r"(?P<mods>(?:(?:" + "|".join(_MODIFIERS) + r")\s+)*)"
    r"(?P<kw>" + "|".join(DECL_KEYWORDS) + r")\s+"
    r"(?P<name>[^\s:(\[{]+)"
)

#: Longueur maximale du fragment de tete conserve par declaration. Au-dela,
#: la coupe est signalee : un type qui deborde est un type approximatif.
MAX_HEADER_CHARS = 800

_OPEN = "([{"
_CLOSE = ")]}"


def _strip_quoted_name(name: str) -> str:
    """Retire les guillemets « » d'un identifiant Lean."""
    name = name.strip()
    if len(name) >= 2 and name[0] == "«" and name[-1] == "»":
        return name[1:-1]
    return name


def iter_lean_files(mathlib_root: Path) -> Iterator[Path]:
    """Parcourt les fichiers `.lean` de l'arbre Mathlib, dans un ordre stable."""
    for path in sorted(mathlib_root.rglob("*.lean")):
        if path.is_file():
            yield path


def _read_docstring_block(lines: list[str], start: int) -> tuple[Optional[str], int]:
    """Lit un bloc de docstring `/-- ... -/` a partir de `start`.

    Retourne (docstring ou None, index de la premiere ligne apres le bloc).
    """
    first = lines[start]
    open_at = first.find("/--")
    if open_at < 0:
        return None, start
    body = first[open_at + 3:]
    close_at = body.find("-/")
    if close_at >= 0:
        return body[:close_at].strip(), start + 1
    chunks = [body]
    index = start + 1
    while index < len(lines):
        line = lines[index]
        close_at = line.find("-/")
        if close_at >= 0:
            chunks.append(line[:close_at])
            return "\n".join(chunks).strip(), index + 1
        chunks.append(line)
        index += 1
    return "\n".join(chunks).strip(), index


def _scan_type(text: str) -> tuple[str, bool]:
    """Extrait le type d'une declaration depuis le fragment de tete.

    `text` est le fragment qui suit le nom. Retourne (type, tronque) : le
    type est ce qui suit le premier `:` de premier niveau, jusqu'a `:=` ou la
    fin du fragment. `tronque` dit si la coupe a ete atteinte.
    """
    depth = 0
    colon_at = -1
    index = 0
    length = len(text)
    while index < length:
        char = text[index]
        if char in _OPEN:
            depth += 1
        elif char in _CLOSE:
            depth = max(0, depth - 1)
        elif char == ":" and depth == 0:
            if text[index:index + 2] == ":=":
                break
            if colon_at < 0:
                colon_at = index
            else:
                break
        elif depth == 0 and text[index:index + 2] == ":=":
            break
        index += 1
    truncated = index >= length and length >= MAX_HEADER_CHARS
    if colon_at < 0:
        return "", truncated
    end = index
    while end > colon_at and text[end - 1].isspace():
        end -= 1
    return " ".join(text[colon_at + 1:end].split()), truncated


def parse_declarations(text: str, rel_path: str) -> list[dict]:
    """Extrait les declarations nommees d'un fichier Lean.

    Chaque enregistrement porte : `name`, `kind`, `type`, `docstring`,
    `file`, `line`, et `type_truncated` quand la coupe a ete atteinte.
    """
    lines = text.splitlines()
    records: list[dict] = []
    pending_doc: Optional[str] = None
    index = 0
    while index < len(lines):
        line = lines[index]
        stripped = line.strip()

        # Un docstring precede la declaration suivante.
        if "/--" in stripped:
            doc, index = _read_docstring_block(lines, index)
            pending_doc = doc
            continue

        if not stripped or stripped.startswith("--"):
            index += 1
            continue

        match = _DECL_RE.match(stripped)
        if not match:
            index += 1
            continue

        name = _strip_quoted_name(match.group("name"))
        if not name or name.startswith("«"):
            index += 1
            continue

        # La tete de la declaration peut se poursuivre sur les lignes
        # suivantes : on assemble le fragment qui suit le nom.
        header_parts: list[str] = []
        cursor = index
        column = match.end("name")
        truncated = False
        while cursor < len(lines):
            piece = lines[cursor][column:] if cursor == index else lines[cursor]
            header_parts.append(piece)
            joined = "\n".join(header_parts)
            if len(joined) >= MAX_HEADER_CHARS:
                truncated = True
                break
            if _header_complete(joined):
                break
            cursor += 1
        header = "\n".join(header_parts)
        kind = match.group("kw")
        type_truncated = False
        if kind in ("structure", "class", "inductive"):
            # Le type d'une structure est l'ensemble de ses champs : le
            # fragment utile est l'entete (parametres, classe mere). Il est
            # signale comme approximatif : il ne porte pas les champs.
            type_text = _structure_header(header)
            type_approximate = True
        else:
            type_text, type_truncated = _scan_type(header)
            type_approximate = False
        records.append({
            "name": name,
            "kind": kind,
            "type": type_text,
            "docstring": (pending_doc or "").strip(),
            "file": rel_path,
            "line": index + 1,
            "type_truncated": bool(truncated or (kind not in ("structure", "class", "inductive") and type_truncated)),
            "type_approximate": type_approximate,
        })
        pending_doc = None
        index = cursor + 1
    return records


def _header_complete(header: str) -> bool:
    """Vrai si le fragment de tete contient deja la fin de la declaration.

    Une tete est complete quand elle porte `:=` ou `where`. Le dernier cas
    (une declaration dont le type est coupe a la ligne) est heuristique : le
    type est alors marque approximatif.
    """
    depth = 0
    for index, char in enumerate(header):
        if char in _OPEN:
            depth += 1
        elif char in _CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0 and header[index:index + 2] == ":=":
            return True
        elif depth == 0 and header[index:index + 6] == " where":
            return True
    return False


def _structure_header(header: str) -> str:
    """Entete d'une structure, d'une classe ou d'une inductive.

    Le type reel d'une structure est l'ensemble de ses champs : l'entete
    (parametres, classe mere) est la part utile et stable. Elle est rendue
    telle quelle, et l'enregistrement porte `type_approximate: true`.
    """
    cut = header.find(" where")
    text = header if cut < 0 else header[:cut]
    text = " ".join(text.split())
    return text.strip().rstrip(":").strip()


def build_index(mathlib_root: Path, out_path: Path,
                manifest_path: Optional[Path] = None) -> dict:
    """Construit l'index JSONL et retourne son manifeste.

    Les enregistrements sont tries par (nom, fichier, ligne) : la construction
    est reproductible a l'identique pour un meme commit de sources.
    """
    mathlib_root = Path(mathlib_root)
    out_path = Path(out_path)
    started = time.time()
    records: list[dict] = []
    files = 0
    for path in iter_lean_files(mathlib_root):
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        files += 1
        rel = path.relative_to(mathlib_root).as_posix()
        records.extend(parse_declarations(text, rel))
    records.sort(key=lambda rec: (rec["name"], rec["file"], rec["line"]))
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8", newline="\n") as handle:
        for record in records:
            handle.write(json.dumps(record, ensure_ascii=False, sort_keys=True))
            handle.write("\n")
    elapsed = time.time() - started
    manifest = {
        "script_version": SCRIPT_VERSION,
        "mathlib_root": str(mathlib_root),
        "mathlib_rev": read_pinned_rev(mathlib_root),
        "files_scanned": files,
        "declarations": len(records),
        "bytes": out_path.stat().st_size,
        "build_seconds": round(elapsed, 3),
        "index_path": str(out_path),
    }
    if manifest_path is not None:
        manifest_path.parent.mkdir(parents=True, exist_ok=True)
        manifest_path.write_text(
            json.dumps(manifest, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
            encoding="utf-8", newline="\n")
    return manifest


def read_pinned_rev(mathlib_root: Path) -> Optional[str]:
    """Lit le commit epingle de Mathlib dans le manifeste du projet.

    Le manifeste est cherche dans les repertoires parents de l'arbre Mathlib
    (`.lake/packages/mathlib` -> `.lake/lake-manifest.json` ou
    `lake-manifest.json`). Retourne None si rien n'est trouve : l'index
    reste valable, il perd seulement son rattachement a une revision.
    """
    current = Path(mathlib_root).resolve()
    for parent in list(current.parents)[:6]:
        for candidate in (parent / "lake-manifest.json",
                          parent / ".lake" / "lake-manifest.json"):
            if candidate.is_file():
                try:
                    data = json.loads(candidate.read_text(encoding="utf-8"))
                except (OSError, ValueError):
                    continue
                for package in data.get("packages", []):
                    if package.get("name") == "mathlib":
                        return package.get("rev")
    return None


def default_out_path(mathlib_root: Path) -> Path:
    """Chemin par defaut de l'index : hors depot, sous le profil de l'agent."""
    rev = read_pinned_rev(mathlib_root) or "local"
    base = os.environ.get("LOCALAPPDATA") or str(Path.home() / ".local" / "share")
    return Path(base) / "CoursIA" / "mathlib-index" / f"mathlib-{rev}.jsonl"


def main(argv: Optional[list[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Construit un index local des declarations Mathlib (hors reseau).")
    parser.add_argument(
        "--mathlib-root", required=True,
        help="Racine de l'arbre Mathlib epingle (`.lake/packages/mathlib`).")
    parser.add_argument(
        "--out", default=None,
        help="Chemin du JSONL ecrit. Par defaut : profil de l'agent, hors depot.")
    parser.add_argument(
        "--manifest", default=None,
        help="Chemin du manifeste JSON (rev, duree, nombre de declarations).")
    args = parser.parse_args(argv)

    mathlib_root = Path(args.mathlib_root)
    if not mathlib_root.is_dir():
        print(f"ERREUR : racine Mathlib introuvable : {mathlib_root}", file=sys.stderr)
        return 2
    out_path = Path(args.out) if args.out else default_out_path(mathlib_root)
    manifest_path = Path(args.manifest) if args.manifest else out_path.with_suffix(".manifest.json")
    manifest = build_index(mathlib_root, out_path, manifest_path)
    print(json.dumps(manifest, ensure_ascii=False, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
