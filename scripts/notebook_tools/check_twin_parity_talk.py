#!/usr/bin/env python3
"""Discours de parité des carnets portés — Rust ET C# (CoursIA#30919).

Un carnet porté (Rust, C#) ne parle **ni** de son propre contrôle de conformité,
**ni** d'un numéro de cellule de sa source. Au plus une phrase, dans la
conclusion, dit sa fidélité au jumeau ; le reste du carnet ne se commente pas.

Cette règle était mesurée par le harnais nb_coder (`jsboige-mcp-servers`,
`servers/sk-agent/harness/nb_coder/nb_coder_rust_hygiene.py`, fonction
`parity_talk`), mais **seulement** sur les carnets que le tapis produit. Aucun
organe du dépôt ne la mesurait sur l'arbre : `check_rust_notebook_contract.py`
filtre les `-Rust.ipynb` mais ne porte que `:dep` en tête, C.1 et C.2.

Cet organe est le port de la mesure de l'harnais vers l'arbre, dans **les deux
directions** :

- **Rust** (`split_rust`) : le port nomme son attestation `rust_conformance.d/` ;
- **C#** (`split_csharp`) : la parité C# vit hors du carnet, dans
  `twin_pairs.d/` et la garde `twin-parity-changed` ; le port C# ne nomme donc
  aucun `rust_conformance.d/` (CoursIA#30919, PyDS-02, 22/12).

Les **mots** sont les mêmes dans les deux directions : un port qui annonce «
conforme au registre de conformité » est le même défaut, en Rust ou en C#. Ce
qui diffère, c'est le registre que chaque direction nomme. C'est pourquoi les
regex sont reprises de l'harnais **telles quelles** (PR `jsboige-mcp-servers`
#2425) : une détection voisine n'aurait pas la même mesure, et la comparaison
avec l'harnais n'aurait plus de sens.

Ce qui n'est **pas** mesuré ici, et qui reste au relecteur : le nombre de
phrases de fidélité au jumeau (la règle en autorise une, dans la conclusion).
L'harnais ne le compte pas non plus ; le porter serait inventer une détection
voisine.

Sorties : `0` conforme, `1` au moins un finding (nommé, carnet et cellule),
`2` **panne de l'instrument** (port absent, diff illisible) — jamais un vert
muet. Un carnet illisible est un finding nommé (`NOTEBOOK_ILLISIBLE`, donc rc 1)
et non un carnet conforme. Deux codes selon la moitié de la règle : `PARITY_TALK`
(le carnet parle de son contrôle de conformité) et `SOURCE_CELL_REF` (il cite
un numéro de cellule de la source).

Usage :

    python scripts/notebook_tools/check_twin_parity_talk.py <carnet> ...
    python scripts/notebook_tools/check_twin_parity_talk.py --diff origin/main...HEAD
    python scripts/notebook_tools/check_twin_parity_talk.py --diff origin/main...HEAD --json
    python scripts/notebook_tools/check_twin_parity_talk.py --tree
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]

# --- Les trois suffixes du jumelage -----------------------------------------

RUST_SUFFIX = "-Rust.ipynb"
CSHARP_SUFFIX = "-CSharp.ipynb"
PYTHON_SUFFIX = "-Python.ipynb"

#: Les suffixes qui font un **port** (un carnet dont la source est un jumeau
#: Python). Le reste de l'arbre n'est pas concerné par la règle.
PORT_SUFFIXES = (RUST_SUFFIX, CSHARP_SUFFIX)

#: Les deux moitiés de la règle n'ont pas le même remède : un constat les nomme.
FINDING_CODES = {
    "talk": "PARITY_TALK",            # le carnet parle de son contrôle de conformité
    "cell-ref": "SOURCE_CELL_REF",    # il cite un numéro de cellule de la source
}

# --- Les motifs (repris de l'harnais, PR jsboige-mcp-servers #2425) ---------
#
# Le discours de parité, en deux directions. Les MOTS sont les mêmes dans les
# deux : un port qui annonce son propre contrôle de conformité, ou qui cite la
# source par un numéro de cellule, est le même défaut quelle que soit sa
# langue. Seul le registre que chaque direction nomme diffère :
# `rust_conformance.d/` pour les ports Rust, `twin_pairs.d/` et la garde
# `twin-parity-changed` pour les ports C#.
_PARITY_CODE_CORE = (r"registre de conformit|conformance|parit[ée] (?:avec|python|du jumeau|stricte)"
                     r"|(?:jumeau|carnet|source|sortie|version)s? python|comme en python|identique au python")
_PARITY_MD_CORE = r"registre de conformit|conformance|garde de parit[ée]|mesure de parit[ée]"
# Rust : le port nomme son attestation `rust_conformance.d/`.
_PARITY_CODE_RE = re.compile(r"(?i)rust_conformance|" + _PARITY_CODE_CORE)
_PARITY_MD_RE = re.compile(r"(?i)rust_conformance|twin_pairs|" + _PARITY_MD_CORE)
# C# : la parité vit hors du carnet, dans `twin_pairs.d/` et la garde
# `twin-parity-changed` — le port C# ne nomme aucun `rust_conformance.d/`.
_PARITY_CODE_RE_CS = re.compile(r"(?i)twin_pairs|twin-parity-changed|" + _PARITY_CODE_CORE)
_PARITY_MD_RE_CS = re.compile(r"(?i)twin_pairs|twin-parity-changed|" + _PARITY_MD_CORE)
_CELL_REF_RE = re.compile(r"(?i)\bcellules?\s+(?:n[o°]\s*)?\d+")


# --- Le découpage des sources (repris de l'harnais) --------------------------

def _text(value: Any) -> str:
    return "".join(value) if isinstance(value, list) else str(value or "")


def _source(cell: dict) -> str:
    return _text(cell.get("source"))


def split_rust(src: str) -> tuple[str, str, str]:
    """`(code, comments, strings)` d'une source Rust, chacun ayant les autres
    en blanc : meme longueur, memes retours a la ligne. Chaines brutes, litteraux
    de caractere et durees de vie sont distingues."""
    code, comm, strs = [], [], []
    i, n = 0, len(src)

    def put(kind: int, text: str) -> None:
        blank = "".join(c if c == "\n" else " " for c in text)
        for k, buf in enumerate((code, comm, strs)):
            buf.append(text if k == kind else blank)

    while i < n:
        c = src[i]
        if src.startswith("//", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            put(1, src[i:j])
        elif src.startswith("/*", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("/*", j):
                    depth, j = depth + 1, j + 2
                elif src.startswith("*/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            put(1, src[i:j])
        elif c in "rb" and (m := re.match(r'(?:b?r)(#*)"', src[i:])) and not (i and (src[i - 1].isalnum() or src[i - 1] == "_")):
            end = src.find('"' + m.group(1), i + m.end())
            j = n if end < 0 else end + 1 + len(m.group(1))
            put(2, src[i:j])
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            j = min(n, j + 1)
            put(2, src[i:j])
        elif c == "'" and (m := re.match(r"'(?:\\.[^']*|[^\\'])'", src[i:])):
            j = i + m.end()
            put(2, src[i:j])
        else:
            j = i + 1
            put(0, c)
        i = j
    return "".join(code), "".join(comm), "".join(strs)


def _csharp_plain_end(src: str, i: int) -> int:
    """Index juste apres le guillemet fermant de la chaine simple ouverte en `i`."""
    n, j = len(src), i + 1
    while j < n:
        c = src[j]
        if c == "\\":
            j += 2
            continue
        if c == '"':
            return j + 1
        j += 1
    return n


def _csharp_string_end(src: str, i: int, verbatim: bool, interpolated: bool) -> int:
    """Index juste apres le guillemet fermant de la chaine ouverte en `i`.

    Une chaine verbatim (`@"..."`) double ses guillemets au lieu de les
    echapper ; une chaine interpolee (`$"..."`, `$@"..."`, `@$"..."`) ouvre un
    trou sur `{`, ou une chaine imbriquee peut porter ses propres guillemets —
    le trou se lit comme du code, la chaine n'y finit pas."""
    n, j, depth = len(src), i + 1, 0
    while j < n:
        c = src[j]
        if depth:
            if c == '"':
                j = _csharp_plain_end(src, j)
                continue
            if c == "{":
                depth += 1
            elif c == "}":
                depth -= 1
            j += 1
            continue
        if interpolated and c == "{":
            depth = 1
            j += 1
            continue
        if c == "\\" and not verbatim:
            j += 2
            continue
        if c == '"':
            if verbatim and j + 1 < n and src[j + 1] == '"':
                j += 2
                continue
            return j + 1
        j += 1
    return n


def split_csharp(src: str) -> tuple[str, str, str]:
    """`(code, comments, strings)` d'une source C#, chacun ayant les autres en
    blanc : meme longueur, memes retours a la ligne.

    On lit les formes de la langue, pas celles de Rust : commentaires `//` et
    `/* */` (non imbriques), chaines `"..."`, litteraux bruts a trois
    guillemets (C# 11) et litteraux de caractere.
    Un port C# qui dit « conforme au registre de conformite » dans un
    commentaire ou dans une chaine le dit dans les deux langues : la regle lit
    la meme prose (CoursIA#30919, PyDS-02, 22/12).

    Porte tel quel du harnais, **y compris sa limite connue** : les branches
    `@"`, `@$"`, `$@"` et `$"` ci-dessous portent une condition qui lit un
    caractere trop loin (`src.startswith(..., i + 1)` sur le prefixe lui-meme)
    et ne sont jamais prises. Ces chaines sont donc lues comme des chaines
    simples, et un trou d'interpolation `{...}` n'est pas lu comme un trou.
    Chaque segment reste une chaine : la prose y est lue quand meme. Garder le
    comportement du harnais, c'est garder la meme mesure — le corriger ici
    sans le corriger la-bas ferait diverger les deux."""
    code, comm, strs = [], [], []
    i, n = 0, len(src)

    def put(kind: int, text: str) -> None:
        blank = "".join(c if c == "\n" else " " for c in text)
        for k, buf in enumerate((code, comm, strs)):
            buf.append(text if k == kind else blank)

    while i < n:
        c = src[i]
        if src.startswith("//", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            put(1, src[i:j])
        elif src.startswith("/*", i):
            # C# n'imbrique pas les commentaires de bloc
            j = src.find("*/", i + 2)
            j = n if j < 0 else j + 2
            put(1, src[i:j])
        elif src.startswith('"""', i):
            # chaine brute (C# 11) : le guillemet fermant peut etre plus long que l'ouvrant
            j = src.find('"""', i + 3)
            j = n if j < 0 else j + 3
            put(2, src[i:j])
        elif c == '"':
            j = _csharp_plain_end(src, i)
            put(2, src[i:j])
        elif c == "@" and src.startswith('@"', i + 1):
            j = _csharp_string_end(src, i + 1, verbatim=True, interpolated=False)
            put(2, src[i:j])
        elif c == "@" and src.startswith('@$"', i + 1):
            j = _csharp_string_end(src, i + 3, verbatim=True, interpolated=True)
            put(2, src[i:j])
        elif c == "$" and src.startswith('$@"', i + 1) and src.startswith('"', i + 3):
            j = _csharp_string_end(src, i + 3, verbatim=True, interpolated=True)
            put(2, src[i:j])
        elif c == "$" and src.startswith('$"', i + 1):
            j = _csharp_string_end(src, i + 1, verbatim=False, interpolated=True)
            put(2, src[i:j])
        elif c == "'" and (m := re.match(r"'(?:\\.|[^\\'])'", src[i:])):
            j = i + m.end()
            put(2, src[i:j])
        else:
            j = i + 1
            put(0, c)
        i = j
    return "".join(code), "".join(comm), "".join(strs)


# --- La regle ---------------------------------------------------------------

def _nav_line(line: str) -> bool:
    """Une ligne de navigation (lien vers un carnet ou un README) n'est pas de
    la prose : elle ne parle pas de la parite."""
    return "](" in line and (".ipynb" in line or "README" in line)


def parity_talk(cells: list, twin_cells: list, split, code_rx, md_rx) -> list[dict]:
    """Le discours de parite d'un port, dans la direction de `split` : ses propres
    mots sur son controle de conformite, et les numeros de cellule qu'il cite de
    la source.

    `twin_cells` sont les cellules de la source Python : une reference de cellule
    que la source porte deja n'est pas un defaut du port (le port n'a rien
    ajoute), une reference que la source ne porte pas en est un."""
    source_refs = {m.group(0).lower() for c in twin_cells for m in _CELL_REF_RE.finditer(_source(c))}
    out = []
    for i, c in enumerate(cells):
        src = _source(c)
        if c.get("cell_type") == "code":
            _, comm, strs = split(src)
            prose, rx = comm + "\n" + strs, code_rx
        else:
            prose = "\n".join(ln for ln in src.splitlines() if not _nav_line(ln))
            rx = md_rx
        m = rx.search(prose)
        if m:
            out.append({"cell": i, "rule": "parity-talk", "kind": "talk", "text": (
                "cellule {} : « {} » — le carnet ne parle pas de sa verification de "
                "parite ; retire la mention (une seule phrase sur la fidelite au "
                "jumeau, dans la conclusion)".format(i, m.group(0)))})
        ref = next((r.group(0) for r in _CELL_REF_RE.finditer(prose)
                    if r.group(0).lower() not in source_refs), None)
        if ref:
            out.append({"cell": i, "rule": "parity-talk", "kind": "cell-ref", "text": (
                "cellule {} : « {} » — un numero de cellule devient faux des qu'une "
                "cellule est inseree ; nomme la fonction ou la section".format(i, ref))})
    return out


def parity_talk_rust(cells: list, twin_cells: list) -> list[dict]:
    """Le discours de parite d'un port Rust d'un carnet Python."""
    return parity_talk(cells, twin_cells, split_rust, _PARITY_CODE_RE, _PARITY_MD_RE)


def parity_talk_csharp(cells: list, twin_cells: list) -> list[dict]:
    """Le discours de parite d'un port C# d'un carnet Python : le meme defaut que
    le port Rust, lu sur une source C#."""
    return parity_talk(cells, twin_cells, split_csharp, _PARITY_CODE_RE_CS, _PARITY_MD_RE_CS)


# --- La lecture de l'arbre --------------------------------------------------

def port_kind(path: Path) -> str | None:
    """`"rust"`, `"csharp"`, ou `None` si le carnet n'est pas un port."""
    name = path.name
    if name.endswith(RUST_SUFFIX):
        return "rust"
    if name.endswith(CSHARP_SUFFIX):
        return "csharp"
    return None


def python_twin(path: Path) -> Path:
    """Le jumeau Python d'un port : le meme stem, suffixe `-Python.ipynb`."""
    stem = path.name
    for suffix in PORT_SUFFIXES:
        if stem.endswith(suffix):
            return path.with_name(stem[:-len(suffix)] + PYTHON_SUFFIX)
    return path.with_name(path.stem + PYTHON_SUFFIX)


def sibling_ports(twin: Path) -> list[Path]:
    """Les ports Rust et C# d'un jumeau Python (le meme stem, autres suffixes)."""
    out = []
    for suffix in PORT_SUFFIXES:
        candidate = twin.with_name(twin.name[:-len(PYTHON_SUFFIX)] + suffix)
        if candidate.exists():
            out.append(candidate)
    return out


def load_notebook(path: Path) -> dict | None:
    """Le carnet parse, ou `None` s'il est illisible (panne de l'instrument)."""
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None


def check_port(path: Path, twin_cells: list | None) -> list[dict[str, Any]]:
    """Les findings d'un port (liste vide = conforme).

    `twin_cells` sont les cellules du jumeau Python, ou `None` quand le port n'a
    pas de source : le discours de parite se mesure alors sans elle, mais les
    references de cellule restent hors de portee (on ne sait pas ce que la
    source cite deja)."""
    findings: list[dict[str, Any]] = []
    notebook = load_notebook(path)
    if notebook is None:
        return [{
            "notebook": str(path),
            "code": "NOTEBOOK_ILLISIBLE",
            "cell": None,
            "message": "carnet illisible : l'instrument ne peut pas juger, "
                       "ce n'est pas un vert",
        }]
    kind = port_kind(path)
    cells = notebook.get("cells") or []
    if kind == "rust":
        raw = parity_talk_rust(cells, twin_cells or [])
    elif kind == "csharp":
        raw = parity_talk_csharp(cells, twin_cells or [])
    else:
        return findings
    if twin_cells is None:
        # Pas de source : on ne garde que le discours de parite (les numeros de
        # cellule se mesurent contre la source, qui est absente).
        raw = [f for f in raw if f["kind"] == "talk"]
    for finding in raw:
        findings.append({
            "notebook": str(path),
            "code": FINDING_CODES[finding["kind"]],
            "cell": finding["cell"],
            "message": finding["text"],
        })
    return findings


def check_pair(port: Path, twin: Path) -> list[dict[str, Any]]:
    """Les findings d'une paire (port, jumeau Python). Le port doit exister : son
    absence est une panne de l'instrument (`run` la classe en erreur, rc 2)."""
    twin_cells = None
    if twin.exists():
        twin_notebook = load_notebook(twin)
        if twin_notebook is None:
            return [{
                "notebook": str(twin),
                "code": "NOTEBOOK_ILLISIBLE",
                "cell": None,
                "message": "jumeau Python illisible : l'instrument ne peut pas "
                           "juger, ce n'est pas un vert",
            }]
        twin_cells = twin_notebook.get("cells") or []
    return check_port(port, twin_cells)


def _git_notebooks(diff_range: str, repo_root: Path) -> list[Path]:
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


def _tracked_notebooks(repo_root: Path) -> list[Path]:
    """Les carnets suivis par Git dans le depot (repli : l'arbre sur disque)."""
    proc = subprocess.run(
        ["git", "ls-files", "-z", "--", "*.ipynb"],
        capture_output=True, cwd=str(repo_root), text=True,
        encoding="utf-8", errors="replace",
    )
    if proc.returncode == 0:
        names = [n for n in proc.stdout.split("\0") if n]
        return [repo_root / name for name in names]
    return sorted(repo_root.rglob("*.ipynb"))


def _pairs(changed: list[Path]) -> list[tuple[Path, Path]]:
    """Les paires (port, jumeau Python) que les carnets touches concernent.

    Un port change se mesure avec sa source ; une source changee se mesure
    avec ses ports (le verdict du port en depend). Les deux membres d'une paire
    ne sont mesures qu'une fois."""
    pairs: dict[tuple[str, str], tuple[Path, Path]] = {}
    for path in changed:
        kind = port_kind(path)
        if kind is not None:
            twin = python_twin(path)
            pairs.setdefault((str(path), str(twin)), (path, twin))
            continue
        if path.name.endswith(PYTHON_SUFFIX):
            for port in sibling_ports(path):
                pairs.setdefault((str(port), str(path)), (port, path))
    return [pairs[key] for key in sorted(pairs)]


def run(pairs: list[tuple[Path, Path]]) -> tuple[int, dict[str, Any]]:
    """Controle un lot de paires. Retourne (rc, rapport).

    Un port absent du disque est une **panne de l'instrument** (rc 2), pas un
    carnet conforme : le vert muet est interdit."""
    findings: list[dict[str, Any]] = []
    errors: list[dict[str, Any]] = []
    checked = 0
    for port, twin in pairs:
        checked += 1
        if not port.exists():
            errors.append({"notebook": str(port),
                           "message": "port absent du disque : l'instrument ne "
                                      "peut pas juger, ce n'est pas un vert"})
            continue
        try:
            port_findings = check_pair(port, twin)
        except OSError as exc:  # pragma: no cover - acces refuse
            errors.append({"notebook": str(port), "message": str(exc)})
            continue
        findings.extend(port_findings)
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
    parser.add_argument("--tree", action="store_true",
                        help="mesurer tous les ports de l'arbre")
    parser.add_argument("--repo-root", default=str(REPO_ROOT),
                        help="racine du depot (pour le diff et l'arbre)")
    parser.add_argument("--json", action="store_true", help="sortie machine")
    args = parser.parse_args(argv)

    repo_root = Path(args.repo_root).resolve()
    pairs: list[tuple[Path, Path]] = []
    given: list[Path] = []
    for name in args.notebooks:
        path = Path(name)
        if not path.exists():
            print(json.dumps({"rc": 2, "error": "carnet absent du disque : {}".format(path)},
                             ensure_ascii=False))
            return 2
        given.append(path)
    # Un port donne se mesure avec sa source ; une source donnee avec ses ports.
    pairs.extend(_pairs(given))
    if args.diff:
        try:
            pairs.extend(_pairs(_git_notebooks(args.diff, repo_root)))
        except RuntimeError as exc:
            print(json.dumps({"rc": 2, "error": str(exc)}, ensure_ascii=False))
            return 2
    if args.tree:
        ports = [p for p in _tracked_notebooks(repo_root) if port_kind(p) is not None]
        pairs.extend((port, python_twin(port)) for port in ports)
    if not pairs:
        print(json.dumps({"rc": 0, "checked": 0, "findings": [], "errors": [],
                          "note": "aucun carnet a controler"},
                         ensure_ascii=False))
        return 0

    rc, report = run(pairs)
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
        print("{checked} port(s) controle(s), {n} finding(s), {e} erreur(s)".format(
            checked=report["checked"], n=len(report["findings"]),
            e=len(report["errors"])))
    return rc


if __name__ == "__main__":
    sys.exit(main())
