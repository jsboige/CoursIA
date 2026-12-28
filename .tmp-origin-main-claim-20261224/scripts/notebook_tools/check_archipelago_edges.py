#!/usr/bin/env python3
"""Verifie la RECIPROCITE des aretes de l'archipel "permanente / affectation".

Pourquoi cet organe existe
--------------------------
Le carnet `Complexity-05c-Permanente-Circuits-Arithmetiques-VP-VNP-Python.ipynb`
(livre par #28590, issue #28329) se declare membre d'un « archipel » : la
permanente, son rapport a l'affectation, et les annonces formelles associees.
Le mainteneur en a fixe la regle (commentaire du 2026-11-24 sur #28329) :

    « Les ponts se font dans les deux sens [...] Le graphe de liens de
    l'archipel se verifie par script, chaque arete dans les deux sens. »

Aucun organe du depot ne mesure cela :

- `check_notebook_navlinks.py` verifie que la CIBLE d'un lien existe (404) ;
- `check_notebook_nav_chain.py` verifie qu'un carnet de SERIE est
  REJOIGNABLE (une serie = le dossier parent) ;
- `check_notebook_nav_coverage.py` idem ;
- `check_link_label_agreement.py` verifie que le LIBELLE nomme le bon carnet.

Aucun ne verifie la RECIPROCITE, et aucun ne traverse les series : l'archipel
relie Complexity (SciencesCalcul/Informatique), GameTheory (Coalitions, Sudoku), Search
(App-21) et un lac Lean (assignment_lean). Un organe intra-serie ne voit pas
une arete dont l'autre bout est dans une autre serie.

Ce qu'il fait
-------------
- lit un MANIFESTE des membres de l'archipel (TSV : chemin<TAB>libelle) ;
- extrait de chaque membre les liens markdown RELATIFS (cellules markdown des
  `.ipynb`, texte des `.md`), resolus relativement au dossier du fichier ;
- en deduit l'adjacence membre -> membres lies ;
- pour chaque couple non ordonne {A, B} : une ARETE existe si A pointe vers B
  ou B pointe vers A ; une arete dont UNE SEULE direction existe est un
  constat — l'archipel n'est pas reciproque.

Ce qu'il ne fait PAS
--------------------
- il ne dit pas qu'une relation *devrait* exister : un couple sans aucun lien
  n'est pas une arete, donc n'est pas signale. Le MANIFESTE porte les membres,
  pas les aretes — les aretes se deduisent du depot ;
- il ne verifie pas que le lien est SEMANTIQUEMENT correct (le libelle
  designe-t-il la bonne cible) : c'est le fait de
  `check_link_label_agreement.py` ;
- il ne remplace aucun des quatre organes cites ci-dessus.

Sortie
------
- 0 : aucune arete non reciproque ;
- 1 : au moins une arete non reciproque (les lignes sont nommees) ;
- 2 : erreur d'instrument (manifeste illisible, membre absent du depot).

Usage
-----
    python scripts/notebook_tools/check_archipelago_edges.py
    python scripts/notebook_tools/check_archipelago_edges.py --json
    python scripts/notebook_tools/check_archipelago_edges.py --inventory
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
MANIFEST_DEFAULT = REPO_ROOT / "scripts" / "notebook_tools" / "archipelago_edges.tsv"

# Meme pattern que check_notebook_navlinks.py / check_docs_links.py : liens
# RELATIFS seulement (les URL, mailto et ancres seules sont exclus).
LINK_PATTERN = re.compile(
    r"\[([^\]]*)\]\((?!https?://)(?!mailto:)(?!#)([^)\s#]+(?:#[^)\s]*)?)\)"
)


def _is_checkable_target(target: str, text: str = "") -> bool:
    """Filtre les cibles qui ne sont pas des fichiers (templates, KaTeX, ...)."""
    if not target:
        return False
    if target.startswith(("{", "<", "http:", "https:", "mailto:", "#", "/")):
        return False
    if target.endswith("/"):
        return False
    # Faux positifs KaTeX / operateurs modaux : lien a texte vide.
    if not text.strip():
        return False
    # Une cible fichier a TOUJOURS une extension ou un separateur de chemin.
    base = target.split("#")[0]
    if "/" not in base and "." not in Path(base).name:
        return False
    # Auto-reference code-as-doc : `[`Theorem.cs`](Theorem.cs)`.
    if text.strip().strip("`") == target.strip():
        return False
    if "%" in target:
        return False
    return True


def _resolve(source: Path, target: str) -> Path | None:
    """Resout `target` relativement au dossier parent de `source`."""
    base = target.split("#")[0]
    if not base:
        return None
    try:
        return (source.parent / base).resolve()
    except OSError:
        return None


def _repo_relative(path: Path) -> str | None:
    """Chemin POSIX relatif a la racine du depot, ou None si hors depot."""
    try:
        rel = path.resolve().relative_to(REPO_ROOT)
    except ValueError:
        return None
    return rel.as_posix()


def _notebook_source_text(path: Path) -> str:
    """Texte des cellules MARKDOWN d'un carnet (le code n'est pas lu)."""
    try:
        nb = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return ""
    chunks = []
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "markdown":
            continue
        source = cell.get("source", "")
        if isinstance(source, list):
            chunks.append("".join(source))
        else:
            chunks.append(str(source))
    return "\n".join(chunks)


def extract_links(path: Path) -> set[str]:
    """Ensemble des chemins (relatifs a la racine du depot) lies par `path`.

    Les liens sont resolus relativement au dossier du fichier source, comme
    le fait `check_notebook_navlinks.py` : c'est ce qui permet a une arête de
    l'archipel de traverser les series.
    """
    if path.suffix == ".ipynb":
        text = _notebook_source_text(path)
    else:
        try:
            text = path.read_text(encoding="utf-8")
        except OSError:
            return set()
    found: set[str] = set()
    for match in LINK_PATTERN.finditer(text):
        label, target = match.group(1), match.group(2)
        if not _is_checkable_target(target, label):
            continue
        resolved = _resolve(path, target)
        if resolved is None:
            continue
        rel = _repo_relative(resolved)
        if rel is not None:
            found.add(rel)
    return found


def load_manifest(path: Path) -> list[tuple[str, str]]:
    """Lit le manifeste TSV : une ligne par membre, `chemin<TAB>libelle`.

    Les lignes vides et les commentaires (`#`) sont ignorees. Une ligne sans
    tabulation est acceptee (libelle vide).
    """
    members: list[tuple[str, str]] = []
    seen: set[str] = set()
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split("\t")
        rel = parts[0].strip().replace("\\", "/")
        label = parts[1].strip() if len(parts) > 1 else ""
        if not rel or rel in seen:
            continue
        seen.add(rel)
        members.append((rel, label))
    return members


def build_adjacency(
    members: list[tuple[str, str]], root: Path = REPO_ROOT
) -> dict[str, set[str]]:
    """Adjacence membre -> membres lies (limite aux membres du manifeste)."""
    member_paths = {rel for rel, _ in members}
    adjacency: dict[str, set[str]] = {}
    for rel, _ in members:
        source = root / rel
        if not source.is_file():
            continue
        adjacency[rel] = {
            target for target in extract_links(source) if target in member_paths
        }
    return adjacency


def find_unreciprocal(adjacency: dict[str, set[str]]) -> list[dict[str, str]]:
    """Aretes dont UNE SEULE direction existe.

    Une arete existe des qu'un des deux bouts pointe vers l'autre ; le constat
    porte sur la direction manquante.
    """
    findings: list[dict[str, str]] = []
    names = sorted(adjacency)
    for i, a in enumerate(names):
        for b in names[i + 1 :]:
            a_to_b = b in adjacency.get(a, set())
            b_to_a = a in adjacency.get(b, set())
            if a_to_b and not b_to_a:
                findings.append({"from": a, "to": b, "missing": f"{b} -> {a}"})
            elif b_to_a and not a_to_b:
                findings.append({"from": b, "to": a, "missing": f"{a} -> {b}"})
    return findings


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Verifie la reciprocite des aretes de l'archipel permanente / "
            "affectation (un lien doit exister dans les deux sens)."
        )
    )
    parser.add_argument(
        "--manifest",
        default=str(MANIFEST_DEFAULT),
        help="Manifeste TSV des membres de l'archipel.",
    )
    parser.add_argument(
        "--json", action="store_true", help="Sortie JSON (machine)."
    )
    parser.add_argument(
        "--inventory",
        action="store_true",
        help="Liste l'adjacence mesuree (lien sortant de chaque membre).",
    )
    args = parser.parse_args(argv)

    manifest_path = Path(args.manifest)
    if not manifest_path.is_file():
        print(f"MANIFESTE ABSENT : {manifest_path}", file=sys.stderr)
        return 2
    try:
        members = load_manifest(manifest_path)
    except OSError as exc:
        print(f"MANIFESTE ILLISIBLE : {exc}", file=sys.stderr)
        return 2
    if not members:
        print(f"MANIFESTE VIDE : {manifest_path}", file=sys.stderr)
        return 2

    missing = [
        rel for rel, _ in members if not (REPO_ROOT / rel).is_file()
    ]
    if missing:
        for rel in missing:
            print(f"MEMBRE ABSENT DU DEPOT : {rel}", file=sys.stderr)
        return 2

    adjacency = build_adjacency(members)
    findings = find_unreciprocal(adjacency)

    if args.inventory:
        for rel, label in members:
            targets = sorted(adjacency.get(rel, set()))
            head = f"{rel}"
            if label:
                head += f"  [{label}]"
            print(head)
            for target in targets:
                print(f"    -> {target}")

    if args.json:
        print(
            json.dumps(
                {
                    "members": [
                        {"path": rel, "label": label} for rel, label in members
                    ],
                    "adjacency": {
                        rel: sorted(targets)
                        for rel, targets in adjacency.items()
                    },
                    "unreciprocal": findings,
                    "unreciprocal_count": len(findings),
                },
                ensure_ascii=False,
                indent=2,
            )
        )
        return 1 if findings else 0

    if not findings:
        print(f"[OK] archipel reciproque : {len(members)} membres, 0 arete non reciproque.")
        return 0

    print(
        f"[ROUGE] {len(findings)} arete(s) non reciproque(s) sur "
        f"{len(members)} membres de l'archipel :"
    )
    for finding in findings:
        print(f"  - {finding['from']} -> {finding['to']} : manque {finding['missing']}")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
