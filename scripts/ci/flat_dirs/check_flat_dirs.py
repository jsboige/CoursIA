"""Recensement des repertoires a fichiers plats, et cliquet « une PR n'aplatit pas ».

Issue #30186 (demande user du 2026-12-03 : « structurer les repertoires aux
nombreux fichiers a plat (workflows, tests etc.) »), tranche **T0** — la mesure
avant la mutation.

Ce que fait l'organe
--------------------

1. Un **recensement** : pour chaque repertoire mesure, le nombre de fichiers
   directs, le nombre de sous-repertoires, et la taille du plus gros
   sous-repertoire. C'est la base opposable des tranches T1 (canon) a T4
   (deplacements) : un deplacement qui ne fait pas baisser le compte n'est pas
   un deplacement.
2. Un **cliquet** base-vs-PR : une PR ne peut pas **augmenter** le nombre de
   fichiers directs d'un repertoire dont la cible est la structure. Une PR qui
   range un fichier dans un sous-repertoire fait baisser le compte : c'est vert,
   et c'est meme la seule maniere de faire baisser le compte.

Les repertoires sont classes par **politique**, parce que leur remede n'est pas
le meme :

- ``structure`` : la reduction du plat est le geste attendu → le cliquet
  s'applique (croissance = rouge). Le remede peut etre un sous-repertoire, une
  fusion, ou une sortie du depot ; l'organe ne prejuge pas du geste, il mesure
  le compte.
- ``plate-par-conception`` : le plat est voulu (registre append-only) ou
  impose par la plateforme (GitHub n'execute que les workflows a la racine de
  ``.github/workflows/``) → le compte est mesure et publie, jamais rouge.
- ``perimetre-autre-epic`` : le repertoire appartient a une autre campagne
  (#25366 pour les tests) → mesure, jamais rouge par cette campagne.

Usage
-----

    python scripts/ci/flat_dirs/check_flat_dirs.py --all [--json]
    python scripts/ci/flat_dirs/check_flat_dirs.py <base-ref> [--json]
    python scripts/ci/flat_dirs/check_flat_dirs.py --self-test

Le ref de base est resolu en ``merge-base(base, HEAD)`` : la mesure porte sur ce
que la PR a reellement change, pas sur l'ecart entre deux arbres sans rapport.

``--all`` est un inventaire (exit 0). Sinon exit 1 si un repertoire ``structure``
voit son nombre de fichiers directs augmenter entre la base et la tete.

Mesures : aucune lecture de reseau, aucune dependance, la liste des fichiers
vient de ``git ls-tree`` (refs) ou ``git ls-files`` (arbre de travail).
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys

from dataclasses import dataclass

POLICY_STRUCTURE = "structure"
POLICY_FLAT_BY_DESIGN = "plate-par-conception"
POLICY_OTHER_EPIC = "perimetre-autre-epic"


@dataclass(frozen=True)
class MeasuredDir:
    """Un repertoire mesure, avec la politique qui governait son compte."""

    path: str
    policy: str
    note: str


# La liste des repertoires mesures. Elle est ecrite ici, pas derivee : la
# mesure doit etre stable d'une execution a l'autre, et un repertoire qui
# entre dans la liste doit y etre pose par une PR (donc visible).
MEASURED_DIRS: tuple[MeasuredDir, ...] = (
    MeasuredDir(
        ".github/workflows",
        POLICY_FLAT_BY_DESIGN,
        "GitHub n'execute que les fichiers a la racine de ce dossier : un "
        "workflow range dans un sous-dossier ne se declenche pas. Les leviers "
        "sont le canon de nommage et l'agregation, pas le deplacement.",
    ),
    MeasuredDir(
        "scripts/ci",
        POLICY_STRUCTURE,
        "177 entrees (mesure au 2026-12-03, `origin/main` e048c4e83c0f4) ; la "
        "partition par famille est le geste attendu.",
    ),
    MeasuredDir(
        "scripts/coordination",
        POLICY_STRUCTURE,
        "130 entrees, aucun sous-dossier.",
    ),
    MeasuredDir(
        "scripts/notebook_tools",
        POLICY_STRUCTURE,
        "323 entrees, 10 sous-dossiers ; les tests y importent par insertion "
        "de chemin : un deplacement doit mettre a jour ses importeurs dans "
        "le meme geste.",
    ),
    MeasuredDir(
        "docs/reference",
        POLICY_STRUCTURE,
        "108 entrees, 2 sous-dossiers ; `docs/README.md` est l'index qui fait "
        "foi : un deplacement doit mettre a jour les liens qui le citent.",
    ),
    MeasuredDir(
        ".claude/rules",
        POLICY_STRUCTURE,
        "38 entrees ; le chargeur lit un glob **non recursif** : une rule "
        "rangee dans un sous-dossier sort du chargement, sans bruit. Le "
        "remede est la fusion ou la sortie vers `docs/` avec pointeur, pas un "
        "sous-dossier.",
    ),
    MeasuredDir(
        ".claude/agents",
        POLICY_STRUCTURE,
        "24 entrees ; la decouverte est automatique par le frontmatter.",
    ),
    MeasuredDir(
        "scripts/tests",
        POLICY_OTHER_EPIC,
        "654 entrees ; perimetre #25366 (decouverte, doublons, `testpaths`) : "
        "cette campagne ne le rouvre pas.",
    ),
    MeasuredDir(
        "scripts/ci/tests",
        POLICY_OTHER_EPIC,
        "41 entrees ; les tests des organes de CI vivent la, hors du perimetre "
        "de cette campagne.",
    ),
    MeasuredDir(
        "scripts/notebook_tools/tests",
        POLICY_OTHER_EPIC,
        "317 entrees ; perimetre #25366 : cette campagne ne le rouvre pas.",
    ),
    MeasuredDir(
        "scripts/notebook_tools/twin_pairs.d",
        POLICY_FLAT_BY_DESIGN,
        "Plat par conception : registre append-only (#8542, #9399).",
    ),
)


def git(*args: str, cwd: str | None = None) -> str:
    """Sortie d'une commande git (vide si elle echoue)."""
    proc = subprocess.run(
        ["git", "-c", "core.quotePath=false", *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
        cwd=cwd,
    )
    return proc.stdout if proc.returncode == 0 else ""


def files_at(ref: str, cwd: str | None = None) -> list[str]:
    """Tous les fichiers (blobs) d'une ref, chemins POSIX."""
    listing = git("ls-tree", "-r", "--name-only", ref, cwd=cwd)
    return [line.strip() for line in listing.splitlines() if line.strip()]


def files_in_worktree(cwd: str | None = None) -> list[str]:
    """Fichiers suivis de l'arbre de travail (inclus les ajouts staged)."""
    listing = git("ls-files", cwd=cwd)
    return [line.strip() for line in listing.splitlines() if line.strip()]


def resolve_base(base: str, cwd: str | None = None) -> str:
    """Merge-base du ref demande avec HEAD : la base reellement changee."""
    proc = subprocess.run(
        ["git", "merge-base", base, "HEAD"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
        cwd=cwd,
    )
    if proc.returncode != 0 or not proc.stdout.strip():
        return base
    return proc.stdout.strip()


def collect(paths: list[str], directory: str) -> tuple[list[str], dict[str, int]]:
    """Fichiers directs et sous-repertoires d'un repertoire donne.

    Un fichier est « direct » s'il est immediatement sous le repertoire ; un
    fichier dans un sous-repertoire compte pour ce sous-repertoire, jamais
    pour le plat du parent.
    """
    prefix = directory.rstrip("/") + "/"
    direct: list[str] = []
    subdirs: dict[str, int] = {}
    for raw in paths:
        path = raw.replace("\\", "/")
        if not path.startswith(prefix):
            continue
        rest = path[len(prefix):]
        if "/" not in rest:
            direct.append(path)
        else:
            name = rest.split("/", 1)[0]
            subdirs[name] = subdirs.get(name, 0) + 1
    return sorted(direct), subdirs


def census(paths: list[str]) -> list[dict]:
    """Une ligne de recensement par repertoire mesure."""
    rows = []
    for measured in MEASURED_DIRS:
        direct, subdirs = collect(paths, measured.path)
        largest = max(subdirs.items(), key=lambda item: (item[1], item[0])) if subdirs else ("", 0)
        rows.append({
            "path": measured.path,
            "policy": measured.policy,
            "note": measured.note,
            "direct": len(direct),
            "subdirs": len(subdirs),
            "largest_subdir": largest[0],
            "largest_subdir_files": largest[1],
        })
    return rows


def findings(base_files: list[str], head_files: list[str]) -> list[dict]:
    """Repertoires ``structure`` dont le nombre de fichiers directs augmente.

    Chaque finding porte la preuve : les fichiers directs ajoutes, nommes.
    """
    rows = []
    for measured in MEASURED_DIRS:
        if measured.policy != POLICY_STRUCTURE:
            continue
        base_direct, _ = collect(base_files, measured.path)
        head_direct, _ = collect(head_files, measured.path)
        base_set = set(base_direct)
        added = [path for path in head_direct if path not in base_set]
        if not added:
            continue
        rows.append({
            "path": measured.path,
            "base": len(base_direct),
            "head": len(head_direct),
            "delta": len(head_direct) - len(base_direct),
            "added": added,
        })
    return rows


def _format_census(rows: list[dict]) -> str:
    lines = []
    for row in rows:
        policy = {
            POLICY_STRUCTURE: "structure",
            POLICY_FLAT_BY_DESIGN: "plate par conception",
            POLICY_OTHER_EPIC: "autre campagne",
        }[row["policy"]]
        lines.append(
            f"  {row['path']}: {row['direct']} fichier(s) direct(s), "
            f"{row['subdirs']} sous-repertoire(s)"
            + (f", plus gros : {row['largest_subdir']} ({row['largest_subdir_files']})"
               if row["largest_subdir"] else "")
            + f" [{policy}]"
        )
    return "\n".join(lines)


def _format_findings(rows: list[dict]) -> str:
    lines = []
    for row in rows:
        lines.append(
            f"  {row['path']}: {row['base']} -> {row['head']} fichiers directs "
            f"(+{row['delta']})"
        )
        for path in row["added"][:20]:
            lines.append(f"      ajoute : {path}")
        if len(row["added"]) > 20:
            lines.append(f"      ... et {len(row['added']) - 20} autre(s)")
    return "\n".join(lines)


def self_test() -> int:
    """Controles sur des arbres synthetiques, sans git et sans reseau."""
    paths = [
        "scripts/ci/a.py",
        "scripts/ci/b.py",
        "scripts/ci/family/c.py",
        "scripts/ci/family/d.py",
        "scripts/ci/family/deep/e.py",
        "scripts/other/x.py",
        "docs/reference/d.md",
    ]

    direct, subdirs = collect(paths, "scripts/ci")
    if direct != ["scripts/ci/a.py", "scripts/ci/b.py"]:
        print(f"SELF-TEST FAIL directs : {direct!r}", file=sys.stderr)
        return 1
    if subdirs != {"family": 3}:
        print(f"SELF-TEST FAIL sous-repertoires : {subdirs!r}", file=sys.stderr)
        return 1

    # Un chemin Windows se normalise en POSIX.
    direct_win, _ = collect(["scripts\\ci\\a.py"], "scripts/ci")
    if direct_win != ["scripts/ci/a.py"]:
        print(f"SELF-TEST FAIL normalisation : {direct_win!r}", file=sys.stderr)
        return 1

    # La croissance d'un repertoire `structure` est un finding, avec la preuve.
    grown = paths + ["scripts/ci/nouveau.py"]
    rows = findings(paths, grown)
    if len(rows) != 1 or rows[0]["path"] != "scripts/ci":
        print(f"SELF-TEST FAIL croissance : {rows!r}", file=sys.stderr)
        return 1
    if rows[0]["added"] != ["scripts/ci/nouveau.py"]:
        print(f"SELF-TEST FAIL preuve : {rows[0]['added']!r}", file=sys.stderr)
        return 1

    # Ranger un fichier dans un sous-repertoire fait BAISSER le compte : vert.
    moved = [path for path in paths if path != "scripts/ci/a.py"]
    moved.append("scripts/ci/family/a.py")
    if findings(paths, moved):
        print("SELF-TEST FAIL deplacement : un rangement ne doit pas rougir", file=sys.stderr)
        return 1

    # Un repertoire `plate-par-conception` ou `perimetre-autre-epic` ne rougit
    # jamais : son remede n'est pas la partition en sous-repertoires.
    if findings([], ["scripts/tests/ajout.py", ".github/workflows/ajout.yml"]):
        print("SELF-TEST FAIL politique : un repertoire exclu ne doit pas rougir", file=sys.stderr)
        return 1

    # Le recensement porte le compte et le plus gros sous-repertoire.
    rows = census(paths)
    entry = next(row for row in rows if row["path"] == "scripts/ci")
    if entry["direct"] != 2 or entry["subdirs"] != 1 or entry["largest_subdir"] != "family":
        print(f"SELF-TEST FAIL recensement : {entry!r}", file=sys.stderr)
        return 1

    print("self-test ok : comptes exacts, croissance detectee avec preuve, "
          "rangement vert, politiques exclues respectees")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("base", nargs="?", help="ref de base (merge-base avec HEAD)")
    parser.add_argument("--all", action="store_true", dest="census_all",
                        help="inventaire des repertoires mesures (diagnostic, exit 0)")
    parser.add_argument("--json", action="store_true", dest="as_json")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args(argv)

    if args.self_test:
        return self_test()

    if args.census_all:
        rows = census(files_in_worktree())
        if args.as_json:
            print(json.dumps({"directories": rows}, ensure_ascii=False, indent=2))
        else:
            print("Repertoires a fichiers plats :")
            print(_format_census(rows))
        return 0

    if not args.base:
        parser.error("ref de base requis (ou --all / --self-test)")

    base = resolve_base(args.base)
    rows = findings(files_at(base), files_at("HEAD"))
    census_rows = census(files_at("HEAD"))
    if args.as_json:
        print(json.dumps({"base": base, "directories": census_rows, "findings": rows},
                         ensure_ascii=False, indent=2))
    else:
        print(f"Base : {base}")
        print(_format_census(census_rows))
        if rows:
            print(f"\n{len(rows)} repertoire(s) aplats par la PR :")
            print(_format_findings(rows))
    if rows:
        print("\nFAIL : une PR n'aplatit pas un repertoire dont la cible est la "
              "structure -- rangez le fichier dans un sous-repertoire (ou sortez-le), "
              "et la suite est verte (issue #30186).", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
