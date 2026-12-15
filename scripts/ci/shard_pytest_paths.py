#!/usr/bin/env python3
"""Decoupe la suite pytest de `Scripts Tests (CPU)` en jambes deterministes (#29389).

**Pourquoi.** La suite partagee du job CPU tient 28 986 items et 31 min de
mediane (`Run tests`) pour 44 min de plafond : 35 % des jobs du mur sont
annules. Le decoupage en jambes est le levier de la **croissance** de la
suite (26 min le 29/11, 30 min 43 s le 03/12) ; le levier du mur de setup
(cache pip) est traite par la PR #30027. Le nombre de jambes est une
**decision de configuration**, pas une constante du module : la CI en
declare trois depuis le 13/12/2026 (arbitrage du coordinateur, #29389), et le
module separe n'importe quel nombre.

**Deux roles dans un seul module.**

1. **Plugin pytest** (le role utilise en CI) : le hook `pytest_ignore_collect`
   ecarte les fichiers de test qui n'appartiennent pas a la jambe courante.
   Le plugin est **inerte** si les variables d'environnement
   `SHARD_INDEX` / `SHARD_TOTAL` sont absentes : une session pytest locale,
   ou un autre workflow, collecte alors exactement comme avant.

2. **CLI** (le role de rapport) : repartit les fichiers de test d'une liste
   de racines et affiche l'effectif de chaque jambe. Sert a chiffrer la
   partition dans le corps de la PR.

**La partition.** Hachage stable du chemin RELATIF du fichier de test
(sha256, modulo le nombre de jambes). Le chemin relatif est normalise en
separateurs `/` : la partition ne depend donc ni du runner, ni du systeme
de fichiers, ni de l'ordre de parcours. Deux jobs qui lisent le meme commit
calculent les memes jambes.

**Pourquoi le plugin plutot qu'une liste de fichiers en ligne de commande.**
La liste des suites collectees doit rester LITERALEMENT dans le workflow :
c'est la source unique de `scripts/ci/guard_test_root.py` (#18888) et de
`scripts/ci/changed_scripts_tests.py` (organe de portee #22468). Un plugin
laisse cette liste intacte -- le gate anti-recidive et l'organe de portee
continuent de lire la meme declaration, et les jambes se completent
exactement (union des jambes = la liste entiere).

Usage CLI :
    python scripts/ci/shard_pytest_paths.py --total 3
    python scripts/ci/shard_pytest_paths.py --total 3 --out-dir .tmp/shards
"""

from __future__ import annotations

import argparse
import fnmatch
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

#: Variables d'environnement lues par le plugin. Absentes -> plugin inerte.
ENV_INDEX = "SHARD_INDEX"
ENV_TOTAL = "SHARD_TOTAL"

#: Nombre de jambes par defaut du rapport CLI. Doit refléter la declaration
#: de la CI (matrice `shard:` et `SHARD_TOTAL` du workflow) : le test
#: `scripts/ci/tests/test_shard_pytest_paths.py` verrouille cette coherence.
DEFAULT_TOTAL = 3

#: Motifs de fichier de test de pytest (valeurs par defaut de `python_files`).
TEST_PATTERNS = ("test_*.py", "*_test.py")

REPO_ROOT = Path(__file__).resolve().parents[2]


def shard_of(rel_path: str, total: int) -> int:
    """Index de jambe (0-based) d'un chemin relatif de fichier de test.

    Le hachage porte sur le chemin RELATIF normalise (separateurs `/`), donc
    la partition ne depend pas du systeme de fichiers ni de l'ordre de
    parcours : c'est la meme sur tous les runners et sur tous les_OS.
    """
    if total < 1:
        raise ValueError(f"nombre de jambes invalide : {total}")
    normalised = rel_path.replace("\\", "/")
    digest = hashlib.sha256(normalised.encode("utf-8")).hexdigest()
    return int(digest[:16], 16) % total


def is_test_file(name: str) -> bool:
    """Le nom correspond-il aux motifs de fichier de test de pytest ?"""
    return any(fnmatch.fnmatch(name, pattern) for pattern in TEST_PATTERNS)


def _git_ls_files(repo_root: Path, rel_dir: str) -> list[str]:
    """Fichiers versions d'un repertoire, relatifs a la racine du depot.

    `git ls-files` est prefere a un parcours du systeme de fichiers : la
    liste est alors exactement celle du commit checkout (pas de fichier
    parasite du scratch, pas de fichier ignore).
    """
    try:
        out = subprocess.run(
            ["git", "-C", str(repo_root), "ls-files", "-z", "--", rel_dir],
            capture_output=True,
            check=True,
        )
    except (OSError, subprocess.CalledProcessError):
        return []
    return [entry for entry in out.stdout.decode("utf-8").split("\0") if entry]


def _walk_test_files(directory: Path) -> list[Path]:
    """Fichiers de test sous un repertoire, par parcours du systeme de fichiers.

    Utilise pour une racine **hors du depot** (arbre de test temporaire) :
    `git ls-files` ne voit que les fichiers versions.
    """
    return sorted(
        path
        for path in directory.rglob("*.py")
        if path.is_file() and is_test_file(path.name)
    )


def enumerate_test_files(roots: list[str], repo_root: Path = REPO_ROOT) -> list[str]:
    """Fichiers de test collectes sous une liste de racines.

    Une racine est soit un repertoire (on prend tous les fichiers de test
    versions dessous), soit un fichier (ce fichier-la). Une racine absente
    du disque est ignoree : elle ne peut rien collecter.

    Le chemin rendu est **relatif au depot** pour une racine du depot (c'est
    la clef de partition que le plugin recalcule), et relatif a la racine
    elle-meme pour une racine hors depot.
    """
    found: set[str] = set()
    for root in roots:
        root = root.strip()
        if not root:
            continue
        candidate = repo_root / root
        if candidate.is_file():
            found.add(_relative_key(candidate, repo_root, candidate.parent))
            continue
        if not candidate.is_dir():
            continue
        if _inside(candidate, repo_root):
            for rel in _git_ls_files(repo_root, _as_repo_relative(candidate, repo_root)):
                if not is_test_file(Path(rel).name):
                    continue
                if not (repo_root / rel).is_file():
                    continue
                found.add(rel.replace("\\", "/"))
        else:
            for path in _walk_test_files(candidate):
                found.add(_relative_key(path, repo_root, candidate))
    return sorted(found)


def _inside(path: Path, root: Path) -> bool:
    """Le chemin est-il dans l'arbre du depot ?"""
    try:
        path.resolve().relative_to(root.resolve())
    except (ValueError, OSError):
        return False
    return True


def _as_repo_relative(path: Path, repo_root: Path) -> str:
    """Chemin relatif au depot, en separateurs `/`."""
    try:
        return path.resolve().relative_to(repo_root.resolve()).as_posix()
    except (ValueError, OSError):
        return path.as_posix()


def _relative_key(path: Path, repo_root: Path, fallback_root: Path) -> str:
    """Clef de partition d'un fichier : relative au depot, sinon a la racine."""
    if _inside(path, repo_root):
        return _as_repo_relative(path, repo_root)
    try:
        return path.resolve().relative_to(fallback_root.resolve()).as_posix()
    except (ValueError, OSError):
        return path.as_posix()


def partition(files: list[str], total: int) -> list[list[str]]:
    """Repartit des fichiers de test en `total` jambes, par hachage stable."""
    legs: list[list[str]] = [[] for _ in range(total)]
    for rel in files:
        legs[shard_of(rel, total)].append(rel)
    return legs


# --------------------------------------------------------------------------
# Role 1 : plugin pytest
# --------------------------------------------------------------------------


class _ShardFilter:
    """Filtre de collecte : ne garde que les fichiers de la jambe courante."""

    def __init__(self, root: Path, index: int, total: int) -> None:
        self.root = root
        self.index = index
        self.total = total

    def relativize(self, path: Path) -> str | None:
        """Chemin relatif du depot, en separateurs `/` (None si hors depot)."""
        try:
            rel = path.resolve().relative_to(self.root.resolve())
        except (ValueError, OSError):
            return None
        return rel.as_posix()

    def owns(self, rel_path: str) -> bool:
        """Le fichier appartient-il a la jambe courante ?"""
        return shard_of(rel_path, self.total) == self.index


def _shard_settings() -> tuple[int, int] | None:
    """Lit (index 0-based, total) depuis l'environnement, ou None si inerte."""
    raw_index = os.environ.get(ENV_INDEX)
    raw_total = os.environ.get(ENV_TOTAL)
    if not raw_index or not raw_total:
        return None
    try:
        total = int(raw_total)
        index = int(raw_index) - 1
    except ValueError:
        return None
    if total < 1 or not (0 <= index < total):
        return None
    return index, total


def pytest_configure(config) -> None:  # noqa: D103 - hook pytest
    settings = _shard_settings()
    if settings is None:
        return
    index, total = settings
    root = Path(getattr(config, "rootpath", None) or config.rootdir)
    config._coursia_shard = _ShardFilter(root, index, total)  # noqa: SLF001


def pytest_ignore_collect(collection_path, config):  # noqa: D103, ANN001 - hook pytest
    """Ecarte les fichiers de test qui n'appartiennent pas a la jambe.

    `pytest_ignore_collect` est le mecanisme de veto de la collecte (il est
    consulte pour tout fichier et tout repertoire AVANT les hooks de
    collecte specifiques) : renvoyer `True` empeche le fichier d'etre
    collecte. Le plugin est inerte sans `SHARD_INDEX` / `SHARD_TOTAL` : le
    filtre n'est alors pas installe et la collecte est inchangee.

    Les REPERTOIRES ne sont jamais ecartees : seule la liste des fichiers
    est repartie entre les jambes. Les `conftest.py` ne sont jamais ecartees
    non plus : ils portent les fixtures.
    """
    shard = getattr(config, "_coursia_shard", None)
    if shard is None:
        return None
    path = Path(collection_path)
    if not path.is_file():
        return None
    if path.name == "conftest.py":
        return None
    rel = shard.relativize(path)
    if rel is None:
        return None
    if shard.owns(rel):
        return None
    return True  # fichier absent de la jambe -> non collecte


# --------------------------------------------------------------------------
# Role 2 : CLI de rapport
# --------------------------------------------------------------------------


def _default_roots(repo_root: Path) -> list[str]:
    """Racines collectees par le job CPU, lues dans le workflow litteral.

    La source est le bloc pytest LITERAL de
    `.github/workflows/scripts-tests.yml`, lu par le meme parseur que la
    garde `guard_test_root` (#18888) et que l'organe de portee
    `changed_scripts_tests.py` (#22468) : une seule declaration, lue par
    tous.
    """
    ci_dir = Path(__file__).resolve().parent
    if str(ci_dir) not in sys.path:
        sys.path.insert(0, str(ci_dir))
    try:
        from guard_test_root import parse_collected_paths  # noqa: PLC0415
    except ImportError:
        return []
    workflow = repo_root / ".github" / "workflows" / "scripts-tests.yml"
    if not workflow.is_file():
        return []
    try:
        return parse_collected_paths(workflow) or []
    except OSError:
        return []


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--total", type=int, default=DEFAULT_TOTAL, help="Nombre de jambes"
    )
    parser.add_argument(
        "--roots",
        default="",
        help="Racines collectees, espace separe (defaut : le bloc pytest du workflow)",
    )
    parser.add_argument("--out-dir", default="", help="Repertoire de sortie des listes de fichiers")
    parser.add_argument("--json", action="store_true", help="Sortie JSON")
    args = parser.parse_args(argv)

    if args.total < 1:
        print(f"nombre de jambes invalide : {args.total}", file=sys.stderr)
        return 2

    roots = args.roots.split() if args.roots else _default_roots(REPO_ROOT)
    if not roots:
        print(
            "aucune racine collectee lue (bloc pytest du workflow introuvable) -- "
            "mesure impossible",
            file=sys.stderr,
        )
        return 2

    files = enumerate_test_files(roots, REPO_ROOT)
    if not files:
        print("aucun fichier de test trouve sous les racines declarees", file=sys.stderr)
        return 2

    legs = partition(files, args.total)
    if args.out_dir:
        out_dir = Path(args.out_dir)
        out_dir.mkdir(parents=True, exist_ok=True)
        for number, leg in enumerate(legs, start=1):
            target = out_dir / f"shard-{number}.txt"
            target.write_text("\n".join(leg) + "\n", encoding="utf-8", newline="\n")

    report = {
        "total": args.total,
        "files": len(files),
        "legs": [
            {"shard": number, "files": len(leg)}
            for number, leg in enumerate(legs, start=1)
        ],
    }
    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        print(f"{len(files)} fichiers de test repartis en {args.total} jambes :")
        for number, leg in enumerate(legs, start=1):
            print(f"  jambe {number} : {len(leg)} fichiers")
    return 0


if __name__ == "__main__":
    sys.exit(main())
