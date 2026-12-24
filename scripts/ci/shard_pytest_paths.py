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

**La partition ponderee par le COUT.** `SHARD_BY_COST=1` (workflow, ligne
964) remplace le hachage par une repartition gloutonne sur le cout DECROISSANT
des fichiers. Le cout est :
- la **duree mesuree** en secondes, quand la table
  `scripts/ci/test_cost_table.json` existe (module `measured_test_costs.py`) ;
- sinon la **taille en octets** du fichier (comportement historique).

Le proxy par taille borne le nombre d'items collectes mais ignore le temps :
la mesure du 2026-12-20 (run 50608688518) montre une jambe a 44,85 min
contre 14,8 et 15,0 min sur les deux autres. La table de durees remplace ce
proxy par une **mesure** : la duree reelle quand le fichier y est, et sinon
une part du **budget residuel** du corpus -- le total mesure du run source
moins la somme des durees tabulees, reparti au prorata de la taille. La
somme des poids reproduit ainsi exactement le total mesure du corpus.
Le repli (modele lineaire ajuste sur les fichiers tabules) ne s'applique que
si la table ne porte pas d'ancre : il surestime les fichiers non mesures
d'environ trente fois (revue du 22/12 sur #33593).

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

#: Opt-in de la partition PONDÉRÉE par le coût (#29389). Absente ou vide ->
#: la partition reste celle par hachage (comportement inchangé).
ENV_BY_COST = "SHARD_BY_COST"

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
# Partition ponderee par le COUT (#29389)
# --------------------------------------------------------------------------


def estimate_cost(rel_path: str, repo_root: Path = REPO_ROOT) -> int:
    """Cout estime d'un fichier de test : sa TAILLE en octets.

    Le proxy est la taille du fichier : elle borne le nombre d'items
    collectes (un fichier de 200 Ko porte plus de tests qu'un fichier de
    2 Ko) sans jamais collecter la suite -- la collecte complete fait
    OOMer le runner gw2 (#27215, `oom_kill` mesure). Le cout REEL n'est pas
    connu avant l'execution : le proxy sert a REPARTIR, jamais a predire un
    mur.

    Un fichier absent ou illisible pese 0 : il est reparti comme les autres,
    il ne fait pas tomber la mesure.
    """
    try:
        return (Path(repo_root) / rel_path).stat().st_size
    except OSError:
        return 0


def _measured_costs_module():
    """Le module des couts MESURES, ou None s'il est indisponible.

    L'import est tolerant : le module vit a cote de celui-ci et la CI le
    rend importable par `PYTHONPATH` (#29389). S'il manque, la repartition
    retombe sur le proxy historique (taille), sans erreur.
    """
    ci_dir = Path(__file__).resolve().parent
    if str(ci_dir) not in sys.path:
        sys.path.insert(0, str(ci_dir))
    try:
        import measured_test_costs  # noqa: PLC0415
    except ImportError:
        return None
    return measured_test_costs


def cost_weights(
    files: list[str],
    repo_root: Path = REPO_ROOT,
    relpath: str = "scripts/ci/test_cost_table.json",
) -> dict[str, float]:
    """Poids de repartition d'un fichier de test, en SECONDES.

    Avec une table de durees mesurees (`scripts/ci/test_cost_table.json`) :
    la duree reelle du fichier quand il y figure, et sinon une **part du
    budget residuel** du corpus (le total mesure du run source moins la
    somme des durees tabulees, reparti au prorata de la taille). La somme
    des poids reproduit alors exactement le total mesure du corpus.

    Sans table : la TAILLE en octets — le comportement historique, inchange.

    Avec une table mais SANS ancre (`corpus_total_seconds` absent), le repli
    est le modele lineaire `secondes = intercept + pente x octets` ajuste sur
    les fichiers tabules, puis le ratio agrege si l'ajustement est degenere.
    Ce repli est un ordre de grandeur, pas une mesure : il applique aux
    fichiers rapides le cout fixe observe sur les fichiers lents
    (revue du 22/12 sur #33593).

    Le choix est fait a chaque appel : une table ajoutee ou retiree change
    la repartition sans toucher au code.
    """
    module = _measured_costs_module()
    if module is None:
        return {rel: float(estimate_cost(rel, repo_root)) for rel in files}
    try:
        poids = module.weights(files, repo_root, relpath)
    except (OSError, ValueError):
        return {rel: float(estimate_cost(rel, repo_root)) for rel in files}
    return {rel: float(valeur) for rel, valeur in poids.items()}


def partition_by_cost(
    files: list[str], total: int, weights: dict[str, float]
) -> list[list[str]]:
    """Repartit les fichiers par COUT decroissant (plus long d'abord).

    Le hachage repartit les FICHIERS, pas les ITEMS : quelques fichiers
    portent l'essentiel des tests, et une jambe peut alors recevoir
    l'essentiel du temps. La mesure du 2026-12-20 (run 50608688518,
    `Scripts Tests (CPU) (2)` coupee a 44,85 min pour 14,8 et 15,0 min
    sur les deux autres jambes) le montre sur une portee restreinte a 10
    suites.

    L'affectation est gloutonne (le plus lourd d'abord, vers la jambe la
    moins chargee) et deterministe : le tri porte sur `(-cout, chemin)`,
    et l'egalite est tranchee par le numero de jambe. Le meme corpus donne
    donc la meme repartition sur tous les runners et tous les OS.
    """
    legs: list[list[str]] = [[] for _ in range(total)]
    charges = [0.0] * total
    for rel in sorted(files, key=lambda r: (-weights.get(r, 0), r)):
        index = min(range(total), key=lambda i: (charges[i], i))
        legs[index].append(rel)
        charges[index] += weights.get(rel, 0)
    return legs


def shard_map(
    files: list[str], total: int, weights: dict[str, float] | None = None
) -> dict[str, int]:
    """Clef de jambe de chaque fichier (0-based).

    Sans `weights` : la repartition par hachage (identique a `shard_of`).
    Avec `weights` : la repartition ponderee par le cout. Dans les deux cas
    chaque fichier appartient a exactement UNE jambe.
    """
    if weights is None:
        return {rel: shard_of(rel, total) for rel in files}
    legs = partition_by_cost(files, total, weights)
    mapping: dict[str, int] = {}
    for index, leg in enumerate(legs):
        for rel in leg:
            mapping[rel] = index
    return mapping


# --------------------------------------------------------------------------
# Role 1 : plugin pytest
# --------------------------------------------------------------------------


class _ShardFilter:
    """Filtre de collecte : ne garde que les fichiers de la jambe courante."""

    def __init__(
        self,
        root: Path,
        index: int,
        total: int,
        mapping: dict[str, int] | None = None,
    ) -> None:
        self.root = root
        self.index = index
        self.total = total
        #: Clef de jambe par chemin relatif, quand la partition est ponderee
        #: par le cout (#29389). Vide -> le hachage decide.
        self.mapping = mapping or {}

    def relativize(self, path: Path) -> str | None:
        """Chemin relatif du depot, en separateurs `/` (None si hors depot)."""
        try:
            rel = path.resolve().relative_to(self.root.resolve())
        except (ValueError, OSError):
            return None
        return rel.as_posix()

    def owns(self, rel_path: str) -> bool:
        """Le fichier appartient-il a la jambe courante ?"""
        if self.mapping:
            index = self.mapping.get(rel_path)
            if index is not None:
                return index == self.index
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


def _cost_mapping(config, total: int, root: Path) -> dict[str, int]:
    """Clef de jambe ponderee par le cout, sur les racines reellement collectees.

    Les racines sont celles de la session pytest (`config.args`) : sur une
    portee RESTREINTE, la repartition doit porter sur les suites
    reellement collectees. Repartir sur l'ensemble complet laisse la
    concentration qui a coupe la jambe `Scripts Tests (CPU) (2)` du run
    50608688518 (44,85 min contre 14,8 et 15,0 min) intacte.

    Toute erreur de lecture -> table vide -> le hachage decide : l'organe
    ne peut jamais rendre la collecte aveugle.
    """
    roots = [str(arg) for arg in (getattr(config, "args", None) or [])]
    if not roots:
        roots = _default_roots(root)
    files = enumerate_test_files(roots, root)
    if not files:
        return {}
    weights = cost_weights(files, root)
    return shard_map(files, total, weights)


def pytest_configure(config) -> None:  # noqa: D103 - hook pytest
    settings = _shard_settings()
    if settings is None:
        return
    index, total = settings
    root = Path(getattr(config, "rootpath", None) or config.rootdir)
    mapping: dict[str, int] | None = None
    if os.environ.get(ENV_BY_COST, "").strip().lower() not in ("", "0", "false"):
        try:
            mapping = _cost_mapping(config, total, root) or None
        except (OSError, ValueError, subprocess.SubprocessError):
            mapping = None
    config._coursia_shard = _ShardFilter(root, index, total, mapping)  # noqa: SLF001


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
    parser.add_argument(
        "--by-cost",
        action="store_true",
        help=(
            "Repartir par COUT au lieu du hachage (#29389) : durees mesurees "
            "si la table `scripts/ci/test_cost_table.json` existe, sinon la "
            "taille des fichiers"
        ),
    )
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

    weights = cost_weights(files, REPO_ROOT)
    module = _measured_costs_module()
    table = module.load_table(REPO_ROOT) if module is not None else {}
    unite = "secondes" if table else "octets"
    fondement = module.fondement(REPO_ROOT) if module is not None else "taille"
    ancre = None
    if module is not None:
        mesure = module.load_measure(REPO_ROOT)
        valeur = mesure.get("corpus_total_seconds")
        if isinstance(valeur, (int, float)) and not isinstance(valeur, bool):
            ancre = round(float(valeur), 3)
    legs = (
        partition_by_cost(files, args.total, weights)
        if args.by_cost
        else partition(files, args.total)
    )
    if args.out_dir:
        out_dir = Path(args.out_dir)
        out_dir.mkdir(parents=True, exist_ok=True)
        for number, leg in enumerate(legs, start=1):
            target = out_dir / f"shard-{number}.txt"
            target.write_text("\n".join(leg) + "\n", encoding="utf-8", newline="\n")

    charges = [sum(weights.get(rel, 0) for rel in leg) for leg in legs]
    mean = sum(charges) / len(charges) if charges else 0
    report = {
        "total": args.total,
        "files": len(files),
        "by_cost": bool(args.by_cost),
        "cost_unit": unite,
        "cost_basis": fondement,
        "cost_anchor_seconds": ancre,
        "measured_files": len(table),
        "legs": [
            {
                "shard": number,
                "files": len(leg),
                "estimated_cost": round(charges[number - 1], 3),
            }
            for number, leg in enumerate(legs, start=1)
        ],
        "imbalance": (max(charges) / mean) if mean else None,
    }
    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        print(f"{len(files)} fichiers de test repartis en {args.total} jambes :")
        for number, leg in enumerate(legs, start=1):
            print(
                f"  jambe {number} : {len(leg)} fichiers, "
                f"cout estime {charges[number - 1]:.1f} {unite}"
            )
        if mean:
            print(f"  desequilibre du cout estime : {report['imbalance']:.3f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
