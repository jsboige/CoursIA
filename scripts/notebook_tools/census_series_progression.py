"""Recensement de la progression pedagogique par serie et sous-serie.

Fille de #29556 (progression pedagogique par serie) : premier organe, qui
mesure le symptome et ordonne les suites.

L'organe est en **lecture seule** : il ne deplace ni ne renomme rien. Pour
chaque serie (carnets partageant un prefixe de serie, canon #5081) et chaque
sous-serie (sous-dossier), il rend :

1. les **capstones** de sous-serie : chemin, numero courant, et numero
   d'origine dans le parcours principal quand la sous-serie vient d'une
   descente (lu dans `git log --follow --diff-filter=R`) ;
2. les **sequences d'accrétions** de plus de quatre lettres sur un meme
   numero (`07b`..`07h`) ;
3. les **trous** de numerotation du parcours principal ;
4. les sous-series **d'un ou deux carnets**, avec la date du dernier commit
   qui touche le carnet (croise avec le recensement de #29529).

**Regle organ-first** : la grammaire des noms vient de `naming_canon` (canon
#5081), les trous de `numbering_holes` ; on les reutilise, on ne les reecrit
pas. Le point 4 reprendra `census_frozen_subseries` (PR #29545) des son merge ;
tant que celui-ci n'est pas sur main, la detection 1-2 carnets est faite ici en
lecture simple, sans dupliquer la sémantique "figée" de #29545.

Sortie : un tableau par serie, trie par severite, + une ligne de synthese par
serie. `--json` pour la machine.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from collections import defaultdict
from dataclasses import dataclass, field, asdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from naming_canon import parse_name  # noqa: E402
from numbering_holes import measure_paths  # noqa: E402


# --- donnees ----------------------------------------------------------------

@dataclass
class Capstone:
    """Un capstone de sous-serie : le carnet qui ferme la descente."""
    path: str
    current_number: str | None
    origin_number: str | None
    origin_path: str | None = None


@dataclass
class AccretionRun:
    """Une sequence d'accrétions sur un meme numero."""
    number: str
    letters: list[str]
    count: int

    def label(self) -> str:
        return "%s%s..%s" % (self.number, self.letters[0], self.letters[-1])


@dataclass
class TinySubseries:
    """Une sous-serie d'un ou deux carnets."""
    path: str
    notebook_count: int
    last_content_commit: str | None


@dataclass
class SeriesReport:
    series: str
    root: str
    capstones: list[Capstone] = field(default_factory=list)
    accretion_runs: list[AccretionRun] = field(default_factory=list)
    holes: list[int] = field(default_factory=list)
    tiny_subseries: list[TinySubseries] = field(default_factory=list)

    @property
    def severity(self) -> int:
        return (len(self.capstones) + len(self.accretion_runs)
                + len(self.holes) + len(self.tiny_subseries))

    def synthesis(self) -> str:
        if self.severity == 0:
            return "serie propre"
        parts = []
        if self.capstones:
            parts.append("%d capstone(s)" % len(self.capstones))
        if self.accretion_runs:
            parts.append("%d sequence(s) d'accretions" % len(self.accretion_runs))
        if self.holes:
            parts.append("%d trou(s)" % len(self.holes))
        if self.tiny_subseries:
            parts.append("%d sous-serie(s) minuscule(s)" % len(self.tiny_subseries))
        return ", ".join(parts)


# --- lecture git / arbre (lecture seule) ------------------------------------

def _git(repo: Path, *args: str) -> str:
    """Une commande git en lecture ; retourne stdout, ou '' en echec."""
    try:
        r = subprocess.run(["git", "-C", str(repo), *args],
                           capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
    except OSError:
        return ""
    if r.returncode != 0:
        return ""
    return r.stdout


def all_ipynb(repo: Path) -> list[str]:
    """Tous les `.ipynb` de l'arbre HEAD (chemins relatifs posix)."""
    out = _git(repo, "ls-tree", "-r", "HEAD", "--name-only")
    return sorted(p for p in out.splitlines() if p.strip().lower().endswith(".ipynb"))


def rename_origin(repo: Path, path: str) -> str | None:
    """Chemin d'origine d'un carnet rename (le plus ancien `from` de la chaine).

    `--follow` est **indispensable** : le pathspec seul exclut le fichier source
    du diff, si bien que la detection de rename ne voit que l'ajout et ne rend
    aucun `R`. Mais combine a `--name-status`, `--follow` n'est PAS borne au
    pathspec : le commit de descente emet aussi les autres renames du meme
    commit. On ne retient donc que la ligne `R` dont la **destination** est le
    fichier interroge — sinon un carnet cree en place heriterait l'origine d'un
    voisin (capstone fantome).
    """
    norm = path.replace("\\", "/")
    out = _git(repo, "log", "--follow", "--diff-filter=R",
               "--name-status", "--format=", "--", path)
    origin: str | None = None
    for line in out.splitlines():
        parts = line.split("\t")
        if parts and parts[0].startswith("R") and len(parts) >= 3 \
                and parts[2] == norm:
            origin = parts[1]  # git log est du plus recent au plus ancien
    return origin


def last_content_commit(repo: Path, path: str) -> str | None:
    """Date ISO (committer) du dernier commit touchant le carnet."""
    out = _git(repo, "log", "-1", "--format=%cI", "--", path)
    return out.strip() or None


# --- mesure par serie -------------------------------------------------------

def common_ancestor(dirs: list[str]) -> str:
    """Plus long ancetre commun (dossier) d'une liste de dossiers."""
    if not dirs:
        return ""
    grouped = [d.split("/") for d in dirs if d]
    if not grouped:
        return ""
    common: list[str] = []
    for comps in zip(*grouped):
        if len(set(comps)) == 1:
            common.append(comps[0])
        else:
            break
    return "/".join(common)


def find_accretion_runs(paths: list[str], prefix: str,
                        min_letters: int = 5) -> list[AccretionRun]:
    """Point 2 : les numeros portant plus de `min_letters - 1` lettres."""
    by_number: dict[str, set[str]] = defaultdict(set)
    for p in paths:
        name = parse_name(p.rsplit("/", 1)[-1])
        if name.series != prefix or name.number is None or name.accr is None:
            continue
        by_number[name.number].add(name.accr.lower())
    runs: list[AccretionRun] = []
    for number, letters in by_number.items():
        if len(letters) >= min_letters:
            runs.append(AccretionRun(number=number,
                                      letters=sorted(letters),
                                      count=len(letters)))
    runs.sort(key=lambda r: int(r.number))
    return runs


def find_holes(paths: list[str], prefix: str) -> list[int]:
    """Point 3 : les trous du parcours principal, via `numbering_holes`."""
    inv = measure_paths(paths, prefix=prefix)
    return list(inv.get("holes", []))


def _subseries_dirs(series_paths: list[str], root: str) -> dict[str, list[str]]:
    """Sous-dossiers (sous series) de la racine, mappés a leurs carnets."""
    subs: dict[str, list[str]] = defaultdict(list)
    root = root.rstrip("/")
    for p in series_paths:
        parent = p.rsplit("/", 1)[0] if "/" in p else ""
        if parent and parent != root and parent.startswith(root + "/"):
            # premier niveau sous la racine seulement
            depth = len(parent.split("/")) - len(root.split("/"))
            if depth == 1:
                subs[parent].append(p)
    return dict(subs)


def find_capstones(repo: Path, subs: dict[str, list[str]]) -> list[Capstone]:
    """Point 1 : les carnets de sous-serie venus d'une descente (rename)."""
    caps: list[Capstone] = []
    for path in sorted(c for lst in subs.values() for c in lst):
        origin = rename_origin(repo, path)
        if origin is None:
            continue
        base = path.rsplit("/", 1)[-1]
        origin_base = origin.rsplit("/", 1)[-1]
        caps.append(Capstone(
            path=path,
            current_number=parse_name(base).number,
            origin_number=parse_name(origin_base).number,
            origin_path=origin,
        ))
    return caps


def find_tiny_subseries(repo: Path, subs: dict[str, list[str]],
                        max_notebooks: int = 2) -> list[TinySubseries]:
    """Point 4 : les sous-series d'un ou deux carnets + dernier commit."""
    tiny: list[TinySubseries] = []
    for path, notebooks in subs.items():
        if 1 <= len(notebooks) <= max_notebooks:
            dates = [d for d in (last_content_commit(repo, n) for n in notebooks)
                     if d]
            tiny.append(TinySubseries(
                path=path,
                notebook_count=len(notebooks),
                last_content_commit=max(dates) if dates else None,
            ))
    tiny.sort(key=lambda t: (t.notebook_count, t.path))
    return tiny


def census_series(repo: Path, prefix: str,
                  series_paths: list[str]) -> SeriesReport:
    """Assemble les quatre mesures pour une serie (un prefixe)."""
    parents = [p.rsplit("/", 1)[0] for p in series_paths if "/" in p]
    root = common_ancestor(parents)
    report = SeriesReport(series=prefix, root=root)
    subs = _subseries_dirs(series_paths, root)
    report.capstones = find_capstones(repo, subs)
    report.accretion_runs = find_accretion_runs(series_paths, prefix)
    report.holes = find_holes(series_paths, prefix)
    report.tiny_subseries = find_tiny_subseries(repo, subs)
    return report


def census(repo: Path) -> list[SeriesReport]:
    """Toutes les series de l'arbre, tries par severite (desc) puis nom."""
    paths = all_ipynb(repo)
    by_prefix: dict[str, list[str]] = defaultdict(list)
    for p in paths:
        name = parse_name(p.rsplit("/", 1)[-1])
        if name.series is not None:
            by_prefix[name.series].append(p)
    reports = [census_series(repo, prefix, ps)
               for prefix, ps in by_prefix.items()]
    reports.sort(key=lambda r: (-r.severity, r.series))
    return reports


# --- rendu ------------------------------------------------------------------

def render_text(reports: list[SeriesReport]) -> str:
    lignes: list[str] = []
    for r in reports:
        lignes.append("%s  [%s]  severite=%d" % (r.series, r.root, r.severity))
        lignes.append("  synthese : %s" % r.synthesis())
        for c in r.capstones:
            lignes.append("  capstone : %s (n=%s, origine %s%s)" % (
                c.path, c.current_number, c.origin_number,
                (" <- " + c.origin_path) if c.origin_path else ""))
        for a in r.accretion_runs:
            lignes.append("  accretion : %s (%d lettres)" % (a.label(), a.count))
        if r.holes:
            lignes.append("  trous     : %s" % ", ".join(str(h) for h in r.holes))
        for t in r.tiny_subseries:
            lignes.append("  minuscule : %s (%d carnet%s, dernier commit %s)" % (
                t.path, t.notebook_count,
                "s" if t.notebook_count > 1 else "", t.last_content_commit or "?"))
    if not reports:
        lignes.append("(aucune serie numerotee)")
    return "\n".join(lignes)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", default=".", help="racine du depot git")
    ap.add_argument("--series", action="append", default=None,
                    help="prefixe de serie a mesurer (repétable) ; defaut : toutes")
    ap.add_argument("--json", action="store_true", help="sortie machine (JSON)")
    args = ap.parse_args()

    repo = Path(args.repo).resolve()
    reports = census(repo)
    if args.series:
        wanted = set(args.series)
        reports = [r for r in reports if r.series in wanted]
        reports.sort(key=lambda r: (-r.severity, r.series))

    if args.json:
        print(json.dumps({"repo": str(repo),
                          "series": [asdict(r) for r in reports]},
                         ensure_ascii=False, indent=2))
    else:
        print(render_text(reports))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
