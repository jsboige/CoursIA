"""Recensement de la progression pedagogique par serie et sous-serie.

Fille de #29556 (progression pedagogique par serie) : premier organe, qui
mesure le symptome et ordonne les suites.

L'organe est en **lecture seule** : il ne deplace ni ne renomme rien. Pour
chaque serie (carnets partageant un prefixe de serie, canon #5081) et chaque
sous-serie (sous-dossier), il rend :

1. les **capstones** de sous-serie : chemin, numero courant, et numero
   d'origine dans le parcours principal quand la sous-serie vient d'une
   descente (lu dans le passage unique `git log -M` de `_history`) ;
2. les **sequences d'accrétions** de plus de quatre lettres sur un meme
   numero (`07b`..`07h`) ;
3. les **trous** de numerotation du parcours principal ;
4. les sous-series **d'un ou deux carnets**, avec la date du dernier commit
   de contenu (hors sorties et métadonnées), ou inconnue si ambiguë.

**Les deux formes de sous-série** (doctrine §4ter de #30623) sont lues dans le
registre `subseries_forms` : la forme A (sous-domaine) fait de l'escalier en
fin de numérotation un défaut, la forme B (banc de recherche) l'admet — pour
une sous-série **née ex nihilo** seulement. Une sous-série **non classée**
garde la lecture par défaut (forme A, le cas général) et l'organe la signale
au lieu de la laisser passer en silence.

**Portée du point 1, à lire avant d'interpréter « admis »** : le détecteur ne
voit que les carnets **déplacés** dans une sous-série, donc nés d'une descente.
Pour eux la forme ne décide pas et ils restent tous des défauts. Un capstone
né ex nihilo — le seul cas où la forme B admet l'escalier en fin — n'est pas
détecté aujourd'hui : par le recensement, `admis` est donc toujours faux. La
règle est encodée et testée à l'unité (`Capstone.admis`), pour que
l'extension du détecteur n'ait pas à réapprendre la doctrine.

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
import re
import subprocess
import sys
from collections import defaultdict, namedtuple
from dataclasses import dataclass, field, asdict
from datetime import datetime
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from nommage.naming_canon import parse_name  # noqa: E402
from nommage.numbering_holes import measure_paths  # noqa: E402
from subseries_forms import FORME_B, escalier_admis, forme_de  # noqa: E402


# --- donnees ----------------------------------------------------------------

@dataclass
class Capstone:
    """Un capstone de sous-serie : le carnet qui ferme la descente."""
    path: str
    current_number: str | None
    origin_number: str | None
    origin_path: str | None = None
    subseries: str = ""
    forme: str | None = None

    @property
    def nee_d_une_descente(self) -> bool:
        """Vrai si le carnet est venu d'une descente (chemin d'origine connu)."""
        return self.origin_path is not None

    @property
    def admis(self) -> bool:
        """Vrai si l'escalier en fin est admis : forme B ET née ex nihilo."""
        return escalier_admis(self.forme, nee_d_une_descente=self.nee_d_une_descente)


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
    subseries_formes: dict[str, str | None] = field(default_factory=dict)

    @property
    def capstones_defauts(self) -> list[Capstone]:
        """Les capstones qui restent un defaut (ni forme B nee ex nihilo)."""
        return [c for c in self.capstones if not c.admis]

    @property
    def severity(self) -> int:
        return (len(self.capstones_defauts) + len(self.accretion_runs)
                + len(self.holes) + len(self.tiny_subseries))

    def synthesis(self) -> str:
        parts = []
        if self.capstones:
            # Le compte est celui des defauts ; un capstone admis est dit a
            # part — jamais « 0 capstone(s) dont 1 admis » a cote d'une
            # severite de 0.
            texte = "%d capstone(s) en defaut" % len(self.capstones_defauts)
            admis = len(self.capstones) - len(self.capstones_defauts)
            if admis:
                texte += ", %d admis (forme B)" % admis
            parts.append(texte)
        if self.accretion_runs:
            parts.append("%d sequence(s) d'accretions" % len(self.accretion_runs))
        if self.holes:
            parts.append("%d trou(s)" % len(self.holes))
        if self.tiny_subseries:
            parts.append("%d sous-serie(s) minuscule(s)" % len(self.tiny_subseries))
        if not parts:
            return "serie propre"
        return ", ".join(parts)


# --- lecture git / arbre (lecture seule) ------------------------------------

def _git(repo: Path, *args: str) -> str:
    """Une commande git en lecture ; retourne stdout, ou '' en echec."""
    try:
        r = subprocess.run(["git", "-c", "core.quotePath=false", "-C", str(repo), *args],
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


# --- historique git en passage unique ---------------------------------------
#
# Avant : un `git log --follow` par carnet interrogé — 30,4 s en moyenne pour
# `last_content_commit`, 16,0 s pour `rename_origin` (mesure 2026-12-25, 15
# carnets de GameTheory), soit ~38 h extrapolées sur l'arbre entier. Un seul
# `git log -M --name-status` sur tout l'arbre prend 93,5 s (10 969 commits,
# 6,5 Mo) et rend la même information : les entrées sont rangées par chemin
# tel qu'il apparaît dans chaque commit, et `history_for` reconstitue la
# chaîne de renames comme `--follow` (le segment suivant est le `from` du
# dernier `R` rencontré). Le cache est clé par le SHA de HEAD : un repo qui
# avance entre deux appels re-mesure, un repo stable ne paie le passage
# qu'une fois.

_Entry = namedtuple("_Entry", ["sha", "date", "subject", "status", "old", "seq"])


class _History:
    """Historique complet du repo, chargé en un seul `git log -M`."""

    def __init__(self, repo: Path, head: str) -> None:
        self.repo = repo
        self.head = head
        self.by_path: dict[str, list[_Entry]] = defaultdict(list)
        self.loaded = False

    def load(self) -> None:
        out = _git(self.repo, "-c", "core.quotePath=false", "log", "-M",
                   "--name-status", "--format=COMMIT%x09%H%x09%cI%x09%s")
        # `seq` : numero du bloc dans `git log` (0 = HEAD, croissant vers
        # l'ancien) — c'est l'ordre total des commits, distinct de la date,
        # et c'est ce qui borne un segment d'ancien nom au renommage.
        for seq, block in enumerate(out.split("COMMIT\t")[1:]):
            lines = block.splitlines()
            if not lines:
                continue
            fields = lines[0].split("\t", 2)
            if len(fields) != 3:
                continue
            sha, date, subject = fields
            for line in lines[1:]:
                parts = line.split("\t")
                if len(parts) == 3 and parts[0][0] in "RC":
                    self.by_path[parts[2]].append(
                        _Entry(sha, date, subject, parts[0], parts[1], seq))
                elif len(parts) == 2 and parts[0][0] in "AMD":
                    self.by_path[parts[1]].append(
                        _Entry(sha, date, subject, parts[0], None, seq))
        self.loaded = True

    def history_for(self, path: str) -> list[_Entry]:
        """Entrées du carnet, du plus récent au plus ancien, renames suivis.

        Un segment d'ancien nom est borné au commit de renommage : après un
        `R`, seules les entrées plus anciennes que ce commit (`seq` supérieur)
        sont retenues. Sans la borne, un nom réutilisé après le renommage
        (nouveau carnet au même chemin) prêterait ses modifications au
        carnet suivi et ferait avancer `last_content_commit` à tort.
        """
        out: list[_Entry] = []
        name = path.replace("\\", "/")
        seen: set[str] = set()
        borne = -1  # seq du dernier rename suivi : retenir seq > borne
        while name and name not in seen:
            seen.add(name)
            for entry in self.by_path.get(name, []):
                if entry.seq <= borne:
                    continue
                out.append(entry)
                if entry.status.startswith("R") and entry.old:
                    borne = entry.seq
                    name = entry.old
                    break
            else:
                break
        return out


_HISTORY_CACHE: dict[str, _History] = {}


def _history(repo: Path) -> _History:
    """L'historique du repo, mis en cache tant que HEAD ne bouge pas."""
    head = _git(repo, "rev-parse", "HEAD").strip()
    if head:
        cached = _HISTORY_CACHE.get(str(repo))
        if cached is not None and cached.head == head and cached.loaded:
            return cached
    hist = _History(repo, head)
    hist.load()
    if head:
        _HISTORY_CACHE[str(repo)] = hist
    return hist


def rename_origin(repo: Path, path: str) -> str | None:
    """Chemin d'origine d'un carnet rename (le plus ancien `from` de la chaine).

    Changement de sens par rapport a l'ancienne implementation (fournée 2,
    #32982) : `git log --follow` rendait le nom precedent immediat, ce qui
    ne suffisait pas pour les chaînes de renommages multiples (954 carnets
    au moins deux renommages sur `main`). La fonction rend desormais le
    premier `from` de la chaîne, c'est-à-dire le chemin sous lequel le
    carnet a été créé. Les consommateurs, via `find_capstones` : `origin_path`
    decide `nee_d_une_descente` (renommage hors du chemin principal) et
    `origin_number` (numero porté par le nom d'origine). Pour un carnet
    renommé une seule fois, les deux sémantiques coïncident ; pour une
    chaîne de deux renommages ou plus, l'origine remonte jusqu'au nom de
    création.

    Un `git log --follow --diff-filter=R` par carnet coutait 16 s en moyenne
    sur le depot reel (mesure 2026-12-25 : 239,9 s pour 15 carnets) ; le
    passage unique de `_history` le remplace. Le passage global calcule les
    renames sur tout l'arbre : `history_for` ne visite que les lignes dont la
    **destination** est le carnet interroge, ce qui preserve le garde-fou
    d'origine — un carnet cree en place ne doit pas heriter l'origine d'un
    voisin renomme dans le meme commit. Les copies (`C`) ne sont jamais
    suivies : une copie n'est pas un renommage et ne rend pas d'origine.
    """
    origin: str | None = None
    for entry in _history(repo).history_for(path):
        if entry.status.startswith("R") and entry.old:
            origin = entry.old  # l'historique est du plus recent au plus ancien
    return origin


def _notebook_sources(repo: Path, rev: str, name: str) -> tuple | None:
    try:
        notebook = json.loads(_git(repo, "show", f"{rev}:{name}"))
        return tuple((c["cell_type"], "".join(c["source"])) for c in notebook["cells"])
    except (ValueError, TypeError, KeyError):
        return None


def _normalize_renamed_refs(repo: Path, sha: str, cells: tuple) -> tuple:
    """Substitue simultanément les références dont le renommage est prouvé.

    Un nom nu est utilisable seulement s'il désigne un unique chemin dans
    l'arbre parent. Les chemins qualifiés d'un autre dossier restent intacts.
    """
    out = _git(repo, "-c", "core.quotePath=false", "diff-tree", "-r", "-M",
               "--name-status", "--no-commit-id", sha + "^", sha)
    pairs = [p for line in out.splitlines() if len(p := line.split("\t")) == 3
             and p[0].startswith("R")]
    if not pairs:
        return cells
    names = defaultdict(int)
    suffixes = defaultdict(int)
    for path in _git(repo, "-c", "core.quotePath=false", "ls-tree", "-r",
                     "--name-only", sha + "^").splitlines():
        names[Path(path).name] += 1
        parts = path.split("/")
        for i in range(len(parts) - 1):
            suffixes["/".join(parts[i:])] += 1
    substitutions: dict[str, str] = {}
    for _, old, new in pairs:
        substitutions[old] = new
        old_parts, new_parts = old.split("/"), new.split("/")
        for i in range(1, len(old_parts) - 1):
            suffix = "/".join(old_parts[i:])
            if suffixes[suffix] == 1 and old_parts[i:-1] == new_parts[i:-1]:
                substitutions[suffix] = "/".join(new_parts[i:])
        if names[Path(old).name] == 1:
            substitutions[Path(old).name] = Path(new).name
    if not substitutions:
        return cells
    pattern = re.compile(r"(?<![\w/.-])(?:" + "|".join(
        re.escape(k) for k in sorted(substitutions, key=len, reverse=True)) + r")(?![\w.-])")
    def normalize(text: str) -> str:
        text = pattern.sub(lambda m: substitutions[m.group()], text)
        for _, old, new in pairs:
            if names[Path(old).name] == 1:
                token = re.compile(r"([\"']notebook[\"']\s*:\s*[\"'])"
                                   + re.escape(Path(old).stem) + r"([\"'])")
                text = token.sub(lambda m: m.group(1) + Path(new).stem + m.group(2), text)
        return text
    return tuple((kind, normalize(text)) for kind, text in cells)


def last_content_commit(repo: Path, path: str) -> str | None:
    """Date du dernier changement de sources, ou None si non mesurable.

    Les campagnes de densité identifiées sont ignorées uniquement si elles
    ne modifient aucun code. L'historique incomplet ou illisible reste inconnu.
    """
    current = path.replace("\\", "/")
    for entry in _history(repo).history_for(current):
        sha, date, subject, status = entry.sha, entry.date, entry.subject, entry.status
        old = entry.old if status.startswith("R") and entry.old else current
        added = status == "A"
        after = _notebook_sources(repo, sha, current)
        if after is None:
            return None
        if added:
            return date
        before = _notebook_sources(repo, sha + "^", old)
        if before is None:
            return None
        # Une passe de renommage peut aussi mettre à jour des liens ou des
        # chaînes dans un carnet tiers : ne retirer que les substitutions
        # attestées par des renames du même commit.
        if after == before:
            current = old
            continue
        before = _normalize_renamed_refs(repo, sha, before)
        if after != before:
            before_code = tuple(x for x in before if x[0] == "code")
            after_code = tuple(x for x in after if x[0] == "code")
            # Campagnes identifiées : #13410 (densité) et #17040 (reprise).
            # Un changement de code dans ces campagnes reste du contenu.
            if (re.search(r"#(?:13410|17040)\b", subject)
                    and "densit" in subject.lower() and before_code == after_code):
                current = old
                continue
            return date
        current = old
    return None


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
                        min_letters: int = 5, root: str = "") -> list[AccretionRun]:
    """Point 2 : les numeros portant plus de `min_letters - 1` lettres.

    Avec `root` donne, seuls les carnets a la racine de la serie mesuree
    comptent : une sequence d'accretions descendue dans un sous-dossier
    (descente validee, ex. Search-03b..03g dans InformedSearch/) n'est pas
    un defaut de tronc — les sous-dossiers sont rendus a part par
    `census_series`. Sans `root`, comportement historique (tous les
    dossiers) ; `census_series` passe toujours la racine.
    """
    by_number: dict[str, set[str]] = defaultdict(set)
    for p in paths:
        if root:
            parent = p.rsplit("/", 1)[0] if "/" in p else ""
            if parent != root:
                continue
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
    """Point 1 : les carnets de sous-serie venus d'une descente (rename).

    Ce sont les seuls que le detecteur voie : un capstone ne ex nihilo n'a pas
    de chemin d'origine et n'est pas rendu. Tous ceux qui sortent d'ici sont
    donc `nee_d_une_descente`, et ne peuvent pas etre `admis` (doctrine §4ter).
    """
    caps: list[Capstone] = []
    for path in sorted(c for lst in subs.values() for c in lst):
        origin = rename_origin(repo, path)
        if origin is None:
            continue
        base = path.rsplit("/", 1)[-1]
        origin_base = origin.rsplit("/", 1)[-1]
        subseries = path.rsplit("/", 1)[0] if "/" in path else ""
        caps.append(Capstone(
            path=path,
            current_number=parse_name(base).number,
            origin_number=parse_name(origin_base).number,
            origin_path=origin,
            subseries=subseries,
            forme=forme_de(subseries),
        ))
    return caps


def find_tiny_subseries(repo: Path, subs: dict[str, list[str]],
                        max_notebooks: int = 2) -> list[TinySubseries]:
    """Point 4 : les sous-series d'un ou deux carnets + dernier commit."""
    tiny: list[TinySubseries] = []
    for path, notebooks in subs.items():
        if 1 <= len(notebooks) <= max_notebooks:
            dates = [last_content_commit(repo, n) for n in notebooks]
            tiny.append(TinySubseries(
                path=path,
                notebook_count=len(notebooks),
                last_content_commit=max(dates, key=datetime.fromisoformat)
                if all(dates) else None,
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
    report.accretion_runs = find_accretion_runs(series_paths, prefix, root=root)
    report.holes = find_holes(series_paths, prefix)
    report.tiny_subseries = find_tiny_subseries(repo, subs)
    report.subseries_formes = {d: forme_de(d) for d in sorted(subs)}
    return report


def census(repo: Path, only: set[str] | None = None) -> list[SeriesReport]:
    """Les series de l'arbre, triees par severite (desc) puis nom.

    `only` borne la **mesure**, pas seulement l'affichage : les prefixes non
    demandes ne sont jamais mesures. Le cout du recensement est un seul
    passage `git log -M` sur tout l'arbre (voir `_history`) ; mesurer tout
    l'arbre pour n'en garder qu'une serie rendait `--series` inutilisable
    (mesure du 2026-12-09, #30722 : trente minutes sans une ligne de sortie,
    arbre toujours parcouru). Les prefixes demandes qui n'existent pas sont
    rendus vides, ce que l'appelant signale.
    """
    paths = all_ipynb(repo)
    by_prefix: dict[str, list[str]] = defaultdict(list)
    for p in paths:
        name = parse_name(p.rsplit("/", 1)[-1])
        if name.series is not None:
            by_prefix[name.series].append(p)
    if only is not None:
        by_prefix = {k: v for k, v in by_prefix.items() if k in only}
    reports = [census_series(repo, prefix, ps)
               for prefix, ps in by_prefix.items()]
    reports.sort(key=lambda r: (-r.severity, r.series))
    return reports


# --- rendu ------------------------------------------------------------------

def _marque_capstone(c: Capstone) -> str:
    """Ce que la doctrine dit de ce capstone, en fin de ligne de rendu."""
    if c.admis:
        return " [escalier en fin admis, forme B]"
    if c.forme == FORME_B:
        # Seul cas ou le lecteur peut s'attendre a une exemption.
        return " [ne d'une descente : la forme ne decide pas, defaut]"
    return ""


def render_text(reports: list[SeriesReport]) -> str:
    lignes: list[str] = []
    for r in reports:
        lignes.append("%s  [%s]  severite=%d" % (r.series, r.root, r.severity))
        lignes.append("  synthese : %s" % r.synthesis())
        for chemin, forme in sorted(r.subseries_formes.items()):
            lignes.append("  sous-serie : %s (forme %s)" % (
                chemin, forme if forme else "non classee"))
        for c in r.capstones:
            lignes.append("  capstone : %s (n=%s, origine %s%s)%s" % (
                c.path, c.current_number, c.origin_number,
                (" <- " + c.origin_path) if c.origin_path else "",
                _marque_capstone(c)))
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


def _capstone_json(c: Capstone) -> dict:
    """L'enregistrement machine d'un capstone, ses proprietes incluses."""
    record = asdict(c)
    record["nee_d_une_descente"] = c.nee_d_une_descente
    record["admis"] = c.admis
    return record


def to_json(report: SeriesReport) -> dict:
    """L'enregistrement machine d'une serie, pour `--json`.

    `asdict` ne porte que les champs : les proprietes qui font la synthese
    (`severity`, `capstones_defauts`, et par capstone `admis`) sont ajoutees
    ici. Sans elles, `--json` ne rendait ni la severite ni la liste des
    capstones qui restent un defaut, que le rendu texte affiche.
    """
    record = asdict(report)
    record["capstones"] = [_capstone_json(c) for c in report.capstones]
    record["capstones_defauts"] = [c.path for c in report.capstones_defauts]
    record["severity"] = report.severity
    return record


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", default=".", help="racine du depot git")
    ap.add_argument("--series", action="append", default=None,
                    help="prefixe de serie a mesurer (repétable) ; defaut : toutes")
    ap.add_argument("--json", action="store_true", help="sortie machine (JSON)")
    args = ap.parse_args()

    repo = Path(args.repo).resolve()
    wanted = set(args.series) if args.series else None
    reports = census(repo, wanted)
    if wanted is not None:
        missing = sorted(wanted - {r.series for r in reports})
        for prefix in missing:
            print("avertissement : aucune serie numerotee de prefixe %r" % prefix,
                  file=sys.stderr)

    if args.json:
        print(json.dumps({"repo": str(repo),
                          "series": [to_json(r) for r in reports]},
                         ensure_ascii=False, indent=2))
    else:
        print(render_text(reports))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
