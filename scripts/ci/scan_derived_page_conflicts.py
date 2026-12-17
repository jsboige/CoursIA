#!/usr/bin/env python3
"""Scan ``merge-tree`` des PR ouvertes : quels conflits tombent sur les agregats derives.

Pourquoi cet organe (#30822)
----------------------------
Les grosses reorganisations (Physique, Lean, ICT, SymPy) entrent en conflit
avec ``main`` non pas sur le contenu des carnets mais sur sept fichiers
d'agregat derives : pages generees, registres, baselines, catalogue, CSV de
traduction. Le critere de mort de #30822 est une mesure -- « un scan
``merge-tree`` des PR ouvertes ne trouve plus aucun conflit sur ces sept
fichiers » -- qui se prenait a la main. Cet organe la rend rejouable : une
commande, un verdict, un code de sortie.

Ce qu'il mesure
---------------
Pour chaque PR ouverte, la tete est lue par ``refs/pull/<N>/head`` -- jamais
par le nom de branche, qui ment sur une PR de fork -- puis::

    git merge-tree --write-tree --name-only --no-messages -X no-renames <base> <tete>

``--write-tree`` rend l'arbre que la fusion produirait et sort en 1 sur un
conflit textuel ; ``--name-only --no-messages`` reduit la sortie a l'arbre
puis un chemin en conflit par ligne. ``-X no-renames`` est le choix prudent
pour une liste de chemins : ``main`` renomme un fichier surveille pendant
qu'une PR le modifie, et git -- qui suit les renommages par defaut --
rapporte le conflit au nouveau chemin, hors de la liste ; sans suivi, c'est
un conflit modification/suppression sur le chemin surveille. Mesure du 08/12
(74 PR ouvertes, git 2.51) : les deux options rendent le meme verdict sur les
sept agregats et ne different que par les chemins nommes d'une PR.
``--detect-renames`` rejoue le comportement par defaut de git.

L'option n'est honoree qu'a partir de git 2.50.0. Avant, la strategie ``ort``
de ``merge-tree`` accepte ``-X no-renames`` sans en tenir compte et suit les
renommages quand meme (``merge-ort.c``, de 2.43 a 2.49 : ``detect_renames``
est un champ ignore ; le test de ``detect_renames`` apparait en 2.50). Le
conflit du fichier surveille renomme part alors a son nouveau chemin, et le
scan le declarerait hors agregats : un vert sur une mesure autre que celle
demandee. L'organe lit donc la version de git avant de mesurer. En dessous du
seuil, ou devant une version illisible, le scan sans ``--detect-renames`` est
non concluant (code 2) et nomme la cause ; avec ``--detect-renames``, la
mesure est celle du comportement par defaut de git, identique sur toutes les
versions.

Contre quelle base
------------------
Par defaut, ``main`` pour toutes les PR : la lettre du critere de mort, et la
mesure prudente. Une PR empilee (base declaree = une branche d'une autre PR
ouverte) y herite des conflits de sa pile -- bien reels, puisqu'elle les
rencontrera au retarget -- et elle est signalee comme telle.
``--against declared`` mesure au contraire chaque PR contre sa base declaree,
comme le fait GitHub ; c'est la seule vue comparable a ``mergeable``, donc
celle qu'utilise ``--server-state`` pour confronter le scan au verdict du
serveur.

Sorties et codes de retour
--------------------------
Le texte liste, pour chaque fichier surveille, les PR en conflit dessus.

    0  toutes les PR ouvertes ont ete mesurees et aucun conflit ne tombe sur
       un fichier surveille
    1  au moins une PR est en conflit sur un fichier surveille
    2  la mesure n'est pas concluante : aucune PR lue, liste tronquee par
       ``--limit``, ou au moins une PR n'a pas pu etre mesuree (tete absente
       apres fetch, ``merge-tree`` muet, ou -- sous ``--server-state`` --
       serveur en conflit la ou le scan local n'en trouve pas) ; sans
       ``--detect-renames``, aussi, un git anterieur a 2.50.0, qui ignore
       ``-X no-renames``

Un conflit sur un fichier surveille l'emporte toujours sur l'illisible : un
rouge certain ne devient pas « a revoir » parce qu'un voisin n'a pas pu etre
lu. En revanche aucun vert ne se declare sur une lecture ratee.

Cout
----
Aucune ref locale n'est ecrite, pas même une ref de suivi : chaque fetch porte
``--refmap=`` (vide), qui interdit a git de mettre a jour
``refs/remotes/origin/*``. Les têtes absentes du depot local sont rapatriees en
un aller-retour par lot de ``FETCH_BATCH`` refspecs ``refs/pull/<N>/head`` ; un
lot en echec est rejoue une tete a la fois. Le sha d'une base est lu par
``ls-remote`` -- jamais dans ``FETCH_HEAD``, qu'un autre ``git fetch`` du meme
clone peut reecrire -- et rapatrie seulement s'il manque au depot local.
``origin`` doit donc etre le depot des PR. ``--json`` rend la mesure machine ;
``--pr`` borne le scan a des PR choisies ; ``--watch`` remplace la liste des
fichiers surveilles.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path

EXIT_CLEAN = 0
EXIT_CONFLICT = 1
EXIT_UNREADABLE = 2

DEFAULT_SLUG = "jsboige/CoursIA"
DEFAULT_BASE = "origin/main"
MAIN_BRANCH = "main"
DEFAULT_LIMIT = 1000
#: Refspecs par ``git fetch`` : un aller-retour reseau par lot.
FETCH_BATCH = 40
#: Secondes : un fetch est un aller-retour reseau, un ``merge-tree`` lit deux arbres.
GIT_TIMEOUT_S = 900.0
TAIL_MAX_CHARS = 300
PROGRESS_EVERY = 25
#: Premiere version de git dont la strategie ``ort`` honore ``detect_renames`` -- donc
#: ``-X no-renames``. En dessous, ``merge-tree`` accepte l'option et suit les renommages.
SEUIL_NO_RENAMES_HONORE = (2, 50, 0)

#: Les sept agregats derives de #30822 (table du corps de l'issue, mesure du 06/12).
WATCHED_AGGREGATES: tuple[str, ...] = (
    "docs/reference/lean-material-map.md",
    "docs/reference/pyodide-eligibilite.md",
    "scripts/notebook_tools/live_read_registry.json",
    "scripts/tests/baseline_nb_nav_coverage.json",
    "scripts/notebook_tools/pedagogy_density_baseline.json",
    "_quarto.yml",
    "translations/symbolicai-lean/symbolicai-lean.csv",
)

#: Point de couture des tests : ``runner(cmd, timeout) -> (code, stdout, stderr)``, sans shell.
Runner = Callable[..., tuple[int, str, str]]

_SHA_RE = re.compile(r"[0-9a-f]{40,64}")
#: ``git --version`` : ``git version 2.43.0``, ``2.51.0.windows.1``, ``2.39.5 (Apple Git-154)``.
_VERSION_RE = re.compile(r"git version (\d+)\.(\d+)\.(\d+)")
#: Nom de branche sans caractere qu'un refspec ou une option de git lirait autrement.
_BRANCH_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9._/-]*")

REPO_ROOT = Path(__file__).resolve().parents[2]


class ScanError(RuntimeError):
    """L'instrument n'a pas produit de mesure (enumeration, base ou git inutilisable)."""


def run_subprocess(cmd: Sequence[str], timeout: float | None = None) -> tuple[int, str, str]:
    """Execute ``cmd`` sans shell et rend ``(code, stdout, stderr)`` : le runner par defaut."""
    try:
        proc = subprocess.run(
            list(cmd), capture_output=True, text=True, encoding="utf-8",
            errors="replace", timeout=timeout,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return 128, "", f"{type(exc).__name__}: {exc}"
    return proc.returncode, proc.stdout, proc.stderr


def _git(runner: Runner, repo: Path, *args: str) -> tuple[int, str, str]:
    # core.quotePath=false : un chemin non ASCII sort brut, pas entre guillemets en octal.
    return runner(
        ["git", "-c", "core.quotePath=false", "-C", str(repo), *args],
        timeout=GIT_TIMEOUT_S,
    )


def _fetch(runner: Runner, repo: Path, *refspecs: str) -> tuple[int, str, str]:
    """``git fetch`` sans ecrire la moindre ref, quels que soient les refspecs configures.

    Un fetch met a jour les refs de suivi (``refs/remotes/origin/*``) des qu'un
    ref demande matche un refspec de ``remote.<nom>.fetch`` ; ``--refmap=``
    (vide) l'empeche : seuls les objets arrivent, plus ``FETCH_HEAD``.
    """
    return _git(runner, repo, "fetch", "--quiet", "--no-tags", "--refmap=", "origin", *refspecs)


def _tail(text: str, limit: int = TAIL_MAX_CHARS) -> str:
    """Queue bornee d'une sortie : la cause d'un echec git est presque toujours a la fin."""
    text = (text or "").strip()
    return text if len(text) <= limit else "..." + text[-limit:]


def _chunks(items: Sequence, size: int) -> Iterator[Sequence]:
    for start in range(0, len(items), size):
        yield items[start:start + size]


@dataclass(frozen=True)
class PrHead:
    """Une PR ouverte, telle que ``gh pr list`` la rend."""

    number: int
    head: str
    declared_base: str
    is_draft: bool = False
    #: Verdict du serveur, seulement sous ``--server-state`` : CONFLICT, CLEAN ou UNKNOWN.
    server: str = "UNKNOWN"


@dataclass
class PrResult:
    """Mesure d'une PR ; ``reason`` non vide = illisible, jamais propre."""

    pr: PrHead
    base_ref: str = ""
    base_sha: str = ""
    conflicted: list[str] = field(default_factory=list)
    reason: str = ""

    @property
    def unreadable(self) -> bool:
        return bool(self.reason)

    def watched(self, watched: Sequence[str]) -> list[str]:
        return [path for path in self.conflicted if path in watched]

    def to_dict(self, watched: Sequence[str]) -> dict:
        if self.unreadable:
            status = "UNKNOWN"
        elif self.watched(watched):
            status = "CONFLICT"
        else:
            status = "CLEAN"
        return {
            "pr": self.pr.number,
            "head": self.pr.head,
            "is_draft": self.pr.is_draft,
            "declared_base": self.pr.declared_base,
            "measured_against": self.base_ref,
            "status": status,
            "watched_conflicts": self.watched(watched),
            "other_conflicts": [p for p in self.conflicted if p not in watched],
            "reason": self.reason,
        }


@dataclass
class Report:
    against: str
    base_ref: str
    base_sha: str
    watched: tuple[str, ...]
    measured_at: str
    results: list[PrResult] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)
    truncated: bool = False

    def conflicting(self) -> list[PrResult]:
        """PR en conflit sur au moins un fichier surveille, par numero croissant."""
        return sorted(
            (r for r in self.results if r.watched(self.watched)), key=lambda r: r.pr.number)

    def other_only(self) -> list[PrResult]:
        """PR en conflit, mais sur d'autres fichiers que les fichiers surveilles."""
        return sorted(
            (r for r in self.results
             if r.conflicted and not r.watched(self.watched) and not r.unreadable),
            key=lambda r: r.pr.number)

    def unreadable(self) -> list[PrResult]:
        return sorted((r for r in self.results if r.unreadable), key=lambda r: r.pr.number)

    @property
    def verdict(self) -> str:
        if self.conflicting():
            return "CONFLICTS"
        if self.truncated or not self.results or self.unreadable():
            return "UNREADABLE"
        return "CLEAN"

    @property
    def exit_code(self) -> int:
        return {"CLEAN": EXIT_CLEAN, "CONFLICTS": EXIT_CONFLICT,
                "UNREADABLE": EXIT_UNREADABLE}[self.verdict]

    def counts(self) -> dict[str, int]:
        clean = sum(1 for r in self.results if not r.conflicted and not r.unreadable)
        return {
            "pr_total": len(self.results),
            "conflict_watched": len(self.conflicting()),
            "conflict_other_only": len(self.other_only()),
            "unreadable": len(self.unreadable()),
            "clean": clean,
        }

    def to_dict(self) -> dict:
        return {
            "verdict": self.verdict,
            "exit_code": self.exit_code,
            "against": self.against,
            "base_ref": self.base_ref,
            "base_sha": self.base_sha,
            "measured_at": self.measured_at,
            "watched": list(self.watched),
            "truncated": self.truncated,
            "counts": self.counts(),
            "notes": self.notes,
            "prs": [r.to_dict(self.watched) for r in self.results],
        }


def git_version(runner: Runner, repo: Path) -> tuple[int, int, int] | None:
    """Version du git qui mesure, ou ``None`` si ``git --version`` est muet ou illisible."""
    rc, out, _ = _git(runner, repo, "--version")
    found = _VERSION_RE.search(out or "")
    if rc != 0 or not found:
        return None
    return int(found[1]), int(found[2]), int(found[3])


def resolve_commit(runner: Runner, repo: Path, ref: str) -> str | None:
    """Sha complet du commit designe par ``ref``, ou ``None`` s'il n'est pas lisible."""
    rc, out, _ = _git(runner, repo, "rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}")
    sha = out.strip()
    if rc != 0 or not _SHA_RE.fullmatch(sha):
        return None
    return sha


def commit_exists(runner: Runner, repo: Path, sha: str) -> bool:
    return _git(runner, repo, "cat-file", "-e", f"{sha}^{{commit}}")[0] == 0


def list_open_prs(runner: Runner, slug: str, limit: int, server_state: bool) -> list[dict]:
    """Lignes de ``gh pr list --state open`` ; une lecture ratee leve ``ScanError``."""
    fields = ["number", "headRefOid", "isDraft", "baseRefName"]
    if server_state:
        fields += ["mergeable", "mergeStateStatus"]
    rc, out, err = runner(
        ["gh", "pr", "list", "--repo", slug, "--state", "open",
         "--limit", str(limit), "--json", ",".join(fields)],
        timeout=GIT_TIMEOUT_S,
    )
    if rc != 0:
        raise ScanError(f"`gh pr list` a echoue (code {rc}) : {_tail(err or out)}")
    try:
        rows = json.loads(out)
    except ValueError:
        rows = None
    if not isinstance(rows, list) or not all(isinstance(row, dict) for row in rows):
        raise ScanError("`gh pr list` n'a pas rendu une liste d'objets JSON")
    return rows


def row_to_pr(row: dict, server_state: bool = False) -> PrHead:
    """Une ligne de ``gh pr list`` ; le verdict du serveur n'est lu que sur demande."""
    number = row.get("number")
    head = row.get("headRefOid")
    server = "UNKNOWN"
    if server_state:
        if row.get("mergeable") == "CONFLICTING" or row.get("mergeStateStatus") == "DIRTY":
            server = "CONFLICT"
        elif row.get("mergeable") == "MERGEABLE":
            server = "CLEAN"
    return PrHead(
        number=number if isinstance(number, int) and number > 0 else -1,
        head=head if isinstance(head, str) and _SHA_RE.fullmatch(head) else "",
        declared_base=str(row.get("baseRefName") or ""),
        is_draft=bool(row.get("isDraft")),
        server=server,
    )


def fetch_heads(runner: Runner, repo: Path, prs: Sequence[PrHead]) -> list[str]:
    """Rapporte les têtes absentes du depot local, sans ecrire de ref.

    Un aller-retour par lot de ``FETCH_BATCH`` refspecs ``refs/pull/<N>/head``
    ; seules les têtes absentes sont demandees. Un lot en echec est rejoue
    refspec par refspec : une tête introuvable (force-push entre
    l'enumeration et le fetch) ne rend pas illisibles ses voisines de lot.
    Rend un motif par tête en echec -- l'echec n'arrete pas le scan : la tête
    alors non presente est declaree illisible, une a une, par la mesure.
    """
    failures: list[str] = []
    pending = [pr for pr in prs if pr.head and not commit_exists(runner, repo, pr.head)]
    for batch in _chunks(pending, FETCH_BATCH):
        refspecs = [f"+refs/pull/{pr.number}/head" for pr in batch]
        rc, out, err = _fetch(runner, repo, *refspecs)
        if rc == 0:
            continue
        if len(batch) == 1:
            failures.append(
                f"`git fetch` de la tête de #{batch[0].number} a echoue "
                f"(code {rc}) : {_tail(err or out)}")
            continue
        for pr in batch:
            failures.extend(fetch_heads(runner, repo, [pr]))
    return failures


def remote_branch_sha(runner: Runner, repo: Path, branch: str) -> str | None:
    """Sha de ``refs/heads/<branch>`` tel que ``origin`` le sert, ou ``None``.

    Le sha est lu par ``ls-remote``, jamais dans ``FETCH_HEAD`` : un autre
    ``git fetch`` du meme clone peut le reecrire entre le fetch et la lecture.
    Il n'est rapatrie par ``fetch`` que s'il manque au depot local.
    """
    if not _BRANCH_RE.fullmatch(branch):
        return None
    rc, out, _ = _git(runner, repo, "ls-remote", "--heads", "origin", f"refs/heads/{branch}")
    shas = [line.split()[0] for line in out.splitlines() if line.strip()]
    if rc != 0 or len(shas) != 1 or not _SHA_RE.fullmatch(shas[0]):
        return None
    if commit_exists(runner, repo, shas[0]):
        return shas[0]
    rc, _, _ = _fetch(runner, repo, f"+refs/heads/{branch}")
    if rc != 0:
        return None
    return shas[0] if commit_exists(runner, repo, shas[0]) else None


def base_sha_of(runner: Runner, repo: Path, ref: str, fetch: bool) -> str | None:
    """Sha de la base de mesure : servie par ``origin``, rapatriee seulement si elle manque.

    ``fetch=False`` (``--no-fetch``) lit la ref locale telle quelle ; une ref
    qui ne commence pas par ``origin/`` n'est jamais demandee au serveur.
    """
    if fetch and ref.startswith("origin/"):
        return remote_branch_sha(runner, repo, ref[len("origin/"):])
    return resolve_commit(runner, repo, ref)


def merge_tree_conflicts(runner: Runner, repo: Path, base_sha: str, head_sha: str,
                         detect_renames: bool = False) -> list[str] | None:
    """Chemins en conflit textuel de la fusion de ``head_sha`` dans ``base_sha``.

    Rend ``None`` quand la fusion n'a pas pu etre calculee -- jamais une
    liste vide sur une sortie inattendue.
    """
    merge_options: tuple[str, ...] = () if detect_renames else ("-X", "no-renames")
    rc, out, _ = _git(runner, repo, "merge-tree", "--write-tree", "--name-only",
                      "--no-messages", *merge_options, base_sha, head_sha)
    # Toute sortie inattendue (erreur git, option refusee, conflit sans chemin) rend None :
    # jamais une liste vide sur une mesure que l'organe n'a pas comprise.
    lines = out.splitlines()
    if not lines or not _SHA_RE.fullmatch(lines[0].strip()):
        return None
    paths = [line for line in lines[1:] if line.strip()]
    if rc == 1:
        return paths or None
    return [] if rc == 0 and not paths else None


def scan_prs(runner: Runner, repo: Path, prs: Sequence[PrHead], *, base_ref: str, base_sha: str,
             against: str, detect_renames: bool, fetch: bool,
             log: Callable[[str], None]) -> list[PrResult]:
    """Mesure chaque PR ; une tete non lisible est declaree illisible, jamais propre."""
    if fetch:
        for motif in fetch_heads(runner, repo, prs):
            log(f"echec de fetch : {motif}")
    declared_shas: dict[str, str | None] = {}
    results: list[PrResult] = []
    for index, pr in enumerate(prs, start=1):
        result = PrResult(pr=pr, base_ref=base_ref, base_sha=base_sha)
        results.append(result)
        if not pr.head:
            result.reason = "headRefOid absent ou invalide dans la reponse de gh"
            continue
        if not commit_exists(runner, repo, pr.head):
            result.reason = "tete absente du depot local" + (" apres fetch" if fetch else "")
            continue
        if against == "declared" and pr.declared_base != MAIN_BRANCH:
            if pr.declared_base not in declared_shas:
                declared_shas[pr.declared_base] = base_sha_of(
                    runner, repo, f"origin/{pr.declared_base}", fetch)
            declared_sha = declared_shas[pr.declared_base]
            if declared_sha is None:
                result.reason = f"base declaree `{pr.declared_base}` illisible sur origin"
                continue
            result.base_ref, result.base_sha = f"origin/{pr.declared_base}", declared_sha
        paths = merge_tree_conflicts(
            runner, repo, result.base_sha, pr.head, detect_renames=detect_renames)
        if paths is None:
            result.reason = ("`merge-tree` n'a pas rendu d'arbre (histoires sans ancetre "
                             "commun, ou erreur git)")
        else:
            result.conflicted = paths
        if index % PROGRESS_EVERY == 0:
            log(f"{index}/{len(prs)} PR mesurees")
    return results


def collect(runner: Runner, repo: Path, *, slug: str = DEFAULT_SLUG,
            base_ref: str = DEFAULT_BASE, watched: Sequence[str] = WATCHED_AGGREGATES,
            against: str = "main", detect_renames: bool = False, server_state: bool = False,
            pr_filter: Sequence[int] = (), limit: int = DEFAULT_LIMIT, fetch: bool = True,
            log: Callable[[str], None] = lambda _message: None) -> Report:
    """Enumere, rapatrie, mesure ; rend le rapport, ou leve ``ScanError``."""
    if not detect_renames:
        version = git_version(runner, repo)
        if version is None:
            # On ne sait pas si ce git honore l'option : pas de vert sur une mesure incertaine.
            raise ScanError(
                "version de git illisible (`git --version`) : sans --detect-renames, le scan exige "
                "un git qui honore `-X no-renames` dans `merge-tree` (2.50.0 et apres) ; mesurer "
                "avec --detect-renames, qui suit les renommages comme le fait git par defaut")
        if version < SEUIL_NO_RENAMES_HONORE:
            # git suit alors les renommages malgre -X no-renames : la mesure ne serait pas
            # celle demandee. On s'arrete avant toute lecture plutot que de rendre un vert.
            raise ScanError(
                f"git ({'.'.join(str(chiffre) for chiffre in version)}) ignore `-X no-renames` "
                f"dans `merge-tree` : la mesure sans suivi des renommages est impossible "
                f"(option honoree a partir de git 2.50.0) ; mettre a jour git, ou mesurer "
                f"avec --detect-renames, qui suit les renommages comme le fait git par defaut")
    rows = list_open_prs(runner, slug, limit, server_state)
    prs = [row_to_pr(row, server_state) for row in rows]
    report = Report(
        against=against, base_ref=base_ref, base_sha="", watched=tuple(watched),
        measured_at=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
    if pr_filter:
        wanted = sorted(set(pr_filter))
        prs = [pr for pr in prs if pr.number in wanted]
        for number in wanted:
            if not any(pr.number == number for pr in prs):
                report.results.append(PrResult(
                    pr=PrHead(number=number, head="", declared_base=""),
                    reason="PR demandee non ouverte ou inconnue"))
    else:
        report.truncated = len(rows) >= limit
    base_sha = base_sha_of(runner, repo, base_ref, fetch)
    if base_sha is None:
        raise ScanError(f"base `{base_ref}` illisible : absente ou mal formee sur origin, "
                        f"ou absente du depot local")
    report.base_sha = base_sha
    measured = scan_prs(runner, repo, prs, base_ref=base_ref, base_sha=base_sha,
                        against=against, detect_renames=detect_renames, fetch=fetch, log=log)
    report.results.extend(measured)
    compared = concordantes = 0
    for result in measured:
        comparable = (result.pr.server != "UNKNOWN" and not result.unreadable
                      and result.base_ref == f"origin/{result.pr.declared_base}")
        if not comparable:
            continue
        compared += 1
        if result.pr.server == "CONFLICT" and not result.conflicted:
            result.reason = ("ecart avec le serveur : GitHub declare la PR en conflit, "
                             "le scan local n'en trouve pas")
        elif result.pr.server == "CLEAN" and result.conflicted:
            report.notes.append(
                f"GitHub declare #{result.pr.number} fusionnable, le scan local y trouve "
                f"{len(result.conflicted)} conflit(s)")
        else:
            concordantes += 1
    if server_state:
        skipped = sum(1 for r in measured if r.pr.server != "UNKNOWN"
                      and r.base_ref != f"origin/{r.pr.declared_base}")
        # La concordance se lit dans la note : un accord total n'est pas une absence d'ecart.
        report.notes.append(f"comparaison au serveur : {compared} PR comparee(s), "
                            f"{concordantes} concordante(s), {skipped} ecartee(s) "
                            f"(base mesuree != base declaree)")
    return report


def render(report: Report) -> str:
    """Rapport lisible : un bloc par fichier surveille en conflit, puis le verdict."""
    out = [
        f"Scan merge-tree de {len(report.results)} PR ouverte(s) contre `{report.against}` "
        f"-- base `{report.base_ref}` = {report.base_sha[:12]}, mesure du {report.measured_at}",
        f"Fichiers surveilles ({len(report.watched)}) : {', '.join(report.watched)}",
    ]
    conflicting = report.conflicting()
    for path in report.watched:
        numbers = sorted(r.pr.number for r in conflicting if path in r.conflicted)
        if numbers:
            out.append(f"  {path} : {', '.join(f'#{n}' for n in numbers)}")
    if not conflicting:
        out.append("Aucune PR en conflit sur un fichier surveille.")
    for result in conflicting:
        others = len(result.conflicted) - len(result.watched(report.watched))
        stacked = ""
        if result.pr.declared_base != MAIN_BRANCH and report.against == "main":
            stacked = f" ; empilee (base declaree {result.pr.declared_base})"
        out.append(f"CONFLIT  #{result.pr.number} tete {result.pr.head[:12]} -- "
                   f"surveilles : {len(result.watched(report.watched))} ; autres : {others}"
                   f"{stacked}")
    if report.other_only():
        detail = ", ".join(f"#{r.pr.number} ({len(r.conflicted)})" for r in report.other_only())
        out.append(f"Conflits sur d'autres fichiers seulement : {detail}")
    for result in report.unreadable():
        out.append(f"ILLISIBLE #{result.pr.number} -- {result.reason}")
    for note in report.notes:
        out.append(f"Note : {note}")
    counts = report.counts()
    out.append(
        f"VERDICT : {report.verdict} -- {counts['conflict_watched']} PR en conflit sur un "
        f"fichier surveille ; {counts['conflict_other_only']} sur d'autres fichiers seulement ; "
        f"{counts['unreadable']} illisible(s) ; {counts['clean']} sans conflit. "
        f"Exit {report.exit_code}.")
    return "\n".join(out)


def parse_args(argv: Sequence[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        prog="scan_derived_page_conflicts.py",
        description="Scan merge-tree des PR ouvertes : quelles PR sont en conflit sur les "
                    "fichiers d'agregat derives (critere de mort de #30822).",
        epilog="Codes de sortie : 0 aucun conflit sur un fichier surveille ; 1 au moins un ; "
               "2 mesure non concluante (jamais un vert sur une lecture ratee).",
    )
    parser.add_argument("--repo", default=DEFAULT_SLUG,
                        help="depot GitHub des PR ouvertes (defaut : %(default)s)")
    parser.add_argument("--checkout", type=Path, default=REPO_ROOT,
                        help="checkout local dont git lit les objets "
                             "(defaut : celui qui porte ce script)")
    parser.add_argument("--base", default=DEFAULT_BASE,
                        help="ref de la branche cible ; une ref origin/<branche> est lue sur "
                             "le serveur au debut du scan, sauf avec --no-fetch "
                             "(defaut : %(default)s)")
    parser.add_argument("--against", choices=("main", "declared"), default="main",
                        help="main : toutes les PR contre --base (defaut) ; declared : "
                             "chaque PR contre sa base declaree, comme GitHub")
    parser.add_argument("--watch", action="append", metavar="PATH",
                        help="remplace la liste des sept agregats de #30822 (repetable)")
    parser.add_argument("--pr", action="append", type=int, metavar="N",
                        help="borne le scan a ces PR (repetable)")
    parser.add_argument("--limit", type=int, default=DEFAULT_LIMIT,
                        help="plafond de PR lues ; un plafond atteint rend la mesure non "
                             "concluante (defaut : %(default)s)")
    parser.add_argument("--detect-renames", action="store_true",
                        help="laisse git suivre les renommages (son defaut) ; sans cette option, "
                             "un git anterieur a 2.50.0 rend la mesure non concluante")
    parser.add_argument("--server-state", action="store_true",
                        help="lit aussi le verdict de GitHub ; un serveur en conflit la ou "
                             "le scan local n'en trouve pas rend la PR illisible")
    parser.add_argument("--no-fetch", dest="fetch", action="store_false",
                        help="aucun acces reseau de git : base et têtes telles qu'en local")
    parser.add_argument("--json", action="store_true", help="rendre la mesure en JSON")
    parser.add_argument("--quiet", action="store_true", help="aucune progression sur stderr")
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    options = parse_args(argv)
    log: Callable[[str], None] = (
        (lambda _message: None) if options.quiet
        else (lambda message: print(message, file=sys.stderr, flush=True)))
    try:
        report = collect(
            run_subprocess, options.checkout, slug=options.repo, base_ref=options.base,
            watched=tuple(options.watch) if options.watch else WATCHED_AGGREGATES,
            against=options.against, detect_renames=options.detect_renames,
            server_state=options.server_state, pr_filter=tuple(options.pr or ()),
            limit=options.limit, fetch=options.fetch, log=log)
    except ScanError as exc:
        if options.json:
            print(json.dumps({"verdict": "UNREADABLE", "exit_code": EXIT_UNREADABLE,
                              "error": str(exc)}, ensure_ascii=False))
        else:
            print(f"VERDICT : UNREADABLE -- {exc}. Exit {EXIT_UNREADABLE}.")
        return EXIT_UNREADABLE
    if options.json:
        print(json.dumps(report.to_dict(), ensure_ascii=False, indent=2))
    else:
        print(render(report))
    return report.exit_code


if __name__ == "__main__":
    raise SystemExit(main())
