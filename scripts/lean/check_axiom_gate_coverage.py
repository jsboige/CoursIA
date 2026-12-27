#!/usr/bin/env python3
"""Couverture du gate d'axiomes (proof-integrity) par lake Lean — #17097.

Repond a la question de #17097 : parmi les dispatchers Lean fondus dans
``lean-ci-matrix.yml``, lesquels appelaient ``lean-axiom.yml`` ? Un lake qui
avait le gate et ne l'a plus est une **regression silencieuse de couverture** :
rien n'est rouge, le rollup est vert, et ``sorryAx`` -- transitif -- est
structurellement invisible a toute lecture textuelle. C'est la classe
« un vert qui ne mesure rien », pas un defaut de diff.

Trois mesures, dans cet ordre :

1. **Lakes couverts** -- les workflows qui APPELLENT le gate comme job
   (``uses: .../lean-axiom.yml@<ref>``). Le critere est l'**appel**, pas la
   mention : un workflow peut citer ``lean-axiom.yml`` dans son ``on.paths``
   au titre du *self-cover* (un changement du gate doit relancer la CI du
   lake) sans jamais l'appeler comme job. Un ``grep -l 'lean-axiom'`` seul
   confond les deux et **sur-declare** la couverture ; c'est pourquoi ce
   script apparie l'appel avec le ``project-path:`` qu'il passe -- et cette
   paire est **scopee au job**, pas au fichier. La distinction n'est pas
   theorique : ``lean-knot.yml`` passe un ``project-path:`` a ``lean-build.yml``
   (job ``ci``) **et** un a ``lean-axiom.yml`` (job ``proof-integrity``). Une
   lecture fichier-entier collecte les deux et credite le gate d'un lake qu'il
   n'a jamais vu ; elle ne mesurait juste que parce que les deux jobs
   declaraient le **meme** lake. Mesure du 2026-09-21 sur ``origin/main`` :
   **11 des 12** appelants sur-declaraient ainsi.
   ``--from-workflow`` de ``scripts/lean/check_target_coverage.py`` applique
   deja cette distinction cote cibles de modules ; ici elle porte sur les
   *lakes*.

2. **Lakes de la matrice** -- le manifeste ``scripts/lean/ci_lakes.json``.
   Ces lakes sont servis par ``lean-ci-matrix.yml`` : s'ils n'apparaissent pas
   en (1), ils n'ont pas le gate.

3. **Partition jamais-eu / perdu** -- pour chaque dispatcher
   ``.github/workflows/lean-*.yml`` supprime dans l'historique, on lit sa
   **derniere version existante** et on regarde si elle appelait le gate.
   « Perdu » est le seul cas qui soit une regression ; « jamais eu » est une
   question de politique a trancher lake par lake (#17097, critere 3).

Usage::

    # Couverture + partition sur origin/main
    python scripts/lean/check_axiom_gate_coverage.py

    # Machine
    python scripts/lean/check_axiom_gate_coverage.py --json

    # Cliquet : exit 1 seulement si un lake a PERDU le gate (regression)
    python scripts/lean/check_axiom_gate_coverage.py --check

Windows / Git Bash : ``git show <ref>:<chemin>`` est mange par la conversion de
chemins MSYS des que le chemin commence par un segment pointe
(``origin/main:.github/workflows/x.yml`` -> ``origin\\main;.github\\...``, et git
rend « ambiguous argument »). Le script force ``MSYS_NO_PATHCONV=1`` sur ses
appels git ; une invocation manuelle doit faire de meme.
"""

from __future__ import annotations

import argparse
import functools
import json
import os
import re
import subprocess
import sys
from pathlib import Path

# La lecture des blobs en un seul processus (`git cat-file --batch`) est un
# organe partage : l'inventaire des regles CI l'utilisait deja, l'organe Lean
# le consomme ici (les deux lectures coutaient 465 s et 249 s mesurees le
# 2026-12-17 -- la jambe `Scripts Tests (CPU)` se faisait tuer par le
# watchdog xdist apres 480 s de silence, #32583).
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))

from git_batch_blobs import git_blob_contents, git_tree_entries  # noqa: E402

#: Racine du depot : les lectures git y sont ancrees, pas au repertoire
#: courant d'appel.
_REPO_ROOT = Path(__file__).resolve().parents[2]

WORKFLOWS_DIR = ".github/workflows"
GATE_FILENAME = "lean-axiom.yml"
MANIFEST = "scripts/lean/ci_lakes.json"
COVERAGE_DOC = "docs/reference/lean-axiom-coverage.md"

# Un lake laisse SANS gate doit porter sa decision ecrite (critere 3 de #17097,
# tranche #22519) : la ligne de doc nomme le ``project-path`` et dit « sans
# gate ». Le critere reste textuel et volontairement pauvre -- il doit rester
# lisible par un humain dans le document qui l'explique.
_GATE_ABSENT_RE = re.compile(r"sans\s+gate", re.I)

# Reserve Hermes 🟠1 (review #23019) : une mention « sans gate » precedee, dans
# la meme cellule, d'une negation (« n'est plus sans gate », « n'a plus sans
# gate », « plus sans gate ») dit que le lake N'EST PLUS sans gate -- elle ne
# justifie rien. La fenetre de 20 caracteres borne la negation a la cellule qui
# porte la mention, pas a la ligne entiere.
_NEGATION_RE = re.compile(r"\b(n'est|n'a)\s+plus\b|\bplus\b", re.I)
_NEGATION_WINDOW = 20


def _bounded_path_re(path: str) -> re.Pattern:
    """Le ``project-path`` en position delimitee (backticks, cellule de table,
    espace) : une occurrence qui est le PREFIXE d'un chemin plus long sur la
    ligne (``lean_game_defs`` dans ``lean_game_defs_ext``) ne matche pas.
    Reserve Hermes 🟠1 (review #23019)."""
    return re.compile(r"(?<![\w./-])" + re.escape(path) + r"(?![\w.-])")

# Un APPEL du gate : un job dont le `uses:` resout vers lean-axiom.yml.
# Ancre en debut de ligne (indentation admise) et non `re.search` libre : un
# `uses:` cite dans un COMMENTAIRE (`#   uses: .../lean-axiom.yml@main`, forme
# que la docstring de lean-axiom.yml elle-meme emploie) n'est pas un appel. Une
# ligne commentee commence par `#` et ne matche donc pas.
_GATE_CALL_RE = re.compile(r"^\s*uses:\s*\S*" + re.escape(GATE_FILENAME), re.M)
_ACTION_USE_RE = re.compile(r"^\s*uses:\s*\./\.github/actions/lean-axiom\b", re.M)
_PROJECT_PATH_RE = re.compile(r"^\s*project-path:\s*(\S+)", re.M)
_JOBS_KEY_RE = re.compile(r"^jobs:\s*(?:#.*)?$")
_JOB_KEY_RE = re.compile(r"^([A-Za-z0-9_.-]+):")
#: Un sha git complet : la ligne de format `%H` du log des suppressions.
_SHA_RE = re.compile(r"^[0-9a-f]{40}$")


def _git(*args: str, cwd: Path | None = None) -> str:
    """Run git with MSYS path conversion disabled (see module docstring).

    `core.quotePath=false` est pose sur la commande elle-meme : les
    commandes qui emettent des chemins (`ls-tree --name-only`,
    `log --name-only`) doivent rendre le chemin brut, pas sa forme citee
    (octets non ASCII echappes entre guillemets). Sans ce reglage, un
    chemin non ASCII reviendrait cite et ne correspondrait plus a l'entree
    qu'on cherche -- meme famille que #28632/#28809.
    """
    env = {**os.environ, "MSYS_NO_PATHCONV": "1"}
    proc = subprocess.run(["git", "-c", "core.quotePath=false", *args],
                          capture_output=True, env=env,
                          cwd=str(cwd) if cwd is not None else None)
    return proc.stdout.decode("utf-8", "replace")


@functools.lru_cache(maxsize=None)
def path_exists_at(ref: str, path: str) -> bool:
    """Whether ``path`` is present in the tree of ``ref``.

    ``ls-tree`` renders empty for an absent path and exits 0, so the emptiness
    is the answer -- the exit code is not. Memoized per (ref, path): the tree of
    a ref cannot change within a run, so a cached answer cannot go stale.

    The tree is read ONCE per ref: one ``git ls-tree -r -t`` replaces one
    ``git ls-tree`` per probed path (the probe is asked for every deleted
    dispatcher, 37 of them, times a few candidate paths each).
    """
    return path in git_tree_entries(_REPO_ROOT, ref)


# The three readers below read the SAME ref (the workflow corpus, the manifest,
# the deletion history): each is memoized per ref so a test suite that probes
# several invariants pays the read once and not once per invariant. The
# measurement is a *read* of a ref that cannot change within a run, so a cached
# result cannot go stale. Callers must NOT mutate what these return -- the
# objects are shared.


def iter_jobs(workflow_text: str):
    """Yield ``(job_name, job_body)`` for every job of the ``jobs:`` mapping.

    Indentation-based rather than PyYAML-based: the same reader must serve
    *historical* revisions (``git show <sha>^:<path>``) exactly as it serves the
    working tree, and it must not add a dependency to a CI helper.
    """
    in_jobs = False
    job_indent: int | None = None
    name: str | None = None
    buf: list[str] = []
    for line in workflow_text.splitlines():
        if not in_jobs:
            if _JOBS_KEY_RE.match(line):
                in_jobs = True
            continue
        if line.strip() and not line.lstrip().startswith("#"):
            indent = len(line) - len(line.lstrip())
            if indent == 0:
                break  # a new top-level key closes the jobs mapping
            if job_indent is None:
                job_indent = indent
            if indent == job_indent:
                match = _JOB_KEY_RE.match(line.strip())
                if match:
                    if name is not None:
                        yield name, "\n".join(buf)
                    name, buf = match.group(1), []
                    continue
        if name is not None:
            buf.append(line)
    if name is not None:
        yield name, "\n".join(buf)


def gate_calls(workflow_text: str) -> list[tuple[str, list[str]]]:
    """``(job_name, project-paths)`` for every job that CALLS the gate.

    Single source of truth: ``calls_gate`` and ``gate_project_paths`` are both
    derived from this scan, so the call-vs-mention predicate and the pairing
    cannot drift apart.
    """
    out = []
    for job_name, body in iter_jobs(workflow_text):
        if _GATE_CALL_RE.search(body):
            out.append((job_name, _PROJECT_PATH_RE.findall(body)))
    return out


def calls_gate(workflow_text: str) -> bool:
    """True if the workflow CALLS lean-axiom.yml as a job (not a bare mention)."""
    return bool(gate_calls(workflow_text))


def gate_project_paths(workflow_text: str) -> list[str]:
    """The ``project-path:`` values passed by the job(s) that call the gate.

    Scoped to the calling **job**, never to the file. A file-wide scan credits
    the gate with a lake passed to a *different* reusable workflow: in
    ``lean-knot.yml`` the ``ci`` job hands ``project-path:`` to
    ``lean-build.yml``, and only ``proof-integrity`` hands one to
    ``lean-axiom.yml``. The file-wide form measured correctly on
    ``origin/main`` (2026-09-21) only by accident -- 11 of the 12 callers
    passed the same lake to both jobs, so the surplus was a duplicate rather
    than a wrong answer. The first lake whose build job and gate job diverge
    would have been credited to the gate silently.
    """
    return [p for _, paths in gate_calls(workflow_text) for p in paths]


@functools.lru_cache(maxsize=None)
def _workflow_bodies(ref: str) -> dict[str, str]:
    """Text of every ``.github/workflows/*.yml`` at ``ref`` (memoized per ref).

    Memoized *with the bodies in memory* so the two readers below (coverage and
    the file-wide counterfactual) pay the workflow reads once between them.

    The reads go through ONE ``git cat-file --batch``: the corpus grew from
    the ~40 workflows this docstring mentioned to **194**, and one ``git
    show`` per file cost **465 s** measured on 2026-12-17 (the CI leg
    ``Scripts Tests (CPU)`` was then killed by the xdist watchdog after 480 s
    of silence, #32583). A workflow absent at ``ref`` keeps an EMPTY body, as
    the per-file ``git show`` left it.
    """
    names = [p for p in _git("ls-tree", "-r", "--name-only", ref,
                             "--", f"{WORKFLOWS_DIR}/", cwd=_REPO_ROOT).split("\n")
             if p.endswith(".yml")]
    contents = git_blob_contents(_REPO_ROOT, [f"{ref}:{p}" for p in names])
    return {Path(p).name: (content or "") for p, content in zip(names, contents)}


@functools.lru_cache(maxsize=None)
def covered_lakes_by_job(ref: str) -> dict[str, dict[str, list[str]]]:
    """Map workflow filename -> ``{job: project-paths gated}``, at ``ref``.

    Only workflows that actually call the gate are returned, so the result is
    the *coverage* set, not the set of files that merely mention it. The job
    dimension is kept (rather than flattened immediately) because it is what
    makes the pairing auditable in the report.
    """
    out: dict[str, dict[str, list[str]]] = {}
    for name, body in _workflow_bodies(ref).items():
        if name.endswith(GATE_FILENAME):
            continue  # the gate itself is not a caller
        calls = gate_calls(body)
        if calls:
            out[name] = {job: paths for job, paths in calls}
    return out


def composite_axiom_coverage(bodies: dict[str, str],
                             opted_paths: set[str]) -> dict[str, dict[str, list[str]]]:
    """Credit the matrix leg B.3 (#17336): a job that runs the composite
    action ``./.github/actions/lean-axiom`` gates every manifest entry
    carrying the opt-in key ``axiom-target-modules``.

    On that leg the project-path is interpolated (``${{ matrix.project-path
    }}``), so the job text carries no literal -- the manifest is the ground
    truth of which lakes receive the pass; an entry WITHOUT the key never
    reaches the action (the step's ``if`` skips it, cf the action's opt-in).
    Deliberately kept OUT of ``gate_calls_by_job``: the job-scoping ratchets
    compare literal ``project-path:`` extractions and must keep reading the
    workflow-call form only.
    """
    if not opted_paths:
        return {}
    out: dict[str, dict[str, list[str]]] = {}
    for name, body in bodies.items():
        if name.endswith(GATE_FILENAME):
            continue
        for job_name, job_body in iter_jobs(body):
            if _ACTION_USE_RE.search(job_body):
                out.setdefault(name, {})[job_name] = sorted(opted_paths)
    return out


@functools.lru_cache(maxsize=None)
def filewide_project_paths(ref: str) -> dict[str, list[str]]:
    """Counterfactual: what a file-wide ``project-path:`` scan would credit.

    Kept in the report as a **measure of the defect** -- ``filewide_only_paths``
    is non-empty exactly when the file-wide form over-declares a lake. Without
    this number the fix would be unfalsifiable: a scoped scan that agrees with
    the file-wide one looks identical to a scoped scan that is never exercised.
    """
    bodies = _workflow_bodies(ref)
    return {name: _PROJECT_PATH_RE.findall(bodies[name])
            for name in covered_lakes_by_job(ref)}


@functools.lru_cache(maxsize=None)
def covered_lakes(ref: str) -> dict[str, list[str]]:
    """Map workflow filename -> lake project-paths it gates, at ``ref``."""
    return {wf: [p for paths in jobs.values() for p in paths]
            for wf, jobs in covered_lakes_by_job(ref).items()}


@functools.lru_cache(maxsize=None)
def matrix_lakes(ref: str) -> list[dict]:
    """The lakes served by ``lean-ci-matrix.yml`` (its manifest)."""
    raw = _git("show", f"{ref}:{MANIFEST}")
    try:
        data = json.loads(raw)
    except json.JSONDecodeError:
        return []
    lakes = data.get("lakes", []) if isinstance(data, dict) else data
    return [lk for lk in lakes if isinstance(lk, dict)]


@functools.lru_cache(maxsize=None)
def deleted_dispatchers(ref: str) -> list[dict]:
    """Every ``lean-*`` dispatcher deleted from the history of ``ref``.

    The scan is **restricted to commits reachable from ``ref``**. A deletion
    that happened on some other ref never removed the dispatcher from the
    audited history, and counting it reports a loss this ref never suffered:
    a rename commit shows up as the newest commit touching the path, its
    parent holds the pre-rename content, and the old project-path reads as
    ungated while the dispatcher is alive and gating at its new path.

    That is measured, not hypothetical (2026-10-31): ``lean-galois.yml`` was
    never deleted on ``main`` -- ``git log --diff-filter=D origin/main`` over
    it is empty -- yet ``--all`` found a deletion on a ref ``main`` does not
    carry and ``rev-list -n 1 --all`` returned the rename commit ``88edc37b4``
    instead, so the pre-rename path ``.../Lean/galois_lean`` was reported
    lost while the live job gates ``.../Lean/Galois/galois_lean``.

    For each deletion commit, ``<sha>^:<path>`` holds the last version that
    existed on the ref's history, so ``had_gate`` and ``gated_paths`` are read
    from there.

    The walk is done ONCE and the last versions are read in ONE batch: the
    legacy shape paid one history walk per deleted path plus one ``git show``
    per path (249 s measured on 2026-12-17 for 37 deletions).
    """
    listed = _git("log", ref, "--diff-filter=D", "--name-only", "--format=%H",
                  "--", f"{WORKFLOWS_DIR}/lean-*.yml", cwd=_REPO_ROOT)
    # ONE walk answers two questions: the deleted paths AND the commit that
    # deleted each of them. The log is newest-first, so the FIRST sha that
    # names a path is the newest deletion of that path -- what the per-path
    # `git log -n 1 --diff-filter=D` used to answer, one history walk per path.
    sha_of: dict[str, str] = {}
    sha = ""
    for raw in listed.split("\n"):
        line = raw.strip()
        if not line:
            continue
        if _SHA_RE.match(line):
            sha = line
            continue
        if sha and line.startswith(f"{WORKFLOWS_DIR}/lean-"):
            sha_of.setdefault(line, sha)
    paths = sorted(sha_of)
    # ONE batch reads the last version of each deleted dispatcher.
    contents = git_blob_contents(
        _REPO_ROOT, [f"{sha_of[path]}^:{path}" for path in paths])
    out = []
    for path, last in zip(paths, contents):
        if not last or not last.strip():
            continue  # the parent did not have it (add/delete in one commit)
        out.append({"dispatcher": Path(path).name,
                    "deleted_by": sha_of[path][:10],
                    "had_gate": calls_gate(last),
                    "gated_paths": gate_project_paths(last)})
    return out


def _is_under(path: str, parent: str) -> bool:
    """True when ``path`` lives strictly below the directory ``parent``.

    Pure string segmentation on ``/`` (a Windows separator is normalised
    first): the repository's project-paths are POSIX, and a prefix test on
    raw characters would credit ``.../LeanX/foo`` as living under ``.../Lean``.
    """
    p = path.replace("\\", "/").rstrip("/").split("/")
    q = parent.replace("\\", "/").rstrip("/").split("/")
    return len(p) > len(q) and p[:len(q)] == q


def rename_proven(ref: str, old_path: str, new_path: str) -> bool:
    """True when git's OWN rename detection proves ``old_path`` became ``new_path``.

    The shape of a path is not a proof of filiation: a lake that moves into a
    sub-directory keeps its former parent, but a lake whose PARENT directory
    is renamed (``Lean/GALOIS`` -> ``Lean/Galois``) lands under a parent the
    former path never names, and the filiation rule of ``_moved_successor``
    can no longer be checked on the string. What proves it there is git
    itself: the files of the lake MOVED from the old path to the new one.

    The proof is built from two git facts, both read at ``ref``:

    * the commit at which the old path disappeared from the tree
      (``git log --diff-filter=D``) ;
    * the rename entries of THAT commit (``git diff --name-status -M``) :
      a ``R`` whose source lies under the old path.

    A **chain** of renamings is followed, not a single hop: when the parent
    directory is renamed twice in a row (``Lean/GOL`` -> ``Lean/GameOfLife``
    -> ``Lean/JeuDeLaVie``, measured 2026-11-15), the first hop lands on an
    intermediate path that is not the successor, and the proof has to walk
    to the last hop to say anything (without it, the guard declares PERDU a
    lake whose coverage never moved -- the same false loss, one hop deeper).

    A lake that was copied (same content, new path, old path still there) or
    recreated differently is NOT a rename: the old path is still present at
    ``ref``, or no ``R`` entry links the two paths, and the answer is False.

    The memoisation is keyed on the **working directory** as well: the git
    commands read the repository of the current directory, so the same
    ``(ref, old, new)`` asked in two repositories are two questions
    (measured 2026-11-15 : a test on a throw-away repository inherited the
    answer computed for another one).
    """
    return _rename_proven_at(os.getcwd(), ref, old_path, new_path)


@functools.lru_cache(maxsize=None)
def _rename_proven_at(cwd: str, ref: str, old_path: str, new_path: str) -> bool:
    old = old_path.replace("\\", "/").rstrip("/")
    new = new_path.replace("\\", "/").rstrip("/")
    if not old or not new or old == new:
        return False
    current = old
    seen: set[str] = set()
    for _ in range(8):
        if current in seen:
            return False
        seen.add(current)
        # `--full-history` : sans lui, l'historique LIMITE AU CHEMIN est
        # simplifie par TREESAME, et le commit qui a supprime le chemin peut
        # disparaitre de la reponse selon la FORME du `ref`. Mesure
        # 2026-11-15 : au `ref` de la branche, le deuxieme saut
        # (`Lean/GameOfLife/conway_lean` -> `Lean/JeuDeLaVie/conway_lean`,
        # commit `cb4649d`) est trouve ; au `ref` de FUSION (la forme que la
        # CI checkout, `refs/pull/N/merge`), le meme chemin est TREESAME au
        # premier parent (il n'a jamais existe sur `main`), git ne suit donc
        # que ce parent, et le commit du renommage disparait de la reponse :
        # la filiation devenait INPROUVABLE et la garde declarait PERDU un
        # lake dont la couverture n'a pas bouge. `--full-history` desactive
        # cette simplification : le commit qui a retire le chemin est lu
        # quel que soit le `ref`.
        commit = _git("log", "-n", "1", "--diff-filter=D", "--format=%H",
                      "--full-history", ref, "--", current).strip()
        if not commit:
            return False
        out = _git("diff", "--name-status", "-M", f"{commit}^", commit)
        # Every `R` entry under the old path votes for a destination, and the
        # destination must hold a STRICT MAJORITY of the votes. Reading only
        # the first entry was wrong: git pairs files of identical content
        # arbitrarily, and a `lean-toolchain` shared by every lake can be
        # paired with ANOTHER lake's new file. Measured 2026-11-23 on the
        # CamelCase commit `08741c314b45` (#26381): of the 114 `R` entries
        # under `Lean/GOL/conway_lean`, 113 go to `Lean/JeuDeLaVie/conway_lean`
        # and 1 (`lean-toolchain`) to `Lean/Grothendieck/grothendieck_lean`;
        # git lists that one first (output sorted by destination), so the
        # guard followed it and declared PERDU a lake whose coverage never
        # moved -- red on `main` and on every PR. No strict majority (a tie,
        # or votes scattered) proves nothing: the answer stays False.
        votes: dict[str, int] = {}
        for line in out.splitlines():
            cols = line.split("\t")
            if len(cols) >= 3 and cols[0].startswith("R"):
                src = cols[1].replace("\\", "/")
                dst = cols[2].replace("\\", "/")
                if src == current or src.startswith(current + "/"):
                    suffix = src[len(current):]
                    dest = dst[: len(dst) - len(suffix)] if dst.endswith(suffix) else dst
                    votes[dest] = votes.get(dest, 0) + 1
        if not votes:
            return False
        moved_to, best = max(votes.items(), key=lambda kv: kv[1])
        if 2 * best <= sum(votes.values()):
            return False
        if moved_to == new or new.startswith(moved_to + "/"):
            return True
        current = moved_to
    return False


def _moved_successor(d: dict, gated_now: set[str], exists_at,
                     rename_proof=None) -> str | None:
    """The live gated path that took over ``d``'s lake, if the move is provable.

    Five evidences are required together, and each closes one way of being
    wrong:

    * **absence** -- none of the dispatcher's former project-paths may still
      exist in the tree at the measured ref. A path that survives is a lake
      that still lives there and is simply not gated any more: that is a real
      loss, and treating it as a move would hide it;
    * **filiation** -- the successor must live *under the former parent
      directory* (``.../Lean/galois_lean`` -> ``.../Lean/Galois/galois_lean``).
      A same-basename path in an unrelated subtree is a homonym, not a
      successor: crediting it would report a move nobody made and silence the
      real loss (#23908, review Hermes du 31/10) ;
    * **one lake** -- a dispatcher gating several lakes is not provable at
      all, even when every basename has a successor: a single ``moved_to``
      cannot witness that *each* of its lakes survived, so the whole
      dispatcher would be credited on one lake's evidence and the other's
      loss would be reported nowhere. It stays ``lost`` (fail-closed,
      #23908). The count is on the DISTINCT paths: the same lake passed by
      two gate jobs is ONE lake, not two ;
    * **a single successor** -- exactly one gated path today carries the same
      lake basename and exists in the tree. Two candidates make the move
      unprovable, and a candidate that does not exist credits a coverage
      nobody holds.

    When the former PARENT DIRECTORY was renamed, the successor is no longer
    under the former parent, and the filiation evidence above cannot be read
    on the string. The move is then credited on git's own rename detection
    (``rename_proof``), which proves the lake's files moved from the old path
    to the new one. Without that proof -- no probe, or a probe that says no --
    the dispatcher stays ``lost`` (fail-closed): the shape of a path is never
    taken for a proof.

    No probe, or a dispatcher that passed no project-path, yields ``None``:
    the caller keeps it "lost" (§ fail-closed).
    """
    old = d["gated_paths"]
    if not old or exists_at is None:
        return None
    if any(exists_at(p) for p in old):
        return None
    names = {Path(p).name for p in old}
    # "One lake" is counted on the DISTINCT paths, not on the number of
    # `project-path:` lines: a dispatcher whose two gate jobs pass the SAME
    # lake gates ONE lake (measured 2026-11-15 : `lean-conway.yml` lists
    # `.../Lean/GOL/conway_lean` twice -- that directory was renamed
    # `JeuDeLaVie` on 2026-11-22, #26056). Counting the lines made that
    # dispatcher unprovable -- and its coverage was reported lost.
    distinct_old = sorted(set(old))
    if len(distinct_old) != 1 or len(names) != 1:
        return None  # multi-lake dispatcher: no single successor can witness it
    old_path = distinct_old[0]
    parent = str(Path(old_path).parent)
    candidates = sorted(g for g in gated_now
                        if Path(g).name in names and g not in old and exists_at(g)
                        and _is_under(g, parent))
    if len(candidates) == 1:
        return candidates[0]
    if len(candidates) > 1:
        return None  # ambiguous: two successors, the move is unprovable
    if rename_proof is None:
        return None
    # Second shape: the lake's PARENT directory was renamed. The successor is
    # then outside the former parent, and only git's rename detection can
    # witness the filiation.
    alt = sorted(g for g in gated_now
                 if Path(g).name in names and g not in old and exists_at(g)
                 and not _is_under(g, parent))
    proven = [g for g in alt if rename_proof(old_path, g)]
    return proven[0] if len(proven) == 1 else None



def classify_deleted(deleted: list[dict], gated_now: set[str],
                     exists_at=None, rename_proof=None) -> dict:
    """Partition deleted dispatchers into lost / relocated / never.

    "Perdu" means lost COVERAGE, not lost FILE: a dispatcher that had the
    gate and whose every former project-path is gated by a live caller
    today moved its coverage rather than dropping it. Fail-closed on the
    unreadable cases: a dispatcher that called the gate without passing a
    project-path cannot prove its coverage moved, so it stays "lost".

    Two shapes of move are recognised. The first keeps the path: the same
    project-path is still gated. The second moves the lake itself -- a T2
    rename deletes the dispatcher and recreates it under a new directory --
    and needs ``exists_at`` to prove the old path is gone (see
    ``_moved_successor``). Without that probe the second shape stays "lost":
    an absent evidence is not a proof of absence.

    A THIRD shape appears when the lake's parent DIRECTORY is renamed
    (``Lean/GALOIS`` -> ``Lean/Galois``): the successor is then no longer
    under the former parent, and the filiation can no longer be read on the
    path string. It is credited on ``rename_proof`` -- git's own rename
    detection, which proves the lake's files moved from the old path to the
    new one. Without that proof the dispatcher stays "lost" (fail-closed).
    """
    lost, relocated, never = [], [], []
    for d in deleted:
        if not d["had_gate"]:
            never.append(d)
            continue
        if d["gated_paths"] and set(d["gated_paths"]) <= gated_now:
            relocated.append(d)
            continue
        successor = _moved_successor(d, gated_now, exists_at, rename_proof)
        if successor:
            relocated.append({**d, "moved_to": successor})
            continue
        lost.append(d)
    return {"lost": lost, "relocated": relocated, "never": never}


@functools.lru_cache(maxsize=None)
def coverage_doc(ref: str) -> str:
    """Texte de la doc de reference lue a ``ref`` (worktree en repli)."""
    text = _git("show", f"{ref}:{COVERAGE_DOC}")
    if text:
        return text
    local = Path(__file__).resolve().parents[2] / COVERAGE_DOC
    return local.read_text(encoding="utf-8") if local.is_file() else ""


def justified_ungated(ref: str, ungated: list[str]) -> set[str]:
    """Lakes sans gate qui portent neanmoins leur decision ecrite.

    Un lake sans gate d'axiomes n'est pas illicite, il doit seulement etre CONNU
    comme tel (#17097 critere 3, tranche #22519). « Connu » se lit dans la doc de
    reference : la ligne porte le ``project-path`` **et** la mention « sans
    gate ». Deux portes sont closes (reserve Hermes 🟠1, review #23019) : le
    chemin doit etre en position delimitee -- une occurrence prefixe d'un chemin
    plus long ne compte pas -- et la mention negative (« n'est plus sans gate »)
    ne justifie rien. Ce qui n'est pas justifie n'est pas un silence tolerable :
    c'est un lake dont personne n'a tranche, et c'est ce que
    ``--check --strict`` refuse.
    """
    text = coverage_doc(ref)
    justified = set()
    for p in ungated:
        path_re = _bounded_path_re(p)
        for line in text.splitlines():
            m = _GATE_ABSENT_RE.search(line)
            if not m:
                continue
            before = line[max(0, m.start() - _NEGATION_WINDOW):m.start()]
            if _NEGATION_RE.search(before):
                continue
            if path_re.search(line):
                justified.add(p)
                break
    return justified


def measure(ref: str) -> dict:
    """Full coverage report at ``ref``."""
    covered = covered_lakes(ref)
    by_job = covered_lakes_by_job(ref)
    lakes = matrix_lakes(ref)
    deleted = deleted_dispatchers(ref)

    composite = composite_axiom_coverage(
        _workflow_bodies(ref),
        {lk.get("project-path") for lk in lakes
         if lk.get("axiom-target-modules") and lk.get("project-path")})
    composite_paths = {p for jobs in composite.values()
                       for paths in jobs.values() for p in paths}

    gated_paths = sorted({p for paths in covered.values() for p in paths}
                         | composite_paths)
    manifest_paths = {lk.get("project-path") for lk in lakes}
    ungated = sorted(p for p in manifest_paths
                     if p and p not in set(gated_paths))
    parts = classify_deleted(deleted, set(gated_paths),
                             exists_at=lambda p: path_exists_at(ref, p),
                             rename_proof=lambda old, new: rename_proven(ref, old, new))
    lost, relocated = parts["lost"], parts["relocated"]
    never = parts["never"]
    justified = justified_ungated(ref, ungated)
    unjustified = sorted(set(ungated) - justified)

    # What the file-wide scan would have credited *beyond* the job-scoped one:
    # the measure of the defect the scoping closes. Empty is the good news, not
    # the norm -- 11 of the 12 callers over-declared on origin/main (2026-09-21).
    filewide_only = sorted(
        {p for paths in filewide_project_paths(ref).values() for p in paths}
        - set(gated_paths))

    return {
        "ref": ref,
        "gate_callers": {k: sorted(set(v)) for k, v in sorted(covered.items())},
        "gate_calls_by_job": {wf: {job: sorted(paths) for job, paths in jobs.items()}
                              for wf, jobs in sorted(by_job.items())},
        "composite_axiom_coverage": {wf: {job: sorted(paths) for job, paths in jobs.items()}
                                     for wf, jobs in sorted(composite.items())},
        "filewide_only_paths": filewide_only,
        "gated_lakes": gated_paths,
        "matrix_lakes": sorted(p for p in manifest_paths if p),
        "matrix_lakes_without_gate": ungated,
        "matrix_lakes_without_gate_justified": sorted(justified),
        "ungated_without_justification": unjustified,
        "deleted_dispatchers": len(deleted),
        "lost_gate": sorted(lost, key=lambda d: d["dispatcher"]),
        "gate_relocated": sorted(relocated, key=lambda d: d["dispatcher"]),
        "never_had_gate": sorted(never, key=lambda d: d["dispatcher"]),
        "not_an_acceptance_criterion": (
            "Cette couverture est une MESURE, pas un verdict de surete : un lake "
            "sans gate d'axiomes n'est pas illicite, il doit seulement etre CONNU "
            "comme tel (#17097 critere 3). La perte ne se declare que si aucun "
            "appel vivant ne reprend les project-paths de l'ancien dispatcher : "
            "deplacer le gate n'est pas le perdre."
        ),
    }


def _print_human(r: dict) -> None:
    print(f"=== Couverture du gate d'axiomes ({GATE_FILENAME}) sur {r['ref']}")
    print(f"\n1. Workflows qui APPELLENT le gate : {len(r['gate_callers'])}")
    for wf, jobs in r["gate_calls_by_job"].items():
        detail = " + ".join(f"{job}: {', '.join(paths)}" for job, paths in jobs.items())
        print(f"   {wf:42} -> {detail}")
    print(f"\n   lakes distincts couverts : {len(r['gated_lakes'])}")
    surplus = r["filewide_only_paths"]
    print(f"   (une lecture fichier-entier crediterait en plus : "
          f"{surplus if surplus else 'rien'})")

    print(f"\n2. Lakes du manifeste ({MANIFEST}) : {len(r['matrix_lakes'])}")
    sans = r["matrix_lakes_without_gate"]
    print(f"   dont SANS gate d'axiomes : {len(sans)}")
    for p in sans:
        print(f"   sans gate  {p}")
    unjustified = r["ungated_without_justification"]
    print(f"   dont sans justification ecrite : {len(unjustified)}"
          + ("  (decision ecrite dans la doc de reference)"
             if r["matrix_lakes_without_gate_justified"] else ""))
    for p in unjustified:
        print(f"      SANS DECISION  {p}")

    print(f"\n3. Dispatchers lean-* supprimes : {r['deleted_dispatchers']}")
    print(f"   AVAIENT le gate -> PERDU : {len(r['lost_gate'])}")
    for d in r["lost_gate"]:
        print(f"      PERDU  {d['dispatcher']:42} (supprime par {d['deleted_by']})")
    print(f"   gate DEPLACE (couverture reprise ailleurs) : {len(r['gate_relocated'])}")
    for d in r["gate_relocated"]:
        suffix = f"  -> {d['moved_to']}" if d.get("moved_to") else ""
        print(f"      deplace {d['dispatcher']:42} "
              f"(supprime par {d['deleted_by']}){suffix}")
    print(f"   n'avaient pas le gate   : {len(r['never_had_gate'])}")
    for d in r["never_had_gate"]:
        print(f"      jamais {d['dispatcher']:42} (supprime par {d['deleted_by']})")

    print(f"\nSYNTHESE : {len(r['gated_lakes'])} lakes couverts | "
          f"{len(r['matrix_lakes_without_gate'])} sans gate (jamais eu) | "
          f"{len(r['ungated_without_justification'])} sans decision ecrite | "
          f"{len(r['lost_gate'])} PERDUS")
    print(f"\nRAPPEL : {r['not_an_acceptance_criterion']}")


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Couverture du gate d'axiomes (proof-integrity) par lake Lean.")
    ap.add_argument("--ref", default="origin/main",
                    help="Ref git a mesurer (defaut : origin/main).")
    ap.add_argument("--json", action="store_true", help="Sortie machine.")
    ap.add_argument("--check", action="store_true",
                    help="Exit 1 si un lake a PERDU le gate (regression). "
                         "Un lake qui ne l'a jamais eu ne fait pas echouer : "
                         "c'est une decision de politique, pas une regression.")
    ap.add_argument("--strict", action="store_true",
                    help="Avec --check : exit 1 aussi quand un lake du manifeste "
                         "n'a pas le gate ET ne porte aucune decision ecrite dans "
                         f"{COVERAGE_DOC}. C'est le cliquet de la tranche #22519 : "
                         "un lake ajoute demain a la matrice doit etre cable ou "
                         "justifie, jamais laisse en silence.")
    args = ap.parse_args()

    r = measure(args.ref)
    if args.json:
        print(json.dumps(r, ensure_ascii=False, indent=1))
    else:
        _print_human(r)
    if args.check and r["lost_gate"]:
        return 1
    if args.check and args.strict and r["ungated_without_justification"]:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
