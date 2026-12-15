"""Ratchet gate: notebook kernel and float-format drift between base and PR.

Issue context (c.559, derived from PR #16043 investigation 2026-09-14):
A notebook can be re-executed under a different Python kernel or NumPy
version than its base reference, producing byte-different outputs even
when the underlying computation is mathematically equivalent. Three
classes observed:

  - Kernel change: ``metadata.kernelspec.name`` or
    ``metadata.language_info.version`` differs at major.minor level
    (Python 3.10.11 -> 3.13.3, 3.11 -> 3.13). Patch-only drift (3.13.3 ->
    3.13.15) is NOT flagged: the venv patch evolves under the canonical
    interpreter and never changes repr() semantics (#17371). Outputs may
    format ``repr(np.float64(0.9999999999999999))`` instead
    of ``[1.0, 1.0, ...]`` even when the cell computes the same values.
  - Float format drift: NumPy 1.x prints ``[1.0, 1.0, 1.0]``; NumPy 2.x
    prints ``[1.0, 0.9999999999999999, 1.0]``. The values are within
    1 ULP; since #19961 (bruit assume, cf ``_signatures_equivalent``)
    such numerically-equal-within-1-ULP signatures are NOT drift. Only a
    numeric difference beyond the tolerance -- or a signature that does
    not parse as numbers and differs textually -- is flagged.
  - Machine path leak: a fresh execution under a different temp dir
    injects new ``MACHINE_PATH`` strings (covered by
    check_output_failure_text.py, not this gate).
  - Declared non-reproducible measurement (#29907): some cells print
    values no correct re-execution can reproduce -- wall-clock timings
    (``perf_counter``) and unseeded stochastic estimates. Their float
    signature differs on every run by construction, so the ULP
    comparison can never pass and a healthy notebook reddens every PR
    that re-executes it (C.2 imposes the re-execution). The cell
    declares itself in its own source::

        # kernel-drift: machine -- temps d'horloge murale, non reproductible

    Recognised classes: ``machine`` (wall-clock) and ``stochastic``
    (unseeded estimate). For a declared cell the organ compares the
    *shape* of the signature only -- number of arrays, arity of each,
    real/complex pattern -- and never the values. The cell is reported
    in ``non_reproducible_cells`` on every run (a declaration is never a
    silent skip). A declared cell whose shape changes still blocks, and
    a marker naming an unknown class exempts nothing: it is reported in
    ``declaration_errors`` and the run FAILS, so the typo surfaces in the
    PR that wrote it rather than at the next re-execution (fail-closed).
  - Undeclared timing cells (#30675, option c): a cell whose source
    times (``time.time()``, ``perf_counter``, ``%timeit``,
    ``datetime.now()``) without carrying a ``# kernel-drift:`` marker
    is listed in the non-blocking ``timing_warnings`` advisory, with
    the notebook path, the cell id and code index, and the exact line
    to add. The cell still reddens (its signature drifts by
    construction); the advisory says why and gives the exact remedy.

This gate compares each changed notebook's kernel/version metadata
between base and HEAD, plus a sampled output signature for cells whose
output text looks float-array-shaped. A regression in either
(category A: kernel change with no documented acceptance, category B:
float-format drift with no explanation in the PR body) fails the run.

Usage:
    python check_kernel_drift.py <base-ref> [--json] [--explain]

    base-ref    base branch ref (CI: origin/<base branch>). Resolved
                internally to merge-base(base-ref, HEAD) so a branch
                behind its base is judged on its own diff only.

Exclusions: same as check_papermill_ratchet.py (notebooks in
.ipynb_checkpoints/, /archive/, /_output/, /research/).

Exit code: 0 if no regression, 1 if at least one changed notebook
shows kernel or float-format drift without a documented justification.

A base that cannot be READ is not a drift: the organ refetches the base
branch once and retries (#15553 partial-clone race), and if the base is
still unreadable it fails closed with an ``[infrastructure][fail-closed]``
marker and a JSON document carrying ``infrastructure_error`` -- so a
reader of the rollup never mistakes it for a measured regression.
"""

import argparse
import json
import math
import os
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

EXCLUDE_MARKERS = ("/.ipynb_checkpoints/", "/archive/", "/_output/",
                   "/research/")


class GitFailure(RuntimeError):
    """Echec d'une commande git — porte le stderr COMPLET.

    Le message lisible reste tronque (200 caracteres), mais la recherche du
    motif doit porter sur le stderr integral (#31333) : le message git
    ``fatal: path '<chemin>' exists on disk, but not in '<ref>'`` place le
    motif entre les offsets ``len(chemin) + 15`` et ``len(chemin) + 41`` —
    il n'est donc present dans les 200 premiers caracteres que si
    ``len(chemin) <= 159``, alors qu'un chemin de 160 caracteres est LEGAL
    (garde ``scripts/ci/check_path_length.py`` : limite 160). Au-dela, le
    verdict « absent » devenait un faux ``infrastructure_error``.
    """

    def __init__(self, message: str, stderr: str = ""):
        super().__init__(message)
        self.stderr = stderr


def git(*args, cwd=None):
    """Run a git command. Fail-closed: raise RuntimeError on OSError.

    Returns stdout string on success, raises on subprocess failure.
    Empty stdout is a valid result and is returned as ''.
    """
    try:
        out = subprocess.run(["git", "-c", "core.quotePath=false", *args], cwd=cwd, capture_output=True,
                             encoding="utf-8", errors="replace", check=False)
    except OSError as e:
        raise RuntimeError(f"git subprocess failed: {e}") from e
    if out.returncode != 0:
        stderr = out.stderr.strip() if out.stderr else ""
        raise GitFailure(
            f"git {args!r} failed (rc={out.returncode}): "
            f"{stderr[:200] if stderr else '<no stderr>'}",
            stderr,
        )
    return out.stdout


def git_fail_closed(*args, cwd=None):
    """Wrapper used in tests: same as git() but explicitly named for clarity."""
    return git(*args, cwd=cwd)


class BaseUnreadable(RuntimeError):
    """The base ref could not be read: an infrastructure failure, not a drift.

    Kept distinct from a drift verdict on purpose. #15553 (fast-lane organ)
    established that an organ failing to READ its input must not look, in the
    rollup, like an organ that MEASURED a defect -- the reader would chase a
    content regression that does not exist.
    """


def _refetch_base(base, cwd=None):
    """Refetch a remote-tracking base into the exact ref merge-base reads.

    Partial-clone race (#15553, measured here 2026-10-09): the checkout is
    ``fetch-depth: 0`` + ``filter: blob:none``, and ``main`` can advance while
    the job runs. The promisor then cannot resolve a commit that IS on the
    remote, and ``merge-base`` fails with ``Could not read <sha>`` on an
    otherwise readable base. An explicit refetch of the branch repairs the
    race before the organ concludes anything.

    It ALIGNS the base, it does not FREEZE it: the ref moves to the CURRENT
    remote head, so if ``main`` advances between the first read and the
    retry the target changes mid-run. Harmless for the verdict -- the
    comparison uses the SHA returned by ``merge-base``, not the ref -- but
    the race is real and the next organ copying this pattern should know
    (review #20161, minor).
    """
    prefix = "origin/"
    if not base.startswith(prefix) or base == prefix:
        return subprocess.CompletedProcess(
            args=[], returncode=2, stdout="",
            stderr=f"base ref non refetchable: {base!r}",
        )
    branch = base[len(prefix):]
    refspec = f"+refs/heads/{branch}:refs/remotes/origin/{branch}"
    return subprocess.run(
        ["git", "fetch", "--refetch", "--filter=blob:none", "origin", refspec],
        cwd=cwd, capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )


def resolve_base(base, cwd=None):
    try:
        out = git("merge-base", base, "HEAD", cwd=cwd)
    except RuntimeError as first:
        print("[kernel-drift][infrastructure] merge-base illisible contre "
              f"{base}; refetch cible de la branche de base", file=sys.stderr)
        fetched = _refetch_base(base, cwd=cwd)
        if fetched.returncode != 0:
            raise BaseUnreadable(
                "[kernel-drift][infrastructure][fail-closed] base illisible; "
                "aucun verdict de drift n'a ete calcule. "
                f"base={base}; erreur initiale={first}; "
                f"refetch={fetched.stderr.strip() or f'exit {fetched.returncode}'}"
            ) from first
        try:
            out = git("merge-base", base, "HEAD", cwd=cwd)
        except RuntimeError as second:
            raise BaseUnreadable(
                "[kernel-drift][infrastructure][fail-closed] base toujours "
                "illisible apres refetch; aucun verdict de drift n'a ete "
                f"calcule. base={base}; erreur initiale={first}; "
                f"nouvelle lecture={second}"
            ) from second
        print("[kernel-drift][infrastructure] base reparee; merge-base relu "
              "apres refetch cible", file=sys.stderr)
    return out.strip() if out.strip() else base


def _infrastructure_failure(what, exc):
    """Mark an unreadable git read as infrastructure, not a drift verdict.

    #20161 (review): the promisor race is a property of the PARTIAL CLONE,
    not of ``merge-base`` alone -- any object read can hit it, and the
    ``--filter=blob:none`` refetch brings commits, while ``diff`` reads
    trees and ``show`` reads blobs. Left unmarked, such a failure produced
    the very empty-artifact signature this organ exists to remove.
    """
    return BaseUnreadable(
        "[kernel-drift][infrastructure][fail-closed] lecture git illisible; "
        "aucun verdict de drift n'a ete calcule. "
        f"lecture={what}; erreur={exc}"
    )


def changed_notebooks(base, cwd=None):
    try:
        out = git("diff", "--name-only", "--diff-filter=ACMR",
                  base, "HEAD", "--", "*.ipynb", cwd=cwd)
    except RuntimeError as e:
        raise _infrastructure_failure(
            f"diff --name-only {base}..HEAD", e) from e
    paths = []
    for line in out.splitlines():
        posix = line.strip().replace("\\", "/")
        if posix and not any(m in f"/{posix}" for m in EXCLUDE_MARKERS):
            paths.append(posix)
    return sorted(paths)


def read_blob(commit_ref, nb_path, cwd=None):
    """Read a notebook JSON from a git blob (returns None if absent).

    Returns None ONLY when the blob doesn't exist (legitimately absent path).
    Raises RuntimeError if git itself fails (fail-closed per defect 4).
    """
    try:
        out = git("show", f"{commit_ref}:{nb_path}", cwd=cwd)
    except RuntimeError as e:
        # Le motif se cherche dans le stderr COMPLET (#31333) : la copie
        # tronquee a 200 caracteres masque le motif des que le chemin
        # depasse 159 caracteres, et un chemin absent devenait un faux
        # `infrastructure_error`.
        detail = getattr(e, "stderr", "") or str(e)
        if "exists on disk, but not in" in detail or "does not exist" in detail or "bad revision" in detail:
            return None
        raise _infrastructure_failure(f"show {commit_ref}:{nb_path}", e) from e
    if not out:
        return None
    try:
        return json.loads(out)
    except json.JSONDecodeError:
        return None


# Matches an array-shaped float repr in stdout output: "[1.0, 0.9999..., 1.0]"
# or "array([...])" — anything that looks like NumPy / Python printing a
# homogeneous float list. The regex is intentionally loose: we only need a
# canonical signature per cell to detect format drift, not a parser.
FLOAT_ARRAY_RE = re.compile(
    r"[\[\(]\s*"
    r"-?\d+\.\d+(?:[eE][+-]?\d+)?j?\s*"
    r"(?:,\s*-?\d+\.\d+(?:[eE][+-]?\d+)?j?\s*){1,}"
    r"[\]\)]"
)


def _flatten_text(value):
    """Normalize a text field (string OR list of strings) to a single string.

    Defect 5 (PR #16082 review): corpus real shows 1409/1430 cells have
    text/plain as a LIST of strings (Papermill artifact). Old code did
    `''.join(...)` which raised TypeError. We accept both shapes.
    """
    if isinstance(value, list):
        return "".join(str(s) for s in value)
    return str(value)


def float_signatures(nb):
    """For each code cell, return a tuple of float-array signatures.

    Two cells with identical signatures, modulo whitespace and rounding
    within 1 ULP, are considered equivalent for drift detection. We do
    not attempt numerical comparison (that is a different organ, see
    check_output_collapse.py and check_output_failure_text.py) — this
    gate only flags textual-shape changes that are characteristic of a
    NumPy 1.x vs 2.x repr change or a cmath exp precision drift.

    Defect 5 fix: text/plain can be a string OR a list of strings.
    """
    sigs = []
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        text_parts = []
        for out in cell.get("outputs", []):
            if "text" in out:
                text_parts.append(_flatten_text(out["text"]))
            elif "data" in out and "text/plain" in out["data"]:
                text_parts.append(_flatten_text(out["data"]["text/plain"]))
        joined = "".join(text_parts)
        sigs.append(tuple(FLOAT_ARRAY_RE.findall(joined)))
    return tuple(sigs)


def _parse_array_values(array_text):
    """Parse one matched array string into a tuple of numbers.

    Returns None when ANY token fails to parse (fail-closed: the caller
    then falls back to textual comparison, never to a false equivalence).
    Complex tokens (trailing ``j``) are parsed with ``complex()``.
    """
    inner = array_text.strip().lstrip("[(").rstrip("])")
    values = []
    for token in inner.split(","):
        token = token.strip()
        try:
            values.append(complex(token) if token.endswith("j") else float(token))
        except ValueError:
            return None
    return tuple(values)


def _within_ulp(a, b, max_ulp=1):
    """Vrai quand a et b sont egaux a ``max_ulp`` ULP pres (#19961).

    Reels : marche ``nextafter`` bornee a ``max_ulp`` pas (exactitude de la
    mesure, pas une approximation ``isclose``). Complexes : chaque partie
    dans la meme tolerance. NaN == NaN est accepte (deux executions du meme
    calcul non-branche produisent NaN toutes deux) ; infini exige l'egalite
    exacte et le meme signe.
    """
    if isinstance(a, complex) or isinstance(b, complex):
        try:
            ar, ai = (a.real, a.imag) if isinstance(a, complex) else (a, 0.0)
            br, bi = (b.real, b.imag) if isinstance(b, complex) else (b, 0.0)
        except AttributeError:
            return False
        return (_within_ulp(ar, br, max_ulp) and _within_ulp(ai, bi, max_ulp))
    if math.isnan(a) and math.isnan(b):
        return True
    if math.isnan(a) or math.isnan(b):
        return False
    if math.isinf(a) or math.isinf(b):
        return a == b
    if a == b:
        return True
    lo, hi = (a, b) if a < b else (b, a)
    # La marche nextafter couvre aussi les sous-normaux depuis 0.0 :
    # nextafter(0.0, inf) est le plus petit sous-normal, et chaque pas
    # suivant avance d'un sous-normal -- pas de cas special.
    current = lo
    for _ in range(max_ulp):
        current = math.nextafter(current, math.inf)
        if current >= hi:
            return True
    return current >= hi


def _signatures_equivalent(base_sig, head_sig, max_ulp=1):
    """Compare deux signatures float au sens de la decision #19961.

    Bruit assume : deux signatures dont les valeurs sont egales a 1 ULP pres
    ne sont PAS un drift -- c'est l'extension a la signature float de la
    doctrine #17371 (le drift de patch ne change pas la semantique, les
    re-execs cross-machines de la flotte produisent des byte-repr differents
    a 1 ULP pres, mesure #19961 : base 3.13.13 vs head 3.13.3 sur ICT-23).
    Un token qui ne parse pas retombe sur l'egalite TEXTUELLE de la paire
    (fail-closed) : on ne fabrique jamais une equivalence non mesuree.
    """
    if len(base_sig) != len(head_sig):
        return False
    for b_text, h_text in zip(base_sig, head_sig):
        if b_text == h_text:
            continue
        b_vals = _parse_array_values(b_text)
        h_vals = _parse_array_values(h_text)
        if b_vals is None or h_vals is None:
            return False
        if len(b_vals) != len(h_vals):
            return False
        if not all(_within_ulp(b, h, max_ulp) for b, h in zip(b_vals, h_vals)):
            return False
    return True


def _is_output_added(base_sig, head_sig):
    """Vrai quand une sortie APPARAIT dans une cellule vide a la base.

    #25413 (cas mesure, PR #22969, cellule 5bd816be) : la conversion
    exercice -> exemple guide ajoute des sorties reelles a une cellule qui
    n'en portait aucune a la base. Ce n'est PAS une derive de signature
    (aucune valeur existante ne change de repr) : c'est une addition de
    contenu. Le garde la classe en advisory ``output_added_cells``, jamais
    en ``signature_drift_cells`` -- et n'emette pas le guess NumPy qui la
    motivait a tort.
    """
    return (not base_sig) and bool(head_sig)


# --- Declared non-reproducible measurements (#29907) ---------------------
#
# Some cells print values no correct re-execution can reproduce: wall-clock
# timings and unseeded stochastic estimates. Their float signature differs on
# every run by construction, so ``_signatures_equivalent`` can never accept
# them and a healthy notebook reddens every PR that re-executes it (C.2
# imposes the re-execution as soon as one code cell changes). The cell
# declares itself in its own source, so the declaration travels in the same
# diff as the measurement and stays visible to review:
#
#     # kernel-drift: machine -- temps d'horloge murale, non reproductible
#
# Only the SHAPE of a declared cell's signature is compared (number of
# arrays, arity of each, real/complex pattern): that much is reproducible,
# and a genuine representation change still blocks. The declarations are
# reported on every run in ``non_reproducible_cells`` -- never a silent skip.
# An unknown class exempts nothing (fail-closed), is reported in
# ``declaration_errors``, and fails the run.

NON_REPRODUCIBLE_CLASSES = ("machine", "stochastic")

#: ``# kernel-drift: <class> [-- justification]`` anywhere in a code cell.
NON_REPRODUCIBLE_MARKER_RE = re.compile(
    r"^[ \t]*#[ \t]*kernel-drift[ \t]*:[ \t]*([A-Za-z][A-Za-z_-]*)([^\n]*)$",
    re.MULTILINE,
)


def _array_shape(array_text):
    """Shape of one matched float array: arity + real/complex pattern."""
    inner = array_text.strip().lstrip("[(").rstrip("])")
    tokens = [token.strip() for token in inner.split(",")]
    return (len(tokens), tuple(token.endswith("j") for token in tokens))


def signature_shape(sig):
    """Reproducible part of a cell signature: arrays, arity, kinds.

    The values of a declared non-reproducible cell change at every run; the
    count of printed arrays, the arity of each and the real/complex pattern
    do not. Comparing them keeps a representation change detectable while
    the measurement itself is free to vary.
    """
    return (len(sig), tuple(_array_shape(array) for array in sig))


def declared_non_reproducible_cells(nb):
    """Read ``# kernel-drift: <class>`` markers from a notebook's code cells.

    Returns ``(declarations, errors)``:
      * ``declarations``: code-cell id -> ``{"class", "justification"}``;
      * ``errors``: list of ``{"cell", "class", "reason"}`` for markers that
        exempt nothing -- unknown class, or a cell carrying no id (a
        declaration is addressed by id; without one it cannot apply).
    """
    declarations = {}
    errors = []
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        source = cell.get("source", "")
        if isinstance(source, list):
            source = "".join(source)
        cid = cell.get("id")
        for match in NON_REPRODUCIBLE_MARKER_RE.finditer(source):
            raw_class = match.group(1).strip().lower()
            tail = (match.group(2) or "").strip()
            justification = tail.lstrip("-—–").strip()
            if raw_class not in NON_REPRODUCIBLE_CLASSES:
                errors.append({
                    "cell": cid,
                    "class": raw_class,
                    "reason": ("classe inconnue (attendu: "
                               + " | ".join(NON_REPRODUCIBLE_CLASSES) + ")"),
                })
                continue
            if not cid:
                errors.append({
                    "cell": None,
                    "class": raw_class,
                    "reason": "cellule sans id : declaration non applicable",
                })
                continue
            declarations[cid] = {"class": raw_class,
                                 "justification": justification}
    return declarations, errors


# #30675 (option c, coordinator's arbitration 2026-12-05): the
# declaration stays the ONLY exemption, the form control and the
# fail-closed on unknown classes are untouched, and an undeclared
# timing cell keeps reddening the run. What the gate lacked was the
# CAUSE: the author discovered it case by case. The non-blocking
# warning below lists, per changed notebook, the cells whose source
# times without carrying a `# kernel-drift:` marker at all, with the
# notebook path, the cell id and code index, and the exact line to
# add. A cell that already carries a marker -- valid or not -- is out
# of scope here: the valid one exempts, the invalid one is already
# reported (and blocks) via ``declaration_errors``. The warning never
# touches the verdict.

TIMING_PATTERNS = (
    ("time.time()", re.compile(r"time\.time\(\)")),
    ("perf_counter", re.compile(r"perf_counter")),
    ("%timeit", re.compile(r"%timeit")),
    ("datetime.now()", re.compile(r"datetime\.now\(\)")),
)

#: The exact line to add: a valid marker of the wall-clock class.
TIMING_ADD_LINE = "# kernel-drift: machine"


def undeclared_timing_cells(nb):
    """Code cells whose source times without any ``# kernel-drift:`` marker.

    ``#30675`` (option c): non-blocking, advisory only. Returns a list of
    ``{"cell", "index", "add_line", "patterns"}`` entries in code-cell
    order (``index`` is the code ordinal, the same space
    ``float_signatures`` consumes). A cell carrying a marker -- of a known
    or of an unknown class -- is NOT listed: the known one exempts the
    cell, the unknown one already fails the run via
    ``declaration_errors``. The warning says why a cell will redden and
    the exact line that stops it; it never changes the verdict itself.
    """
    warnings = []
    code_idx = 0
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        source = cell.get("source", "")
        if isinstance(source, list):
            source = "".join(source)
        hits = [name for name, rx in TIMING_PATTERNS if rx.search(source)]
        if hits and not NON_REPRODUCIBLE_MARKER_RE.search(source):
            warnings.append({
                "cell": cell.get("id"),
                "index": code_idx,
                "add_line": TIMING_ADD_LINE,
                "patterns": hits,
            })
        code_idx += 1
    return warnings


def kernel_info(nb):
    meta = nb.get("metadata", {})
    return {
        "kernelspec_name": meta.get("kernelspec", {}).get("name", ""),
        "language_version": meta.get("language_info", {}).get("version", ""),
        "kernelspec_display": meta.get("kernelspec", {}).get("display_name", ""),
    }


def _version_prefix(version):
    """Truncate a language version to its major.minor components (#17371).

    Patch-level drift (3.13.3 -> 3.13.15) is systemic: the project venv
    evolves under the lane's canonical interpreter, so any fresh
    re-execution of a notebook whose base stamp is older drifts on the
    patch component alone (measured 2026-09-22 on #16858: base 3.13.3,
    venv 3.13.15, 10/10 cells, 0 error). A patch bump does not change
    repr() semantics; a kernel swap or a major/minor change does. Versions
    with fewer than two components ("", "3") are returned verbatim. A JSON
    ``"version": null`` (valid nbformat, which the ``.get("version", "")``
    default does not cover) is read as the empty version rather than
    crashing: the guard must emit a finding, never a traceback.
    """
    text = str(version or "")
    parts = text.split(".")
    return ".".join(parts[:2]) if len(parts) >= 2 else text


def diff_kernel(base_info, head_info):
    """Return a list of human-readable kernel-version drift strings.

    #17371: ``language_info.version`` is compared at major.minor level —
    patch-only drift is not a kernel regression. The full versions are
    still shown in the message for diagnosis.
    """
    diffs = []
    base_ver = _version_prefix(base_info["language_version"])
    head_ver = _version_prefix(head_info["language_version"])
    if base_ver != head_ver:
        diffs.append(
            f"language_info.version: {base_info['language_version']!r} -> "
            f"{head_info['language_version']!r} "
            f"(major.minor {base_ver} -> {head_ver})"
        )
    if base_info["kernelspec_name"] != head_info["kernelspec_name"]:
        diffs.append(
            f"kernelspec.name: {base_info['kernelspec_name']!r} -> "
            f"{head_info['kernelspec_name']!r}"
        )
    return diffs


# Transitions de version pre-acceptees (#17679, option 1, decision
# coordinateur 2026-09-26) : la derive va dans le sens du canon decide --
# ce n'est pas une regression, pas plus qu'une derive de patch (#17371).
# La DIRECTION porte l'acceptation : la transition inverse reste rouge.
# Portee mesuree au 2026-10-05 :
#   - C# ``.net-csharp`` : 141 notebooks a 13.0, 7 a 12.0 (#17679).
#   - Python ``python3`` (serie QC/Python) : 11 versions heterogenes
#     (3.8.10, 3.9.0, 3.10.0, 3.10.11, 3.10.19, 3.11.0, 3.11.9, 3.11.14,
#     3.11.15, 3.13.3, 3.13.7, 3.13.12, 3.13.14) ; 60 carnets ``python3`` + 2
#     ``conda-torch``.
#   - Python ``coursia-ml-training`` (serie 02-ML-Cours) : canon de serie
#     declare CPython 3.13 par le requirements.txt de la serie (en-tete,
#     #18331), mais les carnets committes historiques portent encore
#     ``language_info`` 3.11.x -- la re-execution canonique derive donc
#     3.11 -> 3.13 sous ce kernelspec (cas #22889, mesure 2026-10-27).
#     Ce kernelspec est partage par une trentaine de carnets hors
#     02-ML-Cours, qui n'ont pas de requirements.txt declarant 3.13 (reserve
#     de revue sur #22979, mesuree) : la transition n'est donc PAS globale.
#     Elle est nominative, dans ``CANONICAL_LANGUAGE_TRANSITIONS_SCOPED``,
#     et ne vaut que pour le carnet qui la motive. Sous ce kernelspec,
#     ``3.11 -> 3.13`` reste rouge globalement, comme l'inverse.
#   - Decision duale sur le canon (coord. 2026-10-05T03:43:46Z, DM
#     msg-20261005T034346-qyldsl) : **deux canons**, pas un seul --
#     (a) **canon des algorithmes deployes sur QC Cloud = Python 3.11**,
#         documente dans ``MyIA.AI.Notebooks/QuantConnect/requirements.txt`` ;
#     (b) **canon de l'execution locale des carnets = Python 3.13**, qui est
#         l'interpreteur de la flotte -- c'est lui qui ecrit
#         ``language_info.version`` a chaque rejeu.
#     Les deux roles sont separes par design ; la migration historique
#     ``3.10 -> 3.11`` reste couverte, et la convergence future
#     ``3.11 -> 3.13`` aussi, plus le saut direct ``3.10 -> 3.13``
#     (cas fondateur de #19181, PR #19163 : 3.10.11 -> 3.13.3).
#     Le saut ``3.12 -> 3.13`` est couvert : ICT-47 (PainAxisDistillation)
#     sur main est a ``language_info.version = 3.12.13`` (mesure directe
#     sur le carnet, 2026-10-05), mais son kernelspec est ``py310-gpu``
#     (distinct de ``python3``), donc le tuple ``("python3", "3.12", "3.13")``
#     ne s'applique pas a ce carnet -- la table exige le meme nom de
#     kernel entre base et tete. L'entree anticipe la convergence vers
#     le canon pour un futur carnet ``python3`` a 3.12.x ; aucun carnet
#     de cette forme n'est encore mesuré sur main. Le saut
#     ``3.11 -> 3.12`` reste implicite (3.12 = release courante de
#     plusieurs carnets), mais n'est pas ajoute en l'absence d'un carnet
#     de reference ``python3`` qui le pratique.
#     Les sauts ``3.8 -> 3.13`` et ``3.9 -> 3.13`` sont **exclus** : la
#     serie ICT (#5635, ICT-24) reste sur ``requires-python >=3.9,<3.10``
#     (contrainte ``pyphi==1.2.0``, mesure #19160), et le cliquet n'a
#     pas de scope par chemin/série -- ajouter ces transitions ferait
#     passer vert un carnet ICT rejoue par erreur sous 3.13 (reserve
#     Hermes PRR_kwDOH2Odns8AAAABQnPfEQ, 2026-10-05). Les 2 rescapes
#     ``3.8.10`` et ``3.9.0`` (1 carnet chacun, mesure body) sont
#     traites au cas par cas.
# La transition inverse (3.13 -> 3.12, 3.13 -> 3.11, 3.11 -> 3.10,
# 3.13 -> 3.10) reste rouge.
CANONICAL_LANGUAGE_TRANSITIONS = {
    (".net-csharp", "12.0", "13.0"):
        "C# 12.0 -> 13.0 : convergence vers le canon C# 13.0 (#17679)",
    ("python3", "3.10", "3.11"):
        "Python 3.10 -> 3.11 : convergence vers le canon QC/Python 3.11 (#19181)",
    ("python3", "3.11", "3.13"):
        "Python 3.11 -> 3.13 : convergence vers le canon d'execution 3.13 (#19181)",
    ("python3", "3.10", "3.13"):
        "Python 3.10 -> 3.13 : convergence directe vers le canon d'execution 3.13 (#19181, cas fondateur)",
    ("python3", "3.12", "3.13"):
        "Python 3.12 -> 3.13 : convergence vers le canon d'execution 3.13 (#19181, anticipation -- pas de carnet `python3` a 3.12 mesure)",
}

# #19181 (cas par cas, decision coordinateur du 11/10) : les transitions
# 3.8/3.9 -> 3.13 restent rouges GLOBALEMENT pour proteger la serie ICT
# (epinglee <3.10 via pyphi). Seul le carnet nomme ci-dessous a un
# traitement nominatif : sa re-execution selective sous 3.13 du
# sous-ensemble local (les cellules REF QC Cloud ne sont pas executables
# localement) est la convergence attendue, pas une derive. Une entree
# scoped ne vaut QUE pour son chemin -- QC-Py-03, 100% cellules REF,
# n'en porte pas : sa metadonnee fossile ne peut bouger que par
# hand-edit, ce que personne ne doit faire.
CANONICAL_LANGUAGE_TRANSITIONS_SCOPED = {
    ("MyIA.AI.Notebooks/QuantConnect/Python/"
     "QC-Py-16-Alternative-Data-Python.ipynb",
     "python3", "3.8", "3.13"):
        "Python 3.8 -> 3.13 : re-execution selective du sous-ensemble local "
        "de QC-Py-16 (#19181, cas par cas)",
    # SL-14 : son 3.9 etait un artefact de PACKAGING, pas une contrainte
    # fonctionnelle. `pip install aifeynman` (sdist fige en 2021) est
    # impossible sous 3.13 : son `setup.py` importe `numpy.distutils`,
    # retire de NumPy 2, et NumPy 1.26 n'a pas de roue cp313 -- le carnet
    # etait donc epingle au conteneur fondateur 3.9 par cette seule
    # raison. La reconstruction des 7 extensions Fortran par le f2py de
    # NumPy 2 (#23443) demontre que l'echantillon s'execute sous 3.13 :
    # la contrainte tombe. L'entree reste NOMINATIVE (chemin exact) -- la
    # direction 3.9 -> 3.13 demeure rouge partout ailleurs, ce que la
    # reserve de revue sur la serie ICT (pyphi==1.2.0, requires-python
    # >=3.9,<3.10) exige.
    ("MyIA.AI.Notebooks/SymbolicAI/SymbolicLearning/"
     "SL-14-AIFeynman-Discover-Equations-Python.ipynb",
     "python3", "3.9", "3.13"):
        "Python 3.9 -> 3.13 : convergence vers le canon d'execution 3.13 ; "
        "le 3.9 du carnet etait impose par le packaging de `aifeynman` "
        "(numpy.distutils), leve par la reconstruction des extensions "
        "Fortran sous 3.13 dans la meme PR (#23443)",
    # 2.8c est le premier carnet dont la re-execution sous 3.13 est la
    # convergence attendue vers le canon de SA serie. Le kernelspec
    # ``coursia-ml-training`` est partage par 50 carnets hors 02-ML-Cours
    # qui ne declarent pas 3.13 (54 au total ; mesure par lecture des
    # metadonnees, commande et instantane consignes dans #23187) : une
    # entree globale
    # les aurait tous rendus verts sur cette direction (reserve de revue sur
    # #22979). D'ou la portee par PREFIXE de repertoire ci-dessous, qui
    # couvre la serie entiere sans elargir au kernelspec (#23187).
    ("MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/"
     "2.8c-Borne-Temoin-Concentration.ipynb",
     "coursia-ml-training", "3.11", "3.13"):
        "Python 3.11 -> 3.13 sous `coursia-ml-training` : convergence vers le "
        "canon de la serie 02-ML-Cours, declare par son requirements.txt "
        "en-tete (CPython 3.13, #18331/#18247) ; cas fondateur #22889 "
        "(2.8c, base 3.11.15 -> tete 3.13.14, memes kernelspec base/tete)",
    # Portee SERIE (#23187) : quatre carnets de 02-ML-Cours tournent sous ce
    # kernelspec, releves le 2026-10-29 sur ``main`` -- 2.8c et 2.14b a
    # ``language_info.version`` = 3.11.15, 2.9d et 2.9g a 3.10.19. Le canon
    # de la serie est 3.13 pour les quatre (requirements.txt de la serie),
    # d'ou DEUX directions : ``3.11 -> 3.13`` (2.14b, et 2.8c par son
    # entree nominative) et ``3.10 -> 3.13`` (2.9d, 2.9g). Une seule
    # direction aurait laisse la moitie de la serie rouge apres
    # re-execution, en annoncant la couvrir (reserve de revue NanoClaw du
    # 2026-10-29). Le prefixe -- un premier element termine par ``/`` --
    # limite la tolerance a ce repertoire : les carnets hors serie qui
    # partagent le kernelspec gardent la direction rouge, ce que la
    # reserve #22979 exigeait (50 carnets hors
    # 02-ML-Cours partagent ce kernelspec, contre 4 dans la serie --
    # 54 au total ; mesure par lecture des METADONNEES de chaque carnet,
    # commande et instantane consignes dans #23187). Un comptage par
    # sous-chaine dans le fichier rend 67 : il additionne aussi les
    # carnets dont le kernelspec est un autre mais dont une cellule cite
    # le nom -- la population qui compte pour ce garde est celle des
    # METADONNEES.
    ("MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/",
     "coursia-ml-training", "3.11", "3.13"):
        "Python 3.11 -> 3.13 sous `coursia-ml-training` pour tout carnet de "
        "la serie 02-ML-Cours : convergence vers le canon 3.13 declare par "
        "le requirements.txt de la serie (#23187, suite de #22889)",
    # ML-06 est le seul carnet Python de la serie ML.Net sous kernel NOMME :
    # hors du census #23379 (kernel python3 uniquement), sa convergence exige
    # sa propre entree scopee. Le kernelspec ``coursia-ml-training`` reste
    # partage par une trentaine de carnets hors serie qui ne declarent pas
    # 3.13 : l'entree reste nominative (reserve de revue #22979).
    ("MyIA.AI.Notebooks/ML/ML.Net/ML-06-ONNX-Python.ipynb",
     "coursia-ml-training", "3.12", "3.13"):
        "Python 3.12 -> 3.13 sous `coursia-ml-training` : convergence vers le "
        "canon de la serie ML.Net, dont les quatre carnets kernel python3 "
        "sont converges par #23379 (ML-04b #23382, ML-09 #23388, ML-07 "
        "#23389, ML-05 #23424) ; ML-06 est le dernier hors canon, tous "
        "kernels confondus (#23426)",
    # 04_PCFG_CYK est le seul carnet de la serie NLP sous kernel NOMME :
    # hors du census #23384 (kernel python3 uniquement), sa convergence
    # exige sa propre entree scopee, comme ML-06 pour ML.Net. Le canon de
    # la serie NLP est 3.13 (03 et 05-11 sous kernel python3 a 3.13.x,
    # mesure main 2026-11-03) ; seuls 01-02 (3.11.x) et 04 (3.12.13)
    # restent sous ``coursia-ml-training``. Le kernelspec reste partage
    # par une trentaine de carnets hors serie qui ne declarent pas 3.13 :
    # l'entree reste nominative (reserve de revue #22979).
    ("MyIA.AI.Notebooks/NLP/04_PCFG_CYK_Parsing.ipynb",
     "coursia-ml-training", "3.12", "3.13"):
        "Python 3.12 -> 3.13 sous `coursia-ml-training` : convergence vers le "
        "canon de la serie NLP, dont les carnets 03 et 05-11 tournent deja "
        "sous kernel python3 a 3.13.x ; re-execution sous le venv canon "
        "python3 3.13.16 (#23384)",
    # 2.9d est le premier des deux derniers carnets de la serie restes a
    # 3.10.19. Sa convergence est la voie 1 de #23292 (re-execution sous le
    # venv canon `coursia-ml-training`, mesure a 3.13.15) : elle evite une
    # seconde tolerance pour le repertoire, mais la direction `3.10 -> 3.13`
    # n'existait dans AUCUNE des deux tables pour ce kernelspec -- mesure
    # firsthand : `accepted_canonical_transition` rend False avec et sans
    # chemin avant cette entree. Le scope reste nominatif (un carnet par
    # entree) pour la meme raison que 2.8c : le kernelspec est partage par
    # une trentaine de carnets hors serie (reserve de revue #22979).
    ("MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/"
     "2.9d-Features-Circulaires-Helice-Nombres.ipynb",
     "coursia-ml-training", "3.10", "3.13"):
        "Python 3.10 -> 3.13 sous `coursia-ml-training` : convergence vers le "
        "canon de la serie 02-ML-Cours par re-execution (#23292, voie 1) ; "
        "venv du kernelspec mesure a 3.13.15, sorties re-executees",
    # 2.9g est le DERNIER carnet de la serie reste a 3.10.19, et sa ligne
    # suit la meme regle que celle de 2.9d : une entree accorde la permission
    # de bouger la version d'un carnet, elle s'ajoute donc AVEC ses sorties
    # re-executees, dans le meme diff. L'accorder avant la mesure laisserait
    # passer un hand-edit sous couvert de convergence -- c'est le test
    # ``test_canonical_transition_scoped_29g_still_refused`` qui gardait cette
    # porte, il tombe avec sa tranche (voie 1 de #23292).
    ("MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/"
     "2.9g-Geometrie-de-la-Verite.ipynb",
     "coursia-ml-training", "3.10", "3.13"):
        "Python 3.10 -> 3.13 sous `coursia-ml-training` : convergence vers le "
        "canon de la serie 02-ML-Cours par re-execution (#23292, voie 1) ; "
        "sorties re-executees sous un kernelspec du meme nom mesure a "
        "3.13.14 (le venv canon de flotte est a 3.13.15)",
    # NLP-01 et NLP-02 sont, avec NLP-04 (3.12.13, converge par la PR
    # ouverte #24457), les derniers carnets de la serie NLP sous kernel
    # NOMME hors canon -- hors du census #23384 (kernel python3
    # uniquement), leur convergence exige une entree scopee nominative,
    # comme ML-06 pour ML.Net. Le canon de la serie NLP est 3.13 (03 et
    # 05-11 sous kernel python3 a 3.13.x, mesure main 2026-11-03) ; 01
    # et 02 portent 3.11.15/3.11.16. Le kernelspec reste partage par
    # une trentaine de carnets hors serie qui ne declarent pas 3.13 :
    # l'entree reste nominative (reserve de revue #22979).
    ("MyIA.AI.Notebooks/NLP/01_TAL_Du_Mot_Aux_Dependances.ipynb",
     "coursia-ml-training", "3.11", "3.13"):
        "Python 3.11 -> 3.13 sous `coursia-ml-training` : convergence vers le "
        "canon de la serie NLP, dont les carnets 03 et 05-11 tournent deja "
        "sous kernel python3 a 3.13.x ; re-execution sous le venv canon "
        "python3 3.13.16 (#23384)",
    ("MyIA.AI.Notebooks/NLP/02_NGrammes_Modeles_De_Langue.ipynb",
     "coursia-ml-training", "3.11", "3.13"):
        "Python 3.11 -> 3.13 sous `coursia-ml-training` : convergence vers le "
        "canon de la serie NLP, dont les carnets 03 et 05-11 tournent deja "
        "sous kernel python3 a 3.13.x ; re-execution sous le venv canon "
        "python3 3.13.16 (#23384)",
    # RAG-04 converge vers le canon d'execution 3.13 sous son kernelspec
    # nomme, comme NLP-01/02 et ML-06 : hors du census #23384 (kernel
    # python3 uniquement), sa convergence exige une entree scopee
    # nominative. La dependance qui motivait le kernel dedie -- ``transformers``
    # pour la comparaison du tokenizer from-scratch -- est desormais
    # disponible dans le venv nomme (5.22.1), la contrainte tombe. Le
    # kernelspec reste partage par une trentaine de carnets hors serie qui
    # ne declarent pas 3.13 : l'entree reste nominative (reserve de revue
    # #22979).
    ("MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/"
     "RAG-04-Tokenisation-From-Scratch-Python.ipynb",
     "coursia-ml-training", "3.11", "3.13"):
        "Python 3.11 -> 3.13 sous `coursia-ml-training` : convergence vers le "
        "canon d'execution 3.13 de la serie RAG ; la dependance qui motivait "
        "le kernel dedie (transformers, 5.22.1) est disponible dans le venv "
        "nomme mesure a 3.13.15 ; sorties re-executees sous ce kernel "
        "(#19451, tranche RAG-04)",
    # Portee SERIE GameTheory (#23384). Le canon de la serie est 3.13 : sur
    # les 142 carnets de MyIA.AI.Notebooks/GameTheory/ mesures le 2026-11-05,
    # 92 tournent deja sous kernel ``python3`` en 3.13.x (36 en 3.13.14,
    # 26 en 3.13.3, 12 en 3.13.15, 9 en 3.13.7, 8 en 3.13.16, 1 en 3.13.13).
    # Sous le kernelspec PARTAGE ``coursia-ml-training``, la serie n'a que
    # 4 carnets, dont 3 deja en 3.13.x (13e 3.13.14, 19b converge par #24836,
    # plus 13b et 15c rejoues par cette PR) : la convergence ne fait aucune
    # exception dans la serie.
    # Les DEUX directions sont declarees parce que les deux sont mesurees
    # sur main : 13b part de 3.12.15 et 15c de 3.11.16. N'en declarer qu'une
    # laisserait l'autre rouge en annoncant la serie convergee (meme reserve
    # que #23187 sur 02-ML-Cours).
    # Le prefixe garde la tolerance DANS la serie : les carnets hors
    # GameTheory qui partagent ``coursia-ml-training`` restent rouges sur ces
    # directions (reserve #22979, ~30 carnets hors serie ne declarent pas
    # 3.13), et les autres kernels de la serie -- ``gametheory-wsl``
    # (1 carnet en 3.11.9), ``python3-wsl`` (1 en 3.12.3) -- ne sont pas
    # couverts par ces cles, la cle exigeant le nom de kernel : leur
    # direction reste rouge, ce qui est le comportement voulu.
    ("MyIA.AI.Notebooks/GameTheory/",
     "coursia-ml-training", "3.11", "3.13"):
        "Python 3.11 -> 3.13 sous `coursia-ml-training` pour tout carnet de la "
        "serie GameTheory : convergence vers le canon 3.13 de la serie (92 des "
        "142 carnets y sont deja sous kernel python3 ; 3 des 4 carnets sous ce "
        "kernelspec y sont aussi) ; re-execution complete a source inchangee "
        "sous le venv canon 3.13.15 (#23384)",
    ("MyIA.AI.Notebooks/GameTheory/",
     "coursia-ml-training", "3.12", "3.13"):
        "Python 3.12 -> 3.13 sous `coursia-ml-training` pour tout carnet de la "
        "serie GameTheory : convergence vers le canon 3.13 de la serie ; "
        "re-execution complete a source inchangee sous le venv canon 3.13.15 "
        "(13b, base 3.12.15, #23384)",
    # Version de runtime ABSENTE -> 13.0, cote .NET, porte SERIE GameTheory
    # (#23384, c0345). Mesure au 2026-12-13 sur `origin/main` : la serie
    # porte 97 carnets `.net-csharp`, dont 93 en 13.0 et 4 SANS version
    # enregistree (02c, 13b, 13f, 16h). La base ne declarait donc RIEN --
    # la derive mesuree va de "version absente" a 13.0, ce qui n'est ni une
    # transition de version ni un noyau change : c'est la convergence meme
    # (la tete declare le canon de la serie).
    # La portee est la SERIE, pas le depot : 32 carnets `.net-csharp` du
    # depot entier n'enregistrent pas de version, dont 29 hors GameTheory --
    # leur re-execution sort de ce perimetre et reste donc rouge tant
    # qu'elle n'est pas livree. La cle exige le nom de kernel : les autres
    # kernels de la serie (python3, coursia-ml-training, gametheory-wsl)
    # ne sont pas couverts par cette direction.
    ("MyIA.AI.Notebooks/GameTheory/",
     ".net-csharp", "", "13.0"):
        "C# version de runtime absente -> 13.0 pour tout carnet de la serie "
        "GameTheory : la base n'enregistrait aucune version, la re-execution "
        "enregistre le canon .NET 13.0 de la serie (93 des 97 carnets "
        "`.net-csharp` de la serie y sont deja) ; sources et sorties "
        "inchangees a la re-execution (#23384)",
}


def accepted_canonical_transition(base_info, head_info, nb_path=None):
    """Vrai quand la derive de version EST une transition canon (#17679).

    Exige le meme ``kernelspec.name`` (un changement de kernel reste rouge
    par construction) et la direction exacte de la table : ``12.0 ->
    13.0`` est accepte, ``13.0 -> 12.0`` ne l'est pas.

    ``nb_path`` active en plus les transitions scopées (#19181) : une
    entree nominative ne vaut que pour son chemin. Deux portees coexistent,
    distinguees par la forme du premier element de la cle : un chemin de
    carnet (valeur exacte) et un **prefixe de repertoire** termine par ``/``
    (toute la serie, #23187).
    """
    if base_info["kernelspec_name"] != head_info["kernelspec_name"]:
        return False
    key = (base_info["kernelspec_name"],
           _version_prefix(base_info["language_version"]),
           _version_prefix(head_info["language_version"]))
    if nb_path is not None:
        # Les carnets sont adresses par git (slashes) : normaliser une
        # eventuelle forme Windows pour que l'entree exacte et le prefixe
        # comparent la meme chose.
        norm = str(nb_path).replace("\\", "/")
        if (norm,) + key in CANONICAL_LANGUAGE_TRANSITIONS_SCOPED:
            return True
        for entry in CANONICAL_LANGUAGE_TRANSITIONS_SCOPED:
            scope = entry[0]
            if (scope.endswith("/") and entry[1:] == key
                    and norm.startswith(scope)):
                return True
    return key in CANONICAL_LANGUAGE_TRANSITIONS


def body_has_derive_exemption(body):
    """Defect 1: PR body contains '## Diagnostic dérive' section.

    Per acceptance of issue #15650 (point 4): cellules non touchées
    reproduisent leurs sorties - ou l'écart résiduel est expliqué par
    une section '## Diagnostic dérive' (C.4).

    Fix v2 (post-NanoClaw review #16466): regex is now case-insensitive and
    tolerates the unaccented 'derive' (covers authors who type the header
    without the accent, a common shortcut when reviewing on a non-French
    keyboard layout).

    Fix v3 (suffix form, cas vecu #17220): also tolerate a trailing
    parenthetical qualifier, e.g. '## Diagnostic derive (C.4)' -- the exact
    form used in the PR body of #17220, whose exemption silently failed to
    fire because
    the strict end-of-line anchor rejected the '(C.4)' suffix (measured
    firsthand 2026-09-21: kernel_diffs downgraded nowhere, guard red on a
    3.13.7 -> 3.13.15 patch drift that the C.4 section was documenting).
    """
    if not body:
        return False
    # Case-insensitive header, optional whitespace, optional accent on 'e',
    # optional trailing parenthetical qualifier such as '(C.4)'.
    pattern = re.compile(
        r"^##\s*Diagnostic\s*d[ée]rive(?:\s*\([^)]*\))?\s*$",
        re.MULTILINE | re.IGNORECASE,
    )
    return bool(pattern.search(body))


def _code_index_by_id(nb):
    """Build a mapping cell_id -> ordinal index for code cells only.

    PR #16466 review (NanoClaw, exact-head 637a64ca): the previous
    ``_cell_index_by_id`` walked ALL cells (markdown + code), but
    ``float_signatures`` only emits one tuple per code cell. Mixing
    those two spaces produced two pathologies at once:

      * Markdown cells appeared as drift entries because their ordinal
        in ``_cell_index_by_id`` resolved to a code cell's signature in
        ``float_signatures`` (false positive on markdown).
      * Code cells with shifted ordinals (after a markdown insertion)
        compared their base/head signatures against the wrong code cell
        (true code drift missed, markdown phantom listed instead).

    Fix: walk code cells only, build the id->code-index map in the same
    order as ``float_signatures`` consumes them. New markdown cells
    (markdown present in head but absent in base) are simply absent from
    ``base_ids`` and never enter the diff set; only new code cells
    (``head_ids - base_ids``) are reported as added cells.

    Defect 2 (PR #16082 review) original ordinal-vs-id alignment is
    preserved: when at least one notebook has any id, alignment is by
    id within the code-cell space; when neither notebook carries ids,
    we fall back to ordinal (``_diff_signatures_ordinal``).
    """
    result = {}
    code_idx = 0
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        cid = cell.get("id") or None
        if cid:
            result[cid] = code_idx
        code_idx += 1
    return result


def _code_source_by_id(nb):
    """Map code-cell id -> its source text, whitespace-stripped.

    The source is the stable identity of a cell across base and head: a
    re-serialisation regenerates the nbformat ids and touches nothing else,
    so an id-only comparison cannot tell "this cell was replaced" from
    "this cell is new".
    """
    out = {}
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        cid = cell.get("id")
        if not cid:
            continue
        src = cell.get("source", "")
        if isinstance(src, list):
            src = "".join(src)
        out[cid] = src.strip()
    return out


def _diff_signatures_raw(base_sig, head_sig, base_nb=None, head_nb=None):
    """Return a list of cell identifiers whose float signature changed.

    Defect 2 fix: aligns by code-cell id when notebooks are provided
    (stable under insertions of either markdown or new code cells);
    falls back to ordinal otherwise (legacy). Returns a list of ids
    (str) when aligned by id, or ints (legacy).

    PR #16466 review (NanoClaw, exact-head 637a64ca): the id->index map
    is built from CODE cells only (``_code_index_by_id``), so the
    ordinals match ``float_signatures``' own code-only ordinals.
    Markdown cells are invisible to this map: they neither drift
    themselves nor shift code cells' indices.

    #17232: added code cells are no longer reported unconditionally --
    only those carrying a non-empty float signature are.
    #23364: and, among those, only when a base-only cell carries the same
    source, i.e. when the cell was re-identified rather than added. A
    genuinely added cell has no base signature to drift from (see the loop
    in the id-aligned branch below).
    """
    # If we have notebooks with cell ids, align by id
    if base_nb is not None and head_nb is not None:
        base_ids = _code_index_by_id(base_nb)
        head_ids = _code_index_by_id(head_nb)
        # Only consider cells present in BOTH (intersection), plus
        # report new code cells (in head but not base) as drifts.
        common = set(base_ids.keys()) & set(head_ids.keys())
        if not common:
            # No common ids (either both legacy/no-id notebooks, or only
            # one side has ids and the other has none) -> fall back to
            # ordinal (legacy code cells). Fix c.681: cover the case
            # where base_ids and head_ids are both empty (notebooks
            # without any cell ids) -- jsboige CONCERNS d008d8b8fa.
            return _diff_signatures_ordinal_raw(base_sig, head_sig)
        diffs = []
        # Common code cells: compare signatures by code-ordinal
        for cid in sorted(common):
            b_idx = base_ids[cid]
            h_idx = head_ids[cid]
            b = base_sig[b_idx] if b_idx < len(base_sig) else ()
            h = head_sig[h_idx] if h_idx < len(head_sig) else ()
            if b != h and not _signatures_equivalent(b, h):
                diffs.append(cid)
        # Added code cells: a cell present only in head. Two very different
        # things hide here, and only one of them can drift.
        #
        #   * A cell RE-IDENTIFIED by a re-serialisation: nbformat hands it a
        #     fresh id while its source is untouched (#17232 -- papermill's
        #     `injected-parameters` cell is the measured case). Its source
        #     still matches a base cell that disappeared, so a base signature
        #     exists and the comparison is meaningful.
        #   * A cell genuinely ADDED by the PR. It has no base counterpart and
        #     therefore nothing to drift FROM. Reporting it unconditionally
        #     reddened every PR whose new cell printed numbers shaped like a
        #     float array -- Wilson intervals such as `[0.57,1.00]`, which
        #     FLOAT_ARRAY_RE cannot tell from a 2-element ndarray (#23364,
        #     measured on PR #23273: 8 -> 10 code cells, 0 id lost, the two
        #     flagged cells had no base cell with the same source).
        #
        # So an added cell is reported ONLY when a base-only cell carries the
        # same source; otherwise it is new content, not drift.
        base_only = set(base_ids.keys()) - set(head_ids.keys())
        base_src = _code_source_by_id(base_nb)
        head_src = _code_source_by_id(head_nb)
        for cid in sorted(set(head_ids.keys()) - set(base_ids.keys())):
            h_idx = head_ids[cid]
            if not (h_idx < len(head_sig) and head_sig[h_idx]):
                continue
            twin = next((b for b in sorted(base_only)
                         if base_src.get(b) == head_src.get(cid)), None)
            if twin is None:
                continue
            b_idx = base_ids[twin]
            b = base_sig[b_idx] if b_idx < len(base_sig) else ()
            if (b != head_sig[h_idx]
                    and not _signatures_equivalent(b, head_sig[h_idx])):
                diffs.append(cid)
        return diffs
    return _diff_signatures_ordinal_raw(base_sig, head_sig)


def _diff_signatures_ordinal_raw(base_sig, head_sig):
    """Legacy ordinal alignment: returns int indices.

    #25413 : une cellule PRESENTE a la base (i < len(base_sig)) qui y etait
    vide (base_sig[i] == ()) et porte une sortie a la tete est une addition
    de contenu, pas une derive. Au-dela de la base (i >= len(base_sig)) il
    s'agit d'une cellule NOUVELLE, qui reste rapportee.
    """
    diffs = []
    n = max(len(base_sig), len(head_sig))
    for i in range(n):
        b = base_sig[i] if i < len(base_sig) else ()
        h = head_sig[i] if i < len(head_sig) else ()
        if b != h and not _signatures_equivalent(b, h):
            diffs.append(i)
    return diffs


def _cell_output_text(cell):
    """Concatenated text of a cell's outputs (stream + text/plain data)."""
    parts = []
    for o in cell.get("outputs", []):
        t = o.get("text")
        if t is None and isinstance(o.get("data"), dict):
            t = o["data"].get("text/plain")
        if t:
            parts.append("".join(t) if isinstance(t, list) else t)
    return "".join(parts)


def _output_text_survives(base_cell, head_cell):
    """True quand le texte de sortie de la base est encore present en tete.

    Distingue l'ADDITION d'un print (le contenu de base survit, une ligne
    float s'ajoute apres lui -- PR #27915) du REMPLACEMENT de sortie (le
    texte de base a disparu, cas ``test_existing_non_float_output_is_not_
    treated_as_empty`` : la, il existe bien une valeur de reference qui a
    derive et le verdict drift se maintient).
    """
    b = _cell_output_text(base_cell)
    return bool(b) and b in _cell_output_text(head_cell)


def _partition_output_added(diffs, base_nb, head_nb, base_sig=None):
    """Separate signatures introduced by a first output from actual drift.

    #25413 etendu (cas mesure PR #27915, cellule c371d193) : la classe
    ``added`` couvre aussi une cellule commune dont la sortie de base
    EXISTAIT mais ne portait aucun texte float-array, ET dont le texte
    de base survit dans la sortie de tete -- une PR qui ajoute un print
    de valeurs mesurees a une cellule existante produit exactement ce
    profil (signature de base vide, signature de tete neuve), qui n'est
    pas une derive de repr mais une addition de contenu. Si le texte de
    base a disparu (remplacement de sortie), le verdict drift se
    maintient. Les additions partent en advisory ``output_added_cells``,
    jamais en ``signature_drift_cells`` bloquant.
    """
    base_cells = [c for c in base_nb.get("cells", [])
                  if c.get("cell_type") == "code"]
    head_cells = [c for c in head_nb.get("cells", [])
                  if c.get("cell_type") == "code"]
    base_ids = _code_index_by_id(base_nb)
    head_ids = _code_index_by_id(head_nb)
    base_sources = _code_source_by_id(base_nb)
    head_sources = _code_source_by_id(head_nb)
    base_only = set(base_ids) - set(head_ids)
    head_only = set(head_ids) - set(base_ids)
    added, drift = [], []
    for cell in diffs:
        if isinstance(cell, int):
            b_idx = h_idx = cell
        else:
            h_idx = head_ids[cell]
            twin = cell if cell in base_ids else None
            if twin is None:
                source = head_sources.get(cell)
                candidates = [b for b in base_only
                              if base_sources.get(b) == source]
                head_candidates = [h for h in head_only
                                   if head_sources.get(h) == source]
                if len(candidates) == len(head_candidates) == 1:
                    twin = candidates[0]
            b_idx = base_ids.get(twin, -1)
        base_sig_empty = (base_sig is not None
                          and 0 <= b_idx < len(base_sig)
                          and base_sig[b_idx] == ())
        base_survives = (base_sig_empty
                         and 0 <= b_idx < len(base_cells)
                         and 0 <= h_idx < len(head_cells)
                         and _output_text_survives(base_cells[b_idx],
                                                   head_cells[h_idx]))
        if (0 <= b_idx < len(base_cells) and 0 <= h_idx < len(head_cells)
                and (base_cells[b_idx].get("outputs") == [] or base_survives)
                and head_cells[h_idx].get("outputs")):
            added.append(cell)
        else:
            drift.append(cell)
    return drift, added


def diff_signatures(base_sig, head_sig, base_nb=None, head_nb=None):
    """Compare signatures; use actual outputs when notebooks are available."""
    diffs = _diff_signatures_raw(base_sig, head_sig, base_nb, head_nb)
    if base_nb is not None and head_nb is not None:
        return _partition_output_added(diffs, base_nb, head_nb,
                                       base_sig=base_sig)[0]
    return [i for i in diffs if not (i < len(base_sig)
            and _is_output_added(base_sig[i], head_sig[i] if i < len(head_sig) else ()))]


def _diff_signatures_ordinal(base_sig, head_sig):
    return diff_signatures(base_sig, head_sig)


def output_added_cells(base_sig, head_sig, base_nb=None, head_nb=None):
    """Cellules dont une sortie APPARAIT (base vide -> tete avec sortie).

    #25413 : addition de contenu (exercice -> exemple guide), raporte en
    advisory non-bloquant, jamais en ``signature_drift_cells``. Meme
    alignement (id, sinon ordinal) que ``diff_signatures``.
    """
    if base_nb is not None and head_nb is not None:
        diffs = _diff_signatures_raw(base_sig, head_sig, base_nb, head_nb)
        return _partition_output_added(diffs, base_nb, head_nb,
                                       base_sig=base_sig)[1]
    return _output_added_ordinal(base_sig, head_sig)


def _output_added_ordinal(base_sig, head_sig):
    """Ordinal : les cellules au-dela de la base sont NOUVELLES, pas des
    additions -- seules les cellules presentes a la base et y vides comptent."""
    added = []
    for i in range(len(base_sig)):
        h = head_sig[i] if i < len(head_sig) else ()
        if _is_output_added(base_sig[i], h):
            added.append(i)
    return added


# Artefacts qui portent un environnement EPINGLE pour une serie. pyproject.toml
# d'abord : il porte l'intention (requires-python, dependances) la ou un
# requirements.txt peut n'etre qu'une liste d'install.
_ENV_ARTIFACT_NAMES = ("pyproject.toml", "requirements.txt")

# Niveaux remontes depuis le dossier du notebook. Borne volontaire : au-dela on
# nommerait un artefact qui ne couvre plus la serie (racine du depot), c'est-a-
# dire un chemin qui a l'apparence d'une reponse et n'en est pas une.
_ENV_WALK_LEVELS = 3

_REQUIRES_PYTHON_RE = re.compile(r"""requires-python\s*=\s*["']([^"']+)["']""")
_NUMPY_PIN_RE = re.compile(r"numpy\s*([<>=!~][0-9A-Za-z.,<>=!~*]*)")
# #25381 : table d'env de serie, prefereree aux champs project generiques
# quand elle existe (le plancher d'installation du coeur n'est pas l'env
# dans lequel re-executer les notebooks de la serie).
_SERIES_PIN_TABLE_RE = re.compile(
    r"\[tool\.coursia\.pinned_env\](.*?)(?=\n\[|\Z)", re.S)
_SERIES_NUMPY_RE = re.compile(r"""numpy\s*=\s*["']([^"']+)["']""")


def _git_show_head(rel, root):
    """Lit un fichier depuis l'object store git quand il n'est pas sur disque.

    Issue #20868. Un arbre partiel (sparse-checkout, `git clone --filter=blob:none`)
    peut materialiser le working tree sans le blob, ou detenir le blob sans le
    materialiser. Le `read_text` du disque leve alors `OSError`, et l'ancienne
    continuite silencieusement -- ce qui laisse le verdict de drift dire « la
    serie n'epingle rien » alors que le fichier est bien dans le depot.

    Retourne le contenu texte, ou None si :
    - l'object n'est pas dans HEAD (`absent_from_repo`) ;
    - git n'est pas dans le PATH ou `root` n'est pas un depot (`no_git`) ;
    - la lecture via `git show` a echoue pour une autre raison (`unreadable`).

    Le caller ne distingue pas ces trois cas : ils menent tous a `continue`
    dans la recherche de l'artefact parent. La distinction appartient au log
    si on en ajoute un, pas au contrat de cette fonction.
    """
    import subprocess
    rel_posix = Path(rel).as_posix()
    try:
        exists = subprocess.run(
            ["git", "cat-file", "-e", f"HEAD:{rel_posix}"],
            cwd=root, capture_output=True, text=True,
            encoding="utf-8", errors="replace", check=False)
    except (FileNotFoundError, OSError):
        return None
    if exists.returncode != 0:
        return None
    try:
        shown = subprocess.run(
            ["git", "show", f"HEAD:{rel_posix}"],
            cwd=root, capture_output=True, text=True,
            encoding="utf-8", errors="replace", check=True)
    except subprocess.CalledProcessError:
        return None
    return shown.stdout


_VERSION_HEAD_RE = re.compile(r"^(\d+)(?:\.(\d+))?(?:\.(\d+))?")
_CLAUSE_RE = re.compile(r"^(>=|<=|==|!=|>|<)\s*(.+)$")


def _version_tuple(text):
    """``"3.9.25"`` -> ``(3, 9, 25)`` ; ``"3.13"`` -> ``(3, 13)``.

    Rend les composants REELLEMENT ecrits, sans remplissage : ``==3.9`` est une
    correspondance de prefixe (PEP 440), pas l'egalite avec ``3.9.0``. Le
    remplissage se fait au moment de la comparaison d'ordre, dans
    ``_cmp_pad``. ``None`` quand le texte ne commence pas par un numero.
    """
    match = _VERSION_HEAD_RE.match(str(text or "").strip())
    if not match:
        return None
    return tuple(int(part) for part in match.groups() if part is not None)


def _cmp_pad(left, right):
    """Deux tuples de version ramenes a la meme longueur, remplis de zeros."""
    width = max(len(left), len(right))
    return (left + (0,) * (width - len(left)),
            right + (0,) * (width - len(right)))


def _requires_python_allows(spec, version):
    """Le ``requires-python`` epingle peut-il heberger ``version`` ?

    Rend ``True``, ``False``, ou ``None`` quand la comparaison n'est pas
    mesurable (spec absent, borne non numerique, operateur ``~=`` ou joker).
    Le ``None`` est une absence de mesure : l'appelant ne doit pas le rendre
    comme une autorisation -- il n'ajoute simplement aucun conflit.

    #22297 : le garde nommait l'artefact epingle sans verifier que l'intervalle
    qu'il porte peut heberger l'interpreteur de la BASE. Sur la serie ICT,
    ``requires-python = ">=3.9,<3.10"`` est un conseil qu'on ne peut pas suivre
    quand la base enregistre 3.13 : le rejeu sous 3.9 est une descente
    major.minor, que ce meme garde refuse. L'indice produisait donc la panne
    qu'il pretendait resoudre.
    """
    target = _version_tuple(version)
    if target is None:
        return None
    clauses = [c.strip() for c in str(spec or "").split(",") if c.strip()]
    if not clauses:
        return None
    for clause in clauses:
        match = _CLAUSE_RE.match(clause)
        if not match:
            return None
        op, raw = match.group(1), match.group(2).strip()
        bound = _version_tuple(raw)
        if bound is None:
            return None
        padded_target, padded_bound = _cmp_pad(target, bound)
        if op == ">=" and not padded_target >= padded_bound:
            return False
        if op == ">" and not padded_target > padded_bound:
            return False
        if op == "<=" and not padded_target <= padded_bound:
            return False
        if op == "<" and not padded_target < padded_bound:
            return False
        if op == "==" and target[:len(bound)] != bound:
            return False
        if op == "!=" and target[:len(bound)] == bound:
            return False
    return True


def _pinned_range_starts_above_base(spec, version):
    """Whether a supported lower bound requires a higher major.minor.

    A range that excludes an older base is not automatically a downgrade:
    ``>=3.9,<3.10`` can be followed from a Python 3.8 base by upgrading to 3.9.
    Only an explicitly lower-only range should be described as a downgrade.
    """
    target = _version_tuple(version)
    if target is None:
        return False
    target_mm = target[:2]
    clauses = [c.strip() for c in str(spec or "").split(",") if c.strip()]
    for clause in clauses:
        match = _CLAUSE_RE.match(clause)
        if not match:
            return False
        op, raw = match.group(1), match.group(2).strip()
        bound = _version_tuple(raw)
        if bound is None:
            return False
        if op in (">=", ">", "=="):
            padded_bound, padded_target = _cmp_pad(bound[:2], target_mm)
            if padded_bound > padded_target:
                return True
    return False


def canonical_env_hint(nb_path, root=".", base_language_version=None):
    """Nomme l'environnement epingle qui couvre ce notebook, s'il existe (#17185).

    Le garde nommait les CAUSES du drift (« un autre interpreteur, 3.11 ->
    3.13 », « NumPy 1.x -> 2.x ») sans jamais dire OU est l'environnement a
    rejouer. Pour une serie qui epingle le sien, le verdict renvoyait donc la
    lane a sa propre introspection : elle re-executait avec son env local, ce
    qui reproduisait exactement le drift signale. Le constat de #17185 impute
    ce drift a une absence d'env canonique -- la serie ICT en a un, epingle et
    documente (cf `IIT/ICT-Series/pyproject.toml`) ; ce qui manquait est le
    POINTEUR vers lui au moment ou la lane lit le verdict.

    Rend un dict ``{artifact, requires_python?, numpy_pin?, from_object_store?}``,
    ou None quand aucun artefact n'est trouve : l'absence est une information,
    pas un silence a combler par un chemin suppose.

    `from_object_store=True` signale que le verdict vient de l'object store
    (sparse-checkout, #20868), pour que le lecteur sache que le rendu depend
    de la materialisation du fichier sur disque.
    """
    parents = [p for p in Path(nb_path).parents if p.as_posix() != "."]
    for parent in parents[:_ENV_WALK_LEVELS]:
        for name in _ENV_ARTIFACT_NAMES:
            rel = parent / name
            try:
                text = (Path(root) / rel).read_text(encoding="utf-8",
                                                    errors="replace")
                from_object_store = False
            except OSError:
                # #20868 : l'OSError ne dit pas si l'artefact est absent du
                # disque ou du depot. Interroger l'object store avant de
                # renoncer -- un sparse-checkout materialise partiellement
                # l'arbre, et la serie peut tres bien epingler son env.
                text = _git_show_head(rel, root)
                if text is None:
                    continue
                from_object_store = True
            hint = {"artifact": rel.as_posix()}
            if from_object_store:
                hint["from_object_store"] = True
            # #25381 : un package peut avoir un PLANCHER D'INSTALLATION
            # (project.requires-python -- coeur leger, consommateurs hors
            # serie) ET un ENV DE SERIE plus strict, porte par un extra et
            # declare dans [tool.coursia.pinned_env]. Pour les notebooks
            # DE la serie, l'env a nommer est celui de la serie, pas le
            # plancher : la table, quand elle existe, prime sur les champs
            # project generiques.
            series_block_m = _SERIES_PIN_TABLE_RE.search(text)
            series_block = series_block_m.group(1) if series_block_m else ""
            requires_python = (
                _REQUIRES_PYTHON_RE.search(series_block)
                if series_block else None
            ) or _REQUIRES_PYTHON_RE.search(text)
            if requires_python:
                spec = requires_python.group(1)
                hint["requires_python"] = spec
                # #22297 : une plage épinglée entièrement sous la version de
                # base est un faux remède (suivre la plage rétrograderait le
                # noyau). Une base plus ancienne que la borne basse peut, au
                # contraire, suivre la plage par une montée de version.
                if base_language_version:
                    allowed = _requires_python_allows(spec, base_language_version)
                    if (allowed is False
                            and not _pinned_range_starts_above_base(
                                spec, base_language_version)):
                        hint["version_conflict"] = (
                            f"the pinned range {spec} cannot host the base "
                            f"interpreter {base_language_version}: re-executing "
                            f"there would be a major.minor DOWNGRADE, which "
                            f"this gate refuses -- the pinned environment is "
                            f"not a followable remedy for this notebook")
            numpy_pin = (
                _SERIES_NUMPY_RE.search(series_block)
                if series_block else None
            ) or _NUMPY_PIN_RE.search(text)
            if numpy_pin:
                hint["numpy_pin"] = f"numpy{numpy_pin.group(1)}"
            return hint
    return None


def _run(args_obj):
    """Core logic shared between CLI and tests. Returns dict or prints."""
    try:
        base = resolve_base(args_obj.base_ref)
    except BaseUnreadable as e:
        # Fail-closed, but WITHOUT the empty artifact that made this class
        # indistinguishable from a drift verdict in the rollup: the JSON
        # document is emitted and carries the cause.
        return {"findings": [], "base": args_obj.base_ref,
                "body_exempts": False, "infrastructure_error": str(e)}
    try:
        return _measure(base, args_obj)
    except BaseUnreadable as e:
        # Same marking for the reads that FOLLOW the base resolution
        # (review #20161): the refetch does not close this door, so the
        # diff and the blob reads must be distinguishable too.
        return {"findings": [], "base": base,
                "body_exempts": False, "infrastructure_error": str(e)}


def _measure(base, args_obj):
    """Read the changed notebooks and measure drift against `base`."""
    notebooks = changed_notebooks(base)

    # Defect 1: read PR body for exemption
    pr_body = ""
    try:
        from pathlib import Path
        # Path is taken from env var or .git/PR_BODY
        pr_body_path = Path(os.environ.get("PR_BODY_FILE", "/tmp/pr_body"))
        if pr_body_path.exists():
            pr_body = pr_body_path.read_text(encoding="utf-8", errors="replace")
    except (ImportError, OSError):
        pass

    body_exempts = body_has_derive_exemption(pr_body)

    findings = []
    output_added = []
    non_reproducible = []
    declaration_errors_all = []
    timing_warnings = []
    for nb_path in notebooks:
        base_nb = read_blob(base, nb_path)
        head_nb = read_blob("HEAD", nb_path)
        if base_nb is None or head_nb is None:
            continue
        base_kernel = kernel_info(base_nb)
        head_kernel = kernel_info(head_nb)
        base_sig = float_signatures(base_nb)
        head_sig = float_signatures(head_nb)
        kernel_diffs = diff_kernel(base_kernel, head_kernel)
        # #17679 : la transition canon C# 12.0 -> 13.0 est attendue (option
        # 1, decision coordinateur) -- seule, elle ne fait pas finding.
        canonical_transition = False
        if kernel_diffs and accepted_canonical_transition(
                base_kernel, head_kernel, nb_path=nb_path):
            canonical_transition = True
            kernel_diffs = []
        # Defect 2: pass notebooks for id-based alignment
        sig_diffs = diff_signatures(base_sig, head_sig,
                                     base_nb=base_nb, head_nb=head_nb)
        added_cells = output_added_cells(base_sig, head_sig,
                                         base_nb=base_nb, head_nb=head_nb)
        if added_cells:
            output_added.append({"notebook": nb_path, "cells": added_cells})
        # #29907 : une cellule qui se declare non reproductible (temps
        # d'horloge murale, estimation non semee) ne compare que la FORME de
        # sa signature -- ses valeurs changent a chaque execution correcte.
        declarations, declaration_errors = declared_non_reproducible_cells(
            head_nb)
        for err in declaration_errors:
            err["notebook"] = nb_path
            declaration_errors_all.append(err)
        # #30675 (option c): non-blocking cause-of-red advisory -- the
        # undeclared timing cell keeps failing the run below, the
        # warning only names the exact remedy.
        for warn in undeclared_timing_cells(head_nb):
            entry = {"notebook": nb_path}
            entry.update(warn)
            timing_warnings.append(entry)
        declared_here = []
        declared_shape_changed = []
        if declarations and sig_diffs:
            base_ids = _code_index_by_id(base_nb)
            head_ids = _code_index_by_id(head_nb)
            kept = []
            for diff in sig_diffs:
                # Sans id (alignement ordinal), aucune declaration ne peut
                # s'appliquer : le drift reste bloquant (fail-closed).
                if isinstance(diff, int) or diff not in declarations:
                    kept.append(diff)
                    continue
                b_idx = base_ids.get(diff, -1)
                h_idx = head_ids.get(diff, -1)
                b_sig = base_sig[b_idx] if 0 <= b_idx < len(base_sig) else ()
                h_sig = head_sig[h_idx] if 0 <= h_idx < len(head_sig) else ()
                if signature_shape(b_sig) == signature_shape(h_sig):
                    entry = {"notebook": nb_path, "cell": diff}
                    entry.update(declarations[diff])
                    declared_here.append(entry)
                    non_reproducible.append(entry)
                else:
                    kept.append(diff)
                    declared_shape_changed.append(diff)
            sig_diffs = kept
        if kernel_diffs or sig_diffs:
            finding = {
                "notebook": nb_path,
                "kernel_diffs": kernel_diffs,
                "signature_drift_cells": sig_diffs,
                "output_added_cells": added_cells,
                "declared_non_reproducible_cells": [
                    d["cell"] for d in declared_here],
                "declared_shape_changed_cells": declared_shape_changed,
                "base_kernel": base_kernel,
                "head_kernel": head_kernel,
                "body_exemption": body_exempts,
                "canonical_transition": canonical_transition,
            }
            # Defect 1: if body exempts and drift is documented, downgrade
            if body_exempts and (kernel_diffs or sig_diffs):
                finding["acknowledged"] = True
                finding["acknowledgment_reason"] = (
                    "PR body contains '## Diagnostic dérive' (C.4 exemption)"
                )
            if args_obj.explain:
                causes = []
                if kernel_diffs:
                    causes.append(
                        "kernel or language_version changed between base and "
                        "HEAD; re-execution may have used a different Python "
                        "interpreter (3.11 -> 3.13) which alters repr() for "
                        "floating-point values"
                    )
                if sig_diffs:
                    causes.append(
                        f"{len(sig_diffs)} code cells show float-array repr "
                        "drift consistent with a NumPy 1.x -> 2.x upgrade or "
                        "a cmath precision change; values are within 1 ULP "
                        "but byte-text differs"
                    )
                # #17185 : les deux causes ci-dessus nomment le MECANISME du
                # drift, aucune ne dit OU est l'environnement a rejouer. Une
                # serie qui epingle le sien obtient ici le pointeur vers son
                # artefact, pour que « aligner l'env » ne se lise pas comme une
                # introspection a faire soi-meme.
                env_hint = canonical_env_hint(
                    nb_path,
                    base_language_version=base_kernel["language_version"])
                if env_hint:
                    detail = [f"the series pins a canonical environment at "
                              f"`{env_hint['artifact']}`"]
                    if env_hint.get("requires_python"):
                        detail.append(
                            f"requires-python {env_hint['requires_python']}")
                    if env_hint.get("numpy_pin"):
                        detail.append(env_hint["numpy_pin"])
                    if env_hint.get("version_conflict"):
                        causes.append(
                            " / ".join(detail) + "; "
                            + env_hint["version_conflict"]
                            + " -- rebuild an interpreter of the base's "
                              "major.minor that reproduces the pinned numpy, "
                              "or document the drift (C.4)")
                    else:
                        causes.append(
                            " / ".join(detail)
                            + "; re-executing under that environment keeps the "
                              "committed repr stable, whereas a local interpreter "
                              "reproduces this drift"
                        )
                finding["probable_causes"] = causes
            findings.append(finding)

    return {"findings": findings, "output_added": output_added,
            "non_reproducible_cells": non_reproducible,
            "declaration_errors": declaration_errors_all,
            "timing_warnings": timing_warnings,
            "base": base, "body_exempts": body_exempts,
            "changed_notebooks": len(notebooks)}


def _infrastructure_rc(result, as_json):
    """Emit the infrastructure artifact and return the fail-closed rc.

    Returns None when the run measured something -- the caller then applies
    the drift verdict as usual. The JSON document is printed even on failure:
    an empty artifact is exactly what made this class unreadable in the
    rollup (#15553 acceptance 2).

    Scope of the guarantee (review #20161): the non-empty artifact is
    emitted ONLY under ``--json``, i.e. it is carried by the CI invocation
    (the workflow passes the flag), not by the script on every entry point.
    A manual caller without the flag still gets the cause on stderr -- it
    is named here so the contract is not read as wider than it is.
    """
    err = result.get("infrastructure_error")
    if not err:
        return None
    if as_json:
        print(json.dumps(result, indent=2))
    print(err, file=sys.stderr)
    return 1


def _report_declarations(result):
    """Emit the advisories: #29907 declarations, malformed markers, and
    the #30675 undeclared-timing warnings.

    A declaration is never a silent skip: every run says which cells were
    treated as non-reproducible and why. A marker that exempts nothing
    (unknown class, cell without id) is named here; it also makes the run
    fail, so a typo surfaces in the PR that wrote it instead of at the next
    re-execution, where it would look like an unexplained drift. The
    #30675 timing warnings are non-blocking: they name the cells whose
    source times without a marker, with the exact line to add.
    """
    for item in result.get("non_reproducible_cells", []):
        print(f"  (advisory) {item['notebook']} cell {item['cell']}: "
              f"declared non-reproducible ({item['class']}); "
              f"signature shape unchanged.")
    for err in result.get("declaration_errors", []):
        print(f"[WARN] {err.get('notebook')} cell {err.get('cell')}: "
              f"kernel-drift marker ignored -- {err['reason']}",
              file=sys.stderr)
    for item in result.get("timing_warnings", []):
        print(f"  (advisory) {item['notebook']} cell {item['cell']} "
              f"(code index {item['index']}): source times "
              f"({', '.join(item['patterns'])}) without a "
              f"`# kernel-drift:` marker -- add the line "
              f"`{item['add_line']}`; the cell stays red until declared.")


def main():
    """Defect 3 fix: parse argv once, build args, call _run ONCE."""
    p = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    p.add_argument("base_ref")
    p.add_argument("--json", action="store_true",
                   help="emit findings as JSON on stdout")
    p.add_argument("--explain", action="store_true",
                   help="annotate each finding with probable cause")
    args = p.parse_args()

    result = _run(args)
    infra_rc = _infrastructure_rc(result, args.json)
    if infra_rc is not None:
        return infra_rc
    if not args.json:
        _report_declarations(result)
    findings = result["findings"]
    decl_errors = result.get("declaration_errors") or []

    if args.json:
        # Defect 3: emit a SINGLE JSON document
        print(json.dumps(result, indent=2))
        if decl_errors:
            return 1
        return 0 if not findings or all(f.get("acknowledged") for f in findings) else 1
    else:
        if decl_errors:
            print(f"FAIL: {len(decl_errors)} invalid kernel-drift "
                  f"declaration(s) -- a marker that exempts nothing is a "
                  f"defect in the source, see the [WARN] lines above.",
                  file=sys.stderr)
            return 1
        if not findings:
            print(f"OK: 0 kernel-drift regression across "
                  f"{result.get('changed_notebooks', 0)} changed notebooks "
                  f"(base={result['base']}).")
            return 0
        # L'exemption C.4 (`## Diagnostic dérive`) vaut sur les DEUX chemins :
        # un finding acknowledge n'est pas un echec -- le mode `--json` le
        # respecte deja (l.1359). Le chemin texte l'annonçait et l'ignorait :
        # il affichait « acknowledged » et rendait quand meme rc 1.
        bloquants = [f for f in findings if not f.get("acknowledged")]
        acquittes = [f for f in findings if f.get("acknowledged")]
        if not bloquants:
            print(f"OK: {len(acquittes)} kernel-drift regression(s) "
                  f"acknowledged via ## Diagnostic dérive (exemption C.4), "
                  f"base={result['base']}.")
            return 0
        print(f"FAIL: kernel-drift regression in {len(bloquants)} notebook(s):",
              file=sys.stderr)
        for f in bloquants:
            print(f"  {f['notebook']}", file=sys.stderr)
            for k in f["kernel_diffs"]:
                print(f"    - {k}", file=sys.stderr)
            if f["signature_drift_cells"]:
                print(f"    - float-signature drift on cells: "
                      f"{f['signature_drift_cells']}", file=sys.stderr)
            if f.get("output_added_cells"):
                print(f"    - (advisory) output added on cells: "
                      f"{f['output_added_cells']}", file=sys.stderr)
            if f.get("declared_shape_changed_cells"):
                print(f"    - declared non-reproducible cell whose signature "
                      f"shape changed: "
                      f"{f['declared_shape_changed_cells']}", file=sys.stderr)
        for f in acquittes:
            print(f"  {f['notebook']} [ACKNOWLEDGED via ## Diagnostic dérive]",
                  file=sys.stderr)
        return 1


def main_with_args(argv):
    """Entry point for tests: parse argv as a list, run ONCE, return rc + result.

    Defect 3 fix verification: this function calls _run() exactly once and
    prints a single JSON document when --json is set.
    """
    p = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    p.add_argument("base_ref")
    p.add_argument("--json", action="store_true")
    p.add_argument("--explain", action="store_true")
    args = p.parse_args(argv)
    result = _run(args)
    infra_rc = _infrastructure_rc(result, args.json)
    if infra_rc is not None:
        return infra_rc
    if not args.json:
        _report_declarations(result)
    findings = result["findings"]
    decl_errors = result.get("declaration_errors") or []
    if args.json:
        # Single JSON emission
        print(json.dumps(result, indent=2))
        if decl_errors:
            return 1
        return 0 if not findings or all(f.get("acknowledged") for f in findings) else 1
    if decl_errors:
        print(f"FAIL: {len(decl_errors)} invalid kernel-drift declaration(s) -- "
              f"a marker that exempts nothing is a defect in the source, see "
              f"the [WARN] lines above.", file=sys.stderr)
        return 1
    if not findings:
        print(f"OK: 0 kernel-drift regression across "
              f"{result.get('changed_notebooks', 0)} changed notebooks "
              f"(base={result['base']}).")
        return 0
    # Meme exemption C.4 que le chemin texte de `main` : un finding
    # acknowledge ne fait pas echouer (alignement sur le mode `--json`).
    bloquants = [f for f in findings if not f.get("acknowledged")]
    if not bloquants:
        print(f"OK: {len(findings)} drift(s) acknowledged via "
              f"## Diagnostic dérive (exemption C.4).")
        return 0
    print(f"FAIL: {len(bloquants)} drift(s)", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
