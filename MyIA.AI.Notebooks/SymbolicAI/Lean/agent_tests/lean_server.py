"""Lean verification server using lake build with shared content-hash cache.

Provides LeanVerifier class with verify_project_file() interface
expected by multi_agent_proof.py. Build results are cached by file content
hash and shared across all LeanVerifier instances.

Lake invocation (2026-10-20, #15666 migration prioritaire): toute execution
est confiee a l'organe canonique ``scripts/lean/lean_exec.py`` (admission
machine-wide, budget, kill-tree, backend epingle par lake) via le client
partage ``lean_notebook_utils._organ_run``. L'historique (2026-05-11) :
l'implementation appelait WSL avec ``source ~/.elan/env && lake build``, puis
``_resolve_lake_command`` preferait ``lake.exe`` Windows — deux voies
improvisees qui echappaient au budget commun (incident fondateur 2026-09-12).
La substitution des env-knobs ``LEAN_LAKE_BIN``/``LEAN_USE_WSL`` est
l'epinglage par lake de l'organe (``lean_exec backends``, mesure WSL 8,4 s vs
natif 36,9 s a froid) : le choix backend n'est plus decide par appelant.
"""

import hashlib
import math
import os
import re
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

# Reuse the canonical Lean comment-stripper (handles nested ``/- -/`` blocks and
# ``--`` line comments) rather than a second copy -- the sorry counter
# (``count_real_sorries``) already proved this is the only honest way to exclude
# docstring prose from a keyword scan (#6171, #8722 cause 2).
#
# Loaded LAZILY, by direct path, on purpose (#8722). ``from prover.lean_utils
# import ...`` executes ``prover/__init__.py`` first, which imports the prover
# agents -- ``agent_framework``, the OpenAI client, ~1250 modules. The
# proof-integrity CI gate (.github/workflows/lean-axiom.yml) does nothing but
# ``from lean_server import LeanVerifier`` on a bare ``setup-python`` runner
# with no ``pip install`` step, so the eager form makes the gate die with
# ``ModuleNotFoundError: No module named 'agent_framework'`` before it can check
# a single axiom. Reaching the file directly keeps the one-copy guarantee
# without dragging the agent stack into a gate that only parses text.
_strip_lean_comments = None
_LEAN_UTILS_PATH = Path(__file__).resolve().parent / "prover" / "lean_utils.py"


def _get_strip_lean_comments():
    """Return ``prover.lean_utils.strip_lean_comments``, loaded on first use."""
    global _strip_lean_comments
    if _strip_lean_comments is None:
        import importlib.util as ilu

        spec = ilu.spec_from_file_location("_lean_utils_strip_only", _LEAN_UTILS_PATH)
        mod = ilu.module_from_spec(spec)
        spec.loader.exec_module(mod)
        _strip_lean_comments = mod.strip_lean_comments
    return _strip_lean_comments


# Client partage de l'organe confine, charge LAZILY par chemin direct — meme
# discipline que ``_lean_utils`` ci-dessus : le gate CI lean-axiom fait
# ``from lean_server import LeanVerifier`` sur un runner nu, et l'import
# du client ne doit peser qu'au premier appel reel de build.
_lean_nbu = None
_LEAN_NOTEBOOK_UTILS_PATH = (
    Path(__file__).resolve().parent.parent / "lean_notebook_utils.py"
)


def _get_lean_notebook_utils():
    """Return le module client ``lean_notebook_utils``, charge au 1er usage."""
    global _lean_nbu
    if _lean_nbu is None:
        import importlib.util as ilu

        spec = ilu.spec_from_file_location(
            "_lean_nbu_client", _LEAN_NOTEBOOK_UTILS_PATH)
        mod = ilu.module_from_spec(spec)
        spec.loader.exec_module(mod)
        _lean_nbu = mod
    return _lean_nbu


def _find_lean_exec() -> Path:
    """Localise l'organe canonique ``scripts/lean/lean_exec.py``.

    Marche de parents depuis ce fichier (agent_tests/ -> Lean/ -> SymbolicAI
    -> ... -> racine du depot), meme strategie que le client partage.
    """
    current = Path(__file__).resolve().parent
    for _ in range(14):
        candidate = current / "scripts" / "lean" / "lean_exec.py"
        if candidate.exists():
            return candidate.resolve()
        current = current.parent
        if current == current.parent:
            break
    raise FileNotFoundError(
        "scripts/lean/lean_exec.py introuvable — organe d'execution confine "
        "requis par LeanVerifier (See #15666)"
    )


def _organ_run(project: str, cmd_args: List[str], timeout: int,
               stdin_file: str = None) -> Tuple[int, str, str]:
    """Confie ``cmd_args`` a l'organe confine (See #15666, migration prioritaire).

    Le payload decrit ce que L'ORGANE lancera (admission machine-wide, budget,
    kill-tree, backend epingle) — ce fichier ne spawn aucun processus lake.
    Contrat du client partage : ``(rc_enfant, out, err)``, -1 = timeout, -2 =
    organe refuse/injoignable (raison dans err).
    """
    nbu = _get_lean_notebook_utils()
    organ = _find_lean_exec()
    return nbu._organ_run(
        project, cmd_args, timeout,
        stdin_file=stdin_file, organ=organ,
    )


def _run_lean_stdin(project: str, payload: str, timeout: float) -> Tuple[int, str, str]:
    """Élabore ``payload`` par un seul ``lake env lean --stdin`` confiné.

    Le texte passe par un fichier temporaire branché sur l'entrée standard
    de l'organe (voir ``_organ_run``) ; le fichier est supprimé dans tous les
    cas. Rend le contrat du client partagé ``(rc, out, err)`` : les deux flux
    restent séparés, un appelant qui lit un type élaboré sur ``out`` ne reçoit
    pas les journaux de Lake, qui passent sur stderr. ``timeout`` en secondes.
    """
    handle = tempfile.NamedTemporaryFile(
        "w", delete=False, suffix=".lean", encoding="utf-8", newline="\n")
    try:
        with handle:
            handle.write(payload)
        return _organ_run(
            project, ["lake", "env", "lean", "--stdin"],
            int(timeout), stdin_file=handle.name)
    finally:
        Path(handle.name).unlink(missing_ok=True)


def _lake_build_timeout_s() -> float:
    """Wall-clock budget (seconds) for ONE ``lake build`` invocation (#18432).

    Read from ``$LEAN_LAKE_BUILD_TIMEOUT_S`` at every call so a per-lake /
    per-run budget can be set by the launcher (same env-knob idiom as
    ``LEAN_LAKE_BIN`` / ``LEAN_USE_WSL``). Historical default 600s (see
    ``_run_lake_build``). Non-parsable, non-positive or NON-FINITE values
    (nan / inf — a budget must be bounded or ``subprocess.run`` itself
    fails) fall back to the default.
    """
    raw = os.getenv("LEAN_LAKE_BUILD_TIMEOUT_S")
    if raw is None:
        return 600.0
    try:
        val = float(raw)
    except ValueError:
        return 600.0
    if not math.isfinite(val) or val <= 0:
        return 600.0
    return val


def _lean_probe_timeout_s() -> float:
    """Wall-clock budget (seconds) for ONE ``lean --stdin`` type probe.

    Distinct from ``_lake_build_timeout_s`` on purpose (#29847): a probe
    elaborates a file, it does not compile a Lake target, and an operator
    who raises the build budget for a heavy project must not silently raise
    the cost of a verdict decision with it. Read from
    ``$LEAN_PROBE_TIMEOUT_S`` at every call, same env-knob idiom and same
    fail-closed parsing as the build budget (unparsable, non-positive or
    non-finite values fall back to the default).

    The default is 900 s, not the 600 s of a build (#31773): a cold probe of a
    file importing Mathlib was measured at 577.6 s on 2026-12-12, 96 % of
    600 s, and a probe cut by its budget refuses a proof that holds.
    """
    raw = os.getenv("LEAN_PROBE_TIMEOUT_S")
    if raw is None:
        return 900.0
    try:
        val = float(raw)
    except ValueError:
        return 900.0
    if not math.isfinite(val) or val <= 0:
        return 900.0
    return val


def _has_lakefile(p: Path) -> bool:
    """True if directory ``p`` holds a Lake manifest (lakefile.lean/.toml)."""
    return (p / "lakefile.lean").exists() or (p / "lakefile.toml").exists()


def _find_lake_root(start: Path) -> Optional[Path]:
    """Walk up from ``start`` to the nearest directory holding a lakefile.

    Returns the Lake root, or ``None`` if none is found before the filesystem
    root. Used to re-root callers that derived a too-deep ``project_dir`` from
    a nested file path (e.g. ``conway_lean/Conway`` for a ``Conway/Life/*``
    file, which holds no lakefile).
    """
    cur = start
    while True:
        if _has_lakefile(cur):
            return cur
        if cur == cur.parent:
            return None
        cur = cur.parent


# --- Declaration enumeration for the axiom-integrity gate (#8677) ------------
#
# `#print axioms` expects a *declaration* name, not a module segment: emitting
# `#print axioms Basic` for module `Knots.Basic` resolves nothing unless a
# declaration is fortuitously named `Basic`. To feed real declaration names we
# parse the module source, tracking `namespace`/`end` blocks so each name is
# emitted fully qualified. See pr-review-discipline.md §B.3 / issue #8677.
# Lean 4 identifiers are Unicode, and ours actually use it: Greek letters as
# names (`π`, `ε`), subscripts (`h₁₂`, `mapsElations₂_gen1`), accents in
# namespaces (`imbriqué`), and the `!`/`?` suffixes of the partial and optional
# variants (`parseRLE!`, `head?`). An ASCII-only character class fails on those
# in three distinct ways, all measured on our own lakes (#10486). Only the first
# is visible; the other two keep the gate green while it checks nothing:
#
#   * LOUD PHANTOM -- the truncated name matches no declaration at all
#     (`mapsElations₂_gen1` -> `mapsElations`, `dualBases_e_ε` ->
#     `dualBases_e_`). `#print axioms` answers `unknown constant`, the run exits
#     non-zero and #8681 voids the module. This is #10486's red.
#   * SILENT ALIAS -- the truncated name matches a *different real* declaration.
#     `foo`/`foo!`/`foo?` is a standard Lean idiom, so this is the common case:
#     `Conway.Life.RLE` (wired and blocking) declares both `parseRLE` and
#     `parseRLE!`, so the gate emitted the former twice, the latter never, and
#     reported green having never inspected `parseRLE!`'s axiom closure.
#   * SILENT MISS -- a name whose FIRST character is non-ASCII (`π`, `ε`) matches
#     nothing, so the declaration is never enumerated. A `sorry` or a
#     `native_decide` inside it passes unseen, with nothing going red to say so.
#
# `[^\W\d]` is "word character that is not a decimal digit" == letter or `_`,
# Unicode-aware under Python 3's default `str` semantics -- so no `regex`
# dependency is needed, and `\w` already covers subscripts (`'₂'.isalnum()` is
# True) without spelling their code-point ranges out. The quantifier must stay
# GREEDY: a lazy `*?` here matches a single character and turns every name into
# a phantom, which is strictly worse than the bug it would be fixing.
#
# Over-acceptance is harmless in this direction -- the enumerator only ever
# reads names that Lean itself already accepted -- whereas under-acceptance is
# exactly what breaks the gate. Pinned by tests/test_check_axioms.py.
_LEAN_ID = r"[^\W\d][\w'.!?]*"
_LEAN_NS = r"[^\W\d][\w'.]*"

# Lean may append a diagnostic decoration to a declaration name in the
# `#print axioms` output -- e.g. the U+2020 dagger on
# `Conway.Life.p4_base_exhaustive._native.native_decide.ax_1_1✝`. The
# allow-list spells that anchor without the glyph, so an exact string
# comparison reports an already-recounted `native_decide` as forbidden
# (#21947). Normalizing BOTH sides of the comparison removes the decoration
# instead of widening the allow-list: a new `native_decide` still has to be
# listed explicitly.
# The preserved set is the identifier alphabet itself (`_LEAN_ID` above):
# `?` and `!` are legal trailing characters of a Lean name, not decorations
# -- Lean 4.35 emits a distinct axiom ending in `?` (adjoint dossier on
# #21955), and stripping it fused that axiom with a DIFFERENT allow-listed
# name, a false PASS. Only characters outside the alphabet (the dagger,
# whitespace) are decorations.
_AXIOM_NAME_DECORATION_RE = re.compile(r"[^\w.'!?]+$")


def normalize_axiom_name(name: str) -> str:
    """Return the comparable form of an axiom / anchor name.

    Strips the surrounding whitespace, the trailing dot the extractor drops,
    and any trailing decoration Lean appended to the name. Applied to the
    extracted names AND to the allow-list entries, so the two sides are
    compared on the anchor itself.
    """
    return _AXIOM_NAME_DECORATION_RE.sub("", name.strip().rstrip("."))

_DECL_HEAD_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"                                     # attributes (zero or more)
    r"(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial|abstract)\s+)*)"
    r"(?:theorem|lemma|def|opaque|axiom|abbrev|structure|inductive|class)\s+"
    r"(?P<name>" + _LEAN_ID + r")",
    re.MULTILINE,
)
_NS_OPEN_RE = re.compile(r"^\s*namespace\s+(?P<ns>" + _LEAN_NS + r")")
_NS_CLOSE_RE = re.compile(r"^\s*end\s+(?P<ns>" + _LEAN_NS + r")")

# Canonical Lean/Lake error marker (#8694). Lean 4 spells a diagnostic either
# bare (``error:``) or tagged with a diagnostic class
# (``error(lean.unknownIdentifier):``), and the marker appears either after the
# ``<file>:<line>:<col>:`` position or at the very start of a lake-prefixed
# line. Matching the SHAPE -- keyword, optional ``(<class>)``, colon -- rather
# than the two literals we happened to have seen is what keeps a new Lean
# spelling from silently reopening the #6790 false negative.
# ``prover.tools._parse_lean_errors`` builds its regexes from the same token;
# ``tests/test_error_marker_contract.py`` pins the two parsers to agree.
_ERROR_TOKEN = r"error(?:\([^)]*\))?"
_ERROR_MARKER_RE = re.compile(r"(?:^|:\s*)" + _ERROR_TOKEN + r":")

# Start marker of the generated ``#print axioms`` snippet (T2, #29828). The
# probe prints it AFTER its ``import`` and BEFORE the first ``#print axioms``,
# and the reader only parses text that follows it: import-time warnings (a
# stale olean, a deprecation notice) are not verdict text. Its absence in
# stdin mode means the snippet never ran as written -- no verdict, fail closed.
AXIOM_PROBE_BEGIN = "AXIOM-PROBE-BEGIN"


def _extract_axiom_names(output: str) -> list:
    """Extract axiom names from ``#print axioms`` output.

    Lean emits one declaration per line in the form
    ``'Foo.bar' depends on axioms: [A, B, C]`` (or ``'Foo.bar' does not
    depend on any axioms`` when none). When the bracketed list is longer
    than Lean's pretty-print column (~100 chars), Lean **wraps** the list
    onto continuation lines without re-emitting the ``'Foo.bar' depends
    on axioms:`` prefix -- the long axiom names (e.g.
    ``Foo._native.native_decide.ax_1_1``) are exactly the ones that
    trigger this wrap, so iterating line-by-line silently dropped them
    (#8738, found on ``knot_lean/Knots.Invariant:1054`` post-#8731).
    ``re.finditer`` on the full output lets ``[^\\]]*`` span newlines, and
    the per-name ``.strip()`` absorbs the continuation indentation.

    The match stays anchored on the literal colon (``axioms:``) -- the
    previous no-colon regex ``r"depends on axioms \\[([^\\]]*)\\]"``
    matched only the test fixture and never real Lean output, so the gate
    silently returned ``[]`` on every healthy build (#8677). Fixed in
    PR #8681, anchored by ai-01's rebuild of ``knot_lean``
    (msg-20260728T165702).

    Module-level primitive since T2's P2 fix (#29828, Hermes review on
    #32060): the prover gate re-derives the axiom lists from the probe's
    window, so the extraction must be callable without a ``LeanVerifier``
    instance. ``LeanVerifier._extract_axioms`` is a thin delegate that
    keeps the historical call surface (class and instance) intact.
    """
    axioms = []
    for m in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", output):
        inner = m.group(1)
        if not inner.strip():
            continue
        for name in inner.split(","):
            name = name.strip().rstrip(".")
            if name:
                axioms.append(name)
    return list(set(axioms))


def forbidden_axioms(axioms, whitelist) -> list:
    """Names of ``axioms`` outside ``whitelist``, ``sorryAx`` excluded.

    This is the predicate ``check_axioms`` applies to the extracted names,
    offered as a pure function so a consumer can judge a REPORTED list with
    the organ's own rule instead of a re-implementation of it (#21947: the
    comparison is normalized on BOTH sides, so a decorated name is not a
    fresh axiom). ``sorryAx`` is not an axiom to whitelist: it is the
    transitive-sorry witness, reported separately as ``has_sorry``.
    """
    normalized_whitelist = {normalize_axiom_name(a) for a in (whitelist or [])}
    return [
        a for a in (axioms or [])
        if normalize_axiom_name(a) not in normalized_whitelist and a != "sorryAx"
    ]


def read_axiom_verdicts(read_window: str, whitelist) -> dict:
    """The axiom lists a ``#print axioms`` capture carries, organ-derived.

    ``read_window`` is the text AFTER ``AXIOM_PROBE_BEGIN`` in stdin mode,
    or the whole capture in witness-file mode -- exactly the text
    ``check_axioms`` parses. Returns ``axioms`` (as Lean printed them),
    ``forbidden`` (``forbidden_axioms``) and ``has_sorry``.

    An empty window carries no verdict at all: the three lists are empty.
    That is not a clean bill -- absence of evidence is the caller's
    business (the prover gate refuses on resolution, and ``check_axioms``
    fails closed on a markerless or verdict-free stdin run).
    """
    axioms = _extract_axiom_names(read_window or "")
    return {
        "axioms": axioms,
        "forbidden": forbidden_axioms(axioms, whitelist),
        "has_sorry": "sorryAx" in axioms,
    }


def _module_source_path(project: Path, module_name: str) -> Optional[Path]:
    """Resolve the ``.lean`` file for a dotted ``module_name`` under ``project``."""
    rel = Path(module_name.replace(".", "/") + ".lean")
    direct = project / rel
    if direct.exists():
        return direct
    # Nested lakes may root source trees one level below the lakefile; glob the
    # basename as a fallback rather than walking every directory.
    for hit in project.rglob(rel.name):
        if hit.is_file():
            return hit
    return None


def _module_olean_path(project: Path, module_name: str) -> Path:
    """Where ``lake build`` would write ``module_name``'s olean (#29546).

    Un fichier temoin vit parfois HORS des globs de la lib (``Check.lean`` des
    lacs ``kls`` et ``sensitivity``) : il n'a alors pas d'olean, et
    ``import <module>`` ne resout rien. Ce chemin dit lequel des deux cas on a.
    """
    return (project / ".lake" / "build" / "lib" / "lean"
            / (module_name.replace(".", "/") + ".olean"))


def _enumerate_module_declarations(project: Path, module_name: str) -> List[str]:
    """Return fully-qualified declaration names declared in ``module_name``.

    Parses the module source, tracking ``namespace``/``end`` blocks so each
    declaration is qualified by its enclosing namespace(s). ``instance`` and
    ``example`` (which may be anonymous) are intentionally excluded. Returns an
    empty list when the source file cannot be located -- callers MUST treat that
    as "gate cannot run" (fail-loud for the CI gate), never as "gate passed".

    Two correctness fixes (#8722):

    * **Comments are stripped first** via ``strip_lean_comments`` (the same
      helper ``count_real_sorries`` uses). Docstring prose beginning at column 0
      with ``theorem``/``lemma``/``def`` (e.g. ``/- lemma statement working for
      *any* ... -/``) is no longer enumerated as a phantom declaration, which
      produced ``#print axioms <unknown>`` errors that failed the whole module.

    * **Names are always qualified by the namespace stack.** A dotted name
      (``def Knot.crossingNumber``) declared inside ``namespace Knots`` is
      ``Knots.Knot.crossingNumber`` in Lean 4 -- a dotted source name is NOT
      already absolute. The only absolute prefix is ``_root_.``, which is
      stripped so the emitted name is the true root-qualified identifier.

    * **``end`` pops only on a name match** (#8722). ``namespace`` is the only
      construct pushed, but ``end`` closes others (``section``); an unmatched
      ``end`` used to pop anyway and under-qualify the whole rest of the file.
      Live instance: ``SocialChoice/social_choice_core_lean/SocialChoice/Voting.lean`` opens
      ``namespace SocialChoice`` (l.36) then ``section SinglePeaked`` (l.177);
      ``end SinglePeaked`` (l.513) emptied the stack, so ``section BanksSet``
      (l.661+) and everything after it was emitted unqualified.

    * **``private`` declarations are skipped** (#8722). Lean 4 mangles a private
      name to ``_private.<Module>.<hash>.<name>``, so its source name is not a
      resolvable constant; emitting it fails the whole module. Their axioms are
      still counted, transitively, via the public declarations that use them.
      Live instance: ``Knots.Invariant`` (``mem_set_fwd``, ``mem_drop_out``,
      ``mem_set_self``).
    """
    src = _module_source_path(project, module_name)
    if src is None:
        return []
    text = _get_strip_lean_comments()(
        src.read_text(encoding="utf-8", errors="replace")
    )
    ns_stack: List[str] = []
    decls: List[str] = []
    for line in text.splitlines():
        m_open = _NS_OPEN_RE.match(line)
        if m_open:
            ns_stack.append(m_open.group("ns"))
            continue
        m_close = _NS_CLOSE_RE.match(line)
        if m_close:
            # Pop only when the ``end`` names the namespace actually on top
            # (#8722). ``namespace`` is the ONLY construct we push, but ``end``
            # closes several others -- ``section Foo``, and any ``end`` that
            # survives comment stripping. Popping unconditionally lets one such
            # line unbalance the stack, and every declaration after it is
            # emitted under-qualified: on ``namespace Outer / namespace Inner``,
            # a stray ``end Other`` turned ``Outer.Inner.still_inner`` into
            # ``Outer.still_inner``, which ``#print axioms`` reports as an
            # unknown constant -- failing the whole module for a typo.
            if ns_stack and ns_stack[-1] == m_close.group("ns"):
                ns_stack.pop()
            continue
        m = _DECL_HEAD_RE.match(line)
        if m:
            if "private" in m.group("mods"):
                # A ``private`` declaration is NOT addressable by its source name
                # (#8722). Lean 4 mangles it to ``_private.<Module>.<hash>.<name>``,
                # so ``#print axioms Knots.mem_set_fwd`` answers ``unknown
                # constant`` and takes the WHOLE module's verdict down with it --
                # observed on Knots.Invariant (mem_set_fwd / mem_drop_out /
                # mem_set_self), which reported ``build_failed_returncode_1``
                # while every public theorem in it had checked out fine.
                # Nothing is lost by skipping them: a private lemma reaches the
                # kernel only through the public theorems that use it, and those
                # are enumerated, so its axioms are still counted transitively.
                continue
            name = m.group("name")
            if name.startswith("_root_."):
                # ``_root_.`` is the ONLY absolute prefix in Lean 4: it escapes
                # the enclosing namespace. Strip it to emit the root identifier.
                decls.append(name[len("_root_."):])
            elif ns_stack:
                # A dotted source name is still nested in the namespace stack --
                # ``def Knot.crossingNumber`` in ``namespace Knots`` is
                # ``Knots.Knot.crossingNumber`` (#8722 cause 1).
                decls.append(".".join(ns_stack + [name]))
            else:
                decls.append(name)
    return decls


# Reasons an enumeration can come back empty. Only ONE of them means "this
# module has nothing to audit"; the others mean "the gate could not run", which
# must stay fail-loud (#8677). Conflating them is what capped axiom coverage at
# 2 lakes (see ``_classify_empty_enumeration`` below).
EMPTY_SOURCE_NOT_FOUND = "source_not_found"
EMPTY_DECLARATION_FREE = "declaration_free_module"
EMPTY_ALL_PRIVATE = "all_private_declarations"
EMPTY_SORRY_NO_DECLARATION = "sorry_without_declaration"
EMPTY_PARSE_GAP = "no_declarations_enumerated"

# A bare ``sorry`` token in comment-stripped source. Same notion as
# ``prover.lean_utils.count_real_sorries`` (strip comments, then match the bare
# word), inlined as a regex rather than imported: the CI gate loads this module
# on a bare ``setup-python`` runner and ``_get_strip_lean_comments`` is the one
# thing deliberately reached by path (see its comment). Two chars of prose --
# ``sorry`` inside ``/-- Tous les `sorry`s elimines -/`` -- must not trip it,
# which is why the check runs on the STRIPPED text.
_BARE_SORRY_RE = re.compile(r"(?<![A-Za-z0-9_])sorry(?![A-Za-z0-9_])")


def _classify_empty_enumeration(project: Path, module_name: str) -> str:
    """Say WHY ``_enumerate_module_declarations`` returned an empty list.

    ``#print axioms`` needs declaration names, so a module that yields none is
    unauditable -- but "unauditable" covers two opposite situations that the
    single ``no_declarations_enumerated`` error used to merge:

    * **The gate could not run.** Source missing, or the parser walked a source
      that visibly declares things and extracted nothing. Failing loud here is
      the whole point of #8677: a silent green on a parse gap is worse than a
      red, because it is indistinguishable from a real audit.
    * **The module declares nothing, by design.** Root aggregators
      (imports-only + docstring, the shape ``code-style.md`` already describes
      for ``Grothendieck.lean`` / ``CooperativeGames.lean`` / ``Finiteness.lean``),
      Mathlib cartography modules whose body is ``#check @...`` *commands*, and
      prose/exposition modules that only bind ``variable``. There is no
      declaration, therefore nothing that could depend on ``sorryAx`` and no
      axiom to whitelist. Failing on these is a false red.

    Measured impact of the conflation (ai-01, 2026-07-30, firsthand): of the 33
    modules in ``grothendieck_lean``, 30 audit clean (164 declarations,
    ``Classical.choice`` + ``propext`` + ``Quot.sound``, zero forbidden, zero
    ``sorryAx``) and 3 -- ``DirectImage``, ``MathlibMap``, ``SchemesTour`` --
    fail for having no declarations at all. The same shape exists in BOTH
    already-wired lakes (``knot_lean/Knots.lean``, ``conway_lean/Conway.lean``,
    ``conway_lean/Conway/MathlibMap.lean``), which is precisely why their
    ``target-modules`` inputs are hand-curated lists (5 of 14 modules for knot,
    2 for conway) rather than the lakefile glob. #8782 calls that gap a "vert
    hors-cible" and leaves the choice of what to gate as a coordinator design
    call -- but the choice was not really open: pointing the gate at a whole
    lake was impossible while declaration-free modules made it red.

    Distinguishing the cases reuses ``_DECL_HEAD_RE`` -- the same regex the
    enumerator matches on -- rather than a second keyword list, so the two
    notions of "is a declaration" cannot drift apart. ``EMPTY_PARSE_GAP`` is
    therefore unreachable while the two agree, and that is its purpose: it is
    the alarm that fires the day they stop agreeing.

    Returns one of ``EMPTY_SOURCE_NOT_FOUND``, ``EMPTY_DECLARATION_FREE``,
    ``EMPTY_ALL_PRIVATE``, ``EMPTY_SORRY_NO_DECLARATION``, ``EMPTY_PARSE_GAP``.
    """
    src = _module_source_path(project, module_name)
    if src is None:
        return EMPTY_SOURCE_NOT_FOUND
    text = _get_strip_lean_comments()(
        src.read_text(encoding="utf-8", errors="replace")
    )
    heads = [
        m for m in (_DECL_HEAD_RE.match(line) for line in text.splitlines()) if m
    ]
    if not heads:
        if _BARE_SORRY_RE.search(text):
            # No declaration, yet a live ``sorry`` in the source. The only shapes
            # that produce this are the ones the enumerator deliberately excludes
            # because they are anonymous: ``example : T := by sorry``, and macro
            # or ``#eval``-style bodies. ``#print axioms`` can never see them --
            # they define no constant for anything to depend on -- so passing
            # here would be a green over an unexamined ``sorry``, which is the
            # exact failure #8677 exists to prevent. Fail loud instead: the pass
            # below is then not merely *argued* to be sorry-proof, it is fenced.
            # (Live check, 2026-07-30: the three declaration-free Grothendieck
            # modules carry ``sorry`` only inside docstring prose -- "Tous les
            # `sorry`s elimines a la creation" -- which comment stripping removes
            # before this test, so none of them trips it.)
            return EMPTY_SORRY_NO_DECLARATION
        return EMPTY_DECLARATION_FREE
    if all("private" in m.group("mods") for m in heads):
        # Every declaration head was skipped as ``private``. NOT declaration-free:
        # the module has content, and a private lemma is reachable by the kernel
        # only through the public declarations that use it -- which, ``private``
        # being module-scoped, cannot live outside this module. So an all-private
        # module's axioms are genuinely unreachable by this gate. Kept fail-loud
        # and named distinctly so the log says which hole it is, instead of
        # blaming a parser that did its job.
        return EMPTY_ALL_PRIVATE
    return EMPTY_PARSE_GAP


# --------------------------------------------------------------------------
# Live `#print axioms` commands of a module source (#29362)
# --------------------------------------------------------------------------
#
# A command is neither a declaration head (`_DECL_HEAD_RE`) nor a `sorry`
# token (`_BARE_SORRY_RE`), so a build-witness file -- imports plus commands --
# enumerates to NOTHING and `check_axioms(module)` never runs what it carries.
# Measured on `differential_lean` (3 commands per sibling) and
# `differential_poincare_lean` (1), where the CI gate described the witness
# instead of executing it. The same hole exists for a command naming a
# declaration the module does not itself declare (an imported theorem):
# measured on `sensitivity`/`kls` (`Check`, 7 and 5 commands), `busybeaver` (4),
# `covering` (2) and `compression` (27 per sibling).
#
# Matched on the comment-STRIPPED text, like both regexes above: prose that
# quotes the command (`... (`#print axioms`)`) is not a command. A regex that
# anchored on the `#` alone would also catch `#print axioms` inside a docstring
# example -- stripping first is what keeps the two apart.
_PRINT_AXIOMS_CMD_RE = re.compile(
    r"^[ \t]*#print[ \t]+axioms[ \t]+(?P<name>" + _LEAN_ID + r")",
    re.MULTILINE,
)


def print_axioms_commands_in_text(text: str) -> List[str]:
    """Names passed to the live ``#print axioms`` commands of a Lean source.

    The text is comment-stripped here, so a docstring that quotes the
    command is not one. Names come back AS WRITTEN (a short name under an
    ``open`` stays short), in source order, without duplicates. Kept apart
    from ``print_axioms_commands`` so a caller that already holds the source
    (a drift census over a whole lake, a test) applies the SAME rule.
    """
    stripped = _get_strip_lean_comments()(text)
    names: List[str] = []
    for m in _PRINT_AXIOMS_CMD_RE.finditer(stripped):
        if m.group("name") not in names:
            names.append(m.group("name"))
    return names


def print_axioms_commands(project: Path, module_name: str) -> List[str]:
    """Names passed to the live ``#print axioms`` commands of ``module_name``.

    Returned AS WRITTEN in the source -- a short name under an ``open`` stays
    short. An unlocatable source yields ``[]``: "carries no command" is not a
    verdict on that module, the enumeration reports the gap through
    ``_classify_empty_enumeration``.
    """
    src = _module_source_path(project, module_name)
    if src is None:
        return []
    return print_axioms_commands_in_text(
        src.read_text(encoding="utf-8", errors="replace")
    )


def declarations_named_by_commands(
    commands: List[str], declarations: List[str]
) -> List[str]:
    """The subset of ``declarations`` that the ``commands`` name.

    A declaration ``d`` is named by a command ``c`` when ``c == d`` or when
    ``c`` is a dotted suffix of ``d`` (``d.endswith('.' + c)``): the command
    was written short under an ``open``, and the caller holds the qualified
    form -- the only one that resolves after a bare ``import <module>``, which
    does not carry the file's ``open`` scope. Order of ``declarations`` is
    preserved, so a manifest list keeps its reading order.
    """
    out: List[str] = []
    for decl in declarations:
        if any(decl == c or decl.endswith("." + c) for c in commands):
            out.append(decl)
    return out


# The name relation, in its own primitive (#29546, revue NanoClaw reserve P3).
# ``declarations_named_by_commands`` asks the SAME question from the SOURCE
# side (which commands does this module name?); this one asks it from the
# MEASUREMENT side (which declaration did Lean actually print a verdict for?).
# Both answers must agree, otherwise a pin is "carried" but never measured --
# the hole a file-mode probe opens, since the file runs as it is written and
# Lean prints a verdict only for the commands it REACHED.
def declaration_named_by(name: str, candidates: List[str]) -> bool:
    """Whether ``name`` denotes one of ``candidates``.

    Exact match, or either dotted suffix of the other (``a.endswith('.' + b)``
    in both directions). The source side needs one direction only -- the
    command is written short, the pin is qualified -- so
    ``declarations_named_by_commands`` keeps it. The measurement side needs
    both: Lean prints the RESOLVED name, which may be more qualified than the
    pin (a pin written short under an ``open``) or as qualified as the source
    wrote it. A one-direction relation would read a measured pin as
    unmeasured -- a FALSE RED on a healthy module, which is the one thing a
    guard must never do.
    """
    return any(name == c or name.endswith("." + c) or c.endswith("." + name)
               for c in candidates)


# The two HEALTHY shapes of a `#print axioms` verdict, with the declaration
# name captured. Measured firsthand on Lean 4.32.1 (WSL, 2026-12-09):
#
#     'KLS.thick_mono' does not depend on any axioms
#     'Classical.choice' depends on axioms: [Classical.choice]
#
# Three properties of the match, each one a hole it keeps closed:
#
#   - It stops at the OPENING bracket: a list longer than Lean's print
#     column WRAPS onto continuation lines that do not repeat the
#     ``'name' depends on axioms:`` prefix (measured on
#     ``knot_lean/Knots.Invariant``, #8738 -- the ``native_decide`` axiom
#     names). Requiring the closing ``]`` on the name's line would read a
#     measured pin as unmeasured: a FALSE RED on a healthy module.
#   - It is UNANCHORED at the start: the verdict line carries NO position
#     prefix today (the position belongs to the warnings,
#     ``Probe5.lean:3:17: warning: ...``), but a future spelling must not
#     turn a measured pin into an unmeasured one.
#   - It runs on the WHOLE capture with ``finditer``, not line by line --
#     the same reason ``_extract_axioms`` does (#8738).
#
# The same two shapes are recognised by ``_AXIOM_VERDICT_RE`` (the complement
# filter); this one carries the NAME, which is what the measurement side
# needs.
_AXIOM_NAMED_VERDICT_RE = re.compile(
    r"'(?P<name>[^'\n]+)'\s+"
    r"(?:depends on axioms:\s*\[|does not depend on any axioms)"
)


def axiom_verdict_names(raw_output: str) -> List[str]:
    """Names Lean printed a verdict for in a ``#print axioms`` capture.

    A verdict is the ONLY proof that a pinned command RAN: in the import
    probe the pin is injected as ``#print axioms <pin>``, so "carried" and
    "measured" are the same act; in the file probe (#29546) the file runs as
    written, and a command Lean never reached (a ``#exit`` above it, a
    command inside a multi-line string) leaves no line behind -- the capture
    then shows a hole that only the names can see.

    Names come back as Lean printed them, in order of appearance, without
    duplicates.
    """
    names: List[str] = []
    for m in _AXIOM_NAMED_VERDICT_RE.finditer(raw_output or ""):
        name = m.group("name")
        if name not in names:
            names.append(name)
    return names


class LeanVerifier:
    """Verify Lean 4 files using lake build with content-hash caching.

    Cache is class-level (shared across instances). Key = sha256 of ALL .lean
    files in the target module's directory. This means:
    - Same content → instant cache hit (no lake build)
    - Any .lean change → cache miss → fresh build
    - Cache survives across prover iterations and sessions
    """

    _cache: Dict[str, dict] = {}

    # Cumulative wall-clock seconds spent inside actual `lake build` subprocess
    # calls (cache hits never reach the builder, so they don't count). Class-level
    # so every verifier instance — including the latch-verifier the workflow
    # spins up — accrues to the SAME counter. The prover's wall-clock supervisor
    # reads this to credit build time back to the reasoning budget ("pause the
    # timer during builds", user mandate 2026-06-21): a long compile must not
    # eat the time the agents need to reason on hard nuts.
    _total_build_seconds: float = 0.0

    def __init__(self, project_dir: str = None, verbose: bool = False):
        self.project_dir = project_dir or os.getenv("LEAN_PROJECT_DIR")
        self.verbose = verbose
        self._lean_path = self._find_lean()
        self._cache_hits = 0
        self._cache_misses = 0

    def _find_lean(self) -> str:
        """Find lean/lake binary path."""
        elan_env = Path.home() / ".elan" / "env"
        if elan_env.exists():
            return str(elan_env.parent / "bin")
        return os.getenv("PATH", "")

    def verify_project_file(self, relative_path: str, force: bool = False) -> dict:
        """Verify a Lean file within the project using lake build.

        Results are cached by content hash of the target .lean file.
        Use force=True to bypass cache (after external changes).

        Args:
            relative_path: Path relative to project root (e.g. 'SocialChoice/Voting.lean')
            force: Skip cache and force a fresh build

        Returns:
            dict with 'success' (bool), 'errors' (str), 'raw_output' (str),
                     'cached' (bool), 'cache_key' (str)
        """
        if not self.project_dir:
            return {"success": False, "errors": "No project directory set", "raw_output": ""}

        project = Path(self.project_dir)
        # The prover derives project_dir as `<file>.parent.parent`, which is the
        # Lake root only for files directly under the top package (e.g.
        # `Conway/Nim.lean` -> root `conway_lean`). For files nested deeper (e.g.
        # `Conway/Life/HashlifeCorrectness.lean`) that yields `conway_lean/Conway`,
        # which holds no lakefile. Walk up to the real Lake root and re-root
        # `relative_path` with the directory names we passed (so the module name
        # resolves to `Conway.Life.HashlifeCorrectness`). Backward-compatible: a
        # project_dir that already holds the lakefile is used unchanged.
        if not _has_lakefile(project):
            cur = project
            prefix = []
            while cur != cur.parent and not _has_lakefile(cur):
                prefix.insert(0, cur.name)
                cur = cur.parent
            if _has_lakefile(cur):
                project = cur
                relative_path = "/".join(prefix + [relative_path])
            else:
                return {"success": False, "errors": f"Not a Lake project: {project}", "raw_output": ""}

        target_file = project / relative_path
        cache_key = self._compute_cache_key(target_file) if target_file.exists() else None

        if not force and cache_key and cache_key in LeanVerifier._cache:
            self._cache_hits += 1
            cached = LeanVerifier._cache[cache_key]
            cached["cached"] = True
            if self.verbose:
                print(f"[CACHE HIT] {relative_path} (key={cache_key[:12]}...)")
            return cached

        self._cache_misses += 1
        result = self._run_lake_build(project, relative_path)
        result["cached"] = False
        result["cache_key"] = cache_key

        # Un refus d'admission est transitoire, pas un verdict lié au contenu.
        if cache_key:
            if result.get("organ_refused"):
                LeanVerifier._cache.pop(cache_key, None)
            else:
                LeanVerifier._cache[cache_key] = result

        return result

    def _compute_cache_key(self, filepath: Path) -> str:
        """Compute cache key from file content hash."""
        content = filepath.read_text(encoding="utf-8", errors="replace")
        return hashlib.sha256(content.encode()).hexdigest()

    def _run_lake_build(self, project: Path, relative_path: str) -> dict:
        """Execute ``lake build`` for a module, sharing the on-disk cache.

        Migration #15666 : le build passe par l'organe confine
        ``scripts/lean/lean_exec.py`` (voir ``_organ_run``) — admission
        machine-wide, budget, kill-tree, backend epingle par lake ; le
        cwd est la racine du projet pour ecrire/lire le meme cache
        ``.lake/build/lib/<module>.olean`` que les builds manuels.

        Timeout defaults to 600s (increased from 300s). WSL builds via
        ``/mnt/c/`` suffer 9P/NTFS overhead (~10x slower than native), so a
        cold build can exceed the original 300s ceiling. See DEMO 35/36
        traces. Since #18432 the budget is parameterizable per lake / per
        run via ``$LEAN_LAKE_BUILD_TIMEOUT_S`` (see ``_lake_build_timeout_s``).
        On exhaustion the PARTIAL output captured before the kill decides
        the verdict: a real Lean error already emitted = confirmed failure
        (``wall_clock_exhausted`` forensic flag), no parseable error = the
        verdict-less UNKNOWN (``wall_clock_timeout`` marker) — a timeout
        without diagnostics is the ABSENCE of a verdict, not a negative one.
        """
        module_name = relative_path.replace("/", ".").replace("\\", ".")
        if module_name.endswith(".lean"):
            module_name = module_name[:-5]

        # #18432: capture the budget ONCE — la commande et le rapport de
        # timeout doivent citer la meme valeur (pas de second getenv,
        # pas de troncature).
        budget = _lake_build_timeout_s()

        # Migration #15666 (prioritaire) : le build est confie a l'organe
        # confine (admission + budget machine-wide, kill-tree). Le contrat
        # du client : rc = code enfant, -1 = timeout (sortie partielle dans
        # out/err — les fichiers de capture ont recu l'ecriture pre-kill,
        # equivalent du partial de l'ancien TimeoutExpired), -2 = organe
        # refuse/injoignable (raison dans err).
        start = time.time()
        rc, out, err = _organ_run(
            str(project), ["lake", "build", "-R", module_name], int(budget))
        duration = time.time() - start
        # Credit this compile against the prover's reasoning budget
        # (englobe l'admission de l'organe, ~ < 1 s).
        LeanVerifier._total_build_seconds += duration

        if rc == -1:
            # #18432: a wall-clock exhaustion is NOT by itself a compile
            # verdict. La capture partielle (fichiers pre-kill) peut deja
            # porter un diagnostic reel — errors win over UNKNOWN ; seul un
            # timeout sans erreur parsable est le verdict-less UNKNOWN.
            partial = (out or "") + "\n" + (err or "")
            partial_errors = self._extract_errors(partial)
            if partial_errors:
                return {
                    "success": False,
                    "errors": "\n".join(partial_errors),
                    "raw_output": partial,
                    # Forensic metadata only — NOT the UNKNOWN marker: a
                    # confirmed diagnostic outranks the wall-clock cut.
                    "wall_clock_exhausted": True,
                    "timeout_s": budget,
                }
            return {
                "success": False,
                "errors": (
                    f"lake build timed out ({budget:g}s wall-clock) — "
                    f"budget exhausted, NO compile verdict (#18432)"
                ),
                "raw_output": partial,
                "wall_clock_timeout": True,
                "timeout_s": budget,
            }
        if rc == -2:
            # Organe refuse (cap sature, telemetrie illisible...) ou
            # injoignable : echec visible, jamais de faux succes.
            return {
                "success": False,
                "errors": (
                    f"lean_exec refused build: {err or '(no reason)'} "
                    f"(See #15666)"
                ),
                "raw_output": out or "",
                "organ_refused": True,
                "organ_refused_reason": err or "(no reason)",
            }

        output = out + "\n" + err

        # Filter out the stale-config warning that lake emits when the
        # cached configuration is out of date — it is NOT a proof error.
        config_stale = "compiled configuration is invalid" in output
        if config_stale:
            output_lines = []
            for line in output.split("\n"):
                if "compiled configuration is invalid" not in line:
                    output_lines.append(line)
            output = "\n".join(output_lines)

        errors = self._extract_errors(output)

        # If lake itself failed (returncode != 0) but no parsed errors,
        # surface a synthetic error so callers don't think this was a
        # silent success — protects against the regression where missing
        # toolchain returned 0 errors and was treated as success.
        # Exception: if the only issue was a stale config (now fixed by
        # -R), and -R succeeded (returncode 0), this branch is skipped.
        if not errors and rc != 0 and not config_stale:
            errors = [
                f"lake exit={rc}; output: {output[:500] or '(empty)'}"
            ]

        return {
            "success": len(errors) == 0,
            "errors": "\n".join(errors),
            "raw_output": output,
            "build_time_s": round(duration, 1),
            "lake_cmd": "lean_exec",
        }

    @classmethod
    def invalidate(cls, filepath: str):
        """Remove cache entries that no longer match the file content."""
        path = Path(filepath)
        if not path.exists():
            return
        current_key = hashlib.sha256(path.read_text(encoding="utf-8", errors="replace").encode()).hexdigest()
        stale = [k for k in cls._cache if k != current_key]
        for k in stale:
            del cls._cache[k]

    @classmethod
    def cache_stats(cls) -> dict:
        """Return cache statistics."""
        return {
            "entries": len(cls._cache),
            "hits": sum(1 for _ in []),  # placeholder
        }

    @classmethod
    def clear_cache(cls):
        """Clear all cached build results."""
        cls._cache.clear()

    def verify(self, code: str) -> dict:
        """Verify standalone Lean code (writes to temp file in project).

        Args:
            code: Complete Lean source code to verify.

        Returns:
            dict with 'success', 'errors', 'backend'
        """
        if not self.project_dir:
            return {"success": False, "errors": "No project directory set", "backend": "lean_server"}

        project = Path(self.project_dir)
        tmp_file = project / "CooperativeGames" / "_TempVerify.lean"

        try:
            tmp_file.write_text(code, encoding="utf-8")
            result = self.verify_project_file("CooperativeGames/_TempVerify.lean")
            result["backend"] = "lean_server"
            return result
        finally:
            try:
                tmp_file.unlink()
            except OSError:
                pass

    def check_axioms(
        self,
        module_name: str,
        whitelist: list = None,
        fail_on_sorry: bool = False,
        timeout: int = 300,
        declarations: list = None,
        witness_declarations: list = None,
    ) -> dict:
        """Check axioms used by a module via ``#print axioms``.

        Level 3 verification: after build succeeds, check that no unexpected
        axioms (beyond the whitelist) are used, and -- when ``fail_on_sorry`` is
        set -- that no declaration transitively depends on ``sorryAx``.

        Two correctness gates (issue #8677, pr-review-discipline §B.3):

        * ``#print axioms`` is emitted per **declaration** (enumerated from the
          module source, namespace-qualified), not per module segment. The
          command expects a declaration name, so the previous
          ``module_name.split('.')[-1]`` form resolved nothing and made the gate
          green-blind.
        * ``sorryAx`` is the axiom that reveals a (possibly transitive) ``sorry``
          in the dependency chain -- the one piece of information a textual
          ``grep -c sorry`` can never see. The prover tracks sorry at Level 2 and
          intentionally tolerates ``sorryAx`` here, so ``fail_on_sorry=False``
          (the default) preserves that behaviour. The CI review gate passes
          ``fail_on_sorry=True`` so a transitive sorry fails integrity.

        Args:
            module_name: Dotted module name (e.g. 'Knots.Basic').
            whitelist: Allowed axiom names (default: classical + propext + funext
                + Quot).
            fail_on_sorry: When True, ``success`` is False if any declaration
                transitively depends on ``sorryAx``. Default False (prover
                behaviour -- sorry is tracked at Level 2, so Level 3 stays green
                on a parse gap to avoid flipping historical results).
            timeout: Seconds before elaborating the enumerated declarations
                against prebuilt oleans times out (passe en ``--timeout`` a
                l'organe confine, See #15666).
                Default 300: ``#print axioms`` elaborates each declaration, which
                on a cold Mathlib cache can exceed the previous hard-coded 60 s
                (issue #8677). Callers -- e.g. the CI review gate -- can raise it
                without re-editing this module.
            declarations: Optional pinned declaration list (namespace-qualified
                names). When given, enumeration is skipped entirely and ONLY
                these declarations are probed — a scoped check for callers that
                need the axioms of ONE target, not the whole module (#21298:
                ``verify_sorry_replacement`` probes the single declaration it
                just proved, so the file's other — workflow-legitimate —
                sorries never false-positive). Default None = enumerate the
                module as before.
            witness_declarations: Optional names probed IN ADDITION to the
                enumeration (#29362, the CI gate's manifest key
                `axiom-declarations`). The enumeration only ever sees what
                the module DECLARES, so a live `#print axioms <name>` command
                it carries is never run -- neither in a witness file that
                declares nothing, nor when the command names an imported
                theorem. Only the names THIS module's source names by such a
                command are probed (``print_axioms_commands`` +
                ``declarations_named_by_commands``); they are appended to the
                enumerated ones, skipping duplicates. Unlike ``declarations``
                this never REPLACES the enumeration: a module that declares
                keeps its full audit, and a name the module never carried is
                not probed on it (it would resolve against nothing and fail
                the module). A carried name that does not resolve makes
                ``lean --stdin`` exit non-zero -- fail-closed, like an
                enumerated ``unknown constant``. Default None. Rejected with
                ``declarations``: that argument already names exactly what to
                probe, an "addition" to a closed list has no meaning.

        Returns:
            dict with 'success', 'axioms', 'forbidden', 'has_sorry',
            'fail_on_sorry', 'declarations', 'enumerated', 'raw_output',
            'read_window'.
            With ``witness_declarations``, 'declarations' lists the enumerated
            names followed by the witness ones the enumeration did not already
            contain, and 'witness_declarations' lists the witness names this
            module's source carried (the caller's inert-pin detector).
            When the enumeration comes back empty, 'empty_reason' says which of
            the four cases it is (see ``_classify_empty_enumeration``); only
            ``declaration_free_module`` is a pass.

        Reading window (T2, #29828): the generated stdin snippet prints
        ``AXIOM_PROBE_BEGIN`` between its ``import`` and its first
        ``#print axioms``, and only the text after that marker is parsed --
        import-time warnings are not verdict text. A stdin run whose output
        carries no marker returns ``success=False`` with
        ``error='axiom_probe_marker_absent'``: the snippet never ran as
        written, so no verdict exists. The witness-file mode executes a
        caller-written file as-is and keeps the whole output as its window.
        A stdin run whose window carries no verdict line returns
        ``success=False`` with ``error='axiom_probe_no_verdict_line'``
        (P3 of the Hermes review on #32060): ``success=True`` with empty
        lists would be indistinguishable from a clean axiom-free proof,
        while nothing shows Lean reached the ``#print axioms`` commands.
        """
        if whitelist is None:
            whitelist = [
                "Classical.choice",
                "propext",
                "funext",
                "Quot.lift",
                "Quot.mk",
                # Quot.sound: the soundness axiom for quotients. Together with
                # Quot.lift / Quot.mk it is one of Lean's three quotient axioms,
                # and propext + funext both follow from it -- so any proof touching
                # quotient soundness (most of Mathlib) needs it. Listing two of
                # the three quotient axioms but omitting Quot.sound made the gate
                # forbid it and fail falsely (issue #8677).
                "Quot.sound",
            ]

        project = Path(self.project_dir)
        # Re-root to the Lake root the same way verify_project_file does, so the
        # import resolves against prebuilt oleans regardless of project_dir depth.
        if not _has_lakefile(project):
            root = _find_lake_root(project)
            if root is not None:
                project = root

        witness_carried: List[str] = []
        if declarations is not None:
            if witness_declarations:
                # `declarations` est une liste FERMEE : l'appelant a nomme
                # exactement quoi sonder (#21298). Un "supplement" a une liste
                # fermee n'a pas de sens, et l'ignorer en silence ferait
                # croire a une sonde qui n'a pas eu lieu.
                raise ValueError(
                    "witness_declarations ne se combine pas avec declarations : "
                    "declarations nomme deja exactement quoi sonder (#21298). "
                    "Pour sonder les commandes temoins EN PLUS de "
                    "l'enumeration, omettre declarations."
                )
            # Pinned list (#21298): caller-scoped check — skip both the module
            # enumeration and the empty-enumeration classification below (the
            # caller named what it wants probed; the module's OTHER
            # declarations, including its other sorries, are out of scope).
            declarations = list(declarations)
            if not declarations:
                # Pinned-empty: the caller scoped the check to nothing —
                # vacuously clean, not a parse gap to classify.
                return {
                    "success": True, "axioms": [], "forbidden": [],
                    "whitelist": whitelist, "has_sorry": False,
                    "fail_on_sorry": fail_on_sorry, "declarations": [],
                    "enumerated": False, "raw_output": "",
                }
        else:
            declarations = _enumerate_module_declarations(project, module_name)
            # Ce que le module DECLARE, avant l'ajout des pins temoins : la
            # bascule en mode fichier (ci-dessous) se decide sur ce seul
            # ensemble. Il faut le garder separe de `declarations`, qui garde
            # les pins.
            enumerated_declarations = list(declarations)
            if witness_declarations:
                # Commandes temoins de la source (#29362) : elles sont sondees
                # EN PLUS de l'enumeration, jamais a sa place, et seulement
                # celles que CE module nomme -- chaque sonde est
                # `import <module>`, un nom que le module n'importe pas ne
                # resoudrait rien. Une declaration temoin que l'enumeration
                # contient deja n'est pas dupliquee (deux `#print axioms`
                # identiques = deux verdicts pour un).
                witness_carried = declarations_named_by_commands(
                    print_axioms_commands(project, module_name),
                    list(witness_declarations),
                )
                seen = set(declarations)
                for witness in witness_carried:
                    if witness not in seen:
                        seen.add(witness)
                        declarations.append(witness)
        if not declarations:
            # An empty enumeration is not one situation but two (see
            # ``_classify_empty_enumeration``): the gate could not run, or the
            # module genuinely declares nothing. Only the first must fail.
            empty_reason = _classify_empty_enumeration(project, module_name)
            base = {
                "axioms": [],
                "forbidden": [],
                "whitelist": whitelist,
                # A sorry found in a source that declares nothing is reported the
                # same way a ``sorryAx`` in the axiom output is: flagged here,
                # fatal only under ``fail_on_sorry``. That is what the flag is
                # named for, and it keeps the prover path's historical green
                # (Level 2 tracks sorry textually) consistent between the two.
                "has_sorry": empty_reason == EMPTY_SORRY_NO_DECLARATION,
                "fail_on_sorry": fail_on_sorry,
                "declarations": [],
                "enumerated": False,
                "empty_reason": empty_reason,
                "witness_declarations": witness_carried,
                "raw_output": "",
            }
            if empty_reason == EMPTY_DECLARATION_FREE:
                # Nothing is declared, so nothing can depend on ``sorryAx`` and
                # there is no axiom to whitelist: the module is vacuously clean
                # on BOTH paths. This cannot mask a sorry -- the classifier
                # already routed any source carrying a live ``sorry`` token to
                # ``EMPTY_SORRY_NO_DECLARATION``, so reaching here means the
                # source has neither declarations nor sorries. It is the one
                # relaxation that does not dent the #8677 ratchet, and it is
                # what lets ``target-modules`` be a lakefile glob instead of a
                # hand-curated list that silently omits aggregators.
                return {**base, "success": True}
            # Prover path (fail_on_sorry=False): preserve historical green
            # behaviour (Level 2 tracks sorry separately) -- do NOT flip Level 3
            # on a source-parse gap. CI gate path (fail_on_sorry=True): fail
            # loud so the review gate is never green-blind (#8677). The error is
            # now the SPECIFIC reason, so a red says which hole it is.
            if fail_on_sorry:
                return {**base, "success": False, "error": empty_reason}
            return {**base, "success": True}

        # Un fichier temoin (`Check.lean` des lacs kls/sensitivity) est ecrit
        # POUR etre execute tel quel -- `lake env lean Check.lean`, comme le
        # fait le carnet -- et les lakefiles le laissent HORS des globs de la
        # lib : `lake build` ne le compile donc pas, et `import <module>` ne
        # resout rien (#29546, jambes kls_lean et sensitivity_lean rouges des
        # que leurs commandes ont ete epinglees : `build_failed_returncode_1`,
        # `<stdin>:1:0: error: unknown module prefix 'Check'`). La sonde
        # execute alors LE FICHIER : ses commandes `#print axioms` sont la
        # surface a gater, et le reste du fichier est l'affaire du lac.
        #
        # Trois conditions, toutes exigees (revue NanoClaw, reserve P3) :
        #
        #   1. le module PORTE des pins (sans pin, ce chemin n'a pas de sens) ;
        #   2. le module n'a pas d'olean (donc absent du graphe de build) --
        #      l'absence de l'olean est une INFERENCE, on l'asserte ;
        #   3. le module ne DECLARE rien (revue P3 : « le refuser quand
        #      `_enumerate_module_declarations` n'est pas vide »). Un module
        #      qui declare a un audit COMPLET a faire : la sonde `import` le
        #      sondait declaration par declaration, et le mode fichier
        #      supprimerait ces declarations de l'audit en silence (le
        #      fichier serait execute, mais ses declarations ne seraient plus
        #      sondees du tout -- aucun snippet ne partirait). Refuser le mode
        #      fichier ici rend ce silence IMPOSSIBLE : un module qui declare
        #      garde la sonde `import`, qui echoue bruyamment (`unknown module
        #      prefix`) si le module n'est pas construit. Les deux fichiers
        #      temoins de la flotte (kls, sensitivity) sont de ce cas :
        #      0 declaration chacun, mesure sur les sources de la tete.
        witness_probe_file = None
        if witness_carried and module_name and not enumerated_declarations:
            if not _module_olean_path(project, module_name).exists():
                witness_probe_file = _module_source_path(project, module_name)

        if witness_probe_file is not None:
            try:
                probe_rel = witness_probe_file.relative_to(project)
            except ValueError:  # source hors du lake (rglob fallback)
                probe_rel = witness_probe_file
            rc, out, err = _organ_run(
                str(project), ["lake", "env", "lean", str(probe_rel)],
                int(timeout),
            )
        else:
            # Migration #15666 (mode stdin) : le snippet passe par un fichier
            # branche sur l'entree standard de l'enfant confine — le pipe d'un
            # spawn confine herite mal sous Windows, un handle fichier jamais
            # (meme famille que la capture par fichiers de la mesure case 1).
            # T2 (#29828): the probe prints its own start marker between the
            # import and the first verdict command. Everything emitted before
            # the marker (import-time warnings) is outside the reading window.
            stdin_lines = [
                f"import {module_name}",
                f'#eval IO.println "{AXIOM_PROBE_BEGIN}"',
            ] + [
                f"#print axioms {decl}" for decl in declarations
            ]
            stdin_input = "\n".join(stdin_lines) + "\n"
            snippet_f = tempfile.NamedTemporaryFile(
                "w", delete=False, suffix=".lean", encoding="utf-8")
            snippet_f.write(stdin_input)
            snippet_f.close()
            try:
                rc, out, err = _organ_run(
                    str(project), ["lake", "env", "lean", "--stdin"],
                    int(timeout),
                    stdin_file=snippet_f.name,
                )
            finally:
                try:
                    Path(snippet_f.name).unlink()
                except OSError:
                    pass

        if rc == -1 or rc == -2:
            # Timeout ou organe refuse : echec visible, pas de verdict
            # d'integrite (un process mort ne valide JAMAIS rien, #8681).
            return {
                "success": False,
                "axioms": [],
                "forbidden": [],
                "whitelist": whitelist,
                "has_sorry": False,
                "fail_on_sorry": fail_on_sorry,
                "declarations": declarations,
                "enumerated": True,
                "error": (
                    "lean_exec timeout" if rc == -1
                    else f"lean_exec refused: {err or '(no reason)'}"
                ),
                "raw_output": out or "",
                "read_window": "",
                "witness_declarations": witness_carried,
                "witness_probe_file": (
                    str(witness_probe_file) if witness_probe_file else None),
                **({"organ_refused": True, "organ_refused_reason": err or "(no reason)"}
                   if rc == -2 else {}),
            }
        output = out + "\n" + err

        # Gate de build (trou #8681, ai-01 c.32) : si ``lean --stdin``
        # termine en echec (returncode != 0), la sortie ne contient pas
        # de lignes ``depends on axioms:`` -- ``_extract_axioms`` renvoie
        # alors ``[]`` et ``success`` tombe a ``True`` : un build MORT
        # validait l'integrite de preuve. Le garde ``no_declarations_enumerated``
        # ne couvre pas ce cas (l'enumeration lit le SOURCE, pas le build,
        # donc elle compte 37 declarations pendant que l'elaboration est
        # morte). On lit ``rc`` AVANT le parsing : un process
        # sortie-en-non-zero ne peut JAMAIS valider l'integrite.
        # T2 (#29828) : ce gate passe AVANT le gate de marqueur -- un build
        # mort doit rendre sa cause reelle (`build_failed_returncode_N`), pas
        # l'absence de marqueur qu'il entraine mecaniquement.
        if rc != 0:
            return {
                "success": False,
                "axioms": [],
                "forbidden": [],
                "whitelist": whitelist,
                "has_sorry": False,
                "fail_on_sorry": fail_on_sorry,
                "declarations": declarations,
                "enumerated": True,
                "raw_output": output,
                "witness_declarations": witness_carried,
                "witness_probe_file": (
                    str(witness_probe_file) if witness_probe_file else None),
                "error": f"build_failed_returncode_{rc}",
            }

        # T2 (#29828) : la lecture de la sortie ne commence qu'apres le marqueur
        # imprime par la sonde. En mode stdin le snippet genere le porte
        # toujours ; son absence veut dire que le snippet n'a pas tourne tel
        # qu'ecrit — pas de verdict, fail-closed. En mode fichier le fichier
        # est execute TEL QUEL : aucun marqueur ne peut y etre injecte sans le
        # reecrire, la fenetre reste la sortie entiere.
        read_window = output
        marker_seen = AXIOM_PROBE_BEGIN in output
        if witness_probe_file is None and not marker_seen:
            return {
                "success": False,
                "axioms": [],
                "forbidden": [],
                "whitelist": whitelist,
                "has_sorry": False,
                "fail_on_sorry": fail_on_sorry,
                "declarations": declarations,
                "enumerated": True,
                "raw_output": output,
                "read_window": "",
                "witness_declarations": witness_carried,
                "witness_probe_file": (
                    str(witness_probe_file) if witness_probe_file else None),
                "error": "axiom_probe_marker_absent",
            }
        if marker_seen:
            read_window = output.rsplit(AXIOM_PROBE_BEGIN, 1)[-1]

        if witness_probe_file is None and not axiom_verdict_names(read_window):
            # P3 of the Hermes review on #32060: a stdin run that exits 0,
            # prints the marker and then NO verdict line returned
            # ``success=True, axioms=[], forbidden=[]`` -- byte-identical to a
            # clean axiom-free proof. Nothing proves the snippet ran to the
            # end (Lean interrupts on ``#exit`` without failing the process),
            # so the lists describe a verdict nobody measured. Fail closed.
            # In FILE mode the shape is a separate concern, measured per pin
            # by the ``witness_unmeasured`` guard below (#29546).
            return {
                "success": False,
                "axioms": [],
                "forbidden": [],
                "whitelist": whitelist,
                "has_sorry": False,
                "fail_on_sorry": fail_on_sorry,
                "declarations": declarations,
                "enumerated": True,
                "raw_output": output,
                "read_window": read_window,
                "witness_declarations": witness_carried,
                "witness_probe_file": (
                    str(witness_probe_file) if witness_probe_file else None),
                "error": "axiom_probe_no_verdict_line",
            }

        lists = read_axiom_verdicts(read_window, whitelist)
        axioms = lists["axioms"]
        forbidden = lists["forbidden"]
        has_sorry = lists["has_sorry"]

        # Garde R1 (#29546, reserve P3 de la revue NanoClaw) : en mode fichier,
        # une pin portee n'est pas une pin mesuree. La sonde import injecte
        # chaque pin par son nom -- portee et mesuree sont la meme chose, et un
        # nom que `lean` ne resout pas fait sortir le process en non-zero
        # (fail-closed, garde rc ci-dessus). Le mode fichier, lui, execute le
        # fichier TEL QU'IL EST ECRIT : une commande que l'analyseur textuel
        # compte mais que Lean n'execute pas (un `#exit` au-dessus -- mesure
        # firsthand sur Lean 4.32.1 : `warning: using 'exit' to interrupt
        # Lean`, rc 0, AUCUNE ligne de verdict -- ou une commande couchee dans
        # une chaine multi-lignes) serait "portee", returncode 0, jamais
        # mesuree, VERTE. Chaque pin portee doit ici avoir un verdict dans la
        # capture -- une ligne saine dont le nom la nomme (relation exacte ou
        # suffixe pointe, celle de `declarations_named_by_commands`).
        witness_unmeasured: List[str] = []
        witness_measured: List[str] = list(witness_carried)
        if witness_probe_file is not None and witness_carried:
            verdict_names = axiom_verdict_names(output)
            witness_unmeasured = [
                pin for pin in witness_carried
                if not declaration_named_by(pin, verdict_names)
            ]
            witness_measured = [
                pin for pin in witness_carried if pin not in witness_unmeasured
            ]

        success = (len(forbidden) == 0
                   and not (fail_on_sorry and has_sorry)
                   and not witness_unmeasured)

        result = {
            "success": success,
            "axioms": axioms,
            "forbidden": forbidden,
            "whitelist": whitelist,
            "has_sorry": has_sorry,
            "fail_on_sorry": fail_on_sorry,
            "declarations": declarations,
            "enumerated": True,
            "raw_output": output,
            # T2 (#29828): the marker-windowed text the axiom lists were
            # parsed from. ``raw_output`` keeps the full capture for forensics;
            # a consumer that asks whether a declaration RESOLVED must read
            # this field, not the noise above the marker.
            "read_window": read_window,
            "witness_declarations": witness_carried,
            "witness_measured": witness_measured,
            "witness_probe_file": (
                str(witness_probe_file) if witness_probe_file else None),
        }
        if witness_unmeasured:
            # Une pin non mesuree n'est pas un verdict d'integrite : c'est un
            # trou de mesure. Le champ `error` dit la cause (le step l'imprime
            # et echoue la jambe), et les axioms restent dans le resultat --
            # la partie mesuree reste lisible, le FAIL vient du trou, pas d'un
            # axiome interdit.
            result["error"] = (
                f"witness_pin_unmeasured: {len(witness_unmeasured)}/"
                f"{len(witness_carried)} pinned witness command(s) carried "
                f"by the file have no verdict in its output -- Lean never "
                f"executed them (unmeasured: "
                f"{', '.join(witness_unmeasured)})"
            )
            result["witness_unmeasured"] = witness_unmeasured
        return result

    def search_lean(self, module_name: str, goal: str, tactic: str = "exact?") -> dict:
        """Search Mathlib using Lean's suggestion tactics (exact?, apply?, library_search).

        Writes a temporary snippet importing the module and applying the search tactic,
        then parses the output for suggested proof.

        Args:
            module_name: Dotted module name (e.g. 'SocialChoice.Voting')
            goal: The Lean goal expression to search for
            tactic: Search tactic to use ('exact?', 'apply?', or 'library_search')

        Returns:
            dict with 'success', 'suggestions' (list of found proofs), 'raw_output'
        """
        project = Path(self.project_dir)
        # The persistent verifier singleton is pinned to whatever project_dir the
        # first caller passed — for a nested file that is a too-deep dir with no
        # lakefile (e.g. `conway_lean/Conway`). `verify_project_file` re-roots per
        # call, so `search_lean` self-heals the same way. Walk up to the real Lake
        # root (no-op when project already holds a lakefile).
        if not _has_lakefile(project):
            root = _find_lake_root(project)
            if root is not None:
                project = root

        # Feed the search snippet to `lake env lean --stdin` — the same fast path
        # `verify_project_file`/`check_axioms` use. The prior implementation wrote a
        # temp module inside the source tree and ran `lake build <module>`, which
        # forces Lake to traverse the whole dependency graph (Mathlib) before
        # elaborating: on a heavy project that overruns the timeout and returns zero
        # suggestions every time (root cause of `actual_iterations: 0` on the P4/P5
        # traces). `lake env lean` sets LEAN_PATH from the build dir, so `import`
        # resolves against prebuilt oleans with no graph walk (~4 s vs 120 s here).
        snippet = (
            f"import {module_name}\n"
            f"example : {goal} := by\n"
            f"  {tactic}\n"
        )
        # Migration #15666 (mode stdin) : snippet par fichier branche sur
        # l'entree standard de l'enfant confine, comme check_axioms.
        snippet_f = tempfile.NamedTemporaryFile(
            "w", delete=False, suffix=".lean", encoding="utf-8")
        snippet_f.write(snippet)
        snippet_f.close()
        try:
            rc, out, err = _organ_run(
                str(project), ["lake", "env", "lean", "--stdin"], 120,
                stdin_file=snippet_f.name,
            )
        finally:
            try:
                Path(snippet_f.name).unlink()
            except OSError:
                pass
        if rc == -1 or rc == -2:
            return {
                "success": False,
                "suggestions": [],
                "error": (
                    "lean_exec timeout" if rc == -1
                    else f"lean_exec refused: {err or '(no reason)'}"
                ),
                "raw_output": out or "",
                **({"organ_refused": True, "organ_refused_reason": err or "(no reason)"}
                   if rc == -2 else {}),
            }
        output = out + "\n" + err
        suggestions = self._extract_suggestions(output, tactic)
        return {
            "success": len(suggestions) > 0,
            "suggestions": suggestions,
            "tactic_used": tactic,
            "goal": goal[:200],
            "raw_output": output[:1000],
        }

    @staticmethod
    def _extract_suggestions(output: str, tactic: str) -> list:
        """Extract proof suggestions from exact?/apply? output."""
        def _clean(s: str) -> str:
            # Drop a leading "[apply]"/"[exact]" tag Lean prepends to the tactic.
            s = s.strip()
            if s.startswith("[") and "]" in s:
                s = s[s.index("]") + 1:].strip()
            return s.rstrip(",").strip()

        suggestions = []
        lines = output.split("\n")
        for i, raw in enumerate(lines):
            line = raw.strip()
            if "Try this:" in line:
                after = line.split("Try this:")[-1].strip()
                if after:
                    suggestions.append({"tactic": _clean(after), "source": tactic})
                    continue
                # Two-line form: "Try this:" alone, tactic on the next non-empty,
                # non-diagnostic line (e.g. "  [apply] exact True.intro").
                for nxt in lines[i + 1:]:
                    n = nxt.strip()
                    if not n:
                        continue
                    if n.lower().startswith(("warning:", "error:")) or ": error:" in n:
                        break
                    suggestions.append({"tactic": _clean(n), "source": tactic})
                    break
            elif tactic in ("exact?", "apply?") and "error" not in line.lower():
                cand = _clean(line)
                if cand.startswith(("exact ", "apply ", "refine ")):
                    suggestions.append({"tactic": cand, "source": tactic})
        uniq = {}
        for s in suggestions:
            if s["tactic"]:
                uniq.setdefault(s["tactic"], s)
        return list(uniq.values())

    @staticmethod
    def _extract_axioms(output: str) -> list:
        """Historical entry point: delegate to ``_extract_axiom_names``.

        The extraction itself is the module-level primitive since T2's P2
        fix (#29828): the prover gate re-derives the lists from the probe
        window, and a ``LeanVerifier`` instance is not needed to parse text.
        Keeping this one-line facade preserves the class and instance call
        surfaces the tests exercise.
        """
        return _extract_axiom_names(output)

    @staticmethod
    def _extract_errors(output: str) -> list:
        """Extract error lines from lake build output.

        Alignment with ``prover.tools._parse_lean_errors`` (grain a-2, #6790):
        Lake emits errors in a **lake-prefix** format with ``error:`` at the
        START of the line -- ``error: <file>:<line>:<col>: <msg>`` -- which
        carries NO ``": error:"`` substring.  The bare substring gate alone
        missed that format, so the authority and the inline parser disagreed
        (``success`` flipped via exit code, but 0 parsed errors -> false
        negative).  Catch BOTH forms here.

        Diagnostic **classes** (#8694): current Lean 4 tags many diagnostics
        with a class between the keyword and the colon --
        ``<f>:<l>:<c>: error(lean.unknownIdentifier): Unknown identifier `x` ``.
        That form carries neither ``": error:"`` nor a leading ``"error:"``, so
        both literal gates skipped it and the SAME #6790 false negative came
        back through a new spelling.  Measured on a real broken build (2 errors
        emitted, 1 of each spelling): this function returned only the legacy
        one.  Match the marker **structurally** -- keyword, optional
        ``(<class>)``, colon -- rather than enumerating known spellings, which
        is what guarantees the next format silently reopens the hole.
        """
        errors = []
        for line in output.split("\n"):
            stripped = line.strip()
            if _ERROR_MARKER_RE.search(stripped):
                errors.append(stripped)
        return errors


# Number of trailing lines shown when a capture holds no diagnostic at all.
_DIAGNOSTIC_TAIL_LINES = 20


def select_diagnostic_lines(
    raw_output: str, limit: int = 12
) -> Tuple[List[str], bool, int]:
    """Pick the lines that name the CAUSE out of a failed Lean/Lake capture.

    Returns ``(lines, matched, omitted)``.  ``matched`` is ``True`` when at
    least one line carried a diagnostic marker, in which case ``lines`` holds
    up to ``limit`` of them and ``omitted`` counts the rest.  ``matched`` is
    ``False`` when the capture holds no diagnostic at all -- lake resolution
    failure, missing toolchain, a timeout kill -- and ``lines`` falls back to
    the last :data:`_DIAGNOSTIC_TAIL_LINES` lines.

    Why selection and not a tail slice (#10486).  :meth:`check_axioms` does not
    run ``lake build``: it feeds ``lean --stdin`` an ``import`` plus one
    ``#print axioms`` per declaration.  The reporting side of the axiom gate
    used to print ``raw_output[-20:]``, on the reasoning that Lean prints the
    failing declaration last -- true when the MODULE fails to build, false
    here.  Measured on ``galois_lean`` (537 declarations): the failure came
    from an early command, so the tail showed twenty healthy
    ``depends on axioms:`` lines and the CI log carried only
    ``build_failed_returncode_1``.  The name sat in the capture the runner
    already had, in the part nobody printed, and the worker was sent to
    reproduce a 4-minute Mathlib build to learn it.

    Delegates to :meth:`LeanVerifier._extract_errors` rather than re-matching
    the marker, so a new Lean spelling reaches every consumer at once -- the
    duplication-by-prose that reopened #6790 through a class-tagged
    diagnostic.  Pinned by ``tests/test_error_marker_contract.py``.
    """
    lines = (raw_output or "").strip().splitlines()
    hits = LeanVerifier._extract_errors("\n".join(lines))
    if hits:
        return hits[:limit], True, max(0, len(hits) - limit)
    return lines[-_DIAGNOSTIC_TAIL_LINES:], False, 0


# Healthy forms of a `#print axioms` response (one per declaration fed to
# `lean --stdin`). Used by :func:`axiom_lookup_anomalies` as the complement
# filter for the ``build_failed_returncode_*`` path (#10486, ai-01 c.1044).
_AXIOM_VERDICT_RE = re.compile(
    r"^'.*'\s+depends on axioms: \[.*\]$"
    r"|^'.*'\s+does not depend on any axioms$"
)


def axiom_lookup_anomalies(raw_output: str, limit: int = 50) -> List[str]:
    """Non-verdict lines in a ``#print axioms`` capture (complement filter).

    :meth:`LeanVerifier.check_axioms` feeds ``lean --stdin`` an ``import``
    plus one ``#print axioms <decl>`` per declaration. A healthy response is
    exactly two shapes::

        'Ns.decl' depends on axioms: [propext, Classical.choice, Quot.sound]
        'Ns.decl' does not depend on any axioms

    Anything else in the capture is the cause of the non-zero returncode -- an
    ``unknown constant``, a type error, a stack trace. This returns those lines
    (the COMPLEMENT of the healthy form), so a failed run prints the cause
    wherever it sits in the stream. A tail slice misses it: the error of
    command #7 of 537 sits near the top, the tail is twenty healthy verdicts.

    Returns ``[]`` on a healthy capture (every non-blank line is a verdict) --
    the signal that the failure left no trace in this capture (e.g. the process
    was killed before printing). Bulletproof by position, unlike
    marker-matching which an ``unknown constant`` (no ``error:`` prefix) slips
    past -- that is the gap :func:`select_diagnostic_lines` leaves open on this
    path. Bounded by ``limit`` so a catastrophically broken capture does not
    flood the log.
    """
    out: List[str] = []
    for line in (raw_output or "").splitlines():
        if not line.strip():
            continue
        if _AXIOM_VERDICT_RE.match(line):
            continue
        out.append(line)
        if len(out) >= limit:
            out.append(f"... (+more, truncated at {limit} lines)")
            break
    return out
