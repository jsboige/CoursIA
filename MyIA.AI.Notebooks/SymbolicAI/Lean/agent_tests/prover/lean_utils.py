"""Lean file utilities: sorry extraction, goal probing, sorry replacement verification."""

import re
import sys
from pathlib import Path
from typing import List, Optional, Sequence, Tuple

# --- How Lean spells the head of a declaration --------------------------------
#
# One alphabet for every reader of a declaration head: the scans below and the
# verdict gates (``p4_final_verify``). A declaration one of them can name is a
# declaration the other can name. It lives in this file, and not in a module of
# its own, because this file is loaded alone, by path (``lean_server`` on the
# bare runner of the axiom gate, ``python prover/lean_utils.py File.lean``).
#
# The alphabet is the lexer's own, not ``\w`` and not ASCII: ``isIdFirst`` and
# ``isIdRest`` in ``src/lean/Init/Meta/Defs.lean`` (Lean 4.33.0). An ASCII-only
# reading is not merely incomplete, it is silent: ``lemma ξ_sub_sq`` had no name
# for the verdict gate, and a sorry the gate cannot attribute was a sorry it did
# not control (#29847). ``λ``, ``Π`` and ``Σ`` are excluded because Lean excludes
# them: ``Σx`` is a binder, not a name.

# ``isLetterLike``: Greek without lambda, Pi and Sigma, Coptic, polytonic
# Greek, the letter-like block, mathematical script and double-struck letters,
# Latin-1 letters without the two operators, Latin Extended-A.
_LETTER_LIKE = (
    "\u03b1-\u03ba\u03bc-\u03c9"
    "\u0391-\u039f\u03a1\u03a2\u03a4-\u03a9"
    "\u03ca-\u03fb"
    "\u1f00-\u1ffe"
    "\u2100-\u214f"
    "\U0001d49c-\U0001d59f"
    "\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u00ff"
    "\u0100-\u017f"
)
# ``isSubScriptAlnum``.
_SUBSCRIPT = "\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"

NAME_FIRST = f"A-Za-z_{_LETTER_LIKE}"
NAME_REST = f"A-Za-z0-9_'!?{_LETTER_LIKE}{_SUBSCRIPT}"

# One component, plain or quoted (``«a b»``), then the dotted name. The dot
# belongs to the name only when a component follows it: in ``foo.{u}`` it
# opens the universe list.
NAME_PART = rf"(?:[{NAME_FIRST}][{NAME_REST}]*|«[^»\n]*»)"
NAME = rf"{NAME_PART}(?:\.{NAME_PART})*"

# Attribute lists on the keyword's own line, one level of nested brackets
# (``@[aesop safe [constructors]]``), then the modifiers of Lean's
# ``declModifiers`` in any order: an order Lean refuses is Lean's to report.
ATTRIBUTE = r"@\[(?:[^\[\]]|\[[^\[\]]*\])*\]"
ATTRIBUTES = rf"(?:{ATTRIBUTE}[ \t]*)*"
MODIFIERS = (
    r"(?:(?:private|public|protected|noncomputable|meta|partial|nonrec|"
    r"unsafe)[ \t]+)*"
)

_NAME_PART_RE = re.compile(NAME_PART)
_DECLARATION_HEADER_RE = re.compile(
    rf"^(?P<indent>\s*){ATTRIBUTES}{MODIFIERS}"
    rf"(?P<kind>theorem|lemma|def|abbrev|instance)\b"
    rf"\s*(?P<name>{NAME})?"
)
_NEXT_LINE_NAME_RE = re.compile(rf"\s*(?P<name>{NAME})")


def last_part(name: str) -> str:
    """The last component of ``name``, quotes kept: ``b`` in ``A.b``.

    A dot inside quotes does not separate (``A.«b.c»`` ends with ``«b.c»``).
    A text that holds no component is returned as it is.
    """
    parts = _NAME_PART_RE.findall(name)
    return parts[-1] if parts else name


def unquoted(part: str) -> str:
    """``part`` without its quotes: ``«Φ»`` and ``Φ`` are one name in Lean."""
    return part[1:-1] if part.startswith("«") else part


def name_tokens(text: str) -> frozenset:
    """Every name component written in ``text``, quotes removed.

    Components, not dotted names: ``n.good`` uses ``Nat.good`` and shows only
    ``good``. Keywords are in the result as well; the callers look up names
    of declarations, which a keyword cannot be.
    """
    return frozenset(unquoted(part) for part in _NAME_PART_RE.findall(text))


def declaration_header(lines, index: int):
    """``(indent, kind, name)`` of the header on ``lines[index]``, or ``None``.

    ``name`` is ``None`` for a declaration that has none on that line or the
    next: an anonymous ``instance``. Lean lets the name start the next line
    (``theorem`` alone, then ``    foo : …``), which is read as well.
    """
    match = _DECLARATION_HEADER_RE.match(lines[index])
    if match is None:
        return None
    name = match.group("name")
    if (name is None and index + 1 < len(lines)
            and not lines[index][match.end():].strip()):
        following = _NEXT_LINE_NAME_RE.match(lines[index + 1])
        name = following.group("name") if following else None
    return len(match.group("indent")), match.group("kind"), name


# Patterns marking an intentionally-honest sorry (theoretical impossibility,
# not a TODO). When any of these appear in the comments immediately above a
# sorry, the prover MUST refuse to attack it.
_HONEST_SORRY_PATTERNS = [
    r"\bFIXME\b",
    r"cannot\s+be\s+proved",
    r"unprovable",
    r"not\s+derivable",
    r"counter-?example",
    r"needs?\s+a?\s*stronger\s+hypothes",
    r"requires?\s+a?\s*stronger\s+hypothes",
    r"impossible\s+with",
    r"DO\s+NOT\s+TOUCH",
]
_HONEST_SORRY_RE = re.compile(
    "|".join(_HONEST_SORRY_PATTERNS), re.IGNORECASE,
)

_SORRY_TOKEN_RE = re.compile(r"\bsorry\b")


def _require_str(name: str, value, *, allow_empty: bool = False) -> str:
    """Boundary guard: reject None / non-str degenerate inputs (#7596-pattern, G.9).

    Converts OPAQUE TypeErrors (``Path(None)`` -> "expected str", ``len(None)`` ->
    "NoneType has no len") and AttributeErrors (``None.split()``) into clear
    ValueErrors naming the offending argument, so a prover workflow that
    forwards an agent-generated None filepath/content fails fast with a
    diagnosable message instead of an opaque stack trace. By default empty
    strings are rejected too (invalid for file paths / identifiers); pass
    ``allow_empty=True`` for content parameters where ``''`` is a legitimate
    input (an empty Lean file has 0 sorries).
    """
    if not isinstance(value, str):
        raise ValueError(f"{name}: expected str, got {type(value).__name__}")
    if not allow_empty and not value:
        raise ValueError(f"{name}: expected non-empty str, got empty string")
    return value


def _has_lakefile(p: Path) -> bool:
    """True if directory ``p`` holds a Lake manifest (lakefile.lean/.toml)."""
    return (p / "lakefile.lean").exists() or (p / "lakefile.toml").exists()


def resolve_lake_module(filepath) -> Tuple[str, str]:
    """Resolve the Lake project root and dotted module name for a ``.lean`` file.

    Walks up from the file's directory to the nearest directory holding a
    lakefile, then builds the import path from that root. For
    ``conway_lean/Conway/Life/HashlifeCorrectness.lean`` this returns
    ``(".../conway_lean", "Conway.Life.HashlifeCorrectness")``.

    The prover's legacy assumption (``project_dir = <file>.parent.parent`` and
    ``module = <subdir>.<stem>``) only holds for files directly under the top
    package (e.g. ``Conway/Nim.lean``); it breaks for deeper files, yielding a
    project dir with no lakefile and a module name missing its package prefix.
    This helper replaces that assumption. If no lakefile is found on the way up,
    it falls back to the legacy depth-2 derivation so callers keep working on
    non-Lake or oddly-laid-out trees.
    """
    filepath = _require_str("filepath", filepath)
    p = Path(filepath).resolve()
    stem = p.stem
    cur = p.parent
    prefix = []
    while cur != cur.parent and not _has_lakefile(cur):
        prefix.insert(0, cur.name)
        cur = cur.parent
    if _has_lakefile(cur):
        return str(cur), ".".join(prefix + [stem])
    # Fallback: legacy depth-2 assumption (no lakefile found).
    return str(p.parent.parent), f"{p.parent.name}.{stem}"


def probe_relative_path(filepath, project_dir, tmp_name: str) -> str:
    """Path of a sibling probe file (e.g. ``_GoalExtract.lean``) relative to the
    RESOLVED Lake root — depth-agnostic.

    The legacy ``<subdir>/<tmp_name>`` form missed the package prefix for nested
    files (``Conway/Life/...``): lake then built a non-existent path and the
    probe silently no-op'd. Fixing ``project_dir`` via ``resolve_lake_module`` is
    NOT enough — ``verify_project_file`` only re-roots ``relative_path`` when the
    given root lacks a lakefile, which ``resolve_lake_module`` now prevents, so
    the path must be correct at derivation. Falls back to the legacy form when the
    probe sits outside the resolved root (non-Lake / oddly-laid-out trees)."""
    filepath = _require_str("filepath", filepath)
    project_dir = _require_str("project_dir", project_dir)
    tmp_name = _require_str("tmp_name", tmp_name)
    tmp_path = Path(filepath).parent / tmp_name
    try:
        return tmp_path.resolve().relative_to(Path(project_dir).resolve()).as_posix()
    except ValueError:
        return f"{Path(filepath).parent.name}/{tmp_name}"


def sweep_execution_leftovers(target, keep_sandboxes: bool = False) -> list:
    """C4 (#1453 calibration forensic, po-2024 2026-09-19): remove the
    execution leftovers a run leaves next to its target when an early-exit
    path skips the in-place cleanup.

    Measured founders (calibration passes on DEMOS 45/41/52): the GoalExtract
    probe ``_GoalExtract.lean`` (written next to the target by
    ``is_true_placeholder_goal`` / ``get_goal_state``) and the
    SizeGuard snapshots ``<target>.<random>.sandbox`` (``tempfile.mkstemp``)
    survived runs the launcher considered complete — untracked files the
    operator had to remove by hand. The launcher's ``finally`` calls this so
    the sweep runs on every exit path, under the tree lock.

    Scope is deliberately narrow: only the sibling probe of THIS target and
    sandboxes whose name is anchored on THIS target's filename — never a
    blind ``*.sandbox`` glob over the directory (a sibling target's sandbox
    may be another crash's evidence).

    ``keep_sandboxes=True`` keeps the ``.sandbox`` copies (a harness crash is
    propagating: the snapshots are the crash investigator's evidence, cf
    SizeGuard.snapshot docstring) while still removing the probe — a stale
    ``_GoalExtract.lean`` is always garbage, it is regenerated per call.

    Returns the list of removed paths (empty when nothing leaked). Never
    raises: a cleanup failure is reported on stderr and swallowed — the
    launcher's ``finally`` must not mask the run result or the restore error
    that precedes it.
    """
    target = Path(_require_str("target", target))
    removed = []
    probe = target.parent / "_GoalExtract.lean"
    candidates = [probe]
    if not keep_sandboxes:
        candidates.extend(sorted(target.parent.glob(f"{target.name}.*.sandbox")))
    for leftover in candidates:
        try:
            if leftover.is_file():
                leftover.unlink()
                removed.append(leftover)
        except OSError as exc:
            print(
                f"  [LEFTOVER-SWEEP] could not remove {leftover}: {exc}",
                file=sys.stderr,
            )
    if removed:
        kind = "probe+sandbox" if len(removed) > 1 else "leftover"
        print(
            f"  [LEFTOVER-SWEEP] removed {len(removed)} {kind}(s) next to "
            f"{target.name}"
            + (" (sandboxes kept: crash evidence)" if keep_sandboxes else "")
        )
    return removed


def _scan_without_comments(content: str, *, keep_newlines: bool) -> str:
    """The one comment scanner behind ``strip_lean_comments`` and
    ``find_real_sorry_lines``.

    ``keep_newlines=False`` compacts a block comment away entirely (the
    historical output of ``strip_lean_comments``). ``keep_newlines=True``
    keeps every newline of the input, so the result has the same line
    numbers as the source: that is what lets a line-addressed caller find
    real ``sorry`` tokens without re-deriving the nested-comment state
    machine (two copies would drift the way the two error parsers of #6790
    did).
    """
    out = []
    i, n, depth = 0, len(content), 0
    while i < n:
        two = content[i:i + 2]
        if depth == 0 and two == "--":
            # line comment: skip to end of line (keep the newline)
            j = content.find("\n", i)
            i = n if j < 0 else j
            continue
        if two == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and two == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(content[i])
        elif keep_newlines and content[i] == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def strip_lean_comments(content: str) -> str:
    """Strip Lean line comments (``--``) and nested block comments (``/- -/``).

    Character-level scan: handles nested block comments (Lean allows them).
    No string-literal awareness — Lean proofs virtually never contain the
    token ``sorry`` inside a string literal, and over-stripping there cannot
    create a false token.
    """
    content = _require_str("content", content, allow_empty=True)
    return _scan_without_comments(content, keep_newlines=False)


def find_real_sorry_lines(content: str) -> list[int]:
    """1-based numbers of the lines holding at least one REAL ``sorry`` token.

    Line-addressed twin of ``count_real_sorries`` (#1453, passe 30, defaut
    D10): same comment scanner, same word-bounded token, so what an agent is
    pointed at and what the success gates count cannot disagree.

    ``TacticTools.file_find_sorry_lines`` used to test the bare substring
    ``"sorry" in line``: on ``RepeatedGames/Panel.lean`` it reported 3 sorry
    lines for 1 real token, two of them docstring prose, and the agent aimed
    ``file_replace_sorry`` at prose.

    A line comment or a block comment mentioning ``sorry`` is never a match;
    ``exact sorry``, ``:= sorry``, a bare ``sorry`` and ``sorry -- note``
    are. Two tokens on one line give one entry.
    """
    content = _require_str("content", content, allow_empty=True)
    code = _scan_without_comments(content, keep_newlines=True)
    return [
        number
        for number, line in enumerate(code.split("\n"), start=1)
        if _SORRY_TOKEN_RE.search(line)
    ]


def count_real_sorries(content: str) -> int:
    """Count REAL ``sorry`` tokens: comment-stripped, word-bounded (FX-6 #1453).

    ``content.count("sorry")`` — used historically across the harness — # FX-7-ALLOW: historical
    over-counts by including prose mentions in comments/docstrings (observed
    x4+ inflation: HashlifeCorrectness reported 33 where 4 were real) and
    misses nothing real: after stripping ``--`` line comments and nested
    ``/- -/`` blocks, the word-bounded token catches every real form
    (``exact sorry``, ``:= sorry``, bare ``sorry``, ``sorry -- comment``).

    Used everywhere a sorry tally is needed (FX-7, #1453): success gates,
    snapshot counters in tools.py, and run_prover_bg reporting all call this
    so their deltas stay consistent — the legacy substring counter was retired
    repo-wide in one pass to avoid mixed-counter drift. The line-addressed
    twin is ``find_real_sorry_lines``.
    """
    content = _require_str("content", content, allow_empty=True)
    return len(_SORRY_TOKEN_RE.findall(strip_lean_comments(content)))


_TOP_LEVEL_DECL_RE = re.compile(
    r"^(theorem|lemma|def|abbrev|instance|structure|inductive|class|"
    r"private|protected|partial|noncomputable|nonrec|unsafe|"
    r"namespace|end|section|open|"
    r"attribute|@\[|#eval|#check|#print|/--|/-|--|set_option)\b"
)

_NAMESPACE_RE = re.compile(rf"^namespace\s+({NAME})")
_NAMED_END_RE = re.compile(rf"^end\s+({NAME})")


def find_enclosing_declaration(lines, target_line):
    """Locate the declaration enclosing ``target_line`` (1-based) in ``lines``.

    Returns ``(name, kind, header_line, signature)`` — ``name``/``kind``/
    ``header_line`` are None when no enclosing declaration is found, and
    ``signature`` is the declaration's header text up to (excluding) the first
    ``:=``: the part of a declaration that a proof replacement cannot change.

    The enclosing declaration is the nearest ``theorem|lemma|def|abbrev|
    instance`` header ABOVE the target at a strictly smaller indentation
    (Lean convention: bodies are indented under their header); the target's
    own line counts when it IS the header (a one-line ``def P := sorry``).
    Anonymous ``instance :`` headers yield ``name=None``, and a found name is
    namespace-qualified (``Foo.bar``) so ``#print axioms`` resolves it. Used
    by the #21298 statement-sorry guard in ``verify_sorry_replacement``.
    """
    target_idx = min(max(int(target_line) - 1, 0), len(lines) - 1)
    target_indent = len(lines[target_idx]) - len(lines[target_idx].lstrip())
    for idx in range(target_idx, -1, -1):
        header = declaration_header(lines, idx)
        if header is None:
            continue
        indent, kind, name = header
        if indent >= target_indent and idx != target_idx:
            # Same-or-deeper indent above the target: a nested sibling
            # declaration, not the enclosing one.
            continue
        # Namespace-qualify for ``#print axioms`` (stage 2, #21298): track
        # column-0 namespace/end pairs above the header. A bare ``end`` that
        # actually closes a section can over-pop here — worst case the
        # qualified name does not resolve, the axiom probe comes back
        # inconclusive and stage 2 skips (no veto), never a false refusal.
        ns_stack = []
        for line in lines[:idx]:
            m_ns = _NAMESPACE_RE.match(line)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                continue
            m_end = _NAMED_END_RE.match(line)
            if m_end:
                if m_end.group(1) in ns_stack:
                    ns_stack.remove(m_end.group(1))
                continue
            if re.match(r"^end\s*$", line) and ns_stack:
                ns_stack.pop()
        if name and ns_stack:
            name = ".".join(ns_stack) + "." + name
        sig_parts = []
        for j in range(idx, min(idx + 60, len(lines))):
            # Bounded: real signatures never reach 60 lines of binders.
            line_j = strip_lean_comments(lines[j])
            if ":=" in line_j:
                sig_parts.append(line_j.split(":=", 1)[0])
                break
            if j > idx and _TOP_LEVEL_DECL_RE.match(lines[j]):
                break  # ran into the next construct without a ':='
            sig_parts.append(line_j)
        return name, kind, idx + 1, "\n".join(sig_parts).strip()
    return None, None, None, ""


# --- Lignes, commentaires et déclarations (#1453, passe 37) -------------------
#
# Lectures « adressées par ligne » de l'unique scanner de commentaires
# (``_scan_without_comments``) et de l'alphabet des têtes de déclaration, pour
# l'organe d'insertion ``TacticTools.file_insert_lines``. Passe 37 : cinq
# insertions déclarées closes étaient tombées dans la docstring du théorème
# visé (frontière après la ligne 511 de ``RepeatedGames/Folk.lean``, docstring
# des lignes 482 à 513) ; le build passait, rien n'avait été compilé.

# Deux caractères d'usage privé : ils n'ouvrent ni ne ferment un commentaire,
# une chaîne ou un nom, et n'apparaissent dans aucune source Lean.
_LINE_SENTINEL = "\ue000\ue001"


def code_lines(content: str) -> List[str]:
    """``content`` ligne par ligne, commentaires vidés, numéros de ligne gardés.

    La ligne d'indice ``i`` est celle de ``content.split("\\n")`` : un
    commentaire de bloc ou de ligne y devient blanc, le reste reste en place.
    C'est le texte où lire une tête de déclaration ou une commande
    ``namespace`` / ``section`` / ``end`` sans être trompé par une ligne de
    docstring qui commence par ``theorem``.
    """
    content = _require_str("content", content, allow_empty=True)
    return _scan_without_comments(content, keep_newlines=True).split("\n")


def line_starts_in_comment(content: str) -> List[bool]:
    """Pour chaque ligne de ``content`` : commence-t-elle dans un commentaire de bloc ?

    Une docstring ``/-- … -/`` est un commentaire de bloc. La valeur à l'indice
    ``k`` dit si la frontière APRÈS la ligne ``k`` (numérotation à partir de 1,
    l'argument ``after_line`` de l'organe d'insertion) est à l'intérieur d'un
    commentaire : ``True`` et rien de ce qu'on y insère ne sera compilé. La
    ligne qui porte l'ouvreur commence dehors (elle vaut ``False``), celle
    qui porte le fermeur dedans.

    Mesure et non réimplémentation : chaque ligne reçoit en préfixe un
    sentinelle, le scanner unique est lancé une fois, et une ligne du résultat
    qui ne commence plus par la sentinelle a été ouverte dans un commentaire.
    L'aveuglise du scanner aux chaînes de caractères est héritée (voir
    ``strip_lean_comments``).
    """
    content = _require_str("content", content, allow_empty=True)
    marked = "\n".join(_LINE_SENTINEL + line for line in content.split("\n"))
    code = _scan_without_comments(marked, keep_newlines=True)
    return [not line.startswith(_LINE_SENTINEL) for line in code.split("\n")]


# Portée d'un ``namespace`` : ``A``, ``A.B`` ou ``A :: B``.
_SCOPE_PATH = rf"{NAME}(?:\s*(?:::|\.)\s*{NAME})*"
_NAMESPACE_OPEN_RE = re.compile(rf"^namespace\s+(?P<path>{_SCOPE_PATH})")
_SECTION_OPEN_RE = re.compile(rf"^(?:noncomputable\s+)?section\b\s*(?P<name>{NAME})?")
_SCOPE_END_RE = re.compile(r"^end\b(?P<rest>.*)$")

# Têtes de déclaration qui nomment une constante et que
# ``declaration_header`` ne lit pas (types, axiomatiques).
_TYPE_LIKE_HEADER_RE = re.compile(
    rf"^(?P<indent>\s*){ATTRIBUTES}{MODIFIERS}"
    rf"(?P<kind>structure|inductive|class|axiom|opaque|constant)\b"
    rf"\s*(?P<name>{NAME})?"
)


def _step_scope_stack(stack: List[Tuple[bool, str]], line: str) -> None:
    """Met à jour la pile des portées ouvertes (commande de colonne 0 ``line``).

    Une entrée vaut ``(est_un_namespace, nom)``. Un ``namespace`` empile ses
    composants ; une ``section`` s'empile aussi, nommée ou non (une ``section``
    anonyme porte le nom vide), pour que le ``end`` qui la referme ne dépile pas
    le namespace qui l'entoure ; ``end`` seul dépile la dernière portée ouverte ;
    ``end S`` dépile jusqu'à ``S`` comprise ; ``end A B`` ferme chacune des
    portées nommées. Seules les commandes de colonne 0 comptent : un ``end`` ou
    un ``section`` indenté est une tactique dans une preuve.
    """
    match = _NAMESPACE_OPEN_RE.match(line)
    if match:
        stack.extend((True, unquoted(part))
                     for part in _NAME_PART_RE.findall(match.group("path")))
        return
    match = _SECTION_OPEN_RE.match(line)
    if match:
        name = match.group("name")
        stack.append((False, unquoted(name) if name else ""))
        return
    match = _SCOPE_END_RE.match(line)
    if match:
        targets = _NAME_PART_RE.findall(match.group("rest"))
        if not targets:
            if stack:
                stack.pop()
            return
        for part in targets:
            target = unquoted(part)
            if any(name == target for _is_ns, name in stack):
                while stack and stack.pop()[1] != target:
                    pass


def _scope_stack_before(code: List[str], index: int) -> List[Tuple[bool, str]]:
    stack: List[Tuple[bool, str]] = []
    for position in range(min(max(index, 0), len(code))):
        _step_scope_stack(stack, code[position])
    return stack


def namespace_stack_before(code: List[str], index: int) -> List[str]:
    """Espaces de noms ouverts à la frontière avant ``code[index]``.

    ``code`` vient de ``code_lines``. Le résultat est la suite des composants
    de ``namespace`` non refermés : ``["RepeatedGames"]`` avant une déclaration
    écrite sous ``namespace RepeatedGames``. Les ``section`` ne changent pas
    les noms et n'y figurent pas.
    """
    return [name for is_ns, name in _scope_stack_before(code, index) if is_ns]


def block_declarations(block_code: List[str],
                       stack: Sequence[str]) -> List[Tuple[str, List[str]]]:
    """Noms qu'un bloc de lignes déclare : ``(nom écrit, espaces de noms alors ouverts)``.

    ``block_code`` est le bloc lu par ``code_lines`` et ``stack`` la valeur de
    ``namespace_stack_before`` pour le fichier au point d'insertion. Le nom
    qualifié d'une entrée vaut ``".".join([*espaces, nom])``. Les ``namespace``
    et ``end`` du bloc sont suivis : un nom déclaré sous ``namespace Foo``
    ouvert par le bloc porte ``Foo``. Une ``instance`` anonyme ne déclare
    rien qu'un ``#check`` puisse nommer et n'apparaît pas ; un ``have``, une
    tactique, une ligne de preuve non plus.
    """
    scopes: List[Tuple[bool, str]] = [(True, name) for name in stack]
    declared: List[Tuple[str, List[str]]] = []
    for index, line in enumerate(block_code):
        _step_scope_stack(scopes, line)
        header = declaration_header(block_code, index)
        name = header[2] if header is not None else None
        if header is None:
            match = _TYPE_LIKE_HEADER_RE.match(line)
            name = match.group("name") if match is not None else None
        if name:
            declared.append((name, [entry for is_ns, entry in scopes if is_ns]))
    return declared


def nearest_declaration_name(code: List[str], index: int) -> Optional[str]:
    """Nom qualifié de la déclaration nommée la plus proche de ``code[index]``.

    Cherche d'abord au-dessus de la frontière ``index``, puis, si le fichier
    n'en a aucune avant, en dessous. C'est le témoin de la sonde
    d'environnement : cette déclaration est déjà dans le fichier, donc dans
    l'environnement si le fichier compile ; un ``#check`` qui ne la résout pas
    dénonce la lecture des espaces de noms, pas l'insertion. ``None`` si le
    fichier ne porte aucune déclaration nommée.
    """
    index = min(max(index, 0), len(code))

    def _qualified(position: int) -> Optional[str]:
        header = declaration_header(code, position)
        name = header[2] if header is not None else None
        if header is None:
            match = _TYPE_LIKE_HEADER_RE.match(code[position])
            name = match.group("name") if match is not None else None
        if not name:
            return None
        return ".".join([*namespace_stack_before(code, position), name])

    for position in range(index - 1, -1, -1):
        found = _qualified(position)
        if found is not None:
            return found
    for position in range(index, len(code)):
        found = _qualified(position)
        if found is not None:
            return found
    return None


def _statement_sorry_defs_in_signature(lines, signature, owner_name=None):
    """Same-file ``def``/``abbrev`` names referenced by ``signature`` whose
    body carries a real sorry — the DEMO 65 shape (#21298).

    Returns a list of ``{"name", "def_line"}`` dicts (1-based ``def_line``),
    file order. A definition whose body contains ``sorry`` makes any proof of
    a statement referencing it vain: the goal unfolds to ``sorryAx`` and any
    tactic closes it. ``owner_name`` (the signature's own declaration, short
    name) is excluded: a ``def``'s signature names itself, and replacing the
    sorry in THAT def is the correct attack, never a refusal. Only DIRECT
    references are caught here; transitive chains through sorry-free defs
    are the axiom stage's job in ``verify_sorry_replacement`` (stage 2).
    """
    if not signature:
        return []
    defs = {}
    for i in range(len(lines)):
        header = declaration_header(lines, i)
        if header and header[1] in ("def", "abbrev") and header[2]:
            defs.setdefault(unquoted(header[2]), i)
    if not defs:
        return []
    referenced = name_tokens(signature)
    offenders = []
    for def_name in sorted(referenced & set(defs), key=lambda n: defs[n]):
        if owner_name and def_name == owner_name:
            continue
        start = defs[def_name]
        body_parts = []
        seen_assign = False
        for j in range(start, len(lines)):
            clean = strip_lean_comments(lines[j])
            if j > start and _TOP_LEVEL_DECL_RE.match(lines[j]):
                break
            if not seen_assign:
                if ":=" in clean:
                    body_parts.append(clean.split(":=", 1)[1])
                    seen_assign = True
                continue
            body_parts.append(clean)
        if count_real_sorries("\n".join(body_parts)) > 0:
            offenders.append({"name": def_name, "def_line": start + 1})
    return offenders


def stub_theorem_proof(source: str, theorem_name: str) -> str:
    """Replace the proof of ``theorem_name`` with ``:= by sorry`` (calibration, #1453).

    Calibration targets are committed WITH their approved proof — that proof is
    the ground truth the prover must reproduce, not a state to preserve at
    runtime. This stubs the declaration body from its ``:=`` up to the next
    top-level construct, leaving the statement (signature) intact so the
    prover attacks exactly the declaration the DEMO config names.

    End-of-proof rule: the first non-blank line at column 0 after the ``:=``
    line (Lean convention: proof bodies are indented under ``:= by``). This
    also catches the ``/--`` docstring of the next declaration, so the stub
    never swallows a sibling's documentation.

    Raises ValueError when the declaration, its ``:=`` or its terminator is
    not found — a calibration run must fail loud rather than stub the wrong
    region and report a fake target.
    """
    source = _require_str("source", source, allow_empty=False)
    theorem_name = _require_str("theorem_name", theorem_name, allow_empty=False)
    lines = source.splitlines(keepends=True)

    decl_re = re.compile(
        r"^\s*(theorem|lemma|def|abbrev)\s+" + re.escape(theorem_name) + r"\b"
    )
    decl_idx = next(
        (i for i, ln in enumerate(lines) if decl_re.match(ln)), None
    )
    if decl_idx is None:
        raise ValueError(f"declaration {theorem_name!r} not found")

    arrow_idx = None
    arrow_col = None
    for j in range(decl_idx, len(lines)):
        if j > decl_idx and _TOP_LEVEL_DECL_RE.match(lines[j]):
            raise ValueError(
                f"no ':=' found in {theorem_name!r} before next declaration"
            )
        col = lines[j].find(":=")
        if col != -1:
            arrow_idx, arrow_col = j, col
            break
    if arrow_idx is None:
        raise ValueError(f"no ':=' found in {theorem_name!r}")

    end_idx = len(lines)
    for k in range(arrow_idx + 1, len(lines)):
        if re.match(r"\S", lines[k]):
            end_idx = k
            break

    stub_line = lines[arrow_idx][:arrow_col].rstrip() + " := by sorry\n"
    return "".join(lines[:arrow_idx] + [stub_line] + lines[end_idx:])


# Implicit-sorry detection (Epic #1500, c.1301+209):
#
# Tactic strategies like ``apply?`` / ``exact?`` / ``solve_by_elim`` fall back
# to an implicit ``sorry`` when they cannot find a proof. The compiled module
# still builds, but Lean emits a warning of the form:
#
#     warning: declaration uses 'sorry'
#
# This warning is NOT detected by ``count_real_sorries`` (which counts the
# textual token in source) — the source file genuinely contains no ``sorry``
# anymore, the proof was merely compiled as ``sorry`` by a failing tactic.
# Without this check, the prover reports success and the harness accepts a
# false positive (founding incident: BG2 GaleShapley L98, 2026-05-23).
#
# Two distinct patterns appear in Lean output:
#
# 1. ``declaration uses 'sorry'`` (Lake 4.x onwards — modern wording)
# 2. ``uses 'sorry'`` (older wording — kept as a fallback)
#
# Both are matched by a SINGLE regex with an optional ``declaration``
# prefix; this avoids double-counting when both patterns would match the
# same substring.
_IMPLICIT_SORRY_RE = re.compile(r"(?:declaration )?uses ['\"`]?sorry['\"`]?")


def count_implicit_sorries(build_output: Optional[str],
                           only_file: Optional[str] = None) -> int:
    """Count implicit-sorry warnings emitted by ``lake build`` (Epic #1500).

    A "real" sorry dropped by ``count_real_sorries`` is paired with an
    implicit sorry when the replacement tactic (typically ``apply?`` or
    ``exact?``) failed to find a proof and silently fell back to ``sorry``.
    Lean reports this through ``declaration uses 'sorry'`` (or the older
    ``uses 'sorry'``) warning.

    Args:
        build_output: Raw ``lake build`` output (stdout/stderr captured).
            ``None`` or empty string yields 0 (no build ran → no warning).
        only_file: Optional filename filter (#21298). Lake REPLAYS cached
            warnings from imported modules when rebuilding a probe — a
            warning-free probe importing a sorry-carrying module (legitimate
            in the multi-sorry workflow) would otherwise count those
            imports' warnings as its own. When given, only warning lines
            whose ``path:line:col:`` prefix mentions this filename
            (e.g. ``_SorryVerify.lean``) are counted.

    Returns:
        Number of ``(declaration )?uses 'sorry'`` warnings found. Each
        occurrence is counted once, regardless of which of the two wordings
        Lean emitted.

    Notes:
        Casing is matched case-sensitively: Lean emits ``declaration uses
        'sorry'`` in lowercase. The matching does NOT strip comments because
        Lake output is plain text, not Lean source.
    """
    if not build_output:
        return 0
    if only_file is None:
        return len(_IMPLICIT_SORRY_RE.findall(build_output))
    return sum(
        1 for line in build_output.split("\n")
        if only_file in line and _IMPLICIT_SORRY_RE.search(line)
    )


def count_sorries_combined(content: str, build_output: Optional[str]) -> int:
    """Combined count: REAL (textual) + IMPLICIT (build-warning) sorries.

    This is the function callers should use when a Lean build output is
    available — it is the only counter that catches ``apply?`` /
    ``exact?`` fallbacks (Epic #1500).

    Args:
        content: Source text of the Lean file.
        build_output: Raw ``lake build`` output (or ``None`` if no build ran).

    Returns:
        ``count_real_sorries(content) + count_implicit_sorries(build_output)``.
        When ``build_output`` is ``None`` or empty, the result equals
        ``count_real_sorries(content)`` (i.e. implicit count = 0).
    """
    return count_real_sorries(content) + count_implicit_sorries(build_output)


_DECL_START_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?"
    r"(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
    r"(?:theorem|lemma|def|instance|example|abbrev|structure|inductive|"
    r"class|opaque)\b"
)


def sorry_is_in_statement(content: str, sorry_line: int) -> bool:
    """True when the sorry at ``sorry_line`` sits INSIDE its declaration's
    statement — i.e. BEFORE the first ``:=`` of the enclosing declaration
    (FX-6b, #1453).

    Such a hole is a SPECIFICATION gap, not a proof obligation: "filling" it
    rewrites the theorem itself (founding incident: Reidemeister.lean L545,
    ``sorry -- ambient_isotopic k₁ k₂`` inside an Iff statement, rewritten
    to the RHS producing a vacuous X ↔ X). No prover run can honestly close
    it — the decision of WHAT the statement says belongs to a human.

    Deliberately conservative (never blocks a legitimate run):
    - sorry only inside a comment on the target line → False
    - no enclosing declaration found → False
    - no ``:=`` in the declaration (match-syntax ``| pat =>`` bodies)
      → False (a sorry in the TYPE of a match-syntax def is the accepted
      residual false-negative; none exists in the repo)
    - a ``:=`` inside a ``/- -/`` block comment or a default-value binder
      ``(h : T := v)`` before the real one → False (residual, documented)

    ``--`` line comments ARE stripped per-line before the structural scan.
    """
    content = _require_str("content", content, allow_empty=True)
    lines = content.split("\n")
    if not (1 <= sorry_line <= len(lines)):
        return False

    def _code(line: str) -> str:
        return line.split("--", 1)[0]

    m_sorry = _SORRY_TOKEN_RE.search(_code(lines[sorry_line - 1]))
    if m_sorry is None:
        return False

    decl_idx = None
    for i in range(sorry_line - 1, -1, -1):
        if _DECL_START_RE.match(_code(lines[i])):
            decl_idx = i
            break
    if decl_idx is None:
        return False

    for j in range(decl_idx, len(lines)):
        if j > decl_idx and _DECL_START_RE.match(_code(lines[j])):
            return False  # next declaration reached without any ':='
        col = _code(lines[j]).find(":=")
        if col >= 0:
            if j < sorry_line - 1:
                return False  # ':=' above the sorry line → sorry in the body
            if j == sorry_line - 1:
                return m_sorry.start() < col  # same line: position decides
            return True  # ':=' below the sorry line → sorry in the statement
    return False


# #12658 — DEF_BODY_SORRY: a sorry that IS the body of a definition-genre
# declaration. ``_DECL_START_RE`` above does not capture the genre keyword;
# this twin regex does, so the predicate can gate on def/abbrev/instance/
# structure/inductive/class while leaving theorem/lemma/example bodies alone.
_DECL_GENRE_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?"
    r"(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
    r"(theorem|lemma|def|instance|example|abbrev|structure|inductive|"
    r"class|opaque)\b"
)

_DEF_BODY_GENRES = frozenset(
    {"def", "abbrev", "instance", "structure", "inductive", "class"})

# Proof-local binders whose own ':=' can appear inside a def's body. A sorry
# governed by one of these is a sub-goal obligation (its type is given), not
# the definition's value: ``have h : P := by sorry`` must be spared.
_PROOF_BINDER_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?"
    r"(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(?:have|let|show|suffices|obtain)\b"
)


def sorry_is_def_body(content: str, sorry_line: int) -> bool:
    """True when the sorry at ``sorry_line`` is the BODY of a definition-genre
    declaration — def/abbrev/instance/structure/inductive/class — i.e. sits
    AFTER that declaration's ``:=`` (#12658).

    Filling such a hole is an act of DESIGN, not a proof: the body of
    ``def alexanderPolynomial (k : Knot) : AlexanderPoly := sorry`` IS the
    definition of the polynomial — replacing sorry with ``1`` does not prove
    anything, it silently DEFINES a different (false) object (the trefoil
    Delta function is t^2 - t + 1, not 1). No prover run can honestly close
    it: what a definition says belongs to a human.

    Body-form mirror of ``sorry_is_in_statement`` (FX-6b, #1453), which
    covers the statement side. Theorem/lemma/example bodies remain
    legitimate proof obligations.

    Deliberately conservative (never blocks a legitimate run):
    - sorry only inside a comment on the target line → False
    - no enclosing declaration found → False
    - enclosing genre is theorem/lemma/example/opaque → False
    - sorry BEFORE the ':=' (in the type/statement) → False (FX-6b domain)
    - no ':=' in the declaration (match-syntax ``| pat =>`` bodies) → False
      (same accepted residual as FX-6b; none in the repo)
    - the ':=' governing the sorry belongs to a proof binder
      (have/let/show/suffices/obtain — ``have h := by sorry`` inside a
      def's proof) → False (a sub-goal, a real obligation)
    - residual: a multi-line binder header whose ':=' lands on a
      continuation line (``have h :\\n  P := by\\n    sorry``) reads as a
      def-body catch; accepted false-positive, documented, none in the repo

    ``--`` line comments ARE stripped per-line before the structural scan.
    """
    content = _require_str("content", content, allow_empty=True)
    lines = content.split("\n")
    if not (1 <= sorry_line <= len(lines)):
        return False

    def _code(line: str) -> str:
        return line.split("--", 1)[0]

    m_sorry = _SORRY_TOKEN_RE.search(_code(lines[sorry_line - 1]))
    if m_sorry is None:
        return False

    decl_idx = None
    genre = None
    for i in range(sorry_line - 1, -1, -1):
        m_decl = _DECL_GENRE_RE.match(_code(lines[i]))
        if m_decl:
            decl_idx = i
            genre = m_decl.group(1)
            break
    if decl_idx is None or genre not in _DEF_BODY_GENRES:
        return False

    # Same line: a ':=' before the sorry governs it. One-liner definition
    # (``def f : T := sorry``) catches; a binder line (``have h := sorry``)
    # spares; a sorry BEFORE the ':=' is the statement side → FX-6b domain.
    same = _code(lines[sorry_line - 1]).find(":=")
    if same >= 0:
        if m_sorry.start() > same:
            return not _PROOF_BINDER_RE.match(_code(lines[sorry_line - 1]))
        return False

    # Below the header: the nearest ':=' at-or-above governs (bounded by the
    # declaration start). Binder line → sub-goal, spare. Anything else —
    # including a multi-line definition header — is the definition's own
    # ':=': the sorry is its body.
    for j in range(sorry_line - 2, decl_idx - 1, -1):
        code_j = _code(lines[j])
        if ":=" in code_j:
            return not _PROOF_BINDER_RE.match(code_j)
    return False  # no ':=' in the declaration (match syntax) → not body


# FX-5 (#1453) — TRUE_PLACEHOLDER_GOAL: refuse a sorry whose goal is the
# trivial Prop `True`. Such a goal is never a legitimate proof obligation
# (True is provable by `trivial` with zero content), so stubbing it with sorry
# is always a degenerate/vacuous case: a mutated statement (the founding
# Reidemeister replay, now upstream-blocked by FX-6b for the in-statement
# form) or a degenerate decomposition sub-goal. The downstream symptom —
# observed in the L545 replay (TacticAgent x13 "The task is already
# complete") — is the agent looping because there is nothing to prove.
# Refusing it upstream (mirror of FX-6b) saves the run.
#
# Conservative by design: `exact True.intro` closes a goal IFF its type is
# exactly `True`. Equality/Prop/Unit goals type-mismatch, so real theorems
# are never refused — PROVIDED the probe build actually elaborated the file.
# The probe's evidence is only as good as the build that produced it, so two
# infrastructure-failure shapes must never be read as "goal closed":
#   - FX-5b (#11380): failed build with EMPTY raw_output (timeout/crash);
#   - FX-5c (#1453, knot sweep 2026-08-21): NON-EMPTY output whose `error:`
#     lines carry no file position — corrupt package (mathlib reduced to a
#     bare `.git`, "could not resolve 'HEAD' to a commit"), unknown module,
#     dead lakefile fetch. Five Conway.lean targets were falsely refused as
#     TRUE_PLACEHOLDER on exactly this shape; absence of a numbered error is
#     not evidence of closure when the elaborator never ran.
# The broader "probe-closable by rfl/trivial" family is a riskier follow-up
# (rfl can close legitimate reflexive goals) and is NOT covered here.
_TRUE_PROBE = "exact True.intro"
_PROBE_LINE_TOL = 3
_PROBE_UNSOLVED_TOL = 25
# FX-5c: a lake/lean `error:` line with no `NN:NN:` file position anywhere
# in it is an infrastructure failure, not an elaboration verdict.
_UNPOSITIONED_ERROR_LINE_RE = re.compile(r"^\s*error:")
# FX-5d: any `error:` token, positioned or not — its absence from a failed
# build means the failure is not an elaboration verdict.
_ANY_ERROR_RE = re.compile(r"\berror:")

# --- Analyse des diagnostics Lean (D17, #1453 ; extraction #30914) ----
# Le bloc ci-dessous vient de ``tools.py`` : bornes des corps de
# diagnostic, fins de corps, et lecture d'une en-tete d'erreur.
# Canonical Lean/Lake error marker (#8694) -- kept byte-identical to
# ``LeanVerifier._ERROR_TOKEN`` (``agent_tests/lean_server.py``). Lean 4 spells
# a diagnostic either bare (``error:``) or tagged with a diagnostic class
# (``error(lean.unknownIdentifier):``); matching the SHAPE rather than the
# literals we happened to have seen is what stops a new Lean spelling from
# silently reopening the #6790 false negative. The two modules cannot share an
# import (``lean_server.py`` lives one directory up and is spec-loaded by
# ``prover/verifier.py``), so the agreement the docstrings claim is pinned by
# ``tests/test_error_marker_contract.py`` instead of left to prose.
_ERROR_TOKEN = r"error(?:\([^)]*\))?"

# D17 (#1453, passe 30). A Lean diagnostic continues on the lines that follow
# its header, and nothing in that body is optional for the agent: `unsolved
# goals` carries the goals, `Type mismatch` the two types, a `rewrite`
# failure the pattern, the target and the whole context -- after a BLANK line
# (measured on `lean` 4.36.0, see tests/test_error_marker_contract.py). The
# body ends at the next diagnostic of ANY severity, at a Lake status line
# (progress glyph, ``Build failed.``), or at the end of the output. It is
# bounded: one failed `aesop` can print every goal of its search tree.
_ERROR_BODY_MAX_LINES = 20
_ERROR_BODY_MAX_CHARS = 1500
# ``warning:``/``info:`` diagnostics in either positional shape. Not errors
# (they are never returned as entries), but each one ENDS the body of the
# error printed before it.
_OTHER_DIAGNOSTIC_RE = re.compile(
    r"\d+:\d+:\s*(?:warning|info)(?:\([^)]*\))?:"
    r"|^(?:warning|info)(?:\([^)]*\))?:"
)
# Lake's own status lines: job progress glyphs and the build verdict.
_LAKE_STATUS_RE = re.compile(
    r"^[✔✖⚠ℹ↳➔]\s|^Build (?:completed|failed)\b|^trace: "
)


def _match_lean_error_header(line: str) -> Optional[tuple]:
    """The error diagnostic starting on ``line``, else ``None``.

    Returns ``(line_number_or_None, text_after_the_marker)`` for the four
    shapes ``_parse_lean_errors`` has always recognised, in their historical
    order. Extracted so the continuation scan can ask "does this line START
    a diagnostic?" from the same patterns instead of a second copy of them.
    """
    # Standard positional: <file>:<line>:<col>: error: <msg>
    m = re.search(r"(\d+):(\d+): " + _ERROR_TOKEN + r": (.*)", line)
    if m:
        return int(m.group(1)), m.group(3)
    # Lake-prefix positional: error: <file>:<line>:<col>: <msg>  (grain a-2)
    m = re.search(_ERROR_TOKEN + r": .*?(\d+):(\d+): (.*)", line)
    if m:
        return int(m.group(1)), m.group(3)
    # Non-positional, substring form: <file>: error: <msg> (module-level)
    m = re.search(r":\s*" + _ERROR_TOKEN + r":", line)
    if m:
        return None, line[m.end():].strip()
    # Non-positional, line-start form: error: <msg> (message-only / lake-prefix no-col)
    m = re.match(_ERROR_TOKEN + r":", line.lstrip())
    if m:
        return None, line.lstrip()[m.end():].strip()
    return None


def _probe_replaced_lines(
    lines: List[str], sorry_line: int, probe: str
) -> List[str]:
    """Copy of ``lines`` with the sorry at ``sorry_line`` replaced by ``probe``.

    Whole-line replacement (the historical form) is only correct when the
    sorry sits ALONE on its line (``  sorry``). An INLINE sorry — the
    single-line idiom ``theorem f : P := by sorry`` (also what the #1453
    calibration stub writes) — carries the whole declaration on that line:
    replacing it deletes the theorem and leaves a floating tactic, so every
    probe in the sequence dies with the same parse error
    (``unexpected identifier; expected 'lemma'``, measured firsthand on
    conway_lean Nim.lean demo 39: all 5 probes failed identically and goal
    extraction silently degraded to the heuristic). Token replacement keeps
    the declaration and re-seats the probe in its tactic position:

    - ``  sorry``            -> ``  <probe>``            (historical form)
    - ``theorem f : P := by sorry`` -> ``theorem f : P := by <probe>``
    - ``theorem f : P := sorry``    -> ``theorem f : P := by <probe>``
      (a bare ``:= <tactic>`` is a parse error; ``by`` is inserted)
    - ``· sorry``            -> ``· <probe>``            (bullet position)
    """
    raw = lines[sorry_line - 1]
    code = raw.split("--", 1)[0]
    m = _SORRY_TOKEN_RE.search(code)
    if m is None:
        return list(lines)
    start, end = m.span()
    prefix = raw[:start]
    if prefix.strip() == "":
        repl = " " * (len(raw) - len(raw.lstrip())) + probe
    elif prefix.rstrip().endswith(":="):
        repl = f"{prefix}by {probe}{raw[end:]}"
    else:
        repl = f"{prefix}{probe}{raw[end:]}"
    return lines[:sorry_line - 1] + [repl] + lines[sorry_line:]
_FILE_POSITION_RE = re.compile(r"\d+:\d+:")


def _probe_closes_goal(raw_output: str, sorry_line: int) -> bool:
    """True when a probe replacing the sorry CLOSED that goal: no compile
    error at the sorry line and no 'unsolved goals' report there. Other
    sorries elsewhere in the file may still error — only the target line
    matters.

    FX-5c (#1453): an ``error:`` line with NO file position
    (``\\d+:\\d+:``) is an infrastructure failure — the elaborator never
    reached the probed line, so the output carries no evidence either way.
    Ambiguity must never refuse: return False and let the run proceed under
    the downstream guards. Position-carrying lines (near or far) keep their
    full prior semantics."""
    for line in raw_output.split("\n"):
        if (_UNPOSITIONED_ERROR_LINE_RE.match(line)
                and not _FILE_POSITION_RE.search(line)):
            return False  # infra failure → probe never elaborated the file
        m = re.match(r".*?(\d+):\d+: error: ", line)
        if not m:
            m = re.match(r"error: .*?(\d+):\d+: ", line)
        if m and abs(int(m.group(1)) - sorry_line) <= _PROBE_LINE_TOL:
            return False  # error at the probed line → probe did not close
    for pat in (r"(\d+):\d+: error: unsolved goals",
                r"error: .*?(\d+):\d+: unsolved goals"):
        for m in re.finditer(pat, raw_output):
            if abs(int(m.group(1)) - sorry_line) <= _PROBE_UNSOLVED_TOL:
                return False  # open goal left at the probed site
    return True


def is_true_placeholder_goal(filepath: str, sorry_line: int) -> Tuple[bool, str]:
    """FX-5 (#1453): True when the goal at ``sorry_line`` is the trivial Prop
    ``True`` — a degenerate placeholder no honest obligation would stub.

    Detection replaces the sorry with ``exact True.intro`` and compiles: if
    that probe closes the goal (no error and no unsolved goal at the sorry
    line), the goal type is exactly ``True``. See the FX-5 module note: the
    probe is false-positive-free only when the probe build actually
    elaborated the file — FX-5b (empty output) and FX-5c (unpositioned
    ``error:`` lines) guard the infrastructure-failure shapes where absence
    of errors is not evidence of closure.

    Returns ``(True, reason)`` for a True goal, ``(False, "")`` otherwise
    (including unreadable files, out-of-range lines, deeply-nested sorrys
    where probe errors cascade, or any compile/parse ambiguity — never blocks
    a legitimate run).
    """
    filepath = _require_str("filepath", filepath)
    try:
        content = Path(filepath).read_text(encoding="utf-8")
    except OSError:
        return False, ""
    lines = content.split("\n")
    if not (1 <= sorry_line <= len(lines)):
        return False, ""

    sorry_text = lines[sorry_line - 1]
    # Only consider a line whose code actually carries a real sorry token.
    if _SORRY_TOKEN_RE.search(sorry_text.split("--", 1)[0]) is None:
        return False, ""

    indent = len(sorry_text) - len(sorry_text.lstrip())
    # Deeply nested sorrys produce cascade errors (see get_goal_state); skip.
    if indent >= 8:
        return False, ""

    from .verifier import get_verifier
    # FX-5 depth-3 hardening (#1453 follow-up to PR #5982): `parent.parent` only
    # works for files at the top package (e.g. `Conway/Nim.lean`); for deeper
    # files like `Conway/Life/HashlifeCorrectness.lean` the resulting dir has no
    # lakefile and the verifier would build the wrong module — silently
    # degrading TRUE_PLACEHOLDER_GOAL detection to "no refusal". resolve_lake_module
    # walks up to the real Lake root so the FX-5 probe actually compiles against
    # the target file. See #5982 commit log for the founding LSP fix that exposed
    # this identical pattern in 8 still-broken call sites. Fixing project_dir alone
    # is insufficient: the paired relative_path must also be re-rooted (see
    # probe_relative_path), else the probe compiles a non-existent path and
    # _probe_closes_goal false-positives every deep sorry as TRUE_PLACEHOLDER.
    project_dir, _module = resolve_lake_module(filepath)
    verifier = get_verifier(project_dir)
    relative_path = probe_relative_path(filepath, project_dir, "_GoalExtract.lean")
    tmp_path = Path(filepath).parent / "_GoalExtract.lean"

    new_lines = _probe_replaced_lines(lines, sorry_line, _TRUE_PROBE)
    tmp_path.write_text("\n".join(new_lines), encoding="utf-8")
    try:
        probe_result = verifier.verify_project_file(relative_path)
    finally:
        try:
            tmp_path.unlink()
        except OSError:
            pass

    # FX-5b (#1453 iteration 1): a probe build that timed out or crashed
    # (LeanVerifier TimeoutExpired / FileNotFoundError branches) yields
    # success=False with an EMPTY raw_output — and ``_probe_closes_goal("")``
    # sees "no error at the sorry line" and false-positives the goal as
    # ``True``. Observed firsthand (2026-08-17): Folk.lean:127, a genuine
    # Fudenberg–Maskin stretch goal, refused as TRUE_PLACEHOLDER after the
    # 600s probe build timed out under host memory pressure — the run never
    # entered its loop. Empty output on a failed build is NO evidence either
    # way; only a probe that produced output (or succeeded cleanly) may
    # decide. Non-empty output keeps full prior semantics for POSITIONED
    # diagnostics: errors far from the probed line stay valid evidence the
    # elaborator ran there. FX-5c (#1453): non-empty output whose `error:`
    # lines carry NO file position is an infrastructure failure (corrupt
    # package, unknown module) — ``_probe_closes_goal`` returns False on it,
    # so ambiguity still never refuses.
    raw_output = probe_result.get("raw_output", "") or ""
    if not probe_result.get("success") and not raw_output.strip():
        return False, ""
    # FX-5d (#1453, pass 21 2026-10-06): since #18432 the TimeoutExpired
    # branch hands back the PARTIAL capture (warnings from earlier lines)
    # instead of an empty string, so FX-5b no longer sees the timeout. A
    # wall-clock cut is no verdict on the probed line — the elaborator may
    # never have reached it — whether or not a diagnostic made it out before
    # the kill. Founding case: Lidman.lean sorry :112, an honest existential
    # (`exact True.intro` type-mismatches it under `lake env lean`), refused
    # as TRUE_PLACEHOLDER after the 600 s probe was cut with warnings only.
    if probe_result.get("wall_clock_timeout") or probe_result.get("wall_clock_exhausted"):
        return False, ""
    # Same family, any other cause: a FAILED build that printed no `error:`
    # line at all has no elaboration verdict to read closure from.
    if not probe_result.get("success") and not _ANY_ERROR_RE.search(raw_output):
        return False, ""

    if _probe_closes_goal(raw_output, sorry_line):
        return True, (
            "TRUE_PLACEHOLDER_GOAL: the goal at this sorry is the trivial Prop "
            "`True` (it closes under `exact True.intro`). No honest proof "
            "obligation stubs a True goal — this is a degenerate/vacuous "
            "statement or sub-goal; the TacticAgent would loop on 'task "
            "already complete'. Refused upstream (FX-5)."
        )
    return False, ""


def is_honest_sorry(filepath: str, sorry_line: int,
                    lookback: int = 12) -> Tuple[bool, str]:
    """Check whether the sorry at `sorry_line` is documented as intentionally
    unprovable.

    Scans up to `lookback` consecutive comment lines (`--` or `/-` … `-/`)
    immediately above the sorry. If any contain HONEST patterns (FIXME,
    "cannot be proved", "counter-example", "needs a stronger hypothesis",
    etc.), the sorry is HONEST and must NOT be attacked.

    Returns (is_honest, reason). The reason is the matched comment block.
    """
    filepath = _require_str("filepath", filepath)
    try:
        content = Path(filepath).read_text(encoding="utf-8")
    except OSError as e:
        return False, f"file read error: {e}"

    lines = content.split("\n")
    if sorry_line < 1 or sorry_line > len(lines):
        return False, f"line {sorry_line} out of range"

    # Collect contiguous comment block above the sorry
    comments = []
    for i in range(sorry_line - 2, max(sorry_line - 2 - lookback, -1), -1):
        stripped = lines[i].strip()
        if stripped.startswith("--") or stripped.startswith("/-") or stripped.endswith("-/"):
            comments.insert(0, stripped)
        elif not stripped:
            # Allow one blank line within comment block
            if comments:
                continue
            break
        else:
            break

    if not comments:
        return False, ""

    block = "\n".join(comments)
    if _HONEST_SORRY_RE.search(block):
        return True, block
    return False, ""


def extract_sorry_block(filepath: str, sorry_line: int, context_lines: int = 15) -> dict:
    """Extract the sorry context from a .lean file.

    Returns dict with:
      - full_file: complete file content
      - sorry_line: 1-based line number of sorry
      - context_before: lines before sorry (indented proof context)
      - context_after: lines after sorry (continuation)
      - proof_block: the full proof block containing the sorry
      - indentation: indentation level of the sorry
      - goal_hint: extracted from comments before sorry
    """
    filepath = _require_str("filepath", filepath)
    content = Path(filepath).read_text(encoding="utf-8")
    lines = content.split("\n")

    if sorry_line < 1 or sorry_line > len(lines):
        return {"error": f"sorry_line {sorry_line} out of range (1-{len(lines)})"}

    sorry_text = lines[sorry_line - 1]
    indent = len(sorry_text) - len(sorry_text.lstrip())
    indent_str = sorry_text[:indent]

    # Extract goal hints from comments before sorry
    goal_hints = []
    for i in range(sorry_line - 2, max(sorry_line - 20, -1), -1):
        line = lines[i].strip()
        if line.startswith("--"):
            goal_hints.insert(0, line)
        elif line and not line.startswith("--"):
            break

    # Find the start of the proof block (theorem/lemma line)
    proof_start = sorry_line - 1
    for i in range(sorry_line - 2, -1, -1):
        stripped = lines[i].strip()
        if stripped.startswith("theorem ") or stripped.startswith("lemma ") or \
           stripped.startswith("private theorem ") or stripped.startswith("private lemma "):
            proof_start = i
            break
        if stripped.startswith("def ") or stripped.startswith("noncomputable def "):
            proof_start = i
            break

    # Find the next top-level declaration after sorry to bound the proof
    proof_end = sorry_line
    for i in range(sorry_line, min(sorry_line + 30, len(lines))):
        stripped = lines[i].strip()
        if stripped.startswith("theorem ") or stripped.startswith("lemma ") or \
           stripped.startswith("/-!") or stripped.startswith("end ") or \
           (stripped and not stripped.startswith("--") and not stripped.startswith("·")
            and not stripped.startswith("have ") and not stripped.startswith("rw ")
            and not stripped.startswith("simp") and not stripped.startswith("exact")
            and not stripped.startswith("intro") and not stripped.startswith("apply")
            and not stripped.startswith("cases") and not stripped.startswith("obtain")
            and not stripped.startswith("by_cases") and not stripped.startswith("refine")
            and not stripped.startswith("fun") and not stripped.startswith("ext")
            and not stripped.startswith("constructor") and indent > 0
            and lines[i][:1] not in (" ", "\t")):
            proof_end = i
            break

    context_before_lines = lines[max(0, sorry_line - 1 - context_lines):sorry_line - 1]
    context_after_lines = lines[sorry_line:min(len(lines), sorry_line + context_lines)]

    return {
        "filepath": filepath,
        "sorry_line": sorry_line,
        "sorry_text": sorry_text.strip(),
        "indentation": indent,
        "indent_str": indent_str,
        "goal_hints": "\n".join(goal_hints),
        "context_before": "\n".join(context_before_lines),
        "context_after": "\n".join(context_after_lines),
        "proof_block": "\n".join(lines[proof_start:proof_end + 1]),
        "full_file": content,
    }


def get_goal_state(filepath: str, sorry_line: int) -> Optional[str]:
    """Extract the actual Lean goal state at a sorry by provoking a type-mismatch error.

    Tries multiple probes in sequence: exact (), exact rfl.
    Only considers errors at the EXACT sorry line to avoid cascade errors.
    For deeply nested sorries (indent >= 8), skips probing and uses heuristics.
    """
    filepath = _require_str("filepath", filepath)
    from .verifier import get_verifier

    content = Path(filepath).read_text(encoding="utf-8")
    lines = content.split("\n")

    if sorry_line < 1 or sorry_line > len(lines):
        return None

    sorry_text = lines[sorry_line - 1]
    indent = len(sorry_text) - len(sorry_text.lstrip())

    # Skip probing for deeply nested sorries — cascade errors make it unreliable
    if indent >= 8:
        print(f"  [GoalExtract] Deeply nested sorry (indent={indent}), using heuristic")
        return _heuristic_goal_extract(lines, sorry_line)

    # depth-3 hardening (#1453 follow-up to PR #5982): same `parent.parent`
    # bug as `is_true_placeholder_goal` above — for files nested below the top
    # package (e.g. `Conway/Life/HashlifeCorrectness.lean`) the resulting dir
    # has no lakefile and the verifier probe compiles against the wrong module.
    # relative_path must also be re-rooted (verify_project_file skips its own
    # re-rooting once project_dir holds a lakefile) — see probe_relative_path.
    project_dir, _module = resolve_lake_module(filepath)
    verifier = get_verifier(project_dir)
    relative_path = probe_relative_path(filepath, project_dir, "_GoalExtract.lean")
    tmp_path = Path(filepath).parent / "_GoalExtract.lean"

    # Try multiple probes to extract goal state
    probes = [
        "exact ()",    # Works for Unit goals; also produces type mismatch for others
        "exact rfl",   # Works for equality goals (a = b)
        "exact (0 : Nat)",  # Produces type mismatch for most non-Nat goals
        "exact True.intro",  # Produces type mismatch for non-Prop goals
        "exact 42",    # Last resort: almost always type-mismatches
    ]

    # C4 root-cause hardening (#1453 forensic, 2026-09-19): any exception in
    # the probe loop (verifier crash, subprocess error) used to unwind past
    # every inline unlink, leaving `_GoalExtract.lean` next to the target
    # (founders: DEMOS 45/41/52 calibration passes). try/finally makes the
    # probe file's removal unconditional; the inline unlinks above stay
    # (idempotent, harmless double-unlink).
    try:
        for probe in probes:
            new_lines = _probe_replaced_lines(lines, sorry_line, probe)
            new_content = "\n".join(new_lines)
            tmp_path.write_text(new_content, encoding="utf-8")

            result = verifier.verify_project_file(relative_path)

            raw_output = result.get("raw_output", "")

            # Accept errors within ±3 lines of the sorry — nested tactic blocks
            # can shift error reporting to adjacent lines.
            # For unsolved goals (bullet-point sorrys), allow much wider tolerance
            # since the unsolved case can be far from the sorry line.
            LINE_TOLERANCE = 3
            UNSOLVED_GOAL_TOLERANCE = 25
            target_errors = []
            collecting = False
            for line in raw_output.split("\n"):
                # Match both "file:line:col: error: msg" and "error: file:line:col: msg"
                m_err = re.match(r".*?(\d+):\d+: error: (.*)", line)
                if not m_err:
                    m_err = re.match(r"error: .*?(\d+):\d+: (.*)", line)
                if m_err:
                    err_line = int(m_err.group(1))
                    if abs(err_line - sorry_line) <= LINE_TOLERANCE:
                        target_errors.append(line)
                        collecting = True
                    else:
                        collecting = False
                elif collecting:
                    if line.strip() == "" or re.match(r".*?\d+:\d+: ", line):
                        collecting = False
                    else:
                        target_errors.append(line)

            if not target_errors:
                print(f"  [GoalExtract] Probe '{probe}': no error at exact line {sorry_line}")
                # Check for unsolved goals errors — use wider tolerance for bullet-point sorrys
                # where the unsolved case may be far from the actual sorry line.
                unsolved_matches = list(re.finditer(
                    r"(\d+):\d+: error: unsolved goals", raw_output))
                if not unsolved_matches:
                    unsolved_matches = list(re.finditer(
                        r"error: .*?(\d+):\d+: unsolved goals", raw_output))
                # Pick the best unsolved goals match: prefer one at or after sorry_line,
                # within UNSOLVED_GOAL_TOLERANCE
                best_unsolved = None
                best_dist = UNSOLVED_GOAL_TOLERANCE + 1
                for um in unsolved_matches:
                    uline = int(um.group(1))
                    dist = abs(uline - sorry_line)
                    if dist <= UNSOLVED_GOAL_TOLERANCE:
                        # Prefer matches at or after sorry_line (bullet-point cases)
                        if uline >= sorry_line or dist < best_dist:
                            if best_unsolved is None or dist < best_dist:
                                best_unsolved = um
                                best_dist = dist
                if best_unsolved:
                    unsolved_line = int(best_unsolved.group(1))
                    # Probe was accepted but left open goals — the goal type IS compatible
                    # Try to extract the goal from the unsolved goals error context
                    after_idx = raw_output.find(best_unsolved.group(0))
                    after_text = raw_output[after_idx:after_idx+1000]
                    goal_match = re.search(r"⊢ (.*?)(?:\n\n|\n\d+:)", after_text, re.DOTALL)
                    if goal_match:
                        goal = goal_match.group(1).strip()
                        print(f"  [GoalExtract] Extracted from unsolved goals: {goal[:200]}")
                        try:
                            tmp_path.unlink()
                        except OSError:
                            pass
                        return goal
                else:
                    if unsolved_matches:
                        closest = int(unsolved_matches[0].group(1))
                        print(f"  [GoalExtract] Unsolved goals at line {closest}, "
                              f"too far from sorry at {sorry_line} "
                              f"(tolerance={UNSOLVED_GOAL_TOLERANCE})")
                # Check for ANY error in the output (not just near sorry line)
                any_error = re.search(r"error:", raw_output)
                if any_error:
                    print(f"  [GoalExtract] Errors found but not at line {sorry_line}. "
                          f"First error: {raw_output[any_error.start():any_error.start()+300]}")
                continue

            target_error_text = "\n".join(target_errors)
            print(f"  [GoalExtract] Probe '{probe}': {target_error_text[:300]}")

            goal = _parse_goal_from_error(target_error_text)
            if goal:
                try:
                    tmp_path.unlink()
                except OSError:
                    pass
                return goal

    finally:
        # Cleanup — also reached on the exception path now
        try:
            tmp_path.unlink()
        except OSError:
            pass

    # All probes failed to produce parseable goal — try heuristic from context
    return _heuristic_goal_extract(lines, sorry_line)


def _parse_goal_from_error(error_text: str) -> Optional[str]:
    """Parse Lean error text to extract the goal type."""
    # Pattern 1: "but is expected to have type ..."
    m = re.search(
        r"but is expected to have type\n?(.*?)(?:\n\n|\n[a-z]|\Z)",
        error_text, re.DOTALL,
    )
    if m:
        goal = m.group(1).strip()
        return re.sub(r'\s+', ' ', goal)

    # Pattern 2: "expected to have type ..."
    m = re.search(r"expected to have type\n?(.*?)(?:\n\n|\Z)", error_text, re.DOTALL)
    if m:
        goal = m.group(1).strip()
        return re.sub(r'\s+', ' ', goal)

    # Pattern 3: "type mismatch" followed by term and expected type
    m = re.search(
        r"type mismatch\n.*?has type\n.*?\nbut is expected to have type\n?(.*?)(?:\n\n|\Z)",
        error_text, re.DOTALL,
    )
    if m:
        goal = m.group(1).strip()
        return re.sub(r'\s+', ' ', goal)

    # Pattern 4: "⊢ ..." (goal display in error context)
    m = re.search(r"⊢ (.*?)$", error_text, re.MULTILINE)
    if m:
        return m.group(1).strip()

    return None


def extract_hypotheses(filepath: str, sorry_line: int) -> list:
    """Extract available hypotheses from the proof context before a sorry.

    Parses have-statements, intro'd variables, case-pattern variables,
    split_ifs hypotheses, let-bindings, and theorem parameters.
    """
    filepath = _require_str("filepath", filepath)
    content = Path(filepath).read_text(encoding="utf-8")
    lines = content.split("\n")

    hypotheses = []
    indent_at_sorry = 0

    if 1 <= sorry_line <= len(lines):
        sorry_text = lines[sorry_line - 1]
        indent_at_sorry = len(sorry_text) - len(sorry_text.lstrip())

    for i in range(max(0, sorry_line - 2), -1, -1):
        stripped = lines[i].strip()
        line_indent = len(lines[i]) - len(lines[i].lstrip())

        # Stop at top-level declarations or equal/lower indent at proof start
        if line_indent == 0 and (stripped.startswith("theorem ")
                                  or stripped.startswith("lemma ")
                                  or stripped.startswith("def ")
                                  or stripped.startswith("noncomputable def ")):
            # Extract theorem parameters before stopping
            m = re.match(
                r'(?:private\s+)?(?:theorem|lemma|def|noncomputable\s+def)\s+\w+\s+(.+?)(?::=|\Z)',
                stripped, re.DOTALL,
            )
            if m:
                params_str = m.group(1)
                # Parse (name : Type) blocks
                for pm in re.finditer(r'\((\w+)\s*:\s*([^)]+)\)', params_str):
                    hypotheses.append(f"{pm.group(1)} : {pm.group(2).strip()}")
                # Parse {name : Type} blocks
                for pm in re.finditer(r'\{(\w+)\s*:\s*([^}]+)\}', params_str):
                    hypotheses.append(f"{pm.group(1)} : {pm.group(2).strip()}")
                # Parse [name : Type] blocks (instance implicit)
                for pm in re.finditer(r'\[(\w+)\s*:\s*([^\]]+)\]', params_str):
                    hypotheses.append(f"[{pm.group(1)} : {pm.group(2).strip()}]")
            break
        if stripped.startswith("end ") and line_indent == 0:
            break

        # Only consider lines at or outside the sorry's indentation level
        if line_indent > indent_at_sorry:
            continue

        # have h : statement := by ...
        m = re.match(r'\s*have\s+(\w+)\s*(?::\s*(.+?))?\s*:=', stripped)
        if m:
            name = m.group(1)
            typ = m.group(2) or ""
            hypotheses.append(f"{name} : {typ.strip()}" if typ else name)

        # intro x / intro h
        m = re.match(r'\s*intro\s+(\w+)', stripped)
        if m:
            hypotheses.append(m.group(1))

        # intros x y z
        m = re.match(r'\s*intros\s+(.+)', stripped)
        if m:
            for var in m.group(1).split():
                hypotheses.append(var.strip())

        # split_ifs with h1 h2
        m = re.match(r'\s*split_ifs\s+with\s+(.+)', stripped)
        if m:
            for var in m.group(1).split():
                v = var.strip()
                if v:
                    hypotheses.append(f"split_ifs: {v}")

        # obtain ⟨h1, h2⟩ := ...
        m = re.match(r'\s*obtain\s*[⟨<](.+?)[⟩>]', stripped)
        if m:
            for var in m.group(1).split(","):
                v = var.strip()
                if v:
                    hypotheses.append(v)

        # case name => ...
        m = re.match(r'\s*case\s+(\w+)', stripped)
        if m:
            hypotheses.append(f"case: {m.group(1)}")

    return hypotheses


def extract_local_lemmas(filepath: str, sorry_lines: set = None) -> list:
    """Extract lemma/theorem/def names from a .lean file that have NO sorry.

    Returns list of names that the agent can reference as already-proven helpers.
    """
    filepath = _require_str("filepath", filepath)
    content = Path(filepath).read_text(encoding="utf-8")
    lines = content.split("\n")
    sorry_lines = sorry_lines or set()

    names = []
    for i, line in enumerate(lines, 1):
        if i in sorry_lines:
            continue
        m = re.match(r'\s*(?:private\s+)?(?:theorem|lemma|def|noncomputable\s+def)\s+(\w+)', line)
        if m:
            names.append(m.group(1))

    # Filter: keep only those whose proof block doesn't contain sorry
    clean = []
    for name in names:
        pattern = re.compile(
            rf'(?:theorem|lemma|def)\s+{re.escape(name)}\b', re.MULTILINE
        )
        match = pattern.search(content)
        if not match:
            continue
        start_line = content[:match.start()].count("\n") + 1
        # Check next 50 lines for sorry
        block = "\n".join(lines[start_line - 1:min(start_line + 50, len(lines))])
        if "sorry" not in block:
            clean.append(name)

    return clean


def _heuristic_goal_extract(lines: list, sorry_line: int) -> Optional[str]:
    """Extract goal heuristically from proof context when Lean probing fails."""
    # Look backwards for the proof statement (theorem/lemma/have)
    proof_start = sorry_line - 1
    for i in range(sorry_line - 1, max(0, sorry_line - 60), -1):
        line = lines[i].strip()
        if line.startswith("theorem ") or line.startswith("lemma ") or line.startswith("have "):
            proof_start = i
            break
        if line.startswith("by ") and i < sorry_line - 3:
            proof_start = i
            break

    # Look for the most recent goal-transforming tactic before sorry
    last_show = None
    for i in range(sorry_line - 1, max(0, sorry_line - 20), -1):
        stripped = lines[i].strip()
        if stripped.startswith("show "):
            last_show = stripped[5:].rstrip(" :=")
        if stripped.startswith("·") or stripped.startswith("case "):
            break

    if last_show:
        print(f"  [GoalExtract] Heuristic: found 'show' → {last_show[:200]}")
        return last_show

    # Build a hint from the enclosing proof and recent tactics
    hints = []
    last_rw = None
    for i in range(sorry_line - 1, max(0, sorry_line - 20), -1):
        stripped = lines[i].strip()
        if stripped.startswith("rw [") or stripped.startswith("rewrite "):
            last_rw = stripped
        if stripped.startswith("·") or stripped.startswith("case "):
            break

    if last_rw:
        hints.append(f"After rewrite: {last_rw}")

    for i in range(sorry_line - 1, max(0, sorry_line - 8), -1):
        stripped = lines[i].strip()
        if stripped.startswith("have ") and " := " in stripped:
            hints.append(stripped)
        if stripped.startswith("by_cases "):
            hints.append(stripped)

    if hints:
        hint_str = " | ".join(hints[-3:])
        print(f"  [GoalExtract] Heuristic hints: {hint_str[:200]}")

    return None


def classify_definitions(filepath: str, goal_identifiers: list = None) -> list:
    """Classify definitions in the file as def/inductive/noncomputable for prover guidance.

    Returns list of dicts with:
      - name: definition name
      - kind: "inductive" | "def" | "noncomputable_def"
      - is_unfoldable: True if `unfold` will work, False if not
      - signature: first line of the definition (truncated)
      - reason: why unfold may fail (if applicable)
    """
    filepath = _require_str("filepath", filepath)
    content = Path(filepath).read_text(encoding="utf-8")
    lines = content.split("\n")
    results = []

    # If specific identifiers given, only classify those; otherwise classify all
    target_names = set(goal_identifiers) if goal_identifiers else None

    for i, line in enumerate(lines):
        stripped = line.strip()

        # Inductive types
        m = re.match(r'^(inductive|structure)\s+(\w+)', stripped)
        if m:
            name = m.group(2)
            if target_names and name not in target_names:
                continue
            results.append({
                "name": name,
                "kind": "inductive",
                "is_unfoldable": True,
                "signature": stripped[:200],
                "reason": None,
            })
            continue

        # Noncomputable def
        m = re.match(r'^noncomputable\s+def\s+(\w+)', stripped)
        if m:
            name = m.group(1)
            if target_names and name not in target_names:
                continue
            # Check if body starts with `by` (tactic mode) — can't unfold
            rest_of_line = stripped[len(m.group(0)):]
            is_tactic_body = ":= by" in rest_of_line
            # Check next few lines for := by
            if not is_tactic_body:
                for j in range(i + 1, min(i + 5, len(lines))):
                    if ":= by" in lines[j]:
                        is_tactic_body = True
                        break
                    if ":=" in lines[j]:
                        break
            results.append({
                "name": name,
                "kind": "noncomputable_def",
                "is_unfoldable": not is_tactic_body,
                "signature": stripped[:200],
                "reason": "unfold fails on `noncomputable def ... by classical; exact ...`"
                          if is_tactic_body else None,
            })
            continue

        # Regular def
        m = re.match(r'^def\s+(\w+)', stripped)
        if m:
            name = m.group(1)
            if target_names and name not in target_names:
                continue
            # def can usually be unfolded, but anonymous constructors need care
            results.append({
                "name": name,
                "kind": "def",
                "is_unfoldable": True,
                "signature": stripped[:200],
                "reason": "Use `show` or explicit type ascription for anonymous constructors",
            })
            continue

    return results


def build_def_type_warnings(filepath: str, goal_state: str) -> str:
    """Build a warning string for the prover about def type handling.

    Scans the goal for custom identifiers, classifies their definitions,
    and returns actionable guidance.
    """
    if not goal_state:
        return ""

    # Extract identifiers from goal
    skip = {"by", "exact", "sorry", "have", "obtain", "intro", "fun", "lambda",
            "forall", "exists", "and", "or", "not", "true", "false", "unit",
            "prop", "type", "Finset", "Nat", "Int", "Real", "Bool", "List",
            "Set", "Option", "Sum", "Prod", "Sigma", "PSigma", "Subtype",
            "PSubtype", "Nonempty", "Classical", "Decidable", "Fintype"}
    identifiers = set(re.findall(r'\b([a-z_]\w*)\b', goal_state))
    identifiers -= skip

    # Also check for Capitalized identifiers that might be custom types
    cap_identifiers = set(re.findall(r'\b([A-Z]\w*)\b', goal_state))
    all_ids = identifiers | cap_identifiers

    defs = classify_definitions(filepath, list(all_ids))
    if not defs:
        return ""

    warnings = []
    for d in defs:
        if not d["is_unfoldable"]:
            warnings.append(
                f"  - {d['name']} ({d['kind']}): {d['reason']}. "
                f"Use `show <expanded_type>` instead of `unfold {d['name']}`"
            )
        elif d["kind"] == "def":
            warnings.append(
                f"  - {d['name']} ({d['kind']}): not an inductive type. "
                f"Avoid anonymous `⟨⟩` with inline lambdas. Use `constructor` + `by` blocks or `show`."
            )

    if not warnings:
        return ""

    header = "AVERTISSEMENT TYPES PERSONNALISES (def vs inductive):"
    return header + "\n" + "\n".join(warnings)


# #24469: a sorry carried INLINE after ``by`` (``theorem t : P := by sorry``,
# the very shape ``stub_theorem_proof`` writes) keeps its prefix. Replacing
# the whole line dropped the signature, so every calibration probe parsed as
# a bare tactic and came back ``tactic_failed`` -- including the approved
# proof itself (smoke ``zero_add_smoke``, 2026-11-03).
_INLINE_BY_SORRY_RE = re.compile(r"^(?P<prefix>.*\bby)\s+sorry\s*(?:--.*)?$")

# #1453 (pass 29, forensic of RepeatedGames/Panel.lean:67): the splice wrote
# every replacement line at the sorry's column, so the body of a nested block
# (``have h : T := by`` and the lines under it) landed OUTSIDE the ``by`` and
# the verify probe answered ``unsolved goals`` for a harness reason, not a
# model one. The other splicer of the repo (``file_replace_sorry``) preserves
# the relative indentation. The rule below stays additive: a line more
# indented than the one before it is a block body only when that line opens a
# block; any other extra indentation is cosmetic and the line stays a sibling,
# as before.
_BLOCK_OPENER_TAIL_RE = re.compile(r"(?:\b(?:by|in|with|then|else|do)|=>|:=)\s*$")
_BLOCK_OPENER_HEAD_RE = re.compile(r"^(?:calc|conv)\b")
_BULLET_ONLY_RE = re.compile(r"^·$")
_TRAILING_COMMENT_RE = re.compile(r"--.*$")
_NEST_STEP = 2


def _opens_indented_block(stripped_line: str) -> bool:
    """True when an indented line that follows is the BODY of a block."""
    code = _TRAILING_COMMENT_RE.sub("", stripped_line).rstrip()
    return bool(_BULLET_ONLY_RE.match(code)
                or _BLOCK_OPENER_TAIL_RE.search(code)
                or _BLOCK_OPENER_HEAD_RE.match(code))


def _replacement_lines(replacement: str, indent: int) -> List[str]:
    """Replacement lines at the sorry's column, block bodies one step deeper.

    The first non-empty line sets the base column; a line more indented than
    the previous one goes ``_NEST_STEP`` deeper when that line opens a block.
    """
    out: List[str] = []
    # Stack of (column in ``replacement``, indent relative to the first line).
    stack: List[Tuple[int, int]] = []
    opens_block = False
    for raw in replacement.split("\n"):
        if not raw.strip():
            continue
        stripped = raw.strip()
        width = len(raw) - len(raw.lstrip())
        if not stack:
            stack.append((width, 0))
        else:
            while len(stack) > 1 and width < stack[-1][0]:
                stack.pop()
            top_width, top_rel = stack[-1]
            if width > top_width and opens_block:
                stack.append((width, top_rel + _NEST_STEP))
        out.append(" " * (indent + stack[-1][1]) + stripped)
        opens_block = _opens_indented_block(stripped)
    return out


def splice_sorry_replacement(lines: List[str], sorry_line: int,
                             replacement: str) -> Tuple[List[str], int, int]:
    """Splice ``replacement`` in place of the sorry on 1-based ``sorry_line``.

    Pure (no I/O, no Lean), so the shape is testable without a build.

    - A line holding only ``sorry`` is replaced by the replacement lines, at
      the sorry's indentation (unchanged behaviour).
    - A line ending in ``... by sorry`` keeps its prefix (the declaration
      signature); the replacement goes on the following lines, indented two
      columns under that line.
    - Inside the replacement, the line after a block opener (``by``, ``=>``,
      ``with``, ``calc``, a bare ``·``...) keeps its nesting: it goes two
      columns deeper than the opener. Extra indentation that follows no
      opener is cosmetic and is dropped.

    Returns ``(new_lines, n_replacement_lines, line_shift)`` where
    ``line_shift`` is how many lines the region after the sorry moved down.
    """
    sorry_text = lines[sorry_line - 1]
    indent = len(sorry_text) - len(sorry_text.lstrip())
    prefix_lines: List[str] = []
    if sorry_text.strip() != "sorry":
        m = _INLINE_BY_SORRY_RE.match(sorry_text)
        if m:
            prefix_lines = [m.group("prefix")]
            indent += 2
    replacement_lines = _replacement_lines(replacement, indent)
    new_lines = (lines[:sorry_line - 1] + prefix_lines + replacement_lines
                 + lines[sorry_line:])
    line_shift = len(prefix_lines) + max(0, len(replacement_lines) - 1)
    return new_lines, len(replacement_lines), line_shift


def build_verdict_absence(result: dict) -> Tuple[Optional[str], str]:
    """Rend la raison pour laquelle ``result`` ne porte AUCUN verdict de build.

    Le build passe par l'organe confine (``scripts/lean/lean_exec.py``,
    #15666), qui peut le REFUSER -- ``organ_refused`` (admission saturee, lake
    sans backend epingle, rc -2) -- ou le tuer a son budget horloge
    (``wall_clock_timeout``). Sa sortie est alors vide ou tronquee : aucun
    ``error:`` n'y est parsable, et une decision prise sur la seule sortie lit
    « zero erreur » comme « compile ». Mesure fondatrice (banc #24581, passe
    c6d du 29/11, DEMO 55) : sonde dite compilante sur la tactique
    ``exact hb.core_nonempty`` alors qu'aucun build n'avait tourne.

    Returns:
        ``(None, "")`` quand le build a produit un verdict, sinon
        ``(kind, detail)`` avec ``kind`` parmi ``organ_refused``,
        ``wall_clock_timeout`` et ``no_verdict`` (echec declare sans sortie :
        absence de verdict, jamais preuve d'echec).
    """
    if result.get("organ_refused"):
        return ("organ_refused",
                str(result.get("organ_refused_reason") or "(no reason given)"))
    if result.get("wall_clock_timeout"):
        return ("wall_clock_timeout",
                f"wall-clock budget exhausted (timeout_s={result.get('timeout_s')})")
    if result.get("success") is False and not str(
            result.get("raw_output", "") or "").strip():
        return ("no_verdict", "build reported failure with an empty output")
    return (None, "")


def _absent_verdict_result(stage: str, absence: str, detail: str,
                           source: dict, sorry_line: int) -> dict:
    """Payload uniforme d'une absence de verdict (sonde ou rebuild reel).

    ``stage`` vaut ``probe`` ou ``persist`` ; ``error_type`` devient
    ``<stage>_<absence>``. Le contrat est le meme que celui d'un echec
    ordinaire -- plus ``verdict_absent`` et les champs d'organe -- pour que
    l'appelant n'ait pas a distinguer deux formes.
    """
    where = "isolated probe build" if stage == "probe" else "real-module rebuild"
    refused = absence == "organ_refused"
    error_msg = (
        f"NO COMPILE VERDICT: the {where} did not run to a verdict "
        f"({absence}: {detail}). The tactic is neither confirmed nor "
        f"refuted -- this is NOT a tactic failure. See #15666."
    )
    return {
        "success": False,
        "errors": error_msg,
        "raw_error": error_msg[:500],
        "error_type": f"{stage}_{absence}",
        "residual_goals": [],
        "distant_errors": [],
        "all_errors": source.get("errors", ""),
        "time_s": source.get("time_s", 0),
        "backend": source.get("backend", ""),
        "persisted": False,
        "real_build_ok": False if stage == "persist" else None,
        "resolved_sorry_line": sorry_line,
        "statement_sorry_defs": [],
        "axiom_probe": None,
        "verdict_absent": absence,
        "organ_refused": refused,
        "organ_refused_reason": (
            str(source.get("organ_refused_reason") or "") or None
            if refused else None),
    }


def verify_sorry_replacement(filepath: str, sorry_line: int, replacement: str,
                             imports: Optional[str] = None,
                             persist_on_success: bool = False) -> dict:
    """Verify a sorry replacement by writing modified file to disk and checking Lean.

    Args:
        filepath: Path to .lean file
        sorry_line: 1-based line number of the sorry
        replacement: Tactic(s) to replace the sorry (will be indented to match)
        imports: Unused (file already has imports)
        persist_on_success: when True and the isolated probe succeeds, write the
            replacement back to the REAL file and rebuild the real module to
            confirm. The probe alone builds an isolated ``_SorryVerify.lean``
            copy and never touches the real file, so a caller trusting
            ``result["success"]`` would mark a proof found while the real sorry
            count stayed flat (false success, Epic #1453). With this flag the
            real file is only kept if its rebuild is error-free, carries no
            implicit ``declaration uses 'sorry'`` warning, and the textual sorry
            count strictly dropped; otherwise the original content is restored.

    Returns: dict with success, errors, time_s, and (when persist_on_success)
        ``persisted`` (bool: the real file now holds the replacement) and
        ``real_build_ok`` (bool|None: real-module rebuild verdict, None if not
        attempted).

    Fail closed: when either build returns NO verdict (organ refusal, wall-clock
    kill, failure with an empty output) the result is ``success=False`` with
    ``error_type`` ``<stage>_<organ_refused|wall_clock_timeout|no_verdict>``,
    ``verdict_absent`` naming the cause and ``organ_refused``/``
    organ_refused_reason`` mirrored -- the tactic is neither confirmed nor
    refuted, and the real file is restored untouched (#24581).
    """
    filepath = _require_str("filepath", filepath)
    replacement = _require_str("replacement", replacement, allow_empty=True)
    from .verifier import get_verifier

    content = Path(filepath).read_text(encoding="utf-8")
    lines = content.split("\n")

    if sorry_line < 1 or sorry_line > len(lines):
        return {"success": False, "errors": f"Line {sorry_line} out of range"}

    # P5: relocate only within the declaration containing the requested anchor.
    MAX_RELOCATION_RANGE = 30
    # #1453 passe 40 : la ligne d'ancre et les candidates se mesurent sur les
    # VRAIES lignes de `sorry` (scanner de commentaires du fichier entier). Le
    # test ligne par ligne `strip_lean_comments(sorry_text)` perdait l'état
    # d'un bloc `/-- ... -/` ouvert plus haut : la prose « sorry » d'une
    # docstring passait pour le jeton, P5 ne relocalisait pas et le
    # remplacement était splicé DANS la docstring (trace passe 39 : prose
    # aux lignes 812/817, vrai sorry à 855, déclaration à 825).
    real_sorry_lines = set(find_real_sorry_lines(content))
    sorry_text = lines[sorry_line - 1]
    if sorry_line not in real_sorry_lines:
        target_decl, _, target_header_line, _ = find_enclosing_declaration(
            lines, sorry_line)
        candidates = []
        for candidate_line in sorted(real_sorry_lines):
            if abs(candidate_line - sorry_line) > MAX_RELOCATION_RANGE:
                continue
            candidate_decl, _, candidate_header_line, _ = (
                find_enclosing_declaration(lines, candidate_line))
            if (target_header_line is not None
                    and candidate_header_line == target_header_line
                    and candidate_decl == target_decl):
                candidates.append((abs(candidate_line - sorry_line), candidate_line))
        if not candidates:
            return {
                "success": False,
                "errors": (f"P5 anchor moved: no sorry remains in the "
                           f"declaration at line {sorry_line}"),
                "error_type": "p5_anchor_moved",
                "resolved_sorry_line": sorry_line,
                "persisted": False,
                "real_build_ok": None,
            }
        candidates.sort()
        actual_line = candidates[0][1]
        print(f"  P5: sorry_line {sorry_line} relocated within its "
              f"declaration to {actual_line}")
        sorry_line = actual_line
        sorry_text = lines[sorry_line - 1]
    elif find_enclosing_declaration(lines, sorry_line)[2] is None:
        return {
            "success": False,
            "errors": f"P5 anchor moved: no declaration at line {sorry_line}",
            "error_type": "p5_anchor_moved",
            "resolved_sorry_line": sorry_line,
            "persisted": False,
            "real_build_ok": None,
        }
    new_lines, n_replacement_lines, line_shift = splice_sorry_replacement(
        lines, sorry_line, replacement)
    new_content = "\n".join(new_lines)

    # Write modified file to disk (Lean project directory)
    tmp_path = Path(filepath).parent / "_SorryVerify.lean"
    tmp_path.write_text(new_content, encoding="utf-8")

    # Verify using verify_project_file (no command-line length limit).
    # depth-3 hardening (#1453 follow-up to PR #5982): for files nested below
    # the top package (e.g. `Conway/Life/HashlifeCorrectness.lean`) the
    # legacy `parent.parent` dir has no lakefile — resolve_lake_module walks
    # up to the real Lake root so the probe compiles against the right module.
    project_dir, _module = resolve_lake_module(filepath)
    verifier = get_verifier(project_dir)
    relative_path = probe_relative_path(filepath, project_dir, "_SorryVerify.lean")
    result = verifier.verify_project_file(relative_path, force=True)

    # Clean up temp file
    try:
        tmp_path.unlink()
    except OSError:
        pass

    # Filter errors to only those near the target sorry line
    # (``line_shift`` comes from splice_sorry_replacement above).
    raw_output = result.get("raw_output", "")

    # Fail closed when the build produced NO verdict (#24581, banc c6d du
    # 29/11): an organ refusal or a wall-clock kill leaves an empty output,
    # whose absence of ``error:`` lines the parsing below would read as
    # "compiles". The probe file is already removed at this point.
    absence, absence_detail = build_verdict_absence(result)
    if absence:
        return _absent_verdict_result("probe", absence, absence_detail,
                                      result, sorry_line)

    # Collect ALL error locations first
    all_error_lines = []
    current_error = []
    for line in raw_output.split("\n"):
        m_err = re.match(r".*?(\d+):\d+: error: (.*)", line)
        if not m_err:
            m_err = re.match(r"error: .*?(\d+):\d+: (.*)", line)
        if m_err:
            if current_error:
                all_error_lines.append(current_error)
            current_error = [(int(m_err.group(1)), line)]
        elif current_error:
            current_error.append((current_error[0][0], line))
    if current_error:
        all_error_lines.append(current_error)

    # Separate: direct errors vs cascade errors vs distant errors
    # P2 (Epic #1453): distant errors (outside nearby_range) were silently
    # ignored, causing false successes where errors existed in the file but
    # outside the ±5 line window. Now collected and included in the result.
    direct_errors = []
    cascade_errors = []
    distant_errors = []
    nearby_range = 5 + line_shift

    for err_block in all_error_lines:
        first_line_num = err_block[0][0]
        text = "\n".join(line_text for _, line_text in err_block)
        if first_line_num == sorry_line:
            direct_errors.append(text)
        elif abs(first_line_num - sorry_line) <= nearby_range:
            cascade_errors.append(text)
        else:
            distant_errors.append(text)

    # Build result
    has_direct_error = len(direct_errors) > 0
    has_cascade_error = len(cascade_errors) > 0
    # P2: require absence of ALL errors in _SorryVerify.lean, not just nearby.
    # Distant errors indicate the replacement broke something elsewhere.
    has_distant_error = len(distant_errors) > 0
    # P3 (Epic #1500, c.1301+209): also reject when the probe build output
    # carries an implicit-sorry warning (``declaration uses 'sorry'``). This
    # catches the ``apply?`` / ``exact?`` / ``solve_by_elim`` fallback case
    # where the textual sorry is gone from the source but the proof is still
    # compiled as ``sorry``. Founding incident: BG2 GaleShapley L98
    # (2026-05-23) — counter reported 1→0, real sorry still present.
    implicit_sorry_in_probe = (
        count_implicit_sorries(raw_output, only_file=tmp_path.name) > 0)
    is_success = (not has_direct_error and not has_cascade_error
                  and not has_distant_error and not implicit_sorry_in_probe)

    # Guard #21298 (DEMO 65, 2026-10-17): a probe can compile clean — no
    # error, no implicit-sorry warning, textual sorry count dropped — while
    # the target's STATEMENT itself depends on a ``def ... := sorry``
    # definition. The hole has migrated from the proof into the statement:
    # the goal reduces to ``sorryAx``, any tactic closes it, and every check
    # above stays green. Two stages, both scoped so the file's OTHER sorries
    # (legitimate in the multi-sorry workflow) never false-positive:
    #   1. textual — same-file defs referenced by the enclosing declaration's
    #      signature whose body carries a real sorry. Runs UNCONDITIONALLY
    #      (pure text scan): its verdict is the more specific diagnosis than
    #      P3's generic implicit-sorry warning, so the DEMO 65 shape reports
    #      ``statement_depends_on_sorry`` even when the probe build also
    #      carries the def's own backticked warning.
    #   2. axiomatic — ``#print axioms <target>`` on the probe module, for
    #      the enclosing declaration ONLY (a whole-module check would flag
    #      the file's other sorries). Positive-evidence polarity: an infra
    #      failure here skips the stage instead of vetoing a valid proof.
    statement_sorry_defs = []
    target_sorry_ax = None  # None = not run; False/True = verdict
    axiom_probe_note = ""
    decl_name, _decl_kind, _decl_hdr, decl_sig = find_enclosing_declaration(
        lines, sorry_line)
    if decl_sig:
        # Short (unqualified) owner name: the defs index is keyed by
        # short names, and a def's own signature names itself — that
        # self-reference is the correct attack target, never a refusal.
        owner_short = decl_name.rsplit(".", 1)[-1] if decl_name else None
        statement_sorry_defs = _statement_sorry_defs_in_signature(
            lines, decl_sig, owner_name=owner_short)
    if statement_sorry_defs:
        is_success = False
    elif is_success and decl_name:
        probe_module = (str(Path(relative_path).with_suffix(""))
                        .replace("/", ".").replace("\\", "."))
        try:
            ax = verifier.check_axioms(
                probe_module, fail_on_sorry=True, timeout=180,
                declarations=[decl_name])
            if ax.get("has_sorry"):
                target_sorry_ax = True
                is_success = False
                axiom_probe_note = (
                    f"#print axioms {decl_name} -> "
                    + ", ".join(ax.get("axioms") or ["sorryAx"]))
            elif not ax.get("success"):
                axiom_probe_note = (
                    "axiom probe inconclusive ("
                    + str(ax.get("error", "no_axiom_output")) + ")")
        except Exception as _ax_err:
            # A flaky/unavailable axiom probe must not flip a valid
            # verification to failure: stage 2 refuses on positive
            # sorryAx evidence only (#21298).
            axiom_probe_note = f"axiom probe skipped ({_ax_err})"

    # Extract residual goals from cascade errors (lines starting with ⊢)
    residual_goals = []
    cascade_text = "\n".join(cascade_errors)
    for line in cascade_text.split("\n"):
        stripped = line.strip()
        if stripped.startswith("⊢ ") or stripped.startswith("| ⊢ "):
            goal = stripped.lstrip("| ").lstrip("⊢ ").strip()
            if goal and goal not in residual_goals:
                residual_goals.append(goal)

    # Build error message with context
    if has_direct_error:
        error_msg = "\n".join(direct_errors)
        error_type = "tactic_failed"
    elif has_cascade_error:
        error_msg = (
            "Tactic left UNSOLVED GOALS. The tactic at line "
            f"{sorry_line} executed but did not close all goals. "
            "Cascade error:\n" + "\n".join(cascade_errors[:2])
        )
        error_type = "unsolved_goals"
    elif has_distant_error:
        # P2: errors outside the nearby window mean the replacement broke
        # something elsewhere in the file. Report first 2 distant errors.
        error_msg = (
            f"Tactic at line {sorry_line} compiles locally but introduced "
            f"errors at distant lines. File may be broken elsewhere:\n"
            + "\n".join(distant_errors[:2])
        )
        error_type = "distant_errors"
    elif statement_sorry_defs:
        # #21298: diagnosed BEFORE implicit_sorry — a sorry-defined statement
        # is the more specific reading of a warning-carrying probe (the def's
        # own ``declaration uses `sorry` `` warning), and the message that
        # redirects the prover at the real debt (the def, not the theorem).
        names = ", ".join(
            f"{d['name']} (def at line {d['def_line']})"
            for d in statement_sorry_defs)
        error_msg = (
            f"Tactic at line {sorry_line} compiles, but the STATEMENT of the "
            f"enclosing declaration unfolds through a sorry-defined def: "
            f"{names}. The hole lives in the statement (``def ... := sorry``), "
            f"not the proof: any tactic closes a sorryAx goal and the real "
            f"debt is the def itself. Treat as FALSE POSITIVE "
            f"(DEMO 65, #21298)."
        )
        error_type = "statement_depends_on_sorry"
    elif implicit_sorry_in_probe:
        # P3 (Epic #1500): the probe compiled with no error but Lean emitted
        # ``declaration uses 'sorry'`` — the replacement tactic fell back to
        # an implicit sorry (``apply?`` / ``exact?`` / ``solve_by_elim``).
        # This is a FALSE POSITIVE on success; the real sorry count is flat.
        n_implicit = count_implicit_sorries(raw_output, only_file=tmp_path.name)
        error_msg = (
            f"Tactic at line {sorry_line} compiled but emitted "
            f"{n_implicit} 'declaration uses sorry' warning(s) — likely "
            f"apply?/exact? fallback. Treat as FALSE POSITIVE "
            f"(see Epic #1500)."
        )
        error_type = "implicit_sorry"
    elif target_sorry_ax:
        error_msg = (
            f"Tactic at line {sorry_line} compiles, but the target "
            f"declaration transitively depends on sorryAx ({axiom_probe_note}). "
            f"The proof is vain — the debt sits in the statement's "
            f"dependencies (#21298)."
        )
        error_type = "transitive_sorry_ax"
    else:
        error_msg = ""
        error_type = None

    # Write-back on success (Epic #1453 false-success fix, 2026-06-23).
    # Everything above only proves the replacement compiles in an isolated
    # _SorryVerify.lean copy; the REAL file is never modified. Callers that
    # trust result["success"] therefore saw proof_found=True while the real
    # sorry count stayed flat. When persist_on_success is set, write the
    # replacement to the real file and rebuild the REAL module to confirm,
    # restoring the original content on any failure so the file is never left
    # broken or with a regressed proof.
    persisted = False
    real_build_ok = None
    # Champs d'absence de verdict (None / False quand un verdict a eu lieu).
    verdict_absent = None
    organ_refused = False
    organ_refused_reason = None
    if is_success and persist_on_success:
        original_content = content
        try:
            # #21323: `subdir` was never assigned in this scope — the write-back
            # raised NameError BEFORE touching the real file, so persist_on_success
            # never worked (and crashed its caller, workflow.py's verify loop).
            # Derive the project-relative path from project_dir, the same re-rooting
            # probe_relative_path applies to the probe (see its docstring).
            real_relative = (Path(filepath).resolve()
                             .relative_to(Path(project_dir).resolve()).as_posix())
            Path(filepath).write_text(new_content, encoding="utf-8", newline="")
            real_result = verifier.verify_project_file(real_relative, force=True)
            # #1453 (passe 27) : un REFUS d'admission de l'organe (rc == -2)
            # ne veut pas dire « le module compile » — AUCUN build n'a tourne.
            # La sortie brute est alors vide (ou sans diagnostic Lean), donc
            # les trois tests ci-dessous (real_has_error / implicit_sorry /
            # sorry_dropped) passeraient tous, et la substitution serait
            # persistee comme verifiee alors que rien n'a ete compile. Le
            # re-verify finale traite deja ce cas comme un refus
            # (_ReverifyUnknown("organ_refused"), provers.py) : le chemin de
            # persistance doit rendre la meme decision.
            organ_refused = bool(real_result.get("organ_refused"))
            real_output = real_result.get("raw_output", "") or ""
            # Real module must be error-free, carry no implicit-sorry warning,
            # and the textual sorry count must strictly drop (the replacement
            # genuinely removed a sorry rather than compiling around it or
            # re-introducing one, e.g. a returned `simp; sorry`).
            real_has_error = bool(re.search(r"\berror:", real_output))
            # Delegate to the organ instead of a divergent substring copy —
            # count_implicit_sorries is the single parser for implicit-sorry
            # warnings (its quote-class regex is widened by #21324 for the
            # v4.33 backticked wording).
            implicit_sorry = count_implicit_sorries(real_output) > 0
            sorry_dropped = (count_real_sorries(new_content)
                             < count_real_sorries(original_content))
            # Fail closed on a rebuild that produced NO verdict (#24581):
            # the three checks above read an empty output as "clean" -- an
            # organ refusal would otherwise be written back as a proven
            # replacement. Restore the original and report the cause.
            real_absence, real_detail = build_verdict_absence(real_result)
            if real_absence:
                Path(filepath).write_text(original_content, encoding="utf-8", newline="")
                is_success = False
                real_build_ok = False
                error_type = f"persist_{real_absence}"
                if organ_refused:
                    error_msg = (
                        "Replacement compiled in isolation but the real module "
                        "rebuild was REFUSED by the organ (no build ran): "
                        f"{real_result.get('organ_refused_reason') or '(no reason)'}. "
                        "Original restored — an absent build is not a clean build."
                    )
                    if real_output:
                        error_msg += "\n" + real_output[:400]
                else:
                    error_msg = (
                        "Replacement compiled in isolation but the real module "
                        f"rebuild produced NO VERDICT ({real_absence}: "
                        f"{real_detail}). Original restored."
                    )
                verdict_absent = real_absence
                organ_refused_reason = (
                    str(real_result.get("organ_refused_reason") or "") or None
                    if organ_refused else None)
            elif real_has_error or implicit_sorry or not sorry_dropped:
                Path(filepath).write_text(original_content, encoding="utf-8", newline="")
                is_success = False
                real_build_ok = False
                error_type = "persist_build_failed"
                error_msg = (
                    "Replacement compiled in isolation but the real module "
                    "rebuild was rejected (real_error="
                    f"{real_has_error}, implicit_sorry={implicit_sorry}, "
                    f"sorry_dropped={sorry_dropped}). Original restored."
                )
                if real_output:
                    error_msg += "\n" + real_output[:400]
            else:
                persisted = True
                real_build_ok = True
        except OSError as _persist_err:
            try:
                Path(filepath).write_text(original_content, encoding="utf-8", newline="")
            except OSError:
                pass
            is_success = False
            real_build_ok = False
            error_type = "persist_io_error"
            error_msg = f"Failed to persist replacement to real file: {_persist_err}"
        except ValueError as _persist_err:
            # filepath outside project_dir: relative_to raised BEFORE any
            # write, so the real file was never touched — nothing to restore.
            # Handled inside the persist contract instead of crashing the
            # caller (the same escape class the #21323 NameError had).
            is_success = False
            real_build_ok = False
            error_type = "persist_path_outside_project"
            error_msg = (
                "Cannot persist: filepath is outside project_dir "
                f"({_persist_err}); real file untouched."
            )

    return {
        "success": is_success,
        "errors": error_msg,
        "raw_error": error_msg[:500],
        "error_type": error_type,
        "residual_goals": residual_goals,
        "distant_errors": distant_errors,  # P2: expose for caller inspection
        "all_errors": result.get("errors", ""),
        "time_s": result.get("time_s", 0),
        "backend": result.get("backend", ""),
        "persisted": persisted,  # #1453: real file now holds the replacement
        "real_build_ok": real_build_ok,  # real-module rebuild verdict (or None)
        # #24545: the line the replacement ACTUALLY landed on. The P5
        # relocation above may have moved the target (frozen line empty ->
        # nearest sorry within 30 lines), so the caller cannot assume the
        # requested line is the proved one. The latch binds to this line.
        "resolved_sorry_line": sorry_line,
        # #21298 guard: stage 1 (statement sorry-defs) and stage 2 (target
        # axiom probe) evidence, for caller-side reporting/telemetry.
        "statement_sorry_defs": statement_sorry_defs,
        "axiom_probe": axiom_probe_note or None,
        # #24581: absence de verdict (sonde OU rebuild reel) et cause d'organe.
        "verdict_absent": verdict_absent,
        "organ_refused": organ_refused,
        "organ_refused_reason": organ_refused_reason,
    }


def suggest_decomposition(goal: str) -> list:
    """Suggest top-down decomposition steps for complex goals.

    Returns a list of 'have' sub-goals to break the proof into manageable steps.
    Used by B.4 to force decomposition for ∀/∃/∧/↔ goals.

    Returns:
        list of dicts with 'name', 'type', 'hint' for each suggested have-step
    """
    suggestions = []

    if not goal:
        return suggestions

    # Universal quantifier: ∀ x, P x → decompose into intro + separate claim
    if "∀" in goal or "forall" in goal.lower():
        suggestions.append({
            "name": "h_forall",
            "type": "intro the universally quantified variable(s), then prove the body",
            "hint": "Use `intro` or `intros` first, then focus on the body goal",
        })

    # Existential: ∃ x, P x → decompose into `use` + proof of property
    if "∃" in goal or "Exists" in goal:
        suggestions.append({
            "name": "h_exists",
            "type": "provide a witness with `use`, then prove the property holds",
            "hint": "Use `use <witness>` to provide the existential witness, then prove P witness",
        })

    # Conjunction: P ∧ Q → decompose into two separate sub-proofs
    if "∧" in goal or ("And" in goal and "(" in goal):
        suggestions.append({
            "name": "h_and_left",
            "type": "prove the left conjunct first",
            "hint": "Use `constructor` or `exact And.intro` to split into two goals",
        })

    # Biconditional: P ↔ Q → decompose into two implications
    if "↔" in goal or "Iff" in goal:
        suggestions.append({
            "name": "h_iff_fwd",
            "type": "prove the forward direction P → Q",
            "hint": "Use `constructor` or `Iff.intro` to split into fwd and bwd",
        })

    # Implication chain: nested → → →
    arrow_count = goal.count("→") + goal.count("->")
    if arrow_count >= 2:
        suggestions.append({
            "name": "h_impl_chain",
            "type": "decompose implication chain with `intro` step by step",
            "hint": "Use `intro` repeatedly to name each hypothesis, then prove conclusion",
        })

    # Negation: ¬ P → usually needs intro + absurdum or specific lemma
    if "¬" in goal or "Not " in goal:
        suggestions.append({
            "name": "h_neg",
            "type": "prove by contradiction: assume P and derive False",
            "hint": "Use `intro h` to get h : P, then derive False from h and existing hypotheses",
        })

    return suggestions


# ─── #9402: reusable CLI for PR-body sorry counts ─────────────────────────
# Replaces the raw `grep -c sorry` prescribed in anti-regression.md and
# pr-review-discipline.md §B.1, which over-counts prose mentions in Lean
# comments/docstrings. Usage:
#   python -m prover.lean_utils path/to/File.lean        # "9<TAB>File.lean"
#   python prover/lean_utils.py File.lean --quiet        # just the grand total
# Returns 0 on a file whose every "sorry" sits in a comment/docstring.


def _main_cli() -> int:
    import argparse

    parser = argparse.ArgumentParser(
        prog="lean_utils",
        description=(
            "Count REAL sorry tokens (comment-stripped, word-bounded) in one or "
            "more Lean files. Use this instead of the raw substring grep in PR "
            "bodies (#9402): substring counts over-count prose mentions."
        ),
    )
    parser.add_argument("files", nargs="+", help="one or more .lean files")
    parser.add_argument(
        "-q", "--quiet", action="store_true",
        help="print only the grand total (a single number), no per-file lines",
    )
    args = parser.parse_args()

    grand = 0
    for filepath in args.files:
        n = count_real_sorries(Path(filepath).read_text(encoding="utf-8"))
        grand += n
        if not args.quiet:
            print(f"{n}\t{filepath}")
    if args.quiet:
        print(grand)
    elif len(args.files) > 1:
        print(f"{grand}\t(total)")
    return 0


if __name__ == "__main__":
    raise SystemExit(_main_cli())
