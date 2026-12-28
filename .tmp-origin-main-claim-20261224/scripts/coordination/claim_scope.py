#!/usr/bin/env python3
"""LECTURE de la clause `paths:` -- module pur (T7 de #26364).

Ce module porte la COUCHE DE LECTURE de la clause `paths:` d'un marqueur de
claim : la lecture de la clause elle-même, l'appariement des motifs qu'elle
déclare, et l'algèbre des périmètres (intersection, portée, création). Les
quatre fonctions visées par la tranche sont ici :

  * `_extract_paths_clause` -- la clause `paths:` d'une ligne de marqueur ;
  * `_unparseable_scope_in` -- le témoin des motifs INPARSABLES ;
  * `_scope_is_creation` -- le témoin des périmètres à CRÉER ;
  * `_filter_by_claim_scope` -- le filtrage des lanes disjointes.

Le module est PUR : il ne lit aucun fichier, n'ouvre aucune connexion, ne
consulte aucune horloge, n'écrit rien et n'appelle aucun sous-processus. Du
monde, il ne reçoit qu'une MESURE -- la liste des chemins suivis, injectée
par l'appelant -- et il n'en fait qu'un calcul : les verdicts qu'il rend ne
dépendent que de ses arguments. La pureté est prouvée sur son ARBRE
SYNTAXTIQUE par `scripts/tests/test_claim_scope.py` (aucun import hors
`os`/`re`/`fnmatch`/`typing`, aucun appel d'I/O, aucun import de l'organe).

La frontière est un contrat, pas une intention : l'organe
(`scripts/coordination/claim_grammar.py`) IMPORTE ce module et n'en sort
jamais ; ce module n'importe JAMAIS l'organe (ce serait une boucle).
L'organe garde les EFFETS : il marche l'arbre suivi (`git ls-files`, local),
il mesure le monde et il émet les verdicts. Ici, on décide.

Les quatre noms restent EXPOSÉS par l'organe : `claim_grammar` les importe
tous, son espace de noms ne change donc pas d'un iota -- aucun appelant ne
peut observer la scission. L'équivalence avec l'organe d'AVANT est prouvée
hors dépôt par le harnais `/workspace/eq_t7_82/harnais.py` (scénarios, cas,
exécutions, écarts) et son témoin négatif (une copie SABOTÉE de l'organe
d'après doit faire rougir le harnais).

Les numéros d'issue (#NNNNN) cités dans les commentaires renvoient aux
incidents fondateurs mesurés dans l'organe d'origine -- ils y sont pour ne
pas les redécouvrir.
"""
from __future__ import annotations

import os
import re
from functools import lru_cache
from typing import Any, Protocol


class _Evenement(Protocol):
    """Le contrat d'un événement de claim lu par ce module.

    L'organe construit ses événements (`ClaimEvent`, un `dict`) ; ce module
    n'importe JAMAIS l'organe -- ce serait une boucle, puisque l'organe
    importe ce module. Il lit donc le CONTRAT, pas la classe.
    """

    def get(self, clef: str, defaut: Any = None) -> Any:
        ...
# #32186 -- le quantificateur imbriqué `{1,6}` × `*` rendait le découpage
# AMBIGU : une suite de N caractères de décoration se découpait en un nombre
# exponentiel de façons, et le backtracking du moteur explosait sur une simple
# règle Markdown (`-----`) -- des MINUTES pour un seul commentaire. Une
# décoration par groupe rend le découpage UNIQUE : le langage reconnu est
# identique (une suite de caractères de décoration, espaces optionnels), mais
# l'exploration redevient linéaire.
_DECOR = r"(?:[#>*+\-→➡➜»•–—][ \t]*)*"


# The token is OPTIONAL; the lane stays REQUIRED (an override without a named
# beneficiary is unattributed, per existing semantics). Capture groups:
# 1 = comma-separated path list (already stripped of surrounding spaces).
# Recognised on [CLAIMED], [RELEASED] (attached; the reducer treats release as
# a full lane-close, so the scope is informational there), [OVERRIDE], and
# [CLAIMED-AMEND] (#13022: the clause is the whole point of an amend -- it
# names the corrected/union scope that replaces the lane's previous claim).
# #22445 -- [DELIVERED] honours the clause too. It is a CLOSE marker, but the
# v2 conditional reducer re-marks it as an ACTIVE OPEN claim while its PR is
# OPEN/MERGED (`_resolve_delivered_v2`), so the lane keeps occupying the
# issue: with the clause ignored, a lane that delivered a BOUNDED slice
# re-locked the whole umbrella as epic-wide -- the exact opposite of the
# protocol's advice to declare `paths:` and stop blocking siblings. On the
# CLOSED branch the event is popped and the scope stays informational, same as
# [RELEASED]. A dead glob still lifts the re-marked claim back to epic-wide
# (`empty_scope`, #10958), so this widening cannot fail open.
# Same leading-decoration tolerance as `_MARKER_RE` (#10906). In practice the
# reducer feeds this regex the `_line_for_match` output (which starts at the
# `[`), so the legacy `^[ \t]*\[` anchor already worked -- the prefix group is
# defense-in-depth for direct calls on a full decorated marker line. The path
# list capture deliberately does NOT strip a trailing `**`/`__` (closing pair
# of a bold-wrapped claim): `paths: dir/**` is a legitimate recursive glob,
# indistinguishable from a closing decorator by suffix alone. Trailing `*` in
# fnmatch matches empty, so a captured `glob**` still matches `glob`.
# #23720 (2026-10-31, lane myia-ai-01:CoursIA-2) -- la clause canonique est
# le SEGMENT FINAL de la ligne du marqueur (`-- paths: g1, g2`). Le motif
# ci-dessous lit donc la **derniere** occurrence du mot-cle sur la ligne :
# le quantificateur `[^\n]*` est désormais **greedy** (il etait non-greedy),
# de sorte que le moteur backtracke depuis la fin de ligne.
#
# Pourquoi : une lane qui ecrit "une clause `paths:` ..." dans le texte
# d'INTENTION de son marqueur detonait le parseur -- le mot-cle etait lu au
# premier endroit, la truncation d'annotation (` -- `) coupait le reste, et la
# portee rendue etait un jeton MORT ("`"), c'est-a-dire une claim epic-wide
# (fail-closed #10958/#11098) : la lane se verrouillait elle-meme sur
# l'issue entiere. Mesure sur `main` au tip `3c599591c2d2` :
#
#   '[CLAIMED] lane X -- une clause `paths:` (backticks) -- paths: a.py'
#     -> portee rendue : ["`"]      (avant #23720)
#     -> portee rendue : ["a.py"]   (apres #23720)
#
# Le lookbehind `(?<![`"'\w])` refuse une occurrence **encadree** (backtick,
# guillemet) ou precedee d'un caractere de mot : une mention en prose n'est
# pas une clause. Une occurrence en MARQUE (`**paths:**`) reste acceptee --
# la decoration n'est pas un mot.
_PATHS_CLAUSE_RE = re.compile(
    r"(?im)^[ \t]*" + _DECOR + r"(?:\*\*|__)?[ \t]*\[\s*(?:CLAIMED-AMEND|CLAIMED|RELEASED|DELIVERED|OVERRIDE)\s*\][^\n]*(?<![`\"'\w])paths\s*:\s*([^\n]+?)\s*$"
)


# #10958 -- the annotation suffix separator. Fleet claims append a trailing
# annotation after the glob list: `paths: a/** -- 2026-08-11T18:10Z` (body
# timestamp) or `paths: .../** — Phase 2 : ...` (prose rationale). The clause
# regex swallows it into the LAST glob, which then matches no tracked file and
# the claim silently ends up non-blocking (fail-open). The separator must be
# whitespace-delimited on BOTH sides so a `foo--bar.py` (internal dashes, no
# spaces) is never cut. Em/en dashes are included because fleet markers use
# both (` -- ` in timestamps, ` — ` in prose rationales).
_ANNOTATION_SUFFIX_RE = re.compile(r"\s+(?:--|—|–)\s+")


# #12052 -- the parenthetical annotation separator. Fleet markers sometimes
# append a prose parenthetical after the glob list (often a tranche or phase
# label): `paths: MyIA.AI.Notebooks/GenAI/** (Phase 2, tranche A)`. Without
# this separator, the parenthetical rides the LAST glob into `_split_paths_brace_aware`
# where the comma inside the parens splits it further -- yielding one or more
# GLOB-FREE fragments that fnmatch will never match (e.g. `tranche A)`), so
# the scoped claim silently ends up with a PARTIALLY-DEAD scope and is
# lifted to epic-wide by `_empty_scope_in` (fail-CLOSED, not fail-open -- a
# broken claim is not a permissive claim). The separator requires a SPACE
# before the opening paren so legitimate filename characters (e.g. a glob
# with a paren in it -- rare but possible) are not cut.
_PAREN_ANNOTATION_RE = re.compile(r" \(")


# #23720 -- les wrappers d'un jeton de chemin. Une lane qui ecrit son chemin
# entre backticks ou guillemets (`paths: \`a/b.py\``) produisait un glob qui
# ne matche AUCUN fichier suivi : la portee etait lue morte, donc la claim
# devenait epic-wide (fail-closed #10958/#11098) et verrouillait l'issue
# entiere au lieu du fichier vise. Le retrait des wrappers est fait ICI, a la
# lecture, ce qui repare aussi les claims DEJA poses -- aucune re-emission
# du claim n'est demandee a la lane.
_PATH_TOKEN_WRAPPERS = ("`", '"', "'")


def _normalize_path_token(token: str) -> str:
    r"""Strip the surrounding backticks/quotes of a declared path token.

    `paths: \`a/b.py\`` and `paths: a/b.py` must denote the SAME scope:
    otherwise the claim's scope and the caller's `--paths` are compared as
    two spellings of one path, and the comparison yields nothing.

    The wrappers are removed only when they are **paired** (`\\`a/b.py\\``,
    `"a/b.py"`, `'a/b.py'`), and the stripping repeats so a doubly-wrapped
    token (`\\`\\`a/b.py\\`\\``) is unwrapped too. A quote in the MIDDLE of a
    filename is left untouched -- only the edges are decoration.

    A token that carried nothing but wrappers normalises to the empty
    string; the caller drops it (a scope made only of decoration was dead
    before as well -- it simply said so more clearly).
    """
    t = token.strip()
    unwrapped = True
    while unwrapped and len(t) >= 2:
        unwrapped = False
        head, tail = t[0], t[-1]
        if head in _PATH_TOKEN_WRAPPERS and head == tail:
            t = t[1:-1].strip()
            unwrapped = True
    # Unbalanced leftovers (a single stray quote at one edge) are decoration
    # too -- `fnmatch` would never match them.
    return t.strip("`\"'").strip()


def _split_paths_brace_aware(raw: str) -> list[str]:
    """Split a comma-separated path list on commas OUTSIDE `{...}` groups.

    A scope like `search-{6,8,9}-*.yaml` uses commas as brace alternatives,
    not as list separators. A naive `raw.split(",")` fragments it into
    `["search-{6", "8", "9}-*.yaml"]` -- three invalid globs that `fnmatch`
    will never match, so the claim silently ends up EPIC-WIDE by accident
    (#10597). This splitter tracks brace depth and only splits on depth-0
    commas, keeping each brace group intact. Empty fragments from stray
    commas are dropped (`paths: a, , b` -> `["a", "b"]`).

    #23720 -- each fragment is then NORMALIZED (`_normalize_path_token`):
    the backticks/quotes a lane wrapped its path in are decoration, not part
    of the path. The normalization runs AFTER the brace-aware split, so a
    wrapped brace group (`` `search-{6,8,9}-*.yaml` ``) is first kept whole
    and then unwrapped -- it still expands into three matchable globs
    (#10597 preserved).
    """
    parts: list[str] = []
    buf: list[str] = []
    depth = 0
    for ch in raw:
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth = max(0, depth - 1)
        if ch == "," and depth == 0:
            parts.append("".join(buf).strip())
            buf = []
        else:
            buf.append(ch)
    parts.append("".join(buf).strip())
    return [t for t in (_normalize_path_token(p) for p in parts) if t]


def _expand_brace_groups(pattern: str) -> list[str]:
    """Expand a single `{a,b,c}` group into plain globs.

    fnmatch supports `*`, `?`, `[seq]`, `[!seq]` but NOT `{a,b}`. A pattern
    like `search-{6,8,9}-*.yaml` therefore matches nothing via fnmatch.
    This expands the FIRST brace group into sibling globs
    (`search-6-*.yaml`, `search-8-*.yaml`, `search-9-*.yaml`); nested
    groups would need recursion, but no scope in the fleet uses nesting.
    Patterns without braces are returned unchanged.
    """
    m = re.search(r"\{([^{}]*)\}", pattern)
    if not m:
        return [pattern]
    alts = [a for a in m.group(1).split(",") if a]
    if not alts:
        return [pattern]
    return [
        f"{pattern[:m.start()]}{alt}{pattern[m.end():]}" for alt in alts
    ]


def _extract_paths_clause(text: str | None) -> list[str] | None:
    """Parse the optional `paths: <comma-list>` clause from a marker line.

    Recognised on [CLAIMED], [RELEASED], [DELIVERED], [OVERRIDE], and
    [CLAIMED-AMEND] marker lines (#10342 introduced the clause for [OVERRIDE];
    #10419 extended it to [CLAIMED] and [RELEASED] so disjoint scoped claims no
    longer false-block each other on a multi-instance issue; #13022 added
    [CLAIMED-AMEND], where the clause names the replacement scope; #22445 added
    [DELIVERED], whose v2 re-marking as an active claim while its PR is
    OPEN/MERGED otherwise re-locked the whole umbrella epic-wide -- a bounded
    delivery must not narrow back into a full-lane lock). Returns
    the trimmed path list, or None when the
    clause is absent -- the marker is then EPIC-WIDE (legacy semantics: an
    unscoped [CLAIMED] blocks every other lane, an unscoped [OVERRIDE] closes
    every other lane). Brace groups are expanded to sibling globs so that
    `paths: search-{6,8,9}-*.yaml` yields three matchable patterns instead of
    one silently-EPIC-WIDE accident (#10597).

    #10597 -- hardener: a scope containing UNCLOSED braces (e.g.
    `paths: foo-{a,b-*.yaml`) cannot be parsed to a matchable glob set.
    After expansion, any pattern still containing `{` or `}` is reported
    via `_unparseable_scope_in`; the caller MUST treat such a claim as
    EPIC-WIDE (conservateur: in case of doubt, block rather than let
    through). See `_run_check` for the integration.

    #10958 -- annotation suffix: a trailing ` -- <rest>` (or ` — <rest>`)
    after the glob list is TRUNCATED before the split. The clause regex
    captures to end of line, so `paths: a/** -- 2026-08-11T18:10Z` used to
    yield the single glob `a/** -- 2026-08-11T18:10Z` -- which matches no
    tracked file, so the scoped claim never blocked anyone (fail-open). The
    separator is whitespace-delimited on both sides, so an INTERNAL unspaced
    dash sequence (`foo--bar.py`) survives untouched; the truncation cuts at
    the FIRST separator, so glob content after it stays out regardless of
    how the annotation is punctuated.

    #23720 -- the clause is read from the LAST unquoted occurrence of the
    keyword on the marker line (see `_PATHS_CLAUSE_RE`), and each resulting
    token is NORMALIZED (`_normalize_path_token`): a path wrapped in
    backticks or quotes denotes the same scope as the bare path. Without
    both, a claim written in a natural sentence could end up with a DEAD
    scope -- and a dead scope is read as epic-wide, which locks the whole
    issue instead of the file the lane meant to hold.
    """
    m = _PATHS_CLAUSE_RE.search(text or "")
    if not m:
        return None
    raw = m.group(1)
    m_suffix = _ANNOTATION_SUFFIX_RE.search(raw)
    if m_suffix:
        raw = raw[:m_suffix.start()]
    # #12052 -- cut a trailing parenthetical annotation off the glob list.
    # Mirrors the `_ANNOTATION_SUFFIX_RE` discipline: a ` (` (space +
    # opening paren) introduces prose, not a glob. Cutting at the FIRST one
    # keeps the entire prose annotation (whatever's between the parens) out
    # of the split. An internal paren (no leading space) is left untouched
    # -- legitimate filename characters.
    m_paren = _PAREN_ANNOTATION_RE.search(raw)
    if m_paren:
        raw = raw[:m_paren.start()]
    parts = _split_paths_brace_aware(raw)
    expanded: list[str] = []
    for p in parts:
        for e in _expand_brace_groups(p):
            expanded.append(e)
    return expanded or None


def _unparseable_scope_in(parts: list[str] | None,
                           tracked: list[str] | None = None) -> list[str]:
    """Return the subset of `parts` that look UNMATCHABLE: brace residue
    (`{` / `}`) OR a glob-free prose fragment (no `/`, no fnmatch meta).

    After `_extract_paths_clause` and `_expand_brace_groups`, any pattern
    residue containing braces is a SCOPE THAT FNMATCH WILL NEVER MATCH
    (fnmatch knows `*` `?` `[seq]` `[!seq]` -- not `{a,b}`). The safe
    read is to treat the claim as epic-wide (conservateur -- #10597
    acceptance #2). The list returned here is the witness, so the
    reducer and the JSON audit can surface it without re-parsing.

    #12052 -- a second class of unparseable residue: PROSE WITHOUT SLASHES OR
    METACHARACTERS (e.g. `tranche A)` after a parenthetical annotation split).
    Such a fragment survives the brace-aware comma split because it carries no
    `{` and no `,` at depth 0, but fnmatch still will not match it (fnmatch
    uses the entire string as a glob; a bare word like `tranche` matches only
    files literally named `tranche`). Pre-#12052 the witness silently skipped
    these and the dead-glob hardener (`_empty_scope_in`) was the only line of
    defence -- but `_empty_scope_in` requires a `git ls-files` walk and
    surfaces the problem AFTER the lift has already fired. This witness
    surfaces the FRAGMENT in the JSON so the declaring lane can SEE the
    truncation was incomplete. Empty when the scope is fully parseable.
    Empty on `parts is None` (no clause -> epic-wide semantics handled by
    the caller).

    #19435 -- a THIRD class accepted: a bare word (no `/`, no fnmatch meta)
    that is the LITERAL NAME of a tracked file at the repo root (e.g.
    `_quarto.yml`, `Makefile`, `LICENSE`). The fnmatch semantics treat a
    bare word as a literal filename; if the word matches a tracked file,
    the glob is well-formed. The check accepts these when `tracked` is
    provided (caller has done a `git ls-files` walk); without `tracked`,
    the bare word is still residue (fail-CLOSED outside a git repo).
    Empty `parts` -> empty witness (caller semantics).
    """
    if not parts:
        return []
    fnmatch_metas = set("*?[!")
    tracked_set = set(tracked) if tracked else None
    residue: list[str] = []
    for p in parts:
        if "{" in p or "}" in p:
            residue.append(p)
            continue
        # A glob contains at least one path separator OR one fnmatch meta.
        # A bare word without either is prose that fnmatch will treat as a
        # literal filename (matching only the literal string). Two cases
        # are accepted as well-formed:
        #   1. the bare word is a TRACKED FILE at the repo root (#19435) --
        #      fnmatch will match it against the literal filename.
        #   2. (n/a) the glob is genuinely unmatchable: any other bare
        #      word is residue and lifts the claim to epic-wide (#12052).
        if "/" not in p and not any(m in p for m in fnmatch_metas):
            if tracked_set is not None and p in tracked_set:
                continue
            residue.append(p)
    return residue


def _empty_scope_in(parts: list[str] | None,
                    tracked: list[str] | None) -> list[str]:
    """Return the subset of `parts` matching ZERO tracked files (#10958).

    The dead-glob witness: unlike `_unparseable_scope_in` (a parse residue),
    this requires the `git ls-files` walk, so the caller passes `tracked`
    (fetched once per check). Returns [] when `tracked` is None -- the walk
    failed (not a repo, git missing): we cannot prove deadness, so the
    fail-safe lift does NOT fire (best-effort, mirroring the lint). A
    NON-empty result means the glob locks nothing; `_filter_by_claim_scope`
    treats an ENTIRELY-dead scope as epic-wide (a broken claim is not a
    permissive claim).
    """
    if not parts or tracked is None:
        return []
    return [p for p in parts if not _glob_matches_tracked(p, tracked)]


@lru_cache(maxsize=8192)
def _compiled_path_pattern(pattern: str) -> re.Pattern[str]:
    """fnmatch regex for one raw pattern under the current platform rules."""
    from fnmatch import translate
    return re.compile(translate(os.path.normcase(pattern)))


@lru_cache(maxsize=65536)
def _normcase_path(path: str) -> str:
    return os.path.normcase(path)


@lru_cache(maxsize=262144)
def _path_matches_pair(path: str, pattern: str) -> bool:
    """Match one immutable (path, pattern) pair, memoized above.

    The glob is compiled to a regex by ``_compiled_path_pattern`` and matched
    with ``re.match`` against the ``os.path.normcase``-normalized FULL path.
    The BASENAME fallback applies ONLY to a glob-meta pattern (``*.lean``): a
    LITERAL pattern -- the common dispatch form ``path/to/file.py`` --
    designates the ROOT file of that name, so ``README.md`` no longer catches
    every nested README. The verdict is a pure function of its two immutable
    ``str`` arguments, so the (bounded, ``maxsize=262144``) memo can never
    change it; Windows normcase and separator behavior are retained.
    """
    fallback = path.rsplit("/", 1)[-1] if _GLOB_META.search(pattern) else path
    regex = _compiled_path_pattern(pattern)
    return (regex.match(_normcase_path(path)) is not None
            or regex.match(_normcase_path(fallback)) is not None)


@lru_cache(maxsize=8192)
def _expanded_path_pattern(pattern: str) -> tuple[str, ...]:
    """Brace expansion for one immutable caller pattern."""
    return tuple(_expand_brace_groups(pattern))


def _path_matches(path: str, patterns: list[str]) -> bool:
    """Return True if `path` matches any of the caller-provided patterns.

    Each pattern is a glob (fnmatch.fnmatch case-sensitive, `*` / `?` /
    `[abc]`); plain substrings without glob meta are also matched (covers
    the common dispatch form `path/to/file.py`). A literal is anchored at
    the ROOT; a worker who filters the web UI by filename pastes the glob
    form (`*name`) to get the basename match.

    Brace groups (`{a,b}`) are expanded first, so `--paths
    'sel/{6,8}-*.yaml'` behaves like the fs-shell glob a worker means
    (#10597) instead of silently matching nothing.

    A glob-meta pattern is anchored to the basename of the path AND to the
    full path, so `*.lean` matches `knot_lean/Foo.lean` AND `Foo.lean`
    alone. A LITERAL pattern is anchored to the ROOT: `README.md` is the
    root README, not every nested README -- the universal basename form is
    explicit (`*README.md`).
    """
    return _path_matches_cached(path, tuple(patterns))


@lru_cache(maxsize=262144)
def _path_matches_cached(path: str, patterns: tuple[str, ...]) -> bool:
    """#24824 -- memoise le verdict par (chemin, motifs) : les deux sont
    invariants d'une issue a l'autre dans le batch, seule la liste suivie
    change (memoisee par racine). Fonction pure de ses deux arguments, donc
    la memoisation ne peut changer aucun verdict."""
    for pat in patterns:
        for p in _expanded_path_pattern(pat):
            if _path_matches_pair(path, p):
                return True
    return False


# #22983 -- les caracteres qui rendent un motif non litteral pour `fnmatch`
# (`*`, `?`, `[...]`). `{`/`}` sont exclus : les groupes d'accolades sont
# deployes par `_expand_brace_groups` AVANT ce test, donc un motif porte
# de `{` a ce stade est deja deploye en litteraux.
_GLOB_META = re.compile(r"[*?\[]")


def _norm_pairs(tracked) -> list[tuple[str, str]]:
    """Paires (chemin normalise, nom de base normalise) de la liste donnee."""
    if isinstance(tracked, _TrackedFiles):
        return tracked.norm_pairs
    return [(os.path.normcase(p), os.path.normcase(p.rsplit("/", 1)[-1]))
            for p in tracked]


# #24824 -- memo par (charge, identite + generation de la liste suivie) pour
# les fonctions pures de (charge, tracked). `tracked` est l'objet
# _TrackedFiles memoise par racine (_TRACKED_FILES_MEMO), jamais mute en
# place en production ; la cle porte _gen, que _TrackedFiles._invalidate()
# incremente a chaque mutation, donc un resultat ne peut jamais etre servi
# stale contre une liste mutee (contrat test 3031/3040). Reference FORTe vers
# la liste dans la valeur : son id() n'est pas reutilise tant que l'entree
# vit. Une liste brute (mutable) n'est jamais memoisee ; le bornage efface
# (re-calcule). Jamais un verdict faux.
_MISS = object()


class _TrackedScopedMemo:
    """Memo bornee des fonctions pures de (charge, liste suivie)."""

    __slots__ = ("_d", "_max")

    def __init__(self, maxsize: int) -> None:
        self._d: dict = {}
        self._max = maxsize

    def get(self, payload, tracked):
        if isinstance(tracked, _TrackedFiles):
            hit = self._d.get((payload, id(tracked), tracked._gen), _MISS)
            if hit is not _MISS:
                return hit[1]
        return _MISS

    def put(self, payload, tracked, value) -> None:
        if not isinstance(tracked, _TrackedFiles):
            return
        if len(self._d) >= self._max:
            self._d.clear()
        self._d[(payload, id(tracked), tracked._gen)] = (tracked, value)


_GLOB_TRACKED_MEMO = _TrackedScopedMemo(16384)


def _glob_matches_tracked(glob: str, tracked: list[str]) -> bool:
    """True when at least one tracked file matches the glob (fnmatch, basename-or-full).

    #22983 -- le motif est compile UNE FOIS par glob, et non une fois par
    chemin compare. Mesure du 2026-11-05 (profil sur `_run_check`) : le
    check d'un issue coutait 0,94 s, dont 87 % dans ce matching --
    731 448 `normcase` et 365 352 `translate` pour trois checks, parce que
    `fnmatch.fnmatch` normalise et retranscrit le motif a chaque chemin.
    La correction compile le motif une fois et normalise le chemin une
    fois.

    **La semantique est inchangee** : `fnmatch.fnmatch(n, p)` vaut
    exactement `re.match(translate(normcase(p)), normcase(n))`, et le nom
    de base reste calcule sur le chemin BRUT separe par `/` -- le separer
    apres `normcase` serait faux sous Windows, ou `normcase` transforme
    les separateurs de chemin en antislash et le nom de base ne serait
    plus extrait.
    """
    cached = _GLOB_TRACKED_MEMO.get(glob, tracked)
    if cached is not _MISS:
        return cached
    result = _glob_matches_tracked_uncached(glob, tracked)
    _GLOB_TRACKED_MEMO.put(glob, tracked, result)
    return result


def _glob_matches_tracked_uncached(glob: str, tracked: list[str]) -> bool:
    """Corps de `_glob_matches_tracked`, sans memo (balayage par glob)."""
    from fnmatch import translate
    patterns = _expand_brace_groups(glob)
    if not patterns:
        return False

    # #22983 -- motif LITTERAL (aucun caractere special de `fnmatch`) :
    # resolution par table de hachage, sans balayer les chemins. Un
    # litteral n'a pas de caractere special, donc `fnmatch` le traite
    # comme une comparaison d'egalite -- sur le chemin complet OU sur le
    # nom de base, comme le matching general.
    if all(not _GLOB_META.search(p) for p in patterns):
        norm = [os.path.normcase(p) for p in patterns]
        if isinstance(tracked, _TrackedFiles):
            if any(p in tracked.exact_paths for p in norm):
                return True
            return any(p in tracked.exact_bases for p in norm)
        for path in tracked:
            npath = os.path.normcase(path)
            nbase = os.path.normcase(path.rsplit("/", 1)[-1])
            if npath in norm or nbase in norm:
                return True
        return False

    regexes = []
    for pat in patterns:
        regexes.append(re.compile(translate(os.path.normcase(pat))))
    for npath, nbase in _norm_pairs(tracked):
        for rx in regexes:
            if rx.match(npath) or rx.match(nbase):
                return True
    return False


class _TrackedFiles(list):
    """Liste des fichiers suivis, avec ses formes normalisees en cache.

    #22983 -- `normcase` etait appele deux fois par chemin compare, et le
    chemin etait compare a chaque glob : ~5,2 M appels pour 40 numeros.
    Les formes normalisees sont calculees ici, UNE FOIS par liste.
    """

    __slots__ = ("_norm", "_exact", "_bases", "_gen")

    def __init__(self, items):
        super().__init__(items)
        self._norm = None
        self._exact = None
        self._bases = None
        self._gen = 0

    def _invalidate(self):
        self._norm = self._exact = self._bases = None
        # #24824 -- toute mutation change la generation : la memo de
        # _matching_tracked_indices (clee sur _gen) ne sert donc jamais un
        # resultat stale contre une liste mutee (contrat test 3031/3040).
        self._gen += 1

    def __setitem__(self, key, value):
        super().__setitem__(key, value)
        self._invalidate()

    def __delitem__(self, key):
        super().__delitem__(key)
        self._invalidate()

    def append(self, item):
        super().append(item)
        self._invalidate()

    def extend(self, items):
        # An iterator can fail after partially extending the list.
        try:
            super().extend(items)
        finally:
            self._invalidate()

    def insert(self, index, item):
        super().insert(index, item)
        self._invalidate()

    def pop(self, index=-1):
        item = super().pop(index)
        self._invalidate()
        return item

    def remove(self, item):
        super().remove(item)
        self._invalidate()

    def clear(self):
        super().clear()
        self._invalidate()

    def reverse(self):
        super().reverse()
        self._invalidate()

    def sort(self, *args, **kwargs):
        try:
            super().sort(*args, **kwargs)
        finally:
            self._invalidate()

    def __iadd__(self, items):
        self.extend(items)
        return self

    def __imul__(self, count):
        super().__imul__(count)
        self._invalidate()
        return self

    @property
    def norm_pairs(self) -> list[tuple[str, str]]:
        """Paires (chemin normalise, nom de base normalise)."""
        if self._norm is None:
            self._norm = [
                (os.path.normcase(p), os.path.normcase(p.rsplit("/", 1)[-1]))
                for p in self
            ]
        return self._norm

    @property
    def exact_paths(self) -> set[str]:
        """Chemins normalises, pour la resolution O(1) des motifs litteraux."""
        if self._exact is None:
            self._exact = {npath for npath, _ in self.norm_pairs}
        return self._exact

    @property
    def exact_bases(self) -> set[str]:
        """Noms de base normalises, pour la resolution O(1) des litteraux."""
        if self._bases is None:
            self._bases = {nbase for _, nbase in self.norm_pairs}
        return self._bases


# #24824 -- memoise le croisement par (motifs, identite + generation de la
# liste suivie). La liste est l'objet _TrackedFiles memoise par racine dans
# _TRACKED_FILES_MEMO (jamais mute en place en production). La cle porte la
# generation _gen, que _TrackedFiles._invalidate() incrémente a chaque
# mutation : un resultat ne peut donc jamais etre servi stale contre une
# liste mutee (contrat test 3031/3040). On garde une reference FORTe vers la
# liste dans la valeur : son id() n'est pas reutilise tant que l'entree vit.
# Seules les listes _TrackedFiles sont memoisees ; une liste brute (mutable)
# ne l'est pas. Le bornage efface (re-calcule) : jamais un verdict faux.
_MATCHING_INDICES_MEMO: dict[tuple, tuple[object, frozenset[int]]] = {}


# #25913 (reponse a la reserve Hermes #4) -- double borne : en NOMBRE d'entrees
# (MAX) et en VOLUME (MAX_INDICES, somme des indices sur tous les frozensets).
# La borne en nombre seule laissait 1024 entrees pleines (chacune jusqu'a la
# liste suivie entiere, ~16k indices) tenir en memoire (~44 Mo de frozensets
# mesurés) ; la borne en indices cumulés plafonne le volume. _SIZE est le
# compteur correspondant, réinitialisé a chaque clear.
_MATCHING_INDICES_MEMO_MAX = 1024


_MATCHING_INDICES_MEMO_MAX_INDICES = 131072  # ~8 listes suivies completes


_MATCHING_INDICES_MEMO_SIZE = 0


def _matching_indices_store(
    key: tuple, tracked: object, indices: frozenset[int]
) -> None:
    """Insère dans ``_MATCHING_INDICES_MEMO`` sous double borne.

    #25913 (reponse a la reserve Hermes #4) : au-dela de la borne en nombre
    d'entrees, la borne en indices cumulés plafonne le volume de frozensets.
    A la limite, la memo entiere est effacée ; c'est une cache pure, l'effacement
    force un re-calcul mais ne change aucun verdict.
    """
    global _MATCHING_INDICES_MEMO_SIZE
    if (len(_MATCHING_INDICES_MEMO) >= _MATCHING_INDICES_MEMO_MAX
            or _MATCHING_INDICES_MEMO_SIZE + len(indices)
            > _MATCHING_INDICES_MEMO_MAX_INDICES):
        _MATCHING_INDICES_MEMO.clear()
        _MATCHING_INDICES_MEMO_SIZE = 0
    _MATCHING_INDICES_MEMO[key] = (tracked, indices)
    _MATCHING_INDICES_MEMO_SIZE += len(indices)


def _matching_tracked_indices(
    patterns: list[str], tracked: list[str]
) -> set[int]:
    """Indices des chemins suivis qui correspondent aux motifs.

    Cette forme en lot est utilisee par `_scopes_intersect`: les motifs
    sont developpes/normalises/compiles une fois par scope, puis chaque
    chemin est normalise une seule fois (par `_TrackedFiles`) et teste
    contre ces regex. La separation du basename se fait toujours sur le
    chemin brut, avant `normcase`, comme dans `fnmatch(path, pattern)` sous
    Windows -- un motif LITERAL est ancre a la RACINE (#32290).

    #24824 -- memoise par (motifs, identite de la liste suivie) : dans le
    batch, les memes perimetres sont recroises a chaque issue sur la meme
    liste suivie. La reference forte vers `tracked` rend l'`id()` stable,
    donc la memoisation ne change aucun verdict (fonction pure).
    """
    # #24824 -- la memo ne porte que sur les listes _TrackedFiles ; la cle
    # porte leur generation _gen, donc toute mutation force le re-calcule
    # (jamais un verdict stale). Une liste brute n'est pas memoisee.
    is_tf = isinstance(tracked, _TrackedFiles)
    if is_tf:
        key = (tuple(patterns), id(tracked), tracked._gen)
        hit = _MATCHING_INDICES_MEMO.get(key)
        if hit is not None:
            return set(hit[1])
    expanded = [p for pattern in patterns
                for p in _expanded_path_pattern(pattern)]
    regexes = [(_compiled_path_pattern(p), _GLOB_META.search(p) is not None)
               for p in expanded]
    if not regexes:
        if is_tf:
            _matching_indices_store(key, tracked, frozenset())
        return set()
    pairs = _norm_pairs(tracked)
    result = {
        index for index, (path, basename) in enumerate(pairs)
        if any(rx.match(path) or (meta and rx.match(basename))
               for rx, meta in regexes)
    }
    if is_tf:
        _matching_indices_store(key, tracked, frozenset(result))
    return result


def _literal_prefix(glob: str) -> str:
    """Leading run of literal (non-meta) characters in `glob`."""
    i = 0
    while i < len(glob) and glob[i] not in "*?[":
        i += 1
    return glob[:i]


def _prefixes_compatible(pa: str, pb: str) -> bool:
    """True if two literal prefixes can both prefix a single common string.

    ``''`` (a glob that opens on meta, e.g. ``**``) proves nothing, so it is
    compatible with anything. Two non-empty prefixes are compatible when they
    agree on every shared position -- they can then be extended to a common
    string, so we cannot cheaply prove disjointness.
    """
    if not pa or not pb:
        return True
    n = min(len(pa), len(pb))
    return pa[:n] == pb[:n]


def _glob_overlap(ga: str, gb: str) -> bool:
    """Conservative ``True`` if globs `ga` and `gb` MAY match a common string.

    Sound in the disjoint direction: if their literal prefixes conflict, no
    string matches both. Otherwise we cannot cheaply prove disjointness, so
    we report overlap (over-block). The fleet's globs are overwhelmingly
    ``*`` / ``?`` / literal (paths-scoped claims and ``--paths``); character
    classes are rare and only ever over-approximated here, which is the safe
    direction for a collision guard.
    """
    pa, pb = _literal_prefix(ga), _literal_prefix(gb)
    if pa and pb and not _prefixes_compatible(pa, pb):
        return False
    return True


def _glob_has_meta(glob: str) -> bool:
    """True if `glob` carries fnmatch meta (`*`, `?`, `[`) beyond literals."""
    return any(c in glob for c in "*?[")


def _glob_parent_dir(glob: str) -> str:
    """The literal parent directory of a glob.

    The literal prefix of the glob (up to the first fnmatch meta) is the
    part of the path that is certain; its directory is the directory the
    glob lives in. A glob with no directory (`newfile.py`) lives at the
    repository root, whose parent is the empty string (always existing).
    """
    prefix = _literal_prefix(glob)
    if "/" not in prefix:
        return ""
    return prefix.rsplit("/", 1)[0]


def _glob_carries_prose(glob: str) -> bool:
    """True when a scope element carries PROSE instead of a path pattern.

    #27162 -- the claim grammar splits the `paths:` clause on its annotation
    separators (` -- `, ` — `, ` (...)`). A glob that STILL carries whitespace
    after that split is a FRAGMENT of a mis-split clause, not a path: the
    measured case is a coordinator claim that glued its rationale to the glob
    (`MyIA.AI.Notebooks/Sudoku/** ; claim pose au dispatch par le
    coordinateur`).

    Such a scope matches zero tracked file. The #21431 creation relaxation
    then read it as "a file to be created in an existing directory" -- the
    parent directory of the polluted glob DOES exist, so the tracked tree
    could not decide the disjointness question, the scope was compared BY
    PATTERN, the pattern missed the caller's path, and the lane was dropped
    from the blockers: a fail-open (measured case #27139).

    The creation relaxation therefore REFUSES a scope that carries prose: a
    creation scope names a path, and a path with a rationale glued to it is a
    broken claim -- which keeps the #10958 epic-wide lift (fail-CLOSED).
    """
    return any(ch.isspace() for ch in glob) or ";" in glob


def _tracked_dirs(tracked: list[str] | None) -> set[str]:
    """The set of directories that hold at least one tracked file.

    Derived from the same walk `_empty_scope_in` uses -- no second `git`
    call. The ancestors of every tracked path are the directories that
    exist on disk.
    """
    dirs: set[str] = set()
    for path in tracked or []:
        parts = path.split("/")
        for i in range(1, len(parts)):
            dirs.add("/".join(parts[:i]))
    return dirs


def _scope_is_creation(scope: list[str] | None,
                       tracked: list[str] | None) -> bool:
    """True when every glob of `scope` names a file to be CREATED.

    #21431 -- a scope whose files do not exist YET is not a broken claim
    (the #10958 fail-safe reading): it is the normal state of a creation
    tranche (a new detector, a new notebook). The tracked tree cannot
    decide a disjointness question about a file it does not contain -- it
    would read "disjoint" for every creation scope -- so the two scopes
    are compared BY PATTERN instead (`_scopes_may_overlap_by_pattern`).

    Three conditions per glob, all required:
      (a) it matches ZERO tracked file -- it does not exist yet;
      (b) it is syntactically valid (`_unparseable_scope_in` says nothing)
          -- a prose residue is a typo, not a path;
      (c) its literal parent directory EXISTS in the tracked tree -- the
          file is a new file in a real directory. A path whose directory
          does not exist (`scripts/nowhere/typo.py`) is a typo: the
          #10958 fail-CLOSED stays, because the lane that wrote it meant
          something else. This is the discriminator the issue leaves to
          the implementation, and it is the one that keeps every existing
          fail-safe test green.
      (d) it does not carry PROSE (#27162) -- a glob with a rationale glued
          to it is a broken claim, not a file to be created. Without this
          condition the polluted glob of the measured case reads as a
          creation scope (its parent directory exists), is compared BY
          PATTERN, misses the caller's path and is dropped: the fail-open
          of #27139.
    """
    if not scope or tracked is None:
        return False
    dirs = _tracked_dirs(tracked)
    for glob in scope:
        if _glob_matches_tracked(glob, tracked):
            return False          # (a) the file already exists
        if _unparseable_scope_in([glob], tracked):
            return False          # (b) prose residue -- a typo
        if _glob_carries_prose(glob):
            return False          # (d) prose glued to the glob -- a typo
        parent = _glob_parent_dir(glob)
        if parent and parent not in dirs:
            return False          # (c) the directory does not exist -- a typo
    return True


def _scopes_may_overlap_by_pattern(a: list[str], b: list[str]) -> bool:
    """True if two path scopes MAY cover a common file, compared BY PATTERN.

    #21431 -- the pattern-wise reading of a scope: a glob is a glob, and
    two scopes overlap when one of them can match a string the other can
    also match. The concrete members of each side are matched against the
    other side's globs -- fnmatch in BOTH directions, because the loop
    walks both sides: the concrete path against the other side's glob,
    and (on the other turn) the other side's concrete path against this
    side's glob. The remaining glob-vs-glob pairs are decided by the
    conservative literal-prefix test of `_glob_overlap`, which over-blocks
    when unsure (the safe direction for a collision guard).

    This is the test the tracked walk cannot make for a creation scope: a
    file that does not exist yet is matched by no tracked file, so the
    walk would read "disjoint" for a scope whose whole point is to create
    that file.
    """
    if not a or not b:
        return False
    for side, other in ((a, b), (b, a)):
        for g in side:
            if not _glob_has_meta(g) and _path_matches(g, other):
                return True
    for ga in a:
        if not _glob_has_meta(ga):
            continue
        for gb in b:
            if not _glob_has_meta(gb):
                continue
            if _glob_overlap(ga, gb):
                return True
    return False


def _scopes_intersect(
    a: list[str], b: list[str], tracked: list[str] | None = None
) -> bool:
    """True if path-scope `a` and path-scope `b` may cover a common file.

    This is the symmetric fix for the operand-order bug that #12656 exposed.
    The old read was ``_path_matches_any(my_scope, scope)`` -- it fed the
    CALLER's glob as the ``filename`` operand and the other lane's concrete
    path as the ``pattern``, so ``fnmatch("dir/**", "dir/file.md")`` is False
    and a joker caller was told CLEAR against a claim that demonstrably
    covered its target (fail-OPEN).

    With a `tracked` walk (the normal ``_run_check`` path and every
    check-level test) the test is EXACT: two scopes intersect iff some real
    tracked file matches both. Without it (`compute_active_claims`, which has
    no repo walk) we fall back to a conservative provable-disjoint test:
    concrete members of either side are matched against the other side's
    globs, then remaining glob-vs-glob pairs are decided by the literal
    prefix test of `_glob_overlap`. The fallback never wrongly reports
    "disjoint" (it over-blocks when unsure), which is the safe direction for
    a collision guard.

    #21431 -- the walk is exact for the scopes that live on disk, but BLIND
    to a creation scope: a file that does not exist yet is matched by no
    tracked file, so the walk reads "disjoint" for a scope whose whole point
    is to create that file. When either side is a creation scope, the two
    scopes are compared BY PATTERN instead -- the same proof, on the
    patterns rather than on the tree.
    """
    if not a or not b:
        return False
    if tracked is not None:
        if (_matching_tracked_indices(a, tracked)
                & _matching_tracked_indices(b, tracked)):
            return True
        if _scope_is_creation(a, tracked) or _scope_is_creation(b, tracked):
            return _scopes_may_overlap_by_pattern(a, b)
        return False
    # no repo walk: concrete members of each side, matched against the other
    return _scopes_may_overlap_by_pattern(a, b)


def _filter_by_claim_scope(
    others: dict[str, _Evenement],
    my_paths: list[str] | None,
    mine: _Evenement | None,
    tracked: list[str] | None = None,
) -> dict[str, _Evenement]:
    """Drop `others` lanes whose scoped claim does NOT intersect my scope.

    `my_scope` (#10419) = the caller's `--paths` intent MERGED with the
    `paths:` clause of the caller's OWN active claim (`mine`). When `my_scope`
    is empty (the caller declared no path intent at all), every other lane is
    kept -- we cannot prove disjointness, so we conservatively over-block
    (legacy behaviour, preserved).

    Per other lane:
      - No `paths:` clause (plain [CLAIMED], or epic-wide [OVERRIDE]) -> STAYS.
        Its epic-wide semantics predate the scope feature (#10342/#10419).
      - Has a `paths:` clause that INTERSECTS `my_scope` -> STAYS (real overlap).
      - Has a `paths:` clause DISJOINT from `my_scope` -> DROPPED (free). This
        is the #10419 fix: two lanes with disjoint scoped claims on the same
        multi-instance issue no longer false-block each other.
      - #10597 hardener: scope carries an `unparseable_scope` (residual `{` or
        `}` after brace expansion) -> STAYS. The read is conservative: an
        unparseable scope is fnmatch-garbage, so we cannot prove the lane's
        intent; better to over-block than to silently clear. The witness list
        is surfaced in the JSON summary under `unparseable_scopes` so the
        declaring lane sees the defect and reissues the claim with valid
        syntax.
      - #10958 fail-safe: scope is ENTIRELY dead (every glob matches zero
        tracked files, witness under `empty_scope`) -> STAYS, lifted to
        epic-wide. A claim whose scope matches nothing is not a permissive
        claim -- it is a BROKEN one (polluted suffix, typo'd path), and the
        safe hypothesis is that the lane meant something. A PARTIALLY dead
        scope (at least one live glob) stays scoped on its live part: the
        lock is real, the dead globs are surfaced in the JSON for the lane
        to fix. `tracked` None (no repo walk) -> no lift (cannot prove).
      - #21431: a scope that is entirely dead BUT is a CREATION scope (the
        files it names do not exist yet, in a directory that DOES exist) is
        not broken -- it is a tranche in progress. The tracked tree cannot
        decide a disjointness question about a file it does not contain,
        so the two scopes are compared BY PATTERN. The same relaxation
        applies to the caller's own scope (an entirely-dead creation scope
        no longer keeps every other lane) and to the other lane's scope (a
        creation scope is not lifted to epic-wide). A scope whose directory
        does not exist stays a typo and keeps the #10958 fail-CLOSED.

    The reducer `compute_active_claims` is untouched; this filter only prunes
    the `others` view. The active_claims summary keeps the full state, so the
    JSON output remains auditable.
    """
    mine_paths = ((mine.get("live_paths") or mine.get("paths"))
                  if mine else None) or []
    my_scope = list(dict.fromkeys((my_paths or []) + mine_paths)) or None
    if not my_scope:
        return others  # no declared scope -> cannot prove disjointness
    # #10958 fail-safe, caller side: an entirely-dead MY scope proves nothing
    # either. Dropping an other-lane claim as "disjoint" from globs that lock
    # no real file would be the same fail-open with the roles swapped, so the
    # caller keeps every other lane until its own scope is reissued clean.
    # #21431 -- UNLESS the scope is a CREATION scope: the files it names do
    # not exist yet (a new detector, a new notebook) and the tracked tree is
    # blind to them. There the disjointness IS provable -- by comparing the
    # patterns, which is what `_scopes_intersect` does for a creation scope.
    # A scope whose directory does not exist is a typo, not a creation: it
    # keeps the fail-CLOSED.
    if tracked is not None and _empty_scope_in(my_scope, tracked) == my_scope:
        if not _scope_is_creation(my_scope, tracked):
            return others
    filtered: dict[str, _Evenement] = {}
    for ln, ev in others.items():
        scope = ev.get("paths")
        if not scope:
            filtered[ln] = ev  # epic-wide (plain CLAIMED or unscoped OVERRIDE)
            continue
        # #10597 hardener -- unparseable scope (residual braces) lifts the
        # claim back to epic-wide BEFORE we attempt the disjointness test.
        # fnmatch on residual `{`/`}` is guaranteed to miss every file, so
        # a "scoped disjoint" read here would silently clear the lane. The
        # witness list is surfaced via `ev.get("unparseable_scope")` for
        # the JSON audit (see _run_check summary).
        if ev.get("unparseable_scope"):
            filtered[ln] = ev  # lifted to epic-wide -- always blocking
            continue
        # #10958 fail-safe -- an ENTIRELY dead scope (every glob matches zero
        # tracked files) is a broken claim, not a permissive one: lifted to
        # epic-wide before the disjointness test, mirroring #10597. The
        # witness is `ev.get("empty_scope")` (attached by `_run_check` when
        # the walk succeeded); a missing/empty witness never lifts.
        empty = ev.get("empty_scope") or []
        # #26657 -- le scope VIVANT de la lane est son scope RESOLU : c'est
        # lui que la claim verrouille, et c'est lui que l'intersection
        # mesure. Le temoin `empty_scope` a ete calcule sur cette meme
        # liste, donc la comparaison se fait sur elle.
        live = ev.get("live_paths") or scope
        if empty and len(empty) >= len(live):
            # #10958 fail-safe -- an ENTIRELY dead scope (every glob matches
            # zero tracked files) is a broken claim, not a permissive one:
            # lifted to epic-wide before the disjointness test, mirroring
            # #10597. The witness is `ev.get("empty_scope")` (attached by
            # `_run_check` when the walk succeeded); a missing/empty witness
            # never lifts.
            # #21431 -- a CREATION scope is not a broken claim: the files it
            # names will exist. It is compared BY PATTERN with the caller's
            # scope, like any other scoped claim. A scope whose directory
            # does not exist keeps the lift (a typo, not a creation).
            if not _scope_is_creation(live, tracked):
                filtered[ln] = ev  # lifted to epic-wide -- always blocking
                continue
        if _scopes_intersect(my_scope, live, tracked):
            filtered[ln] = ev  # scopes intersect -> real collision
        # else: both scoped, disjoint -> free, drop from others
    return filtered
