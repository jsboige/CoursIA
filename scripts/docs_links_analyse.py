"""La COUCHE D'ANALYSE des liens de documentation de l'organe check_docs_links.

(#26364, tranche T7 -- dette technique des organes)

« check_docs_links.py » verifie les liens relatifs des pages markdown et les
citations de pages de documentation dans les commentaires du code. Ce module
porte la PART QUI DECIDE de la passe des citations en commentaires de code et
de la mise en forme du rapport : il recoit du TEXTE ou des STRUCTURES deja lus
et rend des STRUCTURES.

Le module est PUR : ni lecture de fichier, ni appel reseau, ni ecriture, ni
code de sortie, ni lecture de l'horloge, ni journalisation, ni « print ». Il
n'importe jamais l'organe -- la fleche est a sens unique. Son contrat de
purete est verifie sur son ARBRE SYNTAXTIQUE par
« scripts/tests/test_docs_links_analyse.py ».

Ce qui reste dans l'organe, et pourquoi :
  * la lecture du disque, de git et des baselines, et le code de sortie : il
    MESURE, ce module DECIDE ;
  * la passe markdown (scan_content, check_link, preexisting_broken, ...)
    reste dans l'organe : un test existant
    (TestRepoScope::test_ignored_cache_cannot_supply_a_linked_directory) copie
    l'organe SEUL dans un depot temporaire et lance « --scope repo --check
    --base HEAD » ; deplacer une fonction de ce chemin ferait echouer ce test
    sans modifier le test, ce qui est interdit. L'organe importe donc le module
    frere de facon toleree a l'absence (voir son en-tete).

Aucune decision n'est dupliquee : l'organe importe les noms de ce module et
les expose dans son propre espace de noms.
"""
from __future__ import annotations

import ast
import io
import posixpath
import re
import tokenize
import warnings
from dataclasses import dataclass
from typing import Any

# ---------------------------------------------------------------------------
# Citations de pages de documentation dans les commentaires de code (#24410)
# ---------------------------------------------------------------------------
#
# A naive extension is worthless: scanning every `docs/...md`-shaped string in
# code yields 118 absent paths, and only a minority are citations. The three
# noise families are excluded BY CONSTRUCTION below, not by an allow/deny list
# that rots on the next rename:
#
#   1. test fixtures (a path in a test tree is a value, not a claim about the
#      repo) -- `is_test_tree`;
#   2. generated-output positions (`--out`, `open(..., "w")`, `write_text`) --
#      `_is_output_position`: write the path down is not cite it;
#   3. third-party repo paths (`lean/docs/132.md` belongs to openai/math) --
#      `_is_scoped_doc_citation`: a citation must be anchored at a top-level
#      entry of OUR tree, otherwise it does not resolve against it at all.

# A citation must carry at least one `/` and end in `.md`. A bare `README.md` in
# a comment names no resolvable file (which directory?), so it is not a
# citation; the `\b` keeps `.mdx` from matching as `.md`. Every segment must
# START with a letter, digit or underscore (one leading dot allowed for
# `.claude/`), so a shape such as `docs/...md` -- how prose describes the pattern
# rather than citing a page -- does not match.
_SEGMENT = r"\.?[A-Za-z0-9_][A-Za-z0-9_.\-]*"
DOC_CITATION_PATTERN = re.compile(
    rf"(?<![\w./~-])((?:\.\.?/)*(?:{_SEGMENT}/)+{_SEGMENT}\.md)\b"
)

# Position markers that make the following text an OUTPUT of a command or a
# write call rather than a reference to a document that should exist.
_OUTPUT_MARKER_RE = re.compile(
    r"(?:--out(?:put|-dir)?|(?<![\w-])-o\s|(?<![-=])>(?!>)|>>|"
    r"open\(|write_text\(|write_bytes\(|savefig\(|to_csv\(|to_json\(|\.write\()",
    re.IGNORECASE,
)

# Line-comment / block-comment syntax per language. Lean nests its block
# comments (`/- /- -/ -/`), C# does not; getting this wrong on Lean would end a
# comment at the first inner `-/` and scan the rest of the block as code.
COMMENT_SYNTAX: dict[str, tuple[str, str, str, bool]] = {
    ".lean": ("--", "/-", "-/", True),
    ".cs": ("//", "/*", "*/", False),
}


@dataclass
class DocCitation:
    """Une citation de page de documentation lue dans un commentaire."""
    source: str       # chemin relatif au depot
    target: str       # la cible citee (telle quelle)
    line: int         # numero de ligne
    text: str         # texte associe ("doc citation")


def is_test_tree(rel: str, test_tree_parts: set[str]) -> bool:
    """Whether the repo-relative posix path ``rel`` is in a test tree.

    Un chemin de fixture est une valeur, pas une affirmation sur le depot.
    ``test_tree_parts`` est fourni par l'appelant : le module ne possede aucune
    liste de repertoires en propre, il decide sur ce qu'on lui donne.
    """
    parts = rel.split("/")
    if any(part.lower() in test_tree_parts for part in parts[:-1]):
        return True
    name = parts[-1].lower()
    return name.startswith("test_") or name.endswith("_test.py")


def _is_scoped_doc_citation(path: str, top_level: set[str]) -> bool:
    """Whether ``path`` is a citation of OUR tree, not of a third-party one.

    ``lean/docs/132.md`` is anchored at `lean`, which is not a top-level entry
    here -- it belongs to the upstream project the comment talks about, so it is
    out of scope. A ``./``/``../`` path is in scope: it resolves against the citing
    file, which is exactly what ``check_link`` will do.
    """
    first = path.split("/", 1)[0]
    if first in (".", ".."):
        return True
    return first in top_level


def _is_output_position(prefix: str) -> bool:
    """Whether the text before a path marks it as an output/write position."""
    return _OUTPUT_MARKER_RE.search(prefix) is not None


def _generic_comment_spans(
    content: str, line_marker: str, block_open: str, block_close: str,
    nestable: bool,
) -> list[tuple[int, str]]:
    """Comment text of a C-family/Lean source, as ``(line, text)`` pairs.

    A line marker preceded by an ODD number of `"` sits inside a string literal
    (`let s := "--"`), so it is not a comment. That guard is a heuristic, not a
    lexer; it covers the case that actually occurs and is documented as such.
    """
    spans: list[tuple[int, str]] = []
    depth = 0
    for lineno, line in enumerate(content.splitlines(), 1):
        buf: list[str] = []
        i = 0
        while i < len(line):
            if depth == 0:
                if line.startswith(block_open, i):
                    depth = 1
                    i += len(block_open)
                    continue
                if line.startswith(line_marker, i) and line[:i].count('"') % 2 == 0:
                    spans.append((lineno, line[i + len(line_marker):]))
                    break
                i += 1
                continue
            if nestable and line.startswith(block_open, i):
                depth += 1
                i += len(block_open)
                continue
            if line.startswith(block_close, i):
                depth -= 1
                i += len(block_close)
                continue
            buf.append(line[i])
            i += 1
        if buf:
            spans.append((lineno, "".join(buf)))
    return spans


def _python_comment_spans(content: str) -> list[tuple[int, str]]:
    """`#` comments (via ``tokenize``) plus module/class/function docstrings.

    ``tokenize`` is the only way to tell a `#` comment from a `#` inside a
    string literal; ``ast`` is the only way to tell a docstring from an
    arbitrary string expression. Both are stdlib and exact, which is why Python
    does not go through ``_generic_comment_spans``.
    """
    spans: list[tuple[int, str]] = []
    # A source that the interpreter would warn about (invalid escape sequences
    # in a legacy regex string, say) is still a source we must read. Parsing it
    # here must not spray SyntaxWarning on the organ's own output: the verdict
    # is a link report, not a lint of unrelated files.
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", SyntaxWarning)
        try:
            for tok in tokenize.generate_tokens(io.StringIO(content).readline):
                if tok.type == tokenize.COMMENT:
                    spans.append((tok.start[0], tok.string))
        except (tokenize.TokenError, IndentationError, SyntaxError):
            pass

        try:
            tree = ast.parse(content)
        except (SyntaxError, ValueError):
            return spans
    owners = (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)
    for node in ast.walk(tree):
        body = getattr(node, "body", None)
        if not isinstance(node, owners) or not body:
            continue
        first = body[0]
        if not (isinstance(first, ast.Expr)
                and isinstance(first.value, ast.Constant)
                and isinstance(first.value.value, str)):
            continue
        for offset, doc_line in enumerate(first.value.value.splitlines()):
            spans.append((first.lineno + offset, doc_line))
    return spans


def _comment_spans(suffix: str, content: str) -> list[tuple[int, str]]:
    """Comment text of ``content`` according to the language of ``suffix``."""
    if suffix == ".py":
        return _python_comment_spans(content)
    syntax = COMMENT_SYNTAX.get(suffix)
    if syntax is None:
        return []
    return _generic_comment_spans(content, *syntax)


def code_citations(
    content: str, rel_source: str, top_level: set[str],
) -> list[DocCitation]:
    """Doc paths cited in the comments of ``content`` (repo-relative source).

    Coeur pur de `scan_code_content` : l'organe lit la racine du depot pour
    fournir ``top_level``, ce module decide quelles citations sont retenues.
    Returns one ``DocCitation`` per distinct ``(line, target)``: the same path
    cited twice on one line is one citation, and a path repeated across the
    file keeps one occurrence per line so the report points at every place to
    fix.
    """
    # Cheap pre-filter before the lexers: a file without a single `.md` cannot
    # hold a doc citation, and tokenize+ast over 3 000 files costs ~70 s.
    if ".md" not in content:
        return []
    suffix = posixpath.splitext(rel_source)[1].lower()
    seen: set[tuple[int, str]] = set()
    citations: list[DocCitation] = []
    for lineno, text in _comment_spans(suffix, content):
        for match in DOC_CITATION_PATTERN.finditer(text):
            target = match.group(1)
            if not _is_scoped_doc_citation(target, top_level):
                continue
            if _is_output_position(text[:match.start()]):
                continue
            key = (lineno, target)
            if key in seen:
                continue
            seen.add(key)
            citations.append(DocCitation(
                source=rel_source, target=target, line=lineno,
                text="doc citation",
            ))
    return citations


def format_generated_excuses(refs: list[Any]) -> str:
    """Report generated-source excuses separately, never silently."""
    lines = [f"Excused: {len(refs)} generated source"]
    lines.extend(f"  {ref.source}:{ref.line} -> {ref.target}"
                 for ref in sorted(refs, key=lambda r: (r.source, r.line)))
    return "\n".join(lines)


def format_report(result: Any, show_orphans: bool = False,
                  code: bool = False) -> str:
    """Format scan results as a human-readable report."""
    lines = []
    noun = "doc citations in code comments" if code else "links"
    lines.append(f"Scanned {result.scanned_files} files, {result.total_links} {noun}")

    if result.broken:
        lines.append(f"\nBroken {noun} ({len(result.broken)}):")
        for ref in sorted(result.broken, key=lambda r: (r.source, r.line)):
            lines.append(f"  {ref.source}:{ref.line} -> {ref.target}")
    else:
        lines.append(f"\nNo broken {noun} found.")

    if show_orphans and result.orphans:
        lines.append(f"\nOrphan docs ({len(result.orphans)}) [WARN, non-blocking]:")
        for orphan in result.orphans:
            lines.append(f"  {orphan}")

    return "\n".join(lines)
