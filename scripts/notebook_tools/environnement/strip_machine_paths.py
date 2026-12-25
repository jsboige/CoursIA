#!/usr/bin/env python3
"""Strip machine-username path leaks from notebook outputs.

This hook covers the **category-A (kernel-injected / env-dependent)** leak
family of rule-6 (``secrets-hygiene.md``): the username comes from the
worker's ``%USERPROFILE%`` / ``$HOME``, not from source code. This hook is
the sanctioned durable approach for category-A kernel-injected leaks (cf.
``strip_probe_banner.py`` post-mortem); contrast with category-C
(source-leak), which must be fixed at the source.

Eight runtime-category tokens cover the observed kernel-injected leaks,
each with the runtime that injects them:

==== ============================================ ===========================
cat  cache / context token                        runtime
==== ============================================ ===========================
nuget   ``.nuget``                                 dotnet-interactive (``Loading
            extensions from`` display_data + ``Failed to load kernel
            extension`` stream stderr)

pip     ``AppData\\Roaming\\Python``               CPython peft / torch / diffusers
            import-warnings (FutureWarning, UserWarning, DeprecationWarning);

            also catches HuggingFace-cache warnings embedded in pip
            warnings (``huggingface_hub`` mentions in the trailing warning
            text), since both share the pip AppData path

ipykernel    ``AppData\\Local\\Temp\\ipykernel``   ipykernel stderr (per-cell
            temp file ``ipykernel_<pid>\\<hash>.py`` deprecation/source
            warnings)

conda   ``.conda\\envs``                           conda env (e.g.
            ``.conda\\envs\\mcp-jupyter-py310\\lib\\...\\torch`` deprecated
            ``nn.utils.weight_norm`` warning)

hf      ``.cache\\huggingface`` / ``.cache/huggingface``  HF transformers/datasets
            download warnings (``local_dir_use_symlinks is deprecated``,
            symlink-cache system warning, etc.)

python  ``AppData\\Local\\Programs``               user-local Python interpreter
            install (``python.exe`` shebang / ``sys.executable`` printouts
            via ``sysconfig`` ``get_paths`` / ``pip --version`` output
            warnings). REDACT: keep ``\\Python\\Python313\\python.exe``.

miniconda    ``miniconda3\\envs``                  miniconda-managed env warning
            stderr (``miniconda3/envs/<env>/lib/python3.X/...`` torch /
            triton warnings). Distinct from ``.conda\\envs`` (the
            ``conda`` token above) — different install layout (Conda vs
            miniconda). REDACT: keep ``\\envs\\<env>\\Lib\\site-packages``.

windowsapps  ``Microsoft\\WindowsApps``           WindowsApps Python launcher
            (``py.exe`` resolution from Microsoft Store install:
            ``PythonSoftwareFoundation.Python.3.13_<id>\\python.exe``).
            REDACT: keep the launcher filename.

other   ``AppData\\Local\\Temp`` (without ipykernel)     python-side ephemeral
            file prints (``Audio cree: ...\\Temp\\test_audio.mp3``,
            ``download -> C:\\Users\\<u>\\AppData\\Local\\Temp\\*.png``)

==== ============================================ ===========================

**Detection is normally path-based** (key on username path, not
the message prefix). A line is a leak iff it carries a runtime cache-context
token AND embeds a real username (``C:\\Users\\<u>``, ``Users/<u>``,
``/home/<u>``). The dotnet-interactive **tilde** variant
(``~\\.nuget\\packages\\...``, the ``%USERPROFILE%`` HOME *placeholder* with
no username) is correctly left untouched: it carries no PII. Keying on the
username path (not the message prefix) catches both ``stream`` and
``display_data`` kernel messages uniformly and is robust to future message
rewording (cf. ``#6537`` review which found v1 keyed on ``Loading extensions
from`` both missed the ``stream`` ``Failed to load`` variant AND false-
positive stripped legitimate tilde ``Loading extensions`` lines).

One additional NuGet case is a standalone dotnet-interactive
``Loading extensions from `<absolute-cache>/<package>/<version>/
interactive-extensions/dotnet/<extension>.dll``` banner. Custom caches
need not contain ``.nuget`` or a username but still expose a machine path.
Only that complete banner is dropped; tilde and relative paths, neighboring
messages, and strings containing additional lines are not matched by this
exception. The original username-based detection remains unchanged.

**Strategy: REDACT the username prefix, KEEP the trailing relative path.**
Most Python category-A lines are ``UserWarning`` / ``DeprecationWarning``
streams where the *prefix* ``C:\\Users\\<u>\\AppData\\Roaming\\...`` is the
leak, but the *trailing* ``triton\\windows_utils.py:433: UserWarning:
Failed to find CUDA.`` is pedagogically useful (which library, which line,
which warning). The hook redacts only the username prefix to a stable
placeholder (``<USER_PATH>``), preserving the rest byte-identically so the
warning content remains readable for pedagogy. Example::

    C:\\Users\\jsboi\\AppData\\Roaming\\Python\\Python313\\site-packages\\triton\\windows_utils.py:433: UserWarning: Failed to find CUDA.

becomes::

    <USER_PATH>\\triton\\windows_utils.py:433: UserWarning: Failed to find CUDA.

For lines carrying only the username path without a meaningful trailing
relative-path leaf (e.g. ``Audio cree: C:\\Users\\<u>\\AppData\\Local\\Temp\\
test_audio.mp3``) the full path is redacted (path-only print, no library
context to preserve).

**Double-backslash variant (C538-L1).** Some orchestration-harness
notebooks (NotebookMaker / multi-agent ``run_conversation()``, L495) embed
a sub-notebook conversation log as a JSON string within the outer
``outputs``. The sub-notebook's pip output carries single-bs paths
(``C:\\Users\\<u>\\...``); the surrounding JSON serialization doubles
every backslash so the on-disk cell text reads ``C:\\\\Users\\\\<u>\\\\...``.
Detection tokens are single-bs (``AppData\\Roaming\\Python``, ``Users\\``),
so the doubled form bypasses both ``_has_leak``'s token guard AND
``_redact_line``'s username-segment consume loop (the loop's
``while out[after_marker] not in ("\\", "/")`` skips over the doubled
``\\`` as if it were one separator, leaving the username itself intact).
Fix: collapse ``\\\\`` to ``\\`` once at the start of both functions before
pattern matching (see ``_normalize_bs``). The redacted output is then
re-serialized cleanly (``<USER_PATH>\\...`` → ``"\\\\<USER_PATH>\\\\..."``
in raw bytes — strictly shorter than the input, so no JSON width issue).

The strip is **output-only** — no source code is touched, ``execution_count``
is preserved, the surrounding ``outputs: [...]`` shape is unchanged. Same
surgical philosophy as ``strip_probe_banner.py`` /
``scrub_papermill_paths.py``: a text-level edit on the on-disk JSON so the
rest of the file is byte-identical (no JSON re-serialization, no float
coercion, no metadata churn).

Closed-loop supervision: re-running ``--apply-all`` after a re-injected leak
batch is idempotent — the redacted placeholder is recognized as not-a-leak
on the next scan (it carries no username marker), so applying twice is a
no-op. Verified by re-running ``--scan-all --check`` after each ``--apply``.

Usage:
    python strip_machine_paths.py --scan <path>          # dry-run, list only
    python strip_machine_paths.py --scan-all             # dry-run repo-wide
    python strip_machine_paths.py --scan-all --check     # exit 1 if defects
    python strip_machine_paths.py --apply <path>         # fix in place
    python strip_machine_paths.py --apply-all            # fix repo-wide
    python strip_machine_paths.py --scan-all --category pip       # triage
    python strip_machine_paths.py --apply  <path> --category pip   # fix scoped
"""

import argparse
import glob
import json
import os
import re
import sys


# #26364 (tranche T7) : la COUCHE DE REDACTION sort dans le module NEUF et
# PUR machine_paths_redact.py : l'organe lit les carnets et ecrit sur disque,
# le module decide. Les noms extraits restent accessibles depuis l'organe :
# rien ne change pour les scripts qui l'importent (pre-commit, voie rapide,
# tests).
if __package__:
    try:
        from .. import machine_paths_redact as _redact
        from ..machine_paths_redact import (
            ALL_KEYS,
            DATA_KEYS,
            MACHINE_PATH_TOKENS,
            NUGET_CACHE_TOKEN,
            REDACTED_PATH,
            STREAM_KEY,
            USERNAME_MARKERS,
            field_value as _field_value,
            find_data_list_bounds as _find_data_list_bounds,
            hit_value_spans as _hit_value_spans,
            is_nuget_extension_banner as _is_nuget_extension_banner,
            normalize_bs as _normalize_bs,
            normalize_runtime_pids as _normalize_runtime_pids,
            redact_drop_strategy as _redact_drop_strategy,
            redact_line as _redact_line,
        )
    except ImportError:  # racine environnement. : notebook_tools sur sys.path
        import machine_paths_redact as _redact
        from machine_paths_redact import (
            ALL_KEYS,
            DATA_KEYS,
            MACHINE_PATH_TOKENS,
            NUGET_CACHE_TOKEN,
            REDACTED_PATH,
            STREAM_KEY,
            USERNAME_MARKERS,
            field_value as _field_value,
            find_data_list_bounds as _find_data_list_bounds,
            hit_value_spans as _hit_value_spans,
            is_nuget_extension_banner as _is_nuget_extension_banner,
            normalize_bs as _normalize_bs,
            normalize_runtime_pids as _normalize_runtime_pids,
            redact_drop_strategy as _redact_drop_strategy,
            redact_line as _redact_line,
        )
else:
    # Invocation directe en script : le dossier du module est sur sys.path,
    # pas son parent ; machine_paths_redact vit dans le dossier parent.
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    import machine_paths_redact as _redact
    from machine_paths_redact import (
        ALL_KEYS,
        DATA_KEYS,
        MACHINE_PATH_TOKENS,
        NUGET_CACHE_TOKEN,
        REDACTED_PATH,
        STREAM_KEY,
        USERNAME_MARKERS,
        field_value as _field_value,
        find_data_list_bounds as _find_data_list_bounds,
        hit_value_spans as _hit_value_spans,
        is_nuget_extension_banner as _is_nuget_extension_banner,
        normalize_bs as _normalize_bs,
        normalize_runtime_pids as _normalize_runtime_pids,
        redact_drop_strategy as _redact_drop_strategy,
        redact_line as _redact_line,
    )

# CLI category filter. ``None`` means "all categories". Set via
# ``--category {nuget|pip|ipykernel|conda|hf|other|all}``. Module global so
# tests can also flip it; **tests must mutate via``import strip_machine_paths
# as _smp; _smp.ACTIVE_CATEGORIES = {...}``**, NOT ``from strip_machine_paths
# import ACTIVE_CATEGORIES`` (the latter rebinds the test module's local
# namespace, leaving the module global untouched — lesson learned the hard
# way; ``ACTIVE_CATEGORIES = None`` then misses any per-category isolation
# test that mutates to ``{"pip"}``).
ACTIVE_CATEGORIES = None

# --- Les adaptateurs d'etat ------------------------------------------------
# ACTIVE_CATEGORIES reste un global de l'organe (les tests le mutent via
# _smp.ACTIVE_CATEGORIES, et main le pose depuis --category). Les quatre
# fonctions qui en dependent restent dans l'organe comme de fines
# delegations : l'organe porte l'etat, le module decide.


def _active_tokens():
    return _redact.active_tokens(ACTIVE_CATEGORIES)


def _has_leak(text):
    return _redact.has_leak(text, ACTIVE_CATEGORIES)


def _output_has_leak(blob):
    return _redact.output_has_leak(blob, ACTIVE_CATEGORIES)


def _first_matching_label(text):
    return _redact.first_matching_label(text, ACTIVE_CATEGORIES)


def count_leak_lines(nb_path):
    """Count leak-bearing list elements / string outputs across the notebook.

    Semantic is **distinct leak-bearing elements** (one per line for list-form,
    one per string output for string-form), aligned with what the strip removes.
    Scans both ``display_data`` data keys and ``stream`` ``text``.
    """
    try:
        with open(nb_path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError):
        return 0
    n = 0
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        for out in cell.get("outputs", []):
            for key in ALL_KEYS:
                v = _field_value(out, key)
                if isinstance(v, list):
                    n += sum(1 for el in v if _has_leak(el))
                elif _has_leak(v):
                    n += 1
    return n


def find_leak_outputs(nb_path):
    """Return list of ``(cell_index, output_index, field_key)`` for leak outputs.

    ``field_key`` is one of ``text/plain`` / ``text/html`` (display_data /
    execute_result) or ``text`` (stream).
    """
    try:
        with open(nb_path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError):
        return []
    hits = []
    for ci, cell in enumerate(nb.get("cells", [])):
        if cell.get("cell_type") != "code":
            continue
        for oi, out in enumerate(cell.get("outputs", [])):
            for key in ALL_KEYS:
                if _output_has_leak(_field_value(out, key)):
                    hits.append((ci, oi, key))
    return hits


def strip_in_place(nb_path):
    """Edit leak-bearing ``data[*]`` outputs in-place on disk.

    **Two strategies by category** (set by ``_redact_drop_strategy``):

    - ``DROP`` (canonical NuGet, merged in #6563/#6567): the leak-bearing
      element is removed from the list (``""`` if it was the only element)
      or, for a bare string value, replaced by ``""``. Backwards-compatible
      with the 8-notebook merged batch — re-running on a #6567-touched
      notebook is a no-op.

    - ``REDACT`` (Python categories: pip, ipykernel, conda, hf, other):
      the leak-bearing element's JSON encoding is substituted byte-identically
      with the redacted form (see ``_redact_line``). Only the *username
      prefix* changes (``C:\\Users\\<u>\\...`` → ``<USER_PATH>\\...``);
      the trailing relative path (which carries pedagogy: library/symbol/
      warning content) is preserved verbatim.

    Surgical text-level edit preserving every other byte (no JSON
    re-serialization, no metadata churn).

    Returns ``(outputs_with_leak, lines_fixed)``.
    """
    hits = find_leak_outputs(nb_path)
    if not hits:
        return (0, 0)

    with open(nb_path, encoding="utf-8", newline="") as f:
        text = f.read()

    try:
        with open(nb_path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError):
        return (len(hits), 0)

    new_text = text
    fixed = 0
    str_pat = re.compile(r'"((?:text/plain|text/html|text))"\s*:\s*"((?:[^"\\]|\\.)*)"')
    elem_pat = re.compile(r'"((?:[^"\\]|\\.)*)"')

    # --- String-form (single inline string output value, not list) ---
    str_targets = []
    for ci, oi, key in hits:
        try:
            cell = nb["cells"][ci]
        except (IndexError, KeyError):
            continue
        outs = cell.get("outputs", [])
        if oi >= len(outs):
            continue
        v = _field_value(outs[oi], key)
        if isinstance(v, str) and _has_leak(v):
            str_targets.append((key, v))

    for key, leak_str in reversed(str_targets):
        allowed_spans = _hit_value_spans(new_text, hits)
        for m in list(str_pat.finditer(new_text)):
            if m.group(1) != key:
                continue
            if (m.start(2) - 1, m.end(2) + 1) not in allowed_spans:
                continue
            raw_value = m.group(2)
            try:
                decoded = json.loads('"' + raw_value + '"')
            except json.JSONDecodeError:
                continue
            if decoded != leak_str:
                continue
            # Determine strategy by inspecting which category token matched
            # the leaked ``decoded`` (the str_targets only had ``_has_leak``
            # which is True iff ANY category token matched; we re-disambiguate
            # by finding the FIRST matched token).
            label = _first_matching_label(decoded)
            replacement, _strat = _redact_drop_strategy(decoded, label)
            if replacement is None:
                # DROP — replace the whole "key": "leaked" with "key": ""
                repl = '"%s": ""' % key
            else:
                # REDACT — substitute the JSON-encoded element. Note:
                # ``json.dumps`` with no separators and ``ensure_ascii=False``
                # gives us the canonical ``"\\\\Users\\\\..."`` form (NB
                # notebooks use ASCII-default encoding for non-ASCII so
                # ensure_ascii=True matches the stored encoding for ASCII
                # content; use False to match UTF-8 raw bytes for the
                # rare non-ASCII path).
                repl = '"%s": %s' % (key, json.dumps(replacement,
                                                     ensure_ascii=False))
            new_text = new_text[:m.start()] + repl + new_text[m.end():]
            fixed += 1
            break

    # --- List-form (the observed shape for ``text/plain`` text outputs) ---
    for key in ALL_KEYS:
        blocks = _find_data_list_bounds(new_text, key)
        allowed_spans = _hit_value_spans(new_text, hits)
        blocks = [(start, end) for start, end in blocks
                  if (start - 1, end + 1) in allowed_spans]
        # Filter to blocks containing at least one leak-bearing element.
        leak_blocks = []
        for body_start, body_end in blocks:
            body = new_text[body_start:body_end]
            for em in elem_pat.finditer(body):
                try:
                    decoded = json.loads('"' + em.group(1) + '"')
                except json.JSONDecodeError:
                    continue
                if _has_leak(decoded):
                    leak_blocks.append((body_start, body_end))
                    break
        # Process in REVERSE file-offset order so earlier offsets stay valid.
        for body_start, body_end in reversed(leak_blocks):
            body = new_text[body_start:body_end]
            elems = list(elem_pat.finditer(body))
            if not elems:
                continue
            # Classify each leak-bearing element by category to choose
            # strategy per element.
            edit_spans = []  # (start, end, replacement_text) for REPLACE; or
                             # (start, end, None) for DROP
            replaced_here = 0
            dropped = []
            for index, em in enumerate(elems):
                try:
                    decoded = json.loads('"' + em.group(1) + '"')
                except json.JSONDecodeError:
                    continue
                if not _has_leak(decoded):
                    continue
                replaced_here += 1
                label = _first_matching_label(decoded)
                replacement, _strat = _redact_drop_strategy(decoded, label)
                if replacement is None:
                    dropped.append(index)
                else:
                    # REDACT — keep the element position + comma, just swap
                    # the JSON-encoded string. Byte-identical when the
                    # redacted output re-encodes to the same character
                    # width as the input (which it does, since REDACT
                    # shortens ``C:\\Users\\jsboi\\...`` to ``<USER_PATH>\\...``
                    # — strictly shorter, so we DROP the trailing comma plus
                    # any extra whitespace, then re-insert the comma and
                    # the redacted element).
                    edit_spans.append(
                        (em.start(), em.end(),
                         json.dumps(replacement, ensure_ascii=False)))

            if not replaced_here:
                continue

            # Delete each contiguous run as one unit. A final run consumes
            # its leading comma; other runs consume their trailing comma.
            # Choosing separators per element would overlap for adjacent
            # drops and could leave a dangling comma in the resulting JSON.
            run_start = 0
            while run_start < len(dropped):
                run_end = run_start
                while (run_end + 1 < len(dropped)
                       and dropped[run_end + 1] == dropped[run_end] + 1):
                    run_end += 1
                first, last = dropped[run_start], dropped[run_end]
                start, end = elems[first].start(), elems[last].end()
                if last + 1 < len(elems):
                    end += re.match(r'\s*,', body[end:]).end()
                elif first > 0:
                    start = re.search(r',\s*$', body[:start]).start()
                edit_spans.append((start, end, None))
                run_start = run_end + 1

            # Apply edits in REVERSE body-offset order so earlier offsets
            # remain valid. REDACT swaps the element content with no
            # boundary manipulation (the element stays inline; the comma
            # stays inline). DROP removes the element and the trailing /
            # preceding comma.
            new_body = body
            for start, end, replacement_text in reversed(sorted(edit_spans)):
                if replacement_text is None:
                    # DROP
                    new_body = new_body[:start] + new_body[end:]
                else:
                    # REDACT — replace element content in place
                    old_elem = new_body[start:end]
                    # Preserve the surrounding whitespace pattern: assume
                    # the element is wrapped in ``"..."`` quotes only;
                    # trailing comma is kept OUTSIDE the regex match (the
                    # regex consumed up to the closing quote). Swap the
                    # content between the quotes.
                    assert old_elem.startswith('"') and old_elem.endswith(
                        '"'), "unexpected element shape: %r" % old_elem
                    new_elem = '"' + replacement_text.strip('"') + '"'
                    new_body = new_body[:start] + new_elem + new_body[end:]
            if new_body != body:
                new_text = new_text[:body_start] + new_body + new_text[body_end:]
                fixed += replaced_here

    if new_text != text:
        with open(nb_path, "w", encoding="utf-8", newline="") as f:
            f.write(new_text)

    return (len(hits), fixed)


def iter_notebooks(nb_root):
    for path in glob.glob(os.path.join(nb_root, "**", "*.ipynb"), recursive=True):
        if "_output" in os.path.basename(path) or "_executed" in os.path.basename(path):
            continue
        yield path


def main():
    global ACTIVE_CATEGORIES
    parser = argparse.ArgumentParser(
        description="Strip machine-dependent path leaks from notebook outputs. "
                    "Covers 8 runtime-category leaks: nuget (dotnet-interactive), "
                    "pip (CPython AppData\\Roaming\\Python), ipykernel (per-cell "
                    "temp file warnings), conda (.conda\\envs), hf (HuggingFace "
                    "cache warnings), python (user-local interpreter under "
                    "AppData\\Local\\Programs), miniconda (conda envs under "
                    "miniconda3\\envs), windowsapps (Microsoft Store Python "
                    "launcher). Path-based detection plus the standalone "
                    "NuGet extension banner."
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--scan", metavar="PATH",
                       help="dry-run scan a file or dir; list leak outputs")
    group.add_argument("--scan-all", action="store_true",
                       help="dry-run scan repo-wide")
    group.add_argument("--apply", metavar="PATH", nargs="+",
                       help="fix file(s) in place (strip leaks); accepts one or more "
                            "paths so the pre-commit hook (which appends every staged "
                            ".ipynb) does not hit argparse on >=2 files")
    group.add_argument("--apply-all", action="store_true",
                       help="fix repo-wide in place")
    parser.add_argument("--check", action="store_true",
                        help="with --scan-all: exit 1 if any leak found")
    parser.add_argument("--category", dest="category",
                        choices=[label for label, _ in MACHINE_PATH_TOKENS] + ["all"],
                        default="all",
                        help="limit scan/apply to one runtime category "
                             "(default: all). Useful for triage.")
    args = parser.parse_args()

    if args.category == "all":
        ACTIVE_CATEGORIES = None
    else:
        ACTIVE_CATEGORIES = {args.category}

    repo_root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
    nb_root = os.path.join(repo_root, "MyIA.AI.Notebooks")

    do_apply = args.apply is not None or args.apply_all

    paths = []
    if args.scan_all or args.apply_all:
        paths = list(iter_notebooks(nb_root))
    else:
        # --apply is nargs="+" (a list; a pre-commit hook appends the staged
        # notebooks here). --scan is a single path. Default to the notebook root.
        targets = args.apply if args.apply else ([args.scan] if args.scan else [nb_root])
        for target in targets:
            if os.path.isdir(target):
                paths.extend(iter_notebooks(target))
            elif os.path.isfile(target):
                paths.append(target)
            else:
                parser.error("path not found: %s" % target)
        paths = list(dict.fromkeys(paths))  # de-dup while preserving order

    total_files = 0
    total_found = 0
    total_fixed = 0
    skipped = []
    for p in sorted(paths):
        found = count_leak_lines(p)
        fixed = 0
        if do_apply and found:
            fixed = strip_in_place(p)[1]
        if not found:
            continue
        total_files += 1
        total_found += found
        total_fixed += fixed
        try:
            rel = os.path.relpath(p, repo_root)
        except ValueError:
            # Windows: p et repo_root sur des volumes differents (D: vs C:).
            # Aucun chemin relatif n'existe alors ; l'absolu reste affichable.
            rel = os.path.abspath(p)
        if do_apply:
            tag = "FIXED" if fixed == found else ("PARTIAL" if fixed else "SKIP")
            print("[%s] %s  (%d leak line(s), %d fixed)" % (tag, rel, found, fixed))
            if fixed < found:
                skipped.append(rel)
        else:
            print("[DEFECT] %s  (%d leak line(s))" % (rel, found))

    mode = "apply" if do_apply else "scan"
    cat_label = "all categories" if ACTIVE_CATEGORIES is None else (
        ", ".join(sorted(ACTIVE_CATEGORIES)))
    print("\n%s summary (%s): %d notebook(s) carrying %d leak line(s)"
          % (mode, cat_label, total_files, total_found))
    if do_apply:
        print("  fixed: %d   skipped: %d file(s)" % (total_fixed, len(skipped)))
        for rel in skipped:
            print("    [unfixed] %s" % rel)

    if args.check and total_found > 0:
        sys.exit(1)

if __name__ == "__main__":
    main()
