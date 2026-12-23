#!/usr/bin/env python3
"""Couche pure de redaction des chemins machine (#26364, tranche T7).

Ce module porte la DECISION de la redaction : reconnaissance d'une fuite
(chemin machine porteur d'un nom d'utilisateur ou banniere NuGet complete),
choix de la strategie (REDACT ou DROP), redaction d'une ligne, bornes
structurelles d'une liste JSON et valeur de champ d'une sortie.

Il est PUR : il recoit du texte ou des structures deja lues et rend des
structures. Aucune lecture de fichier, aucune ecriture, aucun appel reseau,
aucun code de sortie, aucune lecture de l'horloge, aucune journalisation,
aucun print. Le filtre de categories lui est passe en argument
(active_categories) ; l'etat vit dans l'organe
scripts/notebook_tools/environnement/strip_machine_paths.py, qui mesure et ecrit.

L'organe re-expose les noms extraits : le comportement observable est
inchange.
"""

import json
import re

# Multi-runtime, path-based detector. Each ``(label, token)`` covers one
# runtime-family cache context. Keying on the **path** (not the message
# prefix) catches both ``stream`` and ``display_data`` outputs uniformly
# and is robust to future message rewording (cf. ``#6537`` review).
#
# Token order matters for --category CLI arg parsing; ``all`` is implicit
# when active_categories is None (default; category filter unused).
MACHINE_PATH_TOKENS = (
    ("nuget", ".nuget"),
    ("pip", "AppData\\Roaming\\Python"),
    ("ipykernel", "AppData\\Local\\Temp\\ipykernel"),
    ("conda", ".conda\\envs"),
    ("hf", ".cache\\huggingface"),  # forward-slash variant is detected by the
                                    # same token pair because cache tokens are
                                    # substring-matched, not slash-strict
    ("python", "AppData\\Local\\Programs"),  # user-local Python interpreter
                                              # install (``python.exe`` shebang
                                              # / sys.executable printouts);
                                              # missed by ``pip``/``ipykernel``
                                              # because no ``\Roaming\Python``
                                              # or ``\Temp\ipykernel`` segment.
                                              # REDACT strategy: keep the
                                              # ``\Python\Python313\python.exe``
                                              # trailing leaf (pedagogy).
    ("miniconda", "miniconda3\\envs"),  # conda env warning stderr (NOT
                                        # ``.conda\envs`` which is the
                                        # ``conda`` token above — distinct
                                        # install layout). REDACT: keep
                                        # ``\envs\<env>\Lib\site-packages``
                                        # trailing path.
    ("windowsapps", "Microsoft\\WindowsApps"),  # WindowsApps Python launcher
                                                # (``PythonSoftwareFoundation.
                                                # Python.3.13_*.exe`` —
                                                # `py.exe` resolution from the
                                                # Microsoft Store install).
                                                # REDACT: keep the launcher
                                                # filename.
    ("other", "AppData\\Local\\Temp"),  # generic %TEMP% prints (catches
                                        # both ipykernel-pid and bare temp
                                        # files; ipykernel category above is
                                        # strictly more specific and matches
                                        # first when both apply, so this is
                                        # the fallthrough for non-pid temp
                                        # prints like test_audio.mp3)
)

# Backwards-compat alias for the v1 single-NuGet hook (#6563, merged). Kept
# so the canonical tests + pre-commit config (which reference
# ``NUGET_CACHE_TOKEN``) don't break. New code should reference
# ``MACHINE_PATH_TOKENS[0]`` or the ``"nuget"`` label.
NUGET_CACHE_TOKEN = MACHINE_PATH_TOKENS[0][1]  # == ".nuget"

# Username-bearing absolute-path markers — the actual PII payload. The
# dotnet-interactive **tilde** variant (``~\.nuget\packages\...``) is the
# ``%USERPROFILE%`` HOME *placeholder* and carries NONE of these, so it is
# correctly left untouched (no username = no leak).
USERNAME_MARKERS = ("Users\\", "Users/", "/home/")

# The stable placeholder used to replace the leaked username-bearing path
# prefix. Carries no PII (no username marker), so is correctly re-detected
# as **not** a leak on the next scan — making ``--apply-all`` idempotent.
REDACTED_PATH = "<USER_PATH>"

# Numeric process IDs that change on every kernel launch. Unlike the
# username prefix (a stable per-worker leak) a PID is **per-execution**:
# the same notebook re-executed twice emits two different
# ``ipykernel_<N>`` temp paths, producing a spurious ``git diff`` even
# after the username has been redacted. Normalizing the PID to a stable
# placeholder makes the redacted output byte-identical across re-execs
# (motivation: #10061 — the 10 notebooks sharing an ``ipykernel_<N>``
# numeric churn). The PID carries no pedagogy, unlike the trailing
# per-cell source hash (``<hash>.py``), which is stable per cell and is
# left untouched. Currently scoped to the ipykernel family (the proven
# churn source); ``/proc/<N>`` / ``pid=<N>`` are deferred to a follow-up
# — they are rarer in notebook outputs and broader matching risks
# normalizing legitimate numeric literals.
_IPYKERNEL_PID_PATTERN = re.compile(r"ipykernel_\d+")


def normalize_bs(text):
    """Collapse doubled backslashes (``\\\\``) to single (``\\``).

    C538-L1 — JSON re-serialization of sub-conversation-log strings (multi-
    agent ``run_conversation()``, NotebookMaker orchestration, L495) doubles
    every backslash of the embedded sub-notebook's pip output. Detection
    tokens and the redaction loop's separator consume are single-bs; without
    normalization, the doubled form bypasses both. Only used in-memory;
    callers are responsible for the byte-fidelity choice (the redacted
    output is written back via ``json.dumps`` re-encoding, which collapses
    the doubled escapes to a clean single-bs representation).
    """
    if not isinstance(text, str):
        return text
    return text.replace("\\\\", "\\")


def normalize_runtime_pids(text):
    """Replace per-execution numeric PIDs with stable placeholders.

    Covers the ipykernel per-cell temp directory (``ipykernel_<N>``) so that
    two re-executions of the same notebook redact to the same
    ``ipykernel_<pid>`` form instead of differing on the PID. Applied after
    the username-redaction loop in :func:`redact_line`, so every caller of
    the strip pipeline benefits from a single normalization site.
    """
    if not isinstance(text, str):
        return text
    return _IPYKERNEL_PID_PATTERN.sub("ipykernel_<pid>", text)

# Output fields that can carry the leak:
# - ``data["text/plain"]`` / ``data["text/html"]`` for ``display_data`` /
#   ``execute_result`` outputs.
# - top-level ``text`` for ``stream`` outputs (most Python ``UserWarning``
#   / ``DeprecationWarning`` lines live in stderr ``text``).
DATA_KEYS = ("text/plain", "text/html")
STREAM_KEY = "text"
ALL_KEYS = DATA_KEYS + (STREAM_KEY,)

# Match only the observed extension-loader banner, including custom caches.
# Anchoring protects other text in the same element from NuGet's DROP policy.
_NUGET_EXTENSION_BANNER = re.compile(
    r"Loading extensions from `(?:/|[A-Za-z]:[\\/]|\\\\)"
    r"(?:[^`\r\n]*[\\/])?[A-Za-z0-9_.-]+[\\/]"
    r"[0-9][A-Za-z0-9.+-]*[\\/]interactive-extensions[\\/]dotnet[\\/]"
    r"[A-Za-z0-9_.-]+\.dll`(?:\r?\n)?"
)


def is_nuget_extension_banner(text):
    """Recognize a complete loader banner, not arbitrary absolute paths."""
    return isinstance(text, str) and _NUGET_EXTENSION_BANNER.fullmatch(text) is not None


def active_tokens(active_categories=None):
    """Return the list of ``(label, token)`` pairs to consider for detection.

    ``None`` (default) means "all categories". Otherwise filter to those
    whose label is in ``active_categories``.
    """
    if active_categories is None:
        return list(MACHINE_PATH_TOKENS)
    return [t for t in MACHINE_PATH_TOKENS if t[0] in active_categories]


def has_leak(text, active_categories=None):
    """Return True for a username leak or standalone NuGet loader banner.

    Path-based: requires BOTH a runtime cache-context token (nuget/pip/
    ipykernel/conda/hf/other per ``MACHINE_PATH_TOKENS``) AND a username
    absolute-path marker (``Users\\``, ``Users/``, ``/home/``). The tilde HOME
    placeholder carries neither marker and is left untouched. The NuGet
    banner exception is signature-based and category-filtered.

    Normalizes ``\\\\`` to ``\\`` before matching (C538-L1) so double-bs
    JSON-escaped paths (orchestration sub-conversation logs) are still
    detected.
    """
    if not isinstance(text, str):
        return False
    if ((active_categories is None or "nuget" in active_categories)
            and is_nuget_extension_banner(text)):
        return True
    norm = normalize_bs(text)
    if not any(token in norm for _, token in active_tokens(active_categories)):
        return False
    return any(marker in norm for marker in USERNAME_MARKERS)


def redact_line(text):
    """Return ``text`` with the leaked username path prefix replaced by
    ``<USER_PATH>``, preserving any trailing relative path (which carries
    pedagogy: library/source-file/symbol name).

    Strategy:
    1. Locate the username marker substring (``C:\\Users\\<u>\\`` or
       ``/Users/<u>/`` or ``/home/<u>/``).
    2. Find the **next** ``\\`` or ``/`` AFTER the username marker that ends
       a *runtime-distinct* leaf (one of the well-known cache tokens
       ``.nuget\\``, ``AppData\\Roaming\\Python\\``,
       ``AppData\\Local\\Temp\\ipykernel_``, ``.conda\\envs\\``,
       ``.cache\\huggingface\\``, ``AppData\\Local\\Temp\\``), then keep
       everything from that point onward.
    3. Replace the username prefix (everything BEFORE that point) with
       ``<USER_PATH>``.

    Edge cases:
    - Pure token lines without trailing relative path (e.g. ``Audio cree:
      C:\\Users\\<u>\\AppData\\Local\\Temp\\test_audio.mp3``): the leaf
      marker is ``AppData\\Local\\Temp\\`` and ``test_audio.mp3`` is the
      trailing relative filename (kept verbatim).
    - Multiple username markers in one line (rare, e.g. a HuggingFace
      ``UserWarning`` whose message embeds both the pip AppData path AND
      the HF cache path): **loop iteratively, scrub ALL occurrences**
      (L499). Embedded URLs (e.g. ``https://example.com/C:/Users/foo/bar``)
      do not contain a SECOND ``C:\\Users\\<u>\\`` segment, so the loop
      is a no-op on real URLs.
    - Double-backslash paths (C538-L1): a sub-conversation-log JSON
      serialization doubles every backslash, producing
      ``C:\\\\Users\\\\<u>\\\\...``. Normalized once at function entry
      (``normalize_bs``) to ``C:\\Users\\<u>\\...``, the standard loop
      then consumes the username correctly and the redacted output
      re-serializes to the canonical ``<USER_PATH>\\...`` form.
    - The tilde HOME placeholder (``~\\.nuget\\packages\\...``) carries no
      username marker so is rejected by ``has_leak`` upstream; not touched.
    """
    if not isinstance(text, str):
        return text  # defensive: caller invariant is ``has_leak`` first.

    # Normalize doubled backslashes once (C538-L1). Operates on the
    # in-memory string; the byte-fidelity guarantee of the strip is
    # preserved because the redacted output is always re-encoded via
    # ``json.dumps`` at the substitution site (``strip_in_place``), which
    # produces the canonical single-bs JSON form regardless of the input
    # width.
    text = normalize_bs(text)

    # Iterate leftmost-then-redact until no username marker remains (L499).
    # A single line can legitimately carry multiple ``Users\<u>`` PII
    # occurrences — e.g. a HuggingFace ``UserWarning`` whose text begins
    # with the pip AppData path (Python origin) and then names the HF
    # cache path (the data origin), both real ``Users\<u>`` leaks. We
    # must scrub BOTH, not just the leftmost. Embedded-URL safety is
    # preserved by the same loop: URLs of the form
    # ``https://example.com/C:/Users/foo/bar`` do not contain a SECOND
    # ``Users\<u>`` segment, so the second pass is a no-op on real URLs.
    out = text
    while True:
        # Find the leftmost username marker.
        leftmost_idx = -1
        leftmost_marker_len = 0
        for marker in USERNAME_MARKERS:
            idx = out.find(marker)
            if idx != -1 and (leftmost_idx == -1 or idx < leftmost_idx):
                leftmost_idx = idx
                leftmost_marker_len = len(marker)
        if leftmost_idx == -1:
            break  # no more leaks — done

        # Advance past the *entire username segment* (including its trailing
        # separator) so the username itself is dropped from the output. The
        # username is the directory segment IMMEDIATELY after the marker
        # (``Users\`` / ``Users/`` / ``/home/``) — it runs until the NEXT
        # ``\\`` or ``/`` character.
        after_marker = leftmost_idx + leftmost_marker_len  # points at ``<u>``
        while after_marker < len(out) and out[after_marker] not in ("\\", "/"):
            after_marker += 1
        if after_marker < len(out) and out[after_marker] in ("\\", "/"):
            after_marker += 1  # consume the trailing separator

        # If the marker is preceded by a Windows drive letter ``X:\`` (or
        # Unix ``/home/`` marker followed by extra path; here we just handle
        # the drive-letter + leading-separator), consume the prefix so the
        # output drops it too (cleaner anonymization: ``X:\Users\<u>\...``
        # → ``<USER_PATH>\...``, matching the v1 first-occurrence convention).
        # Pattern is ``[A-Z]:\`` or ``[A-Z]:/`` immediately before the marker.
        drive_start = leftmost_idx
        if leftmost_idx >= 3 and out[leftmost_idx - 1] == "\\" \
                and out[leftmost_idx - 2] == ":" \
                and out[leftmost_idx - 3].isalpha():
            drive_start = leftmost_idx - 3  # consume ``X:\``

        # Replace ``<prefix>Users\<u>\...`` with ``<prefix><USER_PATH>\...``.
        # Preserve any bytes BEFORE ``drive_start`` (the second occurrence
        # may be mid-line; bytes before it carry the first runtime prefix
        # that we want to keep in the output).
        out = out[:drive_start] + REDACTED_PATH + "\\" + out[after_marker:]
    # Normalize per-execution PIDs (e.g. ``ipykernel_30104`` -> ``ipykernel_<pid>``)
    # so two re-execs redact to the same form (no spurious diff). Applied after the
    # username loop so the redacted trailing path is normalized too.
    return normalize_runtime_pids(out)


def field_value(out, key):
    """Return the list/str value of output field ``key``, or None.

    ``data["text/plain"|"text/html"]`` for display_data/execute_result;
    top-level ``text`` for stream outputs. (A bare ``"text"`` key is
    stream-specific in nbformat outputs — display_data nests text under
    ``data``, so there is no collision with ``text/plain``.)
    """
    if key in DATA_KEYS:
        data = out.get("data", {})
        if not isinstance(data, dict):
            return None
        return data.get(key)
    if key == STREAM_KEY:
        return out.get(STREAM_KEY)
    return None


def output_has_leak(blob, active_categories=None):
    """Return True if any element of a field value (list or str) leaks."""
    if isinstance(blob, list):
        return any(has_leak(el, active_categories) for el in blob)
    return has_leak(blob, active_categories)


def first_matching_label(text, active_categories=None):
    """Return the label (string part of the first ``(label, token)`` tuple
    in ``MACHINE_PATH_TOKENS``) whose token is a substring of ``text``.

    The ordering of ``MACHINE_PATH_TOKENS`` is the **priority order**: earlier
    tokens are more specific (e.g. ``ipykernel`` precedes ``other`` because
    an ipykernel-temp-path is also a Temp-path but the runtime distinction
    matters for downstream strategy logic).

    Normalizes ``\\\\`` to ``\\`` first (C538-L1) so double-bs
    JSON-escaped paths still report their proper category (avoids a
    spurious "" (no-match) fallback when a double-bs line leaked past
    the v1 token guard).
    """
    if not isinstance(text, str):
        return ""
    if ((active_categories is None or "nuget" in active_categories)
            and is_nuget_extension_banner(text)):
        return "nuget"
    norm = normalize_bs(text)
    for label, token in MACHINE_PATH_TOKENS:
        if token in norm:
            return label
    return ""


def find_data_list_bounds(raw, key):
    """Return list of ``(body_start, body_end)`` for each ``"<key>": [...]``
    block in ``raw`` notebook JSON (JSON-string-aware bracket balancing).

    Mirrors ``environnement/strip_probe_banner.py._find_text_html_list_bounds`` but
    parameterized on the data key. ``body_start`` is the offset right after
    the opening ``[``, ``body_end`` is the closing ``]`` (exclusive).

    JSON-string-awareness is essential: ``]`` inside a JSON string literal
    (e.g. a path with a bracket, or a JS array literal the kernel may embed)
    must not prematurely close the list.
    """
    blocks = []
    head_pat = re.compile(r'"' + re.escape(key) + r'"\s*:\s*\[')
    for head in head_pat.finditer(raw):
        body_start = head.end()
        depth = 1
        i = body_start
        in_string = False
        escape_next = False
        while i < len(raw):
            ch = raw[i]
            if escape_next:
                escape_next = False
                i += 1
                continue
            if in_string:
                if ch == "\\":
                    escape_next = True
                elif ch == '"':
                    in_string = False
                i += 1
                continue
            if ch == '"':
                in_string = True
                i += 1
                continue
            if ch == "[":
                depth += 1
            elif ch == "]":
                depth -= 1
                if depth == 0:
                    blocks.append((body_start, i))
                    break
            i += 1
    return blocks


def hit_value_spans(raw, hits):
    """Locate hit output values structurally, without reserializing JSON.

    Key names can also occur in metadata or non-code cells; matching the raw
    spelling alone would risk editing those unrelated fields. The parsed hits
    establish the allowed paths, while these offsets preserve all other bytes.
    """
    paths = {
        ("cells", ci, "outputs", oi, "data", key) if key in DATA_KEYS
        else ("cells", ci, "outputs", oi, key)
        for ci, oi, key in hits
    }
    decoder = json.JSONDecoder()
    whitespace = re.compile(r"\s*")
    spans = {}

    def skip(i):
        return whitespace.match(raw, i).end()

    def visit(i, path):
        i = skip(i)
        start = i
        if raw[i] == "{":
            i = skip(i + 1)
            while raw[i] != "}":
                key, i = decoder.raw_decode(raw, i)
                i = skip(i)
                i = visit(i + 1, path + (key,))  # skip colon
                i = skip(i)
                if raw[i] == ",":
                    i = skip(i + 1)
                else:
                    break
            i += 1  # closing brace
        elif raw[i] == "[":
            i = skip(i + 1)
            index = 0
            while raw[i] != "]":
                i = visit(i, path + (index,))
                index += 1
                i = skip(i)
                if raw[i] == ",":
                    i = skip(i + 1)
                else:
                    break
            i += 1  # closing bracket
        else:
            _, i = decoder.raw_decode(raw, i)
        if path in paths:
            spans[path] = (start, i)
        return i

    visit(0, ())
    return set(spans.values())


def redact_drop_strategy(decoded, label):
    """Return ``(new_decoded_str, strategy)`` for a leak-bearing decoded
    element belonging to category ``label``.

    - For ``"nuget"`` (the canonical merged #6563/#6567 path): ``DROP``
      (return ``None`` to signal full removal).
    - For all other categories: ``REDACT`` (return the redacted string;
      the caller will substitute the JSON-encoded element with the redacted
      encoding).

    The NuGet DROP behaviour is FROZEN — backwards-compat with the
    already-merged #6567 batch, which replaced leak-bearing elements with
    empty strings (drop_in_place semantics). Changing NuGet to REDACT would
    re-introduce non-empty strings into the 8 already-shipped notebooks,
    dirtying their diff and forcing a no-op follow-up cleanup.
    """
    if label == "nuget":
        return (None, "drop")
    return (redact_line(decoded), "redact")
