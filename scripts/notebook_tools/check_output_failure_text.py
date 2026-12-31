"""Ratchet gate: a re-execution must not ADD tool-failure text or machine paths
to committed notebook outputs.

Issue #11685. Commit 988155353765b07adcef4a43e3b0e01611cfa61a re-executed
Infer-3-Factor-Graphs and Infer-8-TrueSkill on a machine without Graphviz.
Six failure banners and twelve absolute machine paths entered the committed
outputs of two published pedagogical notebooks, and the three surfaces
consulted at merge time all returned CLEAN:

  1. ``output_type == "error"``: 0 before, 0 after. The .NET helper writes the
     Graphviz failure to ``stdout``; it never raises. No structural error
     counter can see it.
  2. Render volume by MIME family: +862 B / -1411 B. The SVG survived through
     a fallback path, so both deltas sat in the noise.
  3. ``_UNAVAILABLE_PATTERNS`` of check_render_volume_delta.py -- three
     hand-written patterns (``non disponible``, ``not available``,
     ``importerror``). The real message matches none of them.

Surface 3 is the failure mode this file exists to close: "found nothing" and
"did not look" returned the same value. A pattern set is validated by its
FALSE NEGATIVES -- write the forms it must catch, then check that it catches
them -- never by its hits. Hence ``--self-test``, which replays the founding
commit and REFUSES to pass if it comes back empty.

Two classes, both ratcheted 0 -> N against the merge base:

  TOOL_FAILURE   text in a stream / text-plain output saying an external tool
                 could not be started or was not found.
  MACHINE_PATH   an absolute filesystem path of the executing machine
                 (``D:\\dev\\...``, ``/home/<user>/``, ``/Users/<user>/``).
  PRIVATE_ADDRESS an address of a private network (``192.168.``, ``10.``,
                 ``172.16.`` to ``172.31.``) in a cell SOURCE or an output --
                 the ``os.environ.get(..., <address>)`` default and the
                 ``httpx`` INFO echo of it. Docker-internal ``172.17.`` /
                 ``172.18.`` / ``192.168.112.`` are exempt; a bare
                 ``10.0.0.0`` version string is not an address (#33244).

A third, ADVISORY class (#18916, Lean-10 demo mode):

  DECLARED_FALLBACK  one of the two DEGRADED_HINT soft motifs whose banner is
                 printed BY THE CELL'S OWN SOURCE -- a demo-mode stub that
                 says, in its own code, what it will print when the tool is
                 absent (``print('[SKIP] LeanDojo non disponible')``, or an
                 f-string stub under a literal ``[SKIP]`` marker). Reported,
                 never gated: a documented fallback is not an unnoticed
                 failure. Hard patterns stay unexemptible in every case.

                 The exemption is additionally CONDITIONED ON THE BASE: a
                 declared banner is not a fallback when the same cell (by
                 ``id``) carried a substantial output at the merge base. A
                 render replaced by a banner is a LOSS OF CAPABILITY -- the
                 damage #3473 / #11685 measured -- so that hit stays a
                 TOOL_FAILURE and keeps gating. Only a cell that is new, or
                 that was already in fallback at base, is a DECLARED_FALLBACK.

Only notebooks CHANGED between the merge base and HEAD are judged, and only
occurrences whose count GREW are reported. A notebook that already carried
such text keeps it: this is a ratchet, not a repo-wide scold. Pre-existing
debt is surfaced by ``--all`` (advisory sweep), never by the gate.

MACHINE_PATH is also matched on document and cell METADATA string values
(``metadata.path``, or any metadata key whose value is a string), not only on
cell outputs (#14513): a re-execution can leak an absolute path into
``metadata.path`` without touching a single output, which the output-only gate
read as ``0 regressed`` while the branch carried the path. The extension is
kept to MACHINE_PATH -- metadata never carries a tool-failure banner, and the
convention permits normalizing a metadata key by hand (secrets-hygiene rule 6)
only because the gate has to be able to SEE it first.

Texte de programme affiche (#20120) : un chemin qui est l'argument littéral
d'un appel ecrit sur la ligne affichee par la cellule (un source genere que
le carnet imprime, par exemple) n'est pas emis par le runtime. Il sort de
MACHINE_PATH et est compte a part dans la classe PROGRAM_LITERAL de --all,
jamais silencieusement. Conditions et bornes : ``_is_program_literal``.

The sweep also ventilates a third class, ``DEGRADED_HINT`` (#11692): the two
soft "non disponible / not available" motifs, which on an absolute sweep are
the large majority of hits and are mostly DELIBERATE fallback banners. They
stay inside TOOL_FAILURE_PATTERNS for the gate (a 0 -> N jump on a branch is
still signal) but are reported in their own count by ``--all`` and never
summed into the TOOL_FAILURE total -- so an advisory sweep no longer reads
as a cleanup backlog that is mostly noise.

A third axis, ``CAPABILITY_DOWNGRADE`` (#14603), is ADVISORY and never gates:
a re-execution on a machine without the capability the notebook was written
for (GPU -> CPU) produces well-formed output -- "Device : cpu" is a correct
execution report, not a failure banner, so the two gating classes are blind
to it BY DESIGN. What makes the downgrade invisible rather than merely
unclassified is the second half-turn: the witness line printed under
``if gpu_available:`` disappears at the same time, so the output diff looks
exactly like a legitimate re-execution. The finding is the COUPLE on one
cell with byte-identical source: capability value regression AND
witness-line disappearance. Founding replay: #14262 (be6a8c7f3b9e ->
0ea56ae0f, GenAI/Audio 02-4-Demucs cells 10/31, cuda + "VRAM utilisee" ->
cpu, VRAM gone) -- a state that existed TRANSIENTLY on the #14262 branch
while the gate read 0 regressed; the branch's own final GPU re-exec (merged
as 15c205323) restored cuda, which main still carries. The replay pair
documents what this axis would have flagged had the branch merged mid-leg.
A deliberate documented CPU run (RECOVERABLE-MACHINE verdict in the PR
body) passes: the lift is written in the report line itself.

Usage:
    python check_output_failure_text.py <base-ref> [--json]
    python check_output_failure_text.py --all [--json]
    python check_output_failure_text.py --self-test

Base ref is resolved to merge-base(base-ref, HEAD): a branch behind its base
is judged on its own diff only. Comparing trees instead attributes to the PR
everything the base advanced meanwhile -- measured at 15 notebooks / 9
regressions vs 1 / 0 on #11528, and that false verdict is the dangerous kind
(it sends an author to "repair" notebooks they never opened).

Exit 1 iff at least one changed notebook grew either class.
"""

import argparse
import json
import subprocess
import sys
from pathlib import Path

# Couche de balayage pure extraite (#26364, tranche T7) : l'organe la
# reexporte dans son espace de noms, si bien que le comportement observable
# ne change pas.
import output_failure_scan  # noqa: F401  (reexport du module)
from output_failure_scan import (
    BS,
    BENIGN_BANNERS,
    CAPABILITY_ORDER,
    CAPABILITY_VALUE_RE,
    CAPABILITY_WITNESS_PATTERNS,
    DEGRADED_HINT_PATTERNS,
    MACHINE_PATH_PATTERNS,
    PRIVATE_ADDRESS_RE,
    SKIP_MARK,
    TOOL_FAILURE_PATTERNS,
    _WEB_URL,
    _base_cell_for,
    _capability_values,
    _cell_output_text,
    _cell_source,
    _declared_fallback,
    _in_fallback,
    _is_degraded_hint,
    _is_program_literal,
    _is_trace_line,
    _path_probe,
    _preserves_base_render,
    _sample_location,
    _substantial_output,
    _TRACE_LINE_MARKERS,
    _witness_count,
    capability_downgrades,
    metadata_texts,
    output_texts,
    scan,
)

# Same exclusions as check_papermill_ratchet.py / check_exec_ratchet.py.
EXCLUDE_MARKERS = ("/.ipynb_checkpoints/", "/archive/", "/_output/",
                   "/research/")

# Founding commit, replayed by --self-test. Expected floor measured firsthand
# against its parent (see #11685).
SELF_TEST_COMMIT = "988155353765b07adcef4a43e3b0e01611cfa61a"
SELF_TEST_MIN_TOOL = 6
SELF_TEST_MIN_PATH = 12


# Witnesses: real strings observed in committed outputs. The self-test asserts
# each is matched by at least one pattern -- the false-negative check the
# founding incident needed and did not have.
_PATTERN_WITNESSES = (
    "Problem with converting DOT to SVG",
    "An error occurred trying to start process 'dot' with working directory",
    'If "dot" program is not installed, install Graphviz',
    'and add a path to "dot" to the PATH',
    "Le fichier specifie est introuvable.",
    "ModuleNotFoundError: No module named 'simanneal'",
    # #24051 : la levee reelle, en forme Windows. Aucun motif voisin ne la
    # couvre -- ni « no such file », ni « fichier ... est introuvable » -- donc
    # elle epingle le motif FileNotFoundError lui-meme, et pas son voisinage.
    "FileNotFoundError: [WinError 3] Le chemin d'acces specifie est "
    "introuvable: 'D:" + BS + "dev" + BS + "CoursIA'",
    "graphviz.backend.ExecutableNotFound",
    "bash: dot: command not found",
    "simanneal non disponible",
    "ImportError: cannot import name 'X' from 'y'",
    "Could not find native implementation of external declaration "
    "'TorchLean.Storage.Internal.floatBufferAppendSliceNative'",
    # #21816 : les deux lignes committeees par le blob degrade de
    # Barbie-Schreck (avant #21815), telles quelles -- la premiere porte deux
    # des trois motifs, la seconde le troisieme.
    "ERROR:BarbieVsAne:Erreur generation image: Workflow execution failed "
    "(server reported error)",
    "WARNING:BarbieVsAne:Illustration indisponible pour cette replique",
    # #24490 : le bandeau de repli du carnet LTX-2 (02-5), tel que la cellule
    # l'imprime -- prefixe en majuscules + type d'exception. La chaine vient
    # de la SOURCE de la branche de la PR (le `print` de la cellule), pas
    # d'une sortie commitee : c'est la seule surface ou elle apparait, et
    # c'est celle qu'une re-execution ratée produirait.
    "GENERATION NON EXECUTEE - stack ComfyUI indisponible "
    "(URLError : <urlopen error [Errno 11001]>)",
)


_PATH_WITNESSES = (
    "D:" + BS + "dev" + BS + "CoursIA-2-c1301-231-fbpy" + BS + "MyIA.AI.Notebooks",
    "/home/agent/CoursIA/MyIA.AI.Notebooks",
    "/Users/jsboige/CoursIA/scripts",
)

# #33244: the founding instance, the httpx echo, and one witness per range.
# The exemption witnesses (Docker-internal, version string) sit in the
# self-test as negatives: an exemption that only proves it silences is
# indistinguishable from a hole.
_PRIVATE_ADDRESS_WITNESSES = (
    "vllm_base = os.environ.get('VLLM_BASE_URL') or "
    '"http://192.168.1.10:5002/v1"',
    "INFO:httpx:HTTP Request: POST http://192.168.1.10:5002/v1/"
    'chat/completions "HTTP/1.1 200 OK"',
    "hote resolu (hote-exemple -> 192.168.1.11)",
    "http://172.20.3.4:5000",
    "http://10.2.3.4:8000",
    "http://10.2.3.4/v1",
)


# Founding downgrade replay (#14603): the CPU re-exec of #14262. Expected
# floor measured firsthand: 02-4-Demucs cells 10 and 31 regress
# (cuda + VRAM -> cpu, VRAM gone) while cell 4 was restored mid-range
# (net cuda -> cuda, must NOT fire -- the upgrade guard below is what keeps
# the restoration from being re-flagged in the 39f96fb82..0ea56ae0f
# direction). The degraded head is branch-side history of the squash-merged
# PR -- absent from any fresh clone (fetch-depth: 0 carries refs/heads
# only) -- so the replay pair is pinned as a fixture carrying the real
# cells verbatim, never read from git objects that may not be there.
DOWNGRADE_REPLAY_FIXTURE = "demucs_downgrade_pair_14603.json"
SELF_TEST_MIN_DOWNGRADE = 2

# #21816 : la mesure du blob degrade de Barbie-Schreck (0dbdd963ec) est 4 hits
# en dur, stable et reproduite hors du harnais (cellule 24, flux 17/20/36/39).
# Le plancher du controle positif epingle cette mesure : un `>= 2` laissait
# passer une regression qui perdrait deux des quatre motifs et resterait verte,
# alors que la valeur attendue est connue. `--self-test` imprime la mesure, donc
# une re-serialisation du carnet qui la deplacerait se lit dans la sortie.
SELF_TEST_MIN_COMFY_HITS = 4


def git(*args, cwd=None):
    """Run a git command, returning stdout (utf-8) or None on failure."""
    try:
        out = subprocess.run(["git", "-c", "core.quotePath=false", *args], cwd=cwd, capture_output=True,
                             encoding="utf-8", errors="replace", check=False)
    except OSError:
        return None
    return out.stdout if out.returncode == 0 else None


def resolve_base(base, cwd=None):
    """Resolve `base` to merge-base(base, HEAD). See module docstring."""
    out = git("merge-base", base, "HEAD", cwd=cwd)
    return out.strip() if out and out.strip() else base


def changed_notebooks(base, head="HEAD", cwd=None):
    """Notebooks added/copied/modified/renamed between base and head."""
    out = git("diff", "--name-only", "--diff-filter=ACMR", base, head,
              "--", "*.ipynb", cwd=cwd)
    if out is None:
        return []
    paths = []
    for line in out.splitlines():
        posix = line.strip().replace(BS, "/")
        if posix and not any(m in "/" + posix for m in EXCLUDE_MARKERS):
            paths.append(posix)
    return sorted(paths)


def _parse_rename_status(out):
    """{chemin a la tete: chemin a la base} depuis une sortie ``--name-status``.

    Extrait du corps de ``renamed_notebooks`` (#26914) : les tests pytest de
    l'organe frere ``check_uncommented_code`` doublent son self-test et
    verifient le parseur SEUL, sur des sorties fabriquees -- pas via un stub
    de git. Seules les lignes ``R<score>\\t<ancien>\\t<nouveau>`` comptent :
    A/M/D sont ignorees, et une paire D+A (similarite sous ``-M``) n'est pas
    un renommage -- c'est le sur-signalement assume, jamais un blanchiment.

    ``None`` (git muet) rend une table vide ; les antislashs Windows sont
    normalises pour rester comparables aux chemins ``--name-only``.
    """
    renames: dict[str, str] = {}
    if out is None:
        return renames
    for line in out.splitlines():
        parts = [p for p in line.split("\t") if p]
        if len(parts) == 3 and parts[0].startswith("R"):
            renames[parts[2].strip().replace(BS, "/")] = (
                parts[1].strip().replace(BS, "/"))
    return renames


def renamed_notebooks(base, head="HEAD", cwd=None, git_fn=None):
    """{chemin a la tete: chemin a la base} pour les carnets RENOMMES.

    Lecture git partagee par les organes freres en mode diff : un carnet
    renomme est absent de la base a son chemin de tete, et la base lue a
    ce chemin rend ``None`` -- le carnet passe pour neuf. Mesure fondatrice
    #26381 (pur renommage CamelCase) : 44 renommages, dont 32 R100, lus
    comme 44 ajouts -- 8 carnets signales chez check_uncommented_code sur
    du code preexistant, 44 lignes « added » chez les cliquets.

    ``-M`` force la detection de renommage sans dependre de ``diff.renames`` ;
    ``--diff-filter=R`` seul : une COPIE garde sa source vivante a la tete,
    c'est un vrai ajout, pas un renommage. Sortie ``--name-status`` :
    ``R100\\t<ancien>\\t<nouveau>`` ; un R090 (renomme + edite) mappe pareil
    -- c'est la base qu'on cherche, pas la qualite du rapprochement.

    ``git_fn`` (interne) laisse un module frere deleguer l'appel avec SON
    propre ``git`` module-level : un stub ``monkeypatch.setattr`` cible le
    module appelant, pas celui qui definit la commande (#26914).

    Un renommage dont la CIBLE est hors perimetre (``_output``, archive,
    recherche) sort de la table : ``changed_notebooks`` ne la rendra pas non
    plus -- les deux tables partagent le meme filtre ``EXCLUDE_MARKERS``.
    """
    out = (git_fn or git)("diff", "-M", "--name-status", "--diff-filter=R",
                          base, head, "--", "*.ipynb", cwd=cwd)
    renames = _parse_rename_status(out)
    return {new: old for new, old in renames.items()
            if not any(m in "/" + new for m in EXCLUDE_MARKERS)}


def all_notebooks(cwd=None):
    """Every tracked deliverable notebook (advisory sweep)."""
    out = git("ls-files", "*.ipynb", cwd=cwd)
    if out is None:
        return []
    paths = []
    for line in out.splitlines():
        posix = line.strip().replace(BS, "/")
        if posix and not any(m in "/" + posix for m in EXCLUDE_MARKERS):
            paths.append(posix)
    return sorted(paths)


def read_notebook_at(ref, path, cwd=None):
    """Notebook JSON at a git ref (None = working tree), or None if absent."""
    if ref is None:
        try:
            return json.loads(Path(path).read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return None
    raw = git("show", ref + ":" + path, cwd=cwd)
    if raw is None:
        return None
    try:
        return json.loads(raw)
    except ValueError:
        return None


def compare(base_ref, head_ref, paths, cwd=None, renames=None):
    """Per-notebook growth of each class between base_ref and head_ref.

    ``renames`` ({chemin tete: chemin base}, cf. ``renamed_notebooks``) fait
    lire la base a l'ANCIEN chemin d'un carnet renomme : sans lui, le chemin
    de la tete est absent de la base et le carnet part en ``added`` -- les 44
    renommages de #26381 y comptaient comme des ajouts de branche.
    """
    rows = []
    for path in paths:
        base_nb = read_notebook_at(base_ref, (renames or {}).get(path, path),
                                   cwd=cwd)
        head_nb = read_notebook_at(head_ref, path, cwd=cwd)
        if head_nb is None:
            continue
        # A notebook ADDED by the branch has no base blob. Counting its whole
        # content as growth turns the ratchet into an absolute gate for that
        # one file -- the over-accusation shape measured on #11528 and #11668.
        # It is reported (advisory) and never gates.
        added = base_nb is None
        # The base side is scanned without a base of its own: its counts keep
        # their historical classification, so a branch cannot lower the bar by
        # reclassifying the reference it is measured against.
        b = scan(base_nb)
        h = scan(head_nb, base_nb=base_nb)
        row = {"notebook": path, "added": added, "classes": {}}
        regressed = False
        for cls in ("TOOL_FAILURE", "MACHINE_PATH", "PRIVATE_ADDRESS"):
            n_base, n_head = len(b[cls]), len(h[cls])
            entry = {"base": n_base, "head": n_head, "delta": n_head - n_base}
            if n_head > n_base:
                if not added:
                    regressed = True
                entry["samples"] = [{"cell": c, "match": t}
                                    for c, t in h[cls][:6]]
            row["classes"][cls] = entry
        # DECLARED_FALLBACK (#18916): soft motifs whose banner is printed BY
        # THE CELL'S OWN SOURCE (demo-mode stubs). Advisory only -- never in
        # the gating loop above, so a branch adding stubs does not regress.
        df_b, df_h = len(b["DECLARED_FALLBACK"]), len(h["DECLARED_FALLBACK"])
        row["classes"]["DECLARED_FALLBACK"] = {
            "base": df_b, "head": df_h, "delta": df_h - df_b}
        # Advisory axis (#14603): needs a base blob, never gates.
        row["capability_downgrades"] = (capability_downgrades(base_nb, head_nb)
                                        if base_nb is not None else [])
        row["regressed"] = regressed
        rows.append(row)
    return rows


def self_test(cwd=None):
    """Positive control. A detector that cannot be shown to fire is
    indistinguishable from one that is unplugged."""
    failures = []

    for witness in _PATTERN_WITNESSES:
        if not any(p.search(witness) for p in TOOL_FAILURE_PATTERNS):
            failures.append("TOOL_FAILURE witness unmatched: " + repr(witness))
    for witness in _PATH_WITNESSES:
        if not any(p.search(witness) for p in MACHINE_PATH_PATTERNS):
            failures.append("MACHINE_PATH witness unmatched: " + repr(witness))
    # #33244: every range witness fires, and the exempted / non-address
    # forms stay silent (Docker-internal 172.17./172.18./192.168.112., a
    # .NET Version=10.0.0.0 string, and the documented bare-10.x bound).
    for witness in _PRIVATE_ADDRESS_WITNESSES:
        if not PRIVATE_ADDRESS_RE.search(witness):
            failures.append("PRIVATE_ADDRESS witness unmatched: "
                            + repr(witness))
    for exempt in ("http://172.17.0.1:2375", "http://172.18.2.3:2375",
                   "http://192.168.112.5:2375",
                   "warning: Version=10.0.0.0, Culture=neutral",
                   "hote 10.0.0.5 dans le reseau"):
        if PRIVATE_ADDRESS_RE.search(exempt):
            failures.append("PRIVATE_ADDRESS exemption broken: "
                            + repr(exempt))
    # The class scans cell SOURCES too, code and markdown alike -- the
    # default-value literal lives there, invisible to output scans.
    _src_only = scan({"cells": [{"cell_type": "code",
                                 "source": "u = os.environ.get('X', "
                                           "'http://192.168.1.10:5002/v1')\n",
                                 "outputs": []}]})
    if len(_src_only["PRIVATE_ADDRESS"]) != 1:
        failures.append("source default not flagged: " + repr(_src_only))
    _md_only = scan({"cells": [{"cell_type": "markdown",
                                "source": "l'hote (hote-exemple -> "
                                          "192.168.1.11) se resolut",
                                "outputs": []}]})
    if len(_md_only["PRIVATE_ADDRESS"]) != 1:
        failures.append("markdown prose address not flagged: "
                        + repr(_md_only))

    # Negative control: ordinary pedagogical output must stay silent.
    for benign in ("P(Auburn) = 0,700",
                   "Compiling model... done.",
                   "Solution trouvee en 11.39s (avec simanneal)",
                   "Energie finale: 0 | Solution valide: True",
                   "Backtracking: 49/201/295 appels",
                   # LLM-generated code sample: literal backslash-n ESCAPES in
                   # the response text are data, not drive paths -- the
                   # 2-char minimum segment quantifier keeps them out.
                   r"pour 1..n:\n\ndef fizzbuzz(n):\n    result = []",
                   # Citation d'une classe d'exception par une reponse de LLM
                   # (#20701) : le nom nu dans un tableau de risques, le
                   # meme nom entre backticks avec un message, et en prose.
                   # Une citation est une donnee, pas une levee.
                   "| **Imports plats vs package** : le projet utilise "
                   "`from utils import ...` (pas de package) | `ImportError` "
                   "si la CLI est lancee depuis un autre dossier | Meme "
                   "pattern que `tests/test_utils.py` : `sys.path` ou "
                   "lancement depuis `sample_project/` ; ne pas introduire "
                   "d'imports relatifs |",
                   "Voir `ImportError: cannot import name 'X'` dans la doc.",
                   "Le module peut lever ImportError pendant l'import.",
                   # Citation de FileNotFoundError par une reponse de LLM
                   # (#24051) : la prose mesuree sur 01-Claude-CLI-Bases telle
                   # quelle, la meme citation dans un extrait de code, et la
                   # forme complete entre backticks. Un extrait de code et une
                   # citation sont des donnees, pas une levee.
                   "Attraper des exceptions precises (except FileNotFoundError:) "
                   "plutot qu'un except Exception nu...",
                   "Utiliser `except FileNotFoundError: pass` plutot qu'un "
                   "`except Exception` nu.",
                   "`FileNotFoundError: [Errno 2] ...` est la forme complete."):
        hit = ([p.pattern for p in TOOL_FAILURE_PATTERNS if p.search(benign)]
               + [p.pattern for p in MACHINE_PATH_PATTERNS if p.search(benign)])
        if hit:
            failures.append("benign text matched " + str(hit) + ": "
                            + repr(benign))

    # #24051 : dans le meme flux, la citation est sautee et la levee qui la
    # suit continue de tirer -- une exemption qui ne prouve que son silence est
    # indiscernable d'un trou. La levee porte volontairement un message sans
    # motif voisin, sinon ce serait le voisin qui tirerait a sa place.
    _cite_then_raise = scan({"cells": [{"cell_type": "code", "outputs": [
        {"output_type": "error", "traceback": [
            "Conseil: (except FileNotFoundError:) plutot qu'un except nu",
            "FileNotFoundError: impossible de lire x.csv"]}]}]})
    if len(_cite_then_raise["TOOL_FAILURE"]) != 1:
        failures.append("citation swallowed the real raise (#24051): "
                        + repr(_cite_then_raise))

    # URL controls (#18567): a cited web page under /home/<user>/ is silent,
    # while a local-server URL, a file:// URL and a bare path sitting next to
    # a web URL still fire.
    web_cite = ("4. RAG vs Fine-tuning: "
                "https://www.ccs.neu.edu/home/alina/classes/Fall2024/Lecture11.pdf")
    if any(p.search(_path_probe(web_cite)) for p in MACHINE_PATH_PATTERNS):
        failures.append("web URL read as a machine path: " + repr(web_cite))
    for leak in ("http://localhost:8888/files/home/agent/CoursIA/x.ipynb",
                 "file:///home/agent/CoursIA/x.ipynb",
                 "voir https://example.org/a puis /home/agent/CoursIA/y.py"):
        if not any(p.search(_path_probe(leak)) for p in MACHINE_PATH_PATTERNS):
            failures.append("machine path hidden by the URL filter: "
                            + repr(leak))

    # #20120: program text vs runtime path, on the real calibration lines.
    # The Aspire line prints a literal of the program it shows: exempted, and
    # counted as PROGRAM_LITERAL. The Orleans line is a runtime emission and
    # keeps firing -- both directions are asserted, because an exemption that
    # only proves it silences is indistinguishable from a hole. The two named
    # bounds of the retained form (decision ai-01 c.6262311553) are pinned in
    # their own direction: a runtime line QUOTING the path opens a literal and
    # is exempted (known false negative), a bare path in a code comment opens
    # nothing and stays flagged (known false positive). If one of these four
    # verdicts moves, the self-test reddens.
    def _pathonly(text):
        return scan({"cells": [{"cell_type": "code", "outputs": [
            {"output_type": "stream", "text": text}]}]})

    _aspire_line = (
        '.WithBindMount(Path.Combine(Environment.GetFolderPath('
        'Environment.SpecialFolder.UserProfile), ".cache/huggingface"), '
        '"/home/appuser/.cache/huggingface")')
    _aspire = _pathonly(_aspire_line)
    if _aspire["MACHINE_PATH"] or len(_aspire["PROGRAM_LITERAL"]) != 1:
        failures.append("Aspire program-text literal not exempted: "
                        + repr(_aspire))
    _orleans = _pathonly("Content root path: /home/user/wt-aspire/"
                         "MyIA.AI.Notebooks/GenAI/Integrations-DotNet/"
                         "Orleans/OrleansAspireLab")
    if len(_orleans["MACHINE_PATH"]) != 1 or _orleans["PROGRAM_LITERAL"]:
        failures.append("Orleans runtime path lost its MACHINE_PATH "
                        "(control): " + repr(_orleans))
    _quoted = _pathonly('Serving from "/home/user/wt-aspire/x"')
    if _quoted["MACHINE_PATH"] or len(_quoted["PROGRAM_LITERAL"]) != 1:
        failures.append("quoted runtime line no longer exempted -- known "
                        "false-negative bound moved: " + repr(_quoted))
    _comment = _pathonly("// /home/user/wt-aspire/x")
    if len(_comment["MACHINE_PATH"]) != 1 or _comment["PROGRAM_LITERAL"]:
        failures.append("bare comment path no longer flagged -- known "
                        "false-positive bound moved: " + repr(_comment))
    # Cinquieme ligne : la borne materialisee sur l'historique. Le fondateur
    # #11685 est fait de traces runtime qui CITENT le chemin (`working
    # directory 'D:\...'`) -- des guillemets a gauche, donc exemptees sous la
    # forme retenue. Le replay du fondateur (bas de ce self-test) les compte
    # en PROGRAM_LITERAL ; ici le verdict unitaire est epingle pour que le
    # jour ou l'on voudra les ramener dans la classe bloquante, ce soit le
    # predicat qui change, jamais ce test qui se taise.
    _founder = _pathonly(
        "Exception message: an error occurred trying to start process 'dot' "
        "with working directory 'D:" + BS + "dev" + BS + "CoursIA'")
    if _founder["MACHINE_PATH"] or len(_founder["PROGRAM_LITERAL"]) != 1:
        failures.append("quoted founding witness moved -- known "
                        "false-negative bound moved: " + repr(_founder))

    # #21444 : sur une ligne de trace ou d'exception, OPEN_LITERAL n'exempte
    # plus -- chacune des quatre formes epinglees dans le sens bloquant, la
    # borne .NET conservée reste exempte (pinned ci-dessus).
    for _trace_line in (
            '  File "/home/user/wt-aspire/run.py", line 3, in <module>',
            "FileNotFoundError: [Errno 2] No such file or directory: "
            "'/home/user/wt-aspire/data.csv'",
            "RuntimeError: cannot read '/home/user/wt-aspire/x'",
            "UserWarning: config not found at '/home/user/wt-aspire/x'"):
        _t = _pathonly(_trace_line)
        if len(_t["MACHINE_PATH"]) != 1 or _t["PROGRAM_LITERAL"]:
            failures.append("trace/exception line exempted (#21444): "
                            + repr(_trace_line))


    # Benign banner: matched by "not available", neutralised by
    # BENIGN_BANNERS -- and it must NOT mask a real failure in the same
    # stream. Both directions asserted: an exception that only proves it
    # silences is indistinguishable from a hole.
    _banner = ("[transformers] The fast path is not available because one of "
               "the required library is not installed. Falling back to torch "
               "implementation. To install follow https://github.com/fla-org/"
               "flash-linear-attention#installation")

    def _one(text):
        return scan({"cells": [{"cell_type": "code", "outputs": [
            {"output_type": "stream", "text": text}]}]})["TOOL_FAILURE"]

    # #24490 : le bandeau de repli LTX-2 doit etre classe TOOL_FAILURE (dur).
    # Sans ce cas, un motif ajoute sans temoin fait mentir le jeu de motifs.
    _ltx_banner_out = ("GENERATION NON EXECUTEE - stack ComfyUI indisponible "
                       "(URLError : <urlopen error [Errno 11001]>)\n")
    _ltx_banner = scan({"cells": [{"cell_type": "code",
                                    "source": "print(f\"GENERATION NON EXECUTEE - "
                                              "stack ComfyUI indisponible ({e})\")\n",
                                    "outputs": [{"output_type": "stream",
                                                 "name": "stdout",
                                                 "text": _ltx_banner_out}]}],
                         "metadata": {}, "nbformat": 4, "nbformat_minor": 5})
    if not _ltx_banner.get("TOOL_FAILURE"):
        failures.append("bandeau de repli LTX-2 non classe TOOL_FAILURE : "
                        + repr(_ltx_banner))
    # La forme francaise, elle, ne declenche pas : c'est un marqueur machine
    # en majuscules, pas une formule de prose.
    _ltx_prose = scan({"cells": [{"cell_type": "code",
                                  "source": "print('ok')\n",
                                  "outputs": [{"output_type": "stream",
                                               "name": "stdout",
                                               "text": "La generation n'a pas ete "
                                                       "executee sur ce poste.\n"}]}],
                        "metadata": {}, "nbformat": 4, "nbformat_minor": 5})
    if _ltx_prose.get("TOOL_FAILURE"):
        failures.append("prose francaise classee TOOL_FAILURE : "
                        + repr(_ltx_prose))

    if _one(_banner):
        failures.append("benign transformers fast-path banner still fires")
    if not _one(_banner + "\nbash: dot: command not found"):
        failures.append("benign banner masked a real failure in the same "
                        "stream")

    # Sandbox interception banner: same two-direction control. The banner
    # must be neutralised when alone, but must NOT hide a genuine missing
    # module elsewhere in the same stream.
    _sandbox = ("(4) import os  : (0/2)  echec de chargement intercepte : "
                "ImportError: module non autorise dans le bac a sable : os")
    if _one(_sandbox):
        failures.append("benign sandbox interception banner still fires")
    if not _one(_sandbox + "\nModuleNotFoundError: No module named 'simanneal'"):
        failures.append("sandbox banner masked a real failure in the same "
                        "stream")

    # Forme ImportError (#20701). Chaque levee REELLE que le mot nu attrapait
    # doit rester un TOOL_FAILURE : la derniere ligne d'une trace, sa variante
    # coloree IPython, une derniere ligne sans message, et un gestionnaire qui
    # imprime la classe en milieu de ligne avec son message. La citation de la
    # ligne de tableau dans une reponse reste silencieuse, et ne doit pas
    # masquer une levee partageant le meme flux.
    for raised in ("Traceback (most recent call last):\n"
                   "ImportError: cannot import name 'X' from 'y'",
                   "\x1b[0;31mImportError\x1b[0m: cannot import name 'X'",
                   "Traceback (most recent call last):\nImportError",
                   "Erreur: ImportError: cannot import name 'X'"):
        if len(_one(raised)) != 1:
            failures.append("ImportError levee non classee TOOL_FAILURE : "
                            + repr(raised))
    _cite = ("| `ImportError` si la CLI est lancee depuis un autre dossier |")
    if _one(_cite):
        failures.append("citation ImportError d'un tableau de reponse "
                        "declenchee (#20701)")
    if len(_one(_cite + "\nImportError: cannot import name 'X'")) != 1:
        failures.append("la citation ImportError masque une ImportError levee "
                        "dans le meme flux (#20701)")
    # Le balayage ventile un constat en DEGRADED_HINT sur son texte extrait.
    # Une levee dont le message porte un motif mou doit garder son extrait hors
    # de cette classe, sinon le balayage classerait une vraie ImportError en
    # simple indice.
    _soft = _one("ImportError: not available on this platform")
    if not _soft or _is_degraded_hint(_soft[0][1]):
        failures.append("ImportError levee a message en motif mou ventilee en "
                        "DEGRADED_HINT (#20701) : " + repr(_soft))

    # Declared fallback (#18916): a demo-mode stub whose banner is printed BY
    # THE CELL'S OWN SOURCE is a DECLARED_FALLBACK, not a TOOL_FAILURE. Two
    # anchors (literal substring, [SKIP] marker on both sides), and the
    # negative direction for each: without the declaration the soft motif
    # still fires, and a real failure next to a declared banner still fires
    # -- an exemption that only proves it silences is indistinguishable
    # from a hole.
    _stub_src = "print('[SKIP] LeanDojo non disponible')"
    _stub_interp = ("try:\n    import lean_dojo\n"
                    "except Exception as e:\n"
                    "    print(f'[SKIP] LeanRunner indisponible: {e}')")

    def _scan1(source, out_text):
        return scan({"cells": [{"cell_type": "code", "source": source,
                                "outputs": [{"output_type": "stream",
                                             "text": out_text}]}]})

    _lit = _scan1(_stub_src, "[SKIP] LeanDojo non disponible")
    if _lit["TOOL_FAILURE"] or len(_lit["DECLARED_FALLBACK"]) != 1:
        failures.append("literal-source demo stub not exempted: "
                        + repr(_lit))
    _int = _scan1(_stub_interp,
                  "[SKIP] LeanRunner indisponible: LeanDojo not available. "
                  "Install with: pip install lean-dojo")
    if _int["TOOL_FAILURE"] or len(_int["DECLARED_FALLBACK"]) != 1:
        failures.append("interpolated [SKIP] demo stub not exempted: "
                        + repr(_int))
    _undeclared = _scan1("print(result)", "Graphviz non disponible")
    if len(_undeclared["TOOL_FAILURE"]) != 1 or _undeclared["DECLARED_FALLBACK"]:
        failures.append("undeclared soft motif exempted (hole): "
                        + repr(_undeclared))
    _mixed = _scan1(_stub_src,
                    "[SKIP] LeanDojo non disponible\n"
                    "bash: dot: command not found")
    if not _mixed["TOOL_FAILURE"]:
        failures.append("declared stub masked a real failure in the same "
                        "stream: " + repr(_mixed))

    # Base-conditioned exemption (#19038 review, ai-01). The two anchors above
    # cannot tell a declared demo stub from a degradation SUFFERED at
    # re-execution: every try/except cell carries its banner as a literal in
    # its own source. A banner that REPLACES a real output is a capability
    # loss and must stay a TOOL_FAILURE.
    _graphviz_src = ("try:\n"
                     "    import graphviz\n"
                     "    g = graphviz.Digraph(); g.edge('a', 'b'); display(g)\n"
                     "except ImportError:\n"
                     "    print('Graphviz non disponible : rendu du graphe "
                     "saute')")
    _banner = [{"output_type": "stream",
                "text": "Graphviz non disponible : rendu du graphe saute"}]
    _render = [{"output_type": "display_data",
                "data": {"image/svg+xml": "<svg/>",
                         "text/plain": "<graphviz.Digraph object>"}}]

    def _cid(cid, source, outputs):
        return {"cell_type": "code", "id": cid, "source": source,
                "outputs": outputs}

    _base_render = {"cells": [_cid("c-gv", _graphviz_src, _render)]}
    _head_banner = {"cells": [_cid("c-gv", _graphviz_src, _banner)]}

    _replaced = scan(_head_banner, base_nb=_base_render)
    if len(_replaced["TOOL_FAILURE"]) != 1 or _replaced["DECLARED_FALLBACK"]:
        failures.append("a banner replacing a real base render was exempted "
                        "(hole): " + repr(_replaced))
    # Direction that must KEEP the exemption: already in fallback at base.
    _already = scan(_head_banner,
                    base_nb={"cells": [_cid("c-gv", _graphviz_src, _banner)]})
    if _already["TOOL_FAILURE"] or len(_already["DECLARED_FALLBACK"]) != 1:
        failures.append("a cell already in fallback at base lost its "
                        "exemption: " + repr(_already))
    # #19697: same direction, but the base fallback run carries pre-failure
    # echo lines ("Inpainting: '...'", "Soumission du workflow...") that make
    # it substantial. The echoes are the normal output of the degraded path,
    # not a replaced render -- the exemption must hold. Measured on
    # 01-5b-Qwen-Image-Edit-2509 cell-10: byte-identical banner at base and
    # head, ratchet FAIL 0 -> 1 on a nav-line-only diff.
    _echo_src = ("try:\n"
                 "    print(\"Inpainting: 'un ordinateur portable'\")\n"
                 "    print('Soumission du workflow...')\n"
                 "    api.post(workflow)\n"
                 "except Exception:\n"
                 "    print('API non disponible: Exception')\n"
                 "    print('Workflow defini - necessite API ComfyUI active')")
    _echo_banner = [{"output_type": "stream",
                     "text": "Inpainting: 'un ordinateur portable'\n"
                             "Soumission du workflow...\n"
                             "API non disponible: Exception\n"
                             "Workflow defini - necessite API ComfyUI active"}]
    _echoed = scan({"cells": [_cid("c-echo", _echo_src, _echo_banner)]},
                   base_nb={"cells": [_cid("c-echo", _echo_src, _echo_banner)]})
    if _echoed["TOOL_FAILURE"] or len(_echoed["DECLARED_FALLBACK"]) != 1:
        failures.append("a fallback-with-echoes base lost its exemption "
                        "(#19697): " + repr(_echoed))
    # ... and a cell that is NEW at head (no base carrier).
    _new = scan({"cells": [_cid("c-new", _graphviz_src, _banner)]},
                base_nb=_base_render)
    if _new["TOOL_FAILURE"] or len(_new["DECLARED_FALLBACK"]) != 1:
        failures.append("a cell new at head lost its exemption: "
                        + repr(_new))
    # A base render stored only as a mime (no text/plain repr) still counts.
    _mime = scan(_head_banner, base_nb={"cells": [
        _cid("c-gv", _graphviz_src,
             [{"output_type": "display_data",
               "data": {"image/svg+xml": "<svg/>"}}])]})
    if len(_mime["TOOL_FAILURE"]) != 1:
        failures.append("a base render without a text/plain repr was not "
                        "seen: " + repr(_mime))

    # Capability axis (#14603): witnesses first, then the couple controls.
    # A witness line the patterns do not match is a hole by construction.
    for witness_line in ("VRAM utilisee : 0.64 GB",
                         "GPU : NVIDIA GeForce RTX 3090 (24.0 GB VRAM)"):
        if not any(p.search(witness_line)
                   for p in CAPABILITY_WITNESS_PATTERNS):
            failures.append("capability witness line unmatched: "
                            + repr(witness_line))
    for probe, expected in (("Mode : batch, Device : cuda", {"cuda"}),
                            ("Device = cpu", {"cpu"}),
                            ("torch.device('cuda:0')", set())):
        got = _capability_values(probe)
        if got != expected:
            failures.append("capability values " + repr(got) + " != "
                            + repr(expected) + " on " + repr(probe))

    def _nb_cell(source, out_text):
        return {"cells": [{"cell_type": "code", "source": source,
                           "outputs": [{"output_type": "stream",
                                        "text": out_text}]}]}

    _gpu_src = "print(info)\nprint(f'VRAM utilisee : {v:.2f} GB')"
    _couple = capability_downgrades(
        _nb_cell(_gpu_src, "Device : cuda\nVRAM utilisee : 0.64 GB"),
        _nb_cell(_gpu_src, "Device : cpu"))
    if len(_couple) != 1 or _couple[0]["base"] != "cuda":
        failures.append("couple (value regressed + witness gone + same "
                        "source) not flagged: " + repr(_couple))
    # Legit re-exec: same tier, values wiggle -- the everyday case.
    if capability_downgrades(
            _nb_cell(_gpu_src, "Device : cuda\nVRAM utilisee : 0.64 GB"),
            _nb_cell(_gpu_src, "Device : cuda\nVRAM utilisee : 0.63 GB")):
        failures.append("legit GPU re-exec flagged as capability downgrade")
    # Source changed: the move is a CODE change, reviewed as code.
    if capability_downgrades(
            _nb_cell(_gpu_src, "Device : cuda\nVRAM utilisee : 0.64 GB"),
            _nb_cell(_gpu_src + "\nprint('cpu fallback')",
                     "Device : cpu")):
        failures.append("changed-source downgrade flagged (must be reviewed "
                        "as code, not by this axis)")
    # Value alone: witness line still printed -- not the couple.
    if capability_downgrades(
            _nb_cell(_gpu_src, "Device : cuda\nVRAM utilisee : 0.64 GB"),
            _nb_cell(_gpu_src, "Device : cpu\nVRAM utilisee : 0.00 GB")):
        failures.append("value-only regression flagged (couple incomplete)")
    # Witness alone: value did not regress -- not the couple.
    if capability_downgrades(
            _nb_cell(_gpu_src, "Device : cuda\nVRAM utilisee : 0.64 GB"),
            _nb_cell(_gpu_src, "Device : cuda")):
        failures.append("witness-only disappearance flagged (couple "
                        "incomplete)")
    # Upgrade (restoration direction of #14262): must stay silent.
    if capability_downgrades(
            _nb_cell(_gpu_src, "Device : cpu"),
            _nb_cell(_gpu_src,
                     "Device : cuda\nVRAM utilisee : 0.64 GB")):
        failures.append("capability UPGRADE flagged (restoration must pass)")

    # Replay the founding commit against its parent.
    # #20120: sous la forme OPEN_LITERAL, les 12 witnesses fondateurs tombent
    # dans la borne faux-negatif materialisee -- ce sont des traces runtime
    # qui CITENT le chemin (`working directory 'D:\...'`,
    # `DOT file is saved to "D:\..."` : guillemet a gauche), donc exemptees
    # de la classe bloquante et comptees en PROGRAM_LITERAL. Le plancher
    # porte sur la CAPTURE (les deux classes ensemble) : les 12 restent
    # vues, aucune ne disparait en silence. Le basculement lui-meme est
    # epingle dans les lignes fixes ci-dessus ; s'il doit un jour etre
    # annule, c'est le predicat qui change, jamais ce plancher.
    if git("cat-file", "-e", SELF_TEST_COMMIT, cwd=cwd) is None:
        print("SKIP replay: " + SELF_TEST_COMMIT[:12] + " not in this clone")
    else:
        parent = SELF_TEST_COMMIT + "^"
        paths = changed_notebooks(parent, SELF_TEST_COMMIT, cwd=cwd)
        rows = compare(parent, SELF_TEST_COMMIT, paths, cwd=cwd)
        tool = sum(r["classes"]["TOOL_FAILURE"]["delta"] for r in rows)
        n_path = sum(r["classes"]["MACHINE_PATH"]["delta"] for r in rows)
        n_lit = 0
        for p in paths:
            head_nb = read_notebook_at(SELF_TEST_COMMIT, p, cwd=cwd)
            base_nb = read_notebook_at(parent, p, cwd=cwd)
            n_lit += (len(scan(head_nb)["PROGRAM_LITERAL"])
                      - len(scan(base_nb)["PROGRAM_LITERAL"]))
        print("replay " + SELF_TEST_COMMIT[:12] + ": " + str(len(paths))
              + " notebooks, TOOL_FAILURE +" + str(tool)
              + ", MACHINE_PATH +" + str(n_path)
              + ", PROGRAM_LITERAL +" + str(n_lit))
        if tool < SELF_TEST_MIN_TOOL:
            failures.append("replay TOOL_FAILURE +" + str(tool) + " < "
                            + str(SELF_TEST_MIN_TOOL) + " expected")
        if n_path + n_lit < SELF_TEST_MIN_PATH:
            failures.append("replay path capture +" + str(n_path + n_lit)
                            + " < " + str(SELF_TEST_MIN_PATH) + " expected")

    # #14513 replay: the metadata-only leak of #14272 / #13891, the defect
    # this extension exists to close. c4b99a3ec4 is the PT_11c head whose
    # metadata.path still carried the machine path (one document-level
    # MACHINE_PATH hit); 109cf4eb2 removed it (zero). The original output-only
    # scan reported 0 regressed on BOTH -- it cannot see metadata -- so a
    # predicate that fires on the base and stays silent on the head is the
    # proof of the fix, not a synthetic witness. Both commits are branch-side
    # history of a squash-merged PR and are absent from a fresh clone
    # (fetch-depth 0), so guard with cat-file exactly like the founding replay.
    c4b99a3ec4 = "c4b99a3ec49cda31057630ffb67802c026e75cbf"
    c109cf4eb = "109cf4eb219a7b5d0f566aaa47fda9540bba9926"
    if (git("cat-file", "-e", c4b99a3ec4, cwd=cwd) is None
            or git("cat-file", "-e", c109cf4eb, cwd=cwd) is None):
        print("SKIP #14513 replay: c4b99a3ec4/c109cf4eb not in this clone")
    else:
        # Nom HISTORIQUE : le replay lit le carnet dans les commits c4b99a3ec4
        # et 109cf4eb2, anterieurs au renommage de #25845 -- le chemin d'aujourd'hui
        # n'existerait pas dans ces arbres-la.
        nb_path = ("MyIA.AI.Notebooks/GenAI/PostTraining/"
                   "PT_11c_grpo_qwen17_rlvr.ipynb")
        base_nb = read_notebook_at(c4b99a3ec4, nb_path, cwd=cwd)
        head_nb = read_notebook_at(c109cf4eb, nb_path, cwd=cwd)
        b_meta = [loc for loc, _ in scan(base_nb)["MACHINE_PATH"]
                  if isinstance(loc, str)]
        h_meta = [loc for loc, _ in scan(head_nb)["MACHINE_PATH"]
                  if isinstance(loc, str)]
        print("replay #14513: metadata-path hits "
              + str(len(b_meta)) + " -> " + str(len(h_meta)))
        if "doc:path" not in b_meta:
            failures.append("#14513 replay: metadata.path not seen in base ("
                            + repr(b_meta) + ")")
        if h_meta:
            failures.append("#14513 replay: metadata machine path still in "
                            "head (" + repr(h_meta) + ")")

    # Second replay (#14603): the GPU -> CPU re-exec of #14262, pinned as a
    # fixture (see DOWNGRADE_REPLAY_FIXTURE). The two gating classes read
    # 0 regressed on this exact pair while the diff carried cuda -> cpu +
    # VRAM-line disappearance on unchanged-source cells -- the hole this
    # axis exists to close. Refuses to pass if the replay comes back
    # empty, same contract as the founding replay above -- and unlike a
    # git-object replay it cannot silently skip in a fresh clone.
    fixture_path = (Path(__file__).resolve().parent / "tests" / "fixtures"
                    / DOWNGRADE_REPLAY_FIXTURE)
    try:
        blob = json.loads(fixture_path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        blob = None
        failures.append("downgrade replay fixture unreadable ("
                        + str(fixture_path) + "): " + str(exc))
    if blob is not None:
        n_down = len(capability_downgrades({"cells": blob["base_cells"]},
                                           {"cells": blob["head_cells"]}))
        print("replay fixture " + DOWNGRADE_REPLAY_FIXTURE + ": "
              + str(len(blob["base_cells"])) + " cells, "
              + "CAPABILITY_DOWNGRADE " + str(n_down))
        if n_down < SELF_TEST_MIN_DOWNGRADE:
            failures.append("downgrade replay CAPABILITY_DOWNGRADE "
                            + str(n_down) + " < "
                            + str(SELF_TEST_MIN_DOWNGRADE) + " expected")

    # Replay #21816 : l'echec de workflow ComfyUI. Le blob d'avant #21815
    # (0dbdd963ec, parent du merge de restauration) portait deux tours de
    # repli sur stderr et AUCUNE illustration ; 1179cadc63 restaure les deux
    # images et ses sorties ne portent plus un seul des trois motifs. Le
    # controle est bidirectionnel et sur les vrais blobs -- un motif qui
    # n'attrape pas le cas fondateur n'est pas livre, et un motif qui
    # continue de le voir apres restauration serait un faux positif. Les deux
    # commits sont sur main : le replay ne s'auto-saute que sur un clone
    # partiel, et le dit comme les autres.
    c_21816_deg = "0dbdd963ecbe9194832456abaf3fa54faa57ab21"
    c_21816_fix = "1179cadc6354804e4ae1d3eca73c1947c7c6c84e"
    nb_21816 = ("MyIA.AI.Notebooks/GenAI/CaseStudies/Barbie-Schreck/"
                "barbie-schreck.ipynb")
    if (git("cat-file", "-e", c_21816_deg, cwd=cwd) is None
            or git("cat-file", "-e", c_21816_fix, cwd=cwd) is None):
        print("SKIP #21816 replay: 0dbdd963ec/1179cadc63 not in this clone")
    else:
        deg = scan(read_notebook_at(c_21816_deg, nb_21816, cwd=cwd))
        fix = scan(read_notebook_at(c_21816_fix, nb_21816, cwd=cwd))
        n_deg = len(deg["TOOL_FAILURE"])
        n_fix = len(fix["TOOL_FAILURE"])
        print("replay #21816: ComfyUI TOOL_FAILURE " + str(n_deg) + " -> "
              + str(n_fix))
        if n_deg < SELF_TEST_MIN_COMFY_HITS:
            failures.append("#21816 replay: ComfyUI fallback not seen in the "
                            "degraded blob (" + str(n_deg) + " < "
                            + str(SELF_TEST_MIN_COMFY_HITS) + " measured; "
                            + repr(deg["TOOL_FAILURE"]) + ")")
        if n_fix:
            failures.append("#21816 replay: ComfyUI failure still reported "
                            "after the restoration (" + repr(fix["TOOL_FAILURE"])
                            + ")")
        # La direction qui compte vraiment : le PR qui a FAIT ENTRER le repli
        # (133ffac507) a ete merge vert. Rejoue avec les motifs d'aujourd'hui,
        # son delta doit etre positif -- c'est le trou que #21816 ferme, et
        # un replay qui ne vaudrait que pour la restauration ne prouverait
        # rien de ce trou.
        #
        # Le PARENT est garde comme les deux blobs, et la ligne `added` est
        # refusee. Sans ces deux bornes l'assertion est satisfiable a vide :
        # `compare()` ne rend pas d'erreur quand la base est illisible, il lit
        # base_nb = None, marque la ligne `added`, scanne une base VIDE et
        # calcule delta = 4 -- vert exactement comme sur un clone complet. Un
        # clone superficiel dont la frontiere tombe sur ce commit produirait
        # donc le vert que ce controle existe pour empecher (meme famille que
        # #22277, « chercher OMIT_SHA partout est satisfiable a vide »).
        c_21816_intro = "133ffac5071e255c7d594e601ba6b71a54104c3f"
        if (git("cat-file", "-e", c_21816_intro, cwd=cwd) is None
                or git("cat-file", "-e", c_21816_intro + "^", cwd=cwd) is None):
            print("SKIP #21816 intro replay: 133ffac507 (or its parent) not "
                  "in this clone")
        else:
            rows = compare(c_21816_intro + "^", c_21816_intro, [nb_21816],
                           cwd=cwd)
            delta = rows[0]["classes"]["TOOL_FAILURE"]["delta"]
            print("replay #21816 intro: delta TOOL_FAILURE " + str(delta)
                  + " (attendu > 0)")
            if rows[0].get("added"):
                failures.append("#21816 intro replay: the base carnet is "
                                "unreadable (row marked added) -- delta "
                                + str(delta) + " compares an empty base")
            elif delta <= 0:
                failures.append("#21816 intro replay: the entering commit is "
                                "still green (delta " + str(delta) + ")")

    for f in failures:
        print("SELF-TEST FAIL: " + f)
    if failures:
        return 1
    print("SELF-TEST OK: witnesses matched, benign text silent, replays fire")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(
        description="Ratchet: no NEW tool-failure text or machine path in "
                    "committed notebook outputs.")
    ap.add_argument("base", nargs="?",
                    help="Base git ref (CI: origin/<base branch>)")
    ap.add_argument("--all", action="store_true",
                    help="Advisory sweep of every tracked notebook (no gate)")
    ap.add_argument("--self-test", action="store_true",
                    help="Positive + negative control, then replay #11685")
    ap.add_argument("--json", action="store_true", dest="as_json")
    args = ap.parse_args(argv)

    if args.self_test:
        return self_test()

    if args.all:
        # Name what was measured. --all reads the WORKING TREE, so its answer
        # is only as current as the checkout -- and a stale tree returns a
        # smaller, cleaner, wrong sweep without raising anything. Measured
        # while building this file: a sweep run one commit behind origin/main
        # reported the two founding notebooks as clean, because the commit
        # that broke them was not in the tree yet.
        head = (git("rev-parse", "HEAD") or "?").strip()[:12]
        behind = (git("rev-list", "--count", "HEAD..origin/main")
                  or "?").strip()
        dirty = "dirty" if (git("status", "--porcelain", "--", "*.ipynb")
                            or "").strip() else "clean"
        provenance = ("tree HEAD " + head + " | " + behind
                      + " commit(s) behind origin/main | notebooks " + dirty)
        rows = []
        for path in all_notebooks():
            found = scan(read_notebook_at(None, path))
            if (found["TOOL_FAILURE"] or found["MACHINE_PATH"]
                    or found["DECLARED_FALLBACK"]
                    or found["PROGRAM_LITERAL"]
                    or found["PRIVATE_ADDRESS"]):
                # Ventilation (#11692): soft-motif hits leave the
                # TOOL_FAILURE count and are reported as DEGRADED_HINT --
                # never summed back. #18916: the soft hits whose banner is
                # printed by the cell's own source (demo stubs) ventilate
                # further into DECLARED_FALLBACK.
                tool = [(c, t) for c, t in found["TOOL_FAILURE"]
                        if not _is_degraded_hint(t)]
                hint = [(c, t) for c, t in found["TOOL_FAILURE"]
                        if _is_degraded_hint(t)]
                rows.append({
                    "notebook": path,
                    "TOOL_FAILURE": [{"cell": c, "match": t}
                                     for c, t in tool],
                    "DEGRADED_HINT": [{"cell": c, "match": t}
                                      for c, t in hint],
                    "DECLARED_FALLBACK": [{"cell": c, "match": t}
                                          for c, t in
                                          found["DECLARED_FALLBACK"]],
                    "PROGRAM_LITERAL": [{"cell": c, "match": t}
                                        for c, t in found["PROGRAM_LITERAL"]],
                    "MACHINE_PATH": [{"cell": c, "match": t}
                                     for c, t in found["MACHINE_PATH"]],
                    "PRIVATE_ADDRESS": [{"cell": c, "match": t}
                                        for c, t in found["PRIVATE_ADDRESS"]]})
        total_tool = sum(len(r["TOOL_FAILURE"]) for r in rows)
        total_hint = sum(len(r["DEGRADED_HINT"]) for r in rows)
        total_declared = sum(len(r["DECLARED_FALLBACK"]) for r in rows)
        total_path = sum(len(r["MACHINE_PATH"]) for r in rows)
        total_literal = sum(len(r["PROGRAM_LITERAL"]) for r in rows)
        total_private = sum(len(r["PRIVATE_ADDRESS"]) for r in rows)
        if args.as_json:
            print(json.dumps({"mode": "sweep", "provenance": provenance,
                              "head": head, "behind_origin_main": behind,
                              "worktree": dirty, "notebooks": len(rows),
                              "hits": {"TOOL_FAILURE": total_tool,
                                       "DEGRADED_HINT": total_hint,
                                       "DECLARED_FALLBACK": total_declared,
                                       "MACHINE_PATH": total_path,
                                       "PROGRAM_LITERAL": total_literal,
                                       "PRIVATE_ADDRESS": total_private},
                              "rows": rows}, indent=2, ensure_ascii=False))
        else:
            print("ADVISORY sweep [" + provenance + "]")
            print(str(len(rows)) + " notebooks carry failure text, degraded "
                  "hints or machine paths in committed outputs")
            # #11692: the sweep names what it measures. TOOL_FAILURE is the
            # substantial backlog; DEGRADED_HINT (deliberate "non disponible"
            # banners) is reported for visibility and NEVER added to it.
            # #18916: DECLARED_FALLBACK is the subset whose banner the cell
            # source itself prints (demo stubs) -- documented, not owed.
            # #20120: PROGRAM_LITERAL is the exempted subset of path shapes
            # (program text the cell prints), named so it is never silent.
            print("TOOL_FAILURE " + str(total_tool)
                  + " | DEGRADED_HINT " + str(total_hint)
                  + " (reported, not summed) | DECLARED_FALLBACK "
                  + str(total_declared) + " | MACHINE_PATH "
                  + str(total_path) + " | PROGRAM_LITERAL "
                  + str(total_literal) + " (exempted, not summed)"
                  + " | PRIVATE_ADDRESS " + str(total_private))
            for r in rows:
                print("  " + r["notebook"]
                      + "  tool=" + str(len(r["TOOL_FAILURE"]))
                      + " hint=" + str(len(r["DEGRADED_HINT"]))
                      + " declared=" + str(len(r["DECLARED_FALLBACK"]))
                      + " path=" + str(len(r["MACHINE_PATH"]))
                      + " literal=" + str(len(r["PROGRAM_LITERAL"]))
                      + " private=" + str(len(r["PRIVATE_ADDRESS"])))
        return 0

    if not args.base:
        ap.error("base ref required (or --all / --self-test)")

    base = resolve_base(args.base)
    paths = changed_notebooks(base)
    rows = compare(base, None, paths, renames=renamed_notebooks(base))
    bad = [r for r in rows if r["regressed"]]

    if args.as_json:
        print(json.dumps({"base_ref": args.base, "merge_base": base,
                          "changed": len(paths), "regressions": len(bad),
                          "rows": rows}, indent=2, ensure_ascii=False))
    else:
        print("base " + str(args.base) + " -> merge-base " + base[:12]
              + " | " + str(len(paths)) + " changed notebooks | "
              + str(len(bad)) + " regressed")
        for r in rows:
            if r.get("added") and any(e["head"] for e in r["classes"].values()):
                print("  ADVISORY (added by this branch, no baseline) "
                      + r["notebook"])
        for r in bad:
            print("\nFAIL " + r["notebook"])
            for cls, e in r["classes"].items():
                if e["delta"] > 0:
                    print("  " + cls + ": " + str(e["base"]) + " -> "
                          + str(e["head"]) + " (+" + str(e["delta"]) + ")")
                    for s in e.get("samples", []):
                        print("     " + _sample_location(s["cell"]) + " "
                              + s["match"])
        if bad:
            print("\nCause is on the executing machine, not in the notebook: "
                  "install the missing tool and RE-EXECUTE. Never hand-edit a "
                  "committed output (Stop & Repair, secrets-hygiene rule 6).")
        downgrades = [(r["notebook"], r["capability_downgrades"])
                      for r in rows if r.get("capability_downgrades")]
        if downgrades:
            n_cells = sum(len(d) for _, d in downgrades)
            print("\nADVISORY CAPABILITY_DOWNGRADE (" + str(n_cells)
                  + " cell(s)) -- byte-identical source, executed with less "
                  "capability, witness line gone. Not gating (#14603):")
            for path, ds in downgrades:
                for d in ds:
                    print("  " + path + " cell[" + str(d["cell"]) + "] "
                          + d["base"] + " -> " + d["head"])
            print("  Lift: a deliberate, documented CPU run (RECOVERABLE-"
                  "MACHINE verdict in the PR body) passes -- state it there "
                  "and the reviewer acknowledges this line. Otherwise "
                  "re-execute on the capable machine; never hand-edit the "
                  "output (Stop & Repair).")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
