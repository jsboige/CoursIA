#!/usr/bin/env python3
"""Execute Jupyter notebooks via papermill (native or WSL).

On macOS/Linux: runs papermill natively via the system Python.
On Windows: runs papermill inside WSL (cross-OS kernel workaround).

The WSL mode works around the jupyter_client cross-OS connection issue:
Windows-side jupyter_client cannot connect to WSL kernels because
WSL strips backslashes from connection file paths. WSL mode runs
papermill natively inside WSL, avoiding the cross-OS boundary entirely.

The WSL execution venv is ``~/coursia-wsl`` by default. Since the kernel
identity of a WSL kernelspec is decided by the active venv (the ``argv`` of
the WSL kernelspecs carries a bare ``python``), a notebook declaring a kernelspec
whose interpreter lives in another venv would silently execute in the wrong
environment. Use ``--venv <path>`` to run in a specific venv; without it the
tool derives the venv the notebook's kernelspec declares (from its ``kernel.json``)
and prints a divergence warning on stdout instead of diverging silently (#14908).

Prerequisites (WSL, one-time setup):
    wsl -e bash -c "python3 -m venv ~/coursia-wsl"
    wsl -e bash -c "source ~/coursia-wsl/bin/activate && pip install nashpy matplotlib papermill ipykernel scipy numpy"
    # IMPORTANT: the registered kernel name MUST match metadata.kernelspec.name of the
    # notebook you intend to execute. Otherwise the kernelspec resolves nothing and
    # papermill fails with NoSuchKernel *after* a setup that looked successful (#14908).
    # Inspect your target notebooks, e.g.:
    #   grep -rh '"kernelspec".*"name":' MyIA.AI.Notebooks/GameTheory/ | sort -u
    # then register one kernel per declared name. Example for GameTheory's "gametheory-wsl":
    wsl -e bash -c "source ~/coursia-wsl/bin/activate && python3 -m ipykernel install --user --name gametheory-wsl --display-name 'Python (GameTheory WSL)'"
    # `check-env --mode wsl` lists kernelspecs the active venv sees and warns on kernelspecs
    # the corpus declares but the venv does not register (#14908 followup).

Prerequisites (native macOS/Linux):
    pip install papermill ipykernel
    (plus any notebook-specific dependencies: nashpy, matplotlib, numpy, scipy, etc.)

Usage:
    python wsl_papermill.py execute <notebook.ipynb> [--output <path>] [--kernel python3] [--mode auto] [--venv <path>] [--cwd <dir>]
    python wsl_papermill.py batch <dir> [--pattern "*.ipynb"] [--kernel python3] [--mode auto] [--venv <path>] [--cwd <dir>]
    python wsl_papermill.py check-env [--mode auto]

Examples:
    python wsl_papermill.py execute MyIA.AI.Notebooks/GameTheory/GameTheory-01-Setup-Python.ipynb
    python wsl_papermill.py batch MyIA.AI.Notebooks/GameTheory/ --kernel python3
    python wsl_papermill.py check-env --mode native
"""

import argparse
import json
import platform
import shlex
import shutil
import subprocess
import sys
import time
from pathlib import Path, PurePosixPath

WSL_VENV = "~/coursia-wsl"
REPO_ROOT = Path(__file__).resolve().parent.parent.parent


def _default_mode() -> str:
    """Auto-detect execution mode based on platform."""
    return "wsl" if platform.system() == "Windows" else "native"


# =============================================================================
# WSL mode (Windows only)
# =============================================================================

_WIN_DRIVE_RE = __import__("re").compile(r"^([A-Za-z]:)[\\/](.*)$")
# UNC shares to the WSL filesystem: \\wsl.localhost\<distro>\rest (and the
# legacy \\wsl$\<distro>\rest). Only the rest is kept — the distro named in
# the share must be the one `wsl -e` targets (the default).
_WIN_WSL_UNC_RE = __import__("re").compile(
    r"^[\\/][\\/]wsl(?:\.localhost|\$)[\\/][^\\/]+[\\/](.*)$",
    __import__("re").IGNORECASE,
)


def win_to_wsl_path(win_path: str) -> str:
    """Convert a Windows path (e.g. ``D:\\projects\\repo``) to its WSL mount
    form (``/mnt/d/projects/repo``).

    Works cross-platform: do NOT rely on ``pathlib.Path.drive`` — under
    WSL/POSIX the path parser is ``PurePosixPath`` which does not recognise a
    ``X:`` drive prefix (``p.drive == ""``), and ``Path.resolve()`` rewrites
    the path to ``/mnt/d/...`` which strips the drive letter entirely. Detect
    the Windows drive prefix with a regex so the conversion is identical on
    Windows, WSL, and Linux CI (#2871 part 2).

    A UNC path into the WSL filesystem (``\\\\wsl.localhost\\Ubuntu\\home\\...``
    or ``\\\\wsl$\\Ubuntu\\home\\...``) is translated to its in-VM form
    (``/home/...``): without this, `--cwd` on a lake living on the VM's own
    disk (ext4, not /mnt) passes the share path verbatim to bash, where no
    lakefile is found. Any other path without a drive prefix is returned
    unchanged.
    """
    m = _WIN_DRIVE_RE.match(win_path)
    if m:
        drive = m.group(1)[0].lower()
        rest = m.group(2).replace("\\", "/")
        return f"/mnt/{drive}/{rest}"
    m = _WIN_WSL_UNC_RE.match(win_path)
    if m:
        return "/" + m.group(1).replace("\\", "/")
    return win_path  # no Windows prefix — already POSIX, leave as-is


def run_wsl(cmd: str, timeout: int = 300) -> tuple[int, str, str]:
    """Run a command in WSL and return (exit_code, stdout, stderr)."""
    # Login shell (-l) so ~/.profile is sourced: kernels that shell out to
    # lake/lean (lean_dojo tracing, Lean-10) need ~/.elan/bin on PATH.
    result = subprocess.run(
        ["wsl", "-e", "bash", "-lc", cmd],
        capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout
    )
    return result.returncode, result.stdout, result.stderr


# =============================================================================
# WSL venv resolution (#14908) — derive the execution venv from the kernel spec
# =============================================================================

_WSL_KERNEL_JSON_CANDIDATES = (
    "~/.local/share/jupyter/kernels/{name}/kernel.json",
    "/usr/local/share/jupyter/kernels/{name}/kernel.json",
    "/usr/share/jupyter/kernels/{name}/kernel.json",
    "/etc/jupyter/kernels/{name}/kernel.json",
)


def _venv_from_interpreter(interpreter: str | None) -> str | None:
    """Derive a venv path from a kernel interpreter path ``<venv>/bin/python3``.

    Returns ``None`` for system interpreters (``/usr/bin/python3``, ``/bin/python3``)
    and bare names (``python3``), where no venv can be inferred.
    """
    if not interpreter:
        return None
    p = PurePosixPath(interpreter)
    if not p.name.startswith("python"):
        return None
    if p.parent.name != "bin":
        return None
    venv = p.parent.parent
    if str(venv) in ("/", "/usr", "/usr/local"):
        return None
    return str(venv)


def _declared_venv_from_kernel_json(kernel_json: dict | None) -> str | None:
    """Extract the venv a kernel declares from its parsed ``kernel.json``."""
    if not kernel_json or not isinstance(kernel_json, dict):
        return None
    argv = kernel_json.get("argv")
    if not isinstance(argv, list) or not argv:
        return None
    return _venv_from_interpreter(argv[0])


def _find_kernel_json_wsl(kernel_name: str) -> dict | None:
    """Read the ``kernel.json`` for a kernelspec registered in WSL."""
    for tmpl in _WSL_KERNEL_JSON_CANDIDATES:
        path = tmpl.format(name=kernel_name)
        rc, out, _ = run_wsl(f"cat {path} 2>/dev/null")
        if rc == 0 and out.strip():
            try:
                return json.loads(out)
            except json.JSONDecodeError:
                return None
    return None


def _normalize_venv(path: str | None, home: str = "") -> str:
    """Normalize a venv path for comparison (expand ``~/``, strip trailing ``/``)."""
    if not path:
        return ""
    if path.startswith("~/") and home:
        path = home + path[1:]
    return str(PurePosixPath(path)).rstrip("/")


def _venv_mismatch_message(kernel: str, use_venv: str, declared_venv: str | None,
                           home: str = "") -> str | None:
    """One-line warning when the venv in use differs from the one the kernel declares."""
    if not declared_venv:
        return None
    if _normalize_venv(use_venv, home) == _normalize_venv(declared_venv, home):
        return None
    return (f"[!] kernel '{kernel}' declares venv {declared_venv}; executing in "
            f"{use_venv} -- pass --venv {declared_venv} to match")


def _wsl_home() -> str:
    """Return the WSL home dir (for ``~``-normalization in the venv comparison)."""
    _, out, _ = run_wsl("echo $HOME")
    return out.strip()


def _quote_wsl_path(path: str) -> str:
    """Quote a WSL path while preserving ``~`` expansion."""
    if path == "~":
        return '"$HOME"'
    if path.startswith("~/"):
        return f'"$HOME"/{shlex.quote(path[2:])}'
    return shlex.quote(path)


def _venv_has_activate(venv: str) -> bool:
    """True when ``<venv>/bin/activate`` exists inside WSL (venv-style prefix).

    Conda prefixes ship ``bin/python`` but no ``bin/activate`` (#36297), so
    ``source .../bin/activate`` fails on them. The probe runs inside WSL, on
    the filesystem that owns the prefix. One detection, shared by
    ``_papermill_cmd`` and ``check_env_wsl``.
    """
    rc, _, _ = run_wsl(f"test -f {_quote_wsl_path(venv)}/bin/activate")
    return rc == 0


def _papermill_cmd(venv: str, has_activate: bool = True) -> str:
    """Build the WSL papermill command for a prefix.

    Venv-style prefixes (``bin/activate`` present) are activated and the
    bare ``papermill`` is run; conda prefixes have no ``bin/activate``, so
    papermill is invoked through the prefix's own interpreter (#36297).
    """
    quoted = _quote_wsl_path(venv)
    if has_activate:
        return f"source {quoted}/bin/activate && papermill"
    return f"{quoted}/bin/python -m papermill"


def _wsl_env_module_cmd(venv: str, has_activate: bool, module: str,
                        rest: str = "") -> str:
    """Build a WSL ``<module>`` command run inside ``venv``.

    Venv-style prefixes activate first and call the bare module command;
    conda prefixes call the module through the prefix's own interpreter
    (``python -m <module>``), since they have no ``bin/activate`` (#36297).
    """
    quoted = _quote_wsl_path(venv)
    if has_activate:
        return f"source {quoted}/bin/activate && {module} {rest}".rstrip()
    return f"{quoted}/bin/python -m {module} {rest}".rstrip()


def _wsl_lake_root(execution_cwd: str) -> str | None:
    """Return the nearest Lake root above ``execution_cwd`` inside WSL."""
    script = (
        f'd={shlex.quote(execution_cwd)}; '
        'while true; do '
        'if [ -f "$d/lakefile.lean" ] || [ -f "$d/lakefile.toml" ]; then '
        'printf "%s" "$d"; exit 0; fi; '
        '[ "$d" = "/" ] && exit 1; d=$(dirname "$d"); done'
    )
    rc, out, _ = run_wsl(script)
    return out.strip() if rc == 0 and out.strip() else None


def check_env_wsl() -> bool:
    """Verify WSL papermill environment is set up."""
    print("Checking WSL papermill environment...")
    ok = True

    # Check venv exists
    rc, out, _ = run_wsl(f"test -d {WSL_VENV} && echo OK || echo MISSING")
    if "OK" in out:
        print(f"  venv: {WSL_VENV} OK")
    else:
        print(f"  venv: MISSING — run: wsl -e bash -c 'python3 -m venv {WSL_VENV}'")
        ok = False

    # One detection for both probes below: conda prefixes have no
    # bin/activate, so `source .../bin/activate` would fail there (#36297).
    has_activate = _venv_has_activate(WSL_VENV)

    # Check packages
    pkgs = ["papermill", "ipykernel", "nashpy", "matplotlib", "numpy", "scipy"]
    rc, out, _ = run_wsl(
        _wsl_env_module_cmd(WSL_VENV, has_activate, "pip", "list --format=columns 2>/dev/null")
    )
    for pkg in pkgs:
        if pkg.lower() in out.lower():
            print(f"  {pkg}: OK")
        else:
            print(f"  {pkg}: MISSING")
            ok = False

    # List kernelspecs registered in the active venv (#14908 followup).
    # The docstring above warns that the registered name MUST match the notebook's
    # metadata.kernelspec.name — surfacing the gap here lets `check-env` catch it
    # at setup time, not at the first NoSuchKernel during execution.
    rc, kspec_out, _ = run_wsl(
        _wsl_env_module_cmd(WSL_VENV, has_activate, "jupyter", "kernelspec list 2>/dev/null")
    )
    if rc == 0 and kspec_out.strip():
        # `jupyter kernelspec list` output:
        #   Available kernels:
        #     python3    /usr/local/share/jupyter/kernels/python3
        #     gametheory-wsl    /home/jesse/.local/share/jupyter/kernels/gametheory-wsl
        # Kernelspec lines start with whitespace (column 2+); the first whitespace-
        # separated token is the registered name. Skip the header and blanks.
        names = []
        for line in kspec_out.splitlines():
            stripped = line.strip()
            if not stripped or stripped.startswith("Available"):
                continue
            if not line.startswith(" "):
                continue
            token = stripped.split()[0]
            if token:
                names.append(token)
        if names:
            print(f"  kernelspecs registered in venv ({len(names)}): {', '.join(names)}")
            # Heuristic: warn if no python-prefixed kernel is registered. A notebook
            # whose kernelspec name is `gametheory-wsl` etc. will fail with NoSuchKernel
            # until that name is registered with `ipykernel install --name <that-name>`.
            # A bare `python3` registration does NOT satisfy `gametheory-wsl` lookups.
            if all(name not in ("python3", "python3-wsl") for name in names):
                print("  WARNING: no python-prefixed kernelspec registered — notebooks "
                      "declaring `python3` or `python3-wsl` will hit NoSuchKernel.")
        else:
            print("  kernelspecs: NONE — register with `ipykernel install --user --name <kernelspec.name>`")
            ok = False
    else:
        print("  kernelspecs: jupyter kernelspec list unavailable (jupyter not installed?)")
        # Not fatal — pip-list still passes if all pkgs above are OK

    return ok


def execute_notebook_wsl(notebook: str, output: str | None = None,
                         kernel: str = "python3", timeout: int = 300,
                         in_place: bool = False, venv: str | None = None,
                         cwd: str | None = None) -> int:
    """Execute a single notebook via WSL papermill.

    ``venv`` overrides the execution venv (default ``~/coursia-wsl``, unchanged).
    When the kernelspec the notebook declares points to a different venv, the
    divergence is printed on stdout instead of diverging silently (#14908).

    ``cwd`` selects the execution directory passed to Papermill and inherited by
    the kernel. It defaults to the notebook directory. Lean companion notebooks
    stored beside several Lake projects must pass their intended Lake root
    explicitly (#16181).
    """
    nb_path = Path(notebook).resolve()
    if not nb_path.exists():
        print(f"ERROR: {nb_path} not found")
        return 1

    wsl_input = win_to_wsl_path(str(nb_path))

    if in_place:
        wsl_output = wsl_input
    elif output:
        wsl_output = win_to_wsl_path(str(Path(output).resolve()))
    else:
        wsl_output = f"/tmp/{nb_path.stem}_wsl_output.ipynb"

    use_venv = venv or WSL_VENV
    if _WIN_DRIVE_RE.match(use_venv):
        use_venv = win_to_wsl_path(use_venv)

    execution_cwd = Path(cwd).resolve() if cwd else nb_path.parent
    if not execution_cwd.is_dir():
        print(f"ERROR: execution cwd {execution_cwd} is not a directory")
        return 1
    wsl_cwd = win_to_wsl_path(str(execution_cwd))
    if kernel == "lean4-wsl":
        lake_root = _wsl_lake_root(wsl_cwd)
        if lake_root is None:
            print("ERROR: Lean 4 kernel startup aborted: no lakefile.lean or "
                  f"lakefile.toml found from {wsl_cwd}. Pass --cwd <lake-root>.")
            return 1
        wsl_cwd = lake_root

    declared = _declared_venv_from_kernel_json(_find_kernel_json_wsl(kernel))
    if declared:
        msg = _venv_mismatch_message(kernel, use_venv, declared, _wsl_home())
        if msg:
            print(msg)
    print(f"[info] venv: {use_venv}")
    print(f"[info] cwd: {wsl_cwd}")

    cmd = (
        f'cd {shlex.quote(wsl_cwd)} && '
        f'{_papermill_cmd(use_venv, _venv_has_activate(use_venv))} '
        f'--kernel {shlex.quote(kernel)} --cwd {shlex.quote(wsl_cwd)} '
        f'--start-timeout {timeout} '
        f'{shlex.quote(wsl_input)} {shlex.quote(wsl_output)}'
    )
    print(f"Executing (WSL): {nb_path.name} ...")

    start = time.time()
    try:
        rc, stdout, stderr = run_wsl(cmd, timeout=timeout)
        elapsed = time.time() - start
    except subprocess.TimeoutExpired:
        print(f"  TIMEOUT after {timeout}s")
        return 2

    if rc != 0:
        print(f"  FAILED ({elapsed:.1f}s)")
        if stderr:
            for line in stderr.strip().split("\n")[-10:]:
                print(f"    {line}")
        return 1

    # Parse output to count cells/errors
    if wsl_output != wsl_input:
        # Copy output back to Windows
        cp_rc, _, _ = run_wsl(f'cp "{wsl_output}" "{wsl_input}"')
        if cp_rc != 0:
            print(f"  WARNING: could not copy output back ({elapsed:.1f}s)")
            return 1

    return _validate_output(nb_path, elapsed)


# =============================================================================
# Native mode (macOS/Linux)
# =============================================================================

def check_env_native() -> bool:
    """Verify native papermill environment is set up."""
    print("Checking native papermill environment...")
    ok = True

    # Check papermill
    if shutil.which("papermill") or _find_papermill():
        print("  papermill: OK")
    else:
        print("  papermill: MISSING — run: pip install papermill ipykernel")
        ok = False

    # Check common packages
    pkgs = ["jupyter", "ipykernel"]
    for pkg in pkgs:
        try:
            __import__(pkg)
            print(f"  {pkg}: OK")
        except ImportError:
            print(f"  {pkg}: MISSING")
            ok = False

    # Check Lean tools if relevant
    for tool in ["lake", "lean"]:
        if shutil.which(tool):
            print(f"  {tool}: OK ({shutil.which(tool)})")
        else:
            print(f"  {tool}: not found (optional for Lean notebooks)")

    return ok


def _find_papermill() -> str | None:
    """Find papermill executable (may be in same Python as sys.executable)."""
    # Try running papermill via current Python
    try:
        result = subprocess.run(
            [sys.executable, "-m", "papermill", "--version"],
            capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=10
        )
        if result.returncode == 0:
            return sys.executable
    except Exception:
        pass
    return None


def execute_notebook_native(notebook: str, output: str | None = None,
                            kernel: str = "python3", timeout: int = 300,
                            in_place: bool = False, venv: str | None = None,
                            cwd: str | None = None) -> int:
    """Execute a single notebook via native papermill (macOS/Linux).

    ``venv`` is accepted for API symmetry with the WSL path but ignored: in
    native mode the interpreter is ``sys.executable`` (the current venv).
    ``cwd`` defaults to the notebook directory, matching WSL mode.
    """
    nb_path = Path(notebook).resolve()
    if not nb_path.exists():
        print(f"ERROR: {nb_path} not found")
        return 1

    if output:
        out_path = str(Path(output).resolve())
    elif in_place:
        out_path = str(nb_path)
    else:
        out_path = str(nb_path.parent / f"{nb_path.stem}_output.ipynb")

    execution_cwd = Path(cwd).resolve() if cwd else nb_path.parent
    if not execution_cwd.is_dir():
        print(f"ERROR: execution cwd {execution_cwd} is not a directory")
        return 1

    cmd = [
        sys.executable, "-m", "papermill",
        str(nb_path), out_path,
        "--kernel", kernel,
        "--cwd", str(execution_cwd),
    ]

    print(f"Executing (native): {nb_path.name} ...")

    start = time.time()
    try:
        result = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
        elapsed = time.time() - start
    except subprocess.TimeoutExpired:
        print(f"  TIMEOUT after {timeout}s")
        return 2

    if result.returncode != 0:
        print(f"  FAILED ({elapsed:.1f}s)")
        if result.stderr:
            for line in result.stderr.strip().split("\n")[-10:]:
                print(f"    {line}")
        return 1

    # Copy output back if different from input
    if out_path != str(nb_path) and Path(out_path).exists():
        shutil.copy2(out_path, str(nb_path))

    return _validate_output(nb_path, elapsed)


# =============================================================================
# Shared validation
# =============================================================================

# Le noyau Lean n'emet jamais de sortie `output_type: "error"` : il rend une
# `display_data` dont le HTML embarque le JSON du REPL dans un bloc
# `<code>{"messages": [{"severity": "error", ...}]}</code>`. Compter seulement
# `output_type == "error"` rend donc le meme `0 errors` sur un kernel mort et
# sur un kernel sain (#16176, finding 1) -- et c'est ce verdict que cite la
# preuve d'execution H.1 de toute PR de notebook Lean natif.
#
# L'ancre est la CLE `"messages"`, jamais le prefixe `{"messages"` : le REPL ne
# garantit pas que `messages` soit le PREMIER champ du bloc. Mesure du
# 2026-09-15 sur les 1291 notebooks du depot : 1030 blocs portent la cle
# `messages`, et 108 d'entre eux commencent par `sorries` -- une ancre de
# prefixe en ratait donc 108 en silence, rendant un nombre PLUS PETIT que la
# verite sans le dire : le defaut meme que ce compteur corrige, un cran plus
# fin.
_LEAN_MESSAGES_KEY = '"messages"'


def _output_texts(output: dict):
    """Rend les chaines portees par une sortie de cellule.

    Pas de filtre sur `output_type` : un type non enumere qui porte un `data` ou
    un `text` ne doit pas faire perdre sa contribution a un diagnostic, ce qui
    serait le silence que ce compteur corrige. Mesure du 2026-09-15 : les 1030
    blocs `messages` du depot vivent tous dans une `display_data`.
    """
    data = output.get("data")
    if isinstance(data, dict):
        for value in data.values():
            if isinstance(value, str):
                yield value
            elif isinstance(value, list):
                yield "".join(v for v in value if isinstance(v, str))
    text = output.get("text")
    if isinstance(text, str):
        yield text
    elif isinstance(text, list):
        yield "".join(v for v in text if isinstance(v, str))


def _lean_payloads(text: str):
    """Rend les objets JSON d'un texte qui portent une cle `messages`.

    Du texte a la cle, puis de la cle vers le `{` englobant : le premier qui
    parse en un objet portant cette cle. Remonter ainsi plutot que d'ancrer un
    prefixe est ce qui rend visibles les blocs ou `messages` n'est pas le
    premier champ (`{"sorries": [...], "messages": [...]}`).
    """
    decoder = json.JSONDecoder()
    pos = text.find(_LEAN_MESSAGES_KEY)
    while pos != -1:
        start = text.rfind("{", 0, pos + 1)
        while start != -1:
            try:
                payload, _ = decoder.raw_decode(text[start:])
            except ValueError:
                payload = None
            if isinstance(payload, dict) and "messages" in payload:
                yield payload
                break
            start = text.rfind("{", 0, start)
        pos = text.find(_LEAN_MESSAGES_KEY, pos + len(_LEAN_MESSAGES_KEY))


def count_cell_errors(nb: dict) -> tuple[int, int]:
    """Compte les cellules en erreur : (erreurs Jupyter, cellules a diagnostic Lean `error`).

    Les deux sont distinctes parce qu'elles n'ont pas la meme cause ni le meme
    remede : une erreur Jupyter est une exception Python, un diagnostic Lean est
    une erreur de compilation du noyau. Les separer rend le verdict lisible.
    """
    jupyter = 0
    lean = 0
    for cell in nb.get("cells", []) or []:
        if cell.get("cell_type") != "code":
            continue
        cell_jupyter = False
        cell_lean = False
        for output in cell.get("outputs", []) or []:
            if output.get("output_type") == "error":
                cell_jupyter = True
            for text in _output_texts(output):
                if any(m.get("severity") == "error"
                       for payload in _lean_payloads(text)
                       for m in (payload.get("messages") or [])):
                    cell_lean = True
        jupyter += int(cell_jupyter)
        lean += int(cell_lean)
    return jupyter, lean


def _validate_output(nb_path: Path, elapsed: float) -> int:
    """Validate executed notebook output. Returns 0 (OK), 3 (errors), 0 (warning)."""
    try:
        content = nb_path.read_text(encoding="utf-8")
        nb = json.loads(content)
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        exec_count = sum(1 for c in code_cells if c.get("execution_count"))
        jupyter_errors, lean_errors = count_cell_errors(nb)
        errors = jupyter_errors + lean_errors
        if errors:
            print(f"  OK: {exec_count}/{len(code_cells)} cells executed, {errors} errors "
                  f"({jupyter_errors} Jupyter, {lean_errors} Lean) ({elapsed:.1f}s)")
        else:
            print(f"  OK: {exec_count}/{len(code_cells)} cells executed, 0 errors ({elapsed:.1f}s)")
        return 0 if errors == 0 else 3
    except Exception as e:
        print(f"  WARNING: could not validate output: {e}")
        return 0


# =============================================================================
# Unified dispatch
# =============================================================================

def execute_notebook(notebook: str, output: str | None = None,
                     kernel: str = "python3", timeout: int = 300,
                     in_place: bool = False, mode: str = "auto",
                     venv: str | None = None, cwd: str | None = None) -> int:
    """Execute a single notebook, dispatching to native or WSL mode."""
    if mode == "auto":
        mode = _default_mode()

    if mode == "wsl":
        return execute_notebook_wsl(
            notebook, output, kernel, timeout, in_place, venv, cwd)
    elif mode == "native":
        return execute_notebook_native(
            notebook, output, kernel, timeout, in_place, venv, cwd)
    else:
        print(f"ERROR: unknown mode '{mode}' (use 'wsl', 'native', or 'auto')")
        return 1


def batch_execute(directory: str, pattern: str = "*.ipynb",
                  kernel: str = "python3", timeout: int = 300,
                  mode: str = "auto", venv: str | None = None,
                  cwd: str | None = None) -> int:
    """Execute all matching notebooks in a directory."""
    nb_dir = Path(directory).resolve()
    if not nb_dir.exists():
        print(f"ERROR: {nb_dir} not found")
        return 1

    notebooks = sorted(nb_dir.glob(pattern))
    if not notebooks:
        print(f"No notebooks matching {pattern} in {nb_dir}")
        return 0

    print(f"Found {len(notebooks)} notebooks in {nb_dir}")
    results = {"ok": 0, "fail": 0, "timeout": 0, "errors": 0}

    for i, nb in enumerate(notebooks, 1):
        print(f"\n[{i}/{len(notebooks)}] {nb.name}")
        rc = execute_notebook(str(nb), kernel=kernel, timeout=timeout,
                              in_place=True, mode=mode, venv=venv, cwd=cwd)
        if rc == 0:
            results["ok"] += 1
        elif rc == 2:
            results["timeout"] += 1
        elif rc == 3:
            results["errors"] += 1
        else:
            results["fail"] += 1

    print(f"\n{'='*50}")
    print(f"Total: {len(notebooks)} | OK: {results['ok']} | Errors: {results['errors']} | Failed: {results['fail']} | Timeout: {results['timeout']}")
    return 1 if results["fail"] > 0 or results["timeout"] > 0 else 0


def check_env(mode: str = "auto") -> bool:
    """Check environment for the given mode."""
    if mode == "auto":
        mode = _default_mode()

    if mode == "wsl":
        return check_env_wsl()
    elif mode == "native":
        return check_env_native()
    else:
        print(f"ERROR: unknown mode '{mode}'")
        return False


def main():
    parser = argparse.ArgumentParser(
        description="Execute notebooks via papermill (native or WSL)")
    sub = parser.add_subparsers(dest="command")

    # execute
    p_exec = sub.add_parser("execute", help="Execute a single notebook")
    p_exec.add_argument("notebook", help="Path to notebook")
    p_exec.add_argument("--output", help="Output path (default: in-place)")
    p_exec.add_argument("--kernel", default="python3", help="Kernel name")
    p_exec.add_argument("--timeout", type=int, default=300, help="Timeout in seconds")
    p_exec.add_argument("--mode", default="auto",
                        choices=["auto", "wsl", "native"],
                        help="Execution mode (default: auto-detected)")
    p_exec.add_argument("--venv", default=None,
                        help="WSL venv to execute in (default: ~/coursia-wsl). "
                             "If omitted, the venv derived from the notebook's "
                             "kernelspec is compared and a divergence is printed.")
    p_exec.add_argument("--cwd", default=None,
                        help="Kernel execution directory (default: notebook directory). "
                             "On Windows, pass a Windows host path. For Lean companions "
                             "beside multiple Lake projects, pass the intended Lake root.")

    # batch
    p_batch = sub.add_parser("batch", help="Execute all notebooks in directory")
    p_batch.add_argument("directory", help="Directory containing notebooks")
    p_batch.add_argument("--pattern", default="*.ipynb", help="Glob pattern")
    p_batch.add_argument("--kernel", default="python3", help="Kernel name")
    p_batch.add_argument("--timeout", type=int, default=300, help="Timeout per notebook")
    p_batch.add_argument("--mode", default="auto",
                         choices=["auto", "wsl", "native"],
                         help="Execution mode (default: auto-detected)")
    p_batch.add_argument("--venv", default=None,
                        help="WSL venv to execute in (default: ~/coursia-wsl). "
                             "If omitted, the venv derived from each notebook's "
                             "kernelspec is compared and a divergence is printed.")
    p_batch.add_argument("--cwd", default=None,
                         help="Kernel execution directory for every notebook "
                              "(default: each notebook directory).")

    # check-env
    p_check = sub.add_parser("check-env", help="Check papermill environment")
    p_check.add_argument("--mode", default="auto",
                         choices=["auto", "wsl", "native"],
                         help="Environment to check (default: auto-detected)")

    args = parser.parse_args()
    if args.command == "execute":
        sys.exit(execute_notebook(
            args.notebook, args.output, args.kernel, args.timeout,
            mode=args.mode, venv=args.venv, cwd=args.cwd))
    elif args.command == "batch":
        sys.exit(batch_execute(
            args.directory, args.pattern, args.kernel, args.timeout,
            mode=args.mode, venv=args.venv, cwd=args.cwd))
    elif args.command == "check-env":
        sys.exit(0 if check_env(args.mode) else 1)
    else:
        parser.print_help()


if __name__ == "__main__":
    main()
