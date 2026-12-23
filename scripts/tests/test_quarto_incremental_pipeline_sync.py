"""Keep the render-pipeline set exhaustive against the deploy workflow.

The deployment-side scope selector (``quarto_incremental_render.py``) classifies
``scripts/`` changes by membership in ``RENDER_PIPELINE_SCRIPTS``: a script the
deploy job executes can transform every rendered document and forces a full
render; any other script is CI tooling with no rendering effect (#31958). That
inversion is only fail-closed while the set stays exhaustive. This test
re-derives the invocation set from the workflow's ``run:`` steps and the import
closure from the pipeline scripts, so a new wiring change (or a new local
import) fails until the set is updated.
"""
from __future__ import annotations

import ast
import re
import sys
from pathlib import Path

import yaml

SCRIPTS_DIR = Path(__file__).resolve().parent.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import quarto_incremental_render as qir

REPO_ROOT = SCRIPTS_DIR.parent
WORKFLOW = REPO_ROOT / ".github" / "workflows" / "quarto-pages-deploy.yml"

# A run-step invocation: python3/python (optionally with flags) or a shell
# wrapper, followed by a scripts/ path. Comments are YAML-level and never
# appear inside the parsed run string, so this does not over-extract.
INVOCATION_RE = re.compile(
    r"(?:python3?|bash|sh|\./)\s+(?:-\w+\s+)*((?:scripts)/[A-Za-z0-9_./-]+\.py)"
)


def _covered() -> set[str]:
    """Every path whose change is allowed to force a full render."""
    return (
        qir.GLOBAL_SCOPE_PATHS
        | qir.SAFE_NON_RENDER_CHANGES
        | qir.RENDER_PIPELINE_SCRIPTS
    )


def _workflow_invocations() -> set[str]:
    """Extract the scripts/ paths the workflow actually executes."""
    workflow = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    invocations: set[str] = set()
    for job in (workflow.get("jobs") or {}).values():
        for step in job.get("steps") or []:
            run = step.get("run")
            if not run:
                continue
            for match in INVOCATION_RE.finditer(run):
                invocations.add(match.group(1))
    return invocations


def _local_imports(script: str) -> set[str]:
    """Local modules a pipeline script imports (same-directory resolution)."""
    path = REPO_ROOT / script
    if not path.is_file():
        return set()
    tree = ast.parse(path.read_text(encoding="utf-8"))
    imports: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom):
            if node.level != 0 or not node.module:
                continue
            name = node.module
        elif isinstance(node, ast.Import):
            name = node.names[0].name.split(".")[0] if node.names else None
        else:
            continue
        if not name:
            continue
        candidate = path.parent / f"{name.replace('.', '/')}.py"
        if candidate.is_file():
            imports.add(candidate.relative_to(REPO_ROOT).as_posix())
    return imports


def _import_closure(scripts: set[str]) -> set[str]:
    """Transitive local-import closure of a set of pipeline scripts."""
    closure: set[str] = set()
    queue = sorted(scripts)
    while queue:
        script = queue.pop()
        if script in closure:
            continue
        closure.add(script)
        for dep in _local_imports(script):
            if dep not in closure:
                queue.append(dep)
    return closure


def test_workflow_invocations_are_covered() -> None:
    invocations = _workflow_invocations()
    assert invocations, "no invocation extracted -- the regex or workflow moved"
    missing = invocations - _covered()
    assert not missing, (
        "the deploy workflow invokes scripts absent from the pipeline set: "
        f"{sorted(missing)}. Add them to RENDER_PIPELINE_SCRIPTS "
        "(scripts/ci/quarto_incremental_render.py) so a change to them forces "
        "a full render."
    )


def test_pipeline_import_closure_is_covered() -> None:
    seeds = {
        s
        for s in _covered()
        if s.startswith("scripts/") and s.endswith(".py")
    }
    closure = _import_closure(seeds)
    missing = closure - _covered()
    assert not missing, (
        "pipeline scripts import local modules absent from the pipeline set: "
        f"{sorted(missing)}. Add them to RENDER_PIPELINE_SCRIPTS so a change "
        "to them forces a full render."
    )


def test_pipeline_set_files_exist() -> None:
    """A typo in the set would silently classify a pipeline script as safe."""
    missing = [
        s
        for s in qir.RENDER_PIPELINE_SCRIPTS
        if not (REPO_ROOT / s).is_file()
    ]
    assert not missing, f"RENDER_PIPELINE_SCRIPTS paths not on disk: {sorted(missing)}"