"""CI hermeticity guard for the prover harness suites (#21331).

The suites in this directory mix two populations:

* **hermetic tests** — they exercise the stdlib-only spine of the harness
  (``prover.state``, ``prover.trace``, ``prover.tools``, ``prover.knowledge``,
  ``prover.lean_utils``) and must run (and pass) on a bare runner;
* **LLM-stack tests** — they import ``prover.workflow`` / ``prover.provers`` /
  ``prover.agents`` / ``prover.config`` *inside* the test body, which drags
  ``agent_framework`` / ``agent_framework_openai`` at call time.

Collection no longer dies on a bare runner: ``prover/__init__.py`` resolves
the stack-bound subpackages lazily (PEP 562 ``__getattr__``), so pytest can
collect every test. At RUN time, however, the stack tests would fail with
``ModuleNotFoundError`` on a runner without the LLM stack.

This conftest reclassifies exactly that failure — a ``ModuleNotFoundError``
naming one of the two stack packages, raised inside a test or fixture — as a
SKIP, the same classification ``pytest.importorskip`` would give. It does NOT
install stub modules: ``prover/trace.py`` (and any other consumer) keeps its
graceful ``try/except ImportError`` degradation working untouched, and on a
machine where the stack IS installed nothing is intercepted at all.

Since #25366 the whole directory runs in CI. A test module that imports the
stack in its own header (``from prover.provers import ...``) never reaches
that run-time guard: pytest reports a collection ERROR while importing the
file. When the stack is absent, ``_StackGuardModule`` (below) reclassifies
exactly that collection failure as a module-level SKIP, under the same
narrow condition (a ``ModuleNotFoundError`` naming a stack package). Measured
2026-11-30 with the stack simulated absent: 720 passed, 162 skipped, 0 error;
with the stack installed nothing is intercepted (1026 passed).

Precedent: ``test_bg_tree_lock.py`` runs 14 pass / 3 skip on a bare runner
by ``importorskip``; this guard extends the same contract to the mixed
suites without touching their 116 deferred import sites.
"""

import importlib.util
import sys
from pathlib import Path

import pytest
from _pytest.python import Module

# ``prover`` lives one level up. 35 test modules insert this path in their
# own header; the others (16, measured 2026-11-30, #25366) only imported it
# because an alphabetically earlier module had already done so.
_HERE = Path(__file__).resolve().parent
if str(_HERE.parent) not in sys.path:
    sys.path.insert(0, str(_HERE.parent))

_STACK_PACKAGES = ("agent_framework", "agent_framework_openai")

_STACK_PRESENT = all(
    importlib.util.find_spec(name) is not None for name in _STACK_PACKAGES
)


def _is_stack_absence(exc: BaseException) -> bool:
    return (
        isinstance(exc, ModuleNotFoundError)
        and (exc.name or "").split(".")[0] in _STACK_PACKAGES
    )


if not _STACK_PRESENT:

    class _StackGuardModule(Module):
        """Module whose COLLECTION dies on a missing stack package.

        #25366 plays this whole directory in CI. The run-time guard below
        cannot help a test module that imports the stack in its own header
        (``from prover.provers import ...``): the ImportError is raised while
        pytest imports the module, before any test exists, and the file is
        reported as a collection ERROR (25 files measured on the bare runner,
        2026-11-30). Skipping the module gives those files the same
        classification as the run-time guard: nothing intercepted when the
        stack is installed.
        """

        def collect(self):
            try:
                return list(super().collect())
            except BaseException as exc:
                if not _chain_names_stack_package(exc):
                    raise
                pytest.skip(
                    "SKIPPED: LLM-stack module not collected on bare runner "
                    "(#21331, #25366)",
                    allow_module_level=True,
                )
                raise

    def _chain_names_stack_package(exc: BaseException) -> bool:
        seen: set[int] = set()
        cur: BaseException | None = exc
        while cur is not None and id(cur) not in seen:
            seen.add(id(cur))
            if _is_stack_absence(cur):
                return True
            cur = cur.__cause__ or cur.__context__
        return False

    @pytest.hookimpl
    def pytest_pycollect_makemodule(module_path, parent):
        module = Module.from_parent(parent, path=module_path)
        module.__class__ = _StackGuardModule
        return module

    @pytest.hookimpl(hookwrapper=True)
    def pytest_runtest_makereport(item, call):
        outcome = yield
        rep = outcome.get_result()
        if (
            rep.when in ("setup", "call")
            and rep.outcome == "failed"
            and call.excinfo is not None
            and _is_stack_absence(call.excinfo.value)
        ):
            rep.outcome = "skipped"
            # pytest attends un 3-tuple ``(fichier, ligne, raison)`` -- pas une
            # chaine. Une chaine passe sur les rapporteurs compacts, mais en
            # mode verbeux ``_get_raw_skip_reason`` fait ``assert
            # isinstance(report.longrepr, tuple)`` et levee d'un
            # ``INTERNALERROR`` fait echouer la jambe de tests ENTIERE, sans
            # qu'aucun test ne soit en echec (#21331, mesure 2026-10-30).
            rep.longrepr = (
                str(item.path),
                item.location[1] or 0,
                f"SKIPPED: {call.excinfo.value.name} absent — LLM-stack "
                f"test skipped on bare runner (#21331)",
            )
