"""#29732 -- a confidence the model did not give is None, not a number.

Witness of the CoursIA adaptation of the vendored EPITA-IS plugin
(`argumentation_lib/_fallacy_workflow_plugin.py` and
`_identification_models.py`, see NOTICE-EPITA). No model and no network:
the plugin's one-shot lane is driven by a scripted reply, and the dedup rule
is checked on the ordering helpers the gather phase uses.

``semantic_kernel`` is not installed by the scripts-tests job: when absent,
it is replaced by stub modules, enough for the plugin to import and for the
scripted one-shot call to run. Those stubs exercise the plugin's logic, not
the library: the contract with the REAL ``@kernel_function`` decorator is
witnessed apart, in a clean subprocess, wherever the real package is
installed (#30552 -- under Python 3.14, a ``semantic_kernel`` older than
1.47.0 refuses the plugin's ``Optional`` annotations at import time, and the
six one-shot tests below turn red with no CI leg able to see it).
"""

import asyncio
import importlib
import json
import os
import subprocess
import sys
import types
from pathlib import Path
from unittest.mock import AsyncMock, MagicMock

import pytest

ARGUMENT_ANALYSIS_DIR = (
    Path(__file__).resolve().parents[2]
    / "MyIA.AI.Notebooks"
    / "SymbolicAI"
    / "ArgumentAnalysis"
)


class _StubFinder:
    """Serve any ``semantic_kernel.*`` module as a stub attribute factory."""

    def find_module(self, fullname, path=None):  # pytest<8 import protocol
        return self if fullname.split(".")[0] == "semantic_kernel" else None

    def find_spec(self, fullname, path=None, target=None):
        if fullname.split(".")[0] != "semantic_kernel":
            return None
        return importlib.machinery.ModuleSpec(fullname, _StubLoader(fullname))


def _no_op_kernel_function(*args, **kwargs):
    """Decorateur sans effet : la methode qu'il decorate reste appelable.

    Le stand-in sert `semantic_kernel.*` en attributs `MagicMock`. Un
    decorateur `MagicMock` n'est PAS un decorateur : la methode qu'il
    decorate devient un mock, et le module qui lie ce decorateur au niveau
    module (les plugins de la serie : `_state_manager_plugin.py`,
    `_guarded_state.py`) s'y lie POUR TOUJOURS dans le processus de pytest.
    Un stand-in qui n'accepte rien doit malgre tout servir un decorateur
    utilisable, sinon il empoisonne les modules importes apres lui.
    """
    def decorator(func):
        return func

    if args and callable(args[0]) and not kwargs:
        return args[0]
    return decorator


class _StubLoader:
    def __init__(self, fullname: str):
        self.fullname = fullname

    def create_module(self, spec):
        module = types.ModuleType(self.fullname)
        module.__getattr__ = lambda name: MagicMock(name=f"{self.fullname}.{name}")
        module.__path__ = []
        if self.fullname in (
            "semantic_kernel.functions",
            "semantic_kernel.functions.kernel_function_decorator",
        ):
            # Les deux formes d'import des plugins de la serie
            # (`from semantic_kernel.functions import kernel_function` et
            # `from ...kernel_function_decorator import kernel_function`)
            # doivent resoudre vers un decorateur, pas vers un mock.
            module.kernel_function = _no_op_kernel_function
        return module

    def exec_module(self, module):
        pass


def _load_models():
    # The upstream body imports `core.fallacy_attribution` at load (#3754):
    # the bridge must be installed first, which `_load_plugin` does.
    _load_plugin()
    from argumentation_lib import _identification_models

    return _identification_models


def _load_plugin():
    # Independent of test order: never rely on _load_models having run first.
    if str(ARGUMENT_ANALYSIS_DIR) not in sys.path:
        sys.path.insert(0, str(ARGUMENT_ANALYSIS_DIR))
    try:
        import semantic_kernel  # noqa: F401

        # Another test may have left a bare stand-in in sys.modules: without
        # __path__ the submodules the plugin imports cannot resolve.
        if not hasattr(semantic_kernel, "__path__"):
            raise ImportError("semantic_kernel is a stand-in, not a package")
    except ImportError:
        for name in [m for m in sys.modules if m.split(".")[0] == "semantic_kernel"]:
            del sys.modules[name]
        sys.meta_path.insert(0, _StubFinder())
    import argumentation_lib

    from argumentation_lib._epita_vendor_shim import install_epita_vendor_shim

    install_epita_vendor_shim()
    from argumentation_lib import _fallacy_workflow_plugin

    return _fallacy_workflow_plugin


LEAF = {
    "PK": "9",
    "path": "9",
    "depth": "1",
    "text_fr": "Appel à la peur",
    "text_en": "Appeal to fear",
    "desc_fr": "La peur est l'operateur persuasif principal.",
    "desc_en": "Fear is the primary persuasive operator.",
    "Famille": "test",
    "Sous-Famille": "Appel à la peur",
    "nom_vulgarisé": "Appel à la peur",
    "example_fr": "",
    "example_en": "",
}


def _one_shot(reply: str) -> dict:
    plugin_module = _load_plugin()
    plugin = plugin_module.FallacyWorkflowPlugin(
        master_kernel=MagicMock(),
        llm_service=MagicMock(),
        taxonomy_data=[LEAF],
    )
    plugin.llm_service.get_chat_message_content = AsyncMock(return_value=reply)
    raw = asyncio.run(plugin._run_one_shot("Si tu le fais, tout ira mal."))
    return json.loads(raw)


# -- the model and the ordering helpers -------------------------------------


def test_default_confidence_is_none_not_zero():
    models = _load_models()
    fallacy = models.IdentifiedFallacy(fallacy_type="x", taxonomy_pk="9", explanation="e")
    assert fallacy.confidence is None
    assert fallacy.confidence_note == ""


def test_measured_fields_keep_a_number_and_reject_the_rest():
    models = _load_models()
    assert models.fallacy_measured_fields({"confidence": 0.8})[0] == 0.8
    assert models.fallacy_measured_fields({"confidence": 1})[0] == 1.0
    assert models.fallacy_measured_fields({})[0] is None
    assert models.fallacy_measured_fields({"confidence": "fort"})[0] is None
    assert models.fallacy_measured_fields({"confidence": True})[0] is None


def test_measured_outranks_unmeasured_and_incumbent_stays_between_unmeasured():
    models = _load_models()
    assert models.confidence_outranks(0.2, None) is True
    assert models.confidence_outranks(None, 0.9) is False
    assert models.confidence_outranks(None, None) is False
    assert models.confidence_outranks(0.9, 0.9) is False
    assert models.confidence_outranks(0.91, 0.9) is True


def test_sort_puts_measured_first_and_does_not_raise_on_none():
    models = _load_models()
    fallacies = [
        models.IdentifiedFallacy(fallacy_type=n, taxonomy_pk="9", explanation="e", confidence=c)
        for n, c in [("unmeasured", None), ("low", 0.2), ("high", 0.9)]
    ]
    fallacies.sort(key=lambda f: models.confidence_sort_key(f.confidence), reverse=True)
    assert [f.fallacy_type for f in fallacies] == ["high", "low", "unmeasured"]


# -- the plugin's one-shot lane, on a scripted reply -------------------------


def test_one_shot_reply_without_confidence_gives_none_with_a_note():
    reply = json.dumps(
        {"fallacy_name": "Appel à la peur", "explanation": "la peur decide"}
    )
    result = _one_shot(reply)
    (fallacy,) = result["fallacies"]
    assert fallacy["confidence"] is None
    assert fallacy["confidence_note"]
    assert "confiance" not in fallacy["confidence_note"]  # the note is named


def test_one_shot_reply_with_a_readable_confidence_keeps_it():
    reply = json.dumps(
        {
            "fallacy_name": "Appel à la peur",
            "explanation": "la peur decide",
            "confidence": 0.6,
        }
    )
    result = _one_shot(reply)
    (fallacy,) = result["fallacies"]
    assert fallacy["confidence"] == 0.6
    assert fallacy["confidence_note"] == ""


def test_one_shot_taxonomy_name_fallback_is_unmeasured():
    result = _one_shot("Le sophisme est : Appel à la peur, sans objet JSON.")
    (fallacy,) = result["fallacies"]
    assert fallacy["fallacy_type"] == "Appel à la peur"
    assert fallacy["confidence"] is None
    assert fallacy["confidence_note"]


@pytest.mark.parametrize("raw", [None, "fort", True])
def test_one_shot_unreadable_confidence_is_none(raw):
    reply = json.dumps(
        {
            "fallacy_name": "Appel à la peur",
            "explanation": "la peur decide",
            "confidence": raw,
        }
    )
    result = _one_shot(reply)
    (fallacy,) = result["fallacies"]
    assert fallacy["confidence"] is None


# -- the contract with the REAL decorator, in a clean subprocess ---------------
#
# In this process ``semantic_kernel`` may be a stand-in (``_StubFinder``), and
# a stand-in accepts anything. The real decorator is only met where the real
# package is installed, so the contract is played in a clean subprocess (the
# pattern of ``test_nl_to_logic_plugin.py`` for its ``settings=`` contract).
# Absent package: honest skip. Present and refusing: a failure that names the
# installed pair, because that refusal is the seat state #30552 measured.

_AVAILABILITY_PROBE = (
    "import sys\n"
    "import semantic_kernel\n"
    "from importlib.metadata import PackageNotFoundError, version\n"
    "try:\n"
    "    sk_version = version('semantic-kernel')\n"
    "except PackageNotFoundError:\n"
    "    sk_version = 'version inconnue'\n"
    "print('SK', sk_version, sys.version.split()[0])\n"
)

_REAL_SK_PROBE = """\
import sys
from importlib.metadata import PackageNotFoundError, version
from unittest.mock import MagicMock

from semantic_kernel.functions.kernel_function_decorator import kernel_function

assert not isinstance(kernel_function, MagicMock), "stand-in, not the real decorator"
try:
    sk_version = version("semantic-kernel")
except PackageNotFoundError:
    sk_version = "version inconnue"
python_version = sys.version.split()[0]

from argumentation_lib._epita_vendor_shim import install_epita_vendor_shim

install_epita_vendor_shim()
try:
    from argumentation_lib import _fallacy_workflow_plugin
except Exception as exc:
    raise SystemExit(
        f"WITNESS_KO semantic-kernel={sk_version} python={python_version}: the real "
        f"decorator refuses the fallacy plugin ({type(exc).__name__}: {exc}); the series "
        "declares semantic-kernel>=1.47.0 (requirements.txt, #30552)"
    )
assert not isinstance(_fallacy_workflow_plugin.FallacyWorkflowPlugin, MagicMock)
print("REAL_SK_OK", sk_version, python_version)
"""

# Negative control: a stand-in package whose decorator refuses. Every other
# ``semantic_kernel.*`` name is served as an attribute factory, so the plugin
# reaches its first ``@kernel_function`` -- and only that one raises.
_REFUSING_SK_INIT = '''\
import importlib.abc
import importlib.machinery
import sys
import types
from pathlib import Path
from unittest.mock import MagicMock

_REFUSING = "semantic_kernel.functions.kernel_function_decorator"


class _Loader(importlib.abc.Loader):
    def __init__(self, fullname):
        self.fullname = fullname

    def create_module(self, spec):
        module = types.ModuleType(self.fullname)
        module.__getattr__ = lambda name: MagicMock(name=f"{self.fullname}.{name}")
        module.__path__ = []
        return module

    def exec_module(self, module):
        pass


class _Finder(importlib.abc.MetaPathFinder):
    def find_spec(self, fullname, path=None, target=None):
        if fullname == "semantic_kernel" or fullname.split(".")[0] != "semantic_kernel":
            return None
        if fullname == _REFUSING:
            location = Path(__file__).parent / "functions" / "kernel_function_decorator.py"
            return importlib.machinery.ModuleSpec(
                fullname, importlib.machinery.SourceFileLoader(fullname, str(location))
            )
        return importlib.machinery.ModuleSpec(fullname, _Loader(fullname), is_package=True)


sys.meta_path.insert(0, _Finder())
'''

_REFUSING_SK_DECORATOR = '''\
def kernel_function(*args, **kwargs):
    raise TypeError("'member_descriptor' object is not iterable")
'''


def _run_real_sk_probe(
    extra_pythonpath: str | None = None,
) -> tuple[subprocess.CompletedProcess[str], subprocess.CompletedProcess[str]]:
    """The availability probe, then the probe itself -- two clean subprocesses."""
    head = [str(ARGUMENT_ANALYSIS_DIR)]
    if extra_pythonpath:
        head.append(extra_pythonpath)
    env = dict(os.environ)
    env["PYTHONPATH"] = os.pathsep.join(filter(None, [*head, env.get("PYTHONPATH")]))
    common = dict(
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        cwd=str(ARGUMENT_ANALYSIS_DIR),
        env=env,
    )
    availability = subprocess.run(
        [sys.executable, "-c", _AVAILABILITY_PROBE], timeout=120, **common
    )
    if availability.returncode != 0:
        return availability, availability
    probe = subprocess.run([sys.executable, "-c", _REAL_SK_PROBE], timeout=300, **common)
    return availability, probe


def test_real_semantic_kernel_decorator_accepts_the_fallacy_plugin():
    """Against the REAL ``semantic_kernel``: the decorator accepts the plugin.

    Honest skip where the package is absent -- the scripts-tests job does not
    install it. Real failure elsewhere, naming the installed pair: on the seat
    of #30552 (Python 3.14.3 + semantic-kernel 1.44.1) the six one-shot tests
    above fail on a bare ``TypeError`` raised from inside the decorator.
    """
    availability, probe = _run_real_sk_probe()
    if availability.returncode != 0:
        pytest.skip(
            "real semantic_kernel absent from this environment (probe in a clean "
            "subprocess, outside any stand-in): the decorator's contract cannot "
            "be checked against the real package here"
        )
    pair = availability.stdout.strip().removeprefix("SK ").strip()
    tail = (probe.stdout + probe.stderr)[-3000:]
    assert "REAL_SK_OK" in probe.stdout, (
        f"semantic-kernel / Python [{pair}]: the real-decorator witness failed\n{tail}"
    )


def test_witness_fails_when_a_decorator_refuses_the_plugin(tmp_path):
    """Negative control: a refusing decorator must make the witness fail.

    Without it, a witness printing its marker whatever happened would stay
    green on the very seat state #30552 reports.
    """
    refusing = tmp_path / "semantic_kernel" / "functions"
    refusing.mkdir(parents=True)
    (refusing.parent / "__init__.py").write_text(_REFUSING_SK_INIT, encoding="utf-8")
    (refusing / "kernel_function_decorator.py").write_text(
        _REFUSING_SK_DECORATOR, encoding="utf-8"
    )
    availability, probe = _run_real_sk_probe(extra_pythonpath=str(tmp_path))
    assert availability.returncode == 0, (availability.stdout + availability.stderr)[-800:]
    output = probe.stdout + probe.stderr
    assert probe.returncode != 0
    assert "REAL_SK_OK" not in probe.stdout
    assert "WITNESS_KO" in output and "member_descriptor" in output, output[-2000:]
