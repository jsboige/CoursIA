"""#29732 -- a confidence the model did not give is None, not a number.

Witness of the CoursIA adaptation of the vendored EPITA-IS plugin
(`argumentation_lib/_fallacy_workflow_plugin.py` and
`_identification_models.py`, see NOTICE-EPITA). No model and no network:
the plugin's one-shot lane is driven by a scripted reply, and the dedup rule
is checked on the ordering helpers the gather phase uses.

``semantic_kernel`` is not installed by the scripts-tests job: when absent,
it is replaced by stub modules, enough for the plugin to import and for the
scripted one-shot call to run.
"""

import asyncio
import importlib
import json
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


class _StubLoader:
    def __init__(self, fullname: str):
        self.fullname = fullname

    def create_module(self, spec):
        module = types.ModuleType(self.fullname)
        module.__getattr__ = lambda name: MagicMock(name=f"{self.fullname}.{name}")
        module.__path__ = []
        return module

    def exec_module(self, module):
        pass


def _load_models():
    sys.path.insert(0, str(ARGUMENT_ANALYSIS_DIR))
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
