"""#16457 (lots 5 and 1) -- the fallacy funnel re-vendored from the EPITA trunk.

The funnel (``argumentation_lib/_fallacy_workflow_plugin.py`` and the modules it
imports, see NOTICE-EPITA) was carried at a September commit. These witnesses
hold what the re-vendoring changes for a reader of the notebooks:

- a descent verdict whose confidence cannot be read is *not measured*, where the
  previous copy wrote 0.7 (lot 1, upstream #3029 / #3034 / #3776);
- a verdict is a field: a node the model stopped on without recognising it is
  not a confirmed fallacy (upstream #2972);
- the local name table no longer contradicts the taxonomy mirror (#3764);
- a quote that differs only by its typography is located in the text (#3517);
- an endpoint that refuses the name of the output ceiling is answered once, on
  its other spelling (#3936);
- the ``gpt-5.6`` adaptation (#20135) is still there.

The last test holds the copies themselves: each body under its provenance
header hashes to the upstream blob the header names. No model, no network;
``semantic_kernel`` is stubbed when absent, by the sibling witness.
"""

import asyncio
import csv
import hashlib
import json
from types import SimpleNamespace
from unittest.mock import MagicMock

import pytest

from scripts.tests.test_argumentation_unmeasured_confidence import (
    ARGUMENT_ANALYSIS_DIR,
    LEAF,
    _load_plugin,
)

LIB = ARGUMENT_ANALYSIS_DIR / "argumentation_lib"
TAXONOMY = ARGUMENT_ANALYSIS_DIR / "data" / "argumentum_fallacies_taxonomy.csv"


def _upstream(name: str):
    """A vendored module, under the upstream name its importers use."""
    import importlib

    _load_plugin()
    return importlib.import_module(f"argumentation_analysis.{name}")


def _verdict(**arguments) -> dict:
    exploration = _upstream("plugins.exploration_plugin")
    navigator = _upstream("agents.utils.taxonomy_navigator").TaxonomyNavigator(
        taxonomy_data=[dict(LEAF)]
    )
    plugin = exploration.ExplorationPlugin(navigator)
    return json.loads(
        plugin.confirm_fallacy(node_pk="9", justification="la peur decide", **arguments)
    )


# -- lot 1: the confidence of a descent verdict -------------------------------


@pytest.mark.parametrize("stated", ["illisible", "tres forte", True, float("nan")])
def test_unreadable_descent_confidence_is_not_a_number(stated):
    verdict = _verdict(confidence=stated)
    assert verdict["confirmed"] is True, "the detection is kept"
    assert verdict["confidence"] is None
    assert "0.7" not in verdict["confidence_note"]
    assert verdict["confidence_note"].startswith("unreadable confidence")


def test_omitted_descent_confidence_is_named_as_omitted():
    verdict = _verdict()
    assert verdict["confidence"] is None
    assert verdict["confidence_note"].startswith("confidence absente")


@pytest.mark.parametrize(
    "stated, read", [("0.85", 0.85), ("0,85", 0.85), ("high", 0.9), ("1.7", 1.0)]
)
def test_a_stated_confidence_is_read(stated, read):
    verdict = _verdict(confidence=stated)
    assert verdict["confidence"] == read
    assert "confidence_note" not in verdict


# -- the verdict is a field, not the prose around it --------------------------


def test_a_node_the_text_does_not_match_is_not_confirmed():
    verdict = _verdict(confidence="0.9", matches=False)
    assert verdict["confirmed"] is False
    assert verdict["reason"] == "la peur decide"


# -- the local name table against the taxonomy mirror -------------------------


def _taxonomy_rows() -> dict:
    with open(TAXONOMY, encoding="utf-8-sig", newline="") as handle:
        return {row["PK"]: row for row in csv.DictReader(handle)}


def test_the_local_table_keeps_the_names_the_mirror_carries():
    """PK 992 carries a plain name today; the previous copy erased it."""
    overrides = _upstream("utils.taxonomy_local_overrides")
    before = _taxonomy_rows()["992"]["nom_vulgarisé"]
    row = overrides.purge_row(dict(_taxonomy_rows()["992"]))
    assert before
    assert row["nom_vulgarisé"] == before


def test_no_local_entry_is_dead():
    """An alias equal to the mirror's own name renames nothing: it is stale."""
    overrides = _upstream("utils.taxonomy_local_overrides")
    rows = _taxonomy_rows()
    assert overrides.RENDER_ALIASES
    for pk, alias in overrides.RENDER_ALIASES.items():
        assert rows[str(pk)]["text_fr"] != alias, pk
    for pk, repaired in overrides.REGISTER_FIXES.items():
        assert rows[str(pk)]["desc_fr"] != repaired, pk


def test_the_funnel_reads_the_mirror_and_its_byte_order_mark():
    plugin_module = _load_plugin()
    plugin = plugin_module.FallacyWorkflowPlugin(
        master_kernel=MagicMock(),
        llm_service=MagicMock(),
        taxonomy_file_path=str(TAXONOMY),
    )
    assert TAXONOMY.read_bytes().startswith(b"\xef\xbb\xbf"), "the control"
    assert plugin.taxonomy_state == "loaded"
    assert plugin.taxonomy_navigator.get_node("992")["PK"] == "992"


# -- the modules the re-vendoring brings in -----------------------------------


def test_a_quote_is_located_through_the_citation_rule():
    window = _upstream("core.reading_window")
    text = "Avant. L’école — dit-on — n’a plus d’élèves. Après."
    assert window.locate_quote(text, "l'école") == text.index("L’école")
    assert window.locate_quote(text, "l'école […] d'élèves") == text.index("L’école")
    assert window.locate_quote(text, "l'hôpital") == -1


def _refusing(names):
    """An endpoint that refuses each name of ``names`` for the output ceiling."""
    seen = []

    async def call(settings):
        carried = "max_tokens" if settings.max_tokens else "max_completion_tokens"
        seen.append(carried)
        if carried in names:
            raise RuntimeError(f"Error code: 400 - Unsupported parameter: '{carried}'")
        return "ok"

    return call, seen


def test_a_refused_ceiling_name_is_answered_once():
    caps = _upstream("orchestration.invoke_callables")
    settings = SimpleNamespace(max_tokens=8192, max_completion_tokens=None)
    call, seen = _refusing({"max_tokens"})
    record = {}
    assert asyncio.run(caps.call_with_cap_refusal(call, settings, flipped=record)) == "ok"
    assert seen == ["max_tokens", "max_completion_tokens"]
    assert settings.max_completion_tokens == 8192
    assert record == {"field": "max_completion_tokens"}


def test_an_endpoint_refusing_both_names_is_not_retried_forever():
    caps = _upstream("orchestration.invoke_callables")
    settings = SimpleNamespace(max_tokens=8192, max_completion_tokens=None)
    call, seen = _refusing({"max_tokens", "max_completion_tokens"})
    with pytest.raises(RuntimeError, match="400"):
        asyncio.run(caps.call_with_cap_refusal(call, settings))
    assert len(seen) == 2


# -- the one adaptation that changes code (#20135) -------------------------------------


@pytest.mark.parametrize("model, sent", [("gpt-5.6-luna", True), ("gpt-4o", False)])
def test_the_tool_calls_name_a_reasoning_effort_for_the_56_family(
    model, sent, monkeypatch
):
    plugin_module = _load_plugin()
    built = []

    class _Settings(SimpleNamespace):
        def __init__(self, **kwargs):
            super().__init__(
                max_tokens=None, max_completion_tokens=None, extra_body=None, **kwargs
            )
            built.append(self)

    monkeypatch.setattr(plugin_module, "OpenAIChatPromptExecutionSettings", _Settings)
    monkeypatch.setattr(plugin_module, "Kernel", MagicMock())
    monkeypatch.setattr(plugin_module, "FunctionChoiceBehavior", MagicMock())
    plugin = plugin_module.FallacyWorkflowPlugin(
        master_kernel=MagicMock(),
        llm_service=SimpleNamespace(ai_model_id=model),
        taxonomy_data=[dict(LEAF)],
    )
    built.clear()
    _, settings = plugin._create_slave_kernel()
    assert built == [settings]
    assert settings.max_tokens == 8192
    assert settings.extra_body == ({"reasoning_effort": "none"} if sent else None)


# -- the copies are what their headers say ------------------------------------

_END_OF_HEADER = {
    "_exploration_plugin.py": "upstream source (LF line ends).\n",
    "_identification_models.py": None,
    "_plaintext_destination.py": None,
    "_quote_fidelity.py": None,
    "_reading_window.py": None,
    "_taxonomy_local_overrides.py": "upstream source (LF line ends).\n",
    "_taxonomy_name_lookup.py": None,
    "_taxonomy_navigator.py": None,
    "_taxonomy_tree.py": None,
    "_fallacy_workflow_plugin.py": "# upstream now.\n",
}
_VERBATIM_END = "(LF line ends). No CoursIA modification.\n"

#: The declared adaptations by copy: each site as it stands here, and what the
#: upstream has in its place.
_ADAPTATION_20135 = (
    (
        "from argumentation_lib._llm_settings import (  # CoursIA #20135\n"
        "    apply_reasoning_none_for_function_tools,\n"
        ")\n",
        "",
    ),
    (
        "        # CoursIA #20135 -- la famille 5.6 refuse les outils de fonction sans\n"
        "        # reasoning_effort explicite (400 sur /v1/chat/completions).\n"
        "        apply_reasoning_none_for_function_tools(\n"
        '            slave_settings, getattr(self.llm_service, "ai_model_id", None)\n'
        "        )\n",
        "",
    ),
)
#: One docstring line: the upstream names a script by a path of its own tree.
_ADAPTATION_33678 = (
    (
        "        ``census_confidence_readings_3776.py``, dans le dépôt EPITA (#3776,\n",
        "        ``scripts/" "diagnostics/census_confidence_readings_3776.py`` (#3776,\n",
    ),
)
#: One docstring line, in the taxonomy overrides copy: the upstream names
#: the taxonomy integrity guard by a path of its own tree, which this
#: repository does not have (#26793, lot code-comment).
_ADAPTATION_26793 = (
    (
        "(scripts/fallacy_detection/tests/test_argumentum_taxonomy_integrity.py) holds that\n",
        "(tests/unit/scripts/test_argumentum_taxonomy_integrity.py) holds that\n",
    ),
)
_ADAPTATIONS = {
    "_exploration_plugin.py": _ADAPTATION_33678,
    "_fallacy_workflow_plugin.py": _ADAPTATION_20135,
    "_taxonomy_local_overrides.py": _ADAPTATION_26793,
}


@pytest.mark.parametrize("name", sorted(_END_OF_HEADER))
def test_each_copy_hashes_to_the_upstream_blob_it_names(name):
    source = (LIB / name).read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
    header, marker, body = source.partition(_END_OF_HEADER[name] or _VERBATIM_END)
    assert marker, "the provenance header is not where it is expected"
    stated = header.split("# Upstream git blob: ", 1)[1].split(".", 1)[0]
    for ours, theirs in _ADAPTATIONS.get(name, ()):
        assert body.count(ours) == 1
        body = body.replace(ours, theirs)
    data = body.encode("utf-8")
    assert hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() == stated
