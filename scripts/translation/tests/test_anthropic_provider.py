#!/usr/bin/env python3
"""Tests du fournisseur Anthropic du moteur T3 (#35372, étape 1).

Sans réseau : ``urllib.request.urlopen`` est refusé pour tout le module et les
fonctions d'appel du moteur sont remplacées par des stubs. Couvre ce que
l'issue demande : clé lue dans l'environnement seulement, adresse explicite (la
variable ``ANTHROPIC_BASE_URL`` de l'environnement n'est jamais lue), modèle
``claude-haiku-5-5``, compteur de dépense (jetons entrée/sortie, coût USD) et
arrêt au plafond sur la passe unitaire. Le lot (dépôt, relève) est couvert par
``test_translate_batch.py`` ; les fabriques communes vivent dans
``_anthropic_fakes.py``.
"""
import ast
import json
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
TRANSLATION_DIR = HERE.parent
sys.path.insert(0, str(TRANSLATION_DIR))
sys.path.insert(0, str(HERE))

import anthropic_provider as ap  # noqa: E402
import translate_batch as tb  # noqa: E402
import translate_csv as t3  # noqa: E402
import translate_prompts as tp  # noqa: E402
import translate_rows as tr  # noqa: E402
from _anthropic_fakes import (  # noqa: E402
    FAKE_KEY, REPO_ROOT, SYSTEM_PROMPT, cli_argv, fake_urlopen, never, no_network, no_sleep,
    read, row, run_cli, stub_anthropic, user_prompt, write_csv,
)

# Modules que #35372 apporte ou dont il scinde translate_csv.py : lus comme du
# texte par les tests « aucun littéral » et « adresse explicite ».
MODULES = (ap, tb, t3, tp, tr)


@pytest.fixture(autouse=True)
def _no_network(monkeypatch):
    """Aucun test de ce module n'atteint le réseau : urlopen est refusé par défaut."""
    no_network(monkeypatch)


# --------------------------------------------------------------------------
# Clé, modèle, adresse — ce que #35372 exige du fournisseur
# --------------------------------------------------------------------------

def test_key_comes_from_env_only(monkeypatch):
    assert ap.anthropic_key() is None
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    assert ap.anthropic_key() == FAKE_KEY


def test_no_literal_key_default_in_source():
    # secrets-hygiene règle 1-3 : jamais os.getenv("KEY", "<littéral>")
    for module in MODULES:
        src = Path(module.__file__).read_text(encoding="utf-8")
        assert 'getenv("ANTHROPIC_API_KEY", "' not in src, module.__name__
        assert "sk-ant-" not in src, module.__name__


def test_default_model_is_haiku_5_5():
    # Processus séparé : la constante est lue à l'import, sans recharger le module des tests.
    env = {k: v for k, v in os.environ.items() if k != "TRANSLATE_MODEL_ANTHROPIC"}
    proc = subprocess.run(
        [sys.executable, "-c", "import anthropic_provider as ap; print(ap.DEFAULT_MODEL)"],
        cwd=str(TRANSLATION_DIR), env=env, capture_output=True, text=True,
        encoding="utf-8", errors="replace", timeout=120, check=True)
    assert proc.stdout.strip() == "claude-haiku-5-5"


def test_base_url_constant_is_explicit():
    assert ap.ANTHROPIC_BASE_URL == "https://api.anthropic.com"


def test_environment_base_url_is_never_read():
    """L'adresse vient de la constante seule : aucun module ne la lit dans l'environnement."""
    pattern = re.compile(r"""(getenv|environ\.get|environ)\(?[\[\s]*["']ANTHROPIC_BASE_URL["']""")
    for module in MODULES:
        src = Path(module.__file__).read_text(encoding="utf-8")
        assert pattern.search(src) is None, module.__name__


def test_env_base_url_is_never_used_on_messages(monkeypatch):
    monkeypatch.setenv("ANTHROPIC_BASE_URL", "https://ailleurs.example.com")
    calls = fake_urlopen(monkeypatch, [json.dumps({
        "content": [{"type": "text", "text": "hello"}], "stop_reason": "end_turn",
        "usage": {"input_tokens": 3, "output_tokens": 1}})])
    text, _dt, usage = ap.call_messages("sys", "user", "m", "k", 100)
    assert text == "hello"
    assert usage == {"input_tokens": 3, "output_tokens": 1, "stop_reason": "end_turn"}
    assert calls[0]["url"] == "https://api.anthropic.com/v1/messages"
    assert calls[0]["method"] == "POST"
    assert calls[0]["data"] == {"model": "m", "max_tokens": 100, "system": "sys",
                                "messages": [{"role": "user", "content": "user"}]}
    assert calls[0]["headers"]["x-api-key"] == "k"
    assert calls[0]["headers"]["anthropic-version"] == "2023-06-01"


# --------------------------------------------------------------------------
# Batch : dépôt, état, résultats — sur la base explicite, jamais results_url
# --------------------------------------------------------------------------

def test_batch_endpoints_use_explicit_base_and_parse(monkeypatch):
    monkeypatch.setenv("ANTHROPIC_BASE_URL", "https://ailleurs.example.com")
    lignes = "\n".join([
        json.dumps({"custom_id": "c0-en", "result": {"type": "succeeded", "message": {
            "content": [{"type": "text", "text": "hello"}], "stop_reason": "end_turn",
            "usage": {"input_tokens": 10, "output_tokens": 4}}}}),
        json.dumps({"custom_id": "c1-en",
                    "result": {"type": "errored", "error": {"type": "overloaded_error"}}}),
    ])
    calls = fake_urlopen(monkeypatch, [
        json.dumps({"id": "lot_1", "processing_status": "in_progress"}),
        json.dumps({"id": "lot_1", "processing_status": "ended",
                    "request_counts": {"processing": 0, "succeeded": 1, "errored": 1},
                    "results_url": "https://ailleurs.example.com/results"}),
        lignes,
    ])
    lot = ap.create_batch([{"custom_id": "c0-en", "params": {}}], "k")
    assert lot["id"] == "lot_1"
    assert calls[0]["url"] == "https://api.anthropic.com/v1/messages/batches"
    assert calls[0]["method"] == "POST"
    assert calls[0]["data"] == {"requests": [{"custom_id": "c0-en", "params": {}}]}
    etat = ap.get_batch("lot_1", "k")
    assert ap.batch_ended(etat) is True
    assert calls[1]["url"] == "https://api.anthropic.com/v1/messages/batches/lot_1"
    assert calls[1]["method"] == "GET"
    assert calls[1]["data"] is None
    lus = ap.fetch_batch_results("lot_1", "k")
    assert len(lus) == 2
    # la relève ne suit jamais results_url du lot : URL reconstruite sur la base explicite
    assert calls[2]["url"] == "https://api.anthropic.com/v1/messages/batches/lot_1/results"
    assert ap.result_text_and_usage(lus[0]) == (
        "c0-en", "hello", {"input_tokens": 10, "output_tokens": 4, "stop_reason": "end_turn"})
    assert ap.result_text_and_usage(lus[1]) == ("c1-en", None, {})
    assert ap.result_error_type(lus[0]) is None
    assert ap.result_error_type(lus[1]) == "overloaded_error"
    assert ap.batch_ended({"processing_status": "in_progress"}) is False


# --------------------------------------------------------------------------
# Compteur de dépense : jetons, coût, remise lot, plafond
# --------------------------------------------------------------------------

def test_cost_usd_applies_batch_discount():
    assert ap.cost_usd(1_000_000, 0, 1.0, 5.0) == pytest.approx(1.0)
    assert ap.cost_usd(0, 1_000_000, 1.0, 5.0) == pytest.approx(5.0)
    assert ap.cost_usd(1_000_000, 1_000_000, 1.0, 5.0) == pytest.approx(6.0)
    assert ap.cost_usd(1_000_000, 1_000_000, 1.0, 5.0, batch=True) == pytest.approx(3.0)


@pytest.mark.parametrize("tokens, expected", [(100_000, 0.01), (100_001, 0.0500005)])
def test_haiku_55_long_context_boundary(tokens, expected):
    spend = ap.new_spend()
    ap.record_usage(spend, {"input_tokens": tokens}, 0.1, 0.5,
                    model="claude-haiku-5-5", default_in=True, default_out=True)
    assert spend["cost_usd"] == pytest.approx(expected)


def test_small_costs_accumulate_without_per_call_rounding(tmp_path):
    path = tmp_path / "spend.json"
    spend = ap.new_spend()
    for _ in range(10):
        ap.record_usage(spend, {"input_tokens": 1}, 0.1, 0.5)
        ap.save_spend(str(path), spend)
        spend = ap.load_spend(str(path))
    assert spend["cost_usd"] == pytest.approx(0.000001, rel=1e-12)
    assert ap.cap_reached(spend, 0.0000009)


def test_haiku_55_batch_long_context_and_cache():
    spend = ap.new_spend()
    usage = {"input_tokens": 90_000, "cache_read_input_tokens": 10_001,
             "output_tokens": 1_000}
    ap.record_usage(spend, usage, 0.1, 0.5, batch=True, model="claude-haiku-5-5",
                    default_in=True, default_out=True)
    assert spend["input_tokens"] == 100_001
    expected = 0.5 * (90_000 * 0.5 + 10_001 * 0.05 + 1_000 * 2.5) / 1_000_000
    assert spend["cost_usd"] == pytest.approx(expected, abs=1e-6)


def test_haiku_custom_prices_remain_explicit():
    spend = ap.new_spend()
    ap.record_usage(spend, {"input_tokens": 200_000}, 2.0, 10.0,
                    model="claude-haiku-5-5")
    assert spend["cost_usd"] == pytest.approx(0.4)


def test_pricing_requires_explicit_rates_for_other_models():
    with pytest.raises(ValueError, match="non tarifé"):
        ap.resolve_prices("claude-autre", None, None)
    with pytest.raises(ValueError, match="non tarifé"):
        ap.resolve_prices("claude-autre", 2.0, None)
    assert ap.resolve_prices("claude-autre", 2.0, 10.0) == (2.0, 10.0, False, False)
    with pytest.raises(ValueError, match="tarifs Anthropic invalides"):
        ap.resolve_prices("claude-autre", 0.0, 10.0)


def test_haiku_partial_override_keeps_other_long_rate():
    price_in, price_out, default_in, default_out = ap.resolve_prices(
        "claude-haiku-5-5", 0.2, None)
    spend = ap.new_spend()
    ap.record_usage(spend, {"input_tokens": 200_000, "output_tokens": 100_000},
                    price_in, price_out, model="claude-haiku-5-5",
                    default_in=default_in, default_out=default_out)
    assert spend["cost_usd"] == pytest.approx(0.29)


def test_spend_ledger_roundtrip_and_cap(tmp_path):
    spend_file = tmp_path / "depense.json"
    spend = ap.load_spend(str(spend_file))  # fichier absent : compteur neuf
    assert spend == {"calls": 0, "input_tokens": 0, "output_tokens": 0, "cost_usd": 0.0}
    ap.record_usage(spend, {"input_tokens": 200_000, "output_tokens": 100_000}, 1.0, 5.0)
    assert spend["calls"] == 1
    assert spend["input_tokens"] == 200_000 and spend["output_tokens"] == 100_000
    assert spend["cost_usd"] == pytest.approx(0.7)  # 0,2 USD d'entrée + 0,5 USD de sortie
    ap.save_spend(str(spend_file), spend)
    assert ap.load_spend(str(spend_file))["cost_usd"] == pytest.approx(0.7)
    assert ap.cap_reached(spend, 1.0) is False
    assert ap.cap_reached(spend, 0.7) is True
    assert ap.cap_reached(spend, None) is False
    (tmp_path / "casse.json").write_text("{", encoding="utf-8")
    with pytest.raises(ValueError, match="illisible"):
        ap.load_spend(str(tmp_path / "casse.json"))


def test_spend_ledger_preserves_unknown_fields(tmp_path):
    path = tmp_path / "spend.json"
    original = {**ap.new_spend(), "metadata": {"origin": "external"}}
    path.write_text(json.dumps(original), encoding="utf-8")
    spend = ap.load_spend(str(path))
    ap.record_usage(spend, {"input_tokens": 100}, 0.1, 0.5)
    ap.save_spend(str(path), spend)
    assert read(path)["metadata"] == original["metadata"]


def test_spend_write_failure_preserves_previous_ledger(monkeypatch, tmp_path):
    path = tmp_path / "spend.json"
    ap.save_spend(str(path), ap.new_spend())
    before = path.read_bytes()
    def fail_replace(source, destination):
        raise OSError("remplacement impossible")
    monkeypatch.setattr(ap.os, "replace", fail_replace)
    with pytest.raises(OSError, match="remplacement impossible"):
        ap.save_spend(str(path), {**ap.new_spend(), "calls": 1})
    assert path.read_bytes() == before
    assert list(tmp_path.iterdir()) == [path]


def test_spend_ledger_keeps_billed_batches_and_ignores_wrong_types(tmp_path):
    spend_file = tmp_path / "depense.json"
    spend = ap.load_spend(str(spend_file))
    assert ap.batch_billed(spend, "lot_1") is False
    ap.mark_batch_billed(spend, "lot_1")
    ap.mark_batch_billed(spend, "lot_1")
    ap.save_spend(str(spend_file), spend)
    reloaded = ap.load_spend(str(spend_file))
    assert reloaded["billed_batches"] == ["lot_1"]
    assert ap.batch_billed(reloaded, "lot_1") is True
    assert ap.batch_billed(reloaded, "lot_2") is False
    (tmp_path / "mauvais.json").write_text(
        json.dumps({**ap.new_spend(), "billed_batches": "lot_1"}), encoding="utf-8")
    with pytest.raises(ValueError, match="billed_batches"):
        ap.load_spend(str(tmp_path / "mauvais.json"))


def test_spend_and_batch_state_files_are_gitignored():
    """Les fichiers par défaut tombent à côté du CSV du dépôt : jamais committés."""
    for name in ("translations/serie/x.csv.spend.json",
                 "translations/serie/x.csv.batch-state.json"):
        proc = subprocess.run(["git", "check-ignore", "-q", "--no-index", name],
                              cwd=str(REPO_ROOT), capture_output=True, text=True,
                              encoding="utf-8", errors="replace")
        assert proc.returncode == 0, f"{name} n'est pas ignoré par .gitignore"


# --------------------------------------------------------------------------
# Consignes : la passe unitaire et le lot envoient mot pour mot la même demande
# --------------------------------------------------------------------------

def test_markdown_messages_are_the_original_ones():
    fr = "# Titre\n\nDu texte **fort**.\n"
    for lang, name in (("en", "English"), ("ru", "Russian"), ("zh", "Chinese (Simplified)")):
        assert tp.LANG_NAMES[lang] == name
        assert tp.markdown_messages(fr, lang) == (SYSTEM_PROMPT, user_prompt(name, fr))
    assert set(tp.LANG_NAMES) == set(t3.TARGETS)


def test_max_tokens_for_keeps_the_original_rule():
    for size in (0, 500, 4_000, 30_000):
        fr = "x" * size
        expected = max(1500, min(8000, int(len(fr) / 4 * 1.6) + 800))
        assert tp.max_tokens_for(fr) == expected
    assert tp.max_tokens_for("x" * 30_000) == 8000      # plafond
    assert tp.max_tokens_for("") == 1500                # plancher
    assert tp.max_tokens_for("x" * 4000, cell_type="code") == 4000
    assert tp.max_tokens_for("x" * 30000, cell_type="code") == 8000


def test_code_budget_matches_batch_and_both_unit_providers(monkeypatch):
    fr = "# " + "x" * 3998
    captured = []
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(t3, "call_messages", lambda system, user, model, key, budget, *args:
                        captured.append(budget))
    monkeypatch.setattr(t3, "call_chat", lambda messages, model, key, base_url, budget:
                        captured.append(budget))
    t3.translate_markdown_anthropic(fr, "en", cell_type="code")
    t3.translate_markdown(fr, "en", "model", "key", "url", cell_type="code")
    params = tb.build_batch_requests([row("c1", text_fr=fr, cell_type="code")],
                                     [(0, "en")])[0]["params"]
    assert captured == [4000, 4000]
    assert params["max_tokens"] == 4000


def test_batch_and_unit_call_send_the_identical_request(monkeypatch):
    fr = "# Titre\n\nDu texte.\n\n```python\nx = 1\n```\n"
    seen = {}
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)

    def _capture(system, user, model, key, max_tokens, base_url=None, timeout=240):
        seen.update(system=system, user=user, max_tokens=max_tokens, model=model,
                    base_url=base_url, key=key)
        return "ok", 0.0, {"input_tokens": 1, "output_tokens": 1, "stop_reason": "end_turn"}

    monkeypatch.setattr(t3, "call_messages", _capture)
    t3.translate_markdown_anthropic(fr, "ru")
    params = tb.build_batch_requests([row("c1", text_fr=fr)], [(0, "ru")])[0]["params"]
    assert params["system"] == seen["system"]
    assert params["messages"] == [{"role": "user", "content": seen["user"]}]
    assert params["max_tokens"] == seen["max_tokens"] == tp.max_tokens_for(fr)
    assert params["model"] == seen["model"] == ap.DEFAULT_MODEL
    assert seen["base_url"] == "https://api.anthropic.com" and seen["key"] == FAKE_KEY


def test_leaf_modules_do_not_depend_on_the_cli():
    """translate_prompts et translate_rows sont des feuilles : aucun cycle d'import."""
    for module in (tp, tr):
        tree = ast.parse(Path(module.__file__).read_text(encoding="utf-8"))
        imported = {alias.name for node in ast.walk(tree)
                    if isinstance(node, ast.Import) for alias in node.names}
        imported |= {node.module for node in ast.walk(tree) if isinstance(node, ast.ImportFrom)}
        assert imported <= {"__future__", "csv", "hashlib"}, imported


def test_translate_csv_reexports_the_row_contract_and_lang_names():
    # Même API publique qu'avant la sortie des modules : mêmes objets, pas des copies.
    assert t3.cell_hash is tr.cell_hash and t3.normalize is tr.normalize
    assert t3.load_csv is tr.load_csv and t3.write_csv is tr.write_csv
    assert t3.CSV_COLUMNS is tr.CSV_COLUMNS and t3.VERBATIM_POLICY == tr.VERBATIM_POLICY
    assert t3.verbatim_copies is tr.verbatim_copies
    assert t3.LANG_NAMES is tp.LANG_NAMES
    assert t3.markdown_messages is tp.markdown_messages and t3.max_tokens_for is tp.max_tokens_for


# --------------------------------------------------------------------------
# Moteur, appel unitaire : Messages API + compteur + plafond
# --------------------------------------------------------------------------

def test_cost_cap_requires_spend_file_before_any_call(monkeypatch, tmp_path):
    monkeypatch.setattr(t3, "translate_markdown_anthropic", never("aucun appel attendu"))
    monkeypatch.setattr(tb, "create_batch", never("aucun lot attendu"))
    rows = [row("c1", text_fr="bonjour")]
    with pytest.raises(ValueError, match="fichier de dépense"):
        t3.run_translations(rows, ["en"], False, str(tmp_path / "out.csv"), False,
                            provider="anthropic", max_cost_usd=1)
    with pytest.raises(ValueError, match="fichier de dépense"):
        tb.batch_submit(rows, [(0, "en")], str(tmp_path / "lot.json"),
                        key=FAKE_KEY, max_cost_usd=1)
    assert not (tmp_path / "lot.json").exists()


def test_run_translations_anthropic_raises_without_key(tmp_path):
    with pytest.raises(ValueError, match="ANTHROPIC_API_KEY"):
        t3.run_translations([row("c1", text_fr="x")], ["en"], False,
                            str(tmp_path / "o.csv"), False, provider="anthropic")


def test_run_translations_rejects_unknown_price_before_call(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    calls = []
    monkeypatch.setattr(t3, "translate_markdown_anthropic", stub_anthropic(calls))
    with pytest.raises(ValueError, match="non tarifé"):
        t3.run_translations([row("c1", text_fr="bonjour")], ["en"], False,
                            str(tmp_path / "o.csv"), False, provider="anthropic",
                            model="claude-autre", spend_file=str(tmp_path / "spend.json"))
    assert calls == []


def test_run_translations_anthropic_writes_hash_and_spend(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    calls = []
    monkeypatch.setattr(t3, "translate_markdown_anthropic", stub_anthropic(calls))
    spend_file = str(tmp_path / "depense.json")
    rows = [row("c1", text_fr="bonjour", src_hash="abc")]
    done, fails = t3.run_translations(rows, ["en"], False, str(tmp_path / "o.csv"), False,
                                      provider="anthropic", spend_file=spend_file)
    assert done == 1 and fails == 0
    assert rows[0]["text_en"] == "[en] bonjour"
    assert rows[0]["hash_en"] == t3.cell_hash("[en] bonjour")
    assert rows[0]["src_hash_en"] == "abc"
    assert calls == [("en", t3.ANTHROPIC_DEFAULT_MODEL, "https://api.anthropic.com")]
    spend = read(spend_file)
    assert spend["calls"] == 1
    assert spend["input_tokens"] == 100 and spend["output_tokens"] == 50
    assert spend["cost_usd"] == pytest.approx(0.000035)  # 100 x 0,10 + 50 x 0,50 USD/M
    # reprise : la cellule traduite n'est plus à payer
    assert list(t3.translation_plan(rows, ["en"])) == []


@pytest.mark.parametrize("usage", [
    {"stop_reason": "end_turn"},
    {"input_tokens": 10, "output_tokens": {"x": 1}, "stop_reason": "end_turn"},
    {"input_tokens": 10, "output_tokens": 1.9, "stop_reason": "end_turn"},
])
def test_missing_usage_stops_before_next_paid_call(monkeypatch, tmp_path, usage):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    calls = []
    def incomplete_usage(*args, **kwargs):
        calls.append(1)
        return "hello", 0.01, usage
    monkeypatch.setattr(t3, "translate_markdown_anthropic", incomplete_usage)
    rows = [row("c1", text_fr="un"), row("c2", text_fr="deux")]
    with pytest.raises(t3.SpendPersistenceError, match="facturée"):
        t3.run_translations(rows, ["en"], False, str(tmp_path / "out.csv"), False,
                            provider="anthropic", spend_file=str(tmp_path / "spend.json"))
    assert len(calls) == 1
    assert not (tmp_path / "spend.json").exists()


def test_spend_write_failure_stops_before_next_paid_call(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    calls = []
    monkeypatch.setattr(t3, "translate_markdown_anthropic", stub_anthropic(calls))
    def fail_save(path, spend):
        raise OSError("disque indisponible")
    monkeypatch.setattr(t3, "save_spend", fail_save)
    rows = [row("c1", text_fr="un"), row("c2", text_fr="deux")]
    with pytest.raises(t3.SpendPersistenceError, match="facturée"):
        t3.run_translations(rows, ["en"], False, str(tmp_path / "out.csv"), False,
                            provider="anthropic", spend_file=str(tmp_path / "spend.json"))
    assert len(calls) == 1
    assert all(not r["text_en"] for r in rows)


def test_run_translations_anthropic_honors_model_and_price(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    calls = []
    monkeypatch.setattr(t3, "translate_markdown_anthropic", stub_anthropic(calls))
    spend_file = str(tmp_path / "depense.json")
    t3.run_translations([row("c1", text_fr="bonjour")], ["en"], False,
                        str(tmp_path / "o.csv"), False, provider="anthropic",
                        model="claude-autre", spend_file=spend_file,
                        price_in=2.0, price_out=10.0)
    assert calls[0][1] == "claude-autre"
    assert read(spend_file)["cost_usd"] == pytest.approx(0.0007)  # barème doublé


def test_run_translations_anthropic_stops_at_cost_cap(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    no_sleep(monkeypatch)
    calls = []
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        stub_anthropic(calls, usage=(4_000_000, 0)))
    spend_file = str(tmp_path / "depense.json")
    rows = [row("c1", text_fr="premier"), row("c2", text_fr="deuxieme")]
    done, fails = t3.run_translations(rows, ["en"], False, str(tmp_path / "o.csv"), False,
                                      provider="anthropic", spend_file=spend_file,
                                      max_cost_usd=1.0)
    assert done == 1 and fails == 0      # le premier appel suffit à dépasser 1 USD
    assert len(calls) == 1               # la passe s'arrête : deuxième cellule non envoyée
    assert rows[1]["text_en"] == ""
    assert read(spend_file)["cost_usd"] == pytest.approx(2.0)


def test_run_translations_anthropic_refuses_when_cap_already_reached(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    spend_file = str(tmp_path / "depense.json")
    ap.save_spend(spend_file, {"calls": 1, "input_tokens": 2_000_000, "output_tokens": 0,
                               "cost_usd": 2.0})
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        never("plafond déjà atteint : aucun appel ne doit partir"))
    done, fails = t3.run_translations([row("c1", text_fr="x")], ["en"], False,
                                      str(tmp_path / "o.csv"), False, provider="anthropic",
                                      spend_file=spend_file, max_cost_usd=1.0)
    assert done == 0 and fails == 0


@pytest.mark.parametrize("stop, body", [
    ("max_tokens", "texte coupé net"),   # réponse tronquée : consommée, jamais posée
    ("refusal", "texte refusé"),
    ("end_turn", "   "),                 # réponse vide
])
def test_run_translations_anthropic_never_keeps_an_incomplete_answer(
        monkeypatch, tmp_path, stop, body):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    no_sleep(monkeypatch)
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        stub_anthropic([], usage=(100, 50), stop=stop, text=body))
    spend_file = str(tmp_path / "depense.json")
    rows = [row("c1", text_fr="bonjour", src_hash="abc")]
    done, fails = t3.run_translations(rows, ["en"], False, str(tmp_path / "o.csv"), False,
                                      provider="anthropic", spend_file=spend_file)
    assert done == 0 and fails == 1
    assert rows[0]["text_en"] == "" and rows[0]["hash_en"] == "" and rows[0]["src_hash_en"] == ""
    assert t3.load_csv(str(tmp_path / "o.csv"))[0]["text_en"] == ""
    # les jetons ont été consommés : ils sont facturés quand même
    assert read(spend_file)["calls"] == 1


def test_run_translations_refuses_a_cost_cap_on_the_openai_path(tmp_path):
    with pytest.raises(ValueError, match="max_cost_usd"):
        t3.run_translations([row("c1", text_fr="x")], ["en"], False,
                            str(tmp_path / "o.csv"), False, max_cost_usd=1.0)


def test_run_translations_openai_path_is_untouched(monkeypatch, tmp_path):
    monkeypatch.setenv("OPENAI_API_KEY", FAKE_KEY)
    monkeypatch.delenv("OPENROUTER_API_KEY", raising=False)
    no_sleep(monkeypatch)
    calls = []

    def _capture(messages, model, key, base_url, max_tokens, **kw):
        calls.append(messages)
        return "[en] bonjour", 0.01, 0

    monkeypatch.setattr(t3, "call_chat", _capture)
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        never("la voie OpenAI ne passe jamais par Anthropic"))
    rows = [row("c1", text_fr="bonjour")]
    done, fails = t3.run_translations(rows, ["en"], False, str(tmp_path / "o.csv"), False)
    assert done == 1 and fails == 0
    assert rows[0]["text_en"] == "[en] bonjour"
    assert calls == [[{"role": "system", "content": SYSTEM_PROMPT},
                      {"role": "user", "content": user_prompt("English", "bonjour")}]]
    assert sorted(p.name for p in tmp_path.iterdir()) == ["o.csv"]  # pas de compteur


# --------------------------------------------------------------------------
# CLI, en processus réel
# --------------------------------------------------------------------------

def test_cli_help_lists_the_provider_and_batch_options(tmp_path):
    proc = run_cli(["--help"], cwd=tmp_path)
    assert proc.returncode == 0, proc.stderr
    for option in ("--provider", "--batch", "--batch-state", "--spend-file",
                   "--max-cost-usd", "--price-in", "--price-out"):
        assert option in proc.stdout, option


# --------------------------------------------------------------------------
# main(), passe unitaire Anthropic : même gate que la voie OpenAI
# --------------------------------------------------------------------------

def test_main_anthropic_unit_pass_without_apply_makes_no_call(tmp_path, monkeypatch, capsys):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="un")])
    original = csv_path.read_bytes()
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(t3, "ENABLED", True)
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        never("sans --apply : aucun appel au modèle"))
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--lang", "en", "--provider", "anthropic"))
    assert t3.main() == 0
    assert csv_path.read_bytes() == original
    assert "[dry-run]" in capsys.readouterr().err


def test_main_anthropic_unit_pass_is_gated_without_enabled(tmp_path, monkeypatch, capsys):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="un")])
    original = csv_path.read_bytes()
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(t3, "ENABLED", False)
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        never("TRANSLATE_ENABLED inactif : aucun appel au modèle"))
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--lang", "en", "--apply",
                                              "--provider", "anthropic"))
    assert t3.main() == 0
    assert csv_path.read_bytes() == original
    err = capsys.readouterr().err
    assert "GATED" in err and "ANTHROPIC_API_KEY" in err


def test_main_anthropic_unit_pass_writes_the_csv_and_the_spend_file(tmp_path, monkeypatch):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="un", src_hash="h1")])
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    no_sleep(monkeypatch)
    monkeypatch.setattr(t3, "ENABLED", True)
    calls = []
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        stub_anthropic(calls, usage=(1_000_000, 100_000)))
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--lang", "en", "--apply",
                                              "--provider", "anthropic"))
    assert t3.main() == 0
    assert calls == [("en", ap.DEFAULT_MODEL, "https://api.anthropic.com")]
    table = t3.load_csv(str(csv_path))
    assert table[0]["text_en"] == "[en] un" and table[0]["src_hash_en"] == "h1"
    assert read(str(csv_path) + ".spend.json")["cost_usd"] == pytest.approx(0.75)


def test_main_anthropic_unit_pass_stops_at_the_cap(tmp_path, monkeypatch):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="un"),
                                                row("c2", text_fr="deux"),
                                                row("c3", text_fr="trois")])
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    no_sleep(monkeypatch)
    monkeypatch.setattr(t3, "ENABLED", True)
    calls = []
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        stub_anthropic(calls, usage=(1_000_000, 100_000)))
    spend = tmp_path / "depense.json"
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--lang", "en", "--apply",
                                              "--provider", "anthropic", "--max-cost-usd", "1",
                                              "--spend-file", str(spend)))
    assert t3.main() == 0
    # 0,75 USD après la première cellule ; 1,50 USD après la seconde.
    assert len(calls) == 2               # la troisième cellule ne part pas
    assert [r["text_en"] for r in t3.load_csv(str(csv_path))] == ["[en] un", "[en] deux", ""]
    assert read(spend)["cost_usd"] == pytest.approx(1.5)
