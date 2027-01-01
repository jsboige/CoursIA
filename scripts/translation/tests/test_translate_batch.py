#!/usr/bin/env python3
"""Tests du lot API Batch du moteur T3 (#35372, étape 1) : dépôt, relève, CLI.

Sans réseau : ``urllib.request.urlopen`` est refusé pour tout le module et les
fonctions d'appel du moteur sont remplacées par des stubs. Couvre ce que
l'issue demande : le moteur dépose un lot, s'arrête, puis relève les résultats
sans déposer un nouveau lot ; déposer est un appel payant et passe par la même gate que
la passe unitaire ; le plafond de dépense interdit un nouveau lot. Les
fabriques communes vivent dans ``_anthropic_fakes.py``.
"""
import csv
import json
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))

import anthropic_provider as ap  # noqa: E402
import translate_batch as tb  # noqa: E402
import translate_csv as t3  # noqa: E402
from _anthropic_fakes import (  # noqa: E402
    FAKE_KEY, SYSTEM_PROMPT, cli_argv, ended_lot, ko_result, lot_request, lot_state, never,
    no_network, ok_result, read, row, run_cli, write_csv,
)


@pytest.fixture(autouse=True)
def _no_network(monkeypatch):
    """Aucun test de ce module n'atteint le réseau : urlopen est refusé par défaut."""
    no_network(monkeypatch)


# --------------------------------------------------------------------------
# Lot : dépôt
# --------------------------------------------------------------------------


def submitted_request(idx, lang, cell_id, src_hash, text):
    """État déposé pour une cible initialement vide."""
    return lot_request(idx, lang, cell_id, src_hash) | {
        "source_snapshot": tb.hashlib.sha256(text.encode("utf-8")).hexdigest(),
        "target_snapshot": tb.target_snapshot({}, lang),
    }

def test_build_batch_requests_one_per_cell_and_lang():
    rows = [row("c1", text_fr="premier"), row("c2", text_fr="deuxieme")]
    reqs = tb.build_batch_requests(rows, [(0, "en"), (1, "ru")])
    assert [r["custom_id"] for r in reqs] == ["c0-en", "c1-ru"]
    assert {r["params"]["model"] for r in reqs} == {ap.DEFAULT_MODEL}
    assert reqs[0]["params"]["max_tokens"] == 1500  # plancher
    assert reqs[0]["params"]["system"] == SYSTEM_PROMPT
    assert "FRENCH MARKDOWN TO TRANSLATE:\npremier" in reqs[0]["params"]["messages"][0]["content"]
    assert "into Russian." in reqs[1]["params"]["messages"][0]["content"]
    assert tb.build_batch_requests(rows, [(0, "en")], model="claude-autre")[0]["params"][
        "model"] == "claude-autre"


@pytest.mark.parametrize("idx", [-1, 1, True, "0"])
def test_submit_rejects_invalid_row_index_before_state_or_request(monkeypatch, tmp_path, idx):
    monkeypatch.setattr(tb, "create_batch", never("aucun dépôt ne doit partir"))
    state = tmp_path / "lot.json"
    with pytest.raises(ValueError, match="indice de ligne invalide"):
        tb.submit_batch([row("c1")], [(idx, "en")], str(state), FAKE_KEY)
    assert not state.exists()


def test_submit_rejects_duplicate_plan_before_writing_state_or_network(monkeypatch, tmp_path):
    monkeypatch.setattr(tb, "create_batch", never("aucun dépôt en cas de doublon"))
    state = tmp_path / "lot.json"
    with pytest.raises(ValueError, match="dupliqu"):
        tb.submit_batch([row("c1", text_fr="bonjour", src_hash=t3.cell_hash("bonjour"))],
                        [(0, "en"), (0, "en")], str(state), FAKE_KEY)
    assert not state.exists()


def test_submit_rejects_ambiguous_cell_identity_before_network(monkeypatch, tmp_path):
    monkeypatch.setattr(tb, "create_batch", never("aucun dépôt pour une cellule ambiguë"))
    state = tmp_path / "lot.json"
    rows = [row("c1", src_hash="h1"), row("c1", src_hash="h2")]
    with pytest.raises(ValueError, match="identité dupliquée"):
        tb.submit_batch(rows, [(0, "en")], str(state), FAKE_KEY)
    assert not state.exists()


@pytest.mark.parametrize("lang", [None, "", 42])
def test_submit_rejects_invalid_language_before_writing_state_or_network(monkeypatch, tmp_path, lang):
    monkeypatch.setattr(tb, "create_batch", never("aucun dépôt sans langue valide"))
    state = tmp_path / "lot.json"
    with pytest.raises(ValueError, match="langue invalide"):
        tb.submit_batch([row("c1")], [(0, lang)], str(state), FAKE_KEY)
    assert not state.exists()


@pytest.mark.parametrize("requests", [None, "invalid", {}])
def test_incomplete_request_list_refused_before_network(monkeypatch, tmp_path, requests):
    state = tmp_path / "lot.json"
    state.write_text(json.dumps({"batch_id": "lot_42", "requests": requests}), encoding="utf-8")
    original = state.read_bytes()
    output = tmp_path / "out.csv"
    monkeypatch.setattr(tb, "get_batch", never("aucun accès sans liste de requêtes"))
    with pytest.raises(ValueError, match="sans liste de requêtes"):
        tb.fetch_collected(str(state), FAKE_KEY)
    with pytest.raises(ValueError, match="sans liste de requêtes"):
        tb.batch_collect([row("c1")], str(state), str(output), key=FAKE_KEY)
    assert state.read_bytes() == original
    assert not output.exists()


@pytest.mark.parametrize("requests", [[None], [{}], [{"custom_id": ""}],
                                      [{"custom_id": "c0-en", "lang": "en"},
                                       {"custom_id": "c0-en", "lang": "en"}]])
def test_invalid_request_identifiers_refused_before_network(monkeypatch, tmp_path, requests):
    state = tmp_path / "lot.json"
    state.write_text(json.dumps({"batch_id": "lot_42", "requests": requests}), encoding="utf-8")
    original = state.read_bytes()
    output = tmp_path / "out.csv"
    monkeypatch.setattr(tb, "get_batch", never("aucun accès pour un état invalide"))
    with pytest.raises(ValueError, match="identifiant"):
        tb.fetch_collected(str(state), FAKE_KEY)
    with pytest.raises(ValueError, match="identifiant"):
        tb.batch_collect([row("c1")], str(state), str(output), key=FAKE_KEY)
    assert state.read_bytes() == original
    assert not output.exists()


@pytest.mark.parametrize("language", [None, "", 42])
def test_missing_request_language_refused_before_network(monkeypatch, tmp_path, language):
    state = tmp_path / "lot.json"
    state.write_text(json.dumps({"batch_id": "lot_42", "requests": [
        {"custom_id": "c0-en", "lang": language}]}), encoding="utf-8")
    original = state.read_bytes()
    output = tmp_path / "out.csv"
    monkeypatch.setattr(tb, "get_batch", never("aucun accès pour un état invalide"))
    with pytest.raises(ValueError, match="langue valide"):
        tb.fetch_collected(str(state), FAKE_KEY)
    with pytest.raises(ValueError, match="langue valide"):
        tb.batch_collect([row("c1")], str(state), str(output), key=FAKE_KEY)
    assert state.read_bytes() == original
    assert not output.exists()


def test_batch_submit_writes_state_and_mapping(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    state_path = tmp_path / "lot.json"
    seen = {}

    def _fake_create(requests, key, base_url):
        seen.update(requests=requests, key=key, base_url=base_url, during=read(state_path))
        return {"id": "lot_42", "processing_status": "in_progress"}

    monkeypatch.setattr(tb, "create_batch", _fake_create)
    rows = [row("c1", text_fr="premier", src_hash=t3.cell_hash("premier")),
            row("c2", text_fr="deuxieme", src_hash=t3.cell_hash("deuxieme"))]
    lot = tb.batch_submit(rows, [(0, "en"), (1, "en")], str(state_path),
                          spend_file=str(tmp_path / "depense.json"))
    assert lot["id"] == "lot_42"
    assert seen["key"] == FAKE_KEY
    assert seen["base_url"] == "https://api.anthropic.com"
    assert [r["custom_id"] for r in seen["requests"]] == ["c0-en", "c1-en"]
    # l'etat d'intention est deja sur disque quand l'appel payant part
    assert seen["during"]["status"] == "submitting" and "batch_id" not in seen["during"]
    state = read(state_path)
    assert state["batch_id"] == "lot_42" and state["count"] == 2
    assert state["model"] == ap.DEFAULT_MODEL and state["collected"] is False
    assert state["status"] == "submitted" and state["price_basis"] == "assumed"
    assert state["price_default_in"] is True and state["price_default_out"] is True
    assert state["requests"] == [submitted_request(0, "en", "c1", t3.cell_hash("premier"), "premier"),
                                 submitted_request(1, "en", "c2", t3.cell_hash("deuxieme"), "deuxieme")]
    # L'état contient des identifiants et une empreinte, pas le texte de la source.
    assert "premier" not in state_path.read_text(encoding="utf-8")
    assert not (tmp_path / "depense.json").exists()  # rien n'est facturé au dépôt


def test_submit_unknown_model_requires_prices_before_network(monkeypatch, tmp_path):
    monkeypatch.setattr(tb, "create_batch", never("aucun dépôt ne doit partir"))
    state = tmp_path / "lot.json"
    with pytest.raises(ValueError, match="non tarifé"):
        tb.submit_batch([row("c1", text_fr="bonjour", src_hash=t3.cell_hash("bonjour"))],
                        [(0, "en")], str(state), FAKE_KEY,
                        model="claude-autre")
    assert not state.exists()


def test_submit_batch_rejects_stale_source_hash_before_network(monkeypatch, tmp_path):
    monkeypatch.setattr(tb, "create_batch", never("aucun dépôt ne doit partir"))
    state = tmp_path / "lot.json"
    rows = [row("c1", text_fr="source modifiée", src_hash=t3.cell_hash("ancienne source"))]
    with pytest.raises(ValueError, match="empreinte source incohérente"):
        tb.submit_batch(rows, [(0, "en")], str(state), FAKE_KEY)
    assert not state.exists()


def test_submit_batch_rejects_extra_csv_columns_before_network(monkeypatch, tmp_path):
    monkeypatch.setattr(tb, "create_batch", never("aucun dépôt ne doit partir"))
    state = tmp_path / "lot.json"
    rows = [row("c1", text_fr="bonjour", src_hash="h1") | {"note": "à garder"}]
    with pytest.raises(ValueError, match="colonnes non prises en charge"):
        tb.submit_batch(rows, [(0, "en")], str(state), FAKE_KEY)
    assert not state.exists()
    assert rows[0]["note"] == "à garder"


def test_submit_batch_materializes_iterator_before_validation(monkeypatch, tmp_path):
    seen = []
    monkeypatch.setattr(tb, "create_batch", lambda requests, *args: seen.extend(requests)
                        or {"id": "lot_iterateur"})
    state = tmp_path / "lot.json"
    tb.submit_batch([row("c1", text_fr="bonjour", src_hash=t3.cell_hash("bonjour"))],
                    iter([(0, "en")]), str(state), FAKE_KEY)
    assert len(seen) == 1
    assert read(state)["requests"] == [submitted_request(0, "en", "c1", t3.cell_hash("bonjour"), "bonjour")]


def test_submit_batch_checks_entire_iterator_before_request(monkeypatch, tmp_path):
    monkeypatch.setattr(tb, "create_batch", never("aucun dépôt ne doit partir"))
    state = tmp_path / "lot.json"
    rows = [row("m1", text_fr="bonjour", src_hash=t3.cell_hash("bonjour")),
            row("c1", cell_type="code", notebook="nb-Rust.ipynb", text_fr="let x = 1;",
                src_hash=t3.cell_hash("let x = 1;"))]
    with pytest.raises(ValueError, match="famille rust"):
        tb.submit_batch(rows, iter([(0, "en"), (1, "en")]), str(state), FAKE_KEY)
    assert not state.exists()


def test_batch_submit_refuses_when_cap_already_reached(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "create_batch", never("plafond atteint : aucun lot ne doit partir"))
    spend_file = str(tmp_path / "depense.json")
    ap.save_spend(spend_file, {"calls": 1, "input_tokens": 2_000_000, "output_tokens": 0,
                               "cost_usd": 2.0})
    lot = tb.batch_submit([row("c1", text_fr="x")], [(0, "en")], str(tmp_path / "lot.json"),
                          max_cost_usd=1.0, spend_file=spend_file)
    assert lot is None
    assert not (tmp_path / "lot.json").exists()


@pytest.mark.parametrize("plan", [[], iter(())])
def test_batch_submit_deposits_nothing_on_an_empty_plan(monkeypatch, tmp_path, plan):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "create_batch", never("plan vide : rien à déposer"))
    state_path = tmp_path / "lot.json"
    assert tb.batch_submit([row("c1", text_fr="x")], plan, str(state_path)) is None
    assert not state_path.exists()


def test_submit_batch_rejects_empty_iterator_before_writing(monkeypatch, tmp_path):
    monkeypatch.setattr(tb, "create_batch", never("plan vide : rien à déposer"))
    state_path = tmp_path / "lot.json"
    with pytest.raises(ValueError, match="lot vide"):
        tb.submit_batch([], iter(()), str(state_path), FAKE_KEY)
    assert not state_path.exists()


def test_batch_submit_never_replaces_an_uncollected_batch(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "create_batch", never("un lot payé attend sa relève"))
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "h1")])),
                          encoding="utf-8")
    with pytest.raises(ValueError, match="lot non relevé"):
        tb.batch_submit([row("c1", text_fr="x", src_hash="h1")], [(0, "en")], str(state_path))
    assert read(state_path)["collected"] is False


def test_batch_submit_without_id_keeps_the_intent_and_blocks_a_second_deposit(
        monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    calls = []

    def _no_id(requests, key, base_url):
        calls.append(1)
        return {"id": ""}

    monkeypatch.setattr(tb, "create_batch", _no_id)
    state_path = tmp_path / "lot.json"
    with pytest.raises(ValueError, match="sans identifiant"):
        tb.batch_submit([row("c1", text_fr="x", src_hash=t3.cell_hash("x"))], [(0, "en")], str(state_path))
    state = read(state_path)
    assert state["status"] == "submitting" and "batch_id" not in state
    assert state["count"] == 1 and state["requests"] == [submitted_request(0, "en", "c1", t3.cell_hash("x"), "x")]
    with pytest.raises(ValueError, match="dépôt interrompu"):
        tb.batch_submit([row("c1", text_fr="x", src_hash=t3.cell_hash("x"))], [(0, "en")], str(state_path))
    assert calls == [1]   # jamais un second appel payant sur une intention non identifiée


def test_batch_submit_interrupted_before_the_state_update_cannot_pay_twice(
        monkeypatch, tmp_path):
    """Un echec de l'ecriture de l'etat apres le depot ne permet pas un second depot."""
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    calls = []

    def _created(requests, key, base_url):
        calls.append(1)
        return {"id": "lot_9", "processing_status": "in_progress"}

    monkeypatch.setattr(tb, "create_batch", _created)
    state_path = tmp_path / "lot.json"
    real_write = tb.write_batch_state
    left = [1]

    def _flaky(path, state):
        if state.get("batch_id") and left:
            left.pop()
            raise OSError("disque plein")
        return real_write(path, state)

    monkeypatch.setattr(tb, "write_batch_state", _flaky)
    with pytest.raises(OSError, match="disque plein"):
        tb.batch_submit([row("c1", text_fr="x", src_hash=t3.cell_hash("x"))], [(0, "en")],
                        str(state_path))
    state = read(state_path)
    assert state["status"] == "submitting" and "batch_id" not in state
    assert state["requests"] == [submitted_request(0, "en", "c1", t3.cell_hash("x"), "x")]
    with pytest.raises(ValueError, match="dépôt interrompu"):
        tb.batch_submit([row("c1", text_fr="x", src_hash=t3.cell_hash("x"))], [(0, "en")],
                        str(state_path))
    assert calls == [1]


def test_batch_submit_intent_only_blocks_its_own_state_file(monkeypatch, tmp_path):
    """Un autre fichier d'etat reste utilisable : l'intention ne bloque que le sien."""
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "create_batch",
                        lambda requests, key, base_url: {"id": "lot_10"})
    blocked = tmp_path / "bloque.json"
    blocked.write_text(json.dumps({
        "status": tb.SUBMITTING, "model": "m", "count": 1,
        "submitted_at": "2026-12-28T00:00:00Z", "price_in": 1.0, "price_out": 5.0,
        "collected": False, "requests": [lot_request(0, "en", "c1", "h1")]}),
        encoding="utf-8")
    lot = tb.batch_submit([row("c1", text_fr="x", src_hash=t3.cell_hash("x"))], [(0, "en")],
                          str(tmp_path / "autre.json"))
    assert lot["id"] == "lot_10"
    assert read(blocked)["status"] == "submitting"


def test_batch_submit_needs_the_key(monkeypatch, tmp_path):
    monkeypatch.setattr(tb, "create_batch", never("sans clé : aucun lot ne doit partir"))
    with pytest.raises(ValueError, match="ANTHROPIC_API_KEY"):
        tb.batch_submit([row("c1", text_fr="x")], [(0, "en")], str(tmp_path / "lot.json"))


# --------------------------------------------------------------------------
# Lot : relève sans nouveau dépôt — seules les réponses entières d'une ligne
# inchangée sont posées
# --------------------------------------------------------------------------

@pytest.mark.parametrize("flags", [{}, {"price_default_in": True},
                                   {"price_default_in": "true", "price_default_out": True}])
def test_legacy_haiku_price_policy_stops_before_network(monkeypatch, tmp_path, flags):
    monkeypatch.setattr(tb, "get_batch", never("origine des tarifs inconnue"))
    state = lot_state([lot_request(0, "en", "c1", "h1")])
    state.update(model="claude-haiku-5-5", **flags)
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(state), encoding="utf-8")
    original = state_path.read_bytes()
    spend_file = tmp_path / "depense.json"
    with pytest.raises(ValueError, match="origine des tarifs"):
        tb.fetch_collected(str(state_path), FAKE_KEY, spend_file=str(spend_file))
    assert state_path.read_bytes() == original
    assert not spend_file.exists()


@pytest.mark.parametrize("default_rates, expected", [(True, 0.05), (False, 0.01)])
def test_collect_batch_preserves_price_policy(monkeypatch, tmp_path, default_rates, expected):
    ended_lot(monkeypatch, [ok_result("c0-en", "hello", inp=200_000, out=0)])
    state = lot_state([lot_request(0, "en", "c1", "h1")])
    state.update(model="claude-haiku-5-5", price_in=0.1, price_out=0.5)
    state.update(price_default_in=default_rates, price_default_out=default_rates)
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(state), encoding="utf-8")
    spend_file = str(tmp_path / "depense.json")
    assert tb.fetch_collected(str(state_path), FAKE_KEY, spend_file=spend_file)
    assert read(spend_file)["cost_usd"] == pytest.approx(expected)


@pytest.mark.parametrize("results", [
    [ok_result("c0-en", "hello")],
    [ok_result("c0-en", "hello"), ok_result("c0-en", "duplicate")],
    [ok_result("c0-en", "hello"), ok_result("unknown", "extra")],
    [ok_result("c0-en", "hello"),
     {"custom_id": "c1-en", "result": {"type": "succeeded", "message": {}}}],
    [ok_result("c0-en", "hello"), {"custom_id": "c1-en", "result": {}}],
])
def test_inconsistent_batch_results_preserve_state_and_spend(monkeypatch, tmp_path, results):
    ended_lot(monkeypatch, results)
    state = lot_state([lot_request(0, "en", "c1", "h1"),
                       lot_request(1, "en", "c2", "h2")])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(state), encoding="utf-8")
    spend_file = tmp_path / "depense.json"
    spend_file.write_text('{"calls": 0, "input_tokens": 0, "output_tokens": 0, "cost_usd": 0}',
                          encoding="utf-8")
    before_state = state_path.read_bytes()
    before_spend = spend_file.read_bytes()
    with pytest.raises(ValueError, match="résultat|usage"):
        tb.fetch_collected(str(state_path), FAKE_KEY, spend_file=str(spend_file))
    assert state_path.read_bytes() == before_state
    assert spend_file.read_bytes() == before_spend


def test_batch_collect_poses_only_whole_answers_of_unchanged_rows(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    reads = ended_lot(monkeypatch, [
        ok_result("c0-en", "  hello  "),                                  # posée
        ko_result("c1-en"),                                               # requête en échec du lot
        ok_result("c2-en", "texte coupé", inp=1_000, out=500, stop="max_tokens"),  # tronquée
        ok_result("c3-en", "bonjour", inp=1_000, out=500),                # source modifiée depuis le dépôt
    ])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([
        lot_request(0, "en", "c1", "h1"), lot_request(1, "en", "c2", "h2"),
        lot_request(2, "en", "c3", "h3"), lot_request(3, "en", "c4", "ancien"),
    ])), encoding="utf-8")
    rows = [row("c1", text_fr="un", src_hash="h1"), row("c2", text_fr="deux", src_hash="h2"),
            row("c3", text_fr="trois", src_hash="h3"), row("c4", text_fr="quatre", src_hash="h4")]
    spend_file = str(tmp_path / "depense.json")
    out = str(tmp_path / "o.csv")
    assert tb.batch_collect(rows, str(state_path), out, spend_file=spend_file) == (1, 3)
    assert rows[0]["text_en"] == "hello"
    assert rows[0]["hash_en"] == t3.cell_hash("hello")
    assert rows[0]["src_hash_en"] == "h1"
    for line in rows[1:]:
        assert line["text_en"] == ""      # jamais de copie du source, jamais de réponse coupée
    assert [r["text_en"] for r in t3.load_csv(out)] == ["hello", "", "", ""]
    spend = read(spend_file)
    assert spend["calls"] == 3           # trois réponses comptées localement
    assert spend["cost_usd"] == pytest.approx(0.5 * (1_000_000 + 2 * 3_500) / 1_000_000)
    state = read(state_path)
    assert state["collected"] is True and state["billed"] is True
    archive, = tmp_path.glob(".batch-rejected-*.batch-state.json")
    rejected = read(archive)["rejected"]
    assert [(item["request"]["custom_id"], item["text"], item["reason"])
            for item in rejected] == [
        ("c1-en", None, "incomplete_or_failed"),
        ("c2-en", "texte coupé", "incomplete_or_failed"),
        ("c3-en", "bonjour", "source_changed_or_missing"),
    ]
    # seconde relève : rien refait, rien repayé
    monkeypatch.setattr(tb, "get_batch", never("lot déjà relevé : rien à relire"))
    assert tb.batch_collect(rows, str(state_path), out, spend_file=spend_file) == (0, 0)
    assert reads == [1] and read(spend_file) == spend
    # seules les cellules sans réponse restent à déposer
    assert list(t3.translation_plan(rows, ["en"])) == [(1, "en"), (2, "en"), (3, "en")]


def test_batch_collect_rejects_empty_csv_before_network(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "get_batch", never("aucun appel avant vérification du CSV"))
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "h1")])),
                          encoding="utf-8")
    output = tmp_path / "o.csv"
    output.write_text("entête à préserver", encoding="utf-8")
    with pytest.raises(ValueError, match="CSV sans lignes"):
        tb.batch_collect([], str(state_path), str(output))
    assert output.read_text(encoding="utf-8") == "entête à préserver"
    assert read(state_path)["collected"] is False


def test_batch_collect_preserves_extra_csv_columns(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "get_batch", never("aucun appel avant vérification du CSV"))
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "h1")])),
                          encoding="utf-8")
    original_state = state_path.read_bytes()
    rows = [row("c1", text_fr="bonjour", src_hash="h1") | {"note_personnelle": "à garder"}]
    output = tmp_path / "o.csv"
    output.write_text("contenu à préserver", encoding="utf-8")
    with pytest.raises(ValueError, match="colonnes non prises en charge"):
        tb.batch_collect(rows, str(state_path), str(output))
    assert output.read_text(encoding="utf-8") == "contenu à préserver"
    assert state_path.read_bytes() == original_state
    assert rows[0]["note_personnelle"] == "à garder"


def test_batch_collect_rejects_source_text_edited_without_hash_update(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "create_batch", lambda *args: {"id": "lot_42"})
    rows = [row("c1", text_fr="bonjour", src_hash=t3.cell_hash("bonjour"))]
    state_path = tmp_path / "lot.json"
    tb.submit_batch(rows, [(0, "en")], str(state_path), FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "hello")])
    rows[0]["text_fr"] = "au revoir"
    output = str(tmp_path / "o.csv")
    assert tb.batch_collect(rows, str(state_path), output) == (0, 1)
    assert t3.load_csv(output)[0]["text_en"] == ""
    archive, = tmp_path.glob(".batch-rejected-*.batch-state.json")
    assert read(archive)["rejected"][0]["reason"] == "source_changed_or_missing"


def test_batch_collect_preserves_target_edited_after_deposit(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "batch translation")])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "h1")])),
                          encoding="utf-8")
    rows = [row("c1", text_fr="bonjour", src_hash="h1", text_en="manual translation")]
    output = str(tmp_path / "o.csv")
    assert tb.batch_collect(rows, str(state_path), output) == (0, 1)
    assert t3.load_csv(output)[0]["text_en"] == "manual translation"
    archive, = tmp_path.glob(".batch-rejected-*.batch-state.json")
    assert read(archive)["rejected"][0]["text"] == "batch translation"


@pytest.mark.parametrize("change,expected", [
    ("unchanged", (1, 0)),
    ("text", (0, 1)),
    ("metadata", (0, 1)),
    ("already_applied", (1, 0)),
])
def test_batch_collect_compares_target_snapshot(monkeypatch, tmp_path, change, expected):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "create_batch", lambda *args: {"id": "lot_42"})
    rows = [row("c1", text_fr="bonjour", src_hash=t3.cell_hash("bonjour"),
                text_en="old translation", hash_en="oldhash", src_hash_en="oldsource")]
    state_path = tmp_path / "lot.json"
    tb.submit_batch(rows, [(0, "en")], str(state_path), FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "new translation")])
    if change == "text":
        rows[0]["text_en"] = "manual translation"
    elif change == "metadata":
        rows[0]["hash_en"] = "manualhash"
    elif change == "already_applied":
        rows[0].update(text_en="new translation", hash_en=t3.cell_hash("new translation"),
                       src_hash_en=t3.cell_hash("bonjour"))
    before = dict(rows[0])
    output = str(tmp_path / "o.csv")
    assert tb.batch_collect(rows, str(state_path), output) == expected
    if expected == (0, 1):
        assert rows[0] == before
        archive, = tmp_path.glob(".batch-rejected-*.batch-state.json")
        assert read(archive)["rejected"][0]["reason"] == "target_changed"
    else:
        assert rows[0]["text_en"] == "new translation"


def test_batch_collect_replays_after_csv_replaced_but_state_write_fails(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "create_batch", lambda *args: {"id": "lot_42"})
    rows = [row("c1", text_fr="bonjour", src_hash=t3.cell_hash("bonjour"),
                text_en="old translation")]
    state_path = tmp_path / "lot.json"
    tb.submit_batch(rows, [(0, "en")], str(state_path), FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "new translation")])
    output = write_csv(tmp_path / "in.csv", rows)
    real_mark_collected = tb.mark_collected
    monkeypatch.setattr(tb, "mark_collected", never("état non enregistré"))
    with pytest.raises(AssertionError, match="état non enregistré"):
        tb.batch_collect(rows, str(state_path), str(output))
    assert t3.load_csv(str(output))[0]["text_en"] == "new translation"
    assert read(state_path)["collected"] is False
    monkeypatch.setattr(tb, "mark_collected", real_mark_collected)
    restored_rows = t3.load_csv(str(output))
    assert tb.batch_collect(restored_rows, str(state_path), str(output)) == (1, 0)
    assert read(state_path)["collected"] is True
    assert t3.load_csv(str(output))[0]["text_en"] == "new translation"
    assert not list(tmp_path.glob(".batch-rejected-*.batch-state.json"))


def test_batch_collect_keeps_lot_open_if_rejected_archive_fails(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "ancien")])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "old")])),
                          encoding="utf-8")
    rows = [row("c1", text_fr="nouveau", src_hash="new")]
    output = write_csv(tmp_path / "in.csv", rows)
    original = output.read_bytes()
    monkeypatch.setattr(tb.os, "fsync", never("archivage interrompu"))
    with pytest.raises(AssertionError, match="archivage interrompu"):
        tb.batch_collect(rows, str(state_path), str(output))
    assert output.read_bytes() == original
    assert read(state_path)["collected"] is False
    assert not list(tmp_path.glob(".batch-rejected-*.batch-state.json"))
    assert len(list(tmp_path.glob(".batch-pending-*.batch-state.json"))) == 1


def test_batch_collect_keeps_pending_archive_if_rename_fails(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "ancien")])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "old")])),
                          encoding="utf-8")
    rows = [row("c1", text_fr="nouveau", src_hash="new")]
    output = write_csv(tmp_path / "in.csv", rows)
    original = output.read_bytes()
    monkeypatch.setattr(tb.os, "replace", never("renommage interrompu"))
    with pytest.raises(AssertionError, match="renommage interrompu"):
        tb.batch_collect(rows, str(state_path), str(output))
    assert output.read_bytes() == original
    assert read(state_path)["collected"] is False
    assert not list(tmp_path.glob(".batch-rejected-*.batch-state.json"))
    pending, = tmp_path.glob(".batch-pending-*.batch-state.json")
    assert read(pending)["rejected"][0]["text"] == "ancien"


def test_batch_collect_replays_after_partial_rejected_archive(monkeypatch, tmp_path, capsys):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "ancien")])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "old")])),
                          encoding="utf-8")
    rows = [row("c1", text_fr="nouveau", src_hash="new")]
    output = write_csv(tmp_path / "in.csv", rows)
    original = output.read_bytes()
    real_dump = json.dump

    def interrupted_dump(value, file, **kwargs):
        file.write('{"incomplete":')
        raise OSError("archive interrompue")

    monkeypatch.setattr(tb.json, "dump", interrupted_dump)
    with pytest.raises(OSError, match="archive interrompue"):
        tb.batch_collect(rows, str(state_path), str(output))
    assert output.read_bytes() == original
    assert read(state_path)["collected"] is False
    assert "potentiellement incomplet" in capsys.readouterr().err
    assert not list(tmp_path.glob(".batch-rejected-*.batch-state.json"))
    partial, = tmp_path.glob(".batch-pending-*.batch-state.json")
    with pytest.raises(json.JSONDecodeError):
        read(partial)

    monkeypatch.setattr(tb.json, "dump", real_dump)
    assert tb.batch_collect(rows, str(state_path), str(output)) == (0, 1)
    complete, = tmp_path.glob(".batch-rejected-*.batch-state.json")
    assert read(complete)["rejected"][0]["text"] == "ancien"
    assert read(state_path)["collected"] is True


def test_batch_collect_does_not_count_row_now_verbatim_as_translation(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "hello")])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "h1")])),
                          encoding="utf-8")
    rows = [row("c1", text_fr="bonjour", src_hash="h1", translate_policy="verbatim")]
    spend_file = str(tmp_path / "spend.json")
    assert tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv"),
                            spend_file=spend_file, langs=["en"]) == (0, 1)
    assert rows[0]["text_en"] == "bonjour"
    assert read(spend_file)["calls"] == 1
    archive, = tmp_path.glob(".batch-rejected-*.batch-state.json")
    rejected, = read(archive)["rejected"]
    assert (rejected["text"], rejected["reason"]) == ("hello", "became_verbatim")


def test_batch_collect_archives_code_guard_refusal(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", 'print("wrong")')])
    monkeypatch.setattr(tb, "compare_code_cell", lambda *args: (False, ["string drift"]))
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([
        lot_request(0, "en", "c1", "h1", notebook="nb-Python.ipynb", cell_type="code")
    ])), encoding="utf-8")
    rows = [row("c1", notebook="nb-Python.ipynb", cell_type="code",
                text_fr='print("bonjour")', src_hash="h1")]
    assert tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv")) == (0, 1)
    archive, = tmp_path.glob(".batch-rejected-*.batch-state.json")
    rejected, = read(archive)["rejected"]
    assert rejected["text"] == 'print("wrong")'
    assert rejected["reason"] == "code_guard"
    assert rejected["errors"] == ["string drift"]


def test_batch_collect_preserves_csv_when_verbatim_source_hash_is_missing(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "get_batch", never("aucun appel avant vérification verbatim"))
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "h1")])),
                          encoding="utf-8")
    rows = [row("c1", text_fr="bonjour", src_hash="h1"),
            row("c2", text_fr="citation", translate_policy="verbatim",
                src_hash="", src_hash_en="old-source")]
    output = write_csv(tmp_path / "in.csv", rows)
    original = output.read_bytes()
    with pytest.raises(ValueError, match="empreinte source absente"):
        tb.batch_collect(rows, str(state_path), str(output), langs=["en"])
    assert output.read_bytes() == original
    assert read(state_path)["collected"] is False


def test_batch_collect_skips_stale_unsupported_code_but_collects_valid_row(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "hello"), ok_result("c1-en", "old")])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([
        lot_request(0, "en", "m1", "h1"),
        lot_request(1, "en", "c1", "old", notebook="nb-CSharp.ipynb", cell_type="code"),
    ])), encoding="utf-8")
    rows = [row("m1", text_fr="bonjour", src_hash="h1"),
            row("c1", notebook="nb-CSharp.ipynb", cell_type="code",
                text_fr="var x = 1;", src_hash="new")]
    assert tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv")) == (1, 1)
    assert rows[0]["text_en"] == "hello"
    assert rows[1]["text_en"] == ""
    assert read(state_path)["collected"] is True


@pytest.mark.parametrize("case", ["missing_type", "unsupported_code"])
def test_batch_collect_preserves_mixed_batch_when_preflight_refuses_row(
        monkeypatch, tmp_path, case):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "get_batch", never("prévalidation avant réseau"))
    request = lot_request(1, "en", "c1", "h2", notebook="nb-CSharp.ipynb",
                          cell_type="code")
    if case == "missing_type":
        del request["cell_type"]
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([
        lot_request(0, "en", "m1", "h1"), request,
    ])), encoding="utf-8")
    original = state_path.read_bytes()
    rows = [row("m1", text_fr="bonjour", src_hash="h1"),
            row("c1", notebook="nb-CSharp.ipynb", cell_type="code",
                text_fr="var x = 1;", src_hash="h2")]
    output = tmp_path / "o.csv"
    message = "sans type de cellule attesté" if case == "missing_type" else "temporairement refusée"
    with pytest.raises(ValueError, match=message):
        tb.batch_collect(rows, str(state_path), str(output))
    assert state_path.read_bytes() == original
    assert not output.exists()
    assert [item["text_en"] for item in rows] == ["", ""]


def test_batch_collect_finds_the_row_by_notebook_and_cell_not_by_index(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "hello")])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "cible", "h1")])),
                          encoding="utf-8")
    # T1 a réextrait le CSV depuis le dépôt : une ligne est passée devant.
    rows = [row("autre", text_fr="avant", src_hash="h0"),
            row("cible", text_fr="un", src_hash="h1")]
    assert tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv")) == (1, 0)
    assert [r["text_en"] for r in rows] == ["", "hello"]


def test_batch_collect_refuses_a_row_whose_deposit_has_no_src_hash(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "hello")])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "")])),
                          encoding="utf-8")
    rows = [row("c1", text_fr="un", src_hash="h1")]
    assert tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv")) == (0, 1)
    assert rows[0]["text_en"] == ""


def test_batch_collect_waits_when_batch_not_ended(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "get_batch", lambda bid, key, base_url=None: {
        "processing_status": "in_progress", "request_counts": {"processing": 1}})
    monkeypatch.setattr(tb, "fetch_batch_results",
                        never("les résultats ne se lisent pas avant la fin du lot"))
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "h1")])),
                          encoding="utf-8")
    assert tb.batch_collect([row("c1", text_fr="un")], str(state_path),
                            str(tmp_path / "o.csv")) is None
    assert read(state_path)["collected"] is False


def test_batch_collect_replays_for_free_when_the_csv_write_fails(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    reads = ended_lot(monkeypatch, [ok_result("c0-en", "hello")])
    monkeypatch.setattr(tb, "create_batch", never("une relève ne redépose jamais un lot"))
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "h1")])),
                          encoding="utf-8")
    rows = [row("c1", text_fr="un", src_hash="h1")]
    spend_file = str(tmp_path / "depense.json")
    real_write = tb.write_csv
    broken = [True]

    def _flaky(path, table):
        if broken:
            broken.pop()
            raise OSError("disque plein")
        return real_write(path, table)

    monkeypatch.setattr(tb, "write_csv", _flaky)
    with pytest.raises(OSError, match="disque plein"):
        tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv"), spend_file=spend_file)
    # le CSV n'est pas écrit : le lot n'est pas marqué relevé, la relève se rejoue
    assert read(state_path)["collected"] is False
    assert tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv"),
                            spend_file=spend_file) == (1, 0)
    assert reads == [1, 1]                   # les résultats se relisent
    assert read(spend_file)["calls"] == 1    # le lot payé n'est compté qu'une fois
    assert read(state_path)["collected"] is True
    assert t3.load_csv(str(tmp_path / "o.csv"))[0]["text_en"] == "hello"


def test_batch_collect_preserves_input_when_csv_write_is_interrupted(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "hello")])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "h1")])),
                          encoding="utf-8")
    rows = [row("c1", text_fr="un", src_hash="h1"),
            row("c2", text_fr="deux", src_hash="h2")]
    output = write_csv(tmp_path / "in.csv", rows)
    original = output.read_bytes()
    real_writerow = csv.DictWriter.writerow
    calls = 0

    def interrupted(writer, value):
        nonlocal calls
        calls += 1
        if calls == 3:
            raise OSError("écriture interrompue")
        return real_writerow(writer, value)

    monkeypatch.setattr(csv.DictWriter, "writerow", interrupted)
    with pytest.raises(OSError, match="écriture interrompue"):
        tb.batch_collect(rows, str(state_path), str(output))
    assert output.read_bytes() == original
    assert read(state_path)["collected"] is False
    assert len(list(tmp_path.glob(".batch-collect-*.csv"))) == 1
    monkeypatch.setattr(csv.DictWriter, "writerow", real_writerow)
    restored_rows = t3.load_csv(str(output))
    assert tb.batch_collect(restored_rows, str(state_path), str(output)) == (1, 0)
    assert len(t3.load_csv(str(output))) == 2
    assert t3.load_csv(str(output))[0]["text_en"] == "hello"
    assert read(state_path)["collected"] is True


def test_batch_collect_preserves_input_when_replace_fails(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "hello")])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "h1")])),
                          encoding="utf-8")
    rows = [row("c1", text_fr="un", src_hash="h1")]
    output = write_csv(tmp_path / "in.csv", rows)
    original = output.read_bytes()
    monkeypatch.setattr(tb.os, "replace", never("remplacement refusé"))
    with pytest.raises(AssertionError, match="remplacement refusé"):
        tb.batch_collect(rows, str(state_path), str(output))
    assert output.read_bytes() == original
    assert read(state_path)["collected"] is False
    temporary, = tmp_path.glob(".batch-collect-*.csv")
    assert t3.load_csv(str(temporary))[0]["text_en"] == "hello"


def test_batch_collect_does_not_bill_twice_when_the_billed_state_write_fails(
        monkeypatch, tmp_path):
    """Compteur ecrit puis etat perdu : la releve suivante ne recompte pas le lot."""
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "hello")])
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "h1")])),
                          encoding="utf-8")
    rows = [row("c1", text_fr="un", src_hash="h1")]
    spend_file = str(tmp_path / "depense.json")
    real_write = tb.write_batch_state
    real_save = tb.save_spend
    saved = [False]

    def _save(path, spend):
        real_save(path, spend)
        saved[0] = True

    def _write(path, state):
        if saved[0]:
            raise OSError("etat non ecrit apres la depense")
        return real_write(path, state)

    monkeypatch.setattr(tb, "save_spend", _save)
    monkeypatch.setattr(tb, "write_batch_state", _write)
    with pytest.raises(OSError, match="etat non ecrit"):
        tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv"), spend_file=spend_file)
    assert read(spend_file)["calls"] == 1
    assert read(spend_file)["billed_batches"] == ["lot_42"]
    assert read(state_path).get("billed") is not True
    # releve suivante : le compteur porte deja le lot, rien n'est recompte
    monkeypatch.setattr(tb, "write_batch_state", real_write)
    assert tb.batch_collect(rows, str(state_path), str(tmp_path / "o.csv"),
                            spend_file=spend_file) == (1, 0)
    assert read(spend_file)["calls"] == 1
    assert read(spend_file)["billed_batches"] == ["lot_42"]
    state = read(state_path)
    assert state["billed"] is True and state["collected"] is True
    assert t3.load_csv(str(tmp_path / "o.csv"))[0]["text_en"] == "hello"


def test_batch_collect_needs_the_key(monkeypatch, tmp_path):
    monkeypatch.setattr(tb, "get_batch", never("sans clé : rien ne se lit"))
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "h1")])),
                          encoding="utf-8")
    with pytest.raises(ValueError, match="ANTHROPIC_API_KEY"):
        tb.batch_collect([row("c1", text_fr="un")], str(state_path), str(tmp_path / "o.csv"))


def test_batch_collect_writes_the_verbatim_copies_like_the_unit_pass(monkeypatch, tmp_path):
    """Une ligne ``verbatim`` reçoit la source FR dans chaque cible, comme en passe unitaire.

    Sans ces copies, T4 sauterait le carnet pour une traduction manquante,
    alors qu'aucun appel n'est dû pour cette cellule (#10326).
    """
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "hello")])
    cite = dict(text_fr="« citation »", src_hash="h2", hash_fr="hf",
                translate_policy=t3.VERBATIM_POLICY)
    state_path = tmp_path / "lot.json"
    state_path.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "h1")])),
                          encoding="utf-8")
    rows = [row("c1", text_fr="un", src_hash="h1"), row("cite", **cite)]
    out = str(tmp_path / "o.csv")
    assert tb.batch_collect(rows, str(state_path), out, langs=["en", "ru"]) == (1, 0)
    table = t3.load_csv(out)
    assert table[1]["text_en"] == table[1]["text_ru"] == "« citation »"
    assert table[1]["hash_en"] == table[1]["hash_ru"] == "hf"
    assert table[1]["src_hash_en"] == table[1]["src_hash_ru"] == "h2"
    # même ligne que la passe unitaire, qui ne doit aucun appel pour cette cellule
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        never("une ligne verbatim n'appelle jamais le modèle"))
    t3.run_translations([row("cite", **cite)], ["en", "ru"], False, str(tmp_path / "u.csv"),
                        False, provider="anthropic")
    assert t3.load_csv(str(tmp_path / "u.csv"))[0] == table[1]


# --------------------------------------------------------------------------
# CLI, en processus réel : l'essai à blanc ne demande ni clé ni gate
# --------------------------------------------------------------------------

def test_cli_batch_submit_dry_run_needs_neither_key_nor_gate(tmp_path):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="bonjour"),
                                                row("c2", text_fr="deux")])
    original = csv_path.read_bytes()
    proc = run_cli(["--csv", str(csv_path), "--lang", "en", "--batch", "submit"], cwd=tmp_path)
    assert proc.returncode == 0, proc.stderr
    assert "[dry-run] --batch submit sans --apply : aucun lot déposé (2 requête(s)" in proc.stderr
    assert csv_path.read_bytes() == original
    assert not (tmp_path / "in.csv.batch-state.json").exists()
    assert not (tmp_path / "in.csv.spend.json").exists()


def test_cli_batch_submit_with_apply_is_gated_without_enabled(tmp_path):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="bonjour")])
    original = csv_path.read_bytes()
    # Clé factice : la gate arrête avant tout appel, le réseau n'est jamais atteint.
    proc = run_cli(["--csv", str(csv_path), "--lang", "en", "--batch", "submit", "--apply"],
                   cwd=tmp_path, env_extra={"ANTHROPIC_API_KEY": FAKE_KEY})
    assert proc.returncode == 0, proc.stderr
    assert "GATED" in proc.stderr
    assert csv_path.read_bytes() == original
    assert not (tmp_path / "in.csv.batch-state.json").exists()


# --------------------------------------------------------------------------
# main() : --batch submit est un appel payant -> gate --apply + TRANSLATE_ENABLED
# --------------------------------------------------------------------------

def test_main_batch_submit_is_gated_without_enabled(tmp_path, monkeypatch, capsys):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="bonjour")])
    original = csv_path.read_bytes()
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(t3, "ENABLED", False)
    monkeypatch.setattr(tb, "create_batch",
                        never("TRANSLATE_ENABLED inactif : aucun lot ne doit être déposé"))
    state = tmp_path / "lot.json"
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--apply", "--batch", "submit",
                                              "--batch-state", str(state)))
    assert t3.main() == 0
    assert not state.exists()
    assert csv_path.read_bytes() == original
    assert "GATED" in capsys.readouterr().err


def test_main_batch_submit_without_apply_deposits_nothing(tmp_path, monkeypatch, capsys):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="bonjour")])
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(t3, "ENABLED", True)
    monkeypatch.setattr(tb, "create_batch",
                        never("sans --apply : aucun lot ne doit être déposé"))
    state = tmp_path / "lot.json"
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--lang", "en", "--batch", "submit",
                                              "--batch-state", str(state)))
    assert t3.main() == 0
    assert not state.exists()
    assert "1 requête(s) auraient été déposées" in capsys.readouterr().err


def test_main_batch_submit_deposits_plan_and_writes_state(tmp_path, monkeypatch, capsys):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="bonjour", src_hash=t3.cell_hash("bonjour")),
                                                row("c2", text_fr="deux", src_hash=t3.cell_hash("deux"))])
    original = csv_path.read_bytes()
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(t3, "ENABLED", True)
    seen = []

    def _fake_create(requests, key, base_url):
        seen.append([r["custom_id"] for r in requests])
        return {"id": "lot_7", "processing_status": "in_progress"}

    monkeypatch.setattr(tb, "create_batch", _fake_create)
    spend = tmp_path / "depense.json"
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--apply", "--lang", "en",
                                              "--batch", "submit", "--spend-file", str(spend),
                                              "--model", "claude-autre", "--price-in", "2",
                                              "--price-out", "10", "--max-cost-usd", "5"))
    assert t3.main() == 0
    assert seen == [["c0-en", "c1-en"]]
    # fichier d'état par défaut : à côté du CSV
    state = read(str(csv_path) + ".batch-state.json")
    assert state["batch_id"] == "lot_7" and state["count"] == 2
    assert state["model"] == "claude-autre"
    assert state["requests"][0] == submitted_request(0, "en", "c1", t3.cell_hash("bonjour"), "bonjour")
    assert csv_path.read_bytes() == original  # le dépôt ne touche pas au CSV
    assert "lot déposé" in capsys.readouterr().err
    assert not spend.exists()


def test_main_batch_submit_is_bounded_by_max_cells(tmp_path, monkeypatch, capsys):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="un", src_hash=t3.cell_hash("un")),
                                                row("c2", text_fr="deux", src_hash=t3.cell_hash("deux"))])
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(t3, "ENABLED", True)
    seen = []
    monkeypatch.setattr(tb, "create_batch",
                        lambda requests, key, base_url: seen.append(len(requests))
                        or {"id": "lot_8"})
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--apply", "--lang", "en",
                                              "--batch", "submit", "--max-cells", "1",
                                              "--batch-state", str(tmp_path / "lot.json")))
    assert t3.main() == 0
    assert seen == [1]
    assert "lot borné à 1" in capsys.readouterr().err


def test_main_batch_submit_deposits_nothing_when_cap_already_reached(tmp_path, monkeypatch):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="un")])
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(t3, "ENABLED", True)
    monkeypatch.setattr(tb, "create_batch", never("plafond atteint : aucun lot ne doit partir"))
    spend = tmp_path / "depense.json"
    ap.save_spend(str(spend), {"calls": 1, "input_tokens": 2_000_000, "output_tokens": 0,
                               "cost_usd": 2.0})
    state = tmp_path / "lot.json"
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--apply", "--batch", "submit",
                                              "--max-cost-usd", "2", "--spend-file", str(spend),
                                              "--batch-state", str(state)))
    assert t3.main() == 0
    assert not state.exists()


def test_main_batch_submit_without_key_raises(tmp_path, monkeypatch):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="un")])
    monkeypatch.setattr(t3, "ENABLED", True)
    monkeypatch.setattr(tb, "create_batch", never("sans clé : aucun lot ne doit partir"))
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--apply", "--batch", "submit",
                                              "--batch-state", str(tmp_path / "lot.json")))
    with pytest.raises(ValueError, match="ANTHROPIC_API_KEY"):
        t3.main()


def test_main_batch_status_reads_state_outside_the_gate(tmp_path, monkeypatch, capsys):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="bonjour")])
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    state = tmp_path / "lot.json"
    state.write_text(json.dumps({"batch_id": "lot_7"}), encoding="utf-8")
    monkeypatch.setattr(t3, "ENABLED", False)  # lecture gratuite : hors gate
    monkeypatch.setattr(tb, "get_batch",
                        lambda bid, key, base_url=None: {"processing_status": "in_progress",
                                                         "request_counts": {"processing": 2}})
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--batch", "status",
                                              "--batch-state", str(state)))
    assert t3.main() == 0
    assert "lot_7 : in_progress" in capsys.readouterr().err


def test_interrupted_batch_status_and_fetch_preserve_state(tmp_path, monkeypatch, capsys):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="bonjour")])
    state = tmp_path / "lot.json"
    state.write_text(json.dumps({"status": "submitting", "requests": []}), encoding="utf-8")
    original = state.read_bytes()
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "get_batch", never("identifiant absent : aucun accès"))
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--batch", "status",
                                              "--batch-state", str(state)))
    assert t3.main() == 2
    assert "dépôt interrompu sans identifiant" in capsys.readouterr().err
    with pytest.raises(ValueError, match="état de lot sans identifiant"):
        tb.fetch_collected(str(state), FAKE_KEY)
    assert state.read_bytes() == original


@pytest.mark.parametrize("state_data", [
    {"status": "submitting"},
    {"status": "submitting", "collected": True},
    {"status": "submitting", "requests": [lot_request(0, "en", "c1", "h1")]},
])
def test_missing_batch_id_refused_before_collection_validation(tmp_path, monkeypatch, state_data):
    state = tmp_path / "lot.json"
    state.write_text(json.dumps(state_data), encoding="utf-8")
    original = state.read_bytes()
    output = tmp_path / "out.csv"
    monkeypatch.setattr(tb, "get_batch", never("identifiant absent : aucun accès"))
    rows = [row("c1", src_hash="h1"), row("c1", src_hash="h1")]
    with pytest.raises(ValueError, match="état de lot sans identifiant"):
        tb.batch_collect(rows, str(state), str(output), key=FAKE_KEY)
    with pytest.raises(ValueError, match="état de lot sans identifiant"):
        tb.fetch_collected(str(state), FAKE_KEY)
    assert state.read_bytes() == original
    assert not output.exists()


@pytest.mark.parametrize("action", ["status", "collect"])
def test_main_existing_batch_ignores_unrelated_unsupported_code(action, tmp_path, monkeypatch):
    csv_path = write_csv(tmp_path / "in.csv", [
        row("m1", text_fr="bonjour", src_hash="h1"),
        row("c1", cell_type="code", notebook="nb-Rust.ipynb", text_fr="let x = 1;")])
    state = tmp_path / "lot.json"
    state.write_text(json.dumps(lot_state([lot_request(0, "en", "m1", "h1")])),
                     encoding="utf-8")
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    if action == "status":
        monkeypatch.setattr(tb, "get_batch", lambda *a, **k: {"processing_status": "ended"})
    else:
        ended_lot(monkeypatch, [ok_result("c0-en", "hello")])
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--include-code", "--batch", action,
                                              "--batch-state", str(state)))
    assert t3.main() == 0
    if action == "collect":
        assert t3.load_csv(str(csv_path))[0]["text_en"] == "hello"


def test_main_batch_status_without_a_deposited_batch_returns_2(tmp_path, monkeypatch, capsys):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="bonjour")])
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "get_batch", never("aucun état : rien à lire"))
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--batch", "status",
                                              "--batch-state", str(tmp_path / "absent.json")))
    assert t3.main() == 2
    assert "aucun lot déposé" in capsys.readouterr().err


@pytest.mark.parametrize("with_a_failed_request, expected_code", [(False, 0), (True, 1)])
def test_main_batch_collect_applies_results_outside_the_gate(
        tmp_path, monkeypatch, capsys, with_a_failed_request, expected_code):
    cells = ["c1", "c2"] if with_a_failed_request else ["c1"]
    csv_path = write_csv(tmp_path / "in.csv", [row(c, text_fr="un", src_hash="h") for c in cells])
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    lignes = ([ok_result("c0-en", "hello"), ko_result("c1-en")] if with_a_failed_request
              else [ok_result("c0-en", "hello")])
    ended_lot(monkeypatch, lignes)
    monkeypatch.setattr(t3, "ENABLED", False)  # la relève ne paie rien : hors gate
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        never("une relève ne fait aucun appel au modèle"))
    state = tmp_path / "lot.json"
    state.write_text(json.dumps(lot_state(
        [lot_request(i, "en", c, "h") for i, c in enumerate(cells)], batch_id="lot_7")),
        encoding="utf-8")
    spend = tmp_path / "depense.json"
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--batch", "collect",
                                              "--batch-state", str(state),
                                              "--spend-file", str(spend)))
    assert t3.main() == expected_code
    table = t3.load_csv(str(csv_path))
    assert table[0]["text_en"] == "hello" and table[0]["hash_en"] == t3.cell_hash("hello")
    assert table[0]["src_hash_en"] == "h"
    assert read(state)["collected"] is True
    assert read(spend)["calls"] == 1     # la requête en échec n'a rien consommé
    assert "[done] lot : 1 traduite" in capsys.readouterr().err


def test_main_batch_collect_writes_the_verbatim_copies(tmp_path, monkeypatch):
    csv_path = write_csv(tmp_path / "in.csv", [
        row("c1", text_fr="un", src_hash="h1"),
        row("cite", text_fr="citation", translate_policy=t3.VERBATIM_POLICY)])
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    ended_lot(monkeypatch, [ok_result("c0-en", "hello")])
    monkeypatch.setattr(t3, "ENABLED", False)
    monkeypatch.setattr(t3, "translate_markdown_anthropic",
                        never("une relève ne fait aucun appel au modèle"))
    state = tmp_path / "lot.json"
    state.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "h1")])),
                     encoding="utf-8")
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--lang", "en", "--batch", "collect",
                                              "--batch-state", str(state),
                                              "--spend-file", str(tmp_path / "depense.json")))
    assert t3.main() == 0
    table = t3.load_csv(str(csv_path))
    assert [r["text_en"] for r in table] == ["hello", "citation"]
    assert table[1]["hash_en"] == t3.cell_hash("citation")
    assert table[1]["src_hash_en"] == ""     # la ligne n'a pas de src_hash au dépôt


def test_main_batch_collect_returns_2_while_the_batch_runs(tmp_path, monkeypatch):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="un", src_hash="h1")])
    original = csv_path.read_bytes()
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "get_batch", lambda bid, key, base_url=None: {
        "processing_status": "in_progress", "request_counts": {"processing": 1}})
    monkeypatch.setattr(tb, "fetch_batch_results", never("lot non terminé : rien à lire"))
    state = tmp_path / "lot.json"
    state.write_text(json.dumps(lot_state([lot_request(0, "en", "c1", "h1")])), encoding="utf-8")
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--batch", "collect",
                                              "--batch-state", str(state)))
    assert t3.main() == 2
    assert csv_path.read_bytes() == original
    assert read(state)["collected"] is False


def test_main_max_cost_usd_is_refused_on_the_openai_path(tmp_path, monkeypatch, capsys):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="un")])
    monkeypatch.setattr(t3, "run_translations", never("options refusées : rien ne démarre"))
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--apply", "--max-cost-usd", "5"))
    with pytest.raises(SystemExit) as exc:
        t3.main()
    assert exc.value.code == 2
    assert "--max-cost-usd vaut pour --provider anthropic" in capsys.readouterr().err


def test_main_batch_refuses_out(tmp_path, monkeypatch, capsys):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="un")])
    monkeypatch.setattr(tb, "create_batch", never("options refusées : rien ne démarre"))
    monkeypatch.setattr(sys, "argv", cli_argv(csv_path, "--batch", "status",
                                              "--out", str(tmp_path / "copie.csv")))
    with pytest.raises(SystemExit) as exc:
        t3.main()
    assert exc.value.code == 2
    assert "--out ne s'applique pas" in capsys.readouterr().err
