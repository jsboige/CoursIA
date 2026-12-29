#!/usr/bin/env python3
"""Tests du lot API Batch du moteur T3 (#35372, étape 1) : dépôt, relève, CLI.

Sans réseau : ``urllib.request.urlopen`` est refusé pour tout le module et les
fonctions d'appel du moteur sont remplacées par des stubs. Couvre ce que
l'issue demande : le moteur dépose un lot, s'arrête, puis relève les résultats
sans rien repayer ; déposer est un appel payant et passe par la même gate que
la passe unitaire ; le plafond de dépense interdit un nouveau lot. Les
fabriques communes vivent dans ``_anthropic_fakes.py``.
"""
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


def test_batch_submit_writes_state_and_mapping(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    state_path = tmp_path / "lot.json"
    seen = {}

    def _fake_create(requests, key, base_url):
        seen.update(requests=requests, key=key, base_url=base_url, during=read(state_path))
        return {"id": "lot_42", "processing_status": "in_progress"}

    monkeypatch.setattr(tb, "create_batch", _fake_create)
    rows = [row("c1", text_fr="premier", src_hash="h1"),
            row("c2", text_fr="deuxieme", src_hash="h2")]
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
    assert state["requests"] == [lot_request(0, "en", "c1", "h1"), lot_request(1, "en", "c2", "h2")]
    # l'état ne garde du CSV que la colonne source et l'identification des lignes
    assert "premier" not in state_path.read_text(encoding="utf-8")
    assert not (tmp_path / "depense.json").exists()  # rien n'est facturé au dépôt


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


def test_batch_submit_deposits_nothing_on_an_empty_plan(monkeypatch, tmp_path):
    monkeypatch.setenv("ANTHROPIC_API_KEY", FAKE_KEY)
    monkeypatch.setattr(tb, "create_batch", never("plan vide : rien à déposer"))
    state_path = tmp_path / "lot.json"
    assert tb.batch_submit([row("c1", text_fr="x")], [], str(state_path)) is None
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
        tb.batch_submit([row("c1", text_fr="x")], [(0, "en")], str(state_path))
    state = read(state_path)
    assert state["status"] == "submitting" and "batch_id" not in state
    assert state["count"] == 1 and state["requests"] == [lot_request(0, "en", "c1", "")]
    with pytest.raises(ValueError, match="dépôt interrompu"):
        tb.batch_submit([row("c1", text_fr="x")], [(0, "en")], str(state_path))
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
        tb.batch_submit([row("c1", text_fr="x", src_hash="h1")], [(0, "en")],
                        str(state_path))
    state = read(state_path)
    assert state["status"] == "submitting" and "batch_id" not in state
    assert state["requests"] == [lot_request(0, "en", "c1", "h1")]
    with pytest.raises(ValueError, match="dépôt interrompu"):
        tb.batch_submit([row("c1", text_fr="x", src_hash="h1")], [(0, "en")],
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
    lot = tb.batch_submit([row("c1", text_fr="x", src_hash="h1")], [(0, "en")],
                          str(tmp_path / "autre.json"))
    assert lot["id"] == "lot_10"
    assert read(blocked)["status"] == "submitting"


def test_batch_submit_needs_the_key(monkeypatch, tmp_path):
    monkeypatch.setattr(tb, "create_batch", never("sans clé : aucun lot ne doit partir"))
    with pytest.raises(ValueError, match="ANTHROPIC_API_KEY"):
        tb.batch_submit([row("c1", text_fr="x")], [(0, "en")], str(tmp_path / "lot.json"))


# --------------------------------------------------------------------------
# Lot : relève — sans rien repayer, seules les réponses entières d'une ligne
# inchangée sont posées
# --------------------------------------------------------------------------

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
    assert spend["calls"] == 3           # trois réponses reçues, donc trois facturées
    assert spend["cost_usd"] == pytest.approx(0.5 * (1_000_000 + 2 * 3_500) / 1_000_000)
    state = read(state_path)
    assert state["collected"] is True and state["billed"] is True
    # seconde relève : rien refait, rien repayé
    monkeypatch.setattr(tb, "get_batch", never("lot déjà relevé : rien à relire"))
    assert tb.batch_collect(rows, str(state_path), out, spend_file=spend_file) == (0, 0)
    assert reads == [1] and read(spend_file) == spend
    # seules les cellules sans réponse restent à déposer
    assert list(t3.translation_plan(rows, ["en"])) == [(1, "en"), (2, "en"), (3, "en")]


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
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="bonjour", src_hash="h1"),
                                                row("c2", text_fr="deux", src_hash="h2")])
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
                                              "--model", "claude-autre", "--max-cost-usd", "5"))
    assert t3.main() == 0
    assert seen == [["c0-en", "c1-en"]]
    # fichier d'état par défaut : à côté du CSV
    state = read(str(csv_path) + ".batch-state.json")
    assert state["batch_id"] == "lot_7" and state["count"] == 2
    assert state["model"] == "claude-autre"
    assert state["requests"][0] == lot_request(0, "en", "c1", "h1")
    assert csv_path.read_bytes() == original  # le dépôt ne touche pas au CSV
    assert "lot déposé" in capsys.readouterr().err
    assert not spend.exists()


def test_main_batch_submit_is_bounded_by_max_cells(tmp_path, monkeypatch, capsys):
    csv_path = write_csv(tmp_path / "in.csv", [row("c1", text_fr="un"),
                                                row("c2", text_fr="deux")])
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
