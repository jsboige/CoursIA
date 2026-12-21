"""Tests de la ronde de boite dediee (#33045) sur boite synthetique.

Aucun reseau, aucune boite reelle : le client est un faux injecte via
`build_client`, les messages sont des en-tetes synthetiques.
"""
from __future__ import annotations

import json
from datetime import datetime, timezone

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import recette_mailbox as rm  # noqa: E402


def _msg(mid, frm, date_day, *, subject="Re: sujet", refs=(), in_reply_to=""):
    return rm.Message(
        message_id=mid,
        from_addr=frm,
        subject=subject,
        date=datetime(2026, 12, 20, 9, date_day, tzinfo=timezone.utc),
        references=refs,
        in_reply_to=in_reply_to,
    )


class FakeClient:
    def __init__(self, messages):
        self._messages = messages

    def list_messages(self):
        return list(self._messages)


class UnreadableClient:
    def list_messages(self):
        raise rm.MailboxUnreadable("acces refuse (synthetique)")


@pytest.fixture
def patch_client(monkeypatch):
    def _patch(client):
        monkeypatch.setattr(rm, "build_client", lambda: client)
    return _patch


def test_boite_lisible_sans_reponse_due_rc0(patch_client, capsys):
    patch_client(FakeClient([]))
    assert rm.main([]) == 0
    assert "OK" in capsys.readouterr().out


def test_message_entrant_sans_reponse_rc1(patch_client, capsys):
    patch_client(FakeClient([_msg("<1@x>", "ext@example.org", 1)]))
    assert rm.main([]) == 1
    out = capsys.readouterr().out
    assert "REPONSE-DUE" in out
    assert "ext@example.org" not in out  # aucune adresse rendue


def test_fil_deja_traite_rc0(patch_client):
    patch_client(FakeClient([
        _msg("<1@x>", "ext@example.org", 1),
        _msg("<2@x>", "lane@example.org", 2, refs=("<1@x>",)),
    ]))
    assert rm.main(["--fleet", "lane@example.org"]) == 0


def test_message_flotte_seul_ne_compte_pas_entrant(patch_client):
    patch_client(FakeClient([_msg("<1@x>", "lane@example.org", 1)]))
    assert rm.main(["--fleet", "lane@example.org"]) == 0


def test_boite_illisible_rc2_jamais_vide(patch_client, capsys):
    patch_client(UnreadableClient())
    assert rm.main([]) == 2
    assert "UNKNOWN" in capsys.readouterr().err


def test_json_ne_rend_ni_corps_ni_sujet_ni_adresse(patch_client, capsys):
    patch_client(FakeClient([_msg("<1@x>", "ext@example.org", 1, subject="Sujet prive secret")]))
    assert rm.main(["--json"]) == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload["state"] == "REPONSE-DUE" and payload["unanswered"] == 1
    assert len(payload["unanswered_refs"][0]) == 12
    assert "Sujet prive secret" not in json.dumps(payload)
    assert "ext@example.org" not in json.dumps(payload)


def test_evaluate_dernier_message_decide():
    report = rm.evaluate(
        [
            _msg("<1@x>", "ext@example.org", 1),
            _msg("<2@x>", "ext@example.org", 2, refs=("<1@x>",)),
        ],
        fleet_addresses=set(),
    )
    assert report.unanswered == 1 and report.threads == 1


def test_from_avec_nom_affiche_reconnu_comme_flotte():
    # P2 Hermes : un From nomme ("Dupont, Jean" <...>) doit compter comme
    # flotte quand l'adresse seule est dans la liste.
    report = rm.evaluate(
        [
            _msg("<1@x>", "ext@example.org", 1),
            _msg("<2@x>", '"Dupont, Jean" <jean.dupont@example.org>', 2, refs=("<1@x>",)),
        ],
        fleet_addresses={"jean.dupont@example.org"},
    )
    assert report.unanswered == 0 and report.threads == 1


def test_thread_key_normalise_casse_et_espaces():
    # P3 Hermes : References/Message-ID differing only by case must be one thread.
    report = rm.evaluate(
        [
            _msg("<A@X>", "ext@example.org", 1),
            _msg("<2@x>", "lane@example.org", 2, refs=(" <a@x> ",)),
        ],
        fleet_addresses={"lane@example.org"},
    )
    assert report.threads == 1 and report.unanswered == 0


def test_from_env_sans_secret_leve_unreadable(monkeypatch):
    monkeypatch.delenv("RECETTE_MAILBOX_HOST", raising=False)
    monkeypatch.delenv("RECETTE_MAILBOX_USER", raising=False)
    monkeypatch.delenv("RECETTE_MAILBOX_PASSWORD", raising=False)
    with pytest.raises(rm.MailboxUnreadable):
        rm.ImapMailboxClient.from_env()
