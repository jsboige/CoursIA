"""Tests de la ronde de boite dediee (#33045) sur boite synthetique.

Aucun reseau, aucune boite reelle : le client est un faux injecte via
`build_client`, les messages sont des en-tetes synthetiques ; le transport
IMAP est simule par un faux `imaplib.IMAP4_SSL` qui enregistre ses commandes.
"""
from __future__ import annotations

import imaplib
import json
from datetime import datetime, timedelta, timezone
from typing import Any

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import recette_mailbox as rm  # noqa: E402


def _msg(mid, frm, minute, *, subject="Re: sujet", refs=(), in_reply_to=""):
    return rm.Message(
        message_id=mid,
        from_addr=frm,
        subject=subject,
        date=datetime(2026, 12, 20, 9, minute, tzinfo=timezone.utc),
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
    # P3 Hermes : deux References/Message-ID qui ne different que par la casse
    # doivent designer un seul fil.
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


# --- Transport IMAP simule et dates sans fuseau (revue ai-01 du 22/12) ---

# Forme valide de la commande FETCH (RFC 3501, BODY.PEEK[HEADER.FIELDS ...]).
COMMANDE_FETCH_ATTENDUE = (
    "(BODY.PEEK[HEADER.FIELDS (MESSAGE-ID FROM SUBJECT DATE REFERENCES IN-REPLY-TO)])"
)


def _entetes_bruts(
    message_id: str,
    *,
    frm: str = "ext@example.org",
    date: str = "Mon, 21 Dec 2026 10:00:00 +0000",
    sujet: str = "Sujet synthetique",
    references: str = "",
    in_reply_to: str = "",
) -> bytes:
    """En-tetes synthetiques, tels qu'un serveur IMAP les rend pour un message."""
    lignes = [f"Message-ID: {message_id}", f"From: {frm}", f"Subject: {sujet}", f"Date: {date}"]
    if references:
        lignes.append(f"References: {references}")
    if in_reply_to:
        lignes.append(f"In-Reply-To: {in_reply_to}")
    return ("\r\n".join(lignes) + "\r\n\r\n").encode("utf-8")


def _msg_depuis_entetes(message_id: str, **kwargs: Any) -> rm.Message:
    """Message construit par le parseur du module, comme en production."""
    return rm._parse_headers(_entetes_bruts(message_id, **kwargs))


class FakeImap4SSL:
    """Faux `imaplib.IMAP4_SSL` : aucun reseau, les commandes sont enregistrees.

    `fetch` rend la forme qu'imaplib produirait pour une reponse FETCH : une
    liste dont le premier element est le couple (prefixe, octets des en-tetes),
    suivie de la parenthese fermante. Aucune methode d'ecriture (`store`,
    `expunge`, `append`) n'existe : l'appeler echouerait.
    """

    def __init__(self, entetes_par_id: dict[bytes, bytes]) -> None:
        self._entetes = entetes_par_id
        self.appels: list[tuple[Any, ...]] = []
        self.fetches: list[tuple[bytes, str]] = []

    def login(self, user: str, password: str) -> tuple[str, list[bytes]]:
        self.appels.append(("login", user))  # le mot de passe n'est jamais garde
        return "OK", [b"OK"]

    def select(self, folder: str = "INBOX", readonly: bool = False) -> tuple[str, list[bytes]]:
        self.appels.append(("select", folder, readonly))
        return "OK", [str(len(self._entetes)).encode("ascii")]

    def search(self, charset: str | None, *criteria: str) -> tuple[str, list[bytes]]:
        self.appels.append(("search", criteria))
        return "OK", [b" ".join(self._entetes)]

    def fetch(self, message_set: bytes, message_parts: str) -> tuple[str, list[Any]]:
        self.fetches.append((message_set, message_parts))
        prefixe = message_set + (
            b" (BODY[HEADER.FIELDS (MESSAGE-ID FROM SUBJECT DATE REFERENCES IN-REPLY-TO)]"
        )
        return "OK", [(prefixe, self._entetes[message_set]), b")"]

    def logout(self) -> tuple[str, list[bytes]]:
        self.appels.append(("logout",))
        return "BYE", [b"LOGOUT"]


def test_fetch_emet_exactement_body_peek_header_fields(monkeypatch):
    # Bloquant 1 (revue ai-01) : `RFC822.PEEK HEADER` ne figure pas dans la
    # grammaire FETCH de la RFC 3501 ; un serveur conforme repond `BAD`, et
    # toute boite reelle non vide sortait en rc 2. Le transport est simule :
    # la commande emise pour chaque message doit etre exactement la forme
    # valide, sans `RFC822.PEEK`.
    faux = FakeImap4SSL({
        b"1": _entetes_bruts("<a@x>"),
        b"2": _entetes_bruts("<b@x>", frm="lane@example.org", references="<a@x>"),
    })
    monkeypatch.setattr(imaplib, "IMAP4_SSL", lambda host, port: faux)
    client = rm.ImapMailboxClient("imap.example.org", "compte@example.org", "synthetique")

    messages = client.list_messages()

    assert faux.fetches == [
        (b"1", COMMANDE_FETCH_ATTENDUE),
        (b"2", COMMANDE_FETCH_ATTENDUE),
    ]
    assert [m.message_id for m in messages] == ["<a@x>", "<b@x>"]
    assert messages[1].references == ("<a@x>",)
    # Lecture seule : dossier ouvert en EXAMINE (readonly=True), puis LOGOUT.
    assert faux.appels[1] == ("select", "INBOX", True)
    assert faux.appels[-1] == ("logout",)


def test_commande_fetch_et_entetes_lus_ont_la_meme_source():
    # `_HEADERS` est la source unique : la commande cite ses noms en majuscules
    # et `_parse_headers` lit chacun des six champs demandes.
    champs_demandes = rm._FETCH_COMMAND.removeprefix(
        "(BODY.PEEK[HEADER.FIELDS ("
    ).removesuffix(")])").split()
    assert champs_demandes == [nom.upper() for nom in rm._HEADERS.split()]
    assert champs_demandes == [
        "MESSAGE-ID", "FROM", "SUBJECT", "DATE", "REFERENCES", "IN-REPLY-TO",
    ]
    msg = rm._parse_headers(
        _entetes_bruts("<r@x>", references="<p1@x> <p2@x>", in_reply_to="<p1@x>")
    )
    assert msg.message_id == "<r@x>"
    assert msg.from_addr == "ext@example.org"
    assert msg.subject == "Sujet synthetique"
    assert msg.date == datetime(2026, 12, 21, 10, 0, tzinfo=timezone.utc)
    assert msg.references == ("<p1@x>", "<p2@x>")
    assert msg.in_reply_to == "<p1@x>"


def test_date_naive_0000_ou_sans_fuseau_est_lue_comme_utc():
    # Bloquant 2 (revue ai-01) : parsedate_to_datetime rend une datetime naive
    # pour un fuseau `-0000` (RFC 5322 : fuseau inconnu) comme pour une date
    # sans fuseau. `_parse_headers` les fixe en UTC ; une date avec fuseau
    # garde le sien.
    naive_0000 = _msg_depuis_entetes("<n@x>", date="Mon, 21 Dec 2026 10:00:00 -0000")
    assert naive_0000.date == datetime(2026, 12, 21, 10, 0, tzinfo=timezone.utc)
    sans_fuseau = _msg_depuis_entetes("<s@x>", date="Mon, 21 Dec 2026 10:00:00")
    assert sans_fuseau.date == datetime(2026, 12, 21, 10, 0, tzinfo=timezone.utc)
    aware_0100 = _msg_depuis_entetes("<a@x>", date="Mon, 21 Dec 2026 11:00:00 +0100")
    assert aware_0100.date == datetime(2026, 12, 21, 11, 0, tzinfo=timezone(timedelta(hours=1)))


def test_fil_mele_date_naive_0000_et_aware_0100_externe_en_dernier(patch_client):
    # Bloquant 2 (revue ai-01) : melanger une date naive (`-0000`) et une date
    # aware (`+0100`) dans un meme fil levait TypeError au tri de `evaluate`.
    # La naive vaut 23:30 UTC : elle suit la reponse de la flotte (23:45 +0100,
    # soit 22:45 UTC) et le fil est bien « reponse due ». Les messages sont
    # donnes dans l'ordre inverse : le tri doit les remettre en ordre.
    # Lue en heure locale UTC+1, la naive precederait la reponse et le fil
    # passerait a tort pour traite : le verdict distingue « naive = UTC ».
    patch_client(FakeClient([
        _msg_depuis_entetes(
            "<e@x>", frm="ext@example.org",
            date="Mon, 21 Dec 2026 23:30:00 -0000", references="<f@x>",
        ),
        _msg_depuis_entetes(
            "<f@x>", frm="lane@example.org", date="Mon, 21 Dec 2026 23:45:00 +0100",
        ),
    ]))
    assert rm.main(["--fleet", "lane@example.org"]) == 1


def test_fil_mele_date_naive_et_aware_reponse_flotte_en_dernier_rc0(patch_client):
    # Meme melange, ordre inverse : l'externe date en `-0000` (10:00 UTC)
    # precede la reponse de la flotte (12:00 +0100, soit 11:00 UTC) et le fil
    # est traite. Donne dans l'ordre inverse, un tri qui n'aurait pas lieu
    # laisserait l'externe en dernier et rendrait rc 1.
    patch_client(FakeClient([
        _msg_depuis_entetes(
            "<f@x>", frm="lane@example.org", date="Mon, 21 Dec 2026 12:00:00 +0100",
            references="<e@x>",
        ),
        _msg_depuis_entetes(
            "<e@x>", frm="ext@example.org", date="Mon, 21 Dec 2026 10:00:00 -0000",
        ),
    ]))
    assert rm.main(["--fleet", "lane@example.org"]) == 0
