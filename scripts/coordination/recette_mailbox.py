#!/usr/bin/env python3
"""Ronde de la boite dediee aux recetteurs, en lecture seule (#33045, pli 2 de #32850).

Une ronde liste les fils de la boite dediee et dit si une reponse est due par
la flotte. Elle tourne aujourd'hui depuis un repertoire de travail d'un seul
siege, hors depot ; ce module la porte dans le depot, generique : le compte
est lu dans l'environnement, aucune adresse ni secret n'est en dur.

Inventaire fait avant le port : aucun client IMAP reutilisable n'existe dans
le depot (recherche sur `imaplib`/`IMAP4` : aucun module de coordination) ;
`recette_due.py` mesure les commentaires d'issues GitHub, ce n'est pas le
transport de courriel et il reste inchange (#32127). Le port reutilise donc
la discipline de `recette_due.py` (rc 0/1/2, sorties etat + compteurs) et
l'interface de lecture de la ronde d'origine (lire les en-tetes, jamais
repondre, jamais modifier un drapeau), avec un client injectable : la
decision est une fonction pure testable sur boite synthetique, le transport
IMAP n'est qu'une implementation.

Lecture seule : `FETCH (RFC822.PEEK HEADER)` — aucun `SEEN` pose, aucun
envoi, aucune modification de boite. Seuls les en-tetes sont lus.

Regle de decision : un fil est « reponse due » si son dernier message vient
d'un destinataire externe (adresse hors de la liste flotte) et qu'aucun
message de la flotte ne le suit. Un message envoye par la flotte ne compte
jamais comme message entrant. Une boite illisible rend rc 2 et n'est jamais
comptee comme vide.

Diagnostic : seuls les etats, les compteurs et des references opaques de fil
(premier bloc du hachage du cle de fil) sont rendus ; aucun corps, aucun
sujet, aucune adresse, aucun identifiant d'authentification.

Configuration (environnement uniquement, sans defaut pour les secrets) :
  RECETTE_MAILBOX_HOST      hote IMAP (requis)
  RECETTE_MAILBOX_PORT      port (defaut 993)
  RECETTE_MAILBOX_USER      identifiant (requis)
  RECETTE_MAILBOX_PASSWORD  mot de passe (requis, jamais affiche)
  RECETTE_MAILBOX_FOLDER    dossier lu (defaut INBOX)
  RECETTE_FLEET_ADDRESSES   adresses de la flotte, separees par des virgules
                            (defaut : aucune adresse flotte connue)

    python scripts/coordination/recette_mailbox.py [--json]

Sorties : rc 0 = boite lue, aucune reponse due ;
rc 1 = une ou plusieurs reponses dues par la flotte ;
rc 2 = acces refuse ou lecture incomplete (boite illisible, jamais vide).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
from dataclasses import dataclass, field
from datetime import datetime, timezone
from email.parser import BytesParser
from email.policy import default as email_policy
from email.utils import parseaddr, parsedate_to_datetime
from typing import Protocol, Sequence

# En-tetes lus uniquement ; le corps n'est jamais demande au serveur.
_HEADERS = "Message-ID From Subject Date References In-Reply-To"


@dataclass(frozen=True)
class Message:
    """En-tetes d'un message. `body` n'existe pas ici par construction."""

    message_id: str
    from_addr: str
    subject: str
    date: datetime | None = None
    references: tuple[str, ...] = ()
    in_reply_to: str = ""

    @property
    def thread_key(self) -> str:
        """Cle de fil : premier Reference, sinon In-Reply-To, sinon Message-ID
        (racine du fil), sinon sujet normalise."""
        if self.references:
            return self.references[0].strip().lower()
        if self.in_reply_to:
            return self.in_reply_to.strip().lower()
        if self.message_id:
            return self.message_id.strip().lower()
        return "subject:" + " ".join(self.subject.strip().lower().split())


@dataclass
class MailboxReport:
    total: int = 0
    threads: int = 0
    unanswered: int = 0
    fleet_only: int = 0
    unanswered_refs: list[str] = field(default_factory=list)


class MailboxUnreadable(Exception):
    """Acces refuse ou lecture incomplete : la boite n'est pas lisible."""


class MailboxClient(Protocol):
    """Lecture seule : renvoie les en-tetes des messages du dossier."""

    def list_messages(self) -> list[Message]:
        ...


def _sender_address(from_addr: str) -> str:
    """Adresse seule d'un en-tete `From` (nom affiche compris), en minuscules.

    Un `From: "Dupont, Jean" <jean.dupont@example.org>` doit etre reconnu
    comme la flotte quand `jean.dupont@example.org` figure dans la liste :
    comparer le header brut ne reconnait que le litteral complet.
    """
    return parseaddr(from_addr)[1].strip().lower()


def _opaque_ref(thread_key: str) -> str:
    """Reference opaque d'un fil : aucun contenu lisible du message."""
    return hashlib.sha256(thread_key.encode("utf-8")).hexdigest()[:12]


def evaluate(messages: Sequence[Message], fleet_addresses: set[str]) -> MailboxReport:
    """Decision pure : compte les fils sans reponse de la flotte.

    Un message est « flotte » si son adresse d'origine (insensible a la
    casse) figure dans `fleet_addresses`. Dans chaque fil, seul le dernier
    message compte : externe -> reponse due ; flotte -> fil traite. Un fil
    dont tous les messages viennent de la flotte n'est jamais un message
    entrant.
    """
    fleet = {_sender_address(a) for a in fleet_addresses if a.strip()}
    threads: dict[str, list[Message]] = {}
    for msg in messages:
        threads.setdefault(msg.thread_key, []).append(msg)

    report = MailboxReport(total=len(messages), threads=len(threads))
    for thread in threads.values():
        ordered = sorted(thread, key=lambda m: (m.date or datetime.min.replace(tzinfo=timezone.utc)))
        if all(_sender_address(m.from_addr) in fleet for m in ordered):
            report.fleet_only += 1
            continue
        if _sender_address(ordered[-1].from_addr) not in fleet:
            report.unanswered += 1
            report.unanswered_refs.append(_opaque_ref(ordered[0].thread_key))
    report.unanswered_refs.sort()
    return report


def verdict(report: MailboxReport) -> tuple[int, str]:
    """(rc, etat) : 1 si une reponse est due, 0 sinon (boite lue)."""
    if report.unanswered:
        return 1, "REPONSE-DUE"
    return 0, "OK"


def render_text(report: MailboxReport) -> str:
    rc, state = verdict(report)
    lines = [
        f"{state}: {report.total} message(s), {report.threads} fil(s), "
        f"{report.unanswered} reponse(s) due(s), {report.fleet_only} fil(s) flotte uniquement."
    ]
    for ref in report.unanswered_refs:
        lines.append(f"  REPONSE-DUE ref={ref}")
    return "\n".join(lines)


def render_json(report: MailboxReport) -> str:
    rc, state = verdict(report)
    return json.dumps(
        {
            "state": state,
            "rc": rc,
            "total": report.total,
            "threads": report.threads,
            "unanswered": report.unanswered,
            "fleet_only": report.fleet_only,
            "unanswered_refs": list(report.unanswered_refs),
        },
        ensure_ascii=False,
        indent=1,
    )


def _parse_headers(raw: bytes) -> Message:
    msg = BytesParser(policy=email_policy).parsebytes(raw)
    date = None
    if msg.get("Date"):
        try:
            date = parsedate_to_datetime(msg["Date"])
        except (TypeError, ValueError):
            date = None
    refs = tuple(msg.get_all("References", [])[0].split()) if msg.get("References") else ()
    return Message(
        message_id=msg.get("Message-ID", ""),
        from_addr=msg.get("From", ""),
        subject=msg.get("Subject", ""),
        date=date,
        references=refs,
        in_reply_to=msg.get("In-Reply-To", ""),
    )


class ImapMailboxClient:
    """Client IMAP lecture seule, configure par l'environnement uniquement."""

    def __init__(self, host: str, user: str, password: str,
                 port: int = 993, folder: str = "INBOX") -> None:
        self._host = host
        self._port = port
        self._user = user
        self._password = password
        self._folder = folder

    @classmethod
    def from_env(cls) -> "ImapMailboxClient":
        host = os.environ.get("RECETTE_MAILBOX_HOST", "").strip()
        user = os.environ.get("RECETTE_MAILBOX_USER", "").strip()
        password = os.environ.get("RECETTE_MAILBOX_PASSWORD", "")
        if not host or not user or not password:
            raise MailboxUnreadable(
                "configuration IMAP incomplete (RECETTE_MAILBOX_HOST/USER/PASSWORD)"
            )
        try:
            port = int(os.environ.get("RECETTE_MAILBOX_PORT", "993"))
        except ValueError as exc:
            raise MailboxUnreadable("RECETTE_MAILBOX_PORT non numerique") from exc
        return cls(
            host=host,
            user=user,
            password=password,
            port=port,
            folder=os.environ.get("RECETTE_MAILBOX_FOLDER", "INBOX").strip() or "INBOX",
        )

    def list_messages(self) -> list[Message]:
        import imaplib

        try:
            client = imaplib.IMAP4_SSL(self._host, self._port)
            try:
                client.login(self._user, self._password)
                status, _ = client.select(self._folder, readonly=True)
                if status != "OK":
                    raise MailboxUnreadable(f"dossier {self._folder!r} injoignable")
                status, ids = client.search(None, "ALL")
                if status != "OK":
                    raise MailboxUnreadable("recherche des messages impossible")
                messages: list[Message] = []
                for msg_id in ids[0].split():
                    status, data = client.fetch(msg_id, f"(RFC822.PEEK HEADER)")
                    if status != "OK" or not data or not data[0]:
                        raise MailboxUnreadable("lecture d'un message incomplete")
                    messages.append(_parse_headers(data[0][1]))
                return messages
            finally:
                try:
                    client.logout()
                except Exception:
                    pass
        except MailboxUnreadable:
            raise
        except Exception as exc:  # acces refuse, reseau, TLS : jamais « vide »
            raise MailboxUnreadable(f"boite illisible : {type(exc).__name__}") from exc


def _fleet_from_env() -> set[str]:
    return {a.strip() for a in os.environ.get("RECETTE_FLEET_ADDRESSES", "").split(",") if a.strip()}


def build_client() -> MailboxClient:
    """Point d'entree du transport : remplace par les tests (boite synthetique)."""
    return ImapMailboxClient.from_env()


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--json", action="store_true", help="sortie JSON (etats et compteurs seuls)")
    parser.add_argument("--fleet", help="adresses flotte separees par des virgules (defaut : RECETTE_FLEET_ADDRESSES)")
    args = parser.parse_args(argv)

    try:
        client = build_client()
        messages = client.list_messages()
    except MailboxUnreadable as exc:
        print(f"UNKNOWN: boite illisible ({exc})", file=sys.stderr)
        return 2

    fleet = {a.strip() for a in args.fleet.split(",") if a.strip()} if args.fleet else _fleet_from_env()
    report = evaluate(messages, fleet)
    print(render_json(report) if args.json else render_text(report))
    return verdict(report)[0]


if __name__ == "__main__":
    sys.exit(main())
