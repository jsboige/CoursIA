#!/usr/bin/env python3
r"""Relais du verdict de la garde des liens du site publie vers une issue (#35726).

Ce que l'issue demande (criteres 7 de #35726)
----------------------------------------------
« un echec de la garde sur ``main`` arrive a quelqu'un (commentaire unique
tenu a jour sur une issue, par exemple) au lieu de rester dans l'onglet
Actions ».

Le constat qui precede : un run rouge de ``site-links-post-deploy.yml`` ne
laisse de trace que dans l'onglet Actions. Mesure du 2026-12-30 (40 runs
lus du 29/12 20:17Z au 30/12 01:46Z) : 4 runs rouges (30/12 01:33Z, 29/12
23:41Z, 29/12 23:10Z, 29/12 22:56Z), et aucun suivi par issue. Le relais
ferme la boucle : **un seul
commentaire**, sur **une issue de suivi**, reecrit en place a chaque passage
(vert ou rouge), que la garde soit verte, rouge ou annulee.

Les formes utilisees (pas de mur, pas de ``@file``, pas de JSON piege)
-------------------------------------------------------------------------
* l'ecriture passe par ``guard_comment_upsert.py`` : recherche du
  commentaire bot portant le marqueur, puis PATCH en place -- jamais de
  creation en double (mur de commentaires) ;
* le corps est lu en **valeur d'argument** (``gh api -f body=<corps>``),
  jamais par ``-f body=@fichier`` : le prefixe ``@`` n'est expanse que par
  les champs types (``-F``), et ``-f body=@f.md`` posterait litteralement
  ``@f.md`` -- echec silencieux, corps inutile ;
* apres l'ecriture, le corps **publie** est relu et confronte a celui
  qu'on a voulu poster : deux predicats -- longueur minimale (un corps
  trivialement court est le signe du piege ``@``), et impossibilite de
  parser le corps en objet JSON portant une cle ``body`` (le piege jumeau,
  structurellement invisible pour le premier predicat).

Ce que ce module ne fait pas
-----------------------------
Il ne decide pas du verdict : il le **transporte**. La mesure reste le
travail de ``check_site_links.py`` et de ``check_jupyterlite_lot.py`` ; ce
module ne fait que composer un corps a partir de leur rapport JSON et des
``outcome`` des etapes du job.

Run local
----------
    python scripts/ci/site_links_relay.py --issue 35765 \
        --report .tmp/site_links.json --links-outcome failure \
        --lot-outcome success --run-url https://github.com/jsboige/CoursIA/actions/runs/1 \
        --dry-run
"""
from __future__ import annotations

import argparse
import json
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Optional

# Le module voisin est dans le meme dossier.
sys.path.insert(0, str(Path(__file__).resolve().parent))

import guard_comment_upsert as gcu  # noqa: E402

#: Marqueur HTML du commentaire : permet de le retrouver au passage suivant.
MARKER = "<!-- site-links-post-deploy -->"

#: Nombre de liens casses cites dans le corps (le rapport porte la totalite).
MAX_LISTED = 15

#: Longueur minimale du corps publie : en dessous, le corps est un piege.
MIN_BODY_LENGTH = 100

#: Issue de suivi du verdict de la garde (remplie par le workflow).
DEFAULT_TRACKING_ISSUE = 35765


def _resolve_repo(explicit: Optional[str]) -> str:
    r"""`owner/name` du depot : explicite, sinon l'environnement, sinon `gh`."""
    if explicit:
        return explicit
    import os
    env = os.environ.get("GITHUB_REPOSITORY")
    if env:
        return env
    import subprocess
    proc = subprocess.run(
        ["gh", "repo", "view", "--json", "nameWithOwner",
         "--jq", ".nameWithOwner"],
        capture_output=True, text=True, encoding="utf-8",
        timeout=gcu.DEFAULT_TIMEOUT)
    if proc.returncode != 0:
        raise RuntimeError(
            "repo introuvable : --repo absent, GITHUB_REPOSITORY absent, "
            f"gh repo view a echoue: {proc.stderr.strip()}")
    return proc.stdout.strip()


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def verdict_of(links_outcome: str, lot_outcome: str) -> str:
    r"""Verdict du job a partir des ``outcome`` de ses deux etapes.

    ``success`` / ``failure`` / ``cancelled``. L'annulation prime : un job
    coupe par ``timeout-minutes`` ou remplace par un deploiement plus recent
    n'a pas de verdict, et le dire vaut mieux qu'un vert deduit d'une etape
    sautee.
    """
    outcomes = {links_outcome, lot_outcome}
    if "cancelled" in outcomes:
        return "cancelled"
    if "failure" in outcomes:
        return "failure"
    if outcomes <= {"success", "skipped"} and "success" in outcomes:
        return "success"
    # Toute autre combinaison (etape amont sautee, outcome inconnu) : le
    # verdict est inconnu, donc traite comme un echec a relayer.
    return "failure"


def _state_line(verdict: str, stamp: str) -> str:
    if verdict == "success":
        return f"**Garde des liens du site publie : VERT** — run du {stamp}"
    if verdict == "cancelled":
        return (f"**Garde des liens du site publie : RUN ANNULE** "
                f"— run du {stamp}")
    return f"**Garde des liens du site publie : ECHEC** — run du {stamp}"


def _links_lines(report: Optional[dict]) -> list[str]:
    r"""Les deux lignes de mesure du garde des liens."""
    if not report:
        return ["- Liens internes : **verdict indisponible** "
                "(le rapport n'a pas ete produit)"]
    extracted = report.get("extracted")
    checked = report.get("checked", 0)
    ok = report.get("ok", 0)
    broken = report.get("broken") or []
    raw = report.get("raw_ipynb") or []
    errors = report.get("instrument_errors") or []
    lines = [
        f"- Liens internes : **{len(broken)} casse(s)** sur {checked} "
        f"sonde(s) ({ok} repondant(s))"
        + (f" — {extracted} liens extraits" if extracted else ""),
        f"- Carnets `.ipynb` bruts : **{len(raw)}**",
        f"- Erreurs d'instrument : **{len(errors)}**",
    ]
    return lines


def build_body(verdict: str,
               report: Optional[dict],
               run_url: str,
               stamp: str,
               lot_outcome: str) -> str:
    r"""Compose le corps du commentaire de suivi.

    Le corps porte toujours le marqueur (le passage suivant doit le
    retrouver) et se termine par la meme formule, quelle que soit la
    couleur : c'est un etat courant, pas un mur.
    """
    lines = [MARKER, "", _state_line(verdict, stamp), ""]
    if run_url:
        lines += [f"Run : {run_url}", ""]
    lines += _links_lines(report)
    lot = {"success": "vert", "failure": "**en echec**",
           "cancelled": "**annule**", "skipped": "saute"}.get(
               lot_outcome, lot_outcome)
    lines.append(f"- Lot JupyterLite : {lot}")

    if verdict == "failure":
        errors = (report or {}).get("instrument_errors") or []
        for err in errors[:MAX_LISTED]:
            lines.append(f"  - instrument : {err}")
        broken = (report or {}).get("broken") or []
        if broken:
            lines.append("")
            lines.append(f"Liens casses ({min(len(broken), MAX_LISTED)} "
                         f"premiers sur {len(broken)}) :")
            for entry in broken[:MAX_LISTED]:
                lines.append(f"- {entry.get('status')} {entry.get('url')}")
    elif verdict == "cancelled":
        lines.append("")
        lines.append(
            "Le job a ete coupe (`timeout-minutes`) ou remplace par un "
            "deploiement plus recent : le verdict de ce run est inconnu. "
            "Le passage suivant reecrit ce commentaire.")

    lines += [
        "",
        "Ce commentaire est l'etat courant de la garde du site publie sur "
        "`main` : il est reecrit en place a chaque passage (un run vert le "
        "reecrit en VERT), jamais empile. Dossier : #35726.",
    ]
    return "\n".join(lines)


def verify_published(published: Optional[str], sent: str) -> list[str]:
    r"""Predicats de relecture du corps publie (gh-posting-hygiene, regle 2).

    Retourne la liste des predicats violes (vide = conforme) :

    1. **longueur** : un corps publie de moins de ``MIN_BODY_LENGTH``
       caracteres trahit le piege ``-f body=@fichier`` (le prefixe ``@``
       n'est expanse que par les champs types) ;
    2. **structure** : un corps qui se parse en objet JSON portant une cle
       ``body`` est le piege jumeau -- long, donc invisible pour le
       premier predicat ;
    3. **identite** : le corps publie doit etre celui qu'on a voulu poster.
    """
    problems: list[str] = []
    if published is None:
        return ["corps publie illisible"]
    if len(published.strip()) < MIN_BODY_LENGTH:
        problems.append(
            f"corps publie trop court ({len(published.strip())} caracteres "
            f"< {MIN_BODY_LENGTH}) : signe du piege `-f body=@fichier`")
    try:
        parsed = json.loads(published)
    except (json.JSONDecodeError, TypeError):
        parsed = None
    if isinstance(parsed, dict) and "body" in parsed:
        problems.append(
            "corps publie parsable en objet JSON portant une cle `body` : "
            "piege jumeau, invisible pour le predicat de longueur")
    if published.strip() != sent.strip():
        problems.append("corps publie different du corps envoye")
    return problems


def relay(issue: int,
          body: str,
          repo: str,
          runner=None,
          timeout: int = gcu.DEFAULT_TIMEOUT) -> dict:
    r"""Ecrit (ou reecrit) le commentaire de suivi et relit ce qui est paru.

    Le PATCH en place passe par ``guard_comment_upsert.upsert_comment`` :
    meme code, meme filtre d'auteur (les commentaires humains qui citent le
    marqueur ne sont jamais edites).
    """
    result = gcu.upsert_comment(issue, MARKER, body, repo,
                                 runner=runner, timeout=timeout)
    comment_id = result.get("comment_id")
    published = None
    if comment_id is not None:
        for comment in gcu.list_comments(issue, repo, runner, timeout):
            if comment.get("id") == comment_id:
                published = comment.get("body") or ""
                break
    problems = verify_published(published, body)
    result["published_length"] = len(published or "")
    result["problems"] = problems
    return result


def main(argv: Optional[list] = None, runner=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--issue", type=int, default=DEFAULT_TRACKING_ISSUE,
                        help="issue de suivi du verdict de la garde.")
    parser.add_argument("--report", default=None,
                        help="rapport JSON du garde des liens "
                             "(sortie de `check_site_links.py --json`).")
    parser.add_argument("--links-outcome", default="success",
                        help="outcome de l'etape des liens "
                             "(success|failed|failure|cancelled|skipped).")
    parser.add_argument("--lot-outcome", default="success",
                        help="outcome de l'etape du lot JupyterLite.")
    parser.add_argument("--run-url", default="",
                        help="URL du run (lien vers les logs).")
    parser.add_argument("--stamp", default=None,
                        help="horodatage UTC du verdict (defaut: maintenant).")
    parser.add_argument("--repo", default=None,
                        help="owner/name. Defaut : GITHUB_REPOSITORY.")
    parser.add_argument("--dry-run", action="store_true",
                        help="affiche le corps sans l'ecrire.")
    args = parser.parse_args(argv)

    report = None
    if args.report:
        try:
            report = json.loads(Path(args.report).read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            print(f"[site-links-relay] rapport illisible : {exc}",
                  file=sys.stderr)
            report = None

    verdict = verdict_of(args.links_outcome, args.lot_outcome)
    stamp = args.stamp or _utc_now()
    body = build_body(verdict, report, args.run_url, stamp, args.lot_outcome)

    if args.dry_run:
        print(body)
        return 0

    repo = _resolve_repo(args.repo)
    result = relay(args.issue, body, repo, runner=runner)
    print(json.dumps(result, ensure_ascii=False))
    if result.get("problems"):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
