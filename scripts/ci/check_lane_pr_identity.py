#!/usr/bin/env python3
"""Garde ADVISORY d'IDENTITE d'ouverture des PR (#31403).

Le compte qui ouvre la PR decide de ce que `main` affiche : une PR fusionnee
en squash porte l'auteur du **compte qui a ouvert la PR**, pas l'identite git
des commits. Constat mesure dans #31403 : sur 400 commits de `main`, 86 %
portaient l'identite personnelle du mainteneur — la provenance de la flotte
n'etait pas lisible de l'exterieur.

Decision du mainteneur (2026-12-09 22:13Z, « Je suis d'accord ») et precision
du 2026-12-10 :

  * option (b) d'abord : une lane dont le **siege** a un compte ouvre ses PRs
    sous `GH_TOKEN=$(gh auth token --user <compte-machine>)` ;
  * option (a) en repli : une lane dont le siege n'a pas de compte ouvre sous
    son App de siege (`coursia-lane-<siege>[bot]`).

Ce que la garde mesure, et rien d'autre :

  * le body de la PR porte-t-il un tag `Grain:` de lane (donc : cette PR
    appartient a une lane) ?
  * si oui, le compte qui l'a ouverte est-il celui de CETTE lane ?

Verdicts :

  * ``SANS-TAG``          — pas de tag de lane : hors perimetre ;
  * ``IDENTITE-LANE``     — le compte est celui de la lane (compte de siege ou
                           App de siege) ;
  * ``EXEMPTE``           — la lane est dans la table d'exemptions, avec la
                           decision ecrite qui la justifie ;
  * ``SHARED-LOGIN``      — PR ouverte sous le login partage alors qu'elle
                           porte un tag de lane : **constat** ;
  * ``AUTRE-LANE``        — PR ouverte sous l'identite d'une autre lane ;
  * ``IDENTITE-INCONNUE`` — auteur ni compte de siege ni App de siege connus.

Le job est **ADVISORY** : il sort TOUJOURS en 0 et porte son verdict par des
annotations `::warning::`. ``--strict`` (usage local) rend 1 sur un constat.

Aucune valeur n'est lue ni affichee : seuls des logins et des noms de lane.

Usage :

    python scripts/ci/check_lane_pr_identity.py --pr 31403
    python scripts/ci/check_lane_pr_identity.py --pr 31403 --strict
    python scripts/ci/check_lane_pr_identity.py --pr 31403 --json
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

# Les identites de la flotte (comptes de siege, Apps de siege) ont UNE source
# de verite : `scripts/ci/gh_identity.py` (#17437). Cette garde n'en rederive
# aucune : elle les lit.
sys.path.insert(0, str(Path(__file__).resolve().parent))
try:  # pragma: no cover - le module est local au depot
    from gh_identity import (  # noqa: PLC0415
        APP_DOSSIER_LANES,
        APP_LOGIN_PREFIX,
        NOMINAL_SEAT_ACCOUNTS,
        SHARED_LOGIN,
        canonical_login,
    )
except ImportError as exc:  # pragma: no cover
    raise SystemExit(
        f"gh_identity introuvable ({exc}) — la garde d'identite ne peut pas "
        "mesurer sans la source de verite des identites de la flotte."
    ) from exc

# Tag `Grain:` -- premiere ligne du body de PR (cf .claude/rules/variation-protocol.md).
# Format : `Grain: <TIER>/<GENRE> -- lane <machine:workspace> -- prev: ...`
# (tiret long et tiret simple sont tous deux acceptes : la ponctuation n'est
# pas la cle de l'organe, la substance l'est).
GRAIN_RE = re.compile(r"^[ \t]*Grain:[ \t]*(?P<rest>.*)$", re.MULTILINE)
LANE_RE = re.compile(r"\blane[ \t]+(?P<lane>[A-Za-z0-9_.\-]+:[A-Za-z0-9_.\-]+)")

# Exemptions : chaque entree porte la DECISION ecrite qui la justifie. Une
# lane n'y entre que si son siege n'a pas de compte propre, ou si une decision
# ecrite epingle son ouverture de PR. La table est courte et chaque entree
# est auditable ; une exemption sans citation n'y entre pas.
EXEMPT_LANES: dict[str, str] = {
    "myia-ai-01:CoursIA-2": (
        "decision #19308 (2026-10-05) : le siege ai-01 porte DEUX lanes "
        "(coordinateur `myia-ai-01:CoursIA` et cette lane) ; l'ouverture de PR "
        "est epinglee sur le login partage `jsboige` parce que la levee de "
        "reserve B.0 exige l'auteur `jsboige` (`comment author must be "
        "'jsboige'`). Arbitrage du siege : coordinateur / owner."
    ),
}

# Verdict = constat : la PR porte un tag de lane et sort sous une identite
# qui n'est pas celle de la lane.
FINDING_VERDICTS = frozenset({"SHARED-LOGIN", "AUTRE-LANE", "IDENTITE-INCONNUE"})


def extract_lane(body: str | None) -> str | None:
    """Lane declaree par le tag `Grain:` du body (None si absent).

    Le tag est cherche sur TOUT le body, mais seule la **premiere ligne** qui
    porte `Grain:` fait foi : c'est elle que le protocole de variation impose
    en tete de body.
    """
    if not body:
        return None
    for match in GRAIN_RE.finditer(body):
        lane_match = LANE_RE.search(match.group("rest"))
        if lane_match:
            return lane_match.group("lane")
    return None


def lane_machine(lane: str) -> str:
    """Partie machine d'un couple `machine:workspace`."""
    return lane.split(":", 1)[0].strip()


def seat_suffix(machine: str) -> str:
    """Suffixe de siege : `myia-po-2025` -> `po-2025` (convention des Apps)."""
    return machine[len("myia-"):] if machine.startswith("myia-") else machine


def seat_account(machine: str) -> str | None:
    """Compte GitHub du siege (login NOMINAL), ou None s'il n'en existe pas.

    La table lue est `NOMINAL_SEAT_ACCOUNTS`, pas `HOST_ACCOUNTS` : la
    question posee ici est « ce login est-il l'identite de ce siege ? », et
    elle ne depend pas de l'existence du compte sur GitHub (mesure 404 du
    19/12 sur po-2024..po-2027 ; le plan #17437 Phase C les cree). La table
    des jetons (`HOST_ACCOUNTS`, comptes REELS) sert, elle, a resoudre un
    jeton : les deux questions ne se melangent pas.
    """
    table = {key.lower(): value for key, value in NOMINAL_SEAT_ACCOUNTS.items()}
    return table.get(machine.lower())


def seat_app_login(machine: str) -> str | None:
    """App GitHub du siege (`coursia-lane-po-2025[bot]`), ou None.

    Le roster des Apps de siege est FIGE dans `gh_identity`
    (`APP_DOSSIER_LANES`) : une App absente de cette table n'existe pas, et
    l'organe ne l'invente pas.
    """
    suffix = seat_suffix(machine)
    if suffix not in APP_DOSSIER_LANES:
        return None
    return f"{APP_LOGIN_PREFIX}{suffix}[bot]"


def expected_logins(lane: str) -> set[str]:
    """Logins acceptables pour une lane : son compte de siege et son App.

    Les identites sont **par siege** : deux workspaces du meme siege partagent
    le meme compte et la meme App.
    """
    machine = lane_machine(lane)
    logins = set()
    account = seat_account(machine)
    if account:
        logins.add(account)
    app = seat_app_login(machine)
    if app:
        logins.add(app)
    return logins


def known_fleet_logins() -> dict[str, str]:
    """{login normalise -> siege} pour TOUTES les identites de la flotte.

    Sert a distinguer « identite d'une AUTRE lane » de « identite inconnue ».
    """
    table: dict[str, str] = {}
    for machine, account in NOMINAL_SEAT_ACCOUNTS.items():
        table[account.lower()] = machine
    for suffix in APP_DOSSIER_LANES:
        table[f"{APP_LOGIN_PREFIX}{suffix}[bot]".lower()] = f"myia-{suffix}"
    return table


def classify(author: str | None, body: str | None) -> tuple[str, list[str]]:
    """(verdict, lignes) — pur, testable sans reseau.

    Le verdict nomme une SITUATION ; il ne classe pas une personne. Aucun
    login n'est compare a une liste de comptes « suspects » : la seule
    question posee est « le compte qui ouvre est-il celui de la lane ? ».
    """
    lane = extract_lane(body)
    if not lane:
        return "SANS-TAG", [
            "SANS-TAG : la PR ne porte pas de tag `Grain:` de lane — hors "
            "perimetre de la garde."
        ]

    # (#32416) Le client `gh` rend une App de siege sous la forme
    # `app/<slug>` ; la forme canonique du depot est `<slug>[bot]`. Sans
    # cette normalisation, une PR ouverte sous son App de siege etait
    # classee IDENTITE-INCONNUE : un faux ecart sur chaque PR conforme.
    login = canonical_login(author)
    lowered = login.lower()
    machine = lane_machine(lane)

    if lowered == SHARED_LOGIN:
        if lane in EXEMPT_LANES:
            return "EXEMPTE", [
                f"EXEMPTE : lane `{lane}` — {EXEMPT_LANES[lane]}"
            ]
        return "SHARED-LOGIN", [
            f"SHARED-LOGIN : la PR porte le tag de lane `{lane}` mais est "
            f"ouverte sous le login partage `{SHARED_LOGIN}`.",
            f"  identites attendues pour cette lane : "
            f"{sorted(expected_logins(lane)) or ['aucune — siege sans compte']}",
            "  effet : l'auteur affiche sur `main` sera l'identite "
            "personnelle du mainteneur — la provenance de la lane est "
            "illisible de l'exterieur.",
        ]

    attendus = {item.lower() for item in expected_logins(lane)}
    if lowered in attendus:
        return "IDENTITE-LANE", [
            f"IDENTITE-LANE : la PR est ouverte sous `{login}` — identite de "
            f"la lane `{lane}`."
        ]

    siege = known_fleet_logins().get(lowered)
    if siege and siege.lower() != machine.lower():
        return "AUTRE-LANE", [
            f"AUTRE-LANE : la PR porte le tag de lane `{lane}` mais est "
            f"ouverte sous l'identite du siege `{siege}`."
        ]

    attendus_texte = sorted(expected_logins(lane))
    return "IDENTITE-INCONNUE", [
        f"IDENTITE-INCONNUE : auteur `{login}` pour la lane `{lane}` — "
        f"ni compte de siege ni App de siege connus "
        f"(attendu : {attendus_texte or ['aucune — siege sans compte']})."
    ]


def fetch_pr(pr_number: int, repo: str) -> dict:
    """{author, body} de la PR (via `gh pr view`). Lève en cas d'échec.

    La forme `--json body,author` est celle que l'inventaire
    `body_consuming_guards.py` RECONNAIT (canal `api-gh`) : c'est elle qui
    declare ce script consommateur du body, et donc ce qui fait que le
    workflow qui l'appelle est classé PR_METADATA_DEPENDENT et rejoue sur
    une edition de body. Une forme non reconnue (un `gh api --jq` composite)
    ferait classer le workflow CONTENT_ONLY : le garde ne rejouerait pas sur
    l'edition du body -- celle qui porte le tag `Grain:` apres coup.
    """
    proc = subprocess.run(
        ["gh", "pr", "view", str(pr_number), "--repo", repo,
         "--json", "body,author"],
        capture_output=True, text=True, encoding="utf-8", timeout=60,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"gh pr view {pr_number} : rc={proc.returncode} "
            f"{proc.stderr.strip()[:200]}"
        )
    data = json.loads(proc.stdout or "{}")
    author = data.get("author")
    login = author.get("login") if isinstance(author, dict) else None
    return {"author": login, "body": data.get("body")}


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument("--pr", required=True, type=int,
                        help="numero de PR a controler")
    parser.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY",
                                                         "jsboige/CoursIA"),
                        help="depot 'owner/repo' (defaut : GITHUB_REPOSITORY)")
    parser.add_argument("--strict", action="store_true",
                        help="sort 1 sur un constat (usage local ; en CI la "
                             "garde reste advisory et sort toujours 0)")
    parser.add_argument("--json", action="store_true",
                        help="sortie JSON")
    args = parser.parse_args()

    try:
        pr = fetch_pr(args.pr, args.repo)
    except (RuntimeError, OSError, json.JSONDecodeError) as exc:
        if args.json:
            print(json.dumps({"status": "UNKNOWN", "reason": str(exc)},
                             ensure_ascii=False))
        else:
            print(f"UNKNOWN : mesure impossible ({exc}) — aucun constat "
                  f"n'est porte sur la PR.")
        return 2

    verdict, lines = classify(pr.get("author"), pr.get("body"))
    payload = {
        "status": "OK" if verdict not in FINDING_VERDICTS else "FINDING",
        "verdict": verdict,
        "pr": args.pr,
        "lines": lines,
    }
    if args.json:
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    else:
        for line in lines:
            print(line)
    if args.strict and verdict in FINDING_VERDICTS:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
