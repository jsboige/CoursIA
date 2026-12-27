#!/usr/bin/env python3
"""Attendre le reset annonce d'un quota GitHub, ou dire qu'il ne faut pas attendre.

Usage CI (#30383 volet 2) : apres un televersement SARIF en echec, decide si une
reprise vaut le coup -- et attend le reset annonce quand il est proche.

Discriminant : le quota est lu a la source (`gh api rate_limit`, appel qui ne
consomme rien). Trois issues, trois gestes :

  quota epuise, reset dans la borne   -> attendre jusqu'au reset, `retente=1`
  quota epuise, reset hors de la borne -> ne pas attendre, `retente=0`
  quota non epuise, ou illisible       -> `retente=1` sans attendre

La troisieme ligne est deliberee : si le quota est revenu entre l'echec et la
mesure, le reset est deja passe et un essai suffit ; si la lecture est
impossible, on ne pretend rien et un essai coute un appel. Un `retente=0` sur
quota non epuise serait la seule reponse fausse : il ferait echouer un
televersement rejouable.

Sortie : des lignes `cle=valeur` sur stdout, la derniere etant `retente=0|1`.
L'appelant n'a rien d'autre a parser. Exit 0 des qu'une decision est prise (le
verdict est publie par l'appelant) ; 2 sur un appel malforme.

Le contrat est **une cle par ligne** : `retente=0|1` et `reset_at=<instant ISO>`
sont deux lignes a part entiere. La premiere ligne (`quota=...`) est le resume
pour l'humain et ne porte aucune cle extractible -- `reset_at=` y figurait
aussi jusqu'au 2026-12-20, ce qui rendait l'extraction `sed -n
's/^reset_at=//p'` du workflow toujours vide. `reset_at=` sort vide quand
aucun reset n'est connu (quota libre, quota illisible, reset inconnu) : c'est
la seule reponse honnete, l'appelant decide alors quoi en faire.

Deux horloges, jamais melangees (lecon #26869 de `pr_gate`) : `reset` est un
instant EPOCH (secondes depuis 1970, en-tete `x-ratelimit-reset`), il se compare
a `time.time()`, lui aussi EPOCH. Aucune horloge monotone n'entre ici.
"""

from __future__ import annotations

import argparse
import json
import subprocess  # noqa: S404 -- `gh` est l'outil de lecture du depot
import sys
import time
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Callable

# Borne par defaut de l'attente, en secondes. 900 s : la jambe CodeQL mesuree
# (#30383, job 143981271769) a echoue a 03:48:50 pour un reset annonce a 11 min
# et des poussieres, et sa tentative 2 a rejoue l'analyse entiere (~10 min).
# Attendre le reset coute moins que rejouer l'analyse ; attendre une heure
# coute plus que tout. Le seuil vit ici, pas dans le workflow.
CAP_DEFAUT = 900.0

# Marge ajoutee a l'instant annonce : le compteur de GitHub se remet a jour au
# reset, pas a la seconde convenue.
MARGE_DEFAUT = 5.0


@dataclass(frozen=True)
class Lecture:
    """Ce que `gh api rate_limit` a repondu sur une ressource."""

    ok: bool
    restant: int | None = None
    reset: float | None = None
    raison: str = ""


@dataclass(frozen=True)
class Decision:
    """Ce que l'organe conseille, et la ligne qui le dit."""

    retente: bool
    attendre: float
    ligne: str
    # Instant du reset annonce, en ISO UTC, ou vide si aucun reset n'est connu.
    # Champ separe de `ligne` parce que le contrat de sortie est « une cle par
    # ligne » : `ligne` est le resume pour l'humain, `reset_at=` est la cle que
    # l'appelant extrait (`sed -n 's/^reset_at=//p'`).
    reset_at: str = ""


def decision(
    lecture: Lecture,
    maintenant: float,
    cap_seconds: float = CAP_DEFAUT,
    marge_seconds: float = MARGE_DEFAUT,
) -> Decision:
    """Decide sans effet de bord : testable avec une horloge injectee."""
    if not lecture.ok:
        return Decision(
            retente=True,
            attendre=0.0,
            ligne=f"quota=ILLISIBLE raison={lecture.raison or 'lecture vide'}",
        )

    restant = lecture.restant
    reset = lecture.reset
    if restant is None or restant > 0:
        return Decision(
            retente=True,
            attendre=0.0,
            ligne=f"quota=LIBRE restant={restant if restant is not None else '?'}",
        )

    if reset is None:
        return Decision(
            retente=True,
            attendre=0.0,
            ligne="quota=EPUISE restant=0 reset=inconnu",
        )

    delai = reset - maintenant
    instant = datetime.fromtimestamp(reset, tz=timezone.utc).strftime(
        "%Y-%m-%dT%H:%M:%SZ"
    )
    if delai <= 0:
        # Le reset annonce est deja passe : le compteur va se rafraichir, on
        # rejoue tout de suite.
        return Decision(
            retente=True,
            attendre=0.0,
            ligne=f"quota=EPUISE restant=0 reset_at={instant} deja_passe=1",
            reset_at=instant,
        )

    if delai > cap_seconds:
        return Decision(
            retente=False,
            attendre=0.0,
            ligne=(
                f"quota=EPUISE restant=0 reset_at={instant} "
                f"reset_dans={delai:.0f}s cap={cap_seconds:.0f}s"
            ),
            reset_at=instant,
        )

    attendre = delai + marge_seconds
    return Decision(
        retente=True,
        attendre=attendre,
        ligne=(
            f"quota=EPUISE restant=0 reset_at={instant} "
            f"reset_dans={delai:.0f}s attends={attendre:.0f}s"
        ),
        reset_at=instant,
    )


def lire_rate_limit(
    gh: str = "gh",
    timeout: float = 30.0,
    ressource: str = "core",
) -> Lecture:
    """Lit le quota a la source. Ne consomme pas de quota (`rate_limit` est gratuit)."""
    try:
        proc = subprocess.run(  # noqa: S603 -- argv fixe, pas de shell
            [gh, "api", "rate_limit"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return Lecture(ok=False, raison=f"{type(exc).__name__}")

    if proc.returncode != 0:
        detail = (proc.stderr or "").strip().splitlines()
        raison = detail[-1][:160] if detail else f"rc={proc.returncode}"
        return Lecture(ok=False, raison=f"gh_rc_{proc.returncode}: {raison}")

    return lecture_depuis_payload(proc.stdout, ressource=ressource)


def lecture_depuis_payload(texte: str, ressource: str = "core") -> Lecture:
    """Extrait `resources.<ressource>` (repli sur `rate`) d'une reponse `rate_limit`."""
    try:
        payload = json.loads(texte)
    except (TypeError, ValueError) as exc:
        return Lecture(ok=False, raison=f"json_invalide: {type(exc).__name__}")
    if not isinstance(payload, dict):
        return Lecture(ok=False, raison="payload_non_objet")

    bloc = payload.get("resources", {})
    if isinstance(bloc, dict) and isinstance(bloc.get(ressource), dict):
        source = bloc[ressource]
    elif isinstance(payload.get("rate"), dict):
        source = payload["rate"]
    else:
        return Lecture(ok=False, raison=f"ressource_{ressource}_absente")

    restant = source.get("remaining")
    reset = source.get("reset")
    if not isinstance(restant, int) or not isinstance(reset, (int, float)):
        return Lecture(ok=False, raison="champs_remaining_reset_absents")
    return Lecture(ok=True, restant=restant, reset=float(reset))


def main(
    argv: list[str] | None = None,
    *,
    maintenant: Callable[[], float] = time.time,
    dormir: Callable[[float], None] = time.sleep,
    lire: Callable[..., Lecture] = lire_rate_limit,
) -> int:
    parseur = argparse.ArgumentParser(description=__doc__)
    parseur.add_argument(
        "--cap-seconds",
        type=float,
        default=CAP_DEFAUT,
        help=f"borne de l'attente (defaut {CAP_DEFAUT:.0f} s)",
    )
    parseur.add_argument(
        "--margin-seconds",
        type=float,
        default=MARGE_DEFAUT,
        help=f"marge apres l'instant annonce (defaut {MARGE_DEFAUT:.0f} s)",
    )
    parseur.add_argument(
        "--resource",
        default="core",
        help="ressource du quota a lire (defaut core)",
    )
    parseur.add_argument(
        "--from-json",
        metavar="FICHIER",
        help="lire un payload `rate_limit` depuis un fichier au lieu d'appeler gh",
    )
    parseur.add_argument(
        "--dry-run",
        action="store_true",
        help="decider et imprimer, sans dormir",
    )
    args = parseur.parse_args(argv)

    if args.from_json:
        try:
            texte = Path(args.from_json).read_text(encoding="utf-8")
        except OSError as exc:
            print(f"quota=ILLISIBLE raison=from_json_{type(exc).__name__}")
            print("retente=1")
            return 0
        lecture = lecture_depuis_payload(texte, ressource=args.resource)
    else:
        lecture = lire(ressource=args.resource)

    verdict = decision(
        lecture,
        maintenant(),
        cap_seconds=args.cap_seconds,
        marge_seconds=args.margin_seconds,
    )
    print(verdict.ligne, flush=True)
    # Contrat de sortie : « une cle par ligne ». `quota=` est le resume pour
    # l'humain ; `reset_at=` est la CLE que l'appelant extrait. Les deux
    # portaient `reset_at=` jusqu'ici, mais sur la meme ligne de resume : un
    # `sed -n 's/^reset_at=//p'` ne trouvait donc jamais rien, et le verdict
    # rouge annoncait « reset non annonce » alors que l'heure etait connue
    # (mesure du 2026-12-20 : `wait_quota_reset.py --from-json` sur une charge
    # a reset fixe ne rend aucune ligne commencant par `reset_at=`).
    print(f"reset_at={verdict.reset_at}", flush=True)
    if verdict.attendre > 0 and not args.dry_run:
        dormir(verdict.attendre)
    print(f"retente={1 if verdict.retente else 0}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
