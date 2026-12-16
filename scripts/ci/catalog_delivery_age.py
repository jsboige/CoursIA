#!/usr/bin/env python3
"""La promesse de la publication quotidienne du catalogue (#28962).

L'organe `scripts/ci/check_catalog_freshness.py` mesure la **DIVERGENCE**
du catalogue de `main`. Il ne mesure pas la **LIVRAISON** : un catalogue
peut etre divergent precisement parce que personne n'a fusionne la
livraison. La promesse de #28962 est la seconde : la livraison doit
atterrir sur `main`, chaque jour.

Mesure : l'age du dernier atterrissage de la livraison sur la branche par
defaut. Le git seul suffit (aucun appel reseau, aucun checkout) : la
livraison atterrit en squash-merge, donc le commit porte le sujet du
vehicule (`chore(catalog): scheduled auto-regenerate`).

**Ce qui est mesure, c'est un SUJET.** `--grep` de git filtre sur le
message **complet** (sujet + corps) : un commit de documentation qui se
contenterait de *citer* le titre du vehicule, ou un `Revert` qui le
reporterait, serait alors lu comme un atterrissage — et une livraison
vieille de cinq jours serait lue « promesse tenue ». L'organe lit donc les
sujets (`%s`) et n'accepte que le prefixe du vehicule suivi d'un suffixe
**verifie** (voir `LANDING_SUFFIXES`).

Verdicts :

* `PROMISE KEPT` (exit 0) -- le dernier atterrissage est plus recent que
  le seuil ;
* `PROMISE BROKEN` (exit 1) -- il est plus ancien que le seuil ;
* `NO LANDING EVER` (exit 1) -- la branche ne porte aucune trace d'un
  atterrissage ;
* exit 2 -- instrument incomplet (ref illisible, git absent, sortie
  illisible) : **fail-CLOSED**, jamais un « promesse tenue » par defaut.

Usage :

    python scripts/ci/catalog_delivery_age.py [--ref origin/main]
        [--max-age-days 2] [--pattern <texte>] [--json]

`--now` (ISO 8601) existe pour les tests : l'age se mesure contre une
horloge injectee, pas contre l'horloge de la machine.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from datetime import datetime, timedelta, timezone

#: Sujet du commit d'atterrissage de la livraison (squash-merge du vehicule).
DEFAULT_PATTERN = "chore(catalog): scheduled auto-regenerate"

#: Suffixes de sujet **verifies** — la liste est close, un sujet qui n'en
#: porte aucun n'est pas un atterrissage.
#:
#: * vide — le commit du vehicule tel quel (branche de livraison) ;
#: * ` (#<PR>)` — le sujet du squash-merge de GitHub : la PR de livraison ne
#:   porte qu'un commit, donc GitHub reprend son message et ajoute la PR
#:   (mesure sur `origin/main` le 2026-12-16 : 12 atterrissages, tous de
#:   cette forme — `(#31479)`, `(#30616)`, `(#30317)`, ...) ;
#: * ` (long-lived PR)` — le titre long du vehicule #31479.
#:
#: Un sujet qui ne fait que **citer** le titre du vehicule — un commit de
#: documentation, un `Revert` — est rejete : le matcher est ancre sur le
#: prefixe et n'accepte que ces suffixes.
LANDING_SUFFIXES: tuple[str, ...] = (" (long-lived PR)",)

#: Seuil par defaut : meme convention que l'organe de fraicheur
#: (`--max-age-days` de `check_catalog_freshness.py`).
DEFAULT_MAX_AGE_DAYS = 2.0

EXIT_KEPT = 0
EXIT_BROKEN = 1
EXIT_INSTRUMENT = 2


def _run_git(args: list[str], cwd: str | None = None) -> str:
    """Execute git et renvoie stdout. Leve en cas d'echec.

    Un git **absent** leve `FileNotFoundError` (une `OSError`), pas
    `RuntimeError` : sans la conversion ci-dessous, le code 2 promis
    (`EXIT_INSTRUMENT`, fail-CLOSED) ne serait pas rendu et l'appelant
    verrait remonter une `OSError` — l'instrument echouerait au lieu de
    dire « je ne sais pas mesurer ».
    """
    try:
        completed = subprocess.run(
            ["git", *args],
            cwd=cwd,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
    except OSError as exc:
        raise RuntimeError(f"git {' '.join(args)} est injoignable : {exc}") from exc
    if completed.returncode != 0:
        raise RuntimeError(
            f"git {' '.join(args)} a rendu {completed.returncode}: "
            f"{(completed.stderr or '').strip()}"
        )
    return completed.stdout


def _landing_subject_regex(pattern: str) -> re.Pattern[str]:
    """Matcher des **sujets** d'atterrissage, ancre sur le prefixe.

    Le prefixe est le sujet du vehicule ; la seule partie libre est un
    suffixe de `LANDING_SUFFIXES` (eventuellement suivi de la reference de
    la PR de livraison `(#<PR>)`).
    """
    alternatives = [r" \(#\d+\)"]
    for suffix in LANDING_SUFFIXES:
        alternatives.append(re.escape(suffix))
        alternatives.append(re.escape(suffix) + r" \(#\d+\)")
    return re.compile(
        r"^" + re.escape(pattern) + r"(?:" + "|".join(alternatives) + r")?$"
    )


def last_landing_date(
    repo: str | None,
    ref: str,
    pattern: str = DEFAULT_PATTERN,
) -> datetime | None:
    """Date du dernier atterrissage de la livraison sur `ref`.

    On lit les **sujets** (`%s`), pas les messages : `--grep` filtrerait sur
    le message complet et lirait comme un atterrissage un commit qui ne
    fait que citer le titre du vehicule.

    `None` si la branche ne porte aucune trace d'un atterrissage.
    Leve `RuntimeError` si git echoue (ref illisible, git absent).
    """
    out = _run_git(["log", ref, "--format=%cI%x00%s"], cwd=repo)
    matcher = _landing_subject_regex(pattern)
    for line in out.split("\n"):
        if "\x00" not in line:
            continue
        date_part, _, subject = line.partition("\x00")
        if matcher.match(subject.strip()):
            return _parse_iso(date_part)
    return None


def _parse_iso(value: str) -> datetime:
    text = value.strip()
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    parsed = datetime.fromisoformat(text)
    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=timezone.utc)
    return parsed


def evaluate(
    last_landing: datetime | None,
    now: datetime,
    max_age_days: float = DEFAULT_MAX_AGE_DAYS,
) -> dict:
    """Verdict sur l'age du dernier atterrissage."""
    threshold = now - timedelta(days=max_age_days)
    if last_landing is None:
        return {
            "verdict": "NO LANDING EVER",
            "last_landing": None,
            "age_days": None,
            "max_age_days": max_age_days,
            "threshold": threshold.isoformat(),
            "now": now.isoformat(),
            "exit_code": EXIT_BROKEN,
        }
    age_days = (now - last_landing).total_seconds() / 86400.0
    kept = last_landing >= threshold
    return {
        "verdict": "PROMISE KEPT" if kept else "PROMISE BROKEN",
        "last_landing": last_landing.isoformat(),
        "age_days": round(age_days, 3),
        "max_age_days": max_age_days,
        "threshold": threshold.isoformat(),
        "now": now.isoformat(),
        "exit_code": EXIT_KEPT if kept else EXIT_BROKEN,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Mesure l'age du dernier atterrissage de la livraison du catalogue.",
    )
    parser.add_argument("--repo", default=None, help="racine du depot git")
    parser.add_argument("--ref", default="origin/main", help="ref ou la livraison atterrit")
    parser.add_argument(
        "--pattern",
        default=DEFAULT_PATTERN,
        help="prefixe du SUJET des commits d'atterrissage (literal)",
    )
    parser.add_argument(
        "--max-age-days",
        type=float,
        default=DEFAULT_MAX_AGE_DAYS,
        help="age maximal de l'atterrissage (defaut: 2)",
    )
    parser.add_argument("--now", default=None, help="horloge injectee (ISO 8601), pour les tests")
    parser.add_argument("--json", action="store_true", help="sortie machine")
    args = parser.parse_args(argv)

    try:
        now = _parse_iso(args.now) if args.now else datetime.now(timezone.utc)
    except ValueError as exc:
        print(f"::error title=Catalogue promise::horloge illisible : {exc}")
        return EXIT_INSTRUMENT

    try:
        landing = last_landing_date(args.repo, args.ref, args.pattern)
    except (RuntimeError, OSError) as exc:
        # Fail-CLOSED : un instrument qui ne sait pas mesurer ne conclut pas
        # « promesse tenue ». Un git absent (`OSError`) et un ref illisible
        # (`RuntimeError`) rendent le meme code 2.
        print(f"::error title=Catalogue promise::mesure impossible : {exc}")
        return EXIT_INSTRUMENT

    report = evaluate(landing, now, args.max_age_days)
    if args.json:
        print(json.dumps(report, ensure_ascii=False, sort_keys=True))
    else:
        if report["last_landing"] is None:
            print(
                "La publication quotidienne ne tient pas sa promesse : "
                f"aucun atterrissage de la livraison sur {args.ref} "
                f"(seuil {args.max_age_days} j)."
            )
        else:
            state = "tient" if report["verdict"] == "PROMISE KEPT" else "ne tient pas"
            print(
                f"La publication quotidienne {state} sa promesse : "
                f"dernier atterrissage {report['last_landing']} "
                f"({report['age_days']} j, seuil {args.max_age_days} j)."
            )
    return report["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
