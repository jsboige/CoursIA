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

**Perimetre explicite — la liste des formes acceptees est close, et elle
est etroite.** Les formes reellement employees par le vehicule sont
recensees dans `LANDING_SUFFIXES` (et chacune peut etre suivie de la
reference de la PR de livraison). Une forme **hors liste** n'est pas un
atterrissage : le sens est conservateur (jamais de faux vert), mais un
faux rouge est possible sur un vehicule au titre change — il est nomme
dans la liste, pas laisse decouvrir.

**Deux dates, distinguees.** Un atterrissage porte deux dates : la date du
**commit reconnu** (celui qui porte le sujet du vehicule) et la date de
**l'atterrissage** (le moment ou la livraison est devenue visible sur la
branche par defaut). Elles coincident quand la livraison atterrit en
squash-merge. Elles different quand la branche du vehicule est fusionnee
par un **commit de fusion** : le commit reconnu est alors ancien (il vit
dans la branche fusionnee) et l'atterrissage est recent (le commit de
fusion). L'organe mesure la **date de l'atterrissage** et **rapporte** la
date du commit reconnu, pour que la distinction soit lisible au lieu d'etre
un choix muet.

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
#: * ` on main [skip ci]` — poussee directe du vehicule sur la branche
#:   par defaut (63 occurrences mesurees sur `origin/main` au 2026-12-17,
#:   toutes d'aout 2026) ;
#: * ` (long-lived PR)` — le titre long du vehicule #31479 (9 occurrences
#:   mesurees).
#:
#: Chaque forme peut etre suivie de la reference de la PR de livraison
#: (` (#<PR>)`) : c'est ainsi que le squash-merge de GitHub ecrit le sujet
#: (36 occurrences mesurees — `(#31479)`, `(#30616)`, `(#30317)`, ...).
#:
#: **Hors liste, donc non reconnu** : ` -- renumerotation rattrapee (#20464)`
#: (1 occurrence mesuree, 13/10/2026). Le sens reste conservateur — jamais
#: de faux vert — mais un faux rouge est possible ; il est nomme ici.
#:
#: Un sujet qui ne fait que **citer** le titre du vehicule — un commit de
#: documentation, un `Revert` — est rejete : le matcher est ancre sur le
#: prefixe **et sur la fin** du sujet, et n'accepte que ces suffixes.
LANDING_SUFFIXES: tuple[str, ...] = ("", " on main [skip ci]", " (long-lived PR)")

#: Sujet du commit de fusion cree par GitHub pour une PR fusionnee **sans
#: squash** (`Merge pull request #<PR> from <branche>`). C'est la forme qui
#: distingue la date du commit reconnu de la date de l'atterrissage.
GITHUB_MERGE_SUBJECT = re.compile(r"^Merge pull request #\d+ from \S+")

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
    """Matcher des **sujets** d'atterrissage, ancres aux deux bouts.

    Le prefixe est le sujet du vehicule ; la seule partie libre est un
    suffixe de `LANDING_SUFFIXES`, eventuellement suivi de la reference de
    la PR de livraison `(#<PR>)`. L'ancre de **fin** est indispensable :
    sans elle, `chore(catalog): scheduled auto-regenerate (#31479) et
    sa suite` serait lu comme un atterrissage.
    """
    alternatives = []
    for suffix in LANDING_SUFFIXES:
        alternatives.append(re.escape(pattern) + re.escape(suffix) + r"(?: \(#\d+\))?")
    return re.compile(r"^(?:" + "|".join(alternatives) + r")$")


def _merge_landing_commit(
    repo: str | None,
    merge_sha: str,
    first_parent: str,
    matcher: re.Pattern[str],
) -> datetime | None:
    """Date du commit reconnu **dans la branche fusionnee**, s'il y en a un.

    On ne lit que les commits que la fusion **apporte** (`--not <parent
    principal>`) : sans cette borne, l'ancetre commun — qui peut contenir
    un atterrissage ancien — serait lu comme un apport de la fusion.

    `None` si la branche fusionnee n'apporte aucun commit reconnu.
    """
    out = _run_git(
        ["log", merge_sha, "--not", first_parent, "--format=%cI%x00%s"],
        cwd=repo,
    )
    for line in out.split("\n"):
        if "\x00" not in line:
            continue
        date_part, _, subject = line.partition("\x00")
        if matcher.match(subject.strip()):
            return _parse_iso(date_part)
    return None


def find_landing(
    repo: str | None,
    ref: str,
    pattern: str = DEFAULT_PATTERN,
) -> dict | None:
    """Decrire le dernier atterrissage de la livraison sur `ref`.

    Renvoie `None` si la branche ne porte aucune trace d'un atterrissage.

    Le retour porte les **deux dates** :

    * `date` — la date de l'**atterrissage** (ce qui est mesure) ;
    * `commit_date` — la date du **commit reconnu** ;
    * `kind` — `"sujet"` (squash-merge : les deux dates coincident) ou
      `"fusion"` (commit de fusion : les deux dates different).
    """
    out = _run_git(["log", ref, "--format=%cI%x00%H%x00%P%x00%s"], cwd=repo)
    matcher = _landing_subject_regex(pattern)
    entries: list[tuple[datetime, str, list[str], str]] = []
    for line in out.split("\n"):
        if "\x00" not in line:
            continue
        parts = line.split("\x00")
        if len(parts) < 4:
            continue
        entries.append(
            (_parse_iso(parts[0]), parts[1], parts[2].split(), parts[3].strip())
        )

    # Passe 1 — atterrissage direct : le commit porte lui-meme le sujet.
    direct: dict | None = None
    for date, sha, _parents, subject in entries:
        if matcher.match(subject):
            direct = {
                "date": date,
                "commit_date": date,
                "kind": "sujet",
                "subject": subject,
                "sha": sha,
            }
            break

    # Passe 2 — atterrissage par fusion **sans squash** : le commit de
    # fusion porte un sujet de merge, et la branche fusionnee apporte le
    # commit reconnu. L'atterrissage est date par le commit de fusion ;
    # la date du commit reconnu est rapportee separement.
    for date, sha, parents, subject in entries:
        if not GITHUB_MERGE_SUBJECT.match(subject):
            continue
        if direct is not None and date <= direct["date"]:
            # Les commits sont parcourus du plus recent au plus ancien :
            # plus rien de plus recent que le commit direct deja trouve.
            break
        if len(parents) < 2:
            continue
        commit_date = _merge_landing_commit(repo, sha, parents[0], matcher)
        if commit_date is None:
            continue
        return {
            "date": date,
            "commit_date": commit_date,
            "kind": "fusion",
            "subject": subject,
            "sha": sha,
        }
    return direct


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
    landing = find_landing(repo, ref, pattern)
    return None if landing is None else landing["date"]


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
    landing_kind: str = "sujet",
    landing_commit_date: datetime | None = None,
) -> dict:
    """Verdict sur l'age du dernier atterrissage."""
    threshold = now - timedelta(days=max_age_days)
    if last_landing is None:
        return {
            "verdict": "NO LANDING EVER",
            "last_landing": None,
            "last_landing_kind": None,
            "last_landing_commit_date": None,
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
        "last_landing_kind": landing_kind,
        "last_landing_commit_date": (
            None if landing_commit_date is None else landing_commit_date.isoformat()
        ),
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
        landing = find_landing(args.repo, args.ref, args.pattern)
    except (RuntimeError, OSError) as exc:
        # Fail-CLOSED : un instrument qui ne sait pas mesurer ne conclut pas
        # « promesse tenue ». Un git absent (`OSError`) et un ref illisible
        # (`RuntimeError`) rendent le meme code 2.
        print(f"::error title=Catalogue promise::mesure impossible : {exc}")
        return EXIT_INSTRUMENT

    report = evaluate(
        None if landing is None else landing["date"],
        now,
        args.max_age_days,
        landing_kind="sujet" if landing is None else landing["kind"],
        landing_commit_date=None if landing is None else landing["commit_date"],
    )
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
            mention = ""
            if report["last_landing_kind"] == "fusion":
                mention = (
                    " (commit de fusion ; commit reconnu le "
                    f"{report['last_landing_commit_date']})"
                )
            print(
                f"La publication quotidienne {state} sa promesse : "
                f"dernier atterrissage {report['last_landing']} "
                f"({report['age_days']} j, seuil {args.max_age_days} j)"
                f"{mention}."
            )
    return report["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
