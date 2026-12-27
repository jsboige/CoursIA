#!/usr/bin/env python3
"""Porte d'ECRITURE : l'identite active doit avoir un profil PUBLIC.

Constat mesure (#17437, 22/12) : les comptes `myia-po-2026` et
`myia-po-2027` repondent **404** a `GET /users/<login>` -- en anonyme comme
en authentifie. Une PR ouverte sous une telle identite n'existe que pour son
auteur : le coordinateur ne la voit pas, le secretaire non plus. Une ecriture
fausse n'est donc pas une ecriture : c'est du travail invisible.

Ce que fait cette porte, et rien d'autre :

  * elle resout l'IDENTITE ACTIVE (celle du jeton qui va ecrire) ;
  * elle demande le profil **public** de cette identite : une lecture
    ANONYME de `GET /users/<login>` -- un profil prive repond 404 en anonyme
    alors qu'il repond 200 en authentifie, c'est donc la lecture anonyme qui
    dit la PUBLICITE ;
  * si le profil repond 200, l'ecriture est **`AUTORISEE`** ;
  * s'il repond 404, l'ecriture est **`REFUSEE`** et le refus nomme l'App a
    employer (`coursia-lane-<siege>`), dont le jeton d'installation se forge
    par `scripts/ci/gh_identity.py` (`lecture_token`) ;
  * si la SONDE est indisponible (reseau, 5xx), l'ecriture n'est PAS bloquee :
    l'instrument est degrade, il le dit (`PROBE-INDISPONIBLE`) et sort en 0.
    Un instrument casse n'a pas le droit d'arreter la production.

Une lecture par identite et par session suffit : le verdict est memorise dans
un cache local (dossier temporaire du systeme), TTL par defaut 12 h.

Verdicts : ``AUTORISE`` · ``REFUSE`` · ``PROBE-INDISPONIBLE`` ·
``IDENTITE-INCONNUE``.

L'identite active est le **compte qui ecrit** : le compte actif de `gh`, lu
SANS reseau (`gh config get -h github.com user`), et non le compte nominal du
siege. Les deux different : sur le poste `myia-po-2024`, le compte nominal est
`myia-po-2024` (masque, 404), alors que les PRs de ce poste sont ouvertes sous
`jsboige` -- la porte refusait une ecriture legitime. Si aucun des deux ne
repond, le verdict est distinct (`IDENTITE-INCONNUE`) et l'ecriture n'est pas
bloquee : un siege hors table n'est pas un profil masque.

Usage :

    python scripts/ci/check_gh_write_identity.py
    python scripts/ci/check_gh_write_identity.py --login myia-po-2026
    python scripts/ci/check_gh_write_identity.py --json
    python scripts/ci/check_gh_write_identity.py --ttl-s 3600 --no-cache

Codes de sortie : 0 (autorise, sonde degradee, ou identite inconnue) · 1
(identite masquee).

Aucune valeur n'est lue ni affichee : seuls des logins, des noms d'App et des
codes HTTP.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Callable

sys.path.insert(0, str(Path(__file__).resolve().parent))
try:  # pragma: no cover - le module est local au depot
    from gh_identity import (  # noqa: PLC0415
        APP_LOGIN_PREFIX,
        GhIdentityError,
        canonical_login,
        is_fleet_app_login,
        machine_account,
        machine_hostname,
    )
except ImportError as exc:  # pragma: no cover
    raise SystemExit(
        f"gh_identity introuvable ({exc}) — la porte d'ecriture ne peut pas "
        "nommer l'App a employer sans la source de verite des identites."
    ) from exc

#: Verdict : le profil public existe, l'ecriture est autorisee.
AUTORISE = "AUTORISE"
#: Verdict : le profil public n'existe pas (404), l'ecriture est refusee.
REFUSE = "REFUSE"
#: Verdict : la sonde n'a pas repondu ; l'ecriture n'est pas bloquee.
PROBE_INDISPONIBLE = "PROBE-INDISPONIBLE"
#: Verdict : l'identite active n'a pas pu etre determinee ; l'ecriture n'est
#: pas bloquee non plus (un siege hors table n'est pas un profil masque).
IDENTITE_INCONNUE = "IDENTITE-INCONNUE"

#: Duree de validite par defaut d'une lecture par identite et par session.
TTL_DEFAUT_S = 12 * 3600

#: Nom du cache de verdicts (dossier temporaire du systeme).
CACHE_NOM = "coursia-gh-write-identity-cache.json"

#: Delai maximal d'une lecture de profil.
SONDE_TIMEOUT_S = 10.0

#: Une sonde rend `(code_http | None, detail)`. `None` = la sonde n'a pas
#: repondu (reseau, DNS, 5xx) ; c'est le cas degrade, distinct du 404.
Sonde = Callable[[str], tuple[int | None, str]]


def app_pour_identite(login: str) -> str:
    """Le nom de l'App a employer si l'identite `login` est masquee.

    Convention du depot (`scripts/ci/gh_identity.py`) : l'App de siege est
    nommee `coursia-lane-<siege sans le prefixe myia->`. L'identite
    `myia-po-2026` porte donc l'App `coursia-lane-po-2026` ; une identite qui
    n'est pas un compte de siege renvoie l'App du siege courant, qui est la
    seule qu'une lane puisse employer.
    """
    canon = canonical_login(login) or login
    base = canon.split("[bot]", 1)[0].strip().lower()
    if base.startswith("myia-"):
        siege = base[len("myia-"):]
        if siege:
            return f"{APP_LOGIN_PREFIX}{siege}"
    return f"{APP_LOGIN_PREFIX}{machine_hostname().split('.')[0].replace('myia-', '', 1)}"


def _cache_chemin() -> Path:
    return Path(tempfile.gettempdir()) / CACHE_NOM


def _cache_lire(chemin: Path) -> dict:
    try:
        data = json.loads(chemin.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    return data if isinstance(data, dict) else {}


def _cache_ecrire(chemin: Path, data: dict) -> None:
    try:
        chemin.write_text(json.dumps(data, sort_keys=True), encoding="utf-8")
    except OSError:
        pass


def sonde_anonyme(login: str, timeout: float = SONDE_TIMEOUT_S) -> tuple[int | None, str]:
    """Le profil PUBLIC de `login` : lecture ANONYME de `GET /users/<login>`.

    Anonyme et non authentifiee : un profil prive repond 404 en anonyme et
    200 en authentifie ; c'est la lecture anonyme qui dit si le profil est
    public. La lecture consomme le seau ANONYME de l'IP, pas celui du compte
    de la lane.
    """
    url = f"https://api.github.com/users/{login}"
    requete = urllib.request.Request(
        url,
        headers={
            "Accept": "application/vnd.github+json",
            "User-Agent": "coursia-check-gh-write-identity",
        },
    )
    try:
        with urllib.request.urlopen(requete, timeout=timeout) as reponse:
            return reponse.status, ""
    except urllib.error.HTTPError as exc:
        return exc.code, ""
    except Exception as exc:  # reseau, DNS, TLS : la sonde n'a pas repondu
        return None, type(exc).__name__


def est_identite_app(login: str) -> bool:
    """L'identite est-elle celle d'une App ?

    Une App n'a pas de page de profil : `GET /users/<slug>[bot]` repond 404
    comme un compte masque, mais l'ecriture sous une App est precisement
    celle que #17437 veut voir. Le controle porte donc sur les COMPTES
    UTILISATEURS ; une identite d'App est exemptee, et le motif est ecrit
    dans le verdict.

    Les Apps de la flotte sont reconnues par le point de passage UNIQUE
    `gh_identity.is_fleet_app_login`, qui accepte les trois formes
    rencontrees : `app/coursia-lane-po-2028` (auteur d'une PR),
    `coursia-lane-po-2028[bot]` (REST) et `coursia-lane-po-2028` (GraphQL,
    sans le suffixe). Le nom SANS suffixe etait refuse avant cette
    revision -- alors que c'est la forme que GraphQL rend.
    """
    canon = canonical_login(login) or login
    if is_fleet_app_login(canon):
        return True
    return canon.strip().lower().endswith("[bot]")


def compte_actif(runner=None) -> str | None:
    """Le compte ACTIF de `gh`, lu SANS reseau.

    `gh config get -h github.com user` lit la configuration locale du
    trousseau : c'est le compte qui ecrit. Aucun appel API n'est fait --
    interroger le jeton consommerait le seau du compte, celui que cette porte
    cherche a epargner.

    Rendu : le login, ou None si la configuration est muette.
    """
    if runner is None:
        try:
            proc = subprocess.run(
                ["gh", "config", "get", "-h", "github.com", "user"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=10,
            )
        except (OSError, subprocess.SubprocessError):
            return None
        code, sortie = proc.returncode, proc.stdout or ""
    else:
        code, sortie, _ = runner(["gh", "config", "get", "-h", "github.com", "user"])
    if code != 0:
        return None
    compte = (sortie or "").strip()
    return compte or None


class IdentiteInconnue(RuntimeError):
    """L'identite active n'a pas pu etre determinee.

    Distinct de `GhIdentityError` (compte machine absent de la table) : ici,
    aucun compte n'a pu etre lu, ni par la configuration de `gh`, ni par la
    table des sieges. Ce n'est pas un profil masque -- c'est une lecture
    impossible, donc un verdict degrade, pas un refus.
    """


def resoudre_identite(
    login: str | None, *, lecteur: Callable[[], str | None] | None = None
) -> str:
    """L'identite active : `login` si donne, sinon le compte qui ecrit.

    L'ordre est mesure, pas suppose :

    1. l'identite **explicite** (`--login`) ;
    2. le compte **actif** de `gh`, lu sans reseau (`gh config get -h
       github.com user`) : c'est le compte qui ecrit. Sur le poste
       `myia-po-2024`, le compte nominal du siege est `myia-po-2024`
       (masque, 404 en anonyme) alors que les PRs de ce poste sont ouvertes
       sous `jsboige` : la porte refusait une ecriture legitime ;
    3. a defaut, le compte **nominal** du siege (table des sieges).

    Si aucun des trois ne repond, `IdentiteInconnue` est levee : l'appelant
    rend un verdict distinct et n'arrete pas la production.
    """
    if login:
        return canonical_login(login) or login.strip()
    lire = lecteur or compte_actif
    try:
        compte = lire()
    except Exception:  # noqa: BLE001 -- une lecture muette n'est pas un refus
        compte = None
    if compte:
        return canonical_login(compte) or compte.strip()
    try:
        nominal = machine_account()
    except GhIdentityError as exc:
        raise IdentiteInconnue(
            f"ni le compte actif de gh ni le compte nominal du siege n'ont "
            f"repondu ({exc})"
        ) from exc
    if nominal:
        return nominal
    raise IdentiteInconnue(
        f"le siege {machine_hostname()} n'a pas de compte connu"
    )


def verdict(
    login: str,
    *,
    sonde: Sonde = sonde_anonyme,
    cache: dict | None = None,
    chemin_cache: Path | None = None,
    ttl_s: float = TTL_DEFAUT_S,
    now: float | None = None,
) -> dict:
    """Le verdict de la porte pour `login`.

    Rend un dictionnaire : ``verdict`` (AUTORISE / REFUSE /
    PROBE-INDISPONIBLE), ``login``, ``code`` (code HTTP mesure), ``app``
    (l'App a employer si l'ecriture est refusee), ``source`` ("cache" ou
    "sonte"), ``detail``.

    Le cache est une lecture par identite et par session : un verdict mesure
    est reutilise tant qu'il a moins de `ttl_s` secondes ; une sonde
    indisponible ne pollue pas le cache.
    """
    identite = canonical_login(login) or login
    horloge = time.time() if now is None else now
    if est_identite_app(identite):
        return {
            "verdict": AUTORISE,
            "login": identite,
            "code": None,
            "app": "",
            "source": "exemption-app",
            "detail": "identite d'App : le controle porte sur les comptes utilisateurs",
        }
    if cache is not None:
        memorise = cache.get(identite)
        if isinstance(memorise, dict):
            age = horloge - float(memorise.get("checked_at", 0))
            if age < ttl_s:
                return {
                    "verdict": memorise.get("verdict", PROBE_INDISPONIBLE),
                    "login": identite,
                    "code": memorise.get("code"),
                    "app": memorise.get("app", ""),
                    "source": "cache",
                    "detail": memorise.get("detail", ""),
                }
    code, detail = sonde(identite)
    if code == 200:
        mesure = {"verdict": AUTORISE, "code": 200, "detail": ""}
    elif code == 404:
        mesure = {"verdict": REFUSE, "code": 404, "detail": detail}
    else:
        mesure = {
            "verdict": PROBE_INDISPONIBLE,
            "code": code,
            "detail": detail or "la sonde n'a pas repondu",
        }
    app = app_pour_identite(identite) if mesure["verdict"] == REFUSE else ""
    resultat = {
        "verdict": mesure["verdict"],
        "login": identite,
        "code": mesure["code"],
        "app": app,
        "source": "sonde",
        "detail": mesure["detail"],
    }
    if cache is not None and mesure["verdict"] in (AUTORISE, REFUSE):
        cache[identite] = {
            "verdict": mesure["verdict"],
            "code": mesure["code"],
            "detail": mesure["detail"],
            "app": app,
            "checked_at": horloge,
        }
        if chemin_cache is not None:
            _cache_ecrire(chemin_cache, cache)
    return resultat


def _message(resultat: dict) -> str:
    login = resultat["login"]
    if resultat["verdict"] == AUTORISE:
        if resultat.get("source") == "exemption-app":
            return (
                f"AUTORISE : « {login} » est une identite d'App — le controle "
                "porte sur les comptes utilisateurs, qui n'ont pas de profil "
                "public."
            )
        return f"AUTORISE : le profil public de « {login} » repond 200."
    if resultat["verdict"] == PROBE_INDISPONIBLE:
        code = resultat.get("code")
        mesure = f"code HTTP {code}, " if code is not None else ""
        return (
            f"PROBE-INDISPONIBLE : le profil de « {login} » n'a pas pu etre "
            f"mesure ({mesure}{resultat.get('detail') or 'sans detail'}) — "
            "l'ecriture n'est pas bloquee, l'instrument est degrade."
        )
    if resultat["verdict"] == IDENTITE_INCONNUE:
        return (
            "IDENTITE-INCONNUE : l'identite active n'a pas pu etre determinee "
            f"({resultat.get('detail') or 'sans detail'}) — ni le compte actif "
            "de gh ni le compte nominal du siege n'ont repondu. L'ecriture "
            "n'est pas bloquee : un siege hors table n'est pas un profil "
            "masque. Verifiez le compte actif (`gh config get -h github.com "
            "user`) ou passinguez `--login`."
        )
    app = resultat.get("app") or "coursia-lane-<siege>"
    return (
        f"REFUSE : le profil public de « {login} » repond 404 — les "
        "ecritures sous cette identite sont invisibles des autres acteurs. "
        f"Emploiez l'App « {app} » (jeton d'installation : "
        "scripts/ci/gh_identity.py, lecture_token), ou le compte partage."
    )


def main(argv: list[str] | None = None, sonde: Sonde = sonde_anonyme) -> int:
    parseur = argparse.ArgumentParser(
        description="Porte d'ecriture : l'identite active doit avoir un profil public."
    )
    parseur.add_argument(
        "--login",
        default=os.environ.get("GH_WRITE_IDENTITY_LOGIN"),
        help="identite a verifier (defaut : le compte nominal du siege)",
    )
    parseur.add_argument("--json", action="store_true", help="sortie JSON")
    parseur.add_argument(
        "--ttl-s",
        type=float,
        default=float(os.environ.get("GH_WRITE_IDENTITY_TTL_S", TTL_DEFAUT_S)),
        help="duree de validite d'une lecture par identite (defaut : 12 h)",
    )
    parseur.add_argument("--no-cache", action="store_true", help="ne pas lire le cache")
    parseur.add_argument(
        "--cache",
        default="",
        help="chemin du cache de verdicts (defaut : dossier temporaire du systeme)",
    )
    args = parseur.parse_args(argv)

    chemin = Path(args.cache) if args.cache else _cache_chemin()
    cache: dict | None = None
    if not args.no_cache:
        cache = _cache_lire(chemin)
    try:
        identite = resoudre_identite(args.login)
    except IdentiteInconnue as exc:
        resultat = {
            "verdict": IDENTITE_INCONNUE,
            "login": "",
            "code": None,
            "app": "",
            "source": "identite",
            "detail": str(exc),
        }
    else:
        resultat = verdict(
            identite,
            sonde=sonde,
            cache=cache,
            chemin_cache=chemin,
            ttl_s=args.ttl_s,
        )
    if args.json:
        print(json.dumps(resultat, sort_keys=True))
    else:
        print(_message(resultat))
    return 1 if resultat["verdict"] == REFUSE else 0


if __name__ == "__main__":
    raise SystemExit(main())
