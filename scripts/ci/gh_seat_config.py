#!/usr/bin/env python3
"""Identite GitHub par defaut d'une lane : un ``GH_CONFIG_DIR`` de siege.

Pourquoi
--------
Toutes les lanes qui laissent ``gh`` sur son compte actif sortent sous le login
partage ``jsboige`` et vident le MEME seau GraphQL (5 000 points par heure et
par utilisateur). Mesure du 13/12 : seau a sec entre 20:59Z et 21:59Z, des
lanes en ``[DEGRADED]`` ; sur 48 h, 173 PR taguees sur 236 ouvertes sous
``jsboige`` alors que la regle 10 de ``git-workflow.md`` (#31403, sign-off du
mainteneur du 09/12) demande le compte du siege.

``gh_identity`` epingle deja le compte du siege, mais **organe par organe**.
Les appels ``gh`` tapes a la main par les agents, l'ouverture des PR et le
``git push`` (``gh auth git-credential``) suivent, eux, le compte actif du
trousseau, qui est un etat **global de la machine**, partage par toutes ses
sessions.

Le geste
--------
``gh`` lit son etat dans ``GH_CONFIG_DIR``. Un dossier de configuration propre
a la lane, dont le ``hosts.yml`` designe le compte du siege comme compte actif,
fait sortir sous ce compte **tous** les appels de la session (lectures,
ecritures, push), sans toucher au compte actif de la machine.

Aucun secret n'est ecrit : sur un siege dont ``gh`` range ses jetons dans le
trousseau du systeme, ``hosts.yml`` ne porte que des noms de comptes, et le
jeton est retrouve dans le trousseau par son nom. Un ``hosts.yml`` qui porterait
un jeton en clair est refuse (on ne recopie pas un secret).

Les autres comptes du siege restent listes : ``gh auth token -u jsboige`` marche
toujours pour un geste qui doit sortir sous un autre compte.

Usage
-----
    # a blanc (defaut) : montre le dossier, le hosts.yml et la mesure
    python scripts/ci/gh_seat_config.py setup --workspace-settings .claude/settings.local.json

    # applique : ecrit le dossier, verifie, puis pose env.GH_CONFIG_DIR
    python scripts/ci/gh_seat_config.py setup --workspace-settings .claude/settings.local.json --apply

    # mesure : sous quel compte sort ``gh`` dans l'environnement courant
    python scripts/ci/gh_seat_config.py check

    # siege sans compte sain (bride au tarif anonyme, ou absent) : l'App du siege
    python scripts/ci/gh_seat_config.py run -- gh pr create --body-file b.md ...

    # geste explicite sous un compte nomme (jamais par defaut) : le jeton de ce
    # compte est lu dans le trousseau de la machine, pose dans l'enfant seul
    python scripts/ci/gh_seat_config.py run --as-account jsboige -- gh pr view N

Le defaut fail-closed
---------------------
Quel chemin pour quel siege : ``setup`` installe le compte du siege quand il
est sain, et le defaut fail-closed quand il ne l'est pas. Mesure du 13/12 :
ai-01, po-2023 et Web1 ont un compte public sain ; po-2024, po-2025 et
po-2026 ont un compte collaborateur invisible publiquement (404 anonyme) ;
po-2027 et po-2028 n'ont pas de compte visible.

Un siege **sans compte sain** (compte absent de la table, compte jamais
authentifie sur ce poste, compte bride au tarif anonyme) ne doit **jamais**
retomber sur le compte actif de la machine : c'est le login partage
``jsboige``, et toutes les lanes vident alors le **meme** seau GraphQL.
Mesure du 14/12 : 7 PR sur 35 sortaient encore sous ``jsboige``, toutes sur
des sieges qui ont une App fonctionnelle — parce qu'un ``gh`` simple, sans
``run --``, retombe sur le compte par defaut.

Le defaut installe est donc **fail-closed** : sur un siege a App,
``setup --apply`` ecrit un dossier de siege **sans aucun hote declare** et
pose ``env.GH_CONFIG_DIR`` dessus. Un ``gh`` simple echoue alors
**bruyamment** (« To get started with GitHub CLI, please run: gh auth login »,
rc=4) au lieu de sortir sous ``jsboige`` ; le seul chemin qui marche est
``run -- …``, qui forge le jeton d'installation de l'App du siege dans
l'environnement de l'enfant.

La forme du fail-closed n'est pas un detail : des que le ``hosts.yml`` du
dossier de siege **declare** ``github.com``, ``gh`` va chercher le jeton dans
le trousseau du systeme et la session sort sous le compte partage — meme avec
``users: {}``, meme avec un utilisateur declare sans jeton. Mesure et detail :
``fail_closed_state``.

``check`` mesure l'etat reel de la session et rend un code **non nul**
des qu'une fuite est constatee : sortie sous le login partage, sortie sous un
compte qui n'est pas celui du siege, siege non configure, ou ``gh`` en echec
la ou un compte sain est attendu. Sur un siege a App, un ``gh`` simple refuse
est la **conforme** attendue : le code de sortie est alors 0.

Le geste explicite sous un compte nomme
----------------------------------------
Les lectures ``gh auth token -u jsboige`` restent possibles, mais **par un
chemin nomme** : ``run --as-account <compte> -- <commande>``. Le jeton de ce
compte est lu dans le trousseau de la machine, pose dans l'environnement de
l'enfant seul ; il n'est jamais affiche ni ecrit. Jamais par defaut : le
defaut d'un siege a App reste son App.

La verification exige trois faits mesures sous le nouveau dossier : le login est
celui du siege, le seau GraphQL a une limite d'au moins 5 000 points (un compte
bride au tarif anonyme est refuse), et le compte a le droit de push sur le depot.
Un echec laisse ``settings.local.json`` intact.

Mesure du 13/12 sur ai-01 : la session Claude Code en cours a pris la variable
sans redemarrage (relecture des reglages). Si ce n'est pas le cas sur un siege,
elle prend effet au demarrage suivant ; d'ici la, prefixer
``GH_CONFIG_DIR=<dossier> gh ...``.

Codes de sortie : 0 succes (ou a blanc sans defaut, ou fail-closed arme sur un
siege a App) ; 1 verification echouee ou fuite constatee par ``check`` ;
2 source illisible, jeton en clair, ou jeton d'un compte nomme introuvable.
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
import shutil
import socket
import subprocess
import sys
from pathlib import Path

import yaml

try:
    import gh_identity
except ImportError:  # charge depuis la racine du depot (tests)
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import gh_identity

HOST = "github.com"
REPO = "jsboige/CoursIA"
MIN_GRAPHQL_LIMIT = 5000
SETTINGS_KEY = "GH_CONFIG_DIR"
TOKEN_KEYS = ("oauth_token", "token")
#: Le descripteur du siege pose par ``setup --apply`` dans le dossier de siege.
SEAT_DESCRIPTOR = "seat.json"


class SeatConfigError(Exception):
    """Echec qui interdit d'ecrire quoi que ce soit (code 2)."""


class SeatAccountMissing(SeatConfigError):
    """Le compte du siege n'est pas authentifie sur ce poste.

    Ce n'est pas un defaut du siege : c'est sa situation. Elle route vers le
    defaut fail-closed (siege a App), pas vers un refus.
    """


class PlaintextTokenError(SeatConfigError):
    """Un jeton en clair dans le ``hosts.yml`` source : on ne le recopie pas."""


def default_source_dir() -> Path:
    """Dossier de configuration ``gh`` du compte machine (hors surcharge)."""
    if os.name == "nt":
        return Path(os.environ["APPDATA"]) / "GitHub CLI"
    xdg = os.environ.get("XDG_CONFIG_HOME")
    return (Path(xdg) if xdg else Path.home() / ".config") / "gh"


def default_seat_dir(workspace: str) -> Path:
    """Un dossier par lane : ``~/.config/coursia-gh/<workspace>``."""
    return Path.home() / ".config" / "coursia-gh" / workspace


def seat_account(machine: str) -> str:
    table = {k.lower(): v for k, v in gh_identity.HOST_ACCOUNTS.items()}
    account = table.get(machine.lower())
    if not account:
        raise SeatConfigError(
            f"le siege {machine} n'a pas de compte GitHub dans "
            "gh_identity.HOST_ACCOUNTS : il ouvre ses PR sous son App de siege "
            "(regle 10 de git-workflow.md, option (a)), pas par ce script."
        )
    return account


def build_hosts(source: dict, account: str) -> dict:
    """``hosts.yml`` du siege : memes comptes, compte actif = ``account``.

    Refuse un jeton en clair : on ne recopie pas un secret dans un second
    fichier. Refuse un compte que le siege n'a jamais authentifie.
    """
    block = (source or {}).get(HOST)
    if not isinstance(block, dict):
        raise SeatConfigError(f"aucune entree {HOST} dans le hosts.yml source")
    if any(key in block for key in TOKEN_KEYS):
        raise PlaintextTokenError("le hosts.yml source porte un jeton en clair : refus de le recopier")
    users = block.get("users") or {}
    for name, entry in users.items():
        if isinstance(entry, dict) and any(key in entry for key in TOKEN_KEYS):
            raise PlaintextTokenError(
                f"le compte {name} a un jeton en clair dans hosts.yml : refus de le recopier"
            )
    by_lower = {name.lower(): name for name in users}
    if account.lower() not in by_lower:
        raise SeatAccountMissing(
            f"le compte {account} n'est pas authentifie sur ce siege "
            f"(`gh auth login --hostname {HOST}` sous ce compte, une fois, par le mainteneur)."
        )
    out_block = {k: v for k, v in block.items() if k not in ("users", "user")}
    out_block["users"] = {name: None for name in users}
    out_block["user"] = by_lower[account.lower()]
    return {HOST: out_block}


def merge_settings(settings: dict, seat_dir: str) -> dict:
    """Pose ``env.GH_CONFIG_DIR`` sans toucher au reste du fichier."""
    merged = dict(settings or {})
    env = dict(merged.get("env") or {})
    env[SETTINGS_KEY] = seat_dir
    merged["env"] = env
    return merged


def fail_closed_state(seat: Path) -> None:
    """Le dossier de siege en etat fail-closed : **aucun hote declare**.

    Mesure du 14/12 sur ai-01 (trois variantes mesurees, meme commande,
    ``gh api user --jq .login``) :

    | dossier de siege | sortie mesuree |
    |---|---|
    | aucun ``hosts.yml`` | ``gh`` **refuse** : « To get started with GitHub CLI, please run: gh auth login », rc=4 |
    | ``hosts.yml`` avec ``users: {}`` | **rc=0, sortie sous ``jsboige``** |
    | ``hosts.yml`` avec un utilisateur declare mais sans jeton | **rc=0, sortie sous ``jsboige``** |

    Autrement dit : des que ``hosts.yml`` **declare** l'hote ``github.com``,
    ``gh`` va chercher le jeton dans le trousseau du systeme — ou la session
    est identifiee, ou elle sort sous le compte partage. Le seul etat
    fail-closed est donc un dossier **sans** bloc hote : le ``hosts.yml`` est
    retire (y compris un reste d'une installation precedente), et l'etat du
    siege est decrit par le descripteur.
    """
    seat = Path(seat)
    hosts = seat / "hosts.yml"
    if hosts.exists():
        hosts.unlink()


def resolve_seat_plan(machine: str, source_hosts: dict) -> tuple[str, str | None]:
    """Le chemin du siege : ``("account", compte)`` ou ``("app", None)``.

    Un siege sans compte exploitable n'est pas un defaut a refuser : c'est un
    siege a App. La distinction est une **decision de mode**, pas une erreur.

    - compte absent de la table des sieges -> siege a App ;
    - compte de la table mais jamais authentifie sur ce poste -> siege a App ;
    - jeton en clair dans la source -> refus (code 2) : on ne recopie pas.

    Le compte **bride** (seau GraphQL sous 5 000) ou sans droit de push n'est
    decide qu'apres installation, par la mesure : c'est une etat du compte, pas
    du siege.
    """
    try:
        account = seat_account(machine)
    except SeatConfigError:
        return ("app", None)
    try:
        build_hosts(source_hosts, account)
    except SeatAccountMissing:
        return ("app", None)
    return ("account", account)


def write_descriptor(seat: Path, descriptor: dict) -> None:
    """Ecrit le descripteur du siege (mode, compte, App) dans le dossier."""
    Path(seat).mkdir(parents=True, exist_ok=True)
    (Path(seat) / SEAT_DESCRIPTOR).write_text(
        json.dumps(descriptor, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )


def read_descriptor(seat: Path | str | None) -> dict:
    """Le descripteur du siege, ou un dict vide s'il n'y en a pas."""
    if not seat:
        return {}
    path = Path(seat) / SEAT_DESCRIPTOR
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    return data if isinstance(data, dict) else {}


def check_verdict(descriptor: dict, measured: dict, config_dir: str | None) -> tuple[int, list[str]]:
    """Verdict de ``check`` : (code de sortie, lignes).

    Le code est **non nul** des qu'une fuite ou une ambiguity est constatee :
    sortie sous le login partage, sortie sous un compte qui n'est pas celui du
    siege, siege non configure dans cette session, ou ``gh`` en echec la ou un
    compte sain est attendu.

    Sur un siege a App (``mode: "app"``), un ``gh`` simple **refuse** est la
    conformite attendue : le code est alors 0. C'est le tout de l'objet du
    defaut fail-closed.
    """
    mode = str(descriptor.get("mode") or "")
    account = str(descriptor.get("account") or "")
    if "error" in measured:
        detail = str(measured.get("error") or "").strip()
        if mode == "app":
            return 0, [f"gh simple REFUSE (fail-closed arme sur ce siege a App) : {detail}"]
        return 1, [f"appel gh en echec : {detail}"]
    login = str(measured.get("login") or "")
    if login.lower() == gh_identity.SHARED_LOGIN.lower():
        return 1, [
            f"FUITE : la session sort sous le login partage '{login}' — le seau "
            "commun est vide par cette session"
        ]
    if mode == "account" and account and login.lower() != account.lower():
        return 1, [f"login {login} au lieu du compte du siege {account}"]
    if mode == "account" and not account:
        return 1, [f"login {login} : descripteur de siege incomplet (compte absent)"]
    if not config_dir:
        return 1, [
            "GH_CONFIG_DIR non pose dans cette session : les appels suivent le "
            "compte actif de la machine (relancer la session, ou prefixer "
            "GH_CONFIG_DIR=<dossier>)"
        ]
    return 0, [f"identite propre : {login}"]


def read_account_token(account: str) -> str | None:
    """Le jeton d'un compte **nomme**, lu dans le trousseau de la machine.

    Le dossier de configuration lu est celui de la machine (pas celui du siege
    fail-closed, qui ne porte aucun compte) : la lecture reste possible meme
    quand la session est verrouillee sur son siege. Le jeton n'est jamais
    affiche ni ecrit.
    """
    env = os.environ.copy()
    env.pop("GH_TOKEN", None)
    env.pop("GITHUB_TOKEN", None)
    env["GH_CONFIG_DIR"] = str(default_source_dir())
    try:
        proc = subprocess.run(
            ["gh", "auth", "token", "--user", account],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            env=env, timeout=30,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    if proc.returncode != 0:
        return None
    return (proc.stdout or "").strip() or None


def _gh(args: list[str], config_dir: Path | None) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env.pop("GH_TOKEN", None)
    env.pop("GITHUB_TOKEN", None)
    if config_dir is not None:
        env["GH_CONFIG_DIR"] = str(config_dir)
    return subprocess.run(
        ["gh", *args], capture_output=True, text=True, encoding="utf-8",
        errors="replace", env=env, timeout=60,
    )


def measure(config_dir: Path | None) -> dict:
    """Login, seau GraphQL et droit de push sous ``config_dir``."""
    q = "{viewer{login} rateLimit{limit remaining resetAt}}"
    r = _gh(["api", "graphql", "-f", f"query={q}"], config_dir)
    if r.returncode != 0:
        return {"error": (r.stderr or r.stdout).strip()[:300]}
    data = json.loads(r.stdout)["data"]
    p = _gh(["api", f"repos/{REPO}", "--jq", ".permissions.push"], config_dir)
    return {
        "login": data["viewer"]["login"],
        "graphql_limit": data["rateLimit"]["limit"],
        "graphql_remaining": data["rateLimit"]["remaining"],
        "graphql_reset": data["rateLimit"]["resetAt"],
        "push": p.stdout.strip() == "true",
    }


def verdict(m: dict, account: str) -> list[str]:
    """Defauts mesures (liste vide = conforme)."""
    if "error" in m:
        return [f"appel gh en echec : {m['error']}"]
    problems = []
    if m["login"].lower() != account.lower():
        problems.append(f"login {m['login']} au lieu de {account}")
    if m["graphql_limit"] < MIN_GRAPHQL_LIMIT:
        problems.append(f"seau GraphQL bride ({m['graphql_limit']} < {MIN_GRAPHQL_LIMIT})")
    if not m["push"]:
        problems.append(f"pas de droit de push sur {REPO}")
    return problems


def _write_workspace_settings(a: argparse.Namespace, seat: Path) -> None:
    """Pose ``env.GH_CONFIG_DIR`` dans les reglages locaux de la lane."""
    path = Path(a.workspace_settings)
    current = json.loads(path.read_text(encoding="utf-8")) if path.exists() else {}
    if path.exists():
        # sauvegarde HORS du depot : une copie de settings.local.json a cote
        # de lui ne serait pas couverte par le .gitignore.
        shutil.copyfile(path, seat / "settings.local.json.bak")
    path.write_text(
        json.dumps(merge_settings(current, str(seat)), indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(f"{path} : env.{SETTINGS_KEY} pose (verifier par `check` ; sinon effet au demarrage suivant).")


def _setup_app_seat(a: argparse.Namespace, machine: str, workspace: str, seat: Path,
                    source: Path) -> int:
    """Defaut fail-closed : dossier de siege **sans aucun compte**.

    Un ``gh`` simple echoue bruyamment au lieu de sortir sous le compte actif
    de la machine (le login partage). Le seul chemin qui marche est
    ``run -- …``, qui forge le jeton d'installation de l'App du siege.
    """
    slug = gh_identity.app_slug(machine)
    print(f"siege {machine} | lane {machine}:{workspace} | siege a App : defaut fail-closed")
    print(f"dossier {seat}")
    print("aucun hote declare : un `gh` simple echoue bruyamment (rc 4).")
    if not a.apply:
        print("A BLANC : rien n'est ecrit (--apply pour appliquer).")
        return 0
    seat.mkdir(parents=True, exist_ok=True)
    fail_closed_state(seat)
    if (source / "config.yml").exists():
        shutil.copyfile(source / "config.yml", seat / "config.yml")
    write_descriptor(seat, {
        "machine": machine,
        "workspace": workspace,
        "mode": "app",
        "account": None,
        "app_slug": slug,
        "installed_at": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    })
    if a.workspace_settings:
        _write_workspace_settings(a, seat)
    print(
        f"OK : fail-closed arme — un `gh` simple echoue bruyamment au lieu de sortir "
        f"sous '{gh_identity.SHARED_LOGIN}' ; seul `gh_seat_config.py run -- gh ...` "
        f"sort sous l'App du siege ({slug or 'slug inconnu'})."
    )
    return 0


def cmd_setup(a: argparse.Namespace) -> int:
    machine = (a.machine or socket.gethostname()).lower()
    workspace = a.workspace or Path.cwd().name
    source = Path(a.source_dir) if a.source_dir else default_source_dir()
    try:
        source_hosts = yaml.safe_load((source / "hosts.yml").read_text(encoding="utf-8"))
    except (OSError, yaml.YAMLError) as exc:
        print(f"REFUS : hosts.yml source illisible ({exc})", file=sys.stderr)
        return 2
    try:
        mode, account = resolve_seat_plan(machine, source_hosts)
    except SeatConfigError as exc:
        print(f"REFUS : {exc}", file=sys.stderr)
        return 2
    seat = Path(a.config_dir) if a.config_dir else default_seat_dir(workspace)
    if mode == "app":
        return _setup_app_seat(a, machine, workspace, seat, source)
    hosts = build_hosts(source_hosts, account)
    print(f"siege {machine} | lane {machine}:{workspace} | compte {account}")
    print(f"dossier {seat}")
    print(yaml.safe_dump(hosts, sort_keys=False).rstrip())
    if not a.apply:
        print("A BLANC : rien n'est ecrit (--apply pour appliquer).")
        return 0
    seat.mkdir(parents=True, exist_ok=True)
    (seat / "hosts.yml").write_text(yaml.safe_dump(hosts, sort_keys=False), encoding="utf-8")
    if (source / "config.yml").exists():
        shutil.copyfile(source / "config.yml", seat / "config.yml")
    m = measure(seat)
    problems = verdict(m, account)
    print(json.dumps(m, ensure_ascii=False))
    if problems:
        print(
            "ECHEC : " + " ; ".join(problems) + " — settings intact. Siege a compte "
            "bride ou absent : passer par l'App du siege, `gh_seat_config.py run -- gh ...`.",
            file=sys.stderr,
        )
        return 1
    write_descriptor(seat, {
        "machine": machine,
        "workspace": workspace,
        "mode": "account",
        "account": account,
        "app_slug": gh_identity.app_slug(machine),
        "installed_at": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    })
    if a.workspace_settings:
        _write_workspace_settings(a, seat)
    print(f"OK : la lane sort sous {account}. D'ici la : GH_CONFIG_DIR=\"{seat}\" gh ...")
    return 0


def cmd_run(a: argparse.Namespace) -> int:
    """Execute une commande sous l'App du siege (sieges sans compte sain).

    Le jeton d'installation est forge par ``gh_identity.lecture_token`` (PEM
    deposee ou coffre partage), pose dans l'environnement de l'enfant seul,
    jamais affiche ni ecrit.

    ``--as-account <compte>`` ouvre un chemin **nomme** vers un compte de la
    machine (le login partage, typiquement) : le jeton de ce compte est lu
    dans le trousseau de la machine et pose dans l'enfant seul. Ce chemin
    n'est jamais pris par defaut.
    """
    command = list(a.command)
    if command and command[0] == "--":
        command = command[1:]
    if not command:
        print("REFUS : rien a executer (`run -- gh ...`).", file=sys.stderr)
        return 2
    env = os.environ.copy()
    env.pop("GITHUB_TOKEN", None)
    if a.as_account:
        token = read_account_token(a.as_account)
        if not token:
            print(
                f"REFUS : jeton du compte '{a.as_account}' introuvable dans le "
                "trousseau de la machine (`gh auth login` sous ce compte, une fois).",
                file=sys.stderr,
            )
            return 2
        env["GH_TOKEN"] = token
        return subprocess.run(command, env=env).returncode
    slug = gh_identity.app_slug()
    token = gh_identity.lecture_token(slug)
    if not token:
        print(
            f"REFUS : pas de jeton pour l'App du siege ({slug or 'slug inconnu'}) — "
            "deposer la PEM ou l'entree de coffre (cf. github-access-policy.md §3.1).",
            file=sys.stderr,
        )
        return 2
    env["GH_TOKEN"] = token
    return subprocess.run(command, env=env).returncode


def cmd_check(a: argparse.Namespace) -> int:
    """Mesure sous quel compte sort ``gh`` ici, et rend un code non nul
    des qu'une fuite est constatee."""
    session_dir = os.environ.get(SETTINGS_KEY)
    effective = a.config_dir or session_dir
    print(f"GH_CONFIG_DIR={session_dir or '<non pose>'}")
    if a.config_dir and not session_dir:
        print(
            f"ATTENTION : la mesure porte sur le dossier passe explicitement "
            f"({a.config_dir}) ; la session n'a pas {SETTINGS_KEY}."
        )
    descriptor = read_descriptor(effective)
    if descriptor:
        print(
            f"siege {descriptor.get('machine')} | lane {descriptor.get('workspace')} "
            f"| mode {descriptor.get('mode')} | compte {descriptor.get('account') or '-'}"
        )
    else:
        print("siege non configure : aucun descripteur de siege trouve.")
    m = measure(Path(effective) if effective else None)
    print(json.dumps(m, ensure_ascii=False))
    rc, lines = check_verdict(descriptor, m, session_dir)
    for line in lines:
        print(line)
    return rc


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("setup", help="cree le dossier de siege et pose env.GH_CONFIG_DIR")
    s.add_argument("--machine", help="siege (defaut : nom d'hote)")
    s.add_argument("--workspace", help="workspace de la lane (defaut : nom du dossier courant)")
    s.add_argument("--source-dir", help="dossier gh source (defaut : celui du compte machine)")
    s.add_argument("--config-dir", help="dossier de siege a creer (defaut : ~/.config/coursia-gh/<workspace>)")
    s.add_argument("--workspace-settings", help="settings.local.json ou poser env.GH_CONFIG_DIR")
    s.add_argument("--apply", action="store_true", help="ecrire (sinon a blanc)")
    s.set_defaults(func=cmd_setup)
    c = sub.add_parser("check", help="mesure le compte sous lequel sort gh ici")
    c.add_argument("--config-dir", help="dossier de siege a mesurer (defaut : env.GH_CONFIG_DIR)")
    c.set_defaults(func=cmd_check)
    r = sub.add_parser("run", help="execute une commande sous l'App du siege (`run -- gh ...`)")
    r.add_argument("--as-account", help="compte nomme : le jeton de ce compte est lu dans le "
                                       "trousseau de la machine (jamais par defaut)")
    r.add_argument("command", nargs=argparse.REMAINDER)
    r.set_defaults(func=cmd_run)
    a = ap.parse_args(argv)
    return a.func(a)


if __name__ == "__main__":
    sys.exit(main())
