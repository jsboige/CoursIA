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

Quel chemin pour quel siege : ``setup`` refuse de lui-meme un compte bride (seau
GraphQL sous 5 000) ou sans droit de push, et renvoie vers ``run``. Mesure du
13/12 : ai-01, po-2023 et Web1 ont un compte public sain ; po-2024, po-2025 et
po-2026 ont un compte collaborateur invisible publiquement (404 anonyme) ;
po-2027 et po-2028 n'ont pas de compte visible.

La verification exige trois faits mesures sous le nouveau dossier : le login est
celui du siege, le seau GraphQL a une limite d'au moins 5 000 points (un compte
bride au tarif anonyme est refuse), et le compte a le droit de push sur le depot.
Un echec laisse ``settings.local.json`` intact.

Mesure du 13/12 sur ai-01 : la session Claude Code en cours a pris la variable
sans redemarrage (relecture des reglages). Si ce n'est pas le cas sur un siege,
elle prend effet au demarrage suivant ; d'ici la, prefixer
``GH_CONFIG_DIR=<dossier> gh ...``.

Codes de sortie : 0 succes (ou a blanc sans defaut) ; 1 verification echouee ;
2 siege sans compte, compte absent du trousseau ou jeton en clair.
"""

from __future__ import annotations

import argparse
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


class SeatConfigError(Exception):
    """Echec qui interdit d'ecrire quoi que ce soit (code 2)."""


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
        raise SeatConfigError("le hosts.yml source porte un jeton en clair : refus de le recopier")
    users = block.get("users") or {}
    for name, entry in users.items():
        if isinstance(entry, dict) and any(key in entry for key in TOKEN_KEYS):
            raise SeatConfigError(
                f"le compte {name} a un jeton en clair dans hosts.yml : refus de le recopier"
            )
    by_lower = {name.lower(): name for name in users}
    if account.lower() not in by_lower:
        raise SeatConfigError(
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


def cmd_setup(a: argparse.Namespace) -> int:
    machine = (a.machine or socket.gethostname()).lower()
    workspace = a.workspace or Path.cwd().name
    try:
        account = seat_account(machine)
        source = Path(a.source_dir) if a.source_dir else default_source_dir()
        hosts = build_hosts(yaml.safe_load((source / "hosts.yml").read_text(encoding="utf-8")), account)
    except (SeatConfigError, OSError) as exc:
        print(f"REFUS : {exc}", file=sys.stderr)
        return 2
    seat = Path(a.config_dir) if a.config_dir else default_seat_dir(workspace)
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
    if a.workspace_settings:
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
    print(f"OK : la lane sort sous {account}. D'ici la : GH_CONFIG_DIR=\"{seat}\" gh ...")
    return 0


def cmd_run(a: argparse.Namespace) -> int:
    """Execute une commande sous l'App du siege (sieges sans compte sain).

    Le jeton d'installation est forge par ``gh_identity.lecture_token`` (PEM
    deposee ou coffre partage), pose dans l'environnement de l'enfant seul,
    jamais affiche ni ecrit.
    """
    command = list(a.command)
    if command and command[0] == "--":
        command = command[1:]
    if not command:
        print("REFUS : rien a executer (`run -- gh ...`).", file=sys.stderr)
        return 2
    slug = gh_identity.app_slug()
    token = gh_identity.lecture_token(slug)
    if not token:
        print(
            f"REFUS : pas de jeton pour l'App du siege ({slug or 'slug inconnu'}) — "
            "deposer la PEM ou l'entree de coffre (cf. github-access-policy.md §3.1).",
            file=sys.stderr,
        )
        return 2
    env = os.environ.copy()
    env["GH_TOKEN"] = token
    env.pop("GITHUB_TOKEN", None)
    return subprocess.run(command, env=env).returncode


def cmd_check(_: argparse.Namespace) -> int:
    print(f"GH_CONFIG_DIR={os.environ.get('GH_CONFIG_DIR', '<non pose>')}")
    m = measure(Path(os.environ["GH_CONFIG_DIR"]) if os.environ.get("GH_CONFIG_DIR") else None)
    print(json.dumps(m, ensure_ascii=False))
    if "error" in m:
        return 1
    shared = m["login"].lower() == gh_identity.SHARED_LOGIN.lower()
    print("LOGIN PARTAGE : cette session vide le seau commun." if shared else "identite propre.")
    return 1 if shared else 0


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
    c.set_defaults(func=cmd_check)
    r = sub.add_parser("run", help="execute une commande sous l'App du siege (`run -- gh ...`)")
    r.add_argument("command", nargs=argparse.REMAINDER)
    r.set_defaults(func=cmd_run)
    a = ap.parse_args(argv)
    return a.func(a)


if __name__ == "__main__":
    sys.exit(main())
