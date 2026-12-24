#!/usr/bin/env python3
"""Installe et lance localement un jeu Lean4Game (serveur + jeu officiel).

Pourquoi ce script existe
-------------------------

L'EPIC « Origami Lean » (#24838) ouvre son pli 1 sur le constat du mainteneur :
la serie `Lean-01` → `Lean-06` **explique** Lean, et un debutant lit six carnets
avant d'avoir rien manipule. La fille 1.1 (#29282) demande d'**installer et
lancer** le jeu officiel en local, puis de cartographier le monde du jeu vers
les chapitres de nos carnets.

La recette existe deja, mais elle est dispersee dans la documentation du jeu
(`doc/game/running_locally.md` du serveur lean4game) et elle suppose deux
choses que la documentation ne dit pas ensemble :

1. le **dossier du jeu doit être un frère du dossier du serveur** : le serveur
   cherche les jeux locaux dans le répertoire *parent* de son propre dépôt
   (`server/src/gameData.ts`, `REPO_PARENT_DIR = resolve(dirname, '..', '..',
   '..')`) et n'en liste que le `owner` « local » **en mode développement**
   (`NODE_ENV=development`) ;
2. le mode développement est aussi ce qui désactive le bac à sable bubblewrap
   (`server/src/lean/sandbox.ts`) : sans lui, `lake serve` ne se lance pas sur
   une machine Windows.

Ce script en fait une commande unique, verifiee : il clone les deux dépôts
depuis leurs URL officielles, construit le jeu, installe le serveur, lance la
pile, puis **mesure** que le jeu repond (liste des jeux, puis lecture d'un
niveau). Il ne vendore rien : les deux dépôts restent des clones Git, la
licence GPL-3.0 du serveur est respectee par construction.

Usage
-----

    python scripts/lean/install_lean4game.py                 # installe + lance + verifie
    python scripts/lean/install_lean4game.py --no-launch     # installe seulement
    python scripts/lean/install_lean4game.py --verify-only   # verifie une pile deja lancee

Codes de sortie : 0 (succes), 1 (echec, message sur stderr).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path

SERVER_REPO = "https://github.com/leanprover-community/lean4game.git"
SERVER_DIRNAME = "lean4game"

# Les jeux oficiales listes par le serveur lui-meme (server/config.json).
GAME_REPOS: dict[str, str] = {
    "nng4": "https://github.com/leanprover-community/nng4.git",
}

# Premier niveau du monde "Tutorial" du jeu NNG4 : la preuve que le jeu
# repond, au-dela du simple "le serveur demarre". L'identifiant de niveau est
# son numero dans le monde (les donnees de jeu sont nommees
# `level__<Monde>__<numero>.json`), pas le nom du fichier source.
PROBE_WORLD = "Tutorial"
PROBE_LEVEL = "1"

DEFAULT_ROOT = Path.home() / ".cache" / "lean4game"

# Journal du client (vite) : c'est la seule source du port qu'il prend reellement.
CLIENT_LOG_NAME = "lean4game-local.log"
MOTIF_PORT_CLIENT = re.compile(r"Local:\s+https?://(?:localhost|127\.0\.0\.1):(\d+)/")


def log(message: str) -> None:
    """Affiche un message d'avancement sur stdout."""
    print(f"[lean4game] {message}", flush=True)


def fail(message: str) -> None:
    """Affiche un message d'echec sur stderr et sort en code 1."""
    print(f"[lean4game] ECHEC : {message}", file=sys.stderr, flush=True)
    raise SystemExit(1)


def add_elan_to_path() -> None:
    """Ajoute le dossier d'elan au PATH de ce processus et de ses enfants.

    elan peut etre installe sans etre dans le PATH du shell courant ; `lake`
    est alors introuvable, ici comme dans les commandes lancees ensuite.
    """
    elan_home = os.environ.get("ELAN_HOME") or Path.home() / ".elan"
    elan_bin = Path(elan_home) / "bin"
    if elan_bin.is_dir():
        os.environ["PATH"] = os.environ.get("PATH", "") + os.pathsep + str(elan_bin)


def require_tools() -> None:
    """Verifie que la toolchain necessaire est presente, et donne la recette si absente."""
    missing = [name for name in ("git", "node", "npm") if not shutil.which(name)]
    if missing:
        fail(
            "executable(s) absent(s) : "
            + ", ".join(missing)
            + " — installer Node.js (>= 22) et Git, puis relancer"
        )
    if not shutil.which("lake"):
        fail(
            "elan/lake absent : installer Lean 4 via elan "
            "(https://leanprover-community.github.io/get_started.html), "
            "puis relancer"
        )


def resolve_executable(command: list[str]) -> list[str]:
    """Resout un nom nu par le chemin que le systeme trouve (npm -> npm.CMD sous Windows).

    ``CreateProcess`` ne cherche pas les extensions au-dela de ``.exe`` : lancer
    ``npm`` en nom nu depuis Python echoue en ``WinError 2`` alors que
    ``shutil.which("npm")`` le trouve. Le nom resolu passe par le PATH.
    """
    found = shutil.which(command[0])
    if found:
        return [found, *command[1:]]
    return list(command)


def run(
    command: list[str],
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    check: bool = True,
) -> int:
    """Execute une commande et renvoie son code de sortie."""
    log("$ " + " ".join(command))
    merged = {**os.environ, **(env or {})}
    completed = subprocess.run(
        resolve_executable(command),
        cwd=str(cwd) if cwd else None,
        env=merged,
        check=False,
    )
    if check and completed.returncode != 0:
        fail(f"la commande a echoue (code {completed.returncode}) : {' '.join(command)}")
    return completed.returncode


def clone_or_update(url: str, destination: Path) -> None:
    """Clone le depot si absent, sinon le met a jour en avance rapide."""
    if (destination / ".git").exists():
        log(f"depot deja present, mise a jour : {destination}")
        run(["git", "-C", str(destination), "pull", "--ff-only"], check=False)
        return
    destination.parent.mkdir(parents=True, exist_ok=True)
    log(f"clone : {url} -> {destination}")
    run(["git", "clone", "--depth", "1", url, str(destination)])


def build_game(game_dir: Path, with_cache: bool) -> None:
    """Construit le jeu : dependances, cache Mathlib, puis compilation des niveaux."""
    def run_lake(command: list[str], check: bool = True) -> None:
        lean_exec = str(Path(__file__).with_name("lean_exec.py"))
        run(
            [sys.executable, lean_exec, "run", "--backend", "auto",
             "--cwd", str(game_dir), "--", *command],
            check=check,
        )

    log("mise a jour des dependances du jeu (lake update -R)")
    run_lake(["lake", "update", "-R"])
    if with_cache:
        log("telechargement du cache Mathlib (lake exe cache get)")
        run_lake(["lake", "exe", "cache", "get"], check=False)
    log("compilation du jeu (lake build)")
    run_lake(["lake", "build"])
    gamedata = game_dir / ".lake" / "gamedata"
    if not gamedata.exists():
        fail(f"le build n'a produit aucune donnee de jeu dans {gamedata}")
    log(f"donnees de jeu produites : {gamedata}")


def install_server(server_dir: Path) -> None:
    """Installe les dependances node du serveur et de son client."""
    if not (server_dir / "node_modules").exists():
        log("installation des dependances node (npm install)")
        run(["npm", "install", "--no-audit", "--no-fund"], cwd=server_dir)
    else:
        log("dependances node deja installees")


def launch(server_dir: Path, port: int, client_port: int) -> None:
    """Demarre la pile (serveur + client) en mode developpement, en arriere-plan."""
    log_file = server_dir / CLIENT_LOG_NAME
    env = {
        "NODE_ENV": "development",
        "PORT": str(port),
        "CLIENT_PORT": str(client_port),
    }
    log(f"demarrage de la pile (mode developpement), journal : {log_file}")
    with log_file.open("w", encoding="utf-8") as handle:
        subprocess.Popen(
            resolve_executable(["npm", "start"]),
            cwd=str(server_dir),
            env={**os.environ, **env},
            stdout=handle,
            stderr=subprocess.STDOUT,
            start_new_session=(os.name != "nt"),
        )


def client_port_from_log(server_dir: Path, default: int, timeout: float = 90.0) -> int:
    """Lit le port que le client annonce ; ``default`` si le journal ne le dit pas a temps.

    Quand le port demande est occupe, vite en prend un autre sans prevenir le
    serveur : le port reel ne se lit que dans la ligne ``Local:`` du journal.
    """
    log_file = server_dir / CLIENT_LOG_NAME
    deadline = time.time() + timeout
    while True:
        try:
            texte = log_file.read_text(encoding="utf-8", errors="replace")
        except OSError:
            texte = ""
        # Les couleurs du terminal coupent l'URL : "localhost:<echap>3001<echap>/".
        sans_couleur = re.sub(r"\x1b\[[0-9;]*m", "", texte)
        found = MOTIF_PORT_CLIENT.search(sans_couleur)
        if found:
            return int(found.group(1))
        if time.time() >= deadline:
            return default
        time.sleep(2.0)


def http_get_json(url: str, timeout: float = 10.0) -> object:
    """Recupere un JSON par HTTP ; leve une exception en cas d'echec."""
    with urllib.request.urlopen(url, timeout=timeout) as response:
        return json.loads(response.read().decode("utf-8"))


def wait_for_api(port: int, timeout: float = 120.0) -> None:
    """Attend que l'API du serveur reponde, ou echoue apres `timeout` secondes."""
    deadline = time.time() + timeout
    url = f"http://localhost:{port}/api/games"
    while time.time() < deadline:
        try:
            http_get_json(url, timeout=5.0)
            return
        except (urllib.error.URLError, TimeoutError, ConnectionError, OSError):
            time.sleep(2.0)
    fail(f"l'API du serveur n'a pas repondu sur {url} apres {timeout:.0f}s")


def verify(port: int, game_id: str) -> None:
    """Mesure que le jeu est servi : liste des jeux, puis lecture d'un niveau."""
    games = http_get_json(f"http://localhost:{port}/api/games")
    entries = games if isinstance(games, list) else []
    local = [
        entry
        for entry in entries
        if isinstance(entry, dict) and entry.get("owner") == "local"
    ]
    if not local:
        fail(
            "aucun jeu local n'est servi — le jeu doit etre un dossier frère "
            "du depot serveur, et le serveur doit tourner en NODE_ENV=development"
        )
    ids = [str(entry.get("repo", "")) for entry in local]
    log(f"jeux locaux servis : {ids}")
    if game_id not in ids:
        fail(f"le jeu attendu '{game_id}' n'est pas servi (servis : {ids})")

    level = http_get_json(
        f"http://localhost:{port}/api/data/local/{game_id}/level/"
        f"{PROBE_WORLD}/{PROBE_LEVEL}"
    )
    if not isinstance(level, dict) or not level:
        fail(f"le niveau {PROBE_WORLD}/{PROBE_LEVEL} est vide : le jeu ne repond pas")
    title = str(level.get("title") or "")
    if not title:
        fail(f"le niveau {PROBE_WORLD}/{PROBE_LEVEL} n'a pas de titre : reponse inattendue")
    log(f"niveau lu : {PROBE_WORLD}/{PROBE_LEVEL} — titre : {title}")

    game = http_get_json(f"http://localhost:{port}/api/data/local/{game_id}/game")
    nodes = (game.get("worlds") or {}).get("nodes") or {} if isinstance(game, dict) else {}
    total = sum(len(node.get("levels") or []) for node in nodes.values())
    log(f"jeu servi : {len(nodes)} mondes, {total} niveaux")
    for name, node in nodes.items():
        log(f"  - {name} : {len(node.get('levels') or [])} niveaux")
    statement = ""
    probe = (nodes.get(PROBE_WORLD) or {}).get("levels") or []
    if probe:
        statement = " ".join(str(probe[0].get("statement") or "").split())
    log(f"enonce du premier niveau : {statement[:160]}")


def parse_args(argv: list[str]) -> argparse.Namespace:
    """Parse les arguments de la ligne de commande."""
    parser = argparse.ArgumentParser(
        description="Installer et lancer un jeu Lean4Game en local.",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=DEFAULT_ROOT,
        help=f"racine d'installation (defaut : {DEFAULT_ROOT})",
    )
    parser.add_argument(
        "--game",
        default="nng4",
        choices=sorted(GAME_REPOS),
        help="jeu a installer (defaut : nng4)",
    )
    parser.add_argument("--port", type=int, default=8000, help="port de l'API serveur")
    parser.add_argument("--client-port", type=int, default=3000, help="port du client")
    parser.add_argument(
        "--no-launch",
        action="store_true",
        help="installer sans demarrer la pile",
    )
    parser.add_argument(
        "--verify-only",
        action="store_true",
        help="verifier une pile deja lancee (aucune installation)",
    )
    parser.add_argument(
        "--skip-cache",
        action="store_true",
        help="ne pas telecharger le cache Mathlib (si deja en place)",
    )
    parser.add_argument(
        "--game-id",
        default=None,
        help=(
            "identifiant du jeu servi (par defaut : le nom du dossier, qui "
            "est aussi l'identifiant dans l'URL /local/<id>)"
        ),
    )
    return parser.parse_args(argv)


def main(argv: list[str]) -> int:
    """Point d'entree : installe, lance et verifie le jeu."""
    args = parse_args(argv)
    game_id = args.game_id or args.game

    if args.verify_only:
        wait_for_api(args.port)
        verify(args.port, game_id)
        log("verification : OK")
        return 0

    add_elan_to_path()
    require_tools()
    root = args.root.expanduser()
    server_dir = root / SERVER_DIRNAME
    game_dir = root / game_id

    clone_or_update(SERVER_REPO, server_dir)
    clone_or_update(GAME_REPOS[game_id], game_dir)
    build_game(game_dir, with_cache=not args.skip_cache)
    install_server(server_dir)

    if args.no_launch:
        log("installation terminee (pile non demarree)")
        return 0

    launch(server_dir, args.port, args.client_port)
    wait_for_api(args.port)
    verify(args.port, game_id)
    client_port = client_port_from_log(server_dir, args.client_port)
    if client_port != args.client_port:
        log(
            f"le port {args.client_port} est occupe : le client a pris le port {client_port}"
        )
    log(f"jeu jouable : http://localhost:{client_port}/local/{game_id}")
    log("verification : OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
