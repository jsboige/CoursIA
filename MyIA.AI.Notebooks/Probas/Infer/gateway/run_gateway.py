# -*- coding: utf-8 -*-
"""Lanceur du service Kernel Gateway Probas TrueSkill (issue #27217).

Reprend le patron du lanceur Z3 Sudoku (#22439) : deux defauts mesures sur le
demarrage documente par #21100 —

1. **Le kernel demarre dans le repertoire du processus, pas dans celui du
   carnet.** Ce lanceur se place donc dans son propre dossier avant de demarrer
   le gateway, avec un ``seed_uri`` relatif.
2. **Un seed rate ne fait pas tomber le serveur, il le fige.** La ressource
   ``/probas/trueskill`` est enregistree, ``/_api/spec/swagger.json`` continue
   de rendre 200, mais ``POST /probas/trueskill`` ne repond jamais : le client
   expire sans pouvoir distinguer une panne d'un calcul lent.

Ce lanceur **verifie le carnet et les dependances avant de demarrer le
gateway** : carnet present et lisible, cellules de code compilables, cellule
annotee ``# POST /probas/trueskill``, ``kernel_gateway`` importable. Un
preflight en echec sort immediatement avec un code retour non nul et un message
lisible. Tout le service vit dans le carnet
``Infer-07b-TrueSkill-Formules-Fermees-Python`` (#35056) : il n'y a plus de
module a localiser.

Usage :
    python run_gateway.py                    # port 8897
    python run_gateway.py --port 8901
    python run_gateway.py --check-only       # preflight seul, ne demarre rien
    python run_gateway.py -- --debug         # arguments transmis au gateway
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path
from typing import List, Sequence

# Le carnet servi est le jumeau Python de la serie (issue #27217) : il porte le
# cours, les exercices et la cellule annotee ``# POST /probas/trueskill``. Le
# chemin est relatif au dossier du lanceur, qui est aussi le dossier de travail
# du gateway (voir ``main``), d'ou le ``../``.
SERVICE_NOTEBOOK = "../Infer-07b-TrueSkill-Formules-Fermees-Python.ipynb"
ENDPOINT_ANNOTATION = "# POST /probas/trueskill"
DEFAULT_PORT = 8897

EXIT_PREFLIGHT = 2


def core_dir() -> Path:
    """Dossier du lanceur, dont part le chemin du carnet servi.

    Resolu depuis ``__file__`` : le resultat ne depend pas du repertoire
    courant, ce qui est precisement le defaut corrige ici.
    """
    return Path(__file__).resolve().parent


def check_notebook(notebook: Path) -> List[str]:
    """Controle statique du carnet servi, sans executer ses cellules.

    Un carnet illisible, une cellule qui ne compile pas ou l'absence de la
    cellule d'endpoint donneraient un gateway qui demarre mais ne repond pas.
    """
    try:
        cells = json.loads(notebook.read_text(encoding="utf-8"))["cells"]
        sources = ["".join(c["source"]) for c in cells if c["cell_type"] == "code"]
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return [f"carnet de service illisible : {notebook} ({exc!r})"]

    problems: List[str] = []
    for index, source in enumerate(sources):
        try:
            compile(source, f"<cellule de code {index}>", "exec")
        except SyntaxError as exc:
            problems.append(f"cellule de code {index} non compilable : {exc}")

    annotated = [s for s in sources if s.lstrip().startswith(ENDPOINT_ANNOTATION)]
    if not annotated:
        problems.append(f"cellule annotee absente : {ENDPOINT_ANNOTATION}")
    return problems


def preflight(directory: Path) -> List[str]:
    """Verifie que le service peut demarrer. Rend la liste des problemes.

    Ne demarre rien et ne change pas de repertoire : appelable depuis un test.
    Une liste vide signifie que le demarrage est sur.
    """
    problems: List[str] = []

    # ``resolve()`` : le carnet servi vit un niveau au-dessus du lanceur, et le
    # message d'erreur doit nommer un chemin reel, pas ``gateway/../...``.
    notebook = (Path(directory) / SERVICE_NOTEBOOK).resolve()

    if not notebook.is_file():
        problems.append(f"carnet de service absent : {notebook}")
    else:
        problems.extend(check_notebook(notebook))

    try:
        import kernel_gateway  # noqa: F401
    except ImportError:
        problems.append(
            "dependance manquante : kernel_gateway "
            "(le paquet PyPI s'appelle jupyter_kernel_gateway, "
            "mais son module s'importe kernel_gateway)"
        )

    return problems


def build_arguments(directory: Path, port: int, extra: Sequence[str]) -> List[str]:
    """Ligne de commande du gateway, ``seed_uri`` relatif au dossier servi."""
    return [
        sys.executable,
        "-m",
        "kernel_gateway",
        "--KernelGatewayApp.api=kernel_gateway.notebook_http",
        f"--KernelGatewayApp.seed_uri={SERVICE_NOTEBOOK}",
        f"--KernelGatewayApp.port={port}",
        "--JupyterWebsocketPersonality.list_kernels=True",
        *extra,
    ]


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Demarre le service Kernel Gateway Probas TrueSkill depuis son propre dossier."
    )
    parser.add_argument(
        "--port",
        type=int,
        default=DEFAULT_PORT,
        help=f"port d'ecoute (defaut {DEFAULT_PORT})",
    )
    parser.add_argument(
        "--check-only",
        action="store_true",
        help="n'execute que le preflight et sort (0 = pret, 2 = probleme)",
    )
    parser.add_argument(
        "gateway_args",
        nargs=argparse.REMAINDER,
        help="arguments transmis au gateway, apres --",
    )
    args = parser.parse_args(argv)

    directory = core_dir()
    problems = preflight(directory)
    if problems:
        for problem in problems:
            print(f"[gateway] {problem}", file=sys.stderr)
        print(
            "[gateway] demarrage refuse : dans cet etat le service repondrait 200 "
            f"sur /_api/spec/swagger.json sans jamais repondre sur /probas/trueskill "
            f"(voir #22439).",
            file=sys.stderr,
        )
        return EXIT_PREFLIGHT

    if args.check_only:
        print(f"[gateway] preflight OK : {directory}")
        return 0

    extra = [a for a in args.gateway_args if a != "--"]
    os.chdir(directory)

    command = build_arguments(directory, args.port, extra)
    print(f"[gateway] dossier servi : {directory}")
    print(f"[gateway] endpoint      : http://127.0.0.1:{args.port}/probas/trueskill")
    sys.stdout.flush()
    return subprocess.call(command)


if __name__ == "__main__":
    sys.exit(main())
