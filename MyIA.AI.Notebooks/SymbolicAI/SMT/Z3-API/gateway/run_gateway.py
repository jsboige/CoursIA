# -*- coding: utf-8 -*-
"""Lanceur du service Kernel Gateway Z3 Sudoku (issue #22439).

Defauts mesures sur le demarrage documente par #21100 :

1. **Le kernel demarre dans le repertoire du processus, pas dans celui du
   carnet.** Lance depuis un autre dossier avec un ``seed_uri`` absolu, le
   kernel meurt au seed. Ce lanceur se place donc dans son propre dossier
   (celui du carnet servi) avant de demarrer le gateway.
2. **Un seed rate ne fait pas tomber le serveur, il le fige.** La ressource
   ``/sudoku/solve`` est enregistree, ``/_api/spec/swagger.json`` continue de
   rendre 200, mais ``POST /sudoku/solve`` ne repond jamais : le client expire
   sans pouvoir distinguer une panne d'un calcul lent.

Ce lanceur traite les deux : il **verifie le carnet et les dependances avant
de demarrer le gateway** (notebook present, ``kernel_gateway`` et ``z3``
importables). Un preflight en echec sort immediatement avec un code retour
non nul et un message lisible, au lieu d'un service qui pend. Le coeur du
service vit dans le carnet lui-meme (section 4 de ``Z3-02-Sudoku-Python``,
tranche 2 de #35056) : il n'y a plus de module ``z3_sudoku_core`` a
localiser.

Usage :
    python run_gateway.py                    # port 8899
    python run_gateway.py --port 8900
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

# Le carnet servi est le carnet phare de la serie (acceptation v2 de #21100) :
# il porte le cours, les exercices et la cellule annotee ``# POST /sudoku/solve``.
# Le chemin est relatif au dossier du lanceur, qui est aussi le dossier de
# travail du gateway (voir ``main``), d'ou le ``../``.
SERVICE_NOTEBOOK = "../Z3-02-Sudoku-Python.ipynb"
DEFAULT_PORT = 8899

EXIT_PREFLIGHT = 2


def core_dir() -> Path:
    """Dossier du lanceur, donc celui du carnet servi.

    Resolu depuis ``__file__`` : le resultat ne depend pas du repertoire
    courant, ce qui est precisement le defaut corrige ici.
    """
    return Path(__file__).resolve().parent


def check_core_cell(notebook: Path) -> List[str]:
    """Verifie que le carnet porte une cellule de coeur definissant
    ``solve_request`` et que sa source compile.

    Le coeur vit dans le carnet depuis la tranche 2 de #35056 : un carnet
    dont la cellule de coeur a disparu ou ne compile plus demarre un
    service qui repond 200 sans jamais repondre sur ``/sudoku/solve``.
    """
    problems: List[str] = []
    try:
        data = json.loads(notebook.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return [f"carnet de service illisible : {notebook} ({exc})"]
    core_sources = []
    for cell in data.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        source = "".join(cell.get("source", []))
        if "def solve_request" in source:
            core_sources.append(source)
    if not core_sources:
        problems.append(
            f"cellule de coeur absente : aucune cellule code du carnet "
            f"{notebook} ne definit solve_request"
        )
        return problems
    for source in core_sources:
        try:
            compile(source, str(notebook), "exec")
        except SyntaxError as exc:
            problems.append(
                f"cellule de coeur non compilable : {notebook} ({exc})"
            )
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
        problems.extend(check_core_cell(notebook))

    try:
        import kernel_gateway  # noqa: F401
    except ImportError:
        problems.append(
            "dependance manquante : kernel_gateway "
            "(le paquet PyPI s'appelle jupyter_kernel_gateway, "
            "mais son module s'importe kernel_gateway)"
        )

    try:
        import z3  # noqa: F401
    except ImportError:
        problems.append(
            "dependance manquante : z3 (pip install -r requirements.txt)"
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
        description="Demarre le service Kernel Gateway Z3 Sudoku depuis son propre dossier."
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
            f"sur /_api/spec/swagger.json sans jamais repondre sur /sudoku/solve "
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
    print(f"[gateway] endpoint      : http://127.0.0.1:{args.port}/sudoku/solve")
    sys.stdout.flush()
    return subprocess.call(command)


if __name__ == "__main__":
    sys.exit(main())
