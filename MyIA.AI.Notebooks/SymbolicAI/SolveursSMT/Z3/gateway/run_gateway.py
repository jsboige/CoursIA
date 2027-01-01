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
import ast
import re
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

# Premiere ligne de la cellule d'endpoint : c'est elle que ``notebook-http``
# reconnait pour enregistrer la ressource (voir ``endpoint_indices`` dans
# ``test_z3_02_notebook_endpoint.py``). Sans elle, le gateway demarre mais
# aucune ressource n'est enregistree.
ENDPOINT_ANNOTATION = "# POST /sudoku/solve"


def core_dir() -> Path:
    """Dossier du lanceur, donc celui du carnet servi.

    Resolu depuis ``__file__`` : le resultat ne depend pas du repertoire
    courant, ce qui est precisement le defaut corrige ici.
    """
    return Path(__file__).resolve().parent


def _defines_solve_request(source: str) -> bool:
    """Vrai si la source definit une fonction ``solve_request`` (AST).

    Un test par sous-chaine ``"def solve_request"`` laisserait passer
    ``def solve_request_v2(`` : l'AST exige le nom exact.
    """
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return False
    return any(
        isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
        and node.name == "solve_request"
        for node in ast.walk(tree)
    )


def check_core_cell(notebook: Path) -> List[str]:
    """Verifie que le carnet porte la cellule annotee d'endpoint et, avant
    elle, une cellule de coeur qui definit ``solve_request`` et
    s'execute dans un namespace neuf.

    Le coeur vit dans le carnet depuis la tranche 2 de #35056 (cellule
    20), l'endpoint annote dans la cellule suivante (22) : une annotation
    absente, une definition manquante ou une cellule qui leve a
    l'execution demarrent un service qui repond 200 sans jamais repondre
    sur ``/sudoku/solve``. La compilation seule ne suffit pas : elle
    laisse passer une cellule qui leve au demarrage.
    """
    problems: List[str] = []
    try:
        data = json.loads(notebook.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return [f"carnet de service illisible : {notebook} ({exc})"]
    code_cells = []
    for cell in data.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        code_cells.append("".join(cell.get("source", [])))
    endpoint_index = None
    for index, source in enumerate(code_cells):
        premieres_lignes = [ligne.strip() for ligne in source.splitlines() if ligne.strip()]
        if premieres_lignes and premieres_lignes[0] == ENDPOINT_ANNOTATION:
            endpoint_index = index
            break
    if endpoint_index is None:
        problems.append(
            f"cellule annotee absente : aucune cellule code du carnet "
            f"{notebook} ne commence par {ENDPOINT_ANNOTATION!r}"
        )
        return problems
    # Candidatures par regex ancree sur le nom exact : une cellule
    # non compilable doit aboutir au controle de compilation, pas etre
    # rejetee en amont comme absente (l'AST seul ne la distingue pas).
    core_sources = [
        source
        for source in code_cells[:endpoint_index]
        if re.search(r"(?m)^\s*(?:async\s+)?def\s+solve_request\s*\(", source)
    ]
    if not core_sources:
        problems.append(
            f"cellule de coeur absente : aucune cellule code avant "
            f"l'endpoint du carnet {notebook} ne definit solve_request"
        )
        return problems
    for source in core_sources:
        try:
            code = compile(source, str(notebook), "exec")
        except SyntaxError as exc:
            problems.append(
                f"cellule de coeur non compilable : {notebook} ({exc})"
            )
            continue
        if not _defines_solve_request(source):
            problems.append(
                f"cellule de coeur sans solve_request : {notebook} "
                f"(la definition apparente n'est pas une fonction "
                f"nommee solve_request)"
            )
            continue
        try:
            exec(code, {"__name__": "__main__"})
        except Exception as exc:  # noqa: BLE001 - tout leve refute le demarrage
            problems.append(
                f"cellule de coeur non executable : {notebook} ({exc})"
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
