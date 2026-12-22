"""Driver ligne-de-commande du coeur TSP pour la cellule Kernel Gateway C#.

Pli 0 v2 (#27218) : le carnet MGS-07-TSP-CSharp tourne sous kernel C# (.NET Interactive)
et consomme directement le sous-module MetaGeneticSharp. Le coeur d'optimisation
du service web est Python (`mgs_tsp_core`). La cellule d'endpoint `# POST /search/tsp`
du carnet invoque ce driver en sous-processus (stdin = corps JSON, stdout =
reponse du contrat) : un seul carnet porte cours + TP + service, sans jumeau
Python (veto Q168 respecte).

Contrat CLI (#27071, critere 3 de l'EPIC #26930) -- le MEME coeur `mgs_tsp_core.run`
que le service FastAPI `mgs_tsp_service.py`, aucune reimplementation :

    python mgs_tsp_gateway_driver.py                        # corps JSON sur stdin
    python mgs_tsp_gateway_driver.py --input corps.json     # corps JSON dans un fichier
    python mgs_tsp_gateway_driver.py --help                 # contrat lisible par un agent
    python mgs_tsp_gateway_driver.py --version

Sortie : une ligne JSON `{"status": "ok"|"invalid"|"error", ...}` sur stdout, le
meme contrat que `mgs_tsp_service.py` (FastAPI) et que la cellule d'endpoint.
Entree : `--input FICHIER` lit le corps en UTF-8 ; sans cette option, le corps est
lu sur l'entree standard et decode selon l'encodage de stdin de l'interpreteur
(variables PYTHONUTF8 / PYTHONIOENCODING), comme le fait la cellule du carnet.
Codes de sortie :

    0  ok
    2  entree invalide (JSON illisible, fichier d'entree introuvable ou non UTF-8,
       corps hors bornes, option inconnue)
    3  echec de l'optimisation (le coeur n'a pas produit de tour)

La cellule `RunTspCore` du carnet ne passe aucun argument et ne lit que stdout :
elle observe donc la meme ligne JSON qu'avant, et le code 0 d'un payload valide
est inchange.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, NoReturn

sys.path.insert(0, str(Path(__file__).resolve().parent))

from mgs_tsp_core import TspInputError, TspRunError, run

EXIT_OK = 0
EXIT_INVALID = 2
EXIT_RUN_ERROR = 3

# Version du contrat CLI, alignee sur celle que declare le service
# (`mgs_tsp_service.create_app()`, argument `version=`) ; le test dedie
# verifie l'egalite des deux, pour que les frontends ne derivent pas en silence.
DRIVER_VERSION = "0.1.0"

RUN_ERROR_MESSAGE = "echec de l'optimisation TSP"


def _emit(document: dict[str, Any]) -> None:
    """Ecrit une ligne JSON sur stdout, meme si l'encodage de sortie est restreint."""
    try:
        sys.stdout.write(json.dumps(document, ensure_ascii=False) + "\n")
    except UnicodeEncodeError:
        # Pipe ou console dans un encodage qui ne porte pas tous les caracteres
        # (cp1252, ascii) : le JSON echappe porte les memes valeurs.
        sys.stdout.write(json.dumps(document, ensure_ascii=True) + "\n")


def _read_payload(input_path: str) -> Any:
    """Lit le corps JSON depuis `input_path` ('-' = stdin) ; leve TspInputError."""
    if input_path == "-":
        try:
            raw = sys.stdin.read()
        except UnicodeDecodeError as exc:
            raise TspInputError("l'entree standard n'est pas de l'UTF-8 valide") from exc
    else:
        try:
            raw = Path(input_path).read_text(encoding="utf-8")
        except OSError as exc:
            raise TspInputError(
                f"impossible de lire le fichier d'entree {input_path!r} : {exc.strerror or exc}"
            ) from exc
        except UnicodeDecodeError as exc:
            raise TspInputError(
                f"le fichier d'entree {input_path!r} n'est pas de l'UTF-8 valide"
            ) from exc
    if not raw.strip():
        return None
    return json.loads(raw)


class _ContractArgumentParser(argparse.ArgumentParser):
    """ArgumentParser dont les erreurs d'usage sortent au contrat (une ligne JSON)."""

    def error(self, message: str) -> NoReturn:
        _emit(
            {
                "status": "invalid",
                "error": "option invalide : " + message,
                "usage": self.format_usage().strip(),
            }
        )
        raise SystemExit(EXIT_INVALID)


def build_parser() -> argparse.ArgumentParser:
    """Construit le parseur : le contrat CLI est decrit ici, pour `--help`."""
    parser = _ContractArgumentParser(
        prog="mgs_tsp_gateway_driver.py",
        description=(
            "Optimisation du voyageur de commerce (TSP) par metaheuristiques : "
            "frontend ligne-de-commande du coeur mgs_tsp_core, le meme que le "
            "service FastAPI mgs_tsp_service.py et que la cellule d'endpoint du "
            "carnet MGS-07-TSP-CSharp."
        ),
        epilog=(
            "Codes de sortie : 0 ok, 2 entree invalide, 3 echec de l'optimisation. "
            'Sortie : une ligne JSON {"status": "ok"|"invalid"|"error", ...}.'
        ),
    )
    parser.add_argument(
        "--input",
        "-i",
        metavar="FICHIER",
        default="-",
        help="fichier portant le corps JSON, lu en UTF-8 (defaut : '-' = entree standard)",
    )
    parser.add_argument(
        "--version",
        action="version",
        version="%(prog)s " + DRIVER_VERSION,
        help="affiche la version du contrat et sort",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    """Execute le contrat CLI et retourne le code de sortie (0 / 2 / 3)."""
    args = build_parser().parse_args(argv)
    try:
        payload = _read_payload(args.input)
        data = run(payload)
    except (TspInputError, json.JSONDecodeError) as exc:
        _emit({"status": "invalid", "error": str(exc)})
        return EXIT_INVALID
    except TspRunError:
        _emit({"status": "error", "error": RUN_ERROR_MESSAGE})
        return EXIT_RUN_ERROR
    except Exception:
        _emit({"status": "error", "error": RUN_ERROR_MESSAGE})
        return EXIT_RUN_ERROR
    _emit({"status": "ok", "data": data})
    return EXIT_OK


if __name__ == "__main__":
    sys.exit(main())
