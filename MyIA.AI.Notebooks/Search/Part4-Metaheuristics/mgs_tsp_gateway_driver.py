"""Client HTTP du service TSP du carnet MGS-07-TSP-CSharp (tranche 8 de #35056).

Le service web `POST /search/tsp` est le carnet MGS-07-TSP-CSharp lui-meme, servi
par Kernel Gateway (mode notebook_http) sous noyau C# (.NET Interactive) : le coeur
`TspService` du carnet cable le moteur natif MetaGeneticSharp. Ce module est un
client ecrit avec la seule bibliotheque standard ; il ne reimplemente ni le contrat
ni l'algorithme -- il transporte des octets et rend le document du service.

Contrat CLI (#27071, critere 3 de l'EPIC #26930) :

    python mgs_tsp_gateway_driver.py                        # corps JSON sur stdin
    python mgs_tsp_gateway_driver.py --input corps.json     # corps JSON dans un fichier
    python mgs_tsp_gateway_driver.py --url http://hote:port/search/tsp
    python mgs_tsp_gateway_driver.py --serve [--port 8000]  # lance le service et attend
    python mgs_tsp_gateway_driver.py --help                 # contrat lisible par un agent
    python mgs_tsp_gateway_driver.py --version

Entree : `--input FICHIER` lit le corps en UTF-8 ; sans cette option, le corps est
lu sur l'entree standard et decode selon l'encodage de stdin de l'interpreteur
(variables PYTHONUTF8 / PYTHONIOENCODING). Le corps n'est pas analyse ici : il est
envoye tel quel au service, avec `Content-Type: application/json`.

Sortie : une ligne JSON sur stdout -- le document meme du service,
`{"status": "ok", "data": {...}}`, `{"status": "invalid", "error": "..."}` ou
`{"status": "error", "error": "..."}`.

Codes de sortie :

    0  ok           HTTP 200
    2  entree invalide : HTTP 422 ; ou corps vide, fichier d'entree illisible ou non
       UTF-8, option inconnue -- ces trois cas-la sans interroger le service
    3  echec : HTTP 502 ; ou service injoignable, reponse hors contrat

Adresse du service : `--url`, sinon la variable d'environnement MGS_TSP_URL, sinon
http://127.0.0.1:8000/search/tsp -- l'adresse que `--serve` ouvre par defaut.

`--serve` et `serve()` lancent la passerelle avec les reglages propres a un carnet
C# : prefixe d'annotation `//` (`gateway_command`), dossier du carnet comme
dossier de travail (`serve` / `_serve`) et `PYTHONUTF8=1` (`gateway_env`, sous
Windows la passerelle ouvre sinon le carnet en cp1252).
"""

from __future__ import annotations

import argparse
import contextlib
import json
import os
import re
import socket
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from collections.abc import Iterator
from pathlib import Path
from typing import Any, NoReturn

SERIES_DIR = Path(__file__).resolve().parent
NOTEBOOK = SERIES_DIR / "MGS-07-TSP-CSharp.ipynb"
ROUTE = "/search/tsp"
DEFAULT_PORT = 8000
DEFAULT_URL = f"http://127.0.0.1:{DEFAULT_PORT}{ROUTE}"
URL_ENV = "MGS_TSP_URL"

# Les cellules annotees du carnet (`// POST /search/tsp`, `// ResponseInfo POST
# /search/tsp`) sont en C# : le prefixe d'annotation par defaut de Kernel Gateway
# est `#`, une directive preprocesseur dans cette langue.
COMMENT_PREFIX = {"C#": "//"}
STARTUP_TIMEOUT = 300.0

EXIT_OK = 0
EXIT_INVALID = 2
EXIT_RUN_ERROR = 3

# Version du contrat CLI. 0.1.0 : le coeur etait un module Python local ; 0.2.0 :
# le service est le carnet C# derriere Kernel Gateway, les codes de sortie sont
# les memes et l'adresse du service devient un parametre.
DRIVER_VERSION = "0.2.0"

EXIT_BY_STATUS = {"ok": EXIT_OK, "invalid": EXIT_INVALID, "error": EXIT_RUN_ERROR}


class InputError(Exception):
    """Entree inutilisable avant tout appel au service (status invalid, code 2)."""


class ServiceError(Exception):
    """Le service n'a pas rendu de document du contrat (status error, code 3)."""


def _emit(document: dict[str, Any]) -> None:
    """Ecrit une ligne JSON sur stdout, meme si l'encodage de sortie est restreint."""
    try:
        sys.stdout.write(json.dumps(document, ensure_ascii=False) + "\n")
    except UnicodeEncodeError:
        # Pipe ou console dans un encodage qui ne porte pas tous les caracteres
        # (cp1252, ascii) : le JSON echappe porte les memes valeurs.
        sys.stdout.write(json.dumps(document, ensure_ascii=True) + "\n")


def _read_payload(input_path: str) -> str:
    """Lit le corps JSON depuis `input_path` ('-' = stdin) ; leve InputError."""
    if input_path == "-":
        try:
            raw = sys.stdin.read()
        except UnicodeDecodeError as exc:
            raise InputError("l'entree standard n'est pas de l'UTF-8 valide") from exc
    else:
        try:
            raw = Path(input_path).read_text(encoding="utf-8")
        except OSError as exc:
            raise InputError(
                f"impossible de lire le fichier d'entree {input_path!r} : {exc.strerror or exc}"
            ) from exc
        except UnicodeDecodeError as exc:
            raise InputError(
                f"le fichier d'entree {input_path!r} n'est pas de l'UTF-8 valide"
            ) from exc
    if not raw.strip():
        raise InputError("le corps de la requete doit etre un objet JSON")
    return raw


def resolve_url(explicit: str | None = None) -> str:
    """Adresse du service : argument, puis MGS_TSP_URL, puis le defaut."""
    return explicit or os.environ.get(URL_ENV) or DEFAULT_URL


def call_service(url: str, body: bytes, timeout: float = 600.0) -> dict[str, Any]:
    """POST `body` au service ; retourne son document, ou leve ServiceError.

    Un document du contrat est un objet JSON dont `status` vaut ok, invalid ou error.
    Le code HTTP n'est pas lu ici : il est redondant avec `status` (200 / 422 / 502).
    """
    request = urllib.request.Request(
        url, data=body, method="POST", headers={"Content-Type": "application/json"}
    )
    try:
        with urllib.request.urlopen(request, timeout=timeout) as response:
            status, payload = response.status, response.read()
    except urllib.error.HTTPError as exc:
        status, payload = exc.code, exc.read()
    except OSError as exc:
        # URLError (injoignable), connexion refusee ou coupee, delai depasse.
        reason = exc.reason if isinstance(exc, urllib.error.URLError) else exc
        raise ServiceError(
            f"service TSP injoignable a {url} : {reason} "
            f"(lancer le service : python {Path(__file__).name} --serve)"
        ) from exc
    try:
        document = json.loads(payload.decode("utf-8"))
    except (UnicodeDecodeError, ValueError):
        document = None
    if document is None:
        label = "JSON illisible"
    elif not isinstance(document, dict):
        label = "JSON non-objet"
    else:
        label = f"status {document.get('status')!r}"
    if not isinstance(document, dict) or document.get("status") not in EXIT_BY_STATUS:
        # Ni la page d'erreur de la passerelle ni aucune trace ne fuit : le verdict seul.
        raise ServiceError(f"reponse hors contrat du service TSP (HTTP {status}, {label})")
    return document


def _dll_references() -> list[str]:
    """Chemins des `#r "..."` du carnet, tels qu'ecrits (relatifs a son dossier)."""
    notebook = json.loads(NOTEBOOK.read_text(encoding="utf-8"))
    references: list[str] = []
    for cell in notebook.get("cells", []):
        if cell.get("cell_type") == "code":
            references += re.findall(r'^#r\s+"([^"]+)"', "".join(cell.get("source", "")), re.MULTILINE)
    return references


def missing_prerequisites() -> list[str]:
    """Ce qui manque pour servir le carnet sur ce siege (liste vide : tout est la)."""
    try:
        notebook = json.loads(NOTEBOOK.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return [f"carnet illisible ou absent : {NOTEBOOK}"]
    problems: list[str] = []
    for reference in _dll_references():
        if not (SERIES_DIR / reference).is_file():
            problems.append(f"DLL absente : {reference} (dotnet build du sous-module MetaGeneticSharp)")
    kernelspec = notebook.get("metadata", {}).get("kernelspec", {}).get("name", "")
    try:
        from jupyter_client.kernelspec import KernelSpecManager
    except ImportError:
        problems.append("paquet jupyter_client absent (pip install jupyter_kernel_gateway)")
    else:
        if kernelspec not in KernelSpecManager().find_kernel_specs():
            problems.append(
                f"kernelspec {kernelspec!r} absent (dotnet interactive jupyter install)"
            )
    try:
        import kernel_gateway  # noqa: F401
    except ImportError:
        problems.append("paquet kernel_gateway absent (pip install jupyter_kernel_gateway)")
    return problems


def gateway_command(port: int = DEFAULT_PORT) -> list[str]:
    """Commande qui sert le carnet (une liste : aucun shell ne la re-quote).

    Le repertoire de travail du noyau est celui de la passerelle : c'est le dossier
    du carnet, pour que ses `#r` relatifs resolvent.
    """
    return [
        sys.executable, "-m", "kernel_gateway",
        "--KernelGatewayApp.api=kernel_gateway.notebook_http",
        f"--KernelGatewayApp.seed_uri={NOTEBOOK.name}",
        "--NotebookHTTPPersonality.comment_prefix=" + json.dumps(COMMENT_PREFIX),
        "--KernelGatewayApp.ip=127.0.0.1",
        f"--KernelGatewayApp.port={port}",
    ]


def gateway_env() -> dict[str, str]:
    """Environnement de la passerelle : PYTHONUTF8 force la lecture du carnet.

    Sous Windows, `kernel_gateway` ouvre le carnet avec l'encodage de la locale
    (cp1252), qui ne porte pas ses accents UTF-8 : le noyau meurt au demarrage
    (`UnicodeDecodeError: 'charmap' codec can't decode byte ...`). En UTF-8 mode,
    `open()` lit le carnet sans erreur, quelle que soit la locale.
    """
    return {**os.environ, "PYTHONUTF8": "1"}


def free_port() -> int:
    """Un port TCP libre sur la boucle locale."""
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as probe:
        probe.bind(("127.0.0.1", 0))
        return int(probe.getsockname()[1])


def wait_until_ready(
    base_url: str,
    timeout: float = STARTUP_TIMEOUT,
    process: subprocess.Popen[bytes] | None = None,
) -> None:
    """Attend que le service reponde au contrat.

    La passerelle execute tout le carnet au demarrage du noyau : une requete qui
    arrive avant la fin de ce seed attend le noyau. L'essai de pret est une requete
    invalide (`[]`) a laquelle le service doit repondre `invalid`. Un processus
    deja sorti (journal fatal) fait echouer l'attente tout de suite.
    """
    deadline = time.monotonic() + timeout
    last: ServiceError | None = None
    while True:
        if process is not None and process.poll() is not None:
            raise ServiceError(
                f"la passerelle s'est arretee au demarrage (code {process.returncode})"
            )
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            where = f" ({last})" if last else ""
            raise ServiceError(
                f"le service TSP n'a pas repondu au contrat sous {timeout:.0f} s a {base_url}{where}"
            )
        try:
            document = call_service(base_url + ROUTE, b"[]", timeout=min(remaining, 30.0))
        except ServiceError as exc:
            last = exc
            time.sleep(1.0)
            continue
        if document.get("status") != "invalid":
            raise ServiceError(
                f"essai de pret : le service a repondu {document.get('status')!r} a un corps invalide"
            )
        return


def _stop(process: subprocess.Popen[bytes]) -> None:
    """Arrete la passerelle ET son noyau : sous Windows, l'enfant survit a son pere."""
    if process.poll() is None:
        if os.name == "nt":
            subprocess.run(
                ["taskkill", "/PID", str(process.pid), "/T", "/F"],
                check=False, capture_output=True,
            )
        else:
            process.terminate()
    try:
        process.wait(timeout=15)
    except subprocess.TimeoutExpired:
        process.kill()


@contextlib.contextmanager
def serve(timeout: float = STARTUP_TIMEOUT) -> Iterator[str]:
    """Sert le carnet sur un port libre ; rend l'URL de base ; arrete tout a la sortie."""
    problems = missing_prerequisites()
    if problems:
        raise ServiceError("preconditions absentes : " + " ; ".join(problems))
    base_url = f"http://127.0.0.1:{free_port()}"
    with tempfile.TemporaryFile() as log:
        process = subprocess.Popen(
            gateway_command(int(base_url.rsplit(":", 1)[1])),
            cwd=str(SERIES_DIR), stdout=log, stderr=subprocess.STDOUT, env=gateway_env(),
        )
        try:
            try:
                wait_until_ready(base_url, timeout, process)
            except ServiceError as exc:
                log.seek(0)
                tail = log.read().decode("utf-8", errors="replace")[-1500:].strip()
                raise ServiceError(f"{exc} -- journal de la passerelle : {tail or '(vide)'}") from None
            yield base_url
        finally:
            _stop(process)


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
            "Optimisation du voyageur de commerce (TSP) par metaheuristiques : client "
            "HTTP de POST /search/tsp, le service que le carnet MGS-07-TSP-CSharp "
            "expose par Kernel Gateway (noyau C#, moteur MetaGeneticSharp)."
        ),
        epilog=(
            "Codes de sortie : 0 ok, 2 entree invalide, 3 echec. "
            'Sortie : une ligne JSON {"status": "ok"|"invalid"|"error", ...}. '
            f"Service : --url, sinon {URL_ENV}, sinon {DEFAULT_URL}. "
            f"--serve lance le service sur --port (defaut {DEFAULT_PORT}) et attend Ctrl+C."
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
        "--url",
        metavar="URL",
        default=None,
        help=f"adresse du service (defaut : {URL_ENV}, sinon {DEFAULT_URL})",
    )
    parser.add_argument(
        "--serve",
        action="store_true",
        help="lance le service (le carnet sous Kernel Gateway) et attend Ctrl+C",
    )
    parser.add_argument(
        "--port",
        type=int,
        default=DEFAULT_PORT,
        help=f"port d'ecoute de --serve (defaut : {DEFAULT_PORT})",
    )
    parser.add_argument(
        "--version",
        action="version",
        version="%(prog)s " + DRIVER_VERSION,
        help="affiche la version du contrat et sort",
    )
    return parser


def _serve(port: int) -> int:
    problems = missing_prerequisites()
    if problems:
        for problem in problems:
            print(f"precondition absente : {problem}", file=sys.stderr)
        return EXIT_RUN_ERROR
    print(
        f"Service TSP : http://127.0.0.1:{port}{ROUTE} (carnet {NOTEBOOK.name}, "
        "prete apres l'execution du carnet ; Ctrl+C pour arreter)",
        flush=True,
    )
    try:
        return subprocess.call(gateway_command(port), cwd=str(SERIES_DIR), env=gateway_env())
    except KeyboardInterrupt:
        return EXIT_OK


def main(argv: list[str] | None = None) -> int:
    """Execute le contrat CLI et retourne le code de sortie (0 / 2 / 3)."""
    args = build_parser().parse_args(argv)
    if args.serve:
        return _serve(args.port)
    try:
        body = _read_payload(args.input).encode("utf-8")
        document = call_service(resolve_url(args.url), body)
    except InputError as exc:
        _emit({"status": "invalid", "error": str(exc)})
        return EXIT_INVALID
    except ServiceError as exc:
        _emit({"status": "error", "error": str(exc)})
        return EXIT_RUN_ERROR
    _emit(document)
    return EXIT_BY_STATUS[document["status"]]


if __name__ == "__main__":
    sys.exit(main())
