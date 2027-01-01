"""Contrats CLI du client HTTP du service TSP (#35056 tranche 8, #27071 critere 3).

Le driver `mgs_tsp_gateway_driver.py` est le client HTTP de `POST /search/tsp`, le
service que le carnet MGS-07-TSP-CSharp expose par Kernel Gateway (noyau C#, moteur
natif MetaGeneticSharp). Ces tests n'exigent ni noyau C# ni passerelle : un faux
service local (http.server) journalise la requete recue et rend une reponse posee.
Le contrat CLI est verifie de bout en bout -- aide et version, lecture stdin/fichier,
une seule ligne JSON sur stdout, codes de sortie 0 ok / 2 invalide / 3 echec en
miroir de `status`, adresse resolue (--url, MGS_TSP_URL, defaut), sortie structuree
sous flux restreint.

Le transport reel (Kernel Gateway, noyau C#) est exerce par
test_mgs_tsp_notebook_endpoint.py. Valeurs de reference : carre unite, optimum 4.0.
"""

from __future__ import annotations

import contextlib
import json
import os
import subprocess
import sys
import threading
from collections.abc import Iterator
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))

import mgs_tsp_gateway_driver as driver

DRIVER = Path(driver.__file__).resolve()

SQUARE = [
    {"name": "A", "x": 0.0, "y": 0.0},
    {"name": "B", "x": 1.0, "y": 0.0},
    {"name": "C", "x": 1.0, "y": 1.0},
    {"name": "D", "x": 0.0, "y": 1.0},
]

OK_DOCUMENT: dict[str, Any] = {
    "status": "ok",
    "data": {"best_tour": ["A", "B", "C", "D"], "distance": 4.0, "history": [4.0]},
}


def _square_payload(**overrides: Any) -> dict[str, Any]:
    payload: dict[str, Any] = {
        "cities": [dict(city) for city in SQUARE],
        "algorithm": "ga",
        "params": {"population": 40, "generations": 60, "seed": 42},
    }
    payload.update(overrides)
    return payload


def _square_json() -> str:
    return json.dumps(_square_payload())


@contextlib.contextmanager
def _fake_service(
    http_status: int = 200,
    document: dict[str, Any] | None = None,
    raw: bytes | None = None,
) -> Iterator[tuple[str, list[dict[str, Any]]]]:
    """Faux service local : journalise chaque POST, rend une reponse posee.

    Rend le couple (URL du service, requetes recues) ; chaque requete recue porte
    `path`, `content_type` et `body` (octets bruts).
    """
    body = raw if raw is not None else json.dumps(document or OK_DOCUMENT).encode("utf-8")
    recorded: list[dict[str, Any]] = []

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self) -> None:  # noqa: N802 (nom impose par http.server)
            length = int(self.headers.get("Content-Length") or 0)
            recorded.append(
                {
                    "path": self.path,
                    "content_type": self.headers.get("Content-Type"),
                    "body": self.rfile.read(length),
                }
            )
            self.send_response(http_status)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def log_message(self, *args: Any) -> None:
            pass

    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        yield f"http://127.0.0.1:{server.server_port}{driver.ROUTE}", recorded
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=5)


def _cli(
    *args: str,
    stdin: bytes | None = None,
    cwd: Path | None = None,
    env_extra: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[bytes]:
    """Lance le vrai driver en sous-processus, hors de son repertoire par defaut."""
    env = dict(os.environ)
    # Meme regime d'encodage que la CI (Linux) : ni UTF-8 force ni encodage impose,
    # sauf ce que le test pose explicitement dans `env_extra`.
    env.pop("PYTHONIOENCODING", None)
    env.pop("PYTHONUTF8", None)
    # Aucune adresse heritee de l'environnement : chaque test pose la sienne.
    env.pop(driver.URL_ENV, None)
    if env_extra:
        env.update(env_extra)
    return subprocess.run(
        [sys.executable, str(DRIVER), *args],
        input=stdin,
        capture_output=True,
        cwd=cwd if cwd is not None else str(DRIVER.parent.parent),
        env=env,
        timeout=120,
        check=False,
    )


def _one_json_line(process: subprocess.CompletedProcess[bytes]) -> dict[str, Any]:
    stdout = process.stdout.decode("utf-8", errors="replace")
    lines = stdout.splitlines()
    assert len(lines) == 1, f"une seule ligne JSON attendue, lu : {stdout!r}"
    document = json.loads(lines[0])
    assert isinstance(document, dict)
    return document


# ---------------------------------------------------------------------------
# Aide et version : le contrat se lit sans entree, sans service
# ---------------------------------------------------------------------------

def test_help_is_readable_without_input():
    process = _cli("--help", stdin=b"")
    assert process.returncode == 0
    assert process.stderr == b""
    help_text = process.stdout.decode("utf-8")
    assert "usage: mgs_tsp_gateway_driver.py" in help_text
    assert "--input FICHIER" in help_text
    assert "--url URL" in help_text
    assert "--serve" in help_text
    assert "--port PORT" in help_text
    assert "--version" in help_text
    assert "0 ok, 2 entree invalide, 3 echec" in help_text
    assert driver.URL_ENV in help_text


def test_version_line_is_stable():
    process = _cli("--version", stdin=b"")
    assert process.returncode == 0
    assert process.stdout.decode("utf-8").splitlines() == [
        "mgs_tsp_gateway_driver.py " + driver.DRIVER_VERSION
    ]


# ---------------------------------------------------------------------------
# Succes : une ligne JSON, code 0, le document du service relaye tel quel
# ---------------------------------------------------------------------------

def test_stdin_success_relays_the_service_document_and_exits_0():
    with _fake_service() as (url, recorded):
        process = _cli("--url", url, stdin=_square_json().encode("utf-8"))
    assert process.returncode == 0
    assert process.stderr == b""
    assert _one_json_line(process) == OK_DOCUMENT
    assert len(recorded) == 1
    assert recorded[0]["path"] == driver.ROUTE
    assert recorded[0]["content_type"] == "application/json"
    # Le corps n'est pas analyse par le client : les octets lus sont ceux envoyes.
    assert recorded[0]["body"] == _square_json().encode("utf-8")


def test_input_file_is_resolved_from_the_working_directory(tmp_path: Path):
    (tmp_path / "corps.json").write_text(_square_json(), encoding="utf-8")
    with _fake_service() as (url, recorded):
        process = _cli("--input", "corps.json", "--url", url, cwd=tmp_path)
    assert process.returncode == 0
    assert _one_json_line(process) == OK_DOCUMENT
    assert recorded[0]["body"] == (tmp_path / "corps.json").read_bytes()


def test_url_comes_from_the_environment_variable():
    with _fake_service() as (url, recorded):
        process = _cli(stdin=_square_json().encode("utf-8"), env_extra={driver.URL_ENV: url})
    assert process.returncode == 0
    assert _one_json_line(process) == OK_DOCUMENT
    assert len(recorded) == 1


def test_explicit_url_wins_over_the_environment_variable():
    dead = f"http://127.0.0.1:{driver.free_port()}{driver.ROUTE}"
    with _fake_service() as (url, recorded):
        process = _cli(
            "--url", url, stdin=_square_json().encode("utf-8"),
            env_extra={driver.URL_ENV: dead},
        )
    assert process.returncode == 0
    assert len(recorded) == 1


def test_resolve_url_falls_back_to_the_loopback_default(monkeypatch):
    monkeypatch.delenv(driver.URL_ENV, raising=False)
    assert driver.resolve_url(None) == "http://127.0.0.1:8000/search/tsp"
    monkeypatch.setenv(driver.URL_ENV, "http://hote:9000/search/tsp")
    assert driver.resolve_url(None) == "http://hote:9000/search/tsp"
    assert driver.resolve_url("http://autre:1/search/tsp") == "http://autre:1/search/tsp"


# ---------------------------------------------------------------------------
# Codes de sortie en miroir de `status` (le document du service fait foi)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    ("case", "http_status", "exit_code"),
    [
        ("ok", 200, driver.EXIT_OK),
        ("invalid", 422, driver.EXIT_INVALID),
        ("error", 502, driver.EXIT_RUN_ERROR),
    ],
)
def test_cli_exit_codes_mirror_the_document_status(case, http_status, exit_code):
    document = {"status": case, "error": f"cas {case}"} if case != "ok" else OK_DOCUMENT
    with _fake_service(http_status=http_status, document=document) as (url, _recorded):
        process = _cli("--url", url, stdin=_square_json().encode("utf-8"))
    assert process.returncode == exit_code
    assert _one_json_line(process) == document


@pytest.mark.parametrize("stdin", [b"{not json", b"[]", b"[1, 2, 3]"])
def test_malformed_body_is_relayed_verbatim_and_the_service_refuses_it(stdin):
    refusal = {"status": "invalid", "error": "corps JSON illisible"}
    with _fake_service(http_status=422, document=refusal) as (url, recorded):
        process = _cli("--url", url, stdin=stdin)
    assert process.returncode == driver.EXIT_INVALID
    assert _one_json_line(process) == refusal
    # Le client ne juge pas le corps : le service a recu les octets tels quels.
    assert recorded[0]["body"] == stdin


# ---------------------------------------------------------------------------
# Entree inutilisable : status invalid, code 2, sans appeler le service
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("stdin", [b"", b"   \n"])
def test_empty_stdin_exits_2_without_calling_the_service(stdin):
    with _fake_service() as (url, recorded):
        process = _cli("--url", url, stdin=stdin)
    assert process.returncode == driver.EXIT_INVALID
    document = _one_json_line(process)
    assert document == {
        "status": "invalid",
        "error": "le corps de la requete doit etre un objet JSON",
    }
    assert recorded == []


def test_missing_input_file_exits_2(tmp_path: Path):
    process = _cli("--input", str(tmp_path / "absent.json"))
    assert process.returncode == driver.EXIT_INVALID
    document = _one_json_line(process)
    assert document["status"] == "invalid"
    assert "impossible de lire le fichier d'entree" in document["error"]


def test_input_file_not_utf8_exits_2(tmp_path: Path):
    (tmp_path / "corps.json").write_bytes(b'{"cities": [\xff\xfe]}')
    process = _cli("--input", str(tmp_path / "corps.json"))
    assert process.returncode == driver.EXIT_INVALID
    document = _one_json_line(process)
    assert document["status"] == "invalid"
    assert "n'est pas de l'UTF-8 valide" in document["error"]


def test_stdin_not_utf8_exits_2_without_calling_the_service():
    payload = _square_payload()
    payload["cities"][0]["name"] = "Z\u00fcrich"
    with _fake_service() as (url, recorded):
        process = _cli(
            "--url", url,
            stdin=json.dumps(payload, ensure_ascii=False).encode("utf-8"),
            env_extra={"PYTHONIOENCODING": "ascii:strict"},
        )
    assert process.returncode == driver.EXIT_INVALID
    document = _one_json_line(process)
    assert document == {
        "status": "invalid",
        "error": "l'entree standard n'est pas de l'UTF-8 valide",
    }
    assert recorded == []


def test_unknown_option_exits_2_with_a_json_line():
    process = _cli("--nope", stdin=_square_json().encode("utf-8"))
    assert process.returncode == driver.EXIT_INVALID
    document = _one_json_line(process)
    assert document["status"] == "invalid"
    assert "--nope" in document["error"]
    assert document["usage"].startswith("usage: mgs_tsp_gateway_driver.py")


# ---------------------------------------------------------------------------
# Echec de service : status error, code 3, une seule ligne JSON, aucune trace
# ---------------------------------------------------------------------------

def test_unreachable_service_exits_3_with_one_json_line():
    dead = f"http://127.0.0.1:{driver.free_port()}{driver.ROUTE}"
    process = _cli("--url", dead, stdin=_square_json().encode("utf-8"))
    assert process.returncode == driver.EXIT_RUN_ERROR
    document = _one_json_line(process)
    assert document["status"] == "error"
    assert f"service TSP injoignable a {dead}" in document["error"]
    assert "--serve" in document["error"]
    assert b"Traceback" not in process.stdout + process.stderr


@pytest.mark.parametrize(
    ("http_status", "raw", "fragment"),
    [
        (500, b"Internal Server Error", "reponse hors contrat du service TSP (HTTP 500, JSON illisible)"),
        (200, b'{"status": "weird"}', "status 'weird'"),
        (422, b'["ok"]', "reponse hors contrat du service TSP (HTTP 422, JSON non-objet)"),
    ],
)
def test_out_of_contract_response_exits_3(http_status, raw, fragment):
    with _fake_service(http_status=http_status, raw=raw) as (url, _recorded):
        process = _cli("--url", url, stdin=_square_json().encode("utf-8"))
    assert process.returncode == driver.EXIT_RUN_ERROR
    document = _one_json_line(process)
    assert document["status"] == "error"
    assert fragment in document["error"]
    assert b"Traceback" not in process.stdout + process.stderr


# ---------------------------------------------------------------------------
# Sortie structuree meme sur un flux restreint
# ---------------------------------------------------------------------------

def test_restricted_stdout_keeps_the_values(tmp_path: Path):
    payload = _square_payload()
    payload["cities"][0]["name"] = "Z\u00fcrich"
    (tmp_path / "corps.json").write_text(json.dumps(payload), encoding="utf-8")
    answer = {"status": "ok", "data": {"best_tour": ["B", "C", "D", "Z\u00fcrich"], "distance": 4.0}}
    with _fake_service(document=answer) as (url, _recorded):
        process = _cli(
            "--input", str(tmp_path / "corps.json"), "--url", url,
            env_extra={"PYTHONIOENCODING": "ascii"},
        )
    assert process.returncode == driver.EXIT_OK
    # Le flux porte le JSON echappe (lisible en ascii)...
    assert b"\\u00fc" in process.stdout
    assert b"\xc3\xbc" not in process.stdout
    # ...et le document decompile porte la valeur d'origine.
    assert _one_json_line(process) == answer


# ---------------------------------------------------------------------------
# Lancement du service : commande de la passerelle et preconditions
# ---------------------------------------------------------------------------

def test_gateway_command_carries_the_csharp_settings():
    command = driver.gateway_command(8123)
    assert command[0] == sys.executable
    assert command[1:3] == ["-m", "kernel_gateway"]
    assert "--KernelGatewayApp.api=kernel_gateway.notebook_http" in command
    assert "--KernelGatewayApp.seed_uri=MGS-07-TSP-CSharp.ipynb" in command
    assert "--KernelGatewayApp.port=8123" in command
    prefix_arg = next(a for a in command if a.startswith("--NotebookHTTPPersonality.comment_prefix="))
    assert json.loads(prefix_arg.split("=", 1)[1]) == {"C#": "//"}
    assert driver.NOTEBOOK.name == "MGS-07-TSP-CSharp.ipynb"
    assert driver.NOTEBOOK.is_file()


def test_gateway_env_forces_utf8_for_the_notebook():
    # Sous Windows, kernel_gateway lit le carnet avec l'encodage de la locale
    # (cp1252) : sans PYTHONUTF8=1 le noyau meurt au demarrage sur ses accents.
    env = driver.gateway_env()
    assert env["PYTHONUTF8"] == "1"
    for key in ("PATH", "SYSTEMROOT", "HOME"):
        if key in os.environ:
            assert env.get(key) == os.environ[key]


def test_serve_refuses_without_prerequisites(monkeypatch):
    monkeypatch.setattr(driver, "missing_prerequisites", lambda: ["DLL absente : x.dll"])
    with pytest.raises(driver.ServiceError, match="preconditions absentes : DLL absente : x.dll"):
        with driver.serve():
            pass


def test_missing_prerequisites_on_a_bare_directory(tmp_path: Path, monkeypatch):
    fake = tmp_path / "MGS-07-TSP-CSharp.ipynb"
    monkeypatch.setattr(driver, "SERIES_DIR", tmp_path)
    monkeypatch.setattr(driver, "NOTEBOOK", fake)
    assert driver.missing_prerequisites() == [f"carnet illisible ou absent : {fake}"]
    fake.write_text(
        json.dumps(
            {
                "cells": [
                    {"cell_type": "markdown", "source": ['#r "ignore.md"\n']},
                    {"cell_type": "code", "source": ['#r "absent.dll"\n', 'Console.WriteLine(1);\n']},
                ],
                "metadata": {"kernelspec": {"name": "no-such-kernel-xyz"}},
            }
        ),
        encoding="utf-8",
    )
    problems = driver.missing_prerequisites()
    assert any("DLL absente : absent.dll" in p for p in problems)
    # Le `#r` d'une cellule markdown n'est pas une reference du noyau.
    assert not any("ignore.md" in p for p in problems)
    try:
        import jupyter_client  # noqa: F401
    except ImportError:
        assert any("jupyter_client absent" in p for p in problems)
    else:
        assert any("kernelspec 'no-such-kernel-xyz' absent" in p for p in problems)
