"""Contrats CLI du driver TSP (critere 3 de #27071, EPIC #26930).

Le driver `mgs_tsp_gateway_driver.py` est le troisieme frontend du coeur
`mgs_tsp_core.run`, avec le service FastAPI `mgs_tsp_service.py` et la cellule
d'endpoint Kernel Gateway du carnet MGS-07-TSP-CSharp. Ces tests verifient le contrat
CLI : aide et version lisibles sans entree, lecture sur stdin ou dans un fichier,
une seule ligne JSON sur stdout, codes de sortie distincts (0 ok / 2 invalide /
3 echec) qui refletent les codes HTTP du service, et parite des documents sur un
meme corps -- le meme coeur, aucune reimplementation.

Valeurs de reference : celles de test_mgs_tsp_core.py (carre unite, optimum 4.0).
"""

from __future__ import annotations

import io
import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))

import mgs_tsp_gateway_driver as driver
from mgs_tsp_core import TspRunError, run

DRIVER = Path(driver.__file__).resolve()

SQUARE = [
    {"name": "A", "x": 0.0, "y": 0.0},
    {"name": "B", "x": 1.0, "y": 0.0},
    {"name": "C", "x": 1.0, "y": 1.0},
    {"name": "D", "x": 0.0, "y": 1.0},
]


def _square_payload(**overrides: Any) -> dict[str, Any]:
    # Copie des villes : deux tests renomment une ville (canal d'encodage) ;
    # muter le dict partage ferait fuir l'etat vers les tests suivants.
    payload = {"cities": [dict(city) for city in SQUARE], "algorithm": "ga",
               "params": {"population": 40, "generations": 60, "seed": 42}}
    payload.update(overrides)
    return payload


def _square_json() -> str:
    return json.dumps(_square_payload())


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
# Aide et version : le contrat se lit sans entree, sans dependance
# ---------------------------------------------------------------------------

def test_help_is_readable_without_input():
    process = _cli("--help", stdin=b"")
    assert process.returncode == 0
    assert process.stderr == b""
    help_text = process.stdout.decode("utf-8")
    assert "usage: mgs_tsp_gateway_driver.py" in help_text
    assert "--input FICHIER" in help_text
    assert "--version" in help_text
    assert "mgs_tsp_core" in help_text
    assert "0 ok, 2 entree invalide, 3 echec de l'optimisation" in help_text


def test_version_line_is_stable():
    process = _cli("--version", stdin=b"")
    assert process.returncode == 0
    assert process.stdout.decode("utf-8").splitlines() == [
        "mgs_tsp_gateway_driver.py " + driver.DRIVER_VERSION
    ]


def test_version_equals_the_fastapi_service_version():
    pytest.importorskip("fastapi")
    from mgs_tsp_service import create_app

    assert driver.DRIVER_VERSION == create_app().version


# ---------------------------------------------------------------------------
# Succes : une ligne JSON, code 0, le resultat du coeur
# ---------------------------------------------------------------------------

def test_stdin_success_is_one_json_line_and_exit_0():
    process = _cli(stdin=_square_json().encode("utf-8"))
    assert process.returncode == 0
    assert process.stderr == b""
    document = _one_json_line(process)
    assert document["status"] == "ok"
    assert document["data"]["distance"] == pytest.approx(4.0, abs=1e-6)
    assert sorted(document["data"]["best_tour"]) == ["A", "B", "C", "D"]


def test_input_file_is_resolved_from_the_working_directory(tmp_path: Path):
    (tmp_path / "corps.json").write_text(_square_json(), encoding="utf-8")
    process = _cli("--input", "corps.json", cwd=tmp_path)
    assert process.returncode == 0
    assert _one_json_line(process)["status"] == "ok"


def test_output_data_is_the_core_result():
    payload = _square_payload()
    process = _cli(stdin=json.dumps(payload).encode("utf-8"))
    assert process.returncode == 0
    assert _one_json_line(process)["data"] == run(payload)


# ---------------------------------------------------------------------------
# Parite avec le service FastAPI : meme document, code CLI en miroir du code HTTP
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    ("case", "http_status", "exit_code"),
    [("ok", 200, driver.EXIT_OK), ("invalid", 422, driver.EXIT_INVALID),
     ("error", 502, driver.EXIT_RUN_ERROR)],
)
def test_cli_codes_mirror_the_http_codes(
    case, http_status, exit_code, monkeypatch, capsys
):
    pytest.importorskip("fastapi")
    import mgs_tsp_service as service

    payload = _square_payload()
    if case == "invalid":
        payload["algorithm"] = "simulated_annealing"
    if case == "error":
        def failing_run(_payload: Any) -> dict[str, Any]:
            raise TspRunError("defaut injecte par le test")

        monkeypatch.setattr(driver, "run", failing_run)
        monkeypatch.setattr(service, "run", failing_run)

    # Cote CLI : le driver lit `sys.stdin` au moment de l'appel.
    monkeypatch.setattr(sys, "stdin", io.StringIO(json.dumps(payload)))
    assert driver.main([]) == exit_code
    cli_lines = capsys.readouterr().out.splitlines()
    assert len(cli_lines) == 1
    cli_document = json.loads(cli_lines[0])

    # Cote service : la route reelle, en processus, sans reseau ni port.
    route = next(
        r for r in service.create_app().routes if getattr(r, "path", None) == "/search/tsp"
    )
    response = route.endpoint(service.TspRunRequest.model_validate(payload))
    assert response.status_code == http_status
    assert json.loads(response.body) == cli_document


# ---------------------------------------------------------------------------
# Entree invalide : une ligne JSON de status invalid, code 2
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    ("label", "stdin", "fragment"),
    [
        ("json-illisible", b"{not json", "Expecting"),
        ("vide", b"", "objet JSON"),
        ("non-objet", b"[]", "objet JSON"),
    ],
)
def test_unusable_stdin_exits_2(label, stdin, fragment):
    process = _cli(stdin=stdin)
    assert process.returncode == driver.EXIT_INVALID, label
    document = _one_json_line(process)
    assert document["status"] == "invalid", label
    assert fragment in document["error"], label


def test_payload_out_of_bounds_exits_2():
    payload = _square_payload(algorithm="simulated_annealing")
    process = _cli(stdin=json.dumps(payload).encode("utf-8"))
    assert process.returncode == driver.EXIT_INVALID
    document = _one_json_line(process)
    assert document["status"] == "invalid"
    assert "algorithme inconnu" in document["error"]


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


def test_stdin_not_utf8_exits_2():
    payload = _square_payload()
    payload["cities"][0]["name"] = "Z\u00fcrich"
    # Corps reellement non ASCII (octets UTF-8), lu par un interpreteur dont
    # l'entree standard est ascii strict : le driver le refuse au contrat.
    process = _cli(
        stdin=json.dumps(payload, ensure_ascii=False).encode("utf-8"),
        env_extra={"PYTHONIOENCODING": "ascii:strict"},
    )
    assert process.returncode == driver.EXIT_INVALID
    document = _one_json_line(process)
    assert document["status"] == "invalid"
    assert "l'entree standard n'est pas de l'UTF-8 valide" == document["error"]


def test_unknown_option_exits_2_with_a_json_line():
    process = _cli("--nope", stdin=_square_json().encode("utf-8"))
    assert process.returncode == driver.EXIT_INVALID
    document = _one_json_line(process)
    assert document["status"] == "invalid"
    assert "--nope" in document["error"]
    assert document["usage"].startswith("usage: mgs_tsp_gateway_driver.py")


# ---------------------------------------------------------------------------
# Sortie structuree meme sur un flux restreint
# ---------------------------------------------------------------------------

def test_restricted_stdout_keeps_the_values(tmp_path: Path):
    payload = _square_payload()
    payload["cities"][0]["name"] = "Z\u00fcrich"
    (tmp_path / "corps.json").write_text(json.dumps(payload), encoding="utf-8")
    process = _cli(
        "--input", str(tmp_path / "corps.json"),
        env_extra={"PYTHONIOENCODING": "ascii"},
    )
    assert process.returncode == driver.EXIT_OK
    # Le flux porte le JSON echappe (lisible en ascii)...
    assert b"\\u00fc" in process.stdout
    assert b"\xc3\xbc" not in process.stdout
    # ...et le document decompile porte la valeur d'origine.
    document = _one_json_line(process)
    assert document["status"] == "ok"
    assert sorted(document["data"]["best_tour"]) == ["B", "C", "D", "Z\u00fcrich"]
