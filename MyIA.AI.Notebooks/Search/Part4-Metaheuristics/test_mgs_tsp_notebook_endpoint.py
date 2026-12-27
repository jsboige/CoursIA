"""Contrats du service TSP servi par le carnet MGS-07-TSP-CSharp (#35056 tranche 8).

Le service `POST /search/tsp` est le carnet lui-meme, servi par Kernel Gateway
(mode notebook_http) sous noyau C# (.NET Interactive) : le coeur `TspService`
cable le moteur natif MetaGeneticSharp (GA panmictique et modele insulaire).
Le contrat HTTP -- 200/422, Content-Type application/json, document ok/invalid --
est celui qu'exposait l'ancien port Python ; ce fichier remplace
test_mgs_tsp_core.py.

Deux familles de tests :

  - STRUCTURE (toujours jouee, stdlib seule) : le carnet porte une cellule
    d'endpoint et une cellule ResponseInfo annotees en premiere ligne, le coeur
    declare TspService et la variable REQUEST, aucun code ne cite la pile Python
    retiree, les fichiers retires ont disparu, les requirements nomment Kernel
    Gateway et le contrat de capacite aussi.
  - TRANSPORT REEL (fixture `service`) : la passerelle est lancee sur un port
    libre et le contrat est rejoue par HTTP -- optimum exact du carnet a 7 villes
    (36,649329) et du carre unite (4,0), parite seedee, refus 422 lisibles, GET
    405, route publiee par Swagger, client CLI de bout en bout. Ces tests se
    sautent en citant #35056 la ou le noyau C# ou les DLL du sous-module
    manquent, comme en CI.

Valeurs de reference mesurees par HTTP reel (deux demarrages successifs de la
passerelle : documents entiers identiques pour une meme graine) : tour de
demonstration FAGBCDE, distance 36,649329, 80 generations ; carre unite 4,0.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

import pytest

SERIES_DIR = Path(__file__).resolve().parent
NOTEBOOK_PATH = SERIES_DIR / "MGS-07-TSP-CSharp.ipynb"
REPO_ROOT = SERIES_DIR.parents[2]

sys.path.insert(0, str(SERIES_DIR))

import mgs_tsp_gateway_driver as driver  # noqa: E402

DRIVER = Path(driver.__file__).resolve()

DEMO_CITIES = [
    {"name": "A", "x": 0, "y": 0},
    {"name": "B", "x": 9, "y": 0},
    {"name": "C", "x": 10, "y": 5},
    {"name": "D", "x": 5, "y": 9},
    {"name": "E", "x": 0, "y": 6},
    {"name": "F", "x": -3, "y": 3},
    {"name": "G", "x": 4, "y": 3},
]
DEMO_NAMES = [city["name"] for city in DEMO_CITIES]
DEMO_SEED42_TOUR = ["F", "A", "G", "B", "C", "D", "E"]
EXACT_OPTIMUM = 36.649329

SQUARE = [
    {"name": "A", "x": 0.0, "y": 0.0},
    {"name": "B", "x": 1.0, "y": 0.0},
    {"name": "C", "x": 1.0, "y": 1.0},
    {"name": "D", "x": 0.0, "y": 1.0},
]
COLINEAR = [
    {"name": "A", "x": 0.0, "y": 0.0},
    {"name": "B", "x": 1.0, "y": 0.0},
    {"name": "C", "x": 2.0, "y": 0.0},
    {"name": "D", "x": 3.0, "y": 0.0},
]

RETIRED_FILES = ("mgs_tsp_core.py", "mgs_tsp_service.py", "test_mgs_tsp_core.py")
RETIRED_SYMBOLS = ("mgs_tsp_core", "mgs_tsp_service", "fastapi", "uvicorn", "httpx")


def square_payload(**overrides: Any) -> dict[str, Any]:
    payload: dict[str, Any] = {
        "cities": [dict(city) for city in SQUARE],
        "algorithm": "ga",
        "params": {"population": 40, "generations": 60, "seed": 42},
    }
    payload.update(overrides)
    return payload


def demo_payload(seed: int = 42, algorithm: str = "ga") -> dict[str, Any]:
    params: dict[str, Any] = {"population": 60, "generations": 80, "seed": seed}
    if algorithm == "islands":
        params.update({"island_nb": 4, "migration_period": 5})
    return {"cities": DEMO_CITIES, "algorithm": algorithm, "params": params}


# ---------------------------------------------------------------------------
# Structure du carnet et de la serie (toujours jouee)
# ---------------------------------------------------------------------------

def _notebook() -> dict[str, Any]:
    return json.loads(NOTEBOOK_PATH.read_text(encoding="utf-8"))


def _cells_of(cell_type: str) -> list[tuple[int, str]]:
    return [
        (index, "".join(cell.get("source", [])))
        for index, cell in enumerate(_notebook()["cells"])
        if cell.get("cell_type") == cell_type
    ]


def test_notebook_runs_on_the_csharp_kernel():
    kernelspec = _notebook()["metadata"]["kernelspec"]
    assert kernelspec["name"] == ".net-csharp"
    assert kernelspec["language"] == "C#"


def test_single_endpoint_annotation_is_the_first_line_of_its_cell():
    annotation = re.compile(r"^\s*//\s*POST\s+/search/tsp\s*$")
    hits = [(i, s) for i, s in _cells_of("code") if annotation.match(s.splitlines()[0])]
    assert len(hits) == 1, "une seule cellule d'endpoint annotee `// POST /search/tsp`"
    anywhere = [i for i, s in _cells_of("code") if any(annotation.match(l) for l in s.splitlines())]
    assert anywhere == [hits[0][0]], "l'annotation doit rester la premiere ligne de la cellule"


def test_single_response_info_annotation_is_the_first_line_of_its_cell():
    annotation = re.compile(r"^\s*//\s*ResponseInfo\s+POST\s+/search/tsp\s*$")
    hits = [(i, s) for i, s in _cells_of("code") if annotation.match(s.splitlines()[0])]
    assert len(hits) == 1, "une seule cellule ResponseInfo annotee"
    anywhere = [i for i, s in _cells_of("code") if any(annotation.match(l) for l in s.splitlines())]
    assert anywhere == [hits[0][0]], "l'annotation doit rester la premiere ligne de la cellule"


def test_endpoint_and_response_info_print_one_line_each():
    for pattern in (r"^\s*//\s*POST\s+/search/tsp\s*$", r"^\s*//\s*ResponseInfo\s+POST\s+/search/tsp\s*$"):
        cell = next(s for _, s in _cells_of("code") if re.match(pattern, s.splitlines()[0]))
        assert cell.count("Console.WriteLine(") == 1, pattern


def test_core_cell_declares_tspservice_and_the_request_variable():
    cells = _cells_of("code")
    cores = [s for _, s in cells if "public static class TspService" in s]
    assert len(cores) == 1
    assert 'string REQUEST = "";' in cores[0]


def test_no_code_cell_cites_the_retired_python_stack():
    for index, source in _cells_of("code"):
        lowered = source.lower()
        for symbol in RETIRED_SYMBOLS:
            assert symbol not in lowered, f"cellule {index} cite {symbol!r}"


def test_retired_python_service_files_are_gone():
    for name in RETIRED_FILES:
        assert not (SERIES_DIR / name).exists(), name


def test_requirements_install_kernel_gateway_not_the_retired_server():
    requirements = (SERIES_DIR / "requirements-mgs-tsp.txt").read_text(encoding="utf-8")
    lowered = requirements.lower()
    assert "jupyter-kernel-gateway" in lowered
    assert "pytest" in lowered
    for retired in ("fastapi", "uvicorn", "httpx", "opentelemetry"):
        assert retired not in lowered, retired


def test_series_readme_documents_the_gateway_service():
    readme = (SERIES_DIR / "README.md").read_text(encoding="utf-8")
    for retired in ("mgs_tsp_core.py", "mgs_tsp_service.py", "test_mgs_tsp_core.py", "uvicorn"):
        assert retired not in readme, retired
    assert "Kernel Gateway" in readme
    assert "mgs_tsp_gateway_driver.py" in readme
    assert "test_mgs_tsp_notebook_endpoint.py" in readme
    assert "requirements-mgs-tsp.txt" in readme


def test_capability_contract_cites_no_retired_module():
    path = REPO_ROOT / "docs" / "notebook-metadata" / "capability-contracts.json"
    contracts = path.read_text(encoding="utf-8")
    for retired in ("mgs_tsp_core", "mgs_tsp_service", "test_mgs_tsp_core", "FastAPI"):
        assert retired not in contracts, retired
    assert "mgs-tsp-optimize" in contracts
    assert "test_mgs_tsp_notebook_endpoint.py" in contracts


def test_driver_version_and_docstring_name_the_gateway():
    assert driver.DRIVER_VERSION == "0.2.0"
    assert "Kernel Gateway" in (driver.__doc__ or "")


# ---------------------------------------------------------------------------
# Transport reel : la passerelle sert le carnet (sautee sans noyau C# / DLL)
# ---------------------------------------------------------------------------

def _post(
    base: str,
    body: Any,
    content_type: str = "application/json",
    timeout: float = 300.0,
) -> dict[str, Any]:
    data = body if isinstance(body, bytes) else json.dumps(body).encode("utf-8")
    request = urllib.request.Request(
        base + driver.ROUTE, data=data, method="POST", headers={"Content-Type": content_type}
    )
    try:
        with urllib.request.urlopen(request, timeout=timeout) as response:
            status, headers, raw = response.status, response.headers, response.read()
    except urllib.error.HTTPError as exc:
        status, headers, raw = exc.code, exc.headers, exc.read()
    text = raw.decode("utf-8", errors="replace")
    try:
        document = json.loads(text)
    except ValueError:
        document = None
    return {
        "status": status,
        "content_type": headers.get("Content-Type"),
        "json": document,
        "text": text,
    }


def _get(base: str, path: str, timeout: float = 30.0) -> tuple[int, str]:
    request = urllib.request.Request(base + path, method="GET")
    try:
        with urllib.request.urlopen(request, timeout=timeout) as response:
            return response.status, response.read().decode("utf-8", errors="replace")
    except urllib.error.HTTPError as exc:
        return exc.code, exc.read().decode("utf-8", errors="replace")


def _ok(response: dict[str, Any]) -> dict[str, Any]:
    assert response["status"] == 200, response
    content_type = (response["content_type"] or "").split(";")[0].strip()
    assert content_type == "application/json", response["content_type"]
    document = response["json"]
    assert document["status"] == "ok", document
    return document["data"]


@pytest.fixture(scope="module")
def service():
    """Lance la passerelle sur un port libre une fois pour tout le module."""
    problems = driver.missing_prerequisites()
    if problems:
        pytest.skip("service TSP C# non servable sur ce siege : " + " ; ".join(problems) + " (#35056)")
    with driver.serve() as base:
        yield base


def test_transport_square_optimum_ga(service):
    data = _ok(_post(service, square_payload()))
    assert data["distance"] == pytest.approx(4.0, abs=1e-6)
    assert sorted(data["best_tour"]) == ["A", "B", "C", "D"]
    assert len(data["history"]) == 60


def test_transport_square_optimum_islands(service):
    payload = square_payload(
        algorithm="islands",
        params={"population": 40, "generations": 60, "seed": 7, "island_nb": 4, "migration_period": 5},
    )
    data = _ok(_post(service, payload))
    assert data["distance"] == pytest.approx(4.0, abs=1e-6)
    assert len(data["history"]) == 60


def test_transport_colinear_optimum(service):
    payload = {"cities": COLINEAR, "algorithm": "ga",
               "params": {"population": 30, "generations": 40, "seed": 1}}
    data = _ok(_post(service, payload))
    assert data["distance"] == pytest.approx(6.0, abs=1e-6)
    assert len(data["history"]) == 40


def test_transport_demo_ga_seed42_reaches_the_exact_optimum(service):
    data = _ok(_post(service, demo_payload()))
    assert data["best_tour"] == DEMO_SEED42_TOUR
    assert data["distance"] == pytest.approx(EXACT_OPTIMUM, abs=1e-6)
    assert len(data["history"]) == 80


def test_transport_demo_islands_seed42_reaches_the_same_optimum(service):
    data = _ok(_post(service, demo_payload(algorithm="islands")))
    assert data["best_tour"] == DEMO_SEED42_TOUR
    assert data["distance"] == pytest.approx(EXACT_OPTIMUM, abs=1e-6)
    assert len(data["history"]) == 80


@pytest.mark.parametrize("seed", [0, 1, 7, 11, 42, 99, 123, 2024, 2026, 31415])
def test_demo_reaches_the_exact_optimum_for_published_seeds(service, seed):
    for algorithm in ("ga", "islands"):
        data = _ok(_post(service, demo_payload(seed, algorithm)))
        assert sorted(data["best_tour"]) == sorted(DEMO_NAMES), (seed, algorithm)
        assert data["distance"] == pytest.approx(EXACT_OPTIMUM, abs=1e-6), (seed, algorithm)
        assert len(data["history"]) == 80, (seed, algorithm)


def test_same_seed_gives_the_same_document(service):
    first = _ok(_post(service, demo_payload()))
    second = _ok(_post(service, demo_payload()))
    assert first == second


def test_without_params_defaults_apply(service):
    data = _ok(_post(service, {"cities": SQUARE, "algorithm": "ga"}))
    assert len(data["history"]) == 500
    assert data["distance"] == pytest.approx(4.0, abs=1e-6)


def test_accented_names_stay_readable(service):
    names = ["Montréal", "l'Haÿ-les-Roses", "Saint-Étienne<>", "Zürich"]
    cities = [
        {"name": names[0], "x": 0, "y": 0},
        {"name": names[1], "x": 1, "y": 0},
        {"name": names[2], "x": 1, "y": 1},
        {"name": names[3], "x": 0, "y": 1},
    ]
    response = _post(service, {"cities": cities, "algorithm": "ga",
                               "params": {"population": 40, "generations": 60, "seed": 42}})
    data = _ok(response)
    for name in names:
        assert name in response["text"], name
    assert sorted(data["best_tour"]) == sorted(names)


def test_raw_json_text_body_is_accepted(service):
    response = _post(service, json.dumps(square_payload()).encode("utf-8"), content_type="text/plain")
    data = _ok(response)
    assert data["distance"] == pytest.approx(4.0, abs=1e-6)


_INFINITE_JSON = (
    '{"cities": [{"name": "A", "x": 1e400, "y": 0.0}, {"name": "B", "x": 1.0, "y": 0.0},'
    ' {"name": "C", "x": 1.0, "y": 1.0}, {"name": "D", "x": 0.0, "y": 1.0}], "algorithm": "ga"}'
).encode("utf-8")

INVALID_CASES: list[tuple[str, Any, str, str]] = [
    ("non-objet", [1, 2, 3], "application/json", "le corps de la requete doit etre un objet JSON"),
    ("json-illisible", b"{not json", "application/json", "corps JSON illisible"),
    ("json-illisible-ligne-2", b'{"cities": [\n{"name": "A"}', "application/json", "ligne 2"),
    ("sans-cities", {"algorithm": "ga"}, "application/json", "cities doit etre une liste de villes"),
    ("trois-villes", {"cities": SQUARE[:3], "algorithm": "ga"}, "application/json",
     "il faut au moins 4 villes (recu 3)"),
    ("algorithme-inconnu", square_payload(algorithm="simulated_annealing"), "application/json",
     "algorithme inconnu"),
    ("population-2", square_payload(params={"population": 2, "generations": 60, "seed": 42}),
     "application/json", "parametre population hors bornes [4, 1000] : 2"),
    ("generations-0", square_payload(params={"population": 40, "generations": 0, "seed": 42}),
     "application/json", "parametre generations hors bornes [1, 5000] : 0"),
    ("nom-duplique", {"cities": [SQUARE[0], SQUARE[0], SQUARE[2], SQUARE[3]], "algorithm": "ga"},
     "application/json", "nom de ville duplique"),
    # 1e400 en clair (text/plain) : le parseur C# lit le nombre comme infini et refuse la
    # coordonnee. Avec application/json, la passerelle Python re-serialise le corps en
    # `Infinity`, que le parseur C# refuse : 422 lisible, sur le motif JSON illisible.
    ("coordonnee-infinie", _INFINITE_JSON, "text/plain", "coordonnees finies requises"),
    ("coordonnee-infinie-json", _INFINITE_JSON, "application/json", "corps JSON illisible"),
    ("iles-unitaires", square_payload(algorithm="islands", params={
        "population": 4, "generations": 60, "seed": 42, "island_nb": 4, "migration_period": 5}),
     "application/json", "il faut au moins 2 individus par ile pour croiser"),
    ("iles-non-divisibles", square_payload(algorithm="islands", params={
        "population": 10, "generations": 60, "seed": 42, "island_nb": 3, "migration_period": 5}),
     "application/json", "doit etre divisible par island_nb"),
    ("periode-negative", square_payload(algorithm="islands", params={
        "population": 40, "generations": 60, "seed": 42, "island_nb": 4, "migration_period": -1}),
     "application/json", "parametre migration_period"),
    ("mode-non-servi", square_payload(algorithm="islands", params={
        "population": 40, "generations": 60, "seed": 42, "island_nb": 4, "migration_period": 5,
        "migration_mode": "Static"}),
     "application/json", "non servi"),
]


@pytest.mark.parametrize(
    ("label", "body", "content_type", "fragment"),
    INVALID_CASES,
    ids=[case[0] for case in INVALID_CASES],
)
def test_invalid_requests_are_readable_422(service, label, body, content_type, fragment):
    response = _post(service, body, content_type)
    assert response["status"] == 422, label
    content = (response["content_type"] or "").split(";")[0].strip()
    assert content == "application/json", (label, response["content_type"])
    document = response["json"]
    assert document["status"] == "invalid", label
    assert fragment in document["error"], (label, document["error"])


def test_get_is_not_allowed(service):
    status, _text = _get(service, driver.ROUTE)
    assert status == 405


def test_swagger_advertises_the_route(service):
    status, text = _get(service, "/_api/spec/swagger.json")
    assert status == 200
    spec = json.loads(text)
    assert "post" in spec["paths"][driver.ROUTE]


def _cli(service_base: str, payload: dict[str, Any]) -> subprocess.CompletedProcess[bytes]:
    env = dict(os.environ)
    env.pop("PYTHONIOENCODING", None)
    env.pop("PYTHONUTF8", None)
    env.pop(driver.URL_ENV, None)
    return subprocess.run(
        [sys.executable, str(DRIVER), "--url", service_base + driver.ROUTE],
        input=json.dumps(payload).encode("utf-8"),
        capture_output=True,
        env=env,
        timeout=120,
        check=False,
    )


def test_cli_driver_reaches_the_live_service(service):
    direct = _ok(_post(service, square_payload()))
    process = _cli(service, square_payload())
    assert process.returncode == 0
    document = json.loads(process.stdout.decode("utf-8"))
    assert document["data"] == direct


def test_cli_driver_reports_invalid_with_exit_2(service):
    process = _cli(service, square_payload(algorithm="simulated_annealing"))
    assert process.returncode == 2
    document = json.loads(process.stdout.decode("utf-8"))
    assert document["status"] == "invalid"
    assert "algorithme inconnu" in document["error"]
