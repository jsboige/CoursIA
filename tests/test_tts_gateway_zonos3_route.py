"""Test de la route ZONOS3 de la passerelle TTS multi-modeles (#25835, tranche 4).

Ce test ne demarre aucun service et n'ouvre aucun socket : il verifie les
decisions de routage et d'en-tetes portees par
`docker-configurations/services/tts-multi/gateway/routing.py`.

Deux contraintes ont dicte sa forme, et deux tests les gardent :

- la jambe « Scripts Tests (CPU) » n'installe ni fastapi ni httpx. Le module
  `app.py` ne peut donc pas etre importe ici ; c'est `routing.py`, ecrit avec
  la seule bibliotheque standard, qui est charge, par son chemin (comme
  `tests/test_image_provenance.py` le fait pour son sujet). Le module est
  charge dans les tests, et non a l'import du fichier : un sujet absent
  ferait echouer un test, pas la collecte de toute la jambe ;
- le test vit dans le dossier racine `tests/`, deja cable dans `pytest.ini` et
  dans le bloc pytest du workflow. Aucun chemin de `docker-configurations/`
  n'y est cable : `grep -rn docker-configurations .github/workflows/*.yml` ne
  rend que `runners/**` et `notebook-runner/`.
"""

import ast
import importlib.util
from pathlib import Path
from types import ModuleType

REPO = Path(__file__).resolve().parents[1]
ROUTING = REPO / "docker-configurations/services/tts-multi/gateway/routing.py"


def _routing() -> ModuleType:
    """Charge le module de routage depuis son chemin."""
    spec = importlib.util.spec_from_file_location("tts_gateway_routing", ROUTING)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _imported_modules(path: Path) -> set[str]:
    """Noms des modules racine importes par un fichier source."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    names: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            names.update(alias.name.split(".")[0] for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module:
            names.add(node.module.split(".")[0])
    return names


def test_la_route_zonos3_va_au_service_zonos3_prefixe_retire() -> None:
    routing = _routing()
    assert routing.resolve_upstream("zonos3/v2/generate") == ("zonos3", "/v2/generate")
    assert routing.resolve_upstream("zonos3/v1/audio/speech") == (
        "zonos3",
        "/v1/audio/speech",
    )


def test_les_routes_existantes_sont_inchangees() -> None:
    routing = _routing()
    assert routing.resolve_upstream("v1/audio/speech") == ("kokoro", "/v1/audio/speech")
    assert routing.resolve_upstream("tada/v1/audio/speech") == ("tada", "/v1/audio/speech")
    assert routing.resolve_upstream("qwen/v1/audio/speech") == ("qwen", "/v1/audio/speech")


def test_un_prefixe_qui_n_est_pas_en_tete_ne_cree_pas_de_route() -> None:
    """`zonos3` au milieu du chemin ne doit rien changer : la defaut reste Kokoro."""
    routing = _routing()
    assert routing.resolve_upstream("v1/models/zonos3") == ("kokoro", "/v1/models/zonos3")


def test_la_cle_de_la_passerelle_n_est_pas_transmise_au_service() -> None:
    routing = _routing()
    headers = routing.zonos3_upstream_headers(
        {
            "host": "tts-gateway",
            "authorization": "Bearer cle-de-la-passerelle",
            "content-type": "application/json",
        },
        "",
    )
    lowers = {name.lower() for name in headers}
    assert "authorization" not in lowers
    assert "host" not in lowers
    assert headers["content-type"] == "application/json"


def test_le_jeton_du_service_est_presente_a_la_place() -> None:
    routing = _routing()
    headers = routing.zonos3_upstream_headers(
        {"authorization": "Bearer cle-de-la-passerelle"}, "jeton-du-service"
    )
    assert headers["authorization"] == "Bearer jeton-du-service"


def test_la_cle_du_client_est_retiree_quelle_que_soit_sa_casse() -> None:
    routing = _routing()
    headers = routing.zonos3_upstream_headers({"Authorization": "Bearer x"}, "")
    assert "authorization" not in {name.lower() for name in headers}


def test_la_graine_est_relayee_et_le_reste_non() -> None:
    routing = _routing()
    relayed = routing.relayed_response_headers(
        {"X-Seed": "42", "Content-Type": "audio/wav", "Server": "zonos3"}
    )
    assert relayed == {"x-seed": "42"}


def test_la_liste_des_en_tetes_relayes_est_fermee() -> None:
    routing = _routing()
    assert routing.RELAYED_RESPONSE_HEADERS == ("x-seed",)


def test_un_corps_json_est_decode() -> None:
    routing = _routing()
    assert routing.decode_json_body(b'{"status":"ok"}') == (True, {"status": "ok"})
    assert routing.decode_json_body(b"null") == (True, None)


def test_un_corps_non_json_est_signale_comme_tel() -> None:
    """Le `Access denied` du runtime ZONOS3 doit pouvoir etre relaye tel quel."""
    routing = _routing()
    assert routing.decode_json_body(b"Access denied") == (False, None)
    assert routing.decode_json_body(b"") == (False, None)


def test_le_module_ne_charge_pas_les_bibliotheques_absentes_du_runner() -> None:
    modules = _imported_modules(ROUTING)
    assert "fastapi" not in modules
    assert "httpx" not in modules


def test_ce_test_n_importe_que_de_la_bibliotheque_standard() -> None:
    modules = _imported_modules(Path(__file__))
    assert modules <= {"ast", "importlib", "pathlib", "types"}
