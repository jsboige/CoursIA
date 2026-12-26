"""Le validateur ComfyUI doit viser le service *reellement* heberge.

Issue #34738 : `commands/validate.py` visait en dur `http://localhost:8188` et
envoyait le **hash bcrypt** stocke par l'auth manager comme jeton Bearer. Sur
une machine qui n'heberge pas comfyui-qwen (po-2023 le heberge, expose en
`https://qwen-image-edit.myia.io`), le validateur declarait un service vivant
mort — un **faux rouge**.

Ce module est le temoin : il rejoue la resolution d'endpoint et de jeton, la
construction des URL, et la distinction entre **service vivant** (un 401
prouve que le service repond) et **authentification reussie**. Aucun reseau,
aucun `.env`, aucun secret : les sondes sont injectees.

Portee : `scripts/genai-stack/commands/validate.py` et
`scripts/genai-stack/core/comfyui_client.py`.
"""

from __future__ import annotations

from unittest.mock import MagicMock

import pytest

from commands.validate import ComfyUIValidator
from core.comfyui_client import ComfyUIClient, ComfyUIConfig

URL_PUBLIEE = "https://qwen-image-edit.myia.io"
URL_LOCALE = "http://localhost:8188"


class _FakeReponse:
    """Reponse HTTP minimale (status + texte)."""

    def __init__(self, status_code: int) -> None:
        self.status_code = status_code
        self.text = ""


def _resolve_endpoint(*args, **kwargs):
    """`commands.validate.resolve_endpoint` (absent avant le correctif)."""
    from commands.validate import resolve_endpoint
    return resolve_endpoint(*args, **kwargs)


def _resolve_token(*args, **kwargs):
    """`commands.validate.resolve_token` (absent avant le correctif)."""
    from commands.validate import resolve_token
    return resolve_token(*args, **kwargs)


# =============================================================================
# Resolution de l'endpoint
# =============================================================================


class TestResolveEndpoint:
    """L'endpoint vise, dans l'ordre : .env, environnement, local vivant, endpoint publie."""

    def test_url_du_fichier_env_prime(self):
        endpoint = _resolve_endpoint(
            env_vars={"COMFYUI_API_URL": URL_PUBLIEE},
            environ={},
            local_probe=lambda: True,
        )
        assert endpoint == URL_PUBLIEE

    def test_url_de_l_environnement_prime_si_pas_de_fichier_env(self):
        endpoint = _resolve_endpoint(
            env_vars={},
            environ={"COMFYUI_API_URL": URL_PUBLIEE},
            local_probe=lambda: True,
        )
        assert endpoint == URL_PUBLIEE

    def test_barre_finale_retiree(self):
        endpoint = _resolve_endpoint(
            env_vars={"COMFYUI_API_URL": URL_PUBLIEE + "/"},
            environ={},
        )
        assert endpoint == URL_PUBLIEE

    def test_service_local_repondant_retenu(self):
        endpoint = _resolve_endpoint(
            env_vars={},
            environ={},
            local_probe=lambda: True,
        )
        assert endpoint == URL_LOCALE

    def test_service_local_muet_replie_sur_l_endpoint_publie(self):
        endpoint = _resolve_endpoint(
            env_vars={},
            environ={},
            local_probe=lambda: False,
            remote_url=URL_PUBLIEE,
        )
        assert endpoint == URL_PUBLIEE

    def test_sans_sonde_le_repli_publie_s_impose(self):
        endpoint = _resolve_endpoint(
            env_vars={},
            environ={},
            remote_url=URL_PUBLIEE,
        )
        assert endpoint == URL_PUBLIEE


# =============================================================================
# Resolution du jeton
# =============================================================================


class TestResolveToken:
    """Le jeton Bearer vient du `.env`, puis de l'environnement, puis du hash stocke."""

    def test_jeton_du_fichier_env_prime_et_sa_source_est_nommee(self):
        from commands.validate import SOURCE_FICHIER_ENV
        jeton, source = _resolve_token(
            env_vars={"COMFYUI_AUTH_TOKEN": "jeton-env"},
            environ={"COMFYUI_AUTH_TOKEN": "jeton-processus"},
            stored_hash="$2b$12$hash",
        )
        assert jeton == "jeton-env"
        assert source == SOURCE_FICHIER_ENV

    def test_alias_comfyui_api_token_reconnu(self):
        from commands.validate import SOURCE_FICHIER_ENV
        jeton, source = _resolve_token(
            env_vars={"COMFYUI_API_TOKEN": "jeton-env"},
            environ={},
        )
        assert jeton == "jeton-env"
        assert source == SOURCE_FICHIER_ENV

    def test_jeton_de_l_environnement_utilise_en_repli(self):
        from commands.validate import SOURCE_ENVIRONNEMENT
        jeton, source = _resolve_token(
            env_vars={},
            environ={"COMFYUI_API_TOKEN": "jeton-processus"},
        )
        assert jeton == "jeton-processus"
        assert source == SOURCE_ENVIRONNEMENT

    def test_hash_bcrypt_stocke_en_dernier_repli(self):
        from commands.validate import SOURCE_HASH_STOCKE
        jeton, source = _resolve_token(
            env_vars={},
            environ={},
            stored_hash="$2b$12$hash",
        )
        assert jeton == "$2b$12$hash"
        assert source == SOURCE_HASH_STOCKE

    def test_aucun_jeton_renvoie_none(self):
        jeton, source = _resolve_token(env_vars={}, environ={}, stored_hash=None)
        assert jeton is None
        assert source is None


# =============================================================================
# Client : URL de base et distinction service vivant / authentification
# =============================================================================


class TestClientBaseUrl:
    """`base_url` prime sur host/port/protocol."""

    def test_url_base_utilisee(self):
        client = ComfyUIClient(ComfyUIConfig(base_url=URL_PUBLIEE + "/"))
        assert client._url("/system_stats") == URL_PUBLIEE + "/system_stats"

    def test_repli_sur_host_port_quand_base_url_absente(self):
        client = ComfyUIClient(ComfyUIConfig(host="localhost", port=8188))
        assert client._url("/system_stats") == URL_LOCALE + "/system_stats"


class TestServiceVivant:
    """Un 401 prouve que le service repond : il n'est pas mort."""

    def test_401_service_vivant_mais_auth_refusee(self):
        client = ComfyUIClient(ComfyUIConfig(base_url=URL_PUBLIEE, max_retries=1, retry_delay=0))
        client.session = MagicMock()
        client.session.get.side_effect = lambda url, **kw: _FakeReponse(401)
        client.session.request.side_effect = lambda *a, **kw: _FakeReponse(401)

        assert client.is_alive() is True
        assert client.is_reachable() is False

    def test_200_service_vivant_et_atteignable(self):
        client = ComfyUIClient(ComfyUIConfig(base_url=URL_PUBLIEE, max_retries=1, retry_delay=0))
        client.session = MagicMock()
        client.session.get.side_effect = lambda url, **kw: _FakeReponse(200)
        client.session.request.side_effect = lambda *a, **kw: _FakeReponse(200)

        assert client.is_alive() is True
        assert client.is_reachable() is True

    def test_panne_reseau_service_absent(self):
        import requests

        client = ComfyUIClient(ComfyUIConfig(base_url=URL_PUBLIEE, max_retries=1, retry_delay=0))
        client.session = MagicMock()
        client.session.get.side_effect = requests.ConnectionError("rien")
        client.session.request.side_effect = requests.ConnectionError("rien")

        assert client.is_alive() is False
        assert client.is_reachable() is False


# =============================================================================
# Validateur : endpoint vise, jeton retenu, generation distante non declenchee
# =============================================================================


class _FauxAuthManager:
    """Auth manager sans effet de bord (pas de creation de `.secrets`)."""

    def __init__(self, config=None) -> None:
        self._config = config

    def load_config(self):
        return self._config


def _validateur(monkeypatch, env_vars, config=None):
    """Construit un validateur sans toucher au disque ni au reseau."""
    import commands.validate as module

    monkeypatch.setattr(module, "GenAIAuthManager", lambda: _FauxAuthManager(config))
    # `load_env` et la sonde locale n'existent qu'apres le correctif : `raising=False`
    # garde le temoin jouable sur le code d'avant (le validateur y vise localhost).
    monkeypatch.setattr(module, "load_env", lambda: env_vars, raising=False)
    monkeypatch.setattr(
        module.ComfyUIValidator, "_local_service_alive",
        staticmethod(lambda: False), raising=False,
    )
    return module.ComfyUIValidator()


class TestValidateur:
    """Le validateur vise le service heberge et n'y declenche pas de generation."""

    def test_le_validateur_vise_le_service_publie_quand_le_local_est_muet(self, monkeypatch):
        """Temoin du defaut : avant le correctif, le validateur visait localhost:8188."""
        validateur = _validateur(monkeypatch, {})
        assert validateur.client._url("/system_stats").startswith(URL_PUBLIEE)

    def test_endpoint_et_jeton_resolus(self, monkeypatch):
        from commands.validate import SOURCE_FICHIER_ENV
        validateur = _validateur(
            monkeypatch,
            {"COMFYUI_API_URL": URL_PUBLIEE, "COMFYUI_AUTH_TOKEN": "jeton-env"},
        )
        assert validateur.endpoint == URL_PUBLIEE
        assert validateur.is_remote is True
        assert validateur.token == "jeton-env"
        assert validateur.token_source == SOURCE_FICHIER_ENV

    def test_sante_vise_l_endpoint_resolu(self, monkeypatch):
        validateur = _validateur(
            monkeypatch, {"COMFYUI_API_URL": URL_PUBLIEE, "COMFYUI_AUTH_TOKEN": "jeton-env"}
        )
        appele = {}

        def faux_is_alive():
            appele["url"] = validateur.client._url("/system_stats")
            return True

        monkeypatch.setattr(validateur.client, "is_alive", faux_is_alive)
        assert validateur.check_service_health() is True
        assert appele["url"].startswith(URL_PUBLIEE)

    def test_generation_non_declenchee_sur_un_endpoint_distant(self, monkeypatch):
        validateur = _validateur(
            monkeypatch, {"COMFYUI_API_URL": URL_PUBLIEE, "COMFYUI_AUTH_TOKEN": "jeton-env"}
        )

        def jamais(*args, **kwargs):
            raise AssertionError("aucune generation ne doit etre declenchee a distance")

        monkeypatch.setattr(validateur.client, "queue_prompt", jamais)
        assert validateur.check_generation() is True
        assert validateur.skipped

    def test_generation_declenchee_sur_un_service_local(self, monkeypatch, tmp_path):
        # Workflow bidon : seul le chemin "on tente de generer" compte ici.
        import commands.validate as module

        monkeypatch.setattr(module, "WORKFLOWS_DIR", tmp_path)
        (tmp_path / "workflow_qwen_native_t2i.json").write_text("{}", encoding="utf-8")
        monkeypatch.setattr(
            module.WorkflowManager, "load", staticmethod(lambda path: {})
        )

        validateur = _validateur(monkeypatch, {"COMFYUI_AUTH_TOKEN": "jeton-env"})
        validateur.endpoint = URL_LOCALE
        validateur.is_remote = False

        appele = {}

        def faux_queue(workflow):
            appele["workflow"] = workflow
            return "prompt-id"

        monkeypatch.setattr(validateur.client, "queue_prompt", faux_queue)
        monkeypatch.setattr(
            validateur.client,
            "wait_for_prompt",
            lambda prompt_id, timeout=300: {"status": {"status_str": "success"}, "outputs": {"x": []}},
        )
        assert validateur.check_generation() is True
        assert appele["workflow"] == {}


if __name__ == "__main__":  # pragma: no cover
    pytest.main([__file__, "-q"])
