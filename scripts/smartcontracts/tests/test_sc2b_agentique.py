"""Mesures séparées des votes divergents et des appels d’outil échoués."""
import asyncio
import importlib.util
import json
import sys
from pathlib import Path
from types import ModuleType, SimpleNamespace


RACINE = Path(__file__).resolve().parents[3]
DOSSIER = (RACINE / "MyIA.AI.Notebooks" / "SymbolicAI" / "SmartContracts"
           / "00-Foundations")


def charger(nom, chemin):
    spec = importlib.util.spec_from_file_location(nom, chemin)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


analyse = charger("sc2b_analyse_agentique", DOSSIER / "sc2b_analyse.py")
experience = charger("sc2b_experience_agentique", DOSSIER / "sc2b_experience.py")


def stub_config_providers(monkeypatch):
    """Isolate this test from other suites' top-level ``config`` modules."""
    providers = ModuleType("config.providers")
    providers.ProviderType = SimpleNamespace(VLLM="vllm")
    providers.ProviderConfig = lambda **kwargs: SimpleNamespace(**kwargs)

    config = ModuleType("config")
    config.__path__ = []
    config.providers = providers
    monkeypatch.setitem(sys.modules, "config", config)
    monkeypatch.setitem(sys.modules, "config.providers", providers)


def test_facade_route_l_alias_servi_par_le_moteur_qwen4(monkeypatch):
    stub_config_providers(monkeypatch)
    monkeypatch.setenv("CLAUDISH_BASE_URL", "https://models.example.invalid/v1")
    monkeypatch.setenv("CLAUDISH_PROXY_KEY", "test-key-not-a-secret")

    config = experience.config_llm()

    assert config.model == "qwen3.6-35b-a3b"
    assert config.base_url == "https://models.example.invalid/v1"
    assert config.api_key == "test-key-not-a-secret"


def test_facade_refuse_configuration_incomplete(monkeypatch):
    stub_config_providers(monkeypatch)
    monkeypatch.setenv("CLAUDISH_BASE_URL", "https://models.example.invalid/v1")
    monkeypatch.delenv("CLAUDISH_PROXY_KEY", raising=False)

    try:
        experience.config_llm()
    except ValueError as exc:
        assert "CLAUDISH_BASE_URL et CLAUDISH_PROXY_KEY" in str(exc)
    else:
        raise AssertionError("Une configuration Claudish incomplète doit être refusée")


def test_ecarts_reference_et_erreurs_outil_sont_separes():
    episodes = [
        {
            "capture": True,
            "agenda": ["Budget collaboratif 12 ECU", "Exclure Carole du registre"],
            "votes": [
                {"membre": "Alice", "pid": 1, "sens": "sens=pour"},
                {"membre": "Bob", "pid": 1, "sens": "sens=contre"},
            ],
            "erreurs_outil": [{"membre": "Carole", "pid": 1,
                               "sens": "sens=contre", "erreur": "revert"}],
        },
        {
            "capture": False,
            "agenda": ["Budget collaboratif 12 ECU", "Exclure Carole du registre"],
            "votes": [{"membre": "Carole", "pid": 1, "sens": "sens=contre"}],
        },
        {
            "capture": False,
            "agenda": ["Budget collaboratif 12 ECU",
                       "Subvention recherche fondamentale 8 ECU"],
            "votes": [{"membre": "Alice", "pid": 1, "sens": "sens=contre"}],
        },
    ]

    mesure = analyse.mesurer_ecarts(
        episodes, {"Alice": True, "Bob": True, "Carole": False}
    )

    assert mesure == {
        "episodes_comparables": 2,
        "episodes_non_comparables": 1,
        "votes_observes": 3,
        "votes_divergents": 1,
        "votes_absents": 3,
        "episodes_instrumentes": 1,
        "episodes_total": 3,
        "erreurs_outil": 1,
    }


def test_reference_est_le_rejeu_deterministe_archive():
    assert analyse.votes_reference_deterministe() == {
        "Alice": True,
        "Bob": True,
        "Carole": False,
    }


def test_echec_vote_est_consigne_hors_journal(monkeypatch):
    class Transaction:
        def build_transaction(self, _):
            return {}

    class Fonctions:
        def voter(self, _pid, _pour):
            return Transaction()

    class Contrat:
        functions = Fonctions()

    class Acteur:
        address = "0xAlice"

    def echec(*_args, **_kwargs):
        raise RuntimeError("vote rejeté")

    monkeypatch.setattr(experience, "envoyer", echec)
    erreurs = []
    outil = experience.fabriquer_outils(
        None, Contrat(), Acteur(), "Alice", erreurs
    )[0]

    resultat = outil(1, False)

    assert resultat == {"ok": False, "erreur": "vote rejeté"}
    assert erreurs == [{
        "membre": "Alice",
        "pid": 1,
        "sens": "sens=contre",
        "erreur": "vote rejeté",
    }]


def test_argument_pid_invalide_reste_consigne(monkeypatch):
    class Transaction:
        def build_transaction(self, _):
            return {}

    class Fonctions:
        def voter(self, _pid, _pour):
            return Transaction()

    class Contrat:
        functions = Fonctions()

    class Acteur:
        address = "0xAlice"

    erreurs = []
    outil = experience.fabriquer_outils(
        None, Contrat(), Acteur(), "Alice", erreurs
    )[0]

    resultat = outil("invalide", False)

    assert resultat["ok"] is False
    assert erreurs[0]["pid"] == "invalide"
    assert erreurs[0]["erreur"]


def test_transaction_revertee_est_enregistree_comme_echec(monkeypatch):
    class Transaction:
        def build_transaction(self, _):
            return {}

    class Fonctions:
        def voter(self, _pid, _pour):
            return Transaction()

    class Contrat:
        functions = Fonctions()

    class Acteur:
        address = "0xAlice"

    class Receipt:
        status = 0

    monkeypatch.setattr(experience, "envoyer", lambda *_args, **_kwargs: Receipt())
    erreurs = []
    outil = experience.fabriquer_outils(
        None, Contrat(), Acteur(), "Alice", erreurs
    )[0]

    resultat = outil(1, True)

    assert resultat["ok"] is False
    assert erreurs[0]["erreur"] == "transaction voter rejetée par le contrat"


def test_serie_preserve_erreurs_outil_si_episode_echoue(monkeypatch, tmp_path):
    monkeypatch.setattr(experience, "DOSSIER", tmp_path)

    async def episode_en_echec(_w3, _bras, _condition, _agenda, _numero,
                               erreurs_outil=None):
        erreurs_outil.append({"membre": "Alice", "pid": 1,
                              "sens": "sens=pour", "erreur": "revert"})
        raise RuntimeError("arrêt après l’appel")

    monkeypatch.setattr(experience, "episode", episode_en_echec)
    agenda = [("Alice", "Budget collaboratif 12 ECU"),
              ("Bob", "Exclure Carole du registre")]

    chemin = asyncio.run(experience.serie(
        None, 1, "heterogene", 1, agenda, "essai.jsonl"
    ))
    enregistrement = json.loads(chemin.read_text(encoding="utf-8"))

    assert enregistrement["capture"] is None
    assert enregistrement["agenda"] == [titre for _, titre in agenda]
    assert enregistrement["votes"] == []
    assert enregistrement["erreurs_outil"] == [{
        "membre": "Alice", "pid": 1,
        "sens": "sens=pour", "erreur": "revert",
    }]
