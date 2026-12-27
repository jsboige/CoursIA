"""Garde : le dernier appel sans outils se termine par une demande de reponse.

Apres son dernier tour d'outils autorise, Semantic Kernel refait un appel sans
outils. Envoye tel quel, l'historique finit sur un resultat d'outil et
swift-1.5-27b derriere la facade Claudish rend souvent une reponse vide. Le
service Claudish du carnet Lean-09 ajoute alors un message de cloture a une
copie de l'historique.

Deux etages : ``close_tool_round`` se teste sans Semantic Kernel (le job de
tests ne l'installe pas) ; le cablage dans la boucle de Semantic Kernel se
teste en sous-processus, avec un client dont aucune requete ne part, et il est
saute quand la bibliotheque est absente.
"""

import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

LEAN_DIR = Path(__file__).resolve().parent.parent  # MyIA.AI.Notebooks/SymbolicAI/Lean
sys.path.insert(0, str(LEAN_DIR))

from lean09_sk.agents import TOOL_ROUND_CLOSED, close_tool_round  # noqa: E402


class Historique:
    def __init__(self, messages=None):
        self.messages = list(messages or [])

    def add_user_message(self, texte):
        self.messages.append(SimpleNamespace(role="user", content=texte))


def _message(role):
    return SimpleNamespace(role=role, content=role)


def test_dernier_appel_sans_outils_recoit_la_cloture():
    historique = Historique([_message("user"), _message("assistant"), _message("tool")])
    envoye = close_tool_round(historique, SimpleNamespace(tools=None))
    assert [m.role for m in envoye.messages] == ["user", "assistant", "tool", "user"]
    assert envoye.messages[-1].content == TOOL_ROUND_CLOSED
    assert [m.role for m in historique.messages] == ["user", "assistant", "tool"]


@pytest.mark.parametrize(
    "roles, tools",
    [
        (["user", "assistant", "tool"], [{"type": "function"}]),  # tour d'outils en cours
        (["system", "user"], None),  # pas de resultat d'outil en attente
        ([], None),
    ],
)
def test_les_autres_requetes_partent_inchangees(roles, tools):
    historique = Historique([_message(role) for role in roles])
    assert close_tool_round(historique, SimpleNamespace(tools=tools)) is historique


# Boucle reelle de Semantic Kernel : le modele simule appelle un outil tant que
# la requete en propose, puis repond. On releve la derniere requete envoyee.
_SONDE = """
import asyncio, os, sys
try:
    from openai.types.chat import ChatCompletion
    from semantic_kernel import Kernel
    from semantic_kernel.connectors.ai import FunctionChoiceBehavior
    from semantic_kernel.connectors.ai.open_ai import OpenAIChatCompletion
    from semantic_kernel.contents.chat_history import ChatHistory
    from semantic_kernel.functions import kernel_function
except ImportError:
    print("SKIP")
    sys.exit(0)

sys.path.insert(0, sys.argv[1])
os.environ["CLAUDISH_PROXY_KEY"] = "cle-de-test"
os.environ["CLAUDISH_BASE_URL"] = "http://127.0.0.1:9/v1"
from lean09_sk.agents import TOOL_ROUND_CLOSED, _create_llm_service


class Outils:
    @kernel_function(description="Etat de la preuve")
    def etat(self) -> str:
        return "rien"


def reponse(message):
    return ChatCompletion.model_validate({
        "id": "x", "object": "chat.completion", "created": 0, "model": "m",
        "choices": [{"index": 0, "finish_reason": "stop", "message": message}],
    })


def derniere_requete(service):
    requetes = []

    async def create(**kwargs):
        requetes.append(kwargs)
        if kwargs.get("tools"):
            return reponse({"role": "assistant", "content": None, "tool_calls": [{
                "id": f"c{len(requetes)}", "type": "function",
                "function": {"name": "outils-etat", "arguments": "{}"}}]})
        return reponse({"role": "assistant", "content": "fini"})

    service.client.chat.completions.create = create
    kernel = Kernel()
    kernel.add_service(service)
    kernel.add_plugin(Outils(), plugin_name="outils")
    settings = kernel.get_prompt_execution_settings_from_service_id(service.service_id)
    settings.function_choice_behavior = FunctionChoiceBehavior.Auto()
    historique = ChatHistory()
    historique.add_user_message("prouve")
    asyncio.run(service.get_chat_message_contents(historique, settings, kernel=kernel))
    assert not requetes[-1].get("tools"), "le dernier appel devait partir sans outils"
    assert all(TOOL_ROUND_CLOSED not in str(m.content) for m in historique.messages)
    return requetes[-1]["messages"]


corrige = derniere_requete(_create_llm_service("claudish")[0])
assert corrige[-1]["role"] == "user" and TOOL_ROUND_CLOSED in str(corrige[-1]["content"])
# Controle negatif : sans le service du carnet, la requete finit sur l'outil.
nu = derniere_requete(OpenAIChatCompletion(service_id="nu", ai_model_id="m", api_key="cle-de-test"))
assert nu[-1]["role"] == "tool"
print("OK")
"""


def test_la_boucle_semantic_kernel_passe_par_la_cloture():
    proc = subprocess.run(
        [sys.executable, "-c", _SONDE, str(LEAN_DIR)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=120,
        cwd=str(LEAN_DIR),
    )
    assert proc.returncode == 0, proc.stderr
    sortie = proc.stdout.strip().splitlines()
    if sortie[-1] == "SKIP":
        pytest.skip("semantic_kernel absent")
    assert sortie[-1] == "OK", proc.stdout
