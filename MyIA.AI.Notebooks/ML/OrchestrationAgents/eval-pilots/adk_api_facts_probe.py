"""Sonde des faits d'API de Google ADK et de l'organe du track (tranche 5 de #34061).

Rejoue, a la version INSTALLEE, les faits que le document de comparaison (§2.4)
affirme sur une version donnee de Google ADK. Aucun appel LLM, aucune ecriture :
la sonde mesure la **forme de l'API**, pas le comportement.

Chaque fait porte un numero `A<n>` qui renvoie a la ligne correspondante du
tableau « Faits d'API » du document. La sonde est **rejouable** :

    python adk_api_facts_probe.py

et son stdout est la trace commitee ; la version effective du moteur est
**calculee au runtime**, jamais figee dans la source.
"""

import inspect
import sys
from pathlib import Path

TRACK_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TRACK_ROOT))

import google.adk

from config.providers import ProviderConfig, ProviderType
from utils.adk_runtime import AdkRuntimeUnavailable, build_agent, run_agent_turn

print(f"adk={google.adk.__version__} python={sys.version.split()[0]}")

# --- A1 : l'organe du track expose-t-il la temperature ? ---
BUILD_AGENT_PARAMS = list(inspect.signature(build_agent).parameters)
BUILD_AGENT_HAS_TEMPERATURE = "temperature" in BUILD_AGENT_PARAMS

# --- A2 : `RunConfig.max_llm_calls` existe-t-il, et l'organe prend-il un run_config ? ---
try:
    from google.adk.agents.run_config import RunConfig

    RUN_CONFIG_HAS_MAX_LLM_CALLS = "max_llm_calls" in RunConfig.model_fields
except Exception as exc:
    RUN_CONFIG_HAS_MAX_LLM_CALLS = f"ERREUR {type(exc).__name__}: {str(exc)[:120]}"
RUN_AGENT_TURN_PARAMS = list(inspect.signature(run_agent_turn).parameters)
RUN_AGENT_TURN_HAS_RUN_CONFIG = "run_config" in RUN_AGENT_TURN_PARAMS

# --- A3 : les drapeaux de transfert vers le parent/peers existent-ils sur l'Agent ? ---
try:
    from google.adk.agents import Agent

    AGENT_FIELDS = list(Agent.model_fields)
    AGENT_HAS_PARENT_FLAGS = "disallow_transfer_to_parent" in AGENT_FIELDS and (
        "disallow_transfer_to_peers" in AGENT_FIELDS
    )
except Exception as exc:
    AGENT_FIELDS = [f"ERREUR {type(exc).__name__}: {str(exc)[:120]}"]
    AGENT_HAS_PARENT_FLAGS = False

# --- A4 : le champ public de generation de l'Agent existe-t-il (temperature par apres) ? ---
try:
    from google.adk.agents import Agent

    AGENT_HAS_GENERATE_CONTENT_CONFIG = "generate_content_config" in Agent.model_fields
except Exception as exc:
    AGENT_HAS_GENERATE_CONTENT_CONFIG = f"ERREUR {type(exc).__name__}: {str(exc)[:120]}"

# --- A5 : la classe `App` d'ADK porte-t-elle un `context_cache_config` ? ---
try:
    from google.adk.apps.app import App

    APP_FIELDS = list(App.model_fields)
    APP_HAS_CONTEXT_CACHE_CONFIG = "context_cache_config" in APP_FIELDS
except Exception as exc:
    APP_FIELDS = [f"ERREUR {type(exc).__name__}: {str(exc)[:120]}"]
    APP_HAS_CONTEXT_CACHE_CONFIG = False

# --- A6 : la config du provider est-elle construite explicitement ? ---
config = ProviderConfig(
    provider=ProviderType.OPENAI,
    model="gpt-4o-mini",
    api_key="probe-valeur-jetee",
    base_url="https://api.openai.com/v1",
    max_tokens=200,
)
print(f"A6 ProviderConfig champs: {sorted(config.model_dump().keys())}")

# --- A7 : l'organe est-il importable et son erreur typed est-elle accessible ? ---
print(f"A7 AdkRuntimeUnavailable accessible: {AdkRuntimeUnavailable is not None}")
print(f"A1 build_agent params: {BUILD_AGENT_PARAMS} | has temperature: {BUILD_AGENT_HAS_TEMPERATURE}")
print(
    f"A2 RunConfig.max_llm_calls: {RUN_CONFIG_HAS_MAX_LLM_CALLS} | "
    f"run_agent_turn params: {RUN_AGENT_TURN_PARAMS} | has run_config: {RUN_AGENT_TURN_HAS_RUN_CONFIG}"
)
print(f"A3 Agent has parent/peers flags: {AGENT_HAS_PARENT_FLAGS}")
print(f"A4 Agent has generate_content_config: {AGENT_HAS_GENERATE_CONTENT_CONFIG}")
print(f"A5 App fields: {APP_FIELDS}")
print(f"A5 App has context_cache_config: {APP_HAS_CONTEXT_CACHE_CONFIG}")

raise SystemExit(0)
