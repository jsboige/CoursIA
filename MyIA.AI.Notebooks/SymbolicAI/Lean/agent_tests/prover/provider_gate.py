"""Fail-fast provider credential gate, shared by both prover launchers (#18709).

Extracted from ``agent_tests/run_prover_bg.py`` (#1453 forensic, 2026-09-19)
so the inner launcher (``prover/run_prover_bg.py``) gates identically instead
of discovering a keyless P6-pinned agent 45 min into a run. Founder case
(#18709, po-2025, 2026-10-01, measured firsthand x2): ``--provider zai
--local-provider local`` crashed after build + GoalExtract because
SearchAgent/CriticAgent are P6-pinned to ``zai`` (``p6_routing``) with no
``ZAI_API_KEY`` on the lane, and the inner launcher exposed no
``--search-provider``/``--critic-provider``/``--diagnosis-provider`` override
and no credential gate — the crash surfaced only as ``Prover crashed``.

Design: pure functions + the providers mapping passed as a parameter, so the
gate stays importable and testable without the LLM stack (stdlib-only besides
``p6_routing``, mirroring the ``p4_final_verify.py`` pattern). Gate semantics
(keyless-by-design localhost, empty base_url refusal) are unchanged from the
#1453 gate — #18709 only widens their reach to the inner launcher.

Contract, pinned by ``tests/test_provider_gate_35688.py`` (#35688):

* the gate checks PRESENCE, never validity — no request is ever sent to a
  provider, so a key that is set but expired or revoked passes here and
  fails at the first call (``GATE_CHECK`` names that semantic);
* ``--provider`` is not a global default and routes no multi-mode agent: it
  fills the gate map's ``reasoning`` key only, and ``fast`` takes
  ``--local-provider``. Each agent dials its own role provider —
  coordinator/tactic default to ``openrouter``, search/critic/diagnosis
  follow the P6 pin (``zai``) — and only the per-role flags change that
  (``MultiAgentSorryProver.__init__``, ``p6_routing``; measured 29/12,
  #35688);
* ``format_routing_summary`` renders the resolved map as one deterministic
  ``role=provider`` line, so a launcher can print it before starting.
"""

from __future__ import annotations

from urllib.parse import urlparse

from prover.p6_routing import _expected_provider

# Provider name -> env var carrying its API key. Unknown providers fall back
# to ``<NAME>_API_KEY`` at validation time (same contract as the #1453 gate).
PROVIDER_ENV_KEYS = {
    "zai": "ZAI_API_KEY",
    "openrouter": "OPENROUTER_API_KEY",
    "mistral": "MISTRAL_API_KEY",
    "local": "LOCAL_LLM_API_KEY",
    "claudish": "CLAUDISH_PROXY_KEY",
}

# Providers served on localhost that still require a key. The localhost
# exemption below assumes an open local server (Ollama/vLLM); the claudish
# proxy listens on 127.0.0.1 and answers 401 without its key (canary of
# 2026-11-04), so it must not inherit the exemption.
KEYED_LOCALHOST_PROVIDERS = frozenset({"claudish"})


# Provider name -> env vars that may carry its base URL. The local endpoint is
# provisioned by the machine under two spellings (measured on po-2025,
# 2026-11-04: it exports ``LOCAL_LLM_API_BASE`` while this harness read
# ``LOCAL_LLM_BASE_URL``). The alias is tolerated on read by ``prover.config``;
# naming both here means an operator reading a refusal never has to guess
# which variable the gate wanted. A test pins this tuple to
# ``config.LOCAL_BASE_URL_ENV_NAMES`` so the two cannot drift apart.
PROVIDER_ENV_BASE_URLS = {
    "local": ("LOCAL_LLM_BASE_URL", "LOCAL_LLM_API_BASE"),
}

# Semantic of the gate (#35688): it answers "is a credential configured?",
# never "is that credential valid?". Named so callers and docs cite the same
# word instead of re-deriving it from the function name.
GATE_CHECK = "presence"

# Role order used by ``format_routing_summary``: the roles
# ``effective_agent_providers`` fills first, then any extra role
# alphabetically. Pinned so two launchers print the same line for the same map.
ROUTING_ROLE_ORDER = (
    "reasoning", "fast", "coordinator", "tactic", "search", "critic",
    "diagnosis", "director",
)


def format_routing_summary(routing: dict) -> str:
    """Render a resolved per-role map as one ``role=provider`` line (#35688).

    Roles listed in ``ROUTING_ROLE_ORDER`` come first in that order, any
    other role follows alphabetically, so the same map always renders the
    same line whatever its insertion order. Printing it before a launch
    shows what the gate will check role by role — ``reasoning`` and ``fast``
    included, which name the launcher's ``--provider`` and
    ``--local-provider`` arguments rather than a multi-mode agent's provider
    (#35688). An empty map renders ``""``.
    """
    known = [role for role in ROUTING_ROLE_ORDER if role in routing]
    extra = sorted(role for role in routing if role not in ROUTING_ROLE_ORDER)
    return " ".join(f"{role}={routing[role]}" for role in known + extra)


def effective_agent_providers(
    provider,
    local_provider,
    *,
    coordinator_provider=None,
    tactic_provider=None,
    search_provider=None,
    critic_provider=None,
    diagnosis_provider=None,
    director_provider=None,
    use_diagnosis_agent=False,
) -> dict:
    """Resolve the per-role provider map the credential gate checks.

    Scope of ``--provider`` (#35688, measured 29/12): ``provider`` fills
    the gate key ``reasoning`` and nothing else. In ``multi`` mode no agent
    dials it — ``MultiAgentSorryProver`` keeps it as a run name only
    (``otel_session``, trace name, config) — and ``fast`` names
    ``--local-provider``, likewise not dialled by an agent. What an agent
    dials is its role provider: coordinator/tactic default to
    ``openrouter``, search/critic follow the P6 pin (``zai``), and a
    per-role flag (``coordinator_provider``, ``tactic_provider``,
    ``search_provider``, ``critic_provider``, ``diagnosis_provider``,
    ``director_provider``) replaces the default as-is. ``reasoning`` is the
    single-agent model's key: ``AutonomousProver`` does
    ``create_client(self.provider, model_key="reasoning")``.

    Mirrors ``MultiAgentSorryProver.__init__`` (provers.py: openrouter
    defaults for coordinator/tactic; P6 pin for search/critic/diagnosis) so
    the gate can never drift from what the workflow actually dials.

    ``diagnosis`` enters the map when an override is supplied OR the caller
    will enable the DiagnosisAgent (``use_diagnosis_agent``) — the P6 pin
    then applies and its key must exist. Without either, the agent is never
    constructed and gating it would false-refuse the launch.
    """
    eff = {
        "reasoning": provider,
        "fast": local_provider,
        "coordinator": coordinator_provider or "openrouter",
        "tactic": tactic_provider or "openrouter",
        "search": search_provider or _expected_provider("SearchAgent")
        or "local",
        "critic": critic_provider or _expected_provider("CriticAgent")
        or "local",
    }
    _diagnosis = diagnosis_provider or (
        _expected_provider("DiagnosisAgent") if use_diagnosis_agent else None
    )
    if _diagnosis is not None:
        eff["diagnosis"] = _diagnosis
    if director_provider:
        eff["director"] = director_provider
    return eff


def validate_provider_credentials(eff: dict, providers: dict) -> list:
    """#1453 forensic (2026-09-19): fail-fast credential gate.

    Presence only (#35688): the check never contacts the provider, so a key
    that is configured but expired or invalid passes here and fails at the
    first call. The name is historical and kept for the existing callers —
    the contract is "credential configured", not "credential validated"
    (``GATE_CHECK``).

    Refuses to launch when a routed provider has no credentials, naming each
    offending role. Keyless by design: localhost endpoints (Ollama/vLLM). An
    empty base_url on provider ``local`` (neither ``LOCAL_LLM_BASE_URL`` nor
    ``LOCAL_LLM_API_BASE`` set) targets the OpenAI default endpoint with an
    empty key and is equally refused.

    ``providers`` is the ``PROVIDERS`` mapping from ``prover.config`` (name ->
    dict with ``base_url``/``api_key``), passed as a parameter so this module
    imports stdlib-only.
    """
    problems = []
    for role, name in eff.items():
        cfg = providers.get(name)
        if cfg is None:
            problems.append(f"{role}: unknown provider '{name}'")
            continue
        base = (cfg.get("base_url") or "").strip()
        key = (cfg.get("api_key") or "").strip()
        host = urlparse(base).hostname or ""
        if (host in ("localhost", "127.0.0.1", "::1")
                and name not in KEYED_LOCALHOST_PROVIDERS):
            continue
        env = PROVIDER_ENV_KEYS.get(name, f"{name.upper()}_API_KEY")
        if not base:
            bases = PROVIDER_ENV_BASE_URLS.get(name)
            if bases:
                problems.append(
                    f"{role} -> '{name}': base_url vide "
                    f"(aucune de {' ou '.join(bases)} n'est configurée)"
                )
            else:
                problems.append(
                    f"{role} -> '{name}': base_url vide ({env} / base non configurés)"
                )
        elif not key:
            problems.append(
                f"{role} -> '{name}': {env} absent/vide pour {base}"
            )
    return problems
