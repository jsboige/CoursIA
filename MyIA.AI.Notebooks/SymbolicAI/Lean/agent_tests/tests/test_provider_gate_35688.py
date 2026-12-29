"""Contrat du gate provider : ``--provider`` = role reasoning seul, gate = presence seule (#35688).

Deux lacunes constatees sur ``origin/main`` et fixees ici :

1. la carte par role resolue par ``effective_agent_providers`` donne
   ``reasoning`` a ``--provider``, ``fast`` a ``--local-provider``, mais
   ``coordinator``/``tactic`` restent sur ``openrouter`` et
   ``search``/``critic`` suivent le pin P6 (``zai``). Le nom ``--provider``
   peut laisser croire a un defaut global : le contrat est "role reasoning
   seul", et ``format_routing_summary`` rend la carte resolue visible en une
   ligne deterministe pour un affichage avant lancement ;
2. ``validate_provider_credentials`` ne fait qu'un controle de PRESENCE : il
   n'envoie aucune requete, et une cle presente mais expiree ou invalide
   passe le gate puis echoue au premier appel. Le nom est historique ; le
   contrat est fige par ``GATE_CHECK == "presence"`` et par les tests
   ci-dessous (cle non vide acceptee, refus qui n'echo jamais la valeur).

Module hermétique : ``prover.provider_gate`` n'importe que ``urllib.parse``
et ``prover.p6_routing`` (stdlib), aucun client LLM.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import prover.provider_gate as provider_gate  # noqa: E402
from prover.provider_gate import (  # noqa: E402
    GATE_CHECK,
    effective_agent_providers,
    format_routing_summary,
    validate_provider_credentials,
)


class TestProviderFlagScope(unittest.TestCase):
    """``--provider`` ne remplit que le role reasoning."""

    def test_provider_fills_reasoning_only(self):
        eff = effective_agent_providers("local", "local")
        self.assertEqual(eff["reasoning"], "local")
        # les autres roles ne suivent pas --provider
        self.assertEqual(eff["fast"], "local")
        self.assertEqual(eff["coordinator"], "openrouter")
        self.assertEqual(eff["tactic"], "openrouter")
        self.assertEqual(eff["search"], "zai")
        self.assertEqual(eff["critic"], "zai")
        self.assertNotIn("diagnosis", eff)

    def test_changing_provider_leaves_other_roles_unchanged(self):
        baseline = effective_agent_providers("local", "local")
        other = effective_agent_providers("zai", "local")
        self.assertEqual(other["reasoning"], "zai")
        self.assertEqual(
            {k: v for k, v in other.items() if k != "reasoning"},
            {k: v for k, v in baseline.items() if k != "reasoning"},
        )

    def test_fast_role_comes_from_local_provider(self):
        eff = effective_agent_providers("openrouter", "claudish")
        self.assertEqual(eff["fast"], "claudish")

    def test_each_role_has_an_explicit_override(self):
        eff = effective_agent_providers(
            "local", "local",
            coordinator_provider="c",
            tactic_provider="t",
            search_provider="s",
            critic_provider="cr",
            diagnosis_provider="d",
            director_provider="dr",
            use_diagnosis_agent=True,
        )
        self.assertEqual(
            eff,
            {
                "reasoning": "local",
                "fast": "local",
                "coordinator": "c",
                "tactic": "t",
                "search": "s",
                "critic": "cr",
                "diagnosis": "d",
                "director": "dr",
            },
        )


class TestRoutingSummary(unittest.TestCase):
    """``format_routing_summary`` : une ligne deterministe par carte resolue."""

    def test_summary_lists_every_role_in_canonical_order(self):
        eff = effective_agent_providers("local", "local")
        self.assertEqual(
            format_routing_summary(eff),
            "reasoning=local fast=local coordinator=openrouter "
            "tactic=openrouter search=zai critic=zai",
        )

    def test_summary_lists_diagnosis_and_director_when_present(self):
        eff = effective_agent_providers(
            "local", "local",
            use_diagnosis_agent=True,
            director_provider="openrouter",
        )
        self.assertEqual(
            format_routing_summary(eff),
            "reasoning=local fast=local coordinator=openrouter "
            "tactic=openrouter search=zai critic=zai diagnosis=zai "
            "director=openrouter",
        )

    def test_summary_ignores_dict_insertion_order(self):
        eff = effective_agent_providers("local", "local")
        shuffled = dict(reversed(list(eff.items())))
        self.assertEqual(
            format_routing_summary(shuffled), format_routing_summary(eff)
        )

    def test_unknown_role_follows_alphabetically(self):
        self.assertEqual(
            format_routing_summary({"zeta": "z", "alpha": "a",
                                    "reasoning": "local"}),
            "reasoning=local alpha=a zeta=z",
        )

    def test_empty_map_renders_empty_string(self):
        self.assertEqual(format_routing_summary({}), "")


class TestGateIsPresenceOnly(unittest.TestCase):
    """``validate_provider_credentials`` : presence, jamais validite."""

    def test_semantic_constant_names_presence(self):
        self.assertEqual(GATE_CHECK, "presence")

    def test_non_empty_but_invalid_looking_key_passes(self):
        # cle presente mais manifestement expiree/fausse : le gate laisse
        # passer, l'echec arrivera au premier appel (contrat, pas un bug).
        providers = {
            "openrouter": {
                "base_url": "https://openrouter.ai/api/v1",
                "api_key": "cle-expiree-ou-fausse",
            }
        }
        self.assertEqual(
            validate_provider_credentials({"reasoning": "openrouter"},
                                          providers),
            [],
        )

    def test_whitespace_only_key_reads_as_absent(self):
        providers = {
            "openrouter": {
                "base_url": "https://openrouter.ai/api/v1",
                "api_key": "   ",
            }
        }
        problems = validate_provider_credentials(
            {"reasoning": "openrouter"}, providers
        )
        self.assertEqual(len(problems), 1)
        self.assertIn("OPENROUTER_API_KEY", problems[0])

    def test_refusal_never_echoes_a_key_value(self):
        secret = "sk-or-cle-qui-ne-doit-pas-fuiter"
        providers = {
            "openrouter": {
                "base_url": "https://openrouter.ai/api/v1",
                "api_key": secret,
            },
            "zai": {"base_url": "https://api.z.ai/v1", "api_key": ""},
        }
        problems = validate_provider_credentials(
            effective_agent_providers("openrouter", "local"), providers
        )
        self.assertTrue(problems)
        self.assertNotIn(secret, " ".join(problems))

    def test_module_carries_no_network_client(self):
        source = Path(provider_gate.__file__).read_text(encoding="utf-8")
        for token in ("urlopen", "requests", "httpx", "socket"):
            self.assertNotIn(token, source)


if __name__ == "__main__":
    unittest.main()
