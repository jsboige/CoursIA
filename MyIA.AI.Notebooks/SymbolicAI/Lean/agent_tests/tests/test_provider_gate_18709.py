"""Gate fail-fast partage + lanceur inner — #18709.

Cas fondateur (po-2025, 2026-10-01, mesure firsthand x2) : le lanceur inner
``prover/run_prover_bg.py`` n'exposait ni les overrides
``--search/--critic/--diagnosis-provider`` ni le gate de cles #1453 — sur une
lane sans ``ZAI_API_KEY``, le pin P6 (Search/Critic -> zai) crashait
'Missing credentials' ~45 min apres le depart (build + GoalExtract deja
faits), sans aucun signal au lancement.

Ces tests prouvent : (1) la resolution partagee reflete le pin P6 et les
overrides, (2) la semantique diagnosis (gate seulement si active/override),
(3) le lanceur inner refuse AVANT le tree lock en nommant la cle manquante,
(4) les flags atteignent bien le constructeur MultiAgentSorryProver.
"""

import sys
import tempfile
import types
import unittest
from pathlib import Path
from unittest import mock

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))


_STUB_KEYS = ("agent_framework", "agent_framework_openai")


def _stub_llm_stack_if_absent() -> tuple:
    """Stub la stack LLM absente des runners CI nus (finding Hermes PR #18722).

    ``prover/__init__`` tire ``provers``/``workflow``/``config`` qui importent
    ``agent_framework`` / ``agent_framework_openai`` au top-level : sur un
    runner CPU sans la stack, ces imports cassent la COLLECTE pytest avant
    meme que les fixtures ne jouent. Ces tests ne declenchent jamais d'appel
    LLM (constructeur mocke via mock.patch.object), des placeholders
    suffisent. Si la vraie stack est presente (machine de dev), elle est
    utilisee telle quelle -- le stub ne s'active que sur ImportError.

    Retourne ``(saved, pre_existing, pre_attrs)``. ``saved`` porte les
    entrees ``sys.modules`` precedentes des deux paquets stubbe.
    ``pre_existing`` porte l'ensemble des modules ``prover*`` deja charges
    AVANT le stub, ou ``None`` quand rien n'a ete stubbe -- et ce ``None``
    n'est pas cosmetique : avec ``set()`` la purge prendrait *tous* les
    ``prover.*`` de la session pour des modules neufs et les retirerait sur
    une machine de dev ou la vraie stack est presente. ``pre_attrs`` est
    l'empreinte de ``vars(prover)`` prise avant la fenetre (``None`` quand
    rien n'a ete stubbe) : retirer les modules de ``sys.modules`` ne
    debinde pas les attributs du paquet (#35186), et ``from prover import
    <sous-module>`` lirait l'attribut perime sans erreur d'import.

    Les trois sont necessaires parce que trois fuites distinctes se
    succedent (#21331, mesurees sur ``python:3.11-slim``) :

    1. les placeholders eux-memes. Laisses en place, ils font echouer les
       autres suites du dossier en ``RuntimeError`` la ou le conftest les
       skipperait proprement ;
    2. les sous-modules ``prover.*`` **importes pendant la fenetre de stub**.
       Les retirer de ``sys.modules`` ne suffit pas : ``prover.provers``
       reste en cache, et les classes qu'il porte ont ete *definies* sur les
       bases ``_Placeholder`` (MRO mesure : ``[MultiAgentSorryProver,
       object]``). La resolution paresseuse de ``prover.__getattr__`` rend
       donc ensuite ces classes de stub, que l'appelant instancie en
       ``RuntimeError``. Les purger rend l'import suivant honnete : sans la
       stack, il leve ``ModuleNotFoundError`` et le conftest le skipper.
    """
    try:
        import agent_framework  # noqa: F401
        return {}, None, None  # vraie stack disponible : rien a stubber
    except ImportError:
        pass

    # Empreinte des attributs du paquet avant la fenetre. ``import prover``
    # seul ne tire que trace/state (stdlib, cf. prover/__init__.py) : il est
    # sur sans la stack. Jamais ``getattr`` ni ``dir`` ici : ils declenchent
    # le ``__getattr__`` paresseux (PEP 562) et masqueraient l'etat initial.
    import prover as _prover_pkg
    pre_attrs = set(vars(_prover_pkg))

    class _Placeholder:
        def __init__(self, *args, **kwargs):
            raise RuntimeError(
                "stub agent_framework : suite jouee sans stack LLM"
            )

        @classmethod
        def __class_getitem__(cls, item):  # annotations generiques
            return cls                      # (WorkflowContext[ProofMessage])

    def _handler(*args, **kwargs):
        # Decorateur : usage nu ``@handler`` (workflow.py) -- pass-through.
        if len(args) == 1 and not kwargs and callable(args[0]):
            return args[0]
        return lambda f: f

    af = types.ModuleType("agent_framework")
    for name in (
        "Agent",
        "ChatOptions",
        "Executor",
        "WorkflowBuilder",
        "WorkflowContext",
        "Case",
        "Default",
        "ToolResultCompactionStrategy",
    ):
        setattr(af, name, _Placeholder)
    af.handler = _handler
    afo = types.ModuleType("agent_framework_openai")
    afo.OpenAIChatCompletionClient = _Placeholder
    saved = {key: sys.modules.get(key) for key in _STUB_KEYS}
    pre_existing = {name for name in sys.modules
                    if name == "prover" or name.startswith("prover.")}
    sys.modules["agent_framework"] = af
    sys.modules["agent_framework_openai"] = afo
    return saved, pre_existing, pre_attrs


def _restore_stack_modules(saved: dict, pre_existing: set,
                           pre_attrs: set | None = None) -> None:
    """Retire les placeholders installes par ``_stub_llm_stack_if_absent``.

    Purge aussi les sous-modules ``prover.*`` apparus depuis ``pre_existing``
    : ce sont eux qui gardent les classes definies sur les bases de stub
    (cf. point 2 de la docstring du helper). Retire enfin, du paquet
    ``prover``, les attributs lies pendant la fenetre et absents de
    ``pre_attrs`` : la purge de ``sys.modules`` ne les debinde pas, et
    ``from prover import <sous-module>`` lirait alors le module perime
    charge sur les stubs (#35186). ``vars(prover)`` seulement : jamais
    ``getattr`` ni ``dir``, qui declenchent le ``__getattr__`` paresseux.
    """
    for key, previous in saved.items():
        if previous is None:
            sys.modules.pop(key, None)
        else:
            sys.modules[key] = previous
    if pre_existing is None:  # rien n'a ete stubbe : aucune purge a faire
        return
    for name in [n for n in sys.modules
                 if (n == "prover" or n.startswith("prover."))
                 and n not in pre_existing]:
        del sys.modules[name]
    if pre_attrs is not None and "prover" in sys.modules:
        pkg = sys.modules["prover"]
        for attr in [a for a in vars(pkg) if a not in pre_attrs]:
            del vars(pkg)[attr]


_SAVED_STACK, _PRE_EXISTING_PROVER, _PRE_ATTRS = \
    _stub_llm_stack_if_absent()

from prover import run_prover_bg as inner  # noqa: E402
from prover.provider_gate import (  # noqa: E402
    effective_agent_providers,
    validate_provider_credentials,
)

_restore_stack_modules(_SAVED_STACK, _PRE_EXISTING_PROVER, _PRE_ATTRS)


@pytest.fixture(autouse=True, scope="module")
def _llm_stack_stub_scope():
    """Stub pour les tests de CE module, puis retrait (#21331).

    Les placeholders ne doivent exister que pendant la collecte de ce fichier
    et pendant ses propres tests : laisses en place, ils font echouer les
    autres suites du dossier (``test_prover_guards.py``) en ``RuntimeError``
    la ou le conftest les skipperait proprement. Le retrait purge aussi les
    ``prover.*`` charges pendant la fenetre, sinon les classes de stub y
    restent en cache pour toute la suite de la session pytest.
    """
    saved, pre_existing, pre_attrs = _stub_llm_stack_if_absent()
    yield
    _restore_stack_modules(saved, pre_existing, pre_attrs)

# Fixture providers : zai distant sans cle (le cas fondateur), local
# keyless-by-design sur localhost, openrouter distant avec cle.
KEYLESS = {
    "zai": {"base_url": "https://api.z.ai/v1", "api_key": ""},
    "local": {"base_url": "http://localhost:5002/v1", "api_key": ""},
    "openrouter": {"base_url": "https://openrouter.ai/api/v1",
                   "api_key": "sk-or-ok"},
}


class TestEffectiveAgentProvidersShared(unittest.TestCase):
    def test_defaults_mirror_p6(self):
        eff = effective_agent_providers("zai", "local")
        self.assertEqual(eff["search"], "zai")
        self.assertEqual(eff["critic"], "zai")
        self.assertEqual(eff["coordinator"], "openrouter")
        self.assertEqual(eff["tactic"], "openrouter")
        self.assertNotIn("diagnosis", eff)  # agent desactive -> pas de gate

    def test_diagnosis_gated_on_activation_or_override(self):
        eff = effective_agent_providers("zai", "local",
                                        use_diagnosis_agent=True)
        self.assertEqual(eff["diagnosis"], "zai")  # pin P6
        eff = effective_agent_providers("zai", "local",
                                        diagnosis_provider="openrouter")
        self.assertEqual(eff["diagnosis"], "openrouter")

    def test_overrides_win_over_p6(self):
        eff = effective_agent_providers(
            "zai", "local",
            search_provider="openrouter", critic_provider="openrouter")
        self.assertEqual(eff["search"], "openrouter")
        self.assertEqual(eff["critic"], "openrouter")


class TestValidateProviderCredentialsShared(unittest.TestCase):
    def test_keyless_p6_pin_named_before_launch(self):
        eff = effective_agent_providers("zai", "local")
        problems = validate_provider_credentials(eff, KEYLESS)
        joined = " ; ".join(problems)
        self.assertIn("ZAI_API_KEY", joined)
        self.assertIn("search", joined)
        self.assertIn("critic", joined)

    def test_override_removes_the_problem(self):
        # reasoning/fast ont leurs cles ; seuls les pins P6 (search/critic
        # -> zai) posent probleme, et les overrides les corrigent.
        eff = effective_agent_providers(
            "openrouter", "local",
            search_provider="openrouter", critic_provider="openrouter")
        self.assertEqual(validate_provider_credentials(eff, KEYLESS), [])

    def test_localhost_keyless_passes(self):
        self.assertEqual(
            validate_provider_credentials(
                {"fast": "local"}, KEYLESS), []
        )

    def test_claudish_on_localhost_still_needs_its_key(self):
        # Negative witness: the proxy listens on 127.0.0.1 but answers 401
        # without CLAUDISH_PROXY_KEY; the localhost exemption must not apply.
        providers = {"claudish": {"base_url": "http://127.0.0.1:3002/v1",
                                  "api_key": ""}}
        problems = validate_provider_credentials({"reasoning": "claudish"},
                                                 providers)
        self.assertEqual(len(problems), 1)
        self.assertIn("CLAUDISH_PROXY_KEY", problems[0])

    def test_claudish_with_key_passes(self):
        providers = {"claudish": {"base_url": "http://127.0.0.1:3002/v1",
                                  "api_key": "k"}}
        self.assertEqual(
            validate_provider_credentials({"reasoning": "claudish"},
                                          providers), [])


class TestInnerLauncherGate(unittest.TestCase):
    """Le lanceur inner doit refuser AVANT le tree lock (#18709)."""

    def test_gate_refuses_before_tree_lock(self):
        with mock.patch("builtins.print") as output, \
             mock.patch.object(inner, "PROVIDERS", KEYLESS), \
             mock.patch.object(inner, "acquire_tree_lock") as lock, \
             mock.patch.object(inner, "find_lean_project_root"):
            summary = inner.run_prover(
                filepath="fake/Foo.lean", line=1,
                provider="zai", local_provider="local",
            )
        lock.assert_not_called()
        lines = [str(call.args[0]) for call in output.call_args_list if call.args]
        routing = next(i for i, line in enumerate(lines) if line.startswith("[GATE] ROUTING "))
        refusal = next(i for i, line in enumerate(lines) if "refusing to launch" in line)
        self.assertLess(routing, refusal)
        self.assertIn("(carte de contrôle)", lines[routing])
        self.assertIn("coordinator=openrouter", lines[routing])
        self.assertIn("search=zai", lines[routing])
        self.assertEqual(summary["result_kind"], "provider_gate")
        self.assertIn("ZAI_API_KEY", summary["reason"])

    def test_gate_passes_with_overrides(self):
        fake_root = Path("fake")
        with mock.patch.object(inner, "PROVIDERS", KEYLESS), \
             mock.patch.object(inner, "acquire_tree_lock",
                               return_value=(fake_root / ".prover.lock",
                                             "")) as lock, \
             mock.patch.object(inner, "release_tree_lock"), \
             mock.patch.object(inner, "find_lean_project_root",
                               return_value=fake_root), \
             mock.patch.object(inner, "_run_with_calibration_stub",
                               return_value={"result_kind": "stubbed"}) as run:
            summary = inner.run_prover(
                filepath="fake/Foo.lean", line=1,
                provider="openrouter", local_provider="local",
                search_provider="openrouter", critic_provider="openrouter",
            )
        lock.assert_called_once()
        self.assertEqual(summary["result_kind"], "stubbed")
        # les overrides traversent la couche calibration (#18709 plumbing)
        self.assertEqual(
            run.call_args.kwargs.get("search_provider")
            or run.call_args.args[11],
            "openrouter",
        )
        self.assertEqual(
            run.call_args.kwargs.get("critic_provider")
            or run.call_args.args[12],
            "openrouter",
        )


class TestFlagsReachConstructor(unittest.TestCase):
    """--search/--critic/--diagnosis-provider atteignent le constructeur."""

    def test_run_prover_locked_passes_provider_kwargs(self):
        with tempfile.TemporaryDirectory() as td:
            target = Path(td) / "Foo.lean"
            target.write_text(
                "theorem foo : True := by sorry\n", encoding="utf-8"
            )
            prover = mock.MagicMock()
            prover.prove_sorry = mock.AsyncMock(
                return_value={"success": False, "iterations": 0}
            )
            with mock.patch.object(inner, "MultiAgentSorryProver",
                                   return_value=prover) as ctor, \
                 mock.patch.object(inner, "TraceLogger"), \
                 mock.patch.object(inner, "TRACES_DIR", Path(td)):
                inner._run_prover_locked(
                    demo={"file": str(target), "name": "foo", "line": 1,
                          "goal": ""},
                    name="foo", filepath=str(target), line=1,
                    mode="multi", iterations=1,
                    provider="zai", local_provider="local",
                    director_provider=None, coordinator_provider=None,
                    tactic_provider=None,
                    search_provider="openrouter",
                    critic_provider="openrouter",
                    diagnosis_provider="openrouter",
                    use_diagnosis_agent=False, concurrent_search_count=0,
                )
        kwargs = ctor.call_args.kwargs
        self.assertEqual(kwargs["search_provider"], "openrouter")
        self.assertEqual(kwargs["critic_provider"], "openrouter")
        self.assertEqual(kwargs["diagnosis_provider"], "openrouter")


if __name__ == "__main__":
    unittest.main()
