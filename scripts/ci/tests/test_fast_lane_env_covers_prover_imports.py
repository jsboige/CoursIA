"""L'env de la fast lane installe ce que la suite prover importe (#35443).

Red BLOQUANT mesure sur la PR #35443 (run 52400809257, job fast lane de
`always-on-guards.yml`, 29/12/2026) : 9 echecs sur
`agent_tests/tests/test_prover_guards.py`, tous
`ModuleNotFoundError: No module named 'dotenv'`, alors que le code de la PR
est vert. La lacune est LATENTE sur `main` : le premier PR a toucher
`scripts/lean/lean_exec.py` depuis l'arrivee du garde l'a exposee.

La chaine mesuree :

1. la regle R3 de `scripts/ci/select_tests.py` selectionne
   `agent_tests/tests/test_prover_guards.py` (la PR touche
   `scripts/lean/lean_exec.py`, cite en l. 4317 du fichier de test) ;
2. `agent_tests/prover/config.py` fait `from dotenv import load_dotenv`
   (l. 6) **avant** `from agent_framework_openai import ...` (l. 7) ;
3. le conftest de la suite ne reclasse en SKIP que `agent_framework` et
   `agent_framework_openai` (`agent_tests/tests/conftest.py`, l. 52) :
   l'absence de `dotenv` reste un ECHEC DUR ;
4. le job fast lane n'installait que `pyyaml Pillow pytest nbformat`
   (+ `z3-solver jupyter_kernel_gateway` depuis #35108) : `dotenv` manquait.

Ce test epingle l'invariant rompu : tout module tiers importe au niveau
superieur par la configuration de la suite prover est soit installe par le
job fast lane, soit explicitement reclasse en SKIP par le conftest.

TEMOIN (venv sans `python-dotenv`, pytest seul) : 9 failed / 144 passed /
120 skipped (rc=1) ; avec `python-dotenv` : 144 passed / 129 skipped (rc=0).
Le test echeoue sur le workflow non corrige et passe sur le workflow corrige.
"""

from __future__ import annotations

import ast
import pathlib
import re
import sys

import pytest

yaml = pytest.importorskip("yaml")

REPO = pathlib.Path(__file__).resolve().parents[3]
# Chemin CONSTRUIT (jamais un litteral) : le filtre `paths:` de la jambe
# scripts-tests ne couvre pas `always-on-guards.yml`, et un litteral
# ouvrirait un angle mort au census des lectures hors filtre.
WORKFLOW = REPO / ".github" / "workflows" / "always-on-guards.yml"

PROVER_CONFIG = (
    "MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/prover/config.py"
)
#: Seconde chaine (#35521) : `prover/provers.py` importe `otel_setup`, qui
#: importe le SDK opentelemetry en tete.
PROVER_OTEL_SETUP = (
    "MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/prover/otel_setup.py"
)
PROVER_CONFTEST = (
    "MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/tests/conftest.py"
)

#: Module tiers -> distribution pip qui le fournit. Le defaut est le nom du
#: module normalise ; ces entrees corrigent les cas ou pip et l'import
#: divergent (`dotenv` vient de `python-dotenv`).
_MODULE_TO_DISTRIBUTION = {
    "dotenv": "python-dotenv",
    "yaml": "pyyaml",
    "pil": "pillow",
    "agent_framework": "agent-framework",
    "agent_framework_openai": "agent-framework-openai",
    "opentelemetry": "opentelemetry-sdk",
}

_PIP_INSTALL_RE = re.compile(r"pip\s+install\b[^\n]*")
_SPEC_RE = re.compile(r"[<>=!~].*$")


def _normalize(name: str) -> str:
    """Nom de distribution normalise (`Agent_Framework.OpenAI` -> `agent-framework-openai`)."""
    cleaned = _SPEC_RE.sub("", name.strip().strip("\"'"))
    return cleaned.lower().replace("_", "-").replace(".", "-")


def _distribution_of(module: str) -> str:
    key = module.lower()
    return _MODULE_TO_DISTRIBUTION.get(key, _normalize(key))


def _installed_distributions(doc: dict) -> set[str]:
    """Distributions installees par les etapes `pip install` du workflow.

    L'UNION des etapes du job : c'est l'environnement disponible au moment ou
    la fast lane s'execute, pas la liste d'une etape particuliere.
    """
    installed: set[str] = set()
    for job in doc["jobs"].values():
        for step in job.get("steps", []):
            run = step.get("run") or ""
            for line in run.splitlines():
                match = _PIP_INSTALL_RE.search(line)
                if not match:
                    continue
                tokens = match.group(0).split()[2:]
                for token in tokens:
                    if token.startswith("-"):
                        continue
                    installed.add(_normalize(token))
    return installed


def _top_level_imports(path: pathlib.Path) -> set[str]:
    """Modules importes au niveau SUPERIEUR du module (pas dans une fonction)."""
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    modules: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.Import):
            for alias in node.names:
                modules.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            if node.level:  # import relatif : meme paquet
                continue
            if node.module:
                modules.add(node.module.split(".")[0])
    return modules


def _third_party(modules: set[str]) -> set[str]:
    """Retire la bibliotheque standard et les paquets locaux du depot."""
    stdlib = set(getattr(sys, "stdlib_module_names", set()))
    local = {"prover"}
    agent_tests = REPO / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean" / "agent_tests"
    keep: set[str] = set()
    for module in modules:
        if module in stdlib or module in local:
            continue
        if (REPO / module).exists():
            continue
        if (agent_tests / module).exists():
            continue
        keep.add(module)
    return keep


def _stack_packages() -> set[str]:
    """Paquets que le conftest reclasse en SKIP quand ils manquent."""
    tree = ast.parse((REPO / PROVER_CONFTEST).read_text(encoding="utf-8"))
    for node in tree.body:
        if isinstance(node, ast.Assign):
            targets = [t.id for t in node.targets if isinstance(t, ast.Name)]
            if "_STACK_PACKAGES" in targets:
                value = ast.literal_eval(node.value)
                return set(value)
    raise AssertionError("_STACK_PACKAGES introuvable dans " + PROVER_CONFTEST)


def _uncovered(
    modules: set[str], stack: set[str], installed: set[str]
) -> dict[str, str]:
    """Modules tiers sans couverture : distribution attendue -> raison."""
    missing: dict[str, str] = {}
    for module in sorted(modules):
        if module in stack:
            continue  # reclasse en SKIP par le conftest : couverture assumee
        distribution = _distribution_of(module)
        if distribution not in installed:
            missing[module] = distribution
    return missing


def test_la_detection_peut_echouer():
    """TEMOIN NEGATIF : un module absent doit etre signale comme non couvert.

    Sans ce controle, une extraction qui ne rendrait rien passerait le
    test principal par vacuite (le vide n'est jamais une preuve).
    """
    stack = {"agent_framework", "agent_framework_openai"}
    installed = {"pytest", "pyyaml"}
    missing = _uncovered({"paquet_absent_zz"}, stack, installed)
    assert missing == {"paquet_absent_zz": "paquet-absent-zz"}


def test_les_imports_de_la_configuration_prover_sont_reperes():
    """CONTROLE ANTI-VACUITE : l'extraction trouve bien `dotenv`.

    Si l'extraction devenait vide (module deplace, refactor du fichier), le
    test principal passerait sans rien verifier.
    """
    modules = _top_level_imports(REPO / PROVER_CONFIG)
    assert "dotenv" in modules, modules
    assert "agent_framework_openai" in modules, modules


def test_l_import_du_sdk_opentelemetry_est_repere():
    """CONTROLE ANTI-VACUITE de la seconde chaine (#35521)."""
    assert "opentelemetry" in _top_level_imports(REPO / PROVER_OTEL_SETUP)


@pytest.mark.parametrize("source", [PROVER_CONFIG, PROVER_OTEL_SETUP])
def test_le_job_fast_lane_installe_ce_que_la_suite_prover_importe(source: str):
    """Invariant : tout import tiers de ces deux modules est couvert.

    Couvert = installe par le job fast lane, ou reclasse en SKIP par le
    conftest de la suite (`_STACK_PACKAGES`).
    """
    doc = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    installed = _installed_distributions(doc)
    assert installed, "aucune etape pip install trouvee dans always-on-guards.yml"

    modules = _third_party(_top_level_imports(REPO / source))
    stack = _stack_packages()
    missing = _uncovered(modules, stack, installed)

    assert not missing, (
        "imports tiers de la suite prover non couverts par l'env de la fast "
        f"lane (module -> distribution attendue) : {missing} ; "
        f"installe : {sorted(installed)} ; reclasse en SKIP : {sorted(stack)}"
    )
