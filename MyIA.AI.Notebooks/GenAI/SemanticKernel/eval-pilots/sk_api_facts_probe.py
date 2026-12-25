"""Sonde des faits d'API de Semantic Kernel (tranche 5 de #34061).

Rejoue, a la version INSTALLEE, les faits que le document de comparaison
(§2.2 et §2.3) affirme sur une version donnee de Semantic Kernel. Aucun appel
LLM, aucune ecriture, aucun acces reseau : la sonde mesure la **forme de l'API**,
pas le comportement.

Chaque fait porte un numero `F<n>` qui renvoie a la ligne correspondante des
tableaux « Faits d'API » du document. La sonde est **rejouable** :

    python sk_api_facts_probe.py

et son stdout est la trace commitee (`traces/out-T*-api-facts-sk-*.txt`) ; la
version effective du moteur est **calculee au runtime**, jamais figee dans la
source : une version figee ferait porter a la trace une datation qui n'est pas
celle de l'execution.
"""

import asyncio
import inspect
import sys

import semantic_kernel
from pydantic import BaseModel, Field

# --- F1 : `local_runtime.__init__` n'exporte-t-il que le sous-module `local_event` ? ---
import semantic_kernel.processes.local_runtime as lr

LOCAL_RUNTIME_EXPORTS = [n for n in dir(lr) if not n.startswith("_") and n != "annotations"]


# --- F2 : `send_event_to` prend-il un `where_function` ? ---
from semantic_kernel.processes import ProcessBuilder

_builder = ProcessBuilder(name="probe")
_step_builder = _builder.on_input_event("Start")
SEND_EVENT_TO_PARAMS = list(inspect.signature(_step_builder.send_event_to).parameters)


# --- F3 : la souscription generique `KernelProcessStep[State]` fonctionne-t-elle ? ---
from semantic_kernel.processes.kernel_process import KernelProcessStep

GENERIC_SUBSCRIPTION = "OK"
GENERIC_DETAIL = "State = model pydantic"
try:

    class _StateModel(BaseModel):
        x: int = 0

    class _StateProbe(KernelProcessStep[_StateModel]):
        pass

except Exception as exc:  # pragma: no cover - depend de la version installee
    GENERIC_SUBSCRIPTION = type(exc).__name__
    GENERIC_DETAIL = str(exc)[:160]


# --- F3b : la souscription generique fonctionne-t-elle a l'EXECUTION ? ---
from semantic_kernel import Kernel
from semantic_kernel.functions import kernel_function
from semantic_kernel.processes.kernel_process import KernelProcessStep, KernelProcessStepContext
from semantic_kernel.processes.local_runtime.local_event import KernelProcessEvent
from semantic_kernel.processes.local_runtime.local_kernel_process import start

GENERIC_RUNTIME = "non mesure"


async def _probe_generic_step() -> str:
    """Execute une etape declaree par souscription generique, et rend ce qu'il advient."""
    generic_state: dict[str, str] = {}

    class _GenericState(BaseModel):
        label: str = ""

    try:

        class _GenericStep(KernelProcessStep[_GenericState]):
            """Etape declaree par la souscription generique `KernelProcessStep[State]`."""

            state: _GenericState = Field(default_factory=_GenericState)

            @kernel_function(name="generic_step")
            async def generic_step(self, context: KernelProcessStepContext, payload: dict) -> str:
                generic_state["ran"] = "yes"
                generic_state["label"] = self.state.label
                await context.emit_event("Done", data=payload)
                return "generic"

            async def activate(self, state) -> None:  # type: ignore[no-untyped-def]
                self.state = state.state

    except Exception as exc:
        return f"declaration impossible: {type(exc).__name__}: {str(exc)[:120]}"

    try:
        builder = ProcessBuilder(name="probe_generic")
        step = builder.add_step(_GenericStep)
        builder.on_input_event("Start").send_event_to(step, function_name="generic_step")
        context = await start(builder.build(), Kernel(), "Start", data={})
        await context.start_with_event(KernelProcessEvent(id="Start", data={}))
        await context.dispose()
    except Exception as exc:
        return f"execution impossible: {type(exc).__name__}: {str(exc)[:160]}"
    return f"ran={generic_state.get('ran', 'no')} label={generic_state.get('label', '')!r}"


try:
    GENERIC_RUNTIME = asyncio.run(_probe_generic_step())
except Exception as exc:  # pragma: no cover
    GENERIC_RUNTIME = f"exception {type(exc).__name__}: {str(exc)[:160]}"


# --- F4 : une fonction `@kernel_function` qui retourne None interrompt-elle la chaine ? ---
SEEN: list[str] = []


class NoneStep(KernelProcessStep):
    """Etape dont la fonction retourne None."""

    @kernel_function(name="none_step")
    async def none_step(self, context: KernelProcessStepContext, payload: dict) -> None:
        SEEN.append("none_step ran")
        # Le `return None` est VOLONTAIRE : c'est l'objet de la mesure (F4).
        return None  # noqa: RET501, PLR1711


class TailState(BaseModel):
    """Etat du temoin d'atteinte."""

    reached: bool = False


class TailStep(KernelProcessStep):
    """Etape suivante : temoin — elle ne doit PAS etre atteinte si None coupe la chaine."""

    state: TailState = Field(default_factory=TailState)

    @kernel_function(name="tail_step")
    async def tail_step(self, context: KernelProcessStepContext, payload: dict) -> str:
        SEEN.append("tail_step ran")
        await context.emit_event("Done", data=payload)
        return "tail"


async def _probe_on_error() -> list[str]:
    """Construit une chaine a deux etapes dont la premiere retourne None."""
    builder = ProcessBuilder(name="probe_on_error")
    first = builder.add_step(NoneStep)
    second = builder.add_step(TailStep)
    builder.on_input_event("Start").send_event_to(first, function_name="none_step")
    first.on_event("Done").send_event_to(second, function_name="tail_step")
    context = await start(builder.build(), Kernel(), "Start", data={})
    await context.start_with_event(KernelProcessEvent(id="Start", data={}))
    final = await context.get_state()
    reached = [getattr(s.state, "name", "?") for s in final.steps]
    await context.dispose()
    return reached


CHAIN_REACHED: list[str] = []
CHAIN_ERROR = ""
try:
    CHAIN_REACHED = asyncio.run(_probe_on_error())
except Exception as exc:  # pragma: no cover - depend de la version installee
    CHAIN_ERROR = f"{type(exc).__name__}: {str(exc)[:120]}"


# --- F5 : `InProcessRuntime.start()` est-il synchrone ? ---
from semantic_kernel.agents.runtime import InProcessRuntime

RUNTIME_START_IS_COROUTINE = inspect.iscoroutinefunction(InProcessRuntime.start)


# --- F6 : `semantic_kernel.agents.orchestration` exporte-t-il les orchestrations ? ---
import semantic_kernel.agents.orchestration as orch

ORCHESTRATION_EXPORTS = [
    n for n in dir(orch) if "Handoff" in n or "Sequential" in n or "GroupChat" in n or "Magentic" in n
]


# --- F7 : `semantic_kernel.agents` exporte-t-il les trois symboles utilises par T2 ? ---
import semantic_kernel.agents as agents_top

AGENTS_TOP_EXPORTS = [
    n
    for n in dir(agents_top)
    if n in ("ChatCompletionAgent", "HandoffOrchestration", "OrchestrationHandoffs", "SequentialOrchestration")
]


# --- F8 : `agent_response_callback` est-il accepte au CONSTRUCTEUR ? ---
try:
    from semantic_kernel.agents import HandoffOrchestration

    HANDOFF_CTOR_PARAMS = list(inspect.signature(HandoffOrchestration.__init__).parameters)
except Exception as exc:  # pragma: no cover
    HANDOFF_CTOR_PARAMS = [f"ERREUR {type(exc).__name__}: {str(exc)[:120]}"]


def main() -> int:
    """Publie les huit faits mesures, un par ligne."""
    print(f"sk={semantic_kernel.__version__} python={sys.version.split()[0]}")
    print(f"F1 local_runtime.__init__ exports: {LOCAL_RUNTIME_EXPORTS}")
    print(f"F2 send_event_to params: {SEND_EVENT_TO_PARAMS} | where_function: {'where_function' in SEND_EVENT_TO_PARAMS}")
    print(f"F3 generic subscription: {GENERIC_SUBSCRIPTION} ({GENERIC_DETAIL}) | runtime: {GENERIC_RUNTIME}")
    print(f"F4 chain steps reached: {CHAIN_REACHED} | tail reached: {'tail_step ran' in SEEN} | error: {CHAIN_ERROR or 'none'}")
    print(f"F5 InProcessRuntime.start is coroutine: {RUNTIME_START_IS_COROUTINE}")
    print(f"F6 orchestration exports: {ORCHESTRATION_EXPORTS}")
    print(f"F7 agents top-level exports: {AGENTS_TOP_EXPORTS}")
    print(f"F8 HandoffOrchestration ctor params: {HANDOFF_CTOR_PARAMS}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
