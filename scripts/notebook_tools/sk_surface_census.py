#!/usr/bin/env python3
"""Surface Semantic Kernel par carnet, et correspondance Microsoft Agent Framework.

Ce que l'organe mesure
----------------------
Pour chaque carnet du corpus, la **surface Semantic Kernel reellement utilisee**
par les CELLULES DE CODE :

  * les symboles importes depuis `semantic_kernel` (module ou sous-module) ;
  * les attributs utilises en qualite `semantic_kernel.<attr>` ;
  * les appels et decorateurs portes par ces symboles.

Le critere est **litteral** : rien n'est devine, rien n'est infere. Un symbole
qui n'est pas importe de `semantic_kernel` n'est pas recense.

Ce que l'organe ne fait pas
----------------------------
Il ne juge pas la faisabilite d'une migration : il **mesure** la surface et
**verifie** chaque correspondance annoncee par introspection du paquet
Microsoft Agent Framework installe. Une correspondance dont la cible n'est pas
resoluble localement est rendue `ABSENT` — elle n'est jamais presentee comme
etablie.

Sorties
-------
  `--json`      : donnees brutes (une entree par carnet).
  `--markdown`  : tableaux markdown prets a coller (legende + table par carnet).

Usage
-----
  python scripts/notebook_tools/sk_surface_census.py --root MyIA.AI.Notebooks --markdown
  python scripts/notebook_tools/sk_surface_census.py --root MyIA.AI.Notebooks --json
"""

from __future__ import annotations

import argparse
import importlib
import json
import pathlib
import re
import sys
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]

# Import SK : `from semantic_kernel[.sous.module] import a, b as c`
FROM_SK = re.compile(r"^\s*from\s+(semantic_kernel[\w\.]*)\s+import\s+(.+)$")
# Attribut qualifie : `semantic_kernel.<attr>`
ATTR_SK = re.compile(r"\bsemantic_kernel\.([A-Za-z_][A-Za-z0-9_]*)")

# Clients LLM : leur presence marque un carnet qui **appelle** un modele.
LLM_CLIENTS = (
    "OpenAIChatCompletion(",
    "AzureChatCompletion(",
    "HuggingFaceTextCompletion(",
    "OpenAITextEmbedding(",
    "OpenAIEmbedding(",
    "OpenAIAudioToText(",
    "OpenAITextToAudio(",
    "OpenAITextToImage(",
)

# Correspondance SK -> MAF. Chaque cible est resolue par introspection du
# paquet installe : `module:attribut`. `None` = pas d'equivalent mesure.
# La cle est le symbole SK ; la valeur est la liste des cibles a verifier.
SK_TO_MAF: dict[str, list[str | None]] = {
    "Kernel": [None],
    "Agent": ["agent_framework:Agent", "agent_framework:BaseAgent"],
    "AgentChatException": ["agent_framework:AgentFrameworkException"],
    "AnthropicChatCompletion": ["agent_framework.anthropic:AnthropicClient"],
    "AudioContent": [None],
    "ChatHistoryTruncationReducer": [
        "agent_framework:SlidingWindowStrategy",
        "agent_framework:ContextWindowCompactionStrategy",
    ],
    "Correction": [None],
    "DefaultTerminationStrategy": ["agent_framework.orchestrations:TerminationCondition"],
    "OpenAIChatCompletion": ["agent_framework.openai:OpenAIChatClient"],
    "AzureChatCompletion": ["agent_framework.openai:AzureOpenAIChatClient"],
    "HuggingFaceTextCompletion": [None],
    "OpenAITextEmbedding": ["agent_framework.openai:OpenAIEmbeddingClient"],
    "OpenAIAudioToText": [None],
    "OpenAITextToAudio": [None],
    "OpenAITextToImage": [None],
    "kernel_function": ["agent_framework:tool", "agent_framework:FunctionTool"],
    "KernelFunctionFromPrompt": ["agent_framework:FunctionTool"],
    "KernelArguments": ["agent_framework:RunContext"],
    "ChatCompletionAgent": ["agent_framework:Agent", "agent_framework:BaseAgent"],
    "ChatHistory": ["agent_framework:Message", "agent_framework:InMemoryHistoryProvider"],
    "ChatMessageContent": ["agent_framework:Message"],
    "TextContent": ["agent_framework:Content"],
    "ImageContent": ["agent_framework:Content"],
    "AuthorRole": ["agent_framework:Role"],
    "AgentGroupChat": ["agent_framework.orchestrations:GroupChatBuilder"],
    "SelectionStrategy": ["agent_framework.orchestrations:GroupChatSelectionFunction"],
    "SequentialSelectionStrategy": ["agent_framework.orchestrations:SequentialBuilder"],
    "TerminationStrategy": ["agent_framework.orchestrations:TerminationCondition"],
    "KernelFunctionTerminationStrategy": ["agent_framework.orchestrations:TerminationCondition"],
    "FunctionChoiceBehavior": ["agent_framework:ToolMode", "agent_framework:ChatOptions"],
    "OpenAIChatPromptExecutionSettings": [
        "agent_framework.openai:OpenAIChatOptions",
        "agent_framework:ChatOptions",
    ],
    "OpenAIPromptExecutionSettings": ["agent_framework:ChatOptions"],
    "PromptTemplateConfig": [None],
    "InputVariable": [None],
    "FilterTypes": ["agent_framework:ChatMiddleware", "agent_framework:FunctionMiddleware"],
    "FunctionCallContent": ["agent_framework:Content"],
    "FunctionResultContent": ["agent_framework:Content"],
    "FunctionInvocationContext": ["agent_framework:FunctionInvocationContext"],
    "AutoFunctionInvocationContext": ["agent_framework:FunctionInvocationContext"],
    "KernelInvokeException": ["agent_framework:AgentFrameworkException"],
    "ModelDiagnosticSettings": [None],
    "PromptRenderContext": [None],
    "DistanceFunction": [None],
    "MathPlugin": ["agent_framework:FunctionTool"],
    "TextPlugin": ["agent_framework:FunctionTool"],
    "InMemoryStore": [None],
    "QdrantStore": [None],
    "MCPStdioPlugin": ["agent_framework:MCPStdioTool"],
    "MCPStreamableHttpPlugin": ["agent_framework:MCPStreamableHTTPTool"],
}

# Les sous-modules SK n'ont pas de pendant : ils se lisent comme des espaces
# de noms du paquet MAF.
SK_MODULE_PREFIX = "semantic_kernel."


def code_cells(notebook: dict[str, Any]) -> list[dict[str, Any]]:
    """Cellules de code d'un carnet."""
    return [c for c in notebook.get("cells", []) if c.get("cell_type") == "code"]


def extract_symbols(notebook: dict[str, Any]) -> dict[str, Any]:
    """Surface SK d'un carnet : imports, usages, presence d'un client LLM."""
    imported: dict[str, str] = {}
    usages: set[str] = set()
    llm = False
    for cell in code_cells(notebook):
        source = "".join(cell.get("source", []))
        for line in source.split("\n"):
            match = FROM_SK.match(line)
            if match:
                module = match.group(1)
                # Le commentaire de fin de ligne n'est pas une importation :
                # `from semantic_kernel.agents import Agent  # Pour l'illustration`
                # n'importe pas « Pour ».
                names = match.group(2).split("#", 1)[0]
                for name in re.split(r"[,\s]+", names):
                    name = name.strip().split(" as ")[0].strip()
                    if name and name != "*" and name.isidentifier() and not name.startswith("__"):
                        imported[name] = module
            if re.match(r"^\s*import\s+semantic_kernel\b", line):
                imported["semantic_kernel"] = "semantic_kernel"
        for attribute in ATTR_SK.findall(source):
            usages.add(SK_MODULE_PREFIX + attribute)
        for name in imported:
            # Un symbole importe compte s'il est **reference** : un appel
            # (`Symbole(`), un attribut (`Symbole.MEMBER`) ou un decorateur.
            if re.search(r"\b" + re.escape(name) + r"\b", source):
                usages.add(name)
            if re.search(r"@" + re.escape(name) + r"\b", source):
                usages.add("@" + name)
        for marker in LLM_CLIENTS:
            if marker in source:
                llm = True
    return {
        "imports": sorted(f"{name} (from {module})" for name, module in imported.items()),
        "usages": sorted(usages),
        "llm_client": llm,
        "code_cells": len(code_cells(notebook)),
    }


def resolve_target(target: str) -> str:
    """Resout `module:attribut` par introspection du paquet installe.

    Une cible non resolvable se lit `ABSENT`, **jamais une exception**.

    Deux pieges, mesures :

    * l'import du module peut echouer (`ModuleNotFoundError`) : le paquet
      n'est pas installe ;
    * `hasattr` ne propage que `AttributeError`. Un module a **chargement
      paresseux** dont le paquet tiers manque leve `ModuleNotFoundError`
      **depuis** `__getattr__` — `agent_framework.anthropic` sans
      `agent-framework-anthropic` installe leve exactement cela. Sans
      protection, l'organe s'arrete au lieu de repondre `ABSENT`.

    L'etat `ABSENT` signifie « non resoluble **localement** » : la cible
    peut exister dans un autre siege, ou sous une autre version.
    """
    module_name, _, attribute = target.partition(":")
    try:
        module = importlib.import_module(module_name)
    except Exception:
        return "ABSENT"
    try:
        found = hasattr(module, attribute)
    except Exception:
        return "ABSENT"
    return "PRESENT" if found else "ABSENT"


def counterpart(symbol: str) -> list[dict[str, str]]:
    """Correspondances annoncees pour un symbole SK, avec leur etat mesure.

    Trois etats, distincts par nature :
      * `PRESENT`       : la cible existe dans le paquet installe ;
      * `ABSENT`        : la cible n'est pas resoluble localement (paquet
                          non installe, ou API renommee) — **a verifier** ;
      * `SANS_EQUIVALENT`: la correspondance est connue absente ;
      * `NON_CARTOGRAPHIÉ`: le symbole n'est pas dans la table des
                          correspondances — ce n'est **pas** une absence
                          d'equivalent, c'est une table a completer.
    """
    if symbol.startswith(SK_MODULE_PREFIX) or symbol == "semantic_kernel":
        return [{"cible": "agent_framework", "etat": "PRESENT", "module": "agent_framework"}]
    targets = SK_TO_MAF.get(symbol)
    if targets is None:
        return [{"cible": "—", "etat": "NON_CARTOGRAPHIÉ", "module": ""}]
    resolved = []
    for target in targets:
        if target is None:
            resolved.append({"cible": "—", "etat": "SANS_EQUIVALENT", "module": ""})
            continue
        state = resolve_target(target)
        module, _, attribute = target.partition(":")
        resolved.append({"cible": attribute, "etat": state, "module": module})
    return resolved


def census(root: pathlib.Path) -> dict[str, dict[str, Any]]:
    """Surface SK mesuree, carnet par carnet, sous la racine donnee."""
    out: dict[str, dict[str, Any]] = {}
    for path in sorted(root.rglob("*.ipynb")):
        raw = path.read_text(encoding="utf-8")
        if "semantic_kernel" not in raw:
            continue
        notebook = json.loads(raw)
        entry = extract_symbols(notebook)
        symbols = [u for u in entry["usages"] if not u.startswith("@")]
        entry["symbols"] = sorted(symbols)
        entry["decorators"] = sorted(u for u in entry["usages"] if u.startswith("@"))
        entry["counterparts"] = {s: counterpart(s) for s in entry["symbols"]}
        out[str(path.relative_to(root)).replace("\\", "/")] = entry
    return out


def markdown(data: dict[str, dict[str, Any]]) -> str:
    """Tableaux markdown : legende des correspondances, puis table par carnet."""
    legend: dict[str, list[dict[str, str]]] = {}
    for entry in data.values():
        for symbol, rows in entry["counterparts"].items():
            legend.setdefault(symbol, rows)

    lines: list[str] = []
    lines.append("| Symbole Semantic Kernel | Correspondance Agent Framework | Etat mesure |")
    lines.append("|---|---|---|")
    for symbol in sorted(legend):
        rows = legend[symbol]
        cibles = "; ".join(
            f"`{row['cible']}`" + (f" (`{row['module']}`)" if row["module"] else "") for row in rows
        )
        etats = ", ".join(sorted({row["etat"] for row in rows}))
        lines.append(f"| `{symbol}` | {cibles} | {etats} |")
    lines.append("")
    lines.append(
        "| Carnet | Cellules de code | Symboles Semantic Kernel | Sans equivalent "
        "| Non cartographie | Client LLM |"
    )
    lines.append("|---|---|---|---|---|---|")
    for path in sorted(data):
        entry = data[path]
        symbols = ", ".join(f"`{s}`" for s in entry["symbols"]) or "—"
        sans = [
            symbol
            for symbol, rows in entry.get("counterparts", {}).items()
            if all(row["etat"] == "SANS_EQUIVALENT" for row in rows)
        ]
        non_carto = [
            symbol
            for symbol, rows in entry.get("counterparts", {}).items()
            if all(row["etat"] == "NON_CARTOGRAPHIÉ" for row in rows)
        ]
        sans_texte = ", ".join(f"`{s}`" for s in sans) or "—"
        non_carto_texte = ", ".join(f"`{s}`" for s in non_carto) or "—"
        llm = "oui" if entry.get("llm_client") else "non"
        lines.append(
            f"| `{path}` | {entry['code_cells']} | {symbols} | {sans_texte} "
            f"| {non_carto_texte} | {llm} |"
        )
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", default="MyIA.AI.Notebooks", help="racine des carnets")
    parser.add_argument("--json", action="store_true", help="sortie JSON")
    parser.add_argument("--markdown", action="store_true", help="sortie markdown")
    args = parser.parse_args(argv)

    root = pathlib.Path(args.root)
    if not root.is_absolute():
        root = REPO_ROOT / root
    if not root.is_dir():
        print(f"racine introuvable : {root}", file=sys.stderr)
        return 2

    data = census(root)
    if args.json:
        print(json.dumps(data, ensure_ascii=False, indent=1))
        return 0
    if args.markdown:
        print(markdown(data))
        return 0
    print(f"{len(data)} carnet(s) portent la surface Semantic Kernel")
    for path in sorted(data):
        entry = data[path]
        print(f"  {path} : {len(entry['symbols'])} symbole(s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
