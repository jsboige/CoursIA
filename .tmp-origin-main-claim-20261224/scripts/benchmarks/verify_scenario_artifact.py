#!/usr/bin/env python3
"""Verification de l'artefact produit par un scenario (banc de moteurs).

Le verdict d'un run du banc repose sur le seul marqueur de fin de scenario
imprime par l'agent (``SCENARIO_OK``) : un moteur qui annonce sans faire
gagne le match. Cet organe verifie l'**artefact** lui-meme, en le relisant par
les outils de lecture du serveur MCP : le Doc cree et lisible, le brouillon
present dans la boite, le contenu attendu.

L'organe ne connait ni le scenario, ni le serveur : tout passe par une
**declaration** JSON et par la configuration MCP.

Declaration (exemple) :

    {
      "extract": {"doc_id": "SCENARIO_OK doc=([A-Za-z0-9_-]{10,})"},
      "checks": [
        {
          "id": "doc-lisible",
          "tool": "get_drive_file_content",
          "args": {"user_google_email": "compte@example.invalid",
                   "file_id": "{doc_id}"},
          "expect": {"text_all": ["section attendue"], "text_none": ["TODO"]}
        }
      ]
    }

``extract`` : expressions regulieres appliquees a la **sortie de l'agent** ; le
groupe capture devient une valeur nommee, utilisable dans les arguments sous
la forme ``{nom}``. C'est ce qui permet de verifier l'artefact que l'agent
annonce : l'identifiant annonce est relu **par le serveur**, jamais repris de
la parole de l'agent. Une valeur non extraite fait echouer le check qui
l'utilise -- l'absence de preuve n'est jamais un succes.

``expect`` (facultatif) :
  - ``count`` : ``{"pattern": <expression reguliere>, "at_least": N}`` --
    nombre d'elements trouves dans la **sortie texte** de l'outil (un serveur
    MCP rend souvent du texte, pas du JSON : le motif est ce qui identifie
    un element, par exemple ``"-- Name: "`` pour une liste de fichiers Drive) ;
  - ``text_all`` / ``text_any`` / ``text_none`` : fragments de texte ;
  - ``json_equals`` : chemin pointe -> valeur attendue, pour les serveurs qui
    rendent du JSON ;
  - ``ignore_case`` : insensibilise a la casse pour les comparaisons de texte.

Usage :

    python scripts/benchmarks/verify_scenario_artifact.py \\
        --mcp-config <cfg.json> --server google-workspace \\
        --expect <declaration.json> [--agent-output <sortie.txt>] [--out <verdict.json>]

Code de retour : 0 si l'artefact est verifie, 1 sinon.

Aucun secret n'est lu ni ecrit par l'organe : l'authentification des MCP est
celle du serveur (OAuth local, variables d'environnement du fichier de
configuration MCP), jamais un jeton passe en ligne de commande.
"""

from __future__ import annotations

import argparse
import asyncio
import io
import json
import os
import re
import sys
from pathlib import Path
from typing import Any

# Sentinelle : un chemin absent de la charge utile n'est pas une valeur nulle.
MISSING = object()

# Un placeholder non resolu est signale sous cette forme : le reste de la
# valeur extraite, tel qu'il apparait dans l'argument final.
PLACEHOLDER_RE = re.compile(r"\{[^{}]*\}")


# --------------------------------------------------------------------------
# lecture de la configuration MCP (format .mcp.json)
# --------------------------------------------------------------------------
def load_server(config_path: str, server_id: str) -> tuple[dict[str, str], list[str]]:
    """Rend (env, argv) du serveur MCP demande.

    Les variables ``${VAR}`` de la configuration sont resolues depuis
    l'environnement ; une variable absente est une erreur explicite plutot
    qu'une chaine vide silencieuse.

    Cette fonction est la **source unique** du format ``.mcp.json`` pour le
    banc : ``agent_engine_ab.py`` l'importe, et le verificateur de scenario
    y fait appel pour la meme lecture.
    """
    config = json.loads(io.open(config_path, encoding="utf-8").read())
    servers = config.get("mcpServers") or config.get("servers") or {}
    if server_id not in servers:
        raise SystemExit(
            f"serveur '{server_id}' absent de {config_path} "
            f"(disponibles : {', '.join(sorted(servers))})"
        )
    server = servers[server_id]
    env = {}
    for key, value in (server.get("env") or {}).items():
        resolved = os.path.expandvars(str(value))
        if "${" in str(value):
            name = str(value).strip("${} ")
            if name not in os.environ:
                raise SystemExit(
                    f"variable d'environnement '{name}' absente "
                    f"(serveur MCP '{server_id}')"
                )
            resolved = os.environ[name]
        env[key] = resolved
    argv = [str(server["command"]), *[str(a) for a in server.get("args") or []]]
    return env, argv


# --------------------------------------------------------------------------
# declaration
# --------------------------------------------------------------------------
def load_declaration(path: str) -> dict[str, Any]:
    """Charge la declaration des verifications ; refuse une declaration vide."""
    declaration = json.loads(io.open(path, encoding="utf-8").read())
    checks = declaration.get("checks")
    if not isinstance(checks, list) or not checks:
        raise SystemExit(
            f"declaration '{path}' : 'checks' doit etre une liste non vide"
        )
    return declaration


def extract_values(declaration: dict[str, Any], agent_output: str) -> dict[str, str]:
    """Extrait de la sortie de l'agent les identifiants d'artefact annonces.

    Une expression reguliere sans groupe capture ne donne rien : la valeur
    reste vide, et le check qui l'utilise echoue (pas de preuve = pas de
    succes).
    """
    values: dict[str, str] = {}
    for name, pattern in (declaration.get("extract") or {}).items():
        match = re.search(str(pattern), agent_output or "")
        values[str(name)] = match.group(1) if match and match.groups() else ""
    return values


def substitute(
    args: dict[str, Any], values: dict[str, str], max_rounds: int = 5
) -> tuple[dict[str, Any], list[str]]:
    """Remplace les placeholders ``{nom}`` par les valeurs extraites.

    La substitution est rejouee jusqu'au **point fixe** (borne a ``max_rounds``
    tours) : une valeur extraite peut elle-meme contenir un placeholder, et
    une seule passe laisserait partir un placeholder dans l'appel MCP.

    Rend aussi la liste des placeholders **non resolus** : ils font echouer
    le check, pour qu'un identifiant manquant ne passe jamais pour une preuve.
    Un placeholder residuel est signale sous sa forme brute (``{doc_id}``) --
    c'est ce qui distingue un placeholder connu d'une valeur douteuse.
    """
    unresolved: list[str] = []
    resolved: dict[str, Any] = {}
    for key, value in args.items():
        if not isinstance(value, str):
            resolved[key] = value
            continue
        current = value
        for _ in range(max_rounds):
            changed = False
            for name, replacement in values.items():
                placeholder = "{" + name + "}"
                if placeholder not in current:
                    continue
                if not replacement:
                    unresolved.append(placeholder)
                current = current.replace(placeholder, replacement)
                changed = True
            if not changed:
                break
        # Ce qui reste apres le point fixe est un placeholder non resolu :
        # l'argument partirait avec un texte que le serveur ne peut pas
        # comprendre. La garde le dit au lieu de se taire.
        for leftover in PLACEHOLDER_RE.findall(current):
            unresolved.append(leftover)
        resolved[key] = current
    return resolved, sorted(set(unresolved))


# --------------------------------------------------------------------------
# lecture d'un resultat d'outil
# --------------------------------------------------------------------------
def parse_payload(raw: str) -> Any:
    """Charge utile JSON du resultat d'un outil, ou ``None`` si elle n'est pas JSON."""
    text = (raw or "").strip()
    if not text:
        return None
    try:
        return json.loads(text)
    except json.JSONDecodeError:
        return None


def count_matches(text: str, pattern: str, ignore_case: bool) -> int:
    """Nombre d'occurrences d'un motif dans la sortie texte de l'outil.

    Les serveurs MCP rendent le plus souvent du **texte** (``-- Name: ...``
    pour une liste de fichiers Drive, ``Message ID: ...`` pour une liste de
    messages) : c'est le motif qui dit ce qu'est un element.
    """
    flags = re.MULTILINE | (re.IGNORECASE if ignore_case else 0)
    return len(re.findall(pattern, text or "", flags))


def dotted_get(payload: Any, path: str) -> Any:
    """Valeur d'un chemin pointe (``fichiers.0.nom``), ou ``MISSING``."""
    current = payload
    for part in path.split("."):
        if isinstance(current, dict):
            if part not in current:
                return MISSING
            current = current[part]
        elif isinstance(current, list):
            try:
                index = int(part)
            except ValueError:
                return MISSING
            if not -len(current) <= index < len(current):
                return MISSING
            current = current[index]
        else:
            return MISSING
    return current


def _normalize(text: str, ignore_case: bool) -> str:
    return text.lower() if ignore_case else text


# --------------------------------------------------------------------------
# jugement d'un check (pur : aucun reseau)
# --------------------------------------------------------------------------
def evaluate_check(check: dict[str, Any], raw: str) -> dict[str, Any]:
    """Applique les attentes d'un check au resultat brut d'un outil."""
    expect = check.get("expect") or {}
    ignore_case = bool(expect.get("ignore_case"))
    haystack = _normalize(raw or "", ignore_case)
    payload = parse_payload(raw)
    reasons: list[str] = []
    count = 0

    counting = expect.get("count")
    if counting:
        pattern = str(counting.get("pattern") or "")
        if not pattern:
            reasons.append("'count' sans motif : impossible de compter")
        else:
            count = count_matches(raw or "", pattern, ignore_case)
            minimum = counting.get("at_least")
            maximum = counting.get("at_most")
            if minimum is not None and count < int(minimum):
                reasons.append(
                    f"attendu au moins {int(minimum)} element(s) "
                    f"({pattern!r}), obtenu {count}"
                )
            if maximum is not None and count > int(maximum):
                reasons.append(
                    f"au plus {int(maximum)} element(s) attendus "
                    f"({pattern!r}), obtenu {count}"
                )

    for needle in expect.get("text_all") or []:
        if _normalize(str(needle), ignore_case) not in haystack:
            reasons.append(f"texte absent : {needle!r}")

    alternatives = expect.get("text_any") or []
    if alternatives and not any(
        _normalize(str(needle), ignore_case) in haystack for needle in alternatives
    ):
        listed = ", ".join(repr(str(needle)) for needle in alternatives)
        reasons.append(f"aucun des textes attendus n'est present : {listed}")

    for needle in expect.get("text_none") or []:
        if _normalize(str(needle), ignore_case) in haystack:
            reasons.append(f"texte interdit present : {needle!r}")

    for path, wanted in (expect.get("json_equals") or {}).items():
        got = dotted_get(payload, str(path))
        if got is MISSING:
            reasons.append(f"chemin absent de la charge utile : {path}")
        elif got != wanted:
            reasons.append(f"{path} = {got!r}, attendu {wanted!r}")

    return {
        "id": check.get("id") or check.get("tool") or "check",
        "ok": not reasons,
        "reasons": reasons,
        "count": count,
    }


def evaluate(
    declaration: dict[str, Any],
    payloads: list[tuple[str | None, str]],
    values: dict[str, str],
) -> dict[str, Any]:
    """Verdict global : chaque check a son compte rendu, le verdict est unique."""
    checks = declaration.get("checks") or []
    results: list[dict[str, Any]] = []
    for index, check in enumerate(checks):
        _, unresolved = substitute(check.get("args") or {}, values)
        if unresolved:
            results.append(
                {
                    "id": check.get("id") or check.get("tool") or "check",
                    "ok": False,
                    "reasons": [
                        "identifiant d'artefact non resolu : "
                        + ", ".join(unresolved)
                    ],
                    "count": 0,
                }
            )
            continue
        raw, error = payloads[index] if index < len(payloads) else (None, "")
        if raw is None:
            results.append(
                {
                    "id": check.get("id") or check.get("tool") or "check",
                    "ok": False,
                    "reasons": [f"l'appel MCP a echoue : {error}" if error
                                else "l'appel MCP n'a pas rendu de resultat"],
                    "count": 0,
                }
            )
            continue
        results.append(evaluate_check(check, raw))
    ok = bool(results) and all(result["ok"] for result in results)
    return {
        "verdict": "ARTEFACT_OK" if ok else "ARTEFACT_KO",
        "ok_count": sum(1 for result in results if result["ok"]),
        "total": len(results),
        "extracted": values,
        "checks": results,
    }


# --------------------------------------------------------------------------
# lecture par MCP
# --------------------------------------------------------------------------
async def fetch_payloads(
    session: Any,
    declaration: dict[str, Any],
    values: dict[str, str],
) -> list[tuple[str | None, str]]:
    """Appelle, pour chaque check, l'outil de lecture declare.

    Rend une paire par check : (resultat brut, erreur eventuelle). Un appel en
    echec ne vaut pas absence de resultat : l'erreur est **nommee**, pour que
    le compte rendu dise pourquoi l'artefact n'a pas pu etre relu.

    Un placeholder non resolu **n'est pas appele** : l'appel partirait avec un
    identifiant que le serveur ne peut pas comprendre, et son echec ne
    dirait rien du scenario.

    Cette garde est **doublée** : `evaluate` recontrole l'identifiant non
    resolu avant de juger. La redondance est volontaire -- l'appel ne part
    pas, et le verdict nomme l'identifiant manquant meme si un check est
    ajoute plus tard sans passer par cette boucle.
    """
    payloads: list[tuple[str | None, str]] = []
    for check in declaration.get("checks") or []:
        args, unresolved = substitute(check.get("args") or {}, values)
        if unresolved:
            payloads.append((None, ""))
            continue
        try:
            answer = await session.call_tool(str(check.get("tool")), args)
        except Exception as exc:  # noqa: BLE001 - l'echec d'un appel est une donnee
            payloads.append((None, f"{type(exc).__name__}: {exc}"[:300]))
            continue
        chunks = []
        for item in getattr(answer, "content", []) or []:
            text = getattr(item, "text", None)
            if text:
                chunks.append(text)
        payloads.append(("\n".join(chunks), ""))
    return payloads


async def verify_with_session(
    session: Any,
    declaration: dict[str, Any],
    agent_output: str = "",
) -> dict[str, Any]:
    """Verifie l'artefact avec une session MCP deja ouverte."""
    values = extract_values(declaration, agent_output)
    payloads = await fetch_payloads(session, declaration, values)
    return evaluate(declaration, payloads, values)


def verify_via_mcp(
    config_path: str,
    server_id: str,
    declaration: dict[str, Any],
    agent_output: str = "",
) -> dict[str, Any]:
    """Verifie l'artefact en ouvrant sa propre session MCP (lecture seule)."""
    env, argv = load_server(config_path, server_id)
    from mcp import ClientSession, StdioServerParameters
    from mcp.client.stdio import stdio_client

    async def run() -> dict[str, Any]:
        params = StdioServerParameters(
            command=argv[0], args=argv[1:], env={**os.environ, **env}
        )
        async with stdio_client(params) as (read, write):
            async with ClientSession(read, write) as session:
                await session.initialize()
                return await verify_with_session(session, declaration, agent_output)

    return asyncio.run(run())


# --------------------------------------------------------------------------
# temoin declaratif, branche sur le contrat du banc
# --------------------------------------------------------------------------
class DeclarationChecker:
    """Temoin d'artefact **declaratif** : une declaration JSON relue par le serveur.

    Le banc appelle un temoin par run et n'en attend qu'un couple
    ``{"ok": bool, "detail": str}``. Ce temoin-ci remplit ce contrat a partir
    d'une declaration JSON : l'identifiant annonce par l'agent est relu par
    les outils de lecture du serveur MCP, jamais repris de sa parole.

    Il expose la meme interface que le temoin Python du scenario
    (``verify`` / ``verify_async``) : les deux sont des **expressions du meme
    contrat**, le banc ne les distingue pas.
    """

    def __init__(
        self,
        declaration: dict[str, Any],
        config_path: str,
        server_id: str,
    ) -> None:
        self.declaration = declaration
        self.config_path = config_path
        self.server_id = server_id

    @property
    def is_async(self) -> bool:
        return True

    async def _verifier(self, agent_output: str) -> dict[str, Any]:
        verdict = await self._run(agent_output)
        ok = verdict["verdict"] == "ARTEFACT_OK"
        echecs = [
            f"{check['id']}: {'; '.join(check['reasons'])}"
            for check in verdict["checks"]
            if not check["ok"]
        ]
        detail = (
            "; ".join(echecs)
            if echecs
            else f"{verdict['ok_count']}/{verdict['total']} controles passes"
        )
        return {"ok": ok, "detail": detail[:400]}

    async def _run(self, agent_output: str) -> dict[str, Any]:
        env, argv = load_server(self.config_path, self.server_id)
        from mcp import ClientSession, StdioServerParameters
        from mcp.client.stdio import stdio_client

        params = StdioServerParameters(
            command=argv[0], args=argv[1:], env={**os.environ, **env}
        )
        async with stdio_client(params) as (read, write):
            async with ClientSession(read, write) as session:
                await session.initialize()
                return await verify_with_session(
                    session, self.declaration, agent_output
                )

    async def verify_async(self, record: dict[str, Any]) -> dict[str, Any]:
        """Verifie l'artefact du run decrit par ``record``."""
        return await self._verifier(str(record.get("output_text") or ""))

    def verify(self, record: dict[str, Any]) -> dict[str, Any]:
        """Variante synchrone : le banc l'appelle hors d'une boucle d'evenements."""
        return asyncio.run(self.verify_async(record))

    async def call_async(self, record: dict[str, Any]) -> dict[str, Any]:
        return await self.verify_async(record)

    def call_sync(self, record: dict[str, Any]) -> dict[str, Any]:
        return self.verify(record)


# --------------------------------------------------------------------------
# ligne de commande
# --------------------------------------------------------------------------
def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mcp-config", required=True, help="configuration .mcp.json")
    parser.add_argument("--server", required=True, help="identifiant du serveur MCP")
    parser.add_argument("--expect", required=True, help="declaration JSON des checks")
    parser.add_argument(
        "--agent-output",
        default="",
        help="fichier contenant la sortie de l'agent (identifiants annonces)",
    )
    parser.add_argument("--out", default="", help="fichier de sortie du verdict")
    args = parser.parse_args(argv)

    declaration = load_declaration(args.expect)
    agent_output = ""
    if args.agent_output:
        path = Path(args.agent_output)
        if not path.is_file():
            raise SystemExit(f"sortie de l'agent introuvable : {path}")
        agent_output = io.open(path, encoding="utf-8", errors="replace").read()
    verdict = verify_via_mcp(args.mcp_config, args.server, declaration, agent_output)

    rendered = json.dumps(verdict, ensure_ascii=False, indent=2)
    if args.out:
        Path(args.out).parent.mkdir(parents=True, exist_ok=True)
        with io.open(args.out, "w", encoding="utf-8", newline="") as handle:
            handle.write(rendered + "\n")
    print(rendered)
    return 0 if verdict["verdict"] == "ARTEFACT_OK" else 1


if __name__ == "__main__":
    sys.exit(main())
