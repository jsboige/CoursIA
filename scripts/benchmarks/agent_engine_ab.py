"""Comparaison A/B de deux moteurs agentiques sur un meme scenario et des memes MCP.

L'organe rejoue un scenario (un fichier de prompt) N fois par moteur, sur la
meme configuration de MCP, et ecrit une ligne JSON par run. Il ne connait ni
le scenario, ni les MCP : tout se passe par les arguments.

Moteurs supportes :
  - ``sk-agent``  : appel batch ``call_agent`` d'un serveur sk-agent en stdio,
                    avec un agent declare dans sa configuration.
  - ``claude-cli``: ``claude -p`` en headless, avec ``--mcp-config`` et
                    ``--strict-mcp-config``.

Usage :
    python scripts/benchmarks/agent_engine_ab.py probe --mcp-config CFG --server ID
    python scripts/benchmarks/agent_engine_ab.py run --engine sk-agent \\
        --mcp-config CFG --prompt scenario.md --runs 10 --prefix a1 --out results/runs_A.jsonl
    python scripts/benchmarks/agent_engine_ab.py run --engine claude-cli \\
        --mcp-config CFG --prompt scenario.md --runs 10 --prefix b1 --out results/runs_B.jsonl
    python scripts/benchmarks/agent_engine_ab.py analyze results/runs_A.jsonl results/runs_B.jsonl

Sortie d'un run (JSONL) : ``engine``, ``run_id``, ``verdict`` (``OK`` si le
marqueur de fin du scenario est present, ``KO`` sinon), ``wall_s``, ``usage``
et les erreurs brutes. Un scenario doit donc finir par un marqueur explicite
(``SCENARIO_OK``) : c'est le seul contrat entre l'organe et le scenario.

**Verification d'artefact.** Un moteur qui *annonce* avoir fait n'a rien fait :
le marqueur est un auto-rapport. L'organe accepte donc un **temoin** qui
confronte l'auto-rapport a ce qui existe reellement. Ce temoin s'exprime de
deux facons, qui sont deux **expressions du meme contrat** -- le banc n'en
distinguera jamais :

- ``--artifact-checker`` : un fichier Python fourni par le scenario, exposant
  ``verify(record)`` (synchrone) ou ``verify_async(record)`` (coroutine) et
  rendant ``{"ok": bool, "detail": str}``. Le scenario y dit ce qu'est un
  artefact reussi (un Doc lisible, un courriel envoye) ;
- ``--expect`` : une declaration JSON (``verify_scenario_artifact.py``) que
  l'organe relit lui-meme par les outils de lecture du serveur MCP. L'identifiant
  annonce par l'agent est extrait de sa sortie, puis **relu par le serveur** :
  la parole de l'agent est une declaration, jamais une preuve. Ce temoin ne
  demande aucun code Python par scenario.

Dans les deux cas, l'organe ignore le contenu du temoin : il ne fait que
confronter l'auto-rapport a ce que le temoin constate. Le verdict est porte
par un **seul** champ du record, ``artifact_ok`` (true / false / null), quel
que soit le temoin employe.

**Defaut explicite** : sans temoin, le banc ne mesure **que l'auto-rapport**
et le dit dans la sortie (``measured: "auto-rapport seul"`` et la ligne
d'avertissement de la table de synthese). Un temoin qui leve est traite
comme un echec de verification (fail-closed) : on ne peut pas declarer un
artefact produit quand la verification n'a pas pu aboutir.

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
import signal
import statistics
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from verify_scenario_artifact import (  # noqa: E402  (chemin ajoute ci-dessus)
    DeclarationChecker,
    load_declaration,
    load_server,
)

MARKER = "SCENARIO_OK"

PRIVATE_SCENARIO_ENV = (
    "AGENT_ENGINE_GOOGLE_ACCOUNT",
    "GOOGLE_TEST_FOLDER_ID",
    "GOOGLE_TEST_DOC_SUIVI_ID",
    "GOOGLE_TEST_DOC_RETOURS_ID",
)


def render_prompt(template: str, run_id: str) -> str:
    """Substitue les paramètres du scénario à la dernière étape avant envoi."""
    rendered = template.replace("{run_id}", run_id)
    for name in PRIVATE_SCENARIO_ENV:
        value = os.environ.get(name)
        if not value:
            raise SystemExit(f"variable d'environnement requise absente : {name}")
        rendered = rendered.replace("{{" + name + "}}", value)
    return rendered


# --------------------------------------------------------------------------
# verification d'artefact (temoin fourni par le scenario)
# --------------------------------------------------------------------------
# `load_server` (lecture du .mcp.json) est importe de
# `verify_scenario_artifact.py` : c'est la source unique du format de
# configuration, partagee par les deux temoins du banc.
class ArtifactChecker:
    """Verificateur d'artefact fourni par le scenario.

    Le fichier Python fourni doit exposer l'une des deux formes :

    - ``verify(record) -> dict`` : synchrone ;
    - ``verify_async(record) -> dict`` : coroutine.

    Le rendu attendu est ``{"ok": bool, "detail": str}`` ; un booleen nu ou un
    couple ``(ok, detail)`` sont aussi acceptes. Le verificateur decide de ce
    qu'est un artefact reussi : l'organe ne connait ni le scenario, ni les
    outils du scenario.
    """

    def __init__(self, module: Any, path: str) -> None:
        self.module = module
        self.path = path
        self._async_fn = getattr(module, "verify_async", None)
        self._sync_fn = getattr(module, "verify", None)
        if self._async_fn is None and self._sync_fn is None:
            raise SystemExit(
                f"verificateur '{path}' : ni verify() ni verify_async() n'y est "
                "defini (le scenario doit fournir la fonction de verification)"
            )

    @property
    def is_async(self) -> bool:
        return self._async_fn is not None

    async def call_async(self, record: dict[str, Any]) -> Any:
        if self._async_fn is not None:
            return await self._async_fn(record)
        return self._sync_fn(record)

    def call_sync(self, record: dict[str, Any]) -> Any:
        if self._sync_fn is not None:
            return self._sync_fn(record)
        return asyncio.run(self._async_fn(record))


# Les deux expressions du second contrat : un code Python fourni par le
# scenario, ou une declaration JSON relue par le serveur. Le banc ne les
# distingue pas -- chacune rend le meme couple ``{"ok": bool, "detail": str}``.
Witness = ArtifactChecker | DeclarationChecker


def load_checker(path: str) -> ArtifactChecker:
    """Charge le verificateur d'artefact fourni par le scenario."""
    import importlib.util

    fichier = Path(path)
    if not fichier.is_file():
        raise SystemExit(f"verificateur d'artefact introuvable : {path}")
    spec = importlib.util.spec_from_file_location("agent_engine_artifact", fichier)
    if spec is None or spec.loader is None:  # pragma: no cover - garde
        raise SystemExit(f"verificateur d'artefact illisible : {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return ArtifactChecker(module, str(fichier))


def build_witness(
    args: argparse.Namespace,
) -> Witness | None:
    """Construit le temoin d'artefact demande par les arguments.

    Le second contrat du banc (confronter l'auto-rapport a l'artefact
    reellement produit) s'exprime de deux facons, **exclusives l'une de
    l'autre** :

    - ``--artifact-checker`` : un code Python fourni par le scenario ;
    - ``--expect`` : une declaration JSON, relue par le serveur MCP.

    Un run porte **un seul** verdict d'artefact : le champ ``artifact_ok`` du
    record et la colonne « artefact » de la table ont donc un sens unique,
    quel que soit le temoin employe.
    """
    checker_path = str(getattr(args, "artifact_checker", "") or "")
    declaration_path = str(getattr(args, "expect", "") or "")
    if checker_path and declaration_path:
        raise SystemExit(
            "--artifact-checker et --expect sont deux expressions du meme "
            "contrat (le temoin d'artefact) : fournissez l'une des deux, "
            "pas les deux."
        )
    if declaration_path:
        config = str(getattr(args, "verify_mcp_config", "") or "")
        server = str(getattr(args, "verify_server", "") or "")
        if not config:
            raise SystemExit(
                "--expect requiert une configuration MCP de relecture "
                "(--verify-mcp-config) : le serveur qui relit l'artefact "
                "n'est pas necessairement celui du moteur."
            )
        if not server:
            raise SystemExit("--expect requiert --verify-server.")
        return DeclarationChecker(load_declaration(declaration_path), config, server)
    if checker_path:
        return load_checker(checker_path)
    return None


def _normalize_verdict(verdict: Any) -> tuple[bool, str]:
    """Normalise le rendu d'un verificateur en ``(ok, detail)``."""
    if isinstance(verdict, bool):
        return verdict, ""
    if isinstance(verdict, tuple) and len(verdict) == 2:
        return bool(verdict[0]), str(verdict[1])
    if isinstance(verdict, dict):
        ok = bool(verdict.get("ok"))
        detail = str(verdict.get("detail") or "")
        checks = verdict.get("checks")
        if isinstance(checks, (list, tuple)):
            detail = "; ".join(str(c) for c in checks)
        return ok, detail
    raise ValueError(
        "rendu de verificateur non reconnu : bool, (ok, detail) ou "
        "{'ok': bool, 'detail': str}"
    )


def apply_artifact_check(
    record: dict[str, Any], checker: Witness | None
) -> dict[str, Any]:
    """Confronte l'auto-rapport du moteur a l'artefact reellement produit.

    Renvoie le record complete : ``artifact_ok`` (True / False / None quand
    aucun verificateur n'est fourni), ``detail`` et ``measured``. Un
    verificateur en erreur vaut **verification impossible** : l'artefact n'est
    pas confirme, donc le run n'est pas reussi (fail-closed).
    """
    if checker is None:
        record["artifact_ok"] = None
        record["measured"] = "auto-rapport seul"
        record["detail"] = "aucune verification d'artefact fournie"
        return record
    try:
        verdict = checker.call_sync(record)
    except Exception as exc:  # noqa: BLE001 - l'echec du verificateur est une donnee
        record["artifact_ok"] = False
        record["measured"] = "auto-rapport + artefact"
        record["detail"] = (
            f"verificateur en erreur : {type(exc).__name__}: {exc}"
        )[:400]
        record["ok"] = False
        return record
    ok, detail = _normalize_verdict(verdict)
    record["artifact_ok"] = ok
    record["measured"] = "auto-rapport + artefact"
    record["detail"] = detail[:400]
    if not ok:
        record["ok"] = False
    return record


def _redact_private_values(record: dict[str, Any]) -> dict[str, Any]:
    """Évite de persister les identifiants locaux présents dans les sorties."""
    for key in ("output_text", "stdout_tail", "stderr_tail", "exception", "detail"):
        value = record.get(key)
        if isinstance(value, str):
            for name in PRIVATE_SCENARIO_ENV:
                secret = os.environ.get(name)
                if secret:
                    value = value.replace(secret, "<redacted>")
            record[key] = value
    return record


async def apply_artifact_check_async(
    record: dict[str, Any], checker: Witness | None
) -> dict[str, Any]:
    """Variante asynchrone de :func:`apply_artifact_check` (moteur sk-agent)."""
    if checker is None:
        return apply_artifact_check(record, None)
    try:
        verdict = await checker.call_async(record)
    except Exception as exc:  # noqa: BLE001 - l'echec du verificateur est une donnee
        record["artifact_ok"] = False
        record["measured"] = "auto-rapport + artefact"
        record["detail"] = (
            f"verificateur en erreur : {type(exc).__name__}: {exc}"
        )[:400]
        record["ok"] = False
        return record
    ok, detail = _normalize_verdict(verdict)
    record["artifact_ok"] = ok
    record["measured"] = "auto-rapport + artefact"
    record["detail"] = detail[:400]
    if not ok:
        record["ok"] = False
    return record


def probe(config_path: str, server_id: str) -> int:
    """Liste les outils exposes par un serveur MCP (criteres de montage)."""
    env, argv = load_server(config_path, server_id)
    from mcp import ClientSession, StdioServerParameters
    from mcp.client.stdio import stdio_client

    async def run() -> list[dict[str, Any]]:
        params = StdioServerParameters(
            command=argv[0], args=argv[1:], env={**os.environ, **env}
        )
        out: list[dict[str, Any]] = []
        async with stdio_client(params) as (read, write):
            async with ClientSession(read, write) as session:
                await session.initialize()
                listed = await session.list_tools()
                for tool in listed.tools:
                    out.append(
                        {
                            "name": tool.name,
                            "description": (tool.description or "")[:200],
                            "inputs": sorted((tool.inputSchema or {}).get("properties", {})),
                        }
                    )
        return out

    for tool in asyncio.run(run()):
        print(f"{tool['name']}: {tool['description']}")
        if tool["inputs"]:
            print(f"    entrees: {', '.join(tool['inputs'])}")
    return 0


# --------------------------------------------------------------------------
# moteur A : sk-agent (appel batch sur un serveur stdio)
# --------------------------------------------------------------------------
async def run_sk_agent(
    args: argparse.Namespace, checker: Witness | None = None
) -> list[dict[str, Any]]:
    from mcp import ClientSession, StdioServerParameters
    from mcp.client.stdio import stdio_client

    env, argv = load_server(args.mcp_config, args.server)
    params = StdioServerParameters(
        command=argv[0], args=argv[1:], env={**os.environ, **env}
    )
    prompt_template = io.open(args.prompt, encoding="utf-8").read()
    records: list[dict[str, Any]] = []

    async with stdio_client(params) as (read, write):
        async with ClientSession(read, write) as session:
            await session.initialize()
            for index in range(1, args.runs + 1):
                run_id = f"{args.prefix}-{index:02d}"
                payload: dict[str, Any] = {
                    "prompt": render_prompt(prompt_template, run_id),
                    "agent": args.agent,
                    "timeout": args.timeout,
                    "include_steps": True,
                }
                if args.model:
                    payload["model_override"] = args.model
                started = time.perf_counter()
                record: dict[str, Any] = {"engine": "sk-agent", "run_id": run_id}
                try:
                    call = await session.call_tool("call_agent", payload)
                    record["wall_s"] = round(time.perf_counter() - started, 2)
                    chunks = []
                    for item in getattr(call, "content", []) or []:
                        text = getattr(item, "text", None)
                        if text:
                            chunks.append(text)
                    raw = "\n".join(chunks)
                    record["is_error"] = bool(getattr(call, "isError", False))
                    record["raw_len"] = len(raw)
                    record["verdict"] = "OK" if args.marker in raw else "KO"
                    record["ok"] = record["verdict"] == "OK"
                    record["usage"] = _usage_from(raw)
                    record["steps"] = raw.count('"role"')
                    record["output_text"] = raw[-4000:]
                except Exception as exc:  # noqa: BLE001 - le mode d'echec est une donnee
                    record["wall_s"] = round(time.perf_counter() - started, 2)
                    record["verdict"] = "KO_EXCEPTION"
                    record["ok"] = False
                    record["exception"] = f"{type(exc).__name__}: {exc}"[:800]
                await apply_artifact_check_async(record, checker)
                _redact_private_values(record)
                records.append(record)
                print(
                    f"[A] {run_id} verdict={record['verdict']} "
                    f"wall={record['wall_s']}s",
                    flush=True,
                )
    return records


def _usage_from(raw: str) -> dict[str, int]:
    """Extrait les compteurs de jetons d'une reponse JSON (best effort)."""
    usage: dict[str, int] = {}
    for key in (
        "prompt_tokens",
        "completion_tokens",
        "total_tokens",
        "input_tokens",
        "output_tokens",
    ):
        marker = f'"{key}"'
        if marker not in raw:
            continue
        tail = raw[raw.index(marker) + len(marker):]
        # La valeur suit la cle, separee par `:` (et une espace) : on saute
        # jusqu'au premier chiffre, puis on lit les chiffres qui suivent.
        digits = ""
        started = False
        for char in tail:
            if char.isdigit():
                digits += char
                started = True
            elif started:
                break
        if digits:
            usage[key] = int(digits)
    return usage


# --------------------------------------------------------------------------
# moteur B : Claude Code CLI en headless
# --------------------------------------------------------------------------
def claude_executable() -> str:
    """Chemin du lanceur ``claude`` (le shim npm est un .cmd, pas un exe)."""
    candidate = Path(
        os.environ.get("APPDATA", "") or "",
    ) / "npm" / "claude.cmd"
    if candidate.is_file():
        return str(candidate)
    found = shutil_which("claude")
    if found:
        return found
    raise SystemExit("lanceur `claude` introuvable (APPDATA/npm/claude.cmd absent)")


def shutil_which(name: str) -> str | None:
    for directory in os.environ.get("PATH", "").split(os.pathsep):
        for suffix in (".cmd", ".exe", ".bat", ""):
            candidate = Path(directory) / f"{name}{suffix}"
            if candidate.is_file():
                return str(candidate)
    return None


#: Delai laisse a l'arbre entre SIGTERM et SIGKILL (POSIX).
KILL_GRACE_S = 2.0


def _tree_popen_options() -> dict[str, Any]:
    """Options de `Popen` qui isolent l'arbre lance, selon le systeme."""
    if sys.platform == "win32":
        return {"creationflags": subprocess.CREATE_NEW_PROCESS_GROUP}
    # POSIX : nouvelle session, donc groupe dont l'identifiant est le pid lance.
    return {"start_new_session": True}


def _kill_tree(pid: int) -> None:
    """Tue l'arbre du processus lance.

    Le lanceur (shim `claude.cmd` sous Windows) lance un enfant qui herite du
    pipe stdout : tuer le seul lanceur laisse `communicate()` bloquer sur un
    pipe encore ouvert, et le banc attend alors indefiniment un run deja
    expire.

    Sous POSIX, le signal vise le groupe cree par `_tree_popen_options`. Un
    descendant qui ouvre sa propre session sort du groupe et survit.
    """
    if sys.platform == "win32":
        subprocess.run(
            ["taskkill", "/PID", str(pid), "/T", "/F"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        return
    # Jamais son propre groupe, ni les identifiants 0 et 1.
    if pid <= 1 or pid == os.getpgrp():
        return
    try:
        os.killpg(pid, signal.SIGTERM)
        time.sleep(KILL_GRACE_S)
        os.killpg(pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        # Groupe deja vide (macOS rend EPERM s'il ne reste que des zombies).
        pass


def run_claude_cli(
    args: argparse.Namespace, checker: Witness | None = None
) -> list[dict[str, Any]]:
    prompt_template = io.open(args.prompt, encoding="utf-8").read()
    records: list[dict[str, Any]] = []
    for index in range(1, args.runs + 1):
        run_id = f"{args.prefix}-{index:02d}"
        command = [
            claude_executable(),
            "-p",
            "--mcp-config",
            args.mcp_config,
            "--strict-mcp-config",
            "--permission-mode",
            "acceptEdits",
            "--output-format",
            "json",
        ]
        if args.settings:
            command += ["--settings", args.settings]
        if args.model:
            command += ["--model", args.model]
        if args.max_turns:
            command += ["--max-turns", str(args.max_turns)]
        started = time.perf_counter()
        record: dict[str, Any] = {"engine": "claude-cli", "run_id": run_id}
        process = subprocess.Popen(
            command,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            errors="replace",
            cwd=args.cwd or None,
            **_tree_popen_options(),
        )
        try:
            stdout, stderr = process.communicate(
                input=prompt_template.replace("{run_id}", run_id),
                timeout=args.timeout,
            )
        except subprocess.TimeoutExpired:
            _kill_tree(process.pid)
            try:
                stdout, stderr = process.communicate(timeout=30)
            except subprocess.TimeoutExpired:
                stdout, stderr = "", "timeout: arbre non clos"
            record["wall_s"] = round(time.perf_counter() - started, 2)
            record["verdict"] = "KO_TIMEOUT"
            record["ok"] = False
            record["stdout_tail"] = (stdout or "")[-500:]
            record["stderr_tail"] = (stderr or "")[-500:]
            apply_artifact_check(record, checker)
            _redact_private_values(record)
            records.append(record)
            print(f"[B] {run_id} verdict=KO_TIMEOUT wall={record['wall_s']}s",
                  flush=True)
            continue
        except KeyboardInterrupt:
            # La session separee ne recoit pas le Ctrl-C du terminal (POSIX).
            if sys.platform != "win32":
                _kill_tree(process.pid)
            raise
        record["wall_s"] = round(time.perf_counter() - started, 2)
        record["returncode"] = process.returncode
        record["stderr_tail"] = (stderr or "")[-500:]
        try:
            payload = json.loads(stdout)
        except json.JSONDecodeError:
            record["verdict"] = "KO_OUTPUT"
            record["ok"] = False
            record["stdout_tail"] = stdout[-500:]
            record["output_text"] = stdout[-4000:]
            apply_artifact_check(record, checker)
            _redact_private_values(record)
            records.append(record)
            print(f"[B] {run_id} verdict=KO_OUTPUT wall={record['wall_s']}s",
                  flush=True)
            continue
        result = str(payload.get("result") or "")
        record["verdict"] = "OK" if args.marker in result else "KO"
        record["ok"] = record["verdict"] == "OK"
        record["is_error"] = bool(payload.get("is_error"))
        record["num_turns"] = payload.get("num_turns")
        record["duration_ms"] = payload.get("duration_ms")
        record["cost_usd"] = payload.get("total_cost_usd")
        record["usage"] = payload.get("usage") or {}
        record["models"] = sorted((payload.get("modelUsage") or {}).keys())
        record["output_text"] = result[-4000:]
        apply_artifact_check(record, checker)
        _redact_private_values(record)
        records.append(record)
        print(f"[B] {run_id} verdict={record['verdict']} wall={record['wall_s']}s",
              flush=True)
    return records


# --------------------------------------------------------------------------
# agregation
# --------------------------------------------------------------------------
def analyze(paths: list[str]) -> int:
    """Table de synthese : taux de reussite, latence mediane, jetons, cout."""
    table: dict[str, list[dict[str, Any]]] = {}
    for path in paths:
        records = [
            json.loads(line)
            for line in io.open(path, encoding="utf-8")
            if line.strip()
        ]
        if not records:
            continue
        table[path] = records

    header = (f"{'fichier':<28}{'moteur':<12}{'ok':>8}{'artefact':>10}"
              f"{'mediane s':>12}{'p90 s':>9}{'jetons in':>11}{'cout $':>9}")
    print(header)
    print("-" * len(header))
    sans_artefact: list[str] = []
    for path, records in table.items():
        engine = records[0].get("engine", "?")
        ok = sum(1 for r in records if r.get("ok"))
        walls = sorted(r["wall_s"] for r in records if "wall_s" in r)
        median = statistics.median(walls) if walls else 0.0
        p90 = walls[int(0.9 * (len(walls) - 1))] if walls else 0.0
        tokens_in = sum(
            int(r.get("usage", {}).get("prompt_tokens")
                or r.get("usage", {}).get("input_tokens") or 0)
            for r in records
        )
        cost = sum(float(r.get("cost_usd") or 0.0) for r in records)
        verifies = [r for r in records if r.get("artifact_ok") is not None]
        if verifies:
            arte = f"{sum(1 for r in verifies if r['artifact_ok'])}/{len(verifies)}"
        else:
            arte = "n/a"
            sans_artefact.append(path)
        print(f"{path:<28}{engine:<12}{ok:>4}/{len(records):<3}{arte:>10}"
              f"{median:>12.1f}{p90:>9.1f}{tokens_in:>11}{cost:>9.3f}")
    for path in sans_artefact:
        print(
            f"attention : '{path}' n'a aucune verification d'artefact — "
            "son taux de reussite ne mesure que l'auto-rapport des moteurs."
        )
    return 0


def verify_lot(
    paths: list[str], checker: Witness | None, out_path: str
) -> int:
    """Reverifie un lot deja mesure, artefact par artefact.

    Un lot mesure avant que le banc ne sache verifier les artefacts peut etre
    rejoue : le verificateur ne dépend que du ``run_id`` du record.
    """
    table: list[tuple[str, str, str, str]] = []
    lignes: list[str] = []
    for path in paths:
        records = [
            json.loads(line)
            for line in io.open(path, encoding="utf-8")
            if line.strip()
        ]
        for record in records:
            if checker is None:
                apply_artifact_check(record, None)
            elif checker.is_async:
                asyncio.run(apply_artifact_check_async(record, checker))
            else:
                apply_artifact_check(record, checker)
            etat = (
                "n/a" if record.get("artifact_ok") is None
                else ("OK" if record.get("artifact_ok") else "KO")
            )
            table.append(
                (
                    str(record.get("run_id", "?")),
                    str(record.get("engine", "?")),
                    etat,
                    str(record.get("detail", "")),
                )
            )
            lignes.append(json.dumps(record, ensure_ascii=False))
    if out_path:
        destination = Path(out_path)
        destination.parent.mkdir(parents=True, exist_ok=True)
        with io.open(destination, "w", encoding="utf-8") as handle:
            for ligne in lignes:
                handle.write(ligne + "\n")
    print(f"{'run_id':<12}{'moteur':<12}{'artefact':>10}  detail")
    print("-" * 80)
    for run_id, engine, etat, detail in table:
        print(f"{run_id:<12}{engine:<12}{etat:>10}  {detail[:60]}")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    probe_parser = sub.add_parser("probe", help="liste les outils d'un serveur MCP")
    probe_parser.add_argument("--mcp-config", required=True)
    probe_parser.add_argument("--server", default="sk-agent")

    run_parser = sub.add_parser("run", help="rejoue un scenario N fois")
    run_parser.add_argument("--engine", choices=["sk-agent", "claude-cli"], required=True)
    run_parser.add_argument("--mcp-config", required=True)
    run_parser.add_argument("--prompt", required=True)
    run_parser.add_argument("--runs", type=int, default=10)
    run_parser.add_argument("--prefix", default="run")
    run_parser.add_argument("--timeout", type=int, default=600)
    run_parser.add_argument("--marker", default=MARKER)
    run_parser.add_argument("--out", required=True)
    run_parser.add_argument("--server", default="sk-agent")
    run_parser.add_argument("--agent", default="artist-measure")
    run_parser.add_argument("--model", default="")
    run_parser.add_argument("--settings", default="")
    run_parser.add_argument("--cwd", default="")
    run_parser.add_argument("--max-turns", type=int, default=0)
    run_parser.add_argument(
        "--artifact-checker",
        default="",
        help=(
            "fichier Python du scenario exposant verify(record) ou "
            "verify_async(record) : sans lui, le banc ne mesure que "
            "l'auto-rapport du moteur"
        ),
    )
    run_parser.add_argument(
        "--expect",
        default="",
        help=(
            "declaration JSON des verifications d'artefact : le serveur "
            "relit lui-meme ce que l'agent annonce (expression declarative "
            "du meme contrat que --artifact-checker, qui lui est exclusif)"
        ),
    )
    run_parser.add_argument(
        "--verify-mcp-config",
        default="",
        help="configuration MCP du serveur qui relit l'artefact (avec --expect)",
    )
    run_parser.add_argument(
        "--verify-server",
        default="",
        help="identifiant du serveur qui relit l'artefact (avec --expect)",
    )

    verify_parser = sub.add_parser(
        "verify", help="reverifie l'artefact d'un lot deja mesure"
    )
    verify_parser.add_argument("files", nargs="+")
    verify_parser.add_argument("--artifact-checker", default="")
    verify_parser.add_argument("--expect", default="")
    verify_parser.add_argument("--verify-mcp-config", default="")
    verify_parser.add_argument("--verify-server", default="")
    verify_parser.add_argument("--out", default="")

    analyze_parser = sub.add_parser("analyze", help="table de synthese des runs")
    analyze_parser.add_argument("files", nargs="+")

    args = parser.parse_args(argv)

    if args.command == "probe":
        return probe(args.mcp_config, args.server)
    if args.command == "analyze":
        return analyze(args.files)

    checker: ArtifactChecker | DeclarationChecker | None = build_witness(args)

    if args.command == "verify":
        return verify_lot(args.files, checker, args.out)

    if args.engine == "sk-agent":
        records = asyncio.run(run_sk_agent(args, checker))
    else:
        records = run_claude_cli(args, checker)
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with io.open(out_path, "a", encoding="utf-8") as handle:
        for record in records:
            handle.write(json.dumps(record, ensure_ascii=False) + "\n")
    ok = sum(1 for r in records if r.get("ok"))
    print(f"{args.engine} : {ok}/{len(records)} reussis -> {out_path}")
    verifies = [r for r in records if r.get("artifact_ok") is not None]
    if verifies:
        arte = sum(1 for r in verifies if r.get("artifact_ok"))
        print(f"{args.engine} : {arte}/{len(verifies)} artefacts verifies")
    else:
        print(
            f"{args.engine} : aucun artefact verifie (mesure de l'auto-rapport "
            "seul) — fournissez --artifact-checker pour que le banc constate "
            "l'artefact produit"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
