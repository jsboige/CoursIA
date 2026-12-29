"""Organe du Google Doc du mainteneur : exporter, récolter, publier (garde).

La feuille de réponses du mainteneur vit en Markdown local (la source) et est
publiée comme Google Doc (la vue) ; le mainteneur tape ses réponses dans le
Doc, sous la ligne « Ta réponse » de chaque fiche. Un cycle se lit dans cet
ordre, et jamais dans un autre :

    export   --out <docx>          le Doc est exporté en DOCX (Drive, lecture) ;
    harvest  <docx> --out <jsonl>  les réponses sont récoltées, puis comparées
                                  à la récolte précédente (--previous) ;
    publish  --sheet <md>          le Doc est régénéré depuis la feuille.

Régénérer d'abord écrase les réponses non récoltées : `publish` sans
`--dry-run` REFUSE (exit 2) tant qu'aucune récolte n'a été faite depuis le
dernier export et qu'elle est plus récente que la dernière publication.
`--force` passe outre, explicitement. Une feuille sans section ni question
est refusée avant tout appel (exit 1) : publier remplacerait le Doc par un
registre vide. Toute tentative de publication est inscrite dans l'état,
même quand l'appel lève, et à l'instant de l'inscription, pas du lancement.

`insert-section` ajoute une section rédigée à un Doc tiers sans écraser le
reste : le Doc est exporté, la section est fusionnée dans le corps exporté, le
tout est republié, puis relu. Quatre garde-fous s'y ajoutent à ceux de la
publication : la section déjà présente n'est pas réinsérée (idempotence), le
Doc relu juste avant l'écriture doit être identique à celui qui a servi de
base (révision périmée refusée), le dry-run rend la fusion depuis un DOCX
local sans appeler le réseau, et l'export de vérification doit porter la
section une seule fois.

Deux outils Drive, et aucun autre : `get_drive_file_download_url` (export) et
`update_drive_file` (publication). Le jeton du compte n'a que le scope Drive :
un outil d'une autre famille (Docs en tête) demanderait un consentement OAuth,
que l'organe ne relance jamais. La liste est fermée et vérifiée avant tout
appel ; le module ne sait pas appeler autre chose.

Configuration locale, hors dépôt -- jamais un littéral dans le code : le compte
Google, l'id du Doc et l'id du dossier Drive se lisent dans
`COURSIA_MAINTAINER_DOC_ACCOUNT`, `COURSIA_MAINTAINER_DOC_ID`,
`COURSIA_MAINTAINER_DOC_FOLDER` ou dans un fichier JSON (par défaut
`%LOCALAPPDATA%/CoursIA/maintainer_doc/config.json`, surchargeable par
`--config`) ; l'environnement prime sur le fichier. Le client OAuth propre au
compte est lu sous le home, comme les appelants jetables le faisaient, et
n'est jamais imprimé.

Les fonctions pures (DOCX -> réponses, feuille -> HTML) vivent dans le module
frère `maintainer_doc_core.py`.

État local (même dossier, `state.json`, hors dépôt) : instants du dernier
export, de la dernière récolte et de la dernière publication ; `status` les
lit.

Codes de sortie : 0 ok ; 1 erreur (appel Drive refusé, fichier invalide,
configuration absente) ; 2 publication refusée par la garde, ou usage.
"""
from __future__ import annotations

import argparse
import asyncio
import hashlib
import json
import os
import re
import shutil
import sys
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

_SCRIPT_DIR = Path(__file__).resolve().parent
if str(_SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPT_DIR))

from maintainer_doc_core import (  # noqa: E402
    OrganError,
    check_insert_preserves_document,
    check_sheet_publishable,
    count_section_occurrences,
    diff_harvests,
    doc_evidence,
    docx_document,
    document_body_html,
    document_outline,
    harvest_answers,
    insert_section_html,
    render_sheet_html,
    render_section_html,
    section_presence,
)

EXIT_OK = 0
EXIT_ERROR = 1
EXIT_REFUSED = 2

ENV_ACCOUNT = "COURSIA_MAINTAINER_DOC_ACCOUNT"
ENV_DOC_ID = "COURSIA_MAINTAINER_DOC_ID"
ENV_FOLDER_ID = "COURSIA_MAINTAINER_DOC_FOLDER"
ENV_CONFIG = "COURSIA_MAINTAINER_DOC_CONFIG"
ENV_STATE_DIR = "COURSIA_MAINTAINER_DOC_STATE_DIR"
ENV_MCP_JSON = "COURSIA_MAINTAINER_DOC_MCP_JSON"

REPO_ROOT = Path(__file__).resolve().parents[2]

#: Les deux outils Drive que l'organe appelle -- et aucun autre.
TOOL_EXPORT = "get_drive_file_download_url"
TOOL_PUBLISH = "update_drive_file"
ALLOWED_TOOLS = frozenset({TOOL_EXPORT, TOOL_PUBLISH})

DEFAULT_MCP_SERVER = "google-workspace"
DEFAULT_MCP_COMMAND = "uvx"
DEFAULT_MCP_ARGS = ["workspace-mcp", "--tool-tier", "extended", "--transport", "stdio"]
ENV_CLIENT_ID = "GOOGLE_OAUTH_CLIENT_ID"
ENV_CLIENT_SECRET = "GOOGLE_OAUTH_CLIENT_SECRET"

CONFIG_FILENAME = "config.json"
STATE_FILENAME = "state.json"
PREVIEW_FILENAME = "preview.html"
STATE_SCHEMA = "maintainer-doc-state/v1"
HISTORY_MAX = 50

# Actions qui écrivent le Doc. La garde « récolter avant écrire » se compare au
# dernier écritage, quelle que soit la voie : publication de la feuille ou
# insertion d'une section.
WRITE_ACTIONS = ("last_publish_at", "last_insert_section_at")

SAVED_TO_RE = re.compile(r"Saved to:\s*(.+?)\s*$")
AUTH_NEEDED_MARKERS = ("authentication needed", "action required")


class ToolNotAllowed(OrganError):
    """Un outil hors de la liste fermée a été demandé : rien n'est appelé."""


# --- configuration -------------------------------------------------------


@dataclass(frozen=True)
class Config:
    """Configuration locale résolue ; `path` est le fichier lu, s'il y en a un."""

    account: str
    doc_id: str
    state_dir: Path
    mcp_json: Path | None
    path: Path | None
    folder_id: str = ""
    mcp_server: str = DEFAULT_MCP_SERVER

    @property
    def state_file(self) -> Path:
        return self.state_dir / STATE_FILENAME


CONFIG_KEYS = frozenset(
    {"account", "doc_id", "folder_id", "state_dir", "mcp_json", "mcp_server"}
)


def _environ(environ: Mapping[str, str] | None) -> Mapping[str, str]:
    return os.environ if environ is None else environ


def _home(environ: Mapping[str, str] | None = None) -> Path:
    env = _environ(environ)
    return Path(env.get("HOME") or env.get("USERPROFILE") or Path.home())


def default_local_dir(environ: Mapping[str, str] | None = None) -> Path:
    """Dossier local de l'organe, hors dépôt : `%LOCALAPPDATA%/CoursIA/maintainer_doc`."""
    env = _environ(environ)
    base = env.get("LOCALAPPDATA") or str(_home(env) / "AppData" / "Local")
    return Path(base) / "CoursIA" / "maintainer_doc"


def default_config_path(environ: Mapping[str, str] | None = None) -> Path:
    """Chemin par défaut du fichier de configuration.

    `COURSIA_MAINTAINER_DOC_CONFIG` le déplace.
    """
    env = _environ(environ)
    if env.get(ENV_CONFIG):
        return Path(env[ENV_CONFIG])
    return default_local_dir(env) / CONFIG_FILENAME


def oauth_clients_dir(environ: Mapping[str, str] | None = None) -> Path:
    """Dossier des clients OAuth personnels (un fichier JSON par compte), sous le home."""
    return _home(environ) / ".google_workspace_mcp" / "clients"


def _pick(data: Mapping[str, Any], key: str, env_name: str, env: Mapping[str, str]) -> str:
    value = env.get(env_name)
    if value is not None and value.strip():
        return value.strip()
    value = data.get(key)
    if value is None:
        return ""
    if not isinstance(value, str):
        raise OrganError(f"`{key}` doit être une chaîne, pas {type(value).__name__}")
    return value.strip()


def load_config(
    config_path: str | None = None,
    environ: Mapping[str, str] | None = None,
) -> Config:
    """Lit la configuration : fichier JSON local, puis l'environnement qui prime.

    Un chemin passé en argument doit exister ; le chemin par défaut peut
    manquer (l'environnement suffit alors). Aucune valeur n'est imprimée.
    """
    env = _environ(environ)
    explicit = bool(config_path or env.get(ENV_CONFIG))
    path = Path(config_path) if config_path else default_config_path(env)
    data: dict[str, Any] = {}
    if path.is_file():
        try:
            loaded = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            raise OrganError(
                f"configuration illisible ({path}) : {type(exc).__name__}"
            ) from exc
        if not isinstance(loaded, dict):
            raise OrganError(f"configuration illisible ({path}) : objet JSON attendu")
        data = loaded
        unknown = sorted(set(data) - CONFIG_KEYS)
        if unknown:
            raise OrganError(f"clés inconnues dans {path} : {', '.join(unknown)}")
    elif explicit:
        raise OrganError(f"fichier de configuration absent : {path}")

    account = _pick(data, "account", ENV_ACCOUNT, env)
    doc_id = _pick(data, "doc_id", ENV_DOC_ID, env)
    if not account or not doc_id:
        raise OrganError(
            "configuration incomplète : le compte Google et l'id du Doc sont requis "
            f"({ENV_ACCOUNT}, {ENV_DOC_ID}, ou `account` et `doc_id` dans {path})"
        )
    if "@" not in account or any(ch.isspace() for ch in account):
        raise OrganError("le compte Google configuré n'a pas la forme d'une adresse")
    if any(ch.isspace() for ch in doc_id):
        raise OrganError("l'id du Doc configuré contient un espace")

    def as_path(key: str, env_name: str, fallback: Path) -> Path:
        raw = _pick(data, key, env_name, env)
        return Path(raw).expanduser() if raw else fallback

    server = data.get("mcp_server", DEFAULT_MCP_SERVER)
    if not isinstance(server, str) or not server.strip():
        raise OrganError(f"`mcp_server` doit être une chaîne ({path})")
    return Config(
        account=account,
        doc_id=doc_id,
        state_dir=as_path("state_dir", ENV_STATE_DIR, default_local_dir(env)),
        mcp_json=as_path("mcp_json", ENV_MCP_JSON, REPO_ROOT / ".mcp.json"),
        path=path if path.is_file() else None,
        folder_id=_pick(data, "folder_id", ENV_FOLDER_ID, env),
        mcp_server=server.strip(),
    )


# --- état local ----------------------------------------------------------


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


#: Horloge de l'organe (instant UTC explicite) ; un test la remplace.
clock: Callable[[], str] = utc_now


def parse_utc(value: str) -> datetime:
    """Lit un instant UTC explicite (`...Z` ou offset) ; refuse un instant naïf."""
    text = value.strip()
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    moment = datetime.fromisoformat(text)
    if moment.tzinfo is None:
        raise ValueError("instant naïf (offset UTC attendu)")
    return moment.astimezone(timezone.utc)


def default_stamp(now: str) -> str:
    """Mention de mise à jour dérivée de l'instant de la commande (une seule lecture d'horloge)."""
    moment = parse_utc(now)
    return f"Mise à jour du {moment:%d/%m %H:%M}Z"


def new_state() -> dict[str, Any]:
    return {"schema": STATE_SCHEMA, "history": []}


def read_state(path: Path) -> dict[str, Any]:
    """Lit l'état local ; un fichier absent est un état vide, un fichier illisible une erreur."""
    if not path.is_file():
        return new_state()
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise OrganError(
            f"état local illisible ({path}) : le réparer ou le retirer ({type(exc).__name__})"
        ) from exc
    if not isinstance(data, dict):
        raise OrganError(f"état local illisible ({path}) : objet JSON attendu")
    return data


def _write_text_atomic(path: Path, text: str) -> None:
    """Écrit un fichier texte UTF-8 via un fichier temporaire puis remplacement."""
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(text, encoding="utf-8")
    os.replace(tmp, path)


def write_json_atomic(path: Path, payload: Any) -> None:
    _write_text_atomic(path, json.dumps(payload, ensure_ascii=False, indent=2) + "\n")


def record_event(config: Config, action: str, at: str, **details: Any) -> dict[str, Any]:
    """Porte un événement (export, harvest, publish) dans l'état local et le rend."""
    state = read_state(config.state_file)
    state["schema"] = STATE_SCHEMA
    state[f"last_{action}_at"] = at
    for key, value in details.items():
        state[f"last_{action}_{key}"] = value
    history = state.get("history")
    if not isinstance(history, list):
        history = []
    history.append({"action": action, "at": at, **details})
    state["history"] = history[-HISTORY_MAX:]
    write_json_atomic(config.state_file, state)
    return state


def publish_verdict(state: Mapping[str, Any]) -> tuple[bool, str]:
    """La garde « récolter avant publier » : rend (autorisé, raison du refus).

    Autorise ssi une récolte est enregistrée, postérieure au dernier export
    (un export plus récent n'a pas été récolté) et postérieure à la dernière
    publication (le Doc a pu changer depuis). Un état illisible refuse.
    """
    try:
        return _publish_verdict(state)
    except (ValueError, TypeError) as exc:
        return False, f"état local illisible ({exc}) : publier serait agir à l'aveugle"


def last_write_at(state: Mapping[str, Any]) -> str | None:
    """L'instant du dernier écritage du Doc : publication ou insertion de section.

    Les deux voies écrivent le Doc. Prendre seulement `last_publish_at` laisserait
    une écriture par `insert-section` hors de la garde : la récolte suivante
    semblerait fraîche alors que le Doc a été réécrit depuis.
    """
    stamps = [str(state[key]) for key in WRITE_ACTIONS if state.get(key)]
    if not stamps:
        return None
    return max(stamps, key=parse_utc)


def _publish_verdict(state: Mapping[str, Any]) -> tuple[bool, str]:
    harvest_at = state.get("last_harvest_at")
    if not harvest_at:
        return False, "aucune récolte enregistrée : exporter puis récolter avant de publier"
    harvest = parse_utc(str(harvest_at))
    export_at = state.get("last_export_at")
    if export_at and harvest < parse_utc(str(export_at)):
        return False, (
            f"la dernière récolte ({harvest_at}) est antérieure au dernier export "
            f"({export_at}) : cet export n'a pas été récolté"
        )
    write_at = last_write_at(state)
    if write_at and harvest <= parse_utc(write_at):
        return False, (
            f"aucune récolte depuis le dernier écritage du Doc ({write_at}) : "
            "exporter puis récolter avant de publier à nouveau"
        )
    return True, "récolte postérieure au dernier export et au dernier écritage"


def load_docx(path: Path) -> tuple[list[dict[str, str]], dict[str, int]]:
    """Récolte les réponses d'un fichier DOCX et la preuve qui les accompagne.

    La preuve (`doc_evidence`) dit ce que le Doc porte : fiches, réponses,
    fiches sans réponse, réponses non récoltées. Elle permet à la garde de
    publication de distinguer un registre vide légitimement d'un registre
    vide par erreur de lecture.
    """
    if not path.is_file():
        raise OrganError(f"fichier absent : {path}")
    document_xml = docx_document(path.read_bytes())
    return harvest_answers(document_xml), doc_evidence(document_xml)


def write_jsonl(path: Path, rows: Iterable[Mapping[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    text = "".join(json.dumps(dict(row), ensure_ascii=False) + "\n" for row in rows)
    path.write_text(text, encoding="utf-8")


def read_jsonl(path: Path) -> list[dict[str, str]]:
    """Relit une récolte JSONL ; refuse une ligne qui n'est pas une entrée (question, réponse)."""
    if not path.is_file():
        raise OrganError(f"récolte précédente absente : {path}")
    rows: list[dict[str, str]] = []
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            continue
        try:
            row = json.loads(line)
        except ValueError as exc:
            raise OrganError(f"{path}:{number} : ligne JSON illisible") from exc
        if (
            not isinstance(row, dict)
            or not isinstance(row.get("question"), str)
            or not isinstance(row.get("answer"), str)
        ):
            raise OrganError(f"{path}:{number} : entrée (question, answer) attendue")
        rows.append({"question": row["question"], "answer": row["answer"]})
    return rows


# --- couche workspace-mcp (Drive seulement) ------------------------------


@dataclass(frozen=True)
class ToolResult:
    """Ce que l'outil Drive a rendu : le texte et le drapeau d'erreur MCP."""

    text: str
    is_error: bool = False


CallTool = Callable[[str, dict[str, Any]], ToolResult]


def check_tool_allowed(tool: str) -> None:
    if tool not in ALLOWED_TOOLS:
        raise ToolNotAllowed(
            "outil hors de la liste fermée de l'organe "
            f"({', '.join(sorted(ALLOWED_TOOLS))}) : {tool}"
        )


def mcp_server_entry(config: Config) -> dict[str, Any]:
    """L'entrée `mcpServers[...]` du `.mcp.json` ; vide si le fichier est absent ou muet."""
    path = config.mcp_json
    if path is None or not path.is_file():
        return {}
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        entry = (data.get("mcpServers") or {}).get(config.mcp_server) or {}
    except (OSError, ValueError, AttributeError):
        return {}
    return entry if isinstance(entry, dict) else {}


def mcp_environment(
    config: Config, base: Mapping[str, str] | None = None
) -> dict[str, str]:
    """Environnement du processus workspace-mcp ; ne jamais l'imprimer.

    L'environnement courant, puis celui de l'entrée `.mcp.json` (client
    partagé), puis le client OAuth personnel du compte s'il est déposé sous
    le home : il prime, comme le faisaient les appelants jetables.
    """
    env = dict(_environ(base))
    entry_env = mcp_server_entry(config).get("env") or {}
    if isinstance(entry_env, dict):
        env.update({str(k): str(v) for k, v in entry_env.items()})
    client_file = oauth_clients_dir(base) / f"{config.account}.json"
    if client_file.is_file():
        try:
            raw = json.loads(client_file.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            raise OrganError(
                "client OAuth personnel illisible (fichier sous le home)"
            ) from exc
        client = None
        if isinstance(raw, dict):
            client = raw.get("installed") or raw.get("web") or raw
        if (
            not isinstance(client, dict)
            or not client.get("client_id")
            or not client.get("client_secret")
        ):
            raise OrganError("client OAuth personnel incomplet (client_id / client_secret)")
        env[ENV_CLIENT_ID] = str(client["client_id"])
        env[ENV_CLIENT_SECRET] = str(client["client_secret"])
    return env


async def _call_drive_tool_async(
    tool: str, arguments: dict[str, Any], config: Config, environ: Mapping[str, str] | None
) -> ToolResult:
    check_tool_allowed(tool)
    try:
        from mcp import ClientSession, StdioServerParameters
        from mcp.client.stdio import stdio_client
    except ImportError as exc:
        raise OrganError("le paquet `mcp` est absent : installer l'environnement") from exc
    entry = mcp_server_entry(config)
    params = StdioServerParameters(
        command=str(entry.get("command") or DEFAULT_MCP_COMMAND),
        args=[str(a) for a in (entry.get("args") or DEFAULT_MCP_ARGS)],
        env=mcp_environment(config, environ),
    )
    async with stdio_client(params) as (read, write):
        async with ClientSession(read, write) as session:
            await session.initialize()
            result = await session.call_tool(tool, arguments)
            text = "\n".join(getattr(c, "text", "") for c in result.content)
            return ToolResult(text=text, is_error=bool(result.isError))


def call_drive_tool(
    tool: str, arguments: dict[str, Any], config: Config,
    environ: Mapping[str, str] | None = None,
) -> ToolResult:
    """Appelle un outil Drive par workspace-mcp (stdio) ; synchrone."""
    check_tool_allowed(tool)
    return asyncio.run(_call_drive_tool_async(tool, arguments, config, environ))


def _drive_failure(result: ToolResult) -> OrganError:
    """Message d'échec d'un appel Drive : jamais le texte brut (il peut porter un jeton)."""
    lowered = result.text.lower()
    if any(marker in lowered for marker in AUTH_NEEDED_MARKERS):
        return OrganError(
            "authentification Google requise pour le compte configuré : l'organe ne "
            "relance aucun consentement ; le jeton est à reprendre en session "
            "interactive, jamais ici"
        )
    return OrganError(
        "l'outil Drive a refusé l'appel ou n'a pas confirmé "
        "(voir le journal du serveur sur stderr)"
    )


# --- export --------------------------------------------------------------


def saved_attachment_path(text: str) -> Path:
    """Chemin du fichier que l'outil d'export a déposé sur le disque.

    L'outil rend un texte ; la ligne « Saved to: » porte le chemin (un
    préfixe peut la précéder). À défaut, un chemin DOCX existant sur une
    ligne seule est accepté.
    """
    candidates: list[Path] = []
    for line in text.splitlines():
        match = SAVED_TO_RE.search(line)
        if match:
            candidates.append(Path(match.group(1).strip().strip('"')))
    for line in text.splitlines():
        stripped = line.strip().strip('"')
        if stripped.lower().endswith(".docx"):
            candidates.append(Path(stripped))
    for candidate in candidates:
        if candidate.is_file():
            return candidate
    raise OrganError(
        "l'outil Drive n'a rendu aucun fichier déposé sur le disque "
        "(ligne « Saved to: » absente ou chemin introuvable)"
    )


def _copy_atomic(source: Path, target: Path) -> None:
    target.parent.mkdir(parents=True, exist_ok=True)
    tmp = target.with_name(target.name + ".tmp")
    shutil.copyfile(source, tmp)
    os.replace(tmp, target)


def run_export(
    config: Config, out: Path, call_tool: CallTool, now: str
) -> int:
    """Export DOCX du Doc, vérifié (zip + document XML), copié vers `--out`."""
    check_tool_allowed(TOOL_EXPORT)
    arguments = {
        "file_id": config.doc_id,
        "export_format": "docx",
        "user_google_email": config.account,
    }
    result = call_tool(TOOL_EXPORT, arguments)
    if result.is_error:
        raise _drive_failure(result)
    source = saved_attachment_path(result.text)
    docx_document(source.read_bytes())  # zip, partie document, XML bien formé
    _copy_atomic(source, out)
    state = record_event(config, "export", now, out=str(out), bytes=out.stat().st_size)
    summary = {
        "out": str(out),
        "bytes": out.stat().st_size,
        "docx_valid": True,
        "exported_at": state["last_export_at"],
    }
    print(json.dumps(summary, ensure_ascii=False))
    return EXIT_OK


# --- récolte (CLI) -------------------------------------------------------


def run_harvest(
    config: Config, docx: Path, out: Path, previous: Path | None,
    diff_out: Path | None, now: str,
) -> int:
    """Récolte un DOCX vers JSONL ; avec `--previous`, rend aussi le diff."""
    answers, evidence = load_docx(docx)
    write_jsonl(out, answers)
    details: dict[str, Any] = {
        "out": str(out), "answers": len(answers), "evidence": evidence
    }
    summary = {"out": str(out), "answers": len(answers)}
    diff: dict[str, Any] | None = None
    if previous is not None:
        diff = diff_harvests(read_jsonl(previous), answers)
        details.update(
            {
                "previous": str(previous),
                "new": diff["counts"]["new"],
                "modified": diff["counts"]["modified"],
                "disappeared": diff["counts"]["disappeared"],
            }
        )
    record_event(config, "harvest", now, **details)
    counts = diff["counts"] if diff is not None else {"previous": 0, "current": len(answers)}
    print(
        f"harvest: answers={len(answers)} out={out} "
        f"new={counts.get('new', 0)} modified={counts.get('modified', 0)} "
        f"disappeared={counts.get('disappeared', 0)} "
        f"fiches={evidence['fiches']} "
        f"fiches_sans_reponse={evidence['fiches_sans_reponse']} "
        f"reponses_non_recoltees={evidence['reponses_non_recoltees']}",
        file=sys.stderr,
    )
    if diff is None:
        print(json.dumps(summary, ensure_ascii=False))
    elif diff_out is not None:
        write_json_atomic(diff_out, diff)
        print(json.dumps(summary, ensure_ascii=False))
    else:
        print(json.dumps(diff, ensure_ascii=False, indent=2))
    return EXIT_OK


# --- publication (gardée) et état ----------------------------------------


def run_publish(
    config: Config,
    sheet: Path,
    *,
    dry_run: bool,
    force: bool,
    html_out: Path | None,
    stamp: str | None,
    call_tool: CallTool,
    now: str,
) -> int:
    """Feuille -> HTML -> Doc. `--dry-run` écrit le HTML et n'appelle rien.

    Une feuille sans section, ou une feuille vidée sans preuve de récolte, est
    refusée avant tout appel : publier remplacerait le Doc par un registre
    vide. Une feuille vidée *légitimement* (le mainteneur a répondu à tout)
    se publie, sur preuve de la récolte du Doc courant. Toute tentative est
    inscrite, même quand l'appel lève ; l'instant inscrit est celui de
    l'inscription (après le retour ou l'échec de l'appel), pas du lancement.
    """
    check_tool_allowed(TOOL_PUBLISH)
    try:
        sheet_text = sheet.read_text(encoding="utf-8-sig")
    except OSError as exc:
        raise OrganError(f"feuille illisible : {sheet}") from exc
    label = stamp if stamp is not None else default_stamp(now)
    page, counts = render_sheet_html(sheet_text, label)
    state = read_state(config.state_file)
    preuve = state.get("last_harvest_evidence")
    check_sheet_publishable(
        counts, evidence=preuve if isinstance(preuve, dict) else None
    )
    target = html_out if html_out is not None else config.state_dir / PREVIEW_FILENAME
    _write_text_atomic(target, page)
    allowed, reason = publish_verdict(state)
    summary: dict[str, Any] = {
        "mode": "dry-run" if dry_run else "publish",
        "sheet": str(sheet),
        "html_out": str(target),
        "bytes": len(page.encode("utf-8")),
        **counts,
        "guard": {"allowed": allowed, "reason": reason},
    }
    if dry_run:
        summary["called"] = False
        print(json.dumps(summary, ensure_ascii=False, indent=2))
        return EXIT_OK
    forced = force and not allowed
    if not allowed and not force:
        print(f"publication refusée : {reason}", file=sys.stderr)
        print(json.dumps(summary, ensure_ascii=False, indent=2), file=sys.stderr)
        return EXIT_REFUSED
    arguments = {
        "file_id": config.doc_id,
        "content": page,
        "source_format": "html",
        "mode": "replace",
        "user_google_email": config.account,
    }
    ok, error = False, ""
    try:
        result = call_tool(TOOL_PUBLISH, arguments)
        ok = not result.is_error and "successfully updated" in result.text.lower()
    except BaseException as exc:  # KeyboardInterrupt comprise : inscrite, puis relayée
        error = type(exc).__name__
        raise
    finally:
        # Toute tentative est inscrite : après un appel, le Doc est présumé régénéré
        # et la garde exigera une nouvelle récolte -- même si l'outil a échoué ou que
        # l'appel a levé. Seul le nom de l'exception est inscrit, jamais son texte
        # (il peut porter un jeton) ; l'instant est celui de l'inscription.
        record_event(
            config, "publish", clock(), html=str(target),
            sections=counts["sections"], questions=counts["questions"],
            forced=forced, ok=ok, error=error,
        )
    if not ok:
        raise _drive_failure(result)
    summary["called"] = True
    summary["forced"] = forced
    print(json.dumps(summary, ensure_ascii=False, indent=2))
    return EXIT_OK


def _body_from_docx(path: Path) -> str:
    """Le corps rendu d'un DOCX local : lecture seule, aucun réseau."""
    return document_body_html(docx_document(path.read_bytes()))


def _local_export(state: Mapping[str, Any]) -> Path | None:
    """Le dernier export local encore sur le disque, s'il y en a un.

    C'est la base d'un dry-run sans réseau : sans export local, le dry-run
    refuse au lieu d'appeler Drive.
    """
    recorded = state.get("last_export_out")
    if not recorded:
        return None
    path = Path(str(recorded))
    return path if path.is_file() else None


def run_insert_section(
    config: Config,
    section: Path,
    *,
    doc_id: str | None,
    dry_run: bool,
    force: bool,
    html_out: Path | None,
    title: str | None,
    from_docx: Path | None,
    allow_duplicate: bool,
    call_tool: CallTool,
    now: str,
) -> int:
    """Insère une section dans un Doc tiers, sans écraser le reste du document.

    La voie est celle que le jeton permet : le scope Drive ne couvre pas
    l'API Docs, donc l'organe n'insère pas dans le document en place -- il
    exporte le Doc, fusionne la section dans le corps exporté, puis
    republie le tout en mode remplacement (le contenu du Doc est donc
    préservé et réécrit à l'identique, plus la section).

    Six gardes, dans cet ordre :
    1. la garde « récolter avant écrire » : la republication écrase le Doc, donc
       elle exige une récolte postérieure à son dernier écritage, comme
       `publish` ;
    2. la garde d'**idempotence** : si la section est déjà dans le document
       exporté, l'insertion est refusée (exit 2) et rien n'est écrit -- un
       second lancement n'ajoute rien. `--allow-duplicate` passe outre,
       explicitement ;
    3. la garde de **révision** : le document est relu juste avant l'écriture
       et comparé à celui qui a servi de base ; s'il a bougé, l'insertion est
       refusée (révision périmée) et rien n'est écrit ;
    4. le corps exporté est comparé au corps réécrit : le document d'origine
       doit être retrouvé intact, bloc inséré retiré (comparaison de sections
       avant/après) ;
    5. un nouvel export après écriture doit contenir la section ET le même
       squelette de titres ;
    6. ce nouvel export doit porter la section **une seule fois** : le compte
       d'occurrences doit avoir augmenté d'exactement une unité.

    `--dry-run` n'écrit **rien** dans le Doc et n'appelle **rien** : il rend
    la fusion depuis un DOCX local -- celui de `--from-docx`, à défaut le
    dernier export enregistré dans l'état. Sans base locale, il refuse
    (exit 2) au lieu d'appeler le réseau.

    Deux limites, énoncées plutôt que masquées : l'export DOCX aplatit les
    onglets d'un Doc, donc l'organe ne peut ni viser ni vérifier un onglet
    précis -- il fusionne en fin de document ; et la protection **atomique**
    par révision (`writeControl.requiredRevisionId`) appartient à l'API Docs,
    hors du scope Drive de l'organe : la garde 3 relit et compare, elle ne
    verrouille pas le Doc.
    """
    check_tool_allowed(TOOL_EXPORT)
    check_tool_allowed(TOOL_PUBLISH)
    try:
        section_markdown = section.read_text(encoding="utf-8-sig")
    except OSError as exc:
        raise OrganError(f"section illisible : {section}") from exc
    section_html = render_section_html(section_markdown, title or "")

    if from_docx is not None and not dry_run:
        raise OrganError(
            "--from-docx est réservé au dry-run : une écriture relit le Doc courant"
        )

    target_doc_id = (doc_id or config.doc_id).strip()
    if not target_doc_id:
        raise OrganError("aucun Doc cible : `--doc-id` ou la configuration")
    if any(ch.isspace() for ch in target_doc_id):
        raise OrganError("l'id du Doc cible contient un espace")

    state = read_state(config.state_file)
    allowed, reason = publish_verdict(state)
    if not dry_run and not allowed and not force:
        print(f"insertion refusée : {reason}", file=sys.stderr)
        return EXIT_REFUSED
    forced = force and not allowed

    export_arguments = {
        "file_id": target_doc_id,
        "export_format": "docx",
        "user_google_email": config.account,
    }

    # --- la base : le document de référence -------------------------------
    # Le dry-run ne joint pas le réseau : sa base est un DOCX local.
    if from_docx is not None:
        base_body = _body_from_docx(from_docx)
        base_source = str(from_docx)
    elif dry_run:
        local = _local_export(state)
        if local is None:
            print(
                "dry-run refusé : aucune base locale disponible "
                "(--from-docx <docx>, ou un export enregistré dans l'état)",
                file=sys.stderr,
            )
            return EXIT_REFUSED
        base_body = _body_from_docx(local)
        base_source = str(local)
    else:
        result = call_tool(TOOL_EXPORT, export_arguments)
        if result.is_error:
            raise _drive_failure(result)
        source = saved_attachment_path(result.text)
        base_body = document_body_html(docx_document(source.read_bytes()))
        base_source = str(source)

    # --- garde d'idempotence ----------------------------------------------
    occurrences = count_section_occurrences(base_body, section_html)
    if occurrences and not allow_duplicate:
        print(
            "insertion refusée : la section est déjà présente "
            f"({occurrences} occurrence(s)) dans le document exporté ; "
            "rien n'est écrit",
            file=sys.stderr,
        )
        return EXIT_REFUSED

    outline_before = document_outline(base_body)
    merged = insert_section_html(base_body, section_html)
    outline_after = document_outline(merged)
    check_insert_preserves_document(outline_before, outline_after, section_html)

    preview = html_out if html_out is not None else config.state_dir / PREVIEW_FILENAME
    _write_text_atomic(preview, merged)
    revision = hashlib.sha256(base_body.encode("utf-8")).hexdigest()
    summary: dict[str, Any] = {
        "mode": "dry-run" if dry_run else "insert-section",
        "section": str(section),
        "doc_id_configured": True,
        "html_out": str(preview),
        "bytes": len(merged.encode("utf-8")),
        "sections_before": len(outline_before),
        "sections_after": len(outline_after),
        "inserted": True,
        "revision": revision,
        "occurrences_before": occurrences,
        "base": base_source,
        "guard": {"allowed": allowed, "reason": reason},
    }
    if dry_run:
        summary["called"] = False
        summary["network"] = False
        print(json.dumps(summary, ensure_ascii=False, indent=2))
        return EXIT_OK

    # --- garde de révision : le Doc a-t-il bougé depuis la lecture ? -------
    check = call_tool(TOOL_EXPORT, export_arguments)
    if check.is_error:
        raise _drive_failure(check)
    check_body = document_body_html(
        docx_document(saved_attachment_path(check.text).read_bytes())
    )
    if check_body != base_body:
        reread = hashlib.sha256(check_body.encode("utf-8")).hexdigest()
        print(
            "insertion refusée : le Doc a changé entre la lecture et l'écriture "
            f"(révision périmée : base {revision[:12]}, relu {reread[:12]}) ; "
            "rien n'est écrit",
            file=sys.stderr,
        )
        return EXIT_REFUSED

    publish_arguments = {
        "file_id": target_doc_id,
        "content": merged,
        "source_format": "html",
        "mode": "replace",
        "user_google_email": config.account,
    }
    ok, error = False, ""
    try:
        published = call_tool(TOOL_PUBLISH, publish_arguments)
        ok = not published.is_error and "successfully updated" in published.text.lower()
    except BaseException as exc:  # KeyboardInterrupt comprise : inscrite, puis relayée
        error = type(exc).__name__
        raise
    finally:
        record_event(
            config, "insert_section", clock(), html=str(preview),
            sections_before=len(outline_before), sections_after=len(outline_after),
            revision=revision, occurrences=occurrences,
            forced=forced, ok=ok, error=error,
        )
    if not ok:
        raise _drive_failure(published)

    # Vérification après écriture : un nouvel export doit porter la section une
    # seule fois, et le même squelette de titres.
    after = call_tool(TOOL_EXPORT, export_arguments)
    if after.is_error:
        raise _drive_failure(after)
    after_source = saved_attachment_path(after.text)
    after_xml = docx_document(after_source.read_bytes())
    body_after = document_body_html(after_xml)
    if not section_presence(body_after, section_html):
        raise OrganError(
            "insertion non vérifiée : la section n'apparaît pas dans le nouvel export"
        )
    final_occurrences = count_section_occurrences(body_after, section_html)
    if final_occurrences != occurrences + 1:
        raise OrganError(
            "insertion non vérifiée : la section apparaît "
            f"{final_occurrences} fois dans le nouvel export "
            f"(attendu {occurrences + 1})"
        )
    outline_final = document_outline(body_after)
    check_insert_preserves_document(outline_before, outline_final, section_html)
    # L'événement d'écriture ne dit pas que linsertion a été vérifiée : un
    # second événement porte la vérification, pour que l'état ne mente pas.
    record_event(config, "insert_section_verified", clock(), verified=True)
    summary["called"] = True
    summary["verified"] = True
    summary["occurrences_after"] = final_occurrences
    print(json.dumps(summary, ensure_ascii=False, indent=2))
    return EXIT_OK


def run_status(config: Config) -> int:
    """Dernier export, dernière récolte, dernière publication -- et le verdict de la garde.

    Aucune valeur de configuration n'est imprimée : seulement qu'elle est posée.
    """
    state = read_state(config.state_file)
    allowed, reason = publish_verdict(state)
    report = {
        "config_file": str(config.path) if config.path else None,
        "state_file": str(config.state_file),
        "account_configured": bool(config.account),
        "doc_id_configured": bool(config.doc_id),
        "folder_id_configured": bool(config.folder_id),
        "last_export_at": state.get("last_export_at"),
        "last_harvest_at": state.get("last_harvest_at"),
        "last_publish_at": state.get("last_publish_at"),
        "publish_guard": {"allowed": allowed, "reason": reason},
    }
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return EXIT_OK


# --- CLI -----------------------------------------------------------------


def build_parser() -> argparse.ArgumentParser:
    shared = argparse.ArgumentParser(add_help=False)
    shared.add_argument(
        "--config",
        default=argparse.SUPPRESS,
        metavar="JSON",
        help="fichier de configuration local, hors dépôt "
        "(défaut : %%LOCALAPPDATA%%/CoursIA/maintainer_doc/config.json)",
    )
    parser = argparse.ArgumentParser(
        prog="maintainer_doc.py",
        description="Google Doc du mainteneur : export, récolte, publication gardée.",
        parents=[shared],
    )
    sub = parser.add_subparsers(dest="command", required=True)

    export = sub.add_parser("export", parents=[shared], help="export DOCX du Doc (lecture)")
    export.add_argument("--out", required=True, help="chemin du DOCX écrit")

    harvest = sub.add_parser(
        "harvest", parents=[shared], help="récolter les réponses d'un DOCX (hors réseau)"
    )
    harvest.add_argument("docx")
    harvest.add_argument("--out", required=True, help="JSONL des réponses")
    harvest.add_argument("--previous", help="récolte précédente (JSONL) : rend le diff")
    harvest.add_argument("--diff-out", help="écrire le diff dans ce fichier plutôt que sur stdout")

    publish = sub.add_parser("publish", parents=[shared], help="publier la feuille dans le Doc")
    publish.add_argument("--sheet", required=True, help="feuille Markdown (la source)")
    publish.add_argument("--dry-run", action="store_true", help="écrire le HTML, n'appeler rien")
    publish.add_argument(
        "--force", action="store_true", help="passer outre la garde, explicitement"
    )
    publish.add_argument("--html-out", help="chemin du HTML écrit")
    publish.add_argument("--stamp", help="mention de mise à jour, en tête du Doc")

    insert = sub.add_parser(
        "insert-section", parents=[shared],
        help="insérer une section dans un Doc tiers, sans écraser le reste",
    )
    insert.add_argument("--section", required=True, help="section Markdown à insérer")
    insert.add_argument(
        "--doc-id",
        help="id du Doc cible (par défaut : celui de la configuration)",
    )
    insert.add_argument("--title", help="titre de la section (défaut : son `## `)")
    insert.add_argument(
        "--dry-run", action="store_true", help="écrire le HTML fusionné, n'appeler rien"
    )
    insert.add_argument(
        "--from-docx",
        help="DOCX local servant de base au dry-run (dry-run sans réseau)",
    )
    insert.add_argument(
        "--allow-duplicate",
        action="store_true",
        help="accepter l'insertion d'une section déjà présente dans le Doc",
    )
    insert.add_argument(
        "--force", action="store_true", help="passer outre la garde, explicitement"
    )
    insert.add_argument("--html-out", help="chemin du HTML écrit")

    sub.add_parser("status", parents=[shared], help="dernier export, récolte, publication")
    return parser


def main(
    argv: list[str] | None = None,
    *,
    call_tool: CallTool | None = None,
    environ: Mapping[str, str] | None = None,
) -> int:
    args = build_parser().parse_args(argv)
    try:
        config = load_config(getattr(args, "config", None), environ)
        caller: CallTool = call_tool or (
            lambda tool, arguments: call_drive_tool(tool, arguments, config, environ)
        )
        now = clock()
        if args.command == "export":
            return run_export(config, Path(args.out), caller, now)
        if args.command == "harvest":
            return run_harvest(
                config, Path(args.docx), Path(args.out),
                Path(args.previous) if args.previous else None,
                Path(args.diff_out) if args.diff_out else None,
                now,
            )
        if args.command == "publish":
            return run_publish(
                config, Path(args.sheet),
                dry_run=args.dry_run, force=args.force,
                html_out=Path(args.html_out) if args.html_out else None,
                stamp=args.stamp, call_tool=caller, now=now,
            )
        if args.command == "insert-section":
            return run_insert_section(
                config, Path(args.section),
                doc_id=getattr(args, "doc_id", None),
                dry_run=args.dry_run, force=args.force,
                html_out=Path(args.html_out) if args.html_out else None,
                title=getattr(args, "title", None),
                from_docx=Path(args.from_docx) if args.from_docx else None,
                allow_duplicate=args.allow_duplicate,
                call_tool=caller, now=now,
            )
        return run_status(config)
    except OrganError as exc:
        print(f"maintainer_doc: {exc}", file=sys.stderr)
        return EXIT_ERROR


if __name__ == "__main__":  # pragma: no cover
    sys.exit(main())

