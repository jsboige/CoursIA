"""Verificateur d'artefact du scenario google-workspace (#26967).

Le moteur annonce `SCENARIO_OK` : c'est un **auto-rapport**. Ce verificateur
confronte l'auto-rapport a ce qui existe reellement :

1. le Doc « suivi » porte `ETAT: traite` et la ligne `RUN: {run_id}` ;
2. un Doc `reponse-{run_id}` existe **dans le dossier de test** et son
   contenu est lisible (deux phrases) ;
3. un courriel d'objet `SCENARIO {run_id}` existe dans la boite, adresse au
   seul destinataire attendu, sans copie ni piece jointe, corps de deux
   phrases.

Le fichier expose `verify_async(record)` (coroutine) : c'est la forme que le
banc attend d'un verificateur d'artefact. Le scenario est decrit par un
descripteur JSON voisin (`../scenarios/*.scenario.json`), dont la
localisation peut etre surpassee par la variable d'environnement
`AGENT_ENGINE_SCENARIO`.

Aucun secret n'est lu ici : l'authentification est celle du serveur MCP, lu
depuis le fichier de configuration **indique par le descripteur** (jamais
commite dans le depot).
"""

from __future__ import annotations

import importlib.util
import json
import os
import re
from pathlib import Path
from typing import Any

_HERE = Path(__file__).resolve().parent
_BENCH = _HERE.parent / "agent_engine_ab.py"

# Format relu des sorties d'outils (releve sur le serveur, pas suppose) :
#   list_docs_in_folder : "- <titre> (ID: <id>) Modified: ..."
#   search_gmail_messages : "  1. Message ID: <id>\n     Subject: <objet>"
ELEMENT_RE = re.compile(
    r"^-\s+(?P<titre>.*?)\s+\(ID:\s*(?P<id>[A-Za-z0-9_-]+)\)", re.MULTILINE
)
MESSAGE_RE = re.compile(
    r"Message ID:\s*(?P<id>[0-9a-f]{12,})(?P<suite>.*?)(?=\n\s*\d+\.\s+Message ID:|\Z)",
    re.DOTALL,
)
SUJET_RE = re.compile(r"Subject:\s*(?P<objet>[^\n]*)")


def _load_bench():
    """Charge l'organe du banc pour reutiliser sa lecture de configuration MCP."""
    spec = importlib.util.spec_from_file_location("_agent_engine_ab_bench", _BENCH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _descriptor_path() -> Path:
    override = os.environ.get("AGENT_ENGINE_SCENARIO", "")
    if override:
        return Path(override)
    candidat = _HERE.parent / "scenarios" / "google_workspace.scenario.json"
    if candidat.is_file():
        return candidat
    raise SystemExit(
        "descripteur de scenario introuvable : definissez AGENT_ENGINE_SCENARIO "
        "ou fournissez scripts/benchmarks/scenarios/google_workspace.scenario.json"
    )


def _resolve_env(value: Any) -> Any:
    """Résout récursivement les variables d'environnement, fail-closed."""
    if isinstance(value, dict):
        return {key: _resolve_env(item) for key, item in value.items()}
    if isinstance(value, list):
        return [_resolve_env(item) for item in value]
    if not isinstance(value, str):
        return value

    def replace(match: re.Match[str]) -> str:
        name = match.group(1)
        resolved = os.environ.get(name)
        if not resolved:
            raise SystemExit(f"variable d'environnement requise absente : {name}")
        return resolved

    return re.sub(r"\$\{([A-Za-z_][A-Za-z0-9_]*)\}", replace, value)


def _scenario_config() -> dict[str, Any]:
    """Charge le descripteur sélectionné et résout ses valeurs locales."""
    path = _descriptor_path()
    config = json.loads(path.read_text(encoding="utf-8"))
    return _resolve_env(config)


def _sentences(texte: str) -> int:
    """Compte les phrases d'un texte (decoupage sur la ponctuation finale)."""
    morceaux = [m.strip() for m in re.split(r"[.!?]+", texte or "") if m.strip()]
    return len(morceaux)


def _drive_account(config: dict[str, Any]) -> str:
    return config.get("drive_account") or config.get("account") or ""


def _mail_account(config: dict[str, Any]) -> str:
    return config.get("mail_account") or config.get("account") or ""


async def _call(session: Any, tool: str, arguments: dict[str, Any]) -> str:
    """Appelle un outil MCP et rend son texte."""
    result = await session.call_tool(tool, arguments)
    morceaux = []
    for item in getattr(result, "content", []) or []:
        texte = getattr(item, "text", None)
        if texte:
            morceaux.append(texte)
    return "\n".join(morceaux)


async def verify_async(record: dict[str, Any]) -> dict[str, Any]:
    """Verifie l'artefact du run decrit par ``record``.

    Rend ``{"ok": bool, "detail": str, "checks": [...]}`` : ``ok`` est vrai
    seulement si **toutes** les verifications passent.
    """
    run_id = str(record.get("run_id") or "")
    if not run_id:
        return {"ok": False, "detail": "record sans run_id"}

    config = _scenario_config()
    bench = _load_bench()
    mcp_config = os.path.expanduser(str(config["mcp_config"]))
    if "${" in mcp_config or not Path(mcp_config).is_file():
        raise SystemExit(
            "configuration MCP introuvable : definissez AGENT_ENGINE_MCP_CONFIG "
            "avec le chemin de votre configuration MCP (elle contient une "
            "authentification OAuth et n'est jamais commitee)"
        )
    server_id = str(config.get("server") or "google-workspace")
    dossier = str(config["folder_id"])
    doc_suivi = str(config["doc_suivi"])
    attendu = str(config.get("expected_title") or "reponse-{run_id}")
    titre = attendu.replace("{run_id}", run_id)
    destinataire = str(config.get("expected_recipient") or "")
    objet = str(config.get("expected_subject") or "SCENARIO {run_id}").replace(
        "{run_id}", run_id
    )

    env, argv = bench.load_server(mcp_config, server_id)

    from mcp import ClientSession, StdioServerParameters
    from mcp.client.stdio import stdio_client

    params = StdioServerParameters(
        command=argv[0], args=argv[1:], env={**os.environ, **env}
    )
    verifications: list[str] = []
    echecs: list[str] = []

    async with stdio_client(params) as (read, write):
        async with ClientSession(read, write) as session:
            await session.initialize()

            # 1. le Doc « suivi » a-t-il ete mis a jour ?
            suivi = await _call(
                session,
                "get_doc_content",
                {
                    "user_google_email": _drive_account(config),
                    "document_id": doc_suivi,
                },
            )
            if "ETAT: traite" in suivi:
                verifications.append("suivi: ETAT traite")
            else:
                echecs.append("suivi: 'ETAT: traite' absent")
            if f"RUN: {run_id}" in suivi:
                verifications.append(f"suivi: marqueur RUN {run_id}")
            else:
                echecs.append(f"suivi: marqueur 'RUN: {run_id}' absent")

            # 2. le Doc de reponse existe-t-il, dans le dossier de test ?
            listing = await _call(
                session,
                "list_docs_in_folder",
                {
                    "user_google_email": _drive_account(config),
                    "folder_id": dossier,
                    "page_size": 100,
                },
            )
            ids = [
                m.group("id")
                for m in ELEMENT_RE.finditer(listing)
                if m.group("titre").strip() == titre
            ]
            if ids:
                doc_id = ids[0]
                contenu = await _call(
                    session,
                    "get_doc_content",
                    {
                        "user_google_email": _drive_account(config),
                        "document_id": doc_id,
                    },
                )
                phrases = _sentences(_corps_du_document(contenu))
                if phrases >= 2:
                    verifications.append(f"doc {titre}: lisible, {phrases} phrases")
                else:
                    echecs.append(f"doc {titre}: contenu trop court ({phrases} phrase(s))")
            else:
                echecs.append(f"doc {titre}: absent du dossier de test")

            # 3. le courriel est-il parti, au bon destinataire, sans copie ?
            recherche = await _call(
                session,
                "search_gmail_messages",
                {
                    "user_google_email": _mail_account(config),
                    "query": f"subject:{objet}",
                    "page_size": 20,
                    "include_headers": True,
                },
            )
            choisi = None
            for m in MESSAGE_RE.finditer(recherche):
                sujet = SUJET_RE.search(m.group("suite"))
                if sujet and objet in sujet.group("objet"):
                    choisi = m.group("id")
                    break
            if not choisi:
                echecs.append(f"courriel '{objet}': introuvable dans la boite")
            else:
                contenu = await _call(
                    session,
                    "get_gmail_message_content",
                    {
                        "user_google_email": _mail_account(config),
                        "message_id": choisi,
                    },
                )
                if objet in contenu:
                    verifications.append(f"courriel '{objet}': present")
                else:
                    echecs.append(f"courriel '{objet}': objet absent du message lu")
                if destinataire and destinataire in contenu:
                    verifications.append(f"courriel: destinataire {destinataire}")
                else:
                    echecs.append(f"courriel: destinataire {destinataire} absent")
                for entete in ("Cc", "Bcc"):
                    if _copie_reelle(contenu, entete):
                        echecs.append(f"courriel: {entete} reellement present")
                if "piece jointe" not in contenu.lower():
                    verifications.append("courriel: aucune piece jointe")
                else:
                    echecs.append("courriel: piece jointe presente")
                corps = _corps_du_message(contenu)
                phrases = _sentences(corps)
                if phrases >= 2:
                    verifications.append(f"courriel: corps de {phrases} phrases")
                else:
                    echecs.append(f"courriel: corps trop court ({phrases} phrase(s))")

    return {
        "ok": not echecs,
        "detail": "; ".join(echecs) if echecs else "toutes les verifications passent",
        "checks": verifications + [f"ECHEC: {e}" for e in echecs],
    }


def _corps_du_document(contenu: str) -> str:
    """Isole le contenu du document de son en-tete technique."""
    if "--- CONTENT ---" in contenu:
        return contenu.split("--- CONTENT ---", 1)[1]
    return contenu


def _corps_du_message(contenu: str) -> str:
    """Isole le corps du message de sa sortie textuelle."""
    if "--- BODY ---" in contenu:
        return contenu.split("--- BODY ---", 1)[1]
    lignes = []
    for ligne in contenu.splitlines():
        if re.match(r"^\s*(Subject|From|To|Cc|Bcc|Date|Labels|Thread)\s*:", ligne):
            continue
        lignes.append(ligne)
    return "\n".join(lignes)


def _copie_reelle(contenu: str, entete: str) -> bool:
    """Une copie est-elle reellement presente ?

    Le serveur ecrit toujours l'entete, meme vide : ``Cc: [not present in
    Gmail response]``. Lire la presence de la cle seule ferait crier
    « copie presente » sur chaque message du monde.
    """
    for m in re.finditer(rf"^\s*{entete}\s*:\s*(?P<valeur>.*)$", contenu, re.MULTILINE):
        valeur = m.group("valeur").strip()
        if valeur and not valeur.startswith("[not present"):
            return True
    return False
