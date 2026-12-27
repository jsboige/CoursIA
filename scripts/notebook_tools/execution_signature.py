"""Signature d'execution d'un carnet -- equivalent du tampon papermill cote .NET Interactive.

Le tampon `metadata.papermill` (cote Python) porte, pour chaque execution, la trace
rejouable de l'execution : noyau, horodatage, versions d'outillage, chemin d'entree.
Un carnet `.NET Interactive` n'a pas d'equivalent : ses cellules portent un
`execution_count`, mais rien ne dit *avec quel outillage* elles ont ete executees, ni
*si leur source a ete editee depuis*.

Ce module introduit une signature portable, stockee sous
`metadata.execution_signature`, qui repond a ces questions :

- **quel noyau a produit les sorties commitees** (nom, libelle) et **quand**
  (horodatage UTC normalise `YYYY-MM-DDTHH:MM:SSZ`) ;
- **quel outillage .NET** equipait la machine de tamponnage, dans le champ
  explicitement .NET `dotnet_tool_versions`. Ce champ ne decrit pas
  l'environnement d'un noyau Python et ne doit pas etre lu comme le producteur
  de ses sorties ;
- **la source et les sorties sont-elles toujours celles attestees** (empreintes
  SHA-256 des cellules code -- en schema 2, toutes les cellules code avec leur
  etat d'execution -- et de leurs sorties, recalculees a chaque verification) ;
- **pourquoi cette execution est-elle attestee** (raison explicite, fournie au tampon).

Les signatures **schema 1** (sans raison) restent verifiables : leur empreinte de
source est l'empreinte historique, calculee sur les seules cellules executees.

La signature est **opt-in** : seuls les carnets qui en portent une sont verifies par
la ligne de garde. Aucun carnet existant n'est donc rendu rouge par l'introduction
de l'organe.

La signature est un **temoignage d'execution**, pas une sortie de cellule : elle vit
dans les metadonnees du carnet, comme `metadata.papermill`, et n'altere aucune sortie.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

SIGNATURE_KEY = "execution_signature"
SCHEMA_VERSION = 2
LEGACY_SCHEMA_VERSION = 1

#: Codes de constat produits par :func:`verify`.
SIGNATURE_ABSENTE = "SIGNATURE_ABSENTE"
SIGNATURE_PERIMEE = "SIGNATURE_PERIMEE"
CELLULE_NON_EXECUTEE = "CELLULE_NON_EXECUTEE"
COMPTES_INCOHERENTS = "COMPTES_INCOHERENTS"
KERNEL_INCOHERENT = "KERNEL_INCOHERENT"
OUTPUTS_PERIMEES = "OUTPUTS_PERIMEES"
SIGNATURE_ILLISIBLE = "SIGNATURE_ILLISIBLE"


def code_cells(notebook: dict) -> list[dict]:
    """Renvoie les cellules de code du carnet, dans l'ordre du fichier."""
    return [c for c in notebook.get("cells", []) if c.get("cell_type") == "code"]


def executed_code_cells(notebook: dict) -> list[dict]:
    """Renvoie les cellules de code portees par une execution (`execution_count` non nul)."""
    return [c for c in code_cells(notebook) if c.get("execution_count") is not None]


def legacy_source_digest(notebook: dict) -> str:
    """Empreinte SHA-256 historique (schema 1) : cellules **executees** seulement.

    Le rang de la cellule est inclus : deplacer une cellule sans modifier son source
    change l'ordre d'execution, donc le resultat.

    Cette fonction est conservee telle quelle : les signatures schema 1 deja
    ecrites portent le `source_digest` qu'elle calcule, et doivent rester
    verifiables. Ne pas modifier son algorithme sans casser ces signatures.
    """
    h = hashlib.sha256()
    for index, cell in enumerate(executed_code_cells(notebook)):
        source = cell.get("source")
        text = "".join(source) if isinstance(source, list) else str(source or "")
        h.update(str(index).encode("utf-8"))
        h.update(b"\x00")
        h.update(text.encode("utf-8"))
        h.update(b"\x00")
    return "sha256:" + h.hexdigest()


def source_digest(notebook: dict) -> str:
    """Empreinte SHA-256 des cellules code du schema 2 (source + etat + rang).

    **Toutes** les cellules code entrent dans l'empreinte, executees ou non :
    editer le source d'une cellule non executee change ce qu'une execution
    produirait, donc l'attestation est perimee. Le marqueur d'etat
    (`executed`/`unexecuted`) est inclus pour qu'un basculement d'etat change
    aussi l'empreinte, et le rang parmi les cellules code pour qu'un
    deplacement de cellule soit detecte.
    """
    h = hashlib.sha256()
    for index, cell in enumerate(code_cells(notebook)):
        source = cell.get("source")
        text = "".join(source) if isinstance(source, list) else str(source or "")
        state = b"executed" if cell.get("execution_count") is not None else b"unexecuted"
        h.update(str(index).encode("utf-8"))
        h.update(b"\x00")
        h.update(state)
        h.update(b"\x00")
        h.update(text.encode("utf-8"))
        h.update(b"\x00")
    return "sha256:" + h.hexdigest()


def outputs_digest(notebook: dict) -> str:
    """Empreinte SHA-256 des compteurs et sorties des cellules de code.

    La sérialisation canonique conserve les données riches (texte, images, erreurs
    et sorties structurées) et l'ordre des cellules. Une modification de sortie
    est donc détectée même si le nombre de sorties reste identique.
    """
    h = hashlib.sha256()
    for index, cell in enumerate(code_cells(notebook)):
        evidence = json.dumps(
            [cell.get("execution_count"), cell.get("outputs", [])],
            sort_keys=True,
            ensure_ascii=False,
            separators=(",", ":"),
        )
        h.update(str(index).encode("utf-8"))
        h.update(b"\x00")
        h.update(evidence.encode("utf-8"))
        h.update(b"\x00")
    return "sha256:" + h.hexdigest()


def kernel_of(notebook: dict) -> dict:
    """Nom et libelle du noyau demande par le carnet."""
    spec = (notebook.get("metadata") or {}).get("kernelspec") or {}
    return {
        "name": spec.get("name") or "",
        "display_name": spec.get("display_name") or "",
    }


def normalize_utc_timestamp(value: str) -> str:
    """Normalise un horodatage ISO-8601 en UTC `YYYY-MM-DDTHH:MM:SSZ`.

    Accepte `Z`, les decalages explicites (`+00:00`, `+02:00`, ...) et les
    fractions de seconde -- Papermill ecrit par exemple
    `2026-12-14T11:19:56.761811+00:00`. Convertit en UTC et tronque a la seconde.

    Refuse (``ValueError``) un horodatage illisible ou **sans fuseau horaire** :
    deviner le fuseau d'un carnet execute ailleurs produirait une attestation
    fausse.
    """
    if not isinstance(value, str) or not value.strip():
        raise ValueError("horodatage d'execution absent ou non textuel (ISO-8601 attendu)")
    text = value.strip()
    candidate = text[:-1] + "+00:00" if text.endswith(("Z", "z")) else text
    try:
        parsed = datetime.fromisoformat(candidate)
    except ValueError as exc:
        raise ValueError(
            f"horodatage illisible : {value!r} "
            "(attendu ISO-8601 avec fuseau, ex: 2026-12-14T11:19:56Z)"
        ) from exc
    if parsed.tzinfo is None:
        raise ValueError(
            f"horodatage sans fuseau horaire : {value!r} "
            "(le fuseau est obligatoire, ex: 2026-12-14T11:19:56Z)"
        )
    return parsed.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def measure_dotnet_tool_versions() -> dict:
    """Mesure les versions de l'outillage **.NET** disponibles sur la machine.

    La mesure est **best effort** : un outillage absent donne `None` plutot qu'une
    erreur -- la signature reste valide, elle porte simplement moins d'information.

    Ce releve ne decrit que l'outillage .NET de la machine de tamponnage : il ne
    dit rien de l'environnement d'un noyau Python et ne doit pas etre lu comme le
    producteur de ses sorties. Le CLI ne l'execute donc que pour un carnet .NET.
    """
    versions: dict[str, Any] = {}

    def _run(argv: list[str]) -> str | None:
        try:
            out = subprocess.run(
                argv,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=60,
            )
        except (OSError, subprocess.SubprocessError):
            return None
        if out.returncode != 0:
            return None
        return out.stdout.strip() or None

    versions["dotnet_sdk"] = _run(["dotnet", "--version"])
    tools = _run(["dotnet", "tool", "list", "--global"]) or ""
    for line in tools.splitlines():
        parts = line.split()
        if len(parts) >= 2 and parts[0] == "microsoft.dotnet-interactive":
            versions["dotnet_interactive"] = parts[1]
            break
    versions.setdefault("dotnet_interactive", None)
    return versions


def compute_signature(
    notebook: dict,
    dotnet_tool_versions: dict | None = None,
    executed_at: str | None = None,
    reason: str | None = None,
) -> dict:
    """Calcule la signature d'execution du carnet fourni.

    La signature schema 2 ajoute une empreinte des sorties et une raison obligatoire.
    Sans raison, l'API conserve le schema 1 pour les tests et anciens appelants ; le
    CLI de production exige toujours `--reason` pour créer une nouvelle attestation.
    Les versions d'outillage .NET sont mesurees par l'appelant (voir
    :func:`measure_dotnet_tool_versions`) et consignees dans le champ explicitement
    .NET `dotnet_tool_versions`.

    `executed_at` porte l'instant de l'execution attestee. Il est accepte en
    ISO-8601 avec fuseau explicite (fractions de seconde comprises) et **normalise**
    en UTC `YYYY-MM-DDTHH:MM:SSZ` ; un horodatage illisible ou sans fuseau leve
    ``ValueError`` (voir :func:`normalize_utc_timestamp`). Sans valeur, c'est
    l'instant courant.

    L'empreinte de source suit le schema : schema 1 garde l'empreinte historique
    (cellules executees seulement), le schema 2 couvre toutes les cellules code
    avec leur etat d'execution.
    """
    executed = executed_code_cells(notebook)
    normalized_reason = reason.strip() if isinstance(reason, str) else ""
    schema = SCHEMA_VERSION if normalized_reason else LEGACY_SCHEMA_VERSION
    normalized_executed_at = (
        normalize_utc_timestamp(executed_at)
        if executed_at
        else datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    )
    digest = source_digest if schema == SCHEMA_VERSION else legacy_source_digest
    signature = {
        "schema": schema,
        "kernel": kernel_of(notebook),
        "executed_at": normalized_executed_at,
        "dotnet_tool_versions": dict(dotnet_tool_versions or {}),
        "executed_cells": len(executed),
        "source_digest": digest(notebook),
    }
    if normalized_reason:
        signature["reason"] = normalized_reason
        signature["outputs_digest"] = outputs_digest(notebook)
    return signature


def stamp(
    notebook: dict,
    dotnet_tool_versions: dict | None = None,
    executed_at: str | None = None,
    reason: str | None = None,
) -> dict:
    """Ecrit la signature dans les metadonnees du carnet et la renvoie."""
    metadata = notebook.setdefault("metadata", {})
    signature = compute_signature(notebook, dotnet_tool_versions, executed_at, reason)
    metadata[SIGNATURE_KEY] = signature
    return signature


def read_signature(notebook: dict) -> dict | None:
    """Lit la signature portee par le carnet, ou ``None``."""
    signature = (notebook.get("metadata") or {}).get(SIGNATURE_KEY)
    return signature if isinstance(signature, dict) else None


def verify(notebook: dict, require_signature: bool = True) -> list[dict]:
    """Verifie la signature d'un carnet et renvoie la liste des constats.

    Constats produits :

    - ``SIGNATURE_ABSENTE`` : le carnet ne porte aucune signature et l'exigence est
      posee ;
    - ``SIGNATURE_ILLISIBLE`` : la signature est presente mais mal formee ;
    - ``SIGNATURE_PERIMEE`` : la source des cellules code a change depuis
      l'execution atteste (le temoin negatif de l'organe). En schema 2, toutes
      les cellules code comptent, executees ou non, avec leur etat d'execution ;
      en schema 1, l'empreinte historique ne couvre que les cellules executees ;
    - ``CELLULE_NON_EXECUTEE`` : une cellule code n'a pas ete executee ;
    - ``COMPTES_INCOHERENTS`` : le nombre de cellules executees ne correspond plus ;
    - ``KERNEL_INCOHERENT`` : le noyau demande a change depuis l'execution atteste.
    """
    findings: list[dict] = []
    signature = read_signature(notebook)

    if signature is None:
        if require_signature:
            findings.append({"code": SIGNATURE_ABSENTE, "detail": "aucune signature dans metadata"})
        return findings

    schema = signature.get("schema")
    if schema not in (LEGACY_SCHEMA_VERSION, SCHEMA_VERSION):
        findings.append({
            "code": SIGNATURE_ILLISIBLE,
            "detail": f"schema {schema!r} inconnu (attendus {LEGACY_SCHEMA_VERSION} ou {SCHEMA_VERSION})",
        })
        return findings

    digest = source_digest if schema == SCHEMA_VERSION else legacy_source_digest
    expected_digest = digest(notebook)
    if signature.get("source_digest") != expected_digest:
        findings.append({
            "code": SIGNATURE_PERIMEE,
            "detail": f"source attestee {signature.get('source_digest')} != source actuelle {expected_digest}",
        })

    executed = executed_code_cells(notebook)
    if signature.get("executed_cells") != len(executed):
        findings.append({
            "code": COMPTES_INCOHERENTS,
            "detail": f"signature {signature.get('executed_cells')} cellules executees, carnet {len(executed)}",
        })

    unexecuted = [
        index for index, cell in enumerate(code_cells(notebook))
        if cell.get("execution_count") is None
    ]
    if unexecuted:
        findings.append({
            "code": CELLULE_NON_EXECUTEE,
            "detail": f"cellules code sans execution_count : {unexecuted}",
        })

    if signature.get("kernel") != kernel_of(notebook):
        findings.append({
            "code": KERNEL_INCOHERENT,
            "detail": f"signature {signature.get('kernel')} != carnet {kernel_of(notebook)}",
        })

    if schema == SCHEMA_VERSION:
        reason = signature.get("reason")
        if not isinstance(reason, str) or not reason.strip():
            findings.append({
                "code": SIGNATURE_ILLISIBLE,
                "detail": "raison d'attestation absente ou vide",
            })
        expected_outputs = outputs_digest(notebook)
        if signature.get("outputs_digest") != expected_outputs:
            findings.append({
                "code": OUTPUTS_PERIMEES,
                "detail": f"sorties attestees {signature.get('outputs_digest')} != sorties actuelles {expected_outputs}",
            })

    return findings


def load_notebook(path: str | Path) -> dict:
    """Charge un carnet depuis le disque."""
    with open(path, "r", encoding="utf-8") as handle:
        return json.load(handle)


def save_notebook(path: str | Path, notebook: dict) -> None:
    """Ecrit un carnet sur le disque, en preservant l'indentation du depot (1 espace)."""
    with open(path, "w", encoding="utf-8", newline="\n") as handle:
        json.dump(notebook, handle, ensure_ascii=False, indent=1)
        handle.write("\n")
