#!/usr/bin/env python3
"""Ronde de détection des changements dans des dossiers Drive (#34393, pli 3 de #32850).

La ronde observe uniquement les enfants directs des dossiers configurés. Elle
ne télécharge aucun contenu et ne modifie rien sur Drive. Le client est
injectable ; les tests n'emploient que des métadonnées synthétiques.

La première ronde crée un état local de référence. Les suivantes signalent les
ajouts, modifications, déplacements entre dossiers surveillés et retraits. Une
lecture incomplète ne remplace jamais l'état précédent. Le fichier d'état est
refusé s'il se trouve dans le dépôt, afin qu'il ne puisse pas être commité par
accident.

Configuration (variables d'environnement uniquement) :
  RECETTE_DRIVE_FOLDER_IDS  identifiants des dossiers, séparés par des virgules
  RECETTE_DRIVE_CREDENTIALS chemin local vers un fichier de credentials Google
  RECETTE_DRIVE_STATE      chemin local de l'état, hors du dépôt

Exécution :
  python scripts/coordination/recette_drive.py [--json]

Sorties : rc 0 = référence créée ou aucun changement ; rc 1 = changement
observé ; rc 2 = configuration, authentification, lecture ou état invalide.
Aucun nom, identifiant Drive, chemin local ni détail d'authentification n'est
rendu.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Protocol

_DRIVE_FILES_URL = "https://www.googleapis.com/drive/v3/files"
_DRIVE_SCOPE = "https://www.googleapis.com/auth/drive.metadata.readonly"
_FIELDS = "nextPageToken,files(id,name,mimeType,modifiedTime,parents,trashed)"
_SCHEMA_VERSION = 1


class DriveReadError(Exception):
    """Lecture Drive incomplete ou refusée ; ne porte aucune donnée distante."""


class ConfigurationError(Exception):
    """Configuration absente ou invalide ; le message reste non sensible."""


class DriveClient(Protocol):
    """Interface minimale de lecture des enfants directs d'un dossier."""

    def list_folder(self, folder_id: str) -> list[dict[str, Any]]:
        """Rend toutes les métadonnées autorisées ou lève DriveReadError."""
        ...


@dataclass(frozen=True)
class DriveChange:
    kind: str
    ref: str


@dataclass(frozen=True)
class DriveReport:
    state: str
    rc: int
    files: int
    added: int = 0
    modified: int = 0
    moved: int = 0
    removed: int = 0
    changes: tuple[DriveChange, ...] = ()

    def as_dict(self) -> dict[str, Any]:
        return {
            "state": self.state,
            "rc": self.rc,
            "files": self.files,
            "added": self.added,
            "modified": self.modified,
            "moved": self.moved,
            "removed": self.removed,
            "changes": [
                {"kind": change.kind, "ref": change.ref}
                for change in self.changes
            ],
        }


class GoogleDriveClient:
    """Client Drive v3 en lecture seule, via une session authentifiée injectable."""

    def __init__(self, session: Any, timeout: float = 30.0) -> None:
        self._session = session
        self._timeout = timeout

    def list_folder(self, folder_id: str) -> list[dict[str, Any]]:
        escaped_id = folder_id.replace("\\", "\\\\").replace("'", "\\'")
        params: dict[str, str | int] = {
            "q": f"'{escaped_id}' in parents and trashed = false",
            "pageSize": 1000,
            "fields": _FIELDS,
            "supportsAllDrives": "true",
            "includeItemsFromAllDrives": "true",
        }
        results: list[dict[str, Any]] = []
        seen_tokens: set[str] = set()
        while True:
            try:
                response = self._session.get(
                    _DRIVE_FILES_URL, params=params, timeout=self._timeout
                )
            except Exception as exc:  # ne pas exposer l'URL ni les credentials
                raise DriveReadError("requête Drive impossible") from exc
            if getattr(response, "status_code", None) != 200:
                raise DriveReadError(
                    f"réponse Drive refusée (HTTP {getattr(response, 'status_code', 'inconnu')})"
                )
            try:
                payload = response.json()
            except Exception as exc:  # réponse invalide
                raise DriveReadError("réponse Drive illisible") from exc
            if not isinstance(payload, dict) or not isinstance(payload.get("files"), list):
                raise DriveReadError("réponse Drive partielle")
            for item in payload["files"]:
                if not isinstance(item, dict) or not isinstance(item.get("id"), str):
                    raise DriveReadError("métadonnée Drive incomplète")
                results.append(_safe_metadata(item))
            token = payload.get("nextPageToken")
            if token is None:
                return results
            if not isinstance(token, str) or not token or token in seen_tokens:
                raise DriveReadError("pagination Drive invalide")
            seen_tokens.add(token)
            params["pageToken"] = token


def _safe_metadata(item: dict[str, Any]) -> dict[str, Any]:
    """Réduit la réponse à la métadonnée strictement utile au suivi."""
    file_id = item.get("id")
    if not isinstance(file_id, str) or not file_id:
        raise DriveReadError("métadonnée Drive invalide")
    record: dict[str, Any] = {"id": file_id}
    for key in ("name", "mimeType", "modifiedTime"):
        value = item.get(key)
        if value is not None and not isinstance(value, str):
            raise DriveReadError("métadonnée Drive invalide")
        record[key] = value or ""
    parents = item.get("parents", [])
    if not isinstance(parents, list) or any(not isinstance(parent, str) for parent in parents):
        raise DriveReadError("métadonnée Drive invalide")
    record["parents"] = sorted(set(parents))
    trashed = item.get("trashed", False)
    if not isinstance(trashed, bool):
        raise DriveReadError("métadonnée Drive invalide")
    record["trashed"] = trashed
    return record


def configured_folders() -> list[str]:
    raw = os.environ.get("RECETTE_DRIVE_FOLDER_IDS", "")
    folders = list(dict.fromkeys(part.strip() for part in raw.split(",") if part.strip()))
    if not folders:
        raise ConfigurationError("RECETTE_DRIVE_FOLDER_IDS absent ou vide")
    return folders


def state_path_from_env() -> Path:
    raw = os.environ.get("RECETTE_DRIVE_STATE", "").strip()
    if not raw:
        raise ConfigurationError("RECETTE_DRIVE_STATE absent")
    path = Path(raw).expanduser().resolve()
    repository = Path(__file__).resolve().parents[2]
    try:
        path.relative_to(repository)
    except ValueError:
        return path
    raise ConfigurationError("le fichier d'état doit être hors du dépôt")


def build_client() -> GoogleDriveClient:
    """Charge des credentials locaux sans afficher leur contenu."""
    credentials_file = os.environ.get("RECETTE_DRIVE_CREDENTIALS", "").strip()
    if not credentials_file:
        raise ConfigurationError("RECETTE_DRIVE_CREDENTIALS absent")
    try:
        import google.auth
        from google.auth.transport.requests import AuthorizedSession

        credentials, _project = google.auth.load_credentials_from_file(
            credentials_file, scopes=[_DRIVE_SCOPE]
        )
        return GoogleDriveClient(AuthorizedSession(credentials))
    except Exception as exc:  # chemins et détails credentials privés
        raise ConfigurationError("credentials Google indisponibles") from exc


def _load_state(path: Path) -> dict[str, Any] | None:
    try:
        raw = path.read_text(encoding="utf-8")
    except FileNotFoundError:
        return None
    except OSError as exc:
        raise DriveReadError("état local illisible") from exc
    try:
        payload = json.loads(raw)
    except (ValueError, TypeError) as exc:
        raise DriveReadError("état local invalide") from exc
    if (
        not isinstance(payload, dict)
        or payload.get("schema_version") != _SCHEMA_VERSION
        or not isinstance(payload.get("folders"), dict)
    ):
        raise DriveReadError("état local invalide")
    for folder, records in payload["folders"].items():
        if not isinstance(folder, str) or not isinstance(records, dict):
            raise DriveReadError("état local invalide")
        for file_id, record in records.items():
            if not isinstance(file_id, str) or not isinstance(record, dict):
                raise DriveReadError("état local invalide")
            if record.get("id") != file_id:
                raise DriveReadError("état local invalide")
            try:
                _safe_metadata(record)
            except DriveReadError as exc:
                raise DriveReadError("état local invalide") from exc
    return payload


def _collect(client: DriveClient, folders: list[str]) -> dict[str, dict[str, dict[str, Any]]]:
    snapshot: dict[str, dict[str, dict[str, Any]]] = {}
    for folder_id in folders:
        files = client.list_folder(folder_id)
        folder_records: dict[str, dict[str, Any]] = {}
        for item in files:
            record = _safe_metadata(item)
            folder_records[record["id"]] = record
        snapshot[folder_id] = folder_records
    return snapshot


def _flatten(
    folders: dict[str, dict[str, dict[str, Any]]],
) -> dict[str, tuple[set[str], dict[str, Any]]]:
    flattened: dict[str, tuple[set[str], dict[str, Any]]] = {}
    for folder_id, records in folders.items():
        for file_id, record in records.items():
            if file_id not in flattened:
                flattened[file_id] = (set(), record)
            flattened[file_id][0].add(folder_id)
    return flattened


def _fingerprint(record: dict[str, Any]) -> tuple[str, str, str]:
    return (record.get("name", ""), record.get("mimeType", ""), record.get("modifiedTime", ""))


def _opaque_ref(file_id: str) -> str:
    return hashlib.sha256(file_id.encode("utf-8")).hexdigest()[:12]


def _write_state(path: Path, folders: dict[str, dict[str, dict[str, Any]]]) -> None:
    payload = {"schema_version": _SCHEMA_VERSION, "folders": folders}
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(
            mode="w", encoding="utf-8", newline="\n", dir=path.parent,
            prefix=f".{path.name}.", suffix=".tmp", delete=False,
        ) as handle:
            temp_path = Path(handle.name)
            json.dump(payload, handle, ensure_ascii=False, sort_keys=True, indent=1)
            handle.write("\n")
        os.replace(temp_path, path)
    except OSError as exc:
        try:
            if "temp_path" in locals():
                temp_path.unlink(missing_ok=True)
        except OSError:
            pass
        raise DriveReadError("état local non enregistré") from exc


def run_round(client: DriveClient, folders: list[str], path: Path) -> DriveReport:
    """Lit tous les dossiers, puis compare et écrit atomiquement l'état complet."""
    previous = _load_state(path)
    current = _collect(client, folders)
    if previous is None:
        _write_state(path, current)
        return DriveReport("BASELINE", 0, sum(map(len, current.values())))

    old_flat = _flatten(previous["folders"])
    new_flat = _flatten(current)
    old_ids, new_ids = set(old_flat), set(new_flat)
    added_ids = new_ids - old_ids
    removed_ids = old_ids - new_ids
    moved_ids = {
        file_id for file_id in old_ids & new_ids
        if old_flat[file_id][0] != new_flat[file_id][0]
    }
    modified_ids = {
        file_id for file_id in old_ids & new_ids
        if file_id not in moved_ids
        and _fingerprint(old_flat[file_id][1]) != _fingerprint(new_flat[file_id][1])
    }
    entries = [
        *(DriveChange("added", _opaque_ref(file_id)) for file_id in sorted(added_ids)),
        *(DriveChange("modified", _opaque_ref(file_id)) for file_id in sorted(modified_ids)),
        *(DriveChange("moved", _opaque_ref(file_id)) for file_id in sorted(moved_ids)),
        *(DriveChange("removed", _opaque_ref(file_id)) for file_id in sorted(removed_ids)),
    ]
    _write_state(path, current)
    changed = bool(entries)
    return DriveReport(
        state="CHANGED" if changed else "OK",
        rc=1 if changed else 0,
        files=sum(map(len, current.values())),
        added=len(added_ids),
        modified=len(modified_ids),
        moved=len(moved_ids),
        removed=len(removed_ids),
        changes=tuple(entries),
    )


def render_text(report: DriveReport) -> str:
    line = (
        f"{report.state}: {report.files} élément(s), {report.added} ajout(s), "
        f"{report.modified} modification(s), {report.moved} déplacement(s), "
        f"{report.removed} retrait(s)."
    )
    refs = [f"  {change.kind} ref={change.ref}" for change in report.changes]
    return "\n".join([line, *refs])


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--json", action="store_true", help="sortie JSON")
    args = parser.parse_args(argv)
    try:
        folders = configured_folders()
        path = state_path_from_env()
        report = run_round(build_client(), folders, path)
    except (ConfigurationError, DriveReadError) as exc:
        # `exc` ne contient jamais de chemin, identifiant, nom ni corps distant.
        message = f"UNKNOWN: {exc}"
        print(
            json.dumps({"state": "UNKNOWN", "rc": 2}, ensure_ascii=False)
            if args.json else message,
            file=sys.stderr,
        )
        return 2
    except Exception as exc:  # noqa: BLE001 -- l'erreur ne doit pas devenir « vide »
        print(
            json.dumps({"state": "UNKNOWN", "rc": 2}, ensure_ascii=False)
            if args.json else f"UNKNOWN: erreur de ronde ({type(exc).__name__})",
            file=sys.stderr,
        )
        return 2
    print(
        json.dumps(report.as_dict(), ensure_ascii=False, indent=1)
        if args.json else render_text(report)
    )
    return report.rc


if __name__ == "__main__":
    sys.exit(main())
