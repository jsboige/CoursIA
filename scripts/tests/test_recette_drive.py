"""Tests synthétiques de la ronde Drive (#34393), sans API ni dossiers réels."""
from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import recette_drive as rd


class FakeDrive:
    def __init__(self, folders: dict[str, list[dict[str, Any]]]) -> None:
        self.folders = folders
        self.calls: list[str] = []

    def list_folder(self, folder_id: str) -> list[dict[str, Any]]:
        self.calls.append(folder_id)
        if folder_id == "broken":
            raise rd.DriveReadError("échec synthétique")
        return [dict(item) for item in self.folders.get(folder_id, [])]


def _file(file_id: str, *, name: str = "fiche", modified: str = "2026-12-24T08:00:00Z") -> dict[str, Any]:
    return {
        "id": file_id,
        "name": name,
        "mimeType": "application/pdf",
        "modifiedTime": modified,
        "parents": ["folder-a"],
        "trashed": False,
    }


def test_first_round_creates_baseline_without_announcing_existing_files(tmp_path):
    path = tmp_path / "state.json"
    report = rd.run_round(FakeDrive({"folder-a": [_file("id-1")]}), ["folder-a"], path)

    assert report.as_dict() == {
        "state": "BASELINE", "rc": 0, "files": 1,
        "added": 0, "modified": 0, "moved": 0, "removed": 0, "changes": [],
    }
    assert json.loads(path.read_text(encoding="utf-8"))["schema_version"] == 1


def test_unchanged_round_returns_rc0(tmp_path):
    path = tmp_path / "state.json"
    drive = FakeDrive({"folder-a": [_file("id-1")]})
    rd.run_round(drive, ["folder-a"], path)

    report = rd.run_round(drive, ["folder-a"], path)

    assert report.rc == 0 and report.state == "OK"
    assert report.files == 1 and not report.changes


def test_added_file_returns_rc1_and_only_opaque_reference(tmp_path):
    path = tmp_path / "state.json"
    rd.run_round(FakeDrive({"folder-a": []}), ["folder-a"], path)

    report = rd.run_round(FakeDrive({"folder-a": [_file("private-drive-id", name="private-name")]}), ["folder-a"], path)

    assert report.rc == 1 and report.added == 1
    rendered = rd.render_text(report)
    assert "private-drive-id" not in rendered
    assert "private-name" not in rendered
    assert len(report.changes[0].ref) == 12


def test_modified_metadata_returns_modified(tmp_path):
    path = tmp_path / "state.json"
    rd.run_round(FakeDrive({"folder-a": [_file("id-1", modified="t1")]}), ["folder-a"], path)

    report = rd.run_round(FakeDrive({"folder-a": [_file("id-1", modified="t2")]}), ["folder-a"], path)

    assert report.rc == 1 and report.modified == 1
    assert report.added == report.moved == report.removed == 0


def test_move_between_watched_folders_is_distinct_from_modification(tmp_path):
    path = tmp_path / "state.json"
    first = _file("id-1")
    rd.run_round(FakeDrive({"folder-a": [first], "folder-b": []}), ["folder-a", "folder-b"], path)
    moved = dict(first, parents=["folder-b"], modifiedTime="2026-12-24T09:00:00Z")

    report = rd.run_round(FakeDrive({"folder-a": [], "folder-b": [moved]}), ["folder-a", "folder-b"], path)

    assert report.rc == 1 and report.moved == 1
    assert report.modified == report.added == report.removed == 0


def test_removed_file_returns_removed(tmp_path):
    path = tmp_path / "state.json"
    rd.run_round(FakeDrive({"folder-a": [_file("id-1")]}), ["folder-a"], path)

    report = rd.run_round(FakeDrive({"folder-a": []}), ["folder-a"], path)

    assert report.rc == 1 and report.removed == 1


def test_changes_outside_configured_folders_are_not_observed(tmp_path):
    path = tmp_path / "state.json"
    rd.run_round(FakeDrive({"folder-a": [_file("id-1")]}), ["folder-a"], path)
    client = FakeDrive({
        "folder-a": [_file("id-1")],
        "unwatched-folder": [_file("unwatched-id", name="outside")],
    })

    report = rd.run_round(client, ["folder-a"], path)

    assert report.rc == 0 and report.files == 1
    assert client.calls == ["folder-a"]


class FakeResponse:
    def __init__(self, payload: dict[str, Any], status_code: int = 200) -> None:
        self._payload = payload
        self.status_code = status_code

    def json(self) -> dict[str, Any]:
        return self._payload


class FakeSession:
    def __init__(self, responses: list[FakeResponse]) -> None:
        self.responses = responses
        self.calls: list[tuple[str, dict[str, Any], float]] = []

    def get(self, url: str, *, params: dict[str, Any], timeout: float) -> FakeResponse:
        assert url == rd._DRIVE_FILES_URL
        self.calls.append((url, dict(params), timeout))
        return self.responses.pop(0)


def test_drive_adapter_requests_only_read_only_metadata_and_follows_pages():
    session = FakeSession([
        FakeResponse({"files": [{"id": "synthetic-1", "name": "one"}], "nextPageToken": "next"}),
        FakeResponse({"files": [{"id": "synthetic-2", "name": "two"}]}),
    ])

    files = rd.GoogleDriveClient(session).list_folder("folder-a")

    assert [item["id"] for item in files] == ["synthetic-1", "synthetic-2"]
    first = session.calls[0][1]
    second = session.calls[1][1]
    assert first["q"] == "'folder-a' in parents and trashed = false"
    assert first["fields"] == "nextPageToken,files(id,name,mimeType,modifiedTime,parents,trashed)"
    assert first["pageSize"] == 1000
    assert first["supportsAllDrives"] == "true"
    assert first["includeItemsFromAllDrives"] == "true"
    assert second["pageToken"] == "next"
    assert "webViewLink" not in first["fields"]


def test_incomplete_drive_read_does_not_replace_previous_state(tmp_path):
    path = tmp_path / "state.json"
    rd.run_round(FakeDrive({"folder-a": [_file("id-1")]}), ["folder-a"], path)
    before = path.read_bytes()

    with pytest.raises(rd.DriveReadError):
        rd.run_round(FakeDrive({"folder-a": [_file("id-2")], "broken": []}), ["folder-a", "broken"], path)

    assert path.read_bytes() == before


def test_http_error_is_classified_without_returning_remote_body():
    session = FakeSession([FakeResponse({"error": {"message": "private file data"}}, status_code=403)])

    with pytest.raises(rd.DriveReadError) as raised:
        rd.GoogleDriveClient(session).list_folder("folder-a")

    assert "private file data" not in str(raised.value)
    assert "403" in str(raised.value)


def test_repeated_page_token_is_rejected():
    session = FakeSession([
        FakeResponse({"files": [], "nextPageToken": "same"}),
        FakeResponse({"files": [], "nextPageToken": "same"}),
    ])

    with pytest.raises(rd.DriveReadError, match="pagination Drive invalide"):
        rd.GoogleDriveClient(session).list_folder("folder-a")


def test_empty_file_id_is_rejected_as_incomplete_metadata():
    session = FakeSession([FakeResponse({"files": [{"id": ""}]})])

    with pytest.raises(rd.DriveReadError, match="métadonnée Drive invalide"):
        rd.GoogleDriveClient(session).list_folder("folder-a")


def test_state_path_inside_repository_is_rejected(monkeypatch, tmp_path):
    monkeypatch.setenv("RECETTE_DRIVE_STATE", str(Path(rd.__file__).resolve().parents[2] / "drive-state.json"))

    with pytest.raises(rd.ConfigurationError, match="hors du dépôt"):
        rd.state_path_from_env()


def test_missing_credentials_is_reported_without_reading_real_drive(
    monkeypatch, tmp_path, capsys
):
    monkeypatch.delenv("RECETTE_DRIVE_CREDENTIALS", raising=False)
    monkeypatch.setenv("RECETTE_DRIVE_FOLDER_IDS", "synthetic-folder")
    monkeypatch.setenv("RECETTE_DRIVE_STATE", str(tmp_path / "state.json"))

    assert rd.main(["--json"]) == 2
    captured = capsys.readouterr()
    assert json.loads(captured.err) == {"state": "UNKNOWN", "rc": 2}
    assert "synthetic-folder" not in captured.err
