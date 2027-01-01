"""Unit tests of `scripts/coordination/session_hygiene.py`, written by a local model, kept by execution.

A test is here because it passes on the code of commit 0102d12fc562 (the `main` of 01/01) and fails on at
least one modified version of the function it covers. The figure next to each
function is the share of its modified versions that these tests detect.
A failure means the behaviour changed: if that is what you wanted, update or
delete the test. Generator: jsboige/jsboige-mcp-servers, servers/sk-agent/harness/unit_tests.
"""

import importlib.util
import pytest
import sys
from datetime import datetime, timezone
from pathlib import Path
from unittest.mock import patch

SOURCE = (Path(__file__).resolve().parent / "../coordination/session_hygiene.py").resolve()


def _load():
    if str(SOURCE.parent) not in sys.path:
        sys.path.insert(0, str(SOURCE.parent))
    spec = importlib.util.spec_from_file_location("gen_session_hygiene", SOURCE)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


mod = _load()


@pytest.fixture(autouse=True)
def _module_as_loaded():
    """What a test replaces in the module does not outlive the test."""
    before = dict(vars(mod))
    yield
    vars(mod).clear()
    vars(mod).update(before)


# _lire_verrou: 4 of 4 modified versions detected
def _write(tmp_path: Path, content: str) -> Path:
    path = tmp_path / "verrou.json"
    path.write_text(content, encoding="utf-8")
    return path


@pytest.mark.parametrize(
    "content,expected",
    [
        ('{"a": 1}', {"a": 1}),
        ('{"a": {"b": 2}}', {"a": {"b": 2}}),
        ('{"a": [1, 2]}', {"a": [1, 2]}),
        ('{"a": null}', {"a": None}),
        ('{"a": true}', {"a": True}),
        ('{"a": false}', {"a": False}),
        ('{"a": 1.5}', {"a": 1.5}),
    ],
)
def test_lire_verrou_dict(tmp_path: Path, content: str, expected: dict) -> None:
    assert mod._lire_verrou(_write(tmp_path, content)) == expected


def test_lire_verrou_directory_returns_empty_dict(tmp_path: Path) -> None:
    assert mod._lire_verrou(tmp_path) == {}


# _prise_verrou: 5 of 5 modified versions detected
def test_prise_verrou_parses_explicit_utc_timestamp() -> None:
    expected = datetime(2024, 1, 1, 0, 0, 0, tzinfo=timezone.utc).timestamp()
    assert mod._prise_verrou({"debut": "2024-01-01T00:00:00Z"}) == expected


def test_prise_verrou_strips_surrounding_whitespace() -> None:
    expected = datetime(2024, 1, 1, 0, 0, 0, tzinfo=timezone.utc).timestamp()
    assert mod._prise_verrou({"debut": "  2024-01-01T00:00:00Z  "}) == expected


# _session_muette: 10 of 10 modified versions detected
@pytest.fixture
def harness(tmp_path):
    base = tmp_path / "projects"
    base.mkdir(parents=True, exist_ok=True)
    with patch.object(mod, "PROJETS_HARNESS", base):
        yield base


def test_existing_but_unreadable_transcript_stays_fail_closed(harness):
    session_dir = harness / "proj"
    session_dir.mkdir(parents=True, exist_ok=True)
    transcript = session_dir / "session-1.jsonl"
    transcript.write_bytes(b"data")
    with patch.object(mod, "_dernierecriture", return_value=None):
        assert mod._session_muette("session-1", session_dir, 1000.0) == (False, None)


def test_empty_session_id_is_not_proven_mute(harness):
    assert mod._session_muette("", harness / "proj", 1000.0) == (False, None)


def test_transcript_exactly_at_original_threshold_is_not_mute(harness):
    now = 1000.0
    threshold = mod.SESSION_MUET_HEURES * 3600.0
    with patch.object(
        mod, "_transcript", return_value=harness / "proj" / "session-1.jsonl"
    ), patch.object(mod, "_dernierecriture", return_value=now - threshold):
        assert mod._session_muette("session-1", harness / "proj", now) == (False, threshold)


# _transcript: 8 of 8 modified versions detected
def _make_root(tmp_path: Path) -> Path:
    root = tmp_path / "proj"
    root.mkdir(parents=True, exist_ok=True)
    return root


def test_finds_transcript_in_other_directory_when_current_slug_is_absent(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    root = _make_root(tmp_path)
    other = tmp_path / "alpha"
    other.mkdir(parents=True, exist_ok=True)
    transcript = other / "a.jsonl"
    transcript.write_text("")
    monkeypatch.setattr(mod, "PROJETS_HARNESS", tmp_path)

    assert mod._transcript("a", root) == transcript


# check_stash: 13 of 13 modified versions detected
@pytest.fixture
def check_stash():
    return mod.check_stash


def test_check_stash_git_cwd_is_passed_through(check_stash):
    root = Path("/tmp/proj")
    with patch.object(mod, "git", return_value="a\nb\nc") as mock_git:
        assert mod.check_stash(root) == [
            mod.Check(
                "stash",
                mod.AMBER,
                "3 entrees de stash — du travail y dort peut-etre depuis des semaines",
                "git stash list --date=relative  puis trier",
                {"count": 3},
            )
        ]
    assert mock_git.call_args.args == ("stash", "list")
    assert mock_git.call_args.kwargs == {"cwd": root}


def test_check_stash_with_no_stash_is_green(check_stash):
    """Une LECTURE REUSSIE et vide : le compte est 0, pas 1."""
    with patch.object(mod, "git", return_value=""):
        assert mod.check_stash(Path("/tmp/proj")) == [
            mod.Check("stash", mod.GREEN, "0 entree(s) de stash", data={"count": 0})
        ]


# check_untracked_secrets: 20 of 20 modified versions detected
@pytest.fixture
def untracked_output(monkeypatch):
    """git returns a fixed porcelain listing for the checked root."""
    seen = {}

    def fake_git(*args, cwd=None):
        seen["args"] = args
        seen["cwd"] = cwd
        return (
            cwd / "expected_output.txt"
        ).read_text(encoding="utf-8")

    monkeypatch.setattr(mod, "git", fake_git)
    return seen


def _red(detail, paths):
    return mod.Check(
        "secrets-non-ignores",
        mod.RED,
        detail,
        "ajouter le motif manquant a .gitignore (ne PAS supprimer le fichier)",
        {"paths": paths},
    )


def test_no_secret_name_returns_green_r1(tmp_path, untracked_output):
    (tmp_path / "expected_output.txt").write_text(
        "?? normal.txt\n?? README.md\n",
        encoding="utf-8",
    )
    assert mod.check_untracked_secrets(tmp_path) == [
        mod.Check(
            "secrets-non-ignores",
            mod.GREEN,
            "aucun fichier sensible expose",
            "",
            {},
        )
    ]
    assert untracked_output["args"] == (
        "status",
        "--porcelain",
        "--untracked-files=all",
    )


def test_a_secret_is_found_even_when_it_is_not_the_first_line(tmp_path, untracked_output):
    """Le parcours de toutes les lignes `?? ` : un fichier sensible plus loin compte."""
    (tmp_path / "expected_output.txt").write_text(
        " M scripts/autre.py\n"
        "?? normal.txt\n"
        "?? .env\n",
        encoding="utf-8",
    )
    assert mod.check_untracked_secrets(tmp_path) == [
        _red(
            "1 fichier(s) non suivi(s) ET non ignore(s) au nom evocateur : .env",
            [".env"],
        )
    ]


def test_a_quoted_path_keeps_every_letter_of_its_name(tmp_path, untracked_output):
    """Git quoting un chemin: seules les guillemets tombent, pas les lettres."""
    (tmp_path / "expected_output.txt").write_text(
        '?? "X/token.txt"\n',
        encoding="utf-8",
    )
    assert mod.check_untracked_secrets(tmp_path) == [
        _red(
            "1 fichier(s) non suivi(s) ET non ignore(s) au nom evocateur : X/token.txt",
            ["X/token.txt"],
        )
    ]


def test_five_hits_are_listed_but_all_paths_are_reported(tmp_path, untracked_output):
    (tmp_path / "expected_output.txt").write_text(
        "?? .env\n"
        "?? id_rsa\n"
        "?? token.p12\n"
        "?? credentials.json\n"
        "?? credentials.yaml\n"
        "?? another.pem\n",
        encoding="utf-8",
    )
    assert mod.check_untracked_secrets(tmp_path) == [
        _red(
            "6 fichier(s) non suivi(s) ET non ignore(s) au nom evocateur : "
            ".env, id_rsa, token.p12, credentials.json, credentials.yaml",
            [
                ".env",
                "id_rsa",
                "token.p12",
                "credentials.json",
                "credentials.yaml",
                "another.pem",
            ],
        )
    ]
