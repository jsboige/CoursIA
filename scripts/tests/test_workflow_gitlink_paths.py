"""Garde : le gitlink du sous-module Z3.Linq declenche les workflows consommateurs (#32168).

Un bump de sous-module modifie le chemin gitlink `MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3.Linq`,
sans barre finale. Le glob `Z3.Linq/**` ne matche que des fichiers situes sous le dossier :
il ne matche pas le gitlink lui-meme. Chaque workflow qui consomme les binaires `.deploy`
doit donc lister le chemin exact, dans `push` et dans `pull_request`.

Le test lit les workflows avec PyYAML et verifie la presence du chemin exact. Il echoue
tant que le chemin exact manque.
"""

from __future__ import annotations

from pathlib import Path

import pytest

yaml = pytest.importorskip("yaml")

REPO_ROOT = Path(__file__).resolve().parents[2]
WORKFLOWS_DIR = REPO_ROOT / ".github" / "workflows"
GITLINK_PATH = "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3.Linq"

CONSUMER_WORKFLOWS = [
    "dotnet-Shared.Tests.yml",
    "dotnet-trading-backtester-tests.yml",
]


def _on_block(doc: dict) -> dict:
    # PyYAML lit la cle `on` comme le booleen True (quirk YAML 1.1).
    return doc.get("on", doc.get(True, {}))


@pytest.mark.parametrize("wf_name", CONSUMER_WORKFLOWS)
@pytest.mark.parametrize("event", ["push", "pull_request"])
def test_gitlink_exact_path_in_paths_filter(wf_name: str, event: str) -> None:
    wf_path = WORKFLOWS_DIR / wf_name
    doc = yaml.safe_load(wf_path.read_text(encoding="utf-8"))
    paths = _on_block(doc)[event]["paths"]
    assert GITLINK_PATH in paths, (
        f"{wf_name} ({event}) : le chemin exact du gitlink {GITLINK_PATH!r} "
        f"doit figurer dans paths (le glob /** ne matche pas le gitlink)"
    )
