"""Tests de l'en-tete « page generee » des rapports Pyodide (#34608).

`check_docs_links._is_generated_source` n'accorde l'excuse « source generee »
qu'au premier commentaire HTML du corps, avant toute prose. Les trois rapports
Pyodide du depot ecrivaient ce commentaire apres le titre, donc hors contrat :
le garde `check_pyodide_census_fresh` demandait de retirer une page dont les
liens ne pouvaient pas etre rapaies par le cron.

Chaque test appelle le vrai rendeur, ecrit son rendu dans un fichier temporaire
et passe le fichier a `_is_generated_source` : c'est la forme livree, pas une
copie de sa premiere ligne, qui est verrouillee. Le controle negatif (commentaire
apres la prose refuse) vit dans `scripts/tests/test_check_docs_links.py`
(`test_header_after_prose_does_not_grant_the_excuse`) et n'est pas rejoue ici.
"""

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import check_docs_links  # noqa: E402
import pyodide_browser_run  # noqa: E402
import pyodide_eligibility_report as report  # noqa: E402
from dependances import dependency_manifest_rendu  # noqa: E402


def _assert_generated(tmp_path, name, rendered):
    """Le rendu ecrit a plat doit etre reconnu comme source generee."""
    page = tmp_path / name
    page.write_text(rendered, encoding="utf-8")
    assert rendered.startswith("<!-- FICHIER GENERE par "), rendered[:120]
    assert check_docs_links._is_generated_source(page)


def test_eligibilite_report_render_is_generated(tmp_path):
    rendered = report.render_markdown([], {}, {})
    _assert_generated(tmp_path, "pyodide-eligibilite.md", rendered)


def test_dependency_manifest_committed_page_is_generated():
    """La page versionnee ET le rendeur portent l'en-tete (#32231, PR #36179).

    Sans lui, `check_cited_paths` demandait a une PR de renommage de reparer le
    manifeste, que seul le cron du catalogue regenere (#34971).
    """
    root = Path(__file__).resolve().parents[3]
    page = root / "docs/curriculum/manifeste-dependances.md"
    assert check_docs_links._is_generated_source(page)
    header = page.read_text(encoding="utf-8").splitlines()[0]
    manifest = json.loads(
        page.with_suffix(".json").read_text(encoding="utf-8"))
    assert dependency_manifest_rendu.render_markdown(
        manifest).splitlines()[0] == header


def test_browser_run_render_is_generated(tmp_path):
    rendered = pyodide_browser_run.render_markdown([])
    _assert_generated(tmp_path, "executions.md", rendered)


@pytest.mark.parametrize("rendered", [
    report.render_markdown([], {}, {}),
    pyodide_browser_run.render_markdown([]),
])
def test_rendered_header_precedes_the_title(tmp_path, rendered):
    """Le commentaire porte la forme documentee et precede le titre."""
    first_line, _, rest = rendered.partition("\n")
    assert first_line.startswith("<!-- FICHIER GENERE par scripts/notebook_tools/")
    assert "-- ne pas editer a la main. -->" in first_line
    assert rest.lstrip().startswith("# ")
