"""Tests du controle des cartes de la page d'accueil des series (#35726)."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

SCRIPT = Path(__file__).resolve().parents[1] / "ci" / "check_site_home_cards.py"

ROOT = "MyIA.AI.Notebooks"


def _load():
    sys.path.insert(0, str(SCRIPT.parent))
    import check_site_home_cards as mod  # noqa: WPS433
    return mod


def test_find_series_keeps_dirs_with_a_root_readme() -> None:
    """Une serie = dossier de premier niveau suivi portant un README.md racine."""
    mod = _load()
    tracked = [
        f"{ROOT}/ML/README.md",
        f"{ROOT}/ML/Deep/README.md",
        f"{ROOT}/NLP/README.md",
        f"{ROOT}/Config/kernel.json",
        f"{ROOT}/SciencesCalcul/index.qmd",
        f"{ROOT}/README.md",
    ]
    out = mod.find_series(tracked, ROOT, ())
    # Config : pas de README.md racine ; SciencesCalcul non plus (index.qmd
    # seul ne fait pas une serie) ; le README de la racine n'est pas une serie.
    assert out == ["ML", "NLP"]


def test_find_series_honours_excludes() -> None:
    """cross-series porte un README.md mais n'est pas une serie de carnets."""
    mod = _load()
    tracked = [f"{ROOT}/cross-series/README.md", f"{ROOT}/IIT/README.md"]
    assert mod.find_series(tracked, ROOT, mod.DEFAULT_EXCLUDES) == ["IIT"]


def test_find_cards_covers_a_series_from_a_subseries_link() -> None:
    """La carte RL vise ML/ApprentissageParRenforcement : la serie ML est couverte."""
    mod = _load()
    page = """
### [ML](ML/README.md) — Apprentissage automatique
### [Apprentissage par renforcement](ML/ApprentissageParRenforcement/README.md)
### [Catalogue](https://github.com/jsboige/CoursIA/blob/main/COURSE_CATALOG.generated.md)
### [Retour](#vue-densemble)
### [Externe](//example.test/x)
    """
    assert mod.find_cards(page, ROOT, ["ML", "NLP"]) == ["ML"]


def test_find_cards_ignores_targets_outside_the_series() -> None:
    """Un lien vers un dossier qui n'est pas une serie ne cree pas de carte."""
    mod = _load()
    page = "[t](cross-series/README.md) [u](../PARCOURS.md) [v](NLP/README.md#x)"
    assert mod.find_cards(page, ROOT, ["NLP"]) == ["NLP"]


def _git(repo: Path, *args: str) -> None:
    subprocess.run(
        ["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@t.t",
         *args],
        check=True, capture_output=True, text=True, encoding="utf-8",
        errors="replace", timeout=60,
    )


def _repo(tmp_path: Path, page: str) -> Path:
    """Depot minimal : deux series dont une sans carte."""
    (tmp_path / ROOT / "ML").mkdir(parents=True)
    (tmp_path / ROOT / "NLP").mkdir(parents=True)
    (tmp_path / ROOT / "cross-series").mkdir(parents=True)
    (tmp_path / ROOT / "bin").mkdir(parents=True)
    (tmp_path / ROOT / "ML" / "README.md").write_text("# ML\n", encoding="utf-8")
    (tmp_path / ROOT / "NLP" / "README.md").write_text("# NLP\n", encoding="utf-8")
    (tmp_path / ROOT / "cross-series" / "README.md").write_text(
        "# cross\n", encoding="utf-8")
    # bin/ : dossier de compilation NON suivi -- il ne doit pas compter.
    (tmp_path / ROOT / "bin" / "x.dll").write_text("x", encoding="utf-8")
    (tmp_path / ROOT / "index.qmd").write_text(page, encoding="utf-8")
    _git(tmp_path, "init", "-q", "-b", "main")
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "init")
    return tmp_path


def test_red_then_green_on_a_real_repo(tmp_path: Path) -> None:
    """Temoin rouge -> vert : la carte ajoutee fait passer le meme controle."""
    mod = _load()
    red_page = "### [ML](ML/README.md) — Machine Learning\n"
    repo = _repo(tmp_path, red_page)

    rc = mod.main(["--repo-root", str(repo), "--quiet"])
    assert rc == mod.EXIT_MISSING_CARD

    repo.joinpath(ROOT, "index.qmd").write_text(
        red_page + "### [NLP](NLP/README.md) — Traitement automatique\n",
        encoding="utf-8")
    rc = mod.main(["--repo-root", str(repo), "--quiet"])
    assert rc == mod.EXIT_OK


def _commit(repo: Path, message: str) -> None:
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", message)


def test_delta_mode_leaves_an_inherited_backlog_pass(tmp_path: Path) -> None:
    """Mode ecart : une serie sans carte deja absente a la base ne rougit pas."""
    mod = _load()
    repo = _repo(tmp_path, "### [ML](ML/README.md)\n")
    base = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"],
                          check=True, capture_output=True, text=True,
                          encoding="utf-8", errors="replace").stdout.strip()
    # La PR change la page sans toucher a la carte manquante de NLP.
    repo.joinpath(ROOT, "index.qmd").write_text(
        "### [ML](ML/README.md) — Apprentissage\n\nTexte nouveau.\n",
        encoding="utf-8")
    _commit(repo, "pr")
    assert mod.main(["--repo-root", str(repo), "--quiet"]) == mod.EXIT_MISSING_CARD
    assert mod.main(["--repo-root", str(repo), "--quiet",
                     "--base-ref", base]) == mod.EXIT_OK


def test_delta_mode_reds_on_a_removed_card(tmp_path: Path,
                                           capsys: pytest.CaptureFixture[str]) -> None:
    """Mode ecart : retirer une carte cree un ecart -- exit 1, la serie nommee."""
    mod = _load()
    repo = _repo(tmp_path, "### [ML](ML/README.md)\n### [NLP](NLP/README.md)\n")
    base = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"],
                          check=True, capture_output=True, text=True,
                          encoding="utf-8", errors="replace").stdout.strip()
    repo.joinpath(ROOT, "index.qmd").write_text(
        "### [ML](ML/README.md)\n", encoding="utf-8")
    _commit(repo, "carte retiree")
    rc = mod.main(["--repo-root", str(repo), "--json", "--base-ref", base])
    out = json.loads(capsys.readouterr().out)
    assert rc == mod.EXIT_MISSING_CARD
    assert out["new_missing"] == ["NLP"]
    assert out["backlog"] == []


def test_delta_mode_reds_on_a_new_series_without_card(tmp_path: Path,
                                                      capsys: pytest.CaptureFixture[str]) -> None:
    """Mode ecart : une serie creee par la PR sans carte est un ecart."""
    mod = _load()
    repo = _repo(tmp_path, "### [ML](ML/README.md)\n### [NLP](NLP/README.md)\n")
    base = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"],
                          check=True, capture_output=True, text=True,
                          encoding="utf-8", errors="replace").stdout.strip()
    (repo / ROOT / "IIT").mkdir()
    (repo / ROOT / "IIT" / "README.md").write_text("# IIT\n", encoding="utf-8")
    _commit(repo, "nouvelle serie")
    rc = mod.main(["--repo-root", str(repo), "--json", "--base-ref", base])
    out = json.loads(capsys.readouterr().out)
    assert rc == mod.EXIT_MISSING_CARD
    assert out["new_missing"] == ["IIT"]
    assert out["backlog"] == []


def test_delta_mode_unreadable_base_is_an_instrument_error(tmp_path: Path) -> None:
    """Une base illisible ne rend pas un verdict : exit 2."""
    mod = _load()
    repo = _repo(tmp_path, "### [ML](ML/README.md)\n")
    assert mod.main(["--repo-root", str(repo), "--quiet",
                     "--base-ref", "refs/heads/inexistante"]) == mod.EXIT_INSTRUMENT


def test_instrument_exit_when_git_cannot_list(tmp_path: Path) -> None:
    """Sans depot git : pas de verdict, exit 2 -- jamais un vert par defaut."""
    mod = _load()
    (tmp_path / ROOT).mkdir(parents=True)
    (tmp_path / ROOT / "index.qmd").write_text("x\n", encoding="utf-8")
    rc = mod.main(["--repo-root", str(tmp_path), "--quiet"])
    assert rc == mod.EXIT_INSTRUMENT


def test_json_output_names_the_missing_series(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    mod = _load()
    repo = _repo(tmp_path, "### [ML](ML/README.md)\n")
    rc = mod.main(["--repo-root", str(repo), "--json"])
    out = json.loads(capsys.readouterr().out)
    assert rc == mod.EXIT_MISSING_CARD
    assert out["missing"] == ["NLP"]
    assert out["series"] == ["ML", "NLP"]
    assert out["cards"] == ["ML"]
    assert out["ok"] is False


def test_help_returns_zero() -> None:
    """Contrat de check_cli_help_coverage.py : --help rend rc 0 et une description."""
    proc = subprocess.run(
        [sys.executable, str(SCRIPT), "--help"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        timeout=60,
    )
    assert proc.returncode == 0
    assert "Garde des cartes de la page d'accueil" in proc.stdout
