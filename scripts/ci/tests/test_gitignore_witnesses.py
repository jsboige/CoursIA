"""Témoins `git check-ignore -v` sur les familles d'exclusion du `.gitignore` racine (#34816, #34105).

Contrat vérifié ici, mesuré le 2026-12-25 sur `origin/main` :

* ``out/`` est **ancrée à la racine** (`/out/`) : les artefacts capture du
  pipeline vidéo #15604 vivent à la racine ; un dossier ``out/`` imbriqué
  n'est PAS masqué (avant #34816, la règle non ancrée frappait tous niveaux).
  Les seuls producteurs d'``out/`` imbriqués trouvés sont les projets Foundry
  de ``SymbolicAI/SmartContracts/`` (``out = "out"`` dans leurs ``foundry.toml``) :
  leur ``out/`` reste masqué, mais par le ``.gitignore`` de ce dossier.
* ``MyIA.AI.Notebooks/**/cache/`` masque les caches de démonstration SW-12
  (#12990) ; ``**/_cache/`` masque le cache HF parquet du
  ML-Training-Pipeline — les deux sont conservés, la mesure les fige.
* ``/_runtime/`` reste **ancré à la racine** : un ``_runtime/`` imbriqué
  n'est pas masqué. L'écart est documenté, pas comblé en silence : élargir
  à ``**/_runtime/`` masquerait sans producteur identifié.
* Contrôles négatifs : un carnet ordinaire n'est jamais masqué par ces
  familles.

L'organe ``git check-ignore`` fonctionne sur des chemins inexistants : aucun
fichier n'est créé. Aucun réseau.
"""
from __future__ import annotations

import subprocess
from pathlib import Path

import pytest


def _repo_root() -> Path:
    return Path(
        subprocess.run(
            ["git", "rev-parse", "--show-toplevel"],
            check=True,
            capture_output=True,
            text=True,
        ).stdout.strip()
    )


@pytest.fixture(scope="module")
def root() -> Path:
    return _repo_root()


def _check_ignore(root: Path, path: str) -> tuple[int, str]:
    proc = subprocess.run(
        ["git", "check-ignore", "-v", "--", path],
        cwd=root,
        capture_output=True,
        text=True,
    )
    return proc.returncode, proc.stdout.strip()


def _ignored(root: Path, path: str) -> bool:
    code, _ = _check_ignore(root, path)
    return code == 0


def test_out_ancree_a_la_racine(root: Path) -> None:
    code, detail = _check_ignore(root, "out/probe.txt")
    assert code == 0, "out/ à la racine doit être ignoré"
    assert detail.endswith("/out/\tout/probe.txt") or detail.endswith("out/\tout/probe.txt"), detail


def test_out_imbrique_non_masque(root: Path) -> None:
    assert not _ignored(root, "MyIA.AI.Notebooks/ML/out/probe.txt"), (
        "un out/ imbriqué ne doit pas être masqué après l'ancrage #34816"
    )


def test_out_foundry_masque_par_gitignore_dossier(root: Path) -> None:
    code, detail = _check_ignore(
        root, "MyIA.AI.Notebooks/SymbolicAI/SmartContracts/foundry-lib/out/x.json"
    )
    assert code == 0, "out/ de foundry-lib doit rester ignore"
    assert "SmartContracts/.gitignore" in detail, (
        "le masquage doit venir du .gitignore du dossier SmartContracts, "
        "pas de la regle racine ancree /out/ : " + detail
    )


def test_cache_notebooks_masque(root: Path) -> None:
    code, detail = _check_ignore(root, "MyIA.AI.Notebooks/ML/cache/probe.bin")
    assert code == 0, "MyIA.AI.Notebooks/**/cache/ doit masquer les caches SW-12"
    assert "cache/" in detail, detail


def test_cache_underscore_masque(root: Path) -> None:
    code, detail = _check_ignore(root, "MyIA.AI.Notebooks/Sudoku/_cache/probe.bin")
    assert code == 0, "**/_cache/ doit masquer le cache parquet HF"
    assert "_cache/" in detail, detail


def test_runtime_ancree_a_la_racine(root: Path) -> None:
    code, detail = _check_ignore(root, "_runtime/probe.txt")
    assert code == 0, "/_runtime/ à la racine doit être ignoré"
    assert "_runtime/\t_runtime/probe.txt" in detail, detail


def test_runtime_imbrique_non_masque(root: Path) -> None:
    assert not _ignored(root, "MyIA.AI.Notebooks/ML/_runtime/probe.txt"), (
        "/_runtime/ est ancré racine : l'écart imbriqué est documenté (#34816)"
    )


def test_carnet_ordinaire_non_masque(root: Path) -> None:
    assert not _ignored(root, "MyIA.AI.Notebooks/ML/Exemple-Python.ipynb")
    assert not _ignored(root, "MyIA.AI.Notebooks/ML/cache_notebook.ipynb")
