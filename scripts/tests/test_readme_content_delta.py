"""Tests de l'organe readme_content_delta.py (#33379).

Inventaire pur (titres, liens, carnets, blocs de code, tableaux, nombres),
verdicts DEPLACE/PERDU avec une recherche injectee, et bout en bout sur un
depot git temporaire local (aucun acces reseau : les temoins reels sont
verifies manuellement, cf. acceptance #33379).
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "notebook_tools"))
import readme_content_delta as mod  # noqa: E402

FIXTURES = Path(__file__).resolve().parent / "fixtures" / "readme_content_delta"
ORGAN = Path(__file__).resolve().parents[1] / "notebook_tools" / "readme_content_delta.py"


def _read(name: str) -> str:
    return (FIXTURES / name).read_text(encoding="utf-8")


def _by_class(inv, cls):
    return inv.by_class(cls)


def test_inventory_exercise_headings_are_blocking_class():
    inv = mod.inventory(_read("perte_exercices_base.md"))
    exercises = _by_class(inv, "titre_exercice")
    assert [i.value for i in exercises] == [
        "Exercice 1 — Prendre le chat en main",
        "Exercice 2 — Créer un assistant RAG",
        "Exercice 3 — Personnaliser son espace",
        "Exercice 4 — Cartographier les acces",
        "Prerequis",
    ]
    assert "titre_exercice" in mod.BLOCKING_CLASSES
    assert _by_class(inv, "titre_exercice")[0].key == "2:exercice 1 — prendre le chat en main"


def test_inventory_links_and_notebooks():
    inv = mod.inventory(_read("perte_exercices_base.md"))
    assert [i.key for i in _by_class(inv, "lien")] == [
        "https://example.invalid/docs", "Exemple-01-Demo.ipynb"]
    assert [i.key for i in _by_class(inv, "carnet")] == ["Exemple-01-Demo.ipynb"]


def test_inventory_code_block_fingerprint_and_first_line():
    inv = mod.inventory(_read("perte_exercices_base.md"))
    blocks = _by_class(inv, "bloc_code")
    assert len(blocks) == 1
    assert blocks[0].value == "python scripts/notebook_tools/readme_content_delta.py --help"
    # Espaces marginaux : meme empreinte.
    other = mod.inventory("```bash\n  python scripts/notebook_tools/readme_content_delta.py --help  \n\n```\n")
    assert other.by_class("bloc_code")[0].key == blocks[0].key


def test_inventory_table_rows_exclude_separator_and_numbers():
    inv = mod.inventory(_read("perte_exercices_base.md"))
    assert [i.value for i in _by_class(inv, "ligne_tableau")] == [
        "| Critere | Seuil |", "| Couverture | 90 % |"]
    assert [i.value for i in _by_class(inv, "nombre")] == ["326", "90 %"]


def test_link_target_normalization_strips_anchor_and_dot_slash():
    assert mod._norm_link_target("./Guide.md#section") == "Guide.md"
    assert mod._norm_link_target("<../A/B.ipynb>") == "../A/B.ipynb"
    assert mod._norm_link_target("#ancre") is None
    assert mod._norm_link_target("mailto:a@b.c") is None


def test_bare_notebook_name_distinct_from_long_name():
    """Le nom nu n'est pas couvert par le nom long (temoin Aspire #33249)."""
    base = mod.inventory(_read("notebook_base.md"))
    head = mod.inventory(_read("notebook_head.md"))
    removed = mod.removed_items(base, head)
    assert [i.key for i in removed if i.cls == "carnet"] == ["04-Filters-Observability.ipynb"]
    # Et la forme longue, presente des deux cotes, n'est pas un retrait.
    assert all(i.key != "SemanticKernel-04-Filters-Observability-Python.ipynb"
               for i in removed)


def test_removed_items_empty_when_head_grows():
    base = mod.inventory(_read("grandit_base.md"))
    head = mod.inventory(_read("grandit_head.md"))
    assert mod.removed_items(base, head) == []


def _fake_hits(items, tree: dict[str, str], source_path: str):
    """Hits paralleles a `items` sur un arbre en memoire (meme contrat que search_items)."""
    out = []
    for item in items:
        hits = []
        for path, text in sorted(tree.items()):
            if path == source_path:
                continue
            if any(mod._line_accepts(item, line) for line in text.splitlines()):
                hits.append(path)
        out.append(hits)
    return out


def test_classify_perdu_when_absent_elsewhere():
    base = mod.inventory(_read("perte_exercices_base.md"))
    head = mod.inventory(_read("perte_exercices_head.md"))
    removed = mod.removed_items(base, head)
    verdicts = mod.classify_removed(removed, [[] for _ in removed])
    lost = [v for v in verdicts if v["verdict"] == "PERDU"]
    exercices_perdus = [v for v in lost if v["classe"] == "titre_exercice"
                        and v["valeur"].startswith("Exercice")]
    assert len(exercices_perdus) == 4
    assert any(v["valeur"] == "Prerequis" for v in lost)
    assert any(v["classe"] == "lien" for v in lost)


def test_classify_deplace_when_moved_to_annexe():
    base = mod.inventory(_read("deplace_base.md"))
    head = mod.inventory(_read("deplace_head.md"))
    tree = {"Annexe.md": _read("deplace_annexe_head.md")}
    removed = mod.removed_items(base, head)
    verdicts = mod.classify_removed(
        removed, _fake_hits(removed, tree, "README.md"))
    assert verdicts
    assert all(v["verdict"] == "DEPLACE" and v["deplace_vers"] == "Annexe.md"
               for v in verdicts)


# ---------------------------------------------------------------------------
# Bout en bout sur depot git temporaire local
# ---------------------------------------------------------------------------

def _git(repo: Path, *args: str) -> str:
    out = subprocess.run(["git", "-C", str(repo), *args], capture_output=True,
                         text=True, encoding="utf-8")
    assert out.returncode == 0, out.stderr
    return out.stdout.strip()


def _init_repo(tmp_path: Path) -> Path:
    repo = tmp_path / "repo"
    repo.mkdir()
    subprocess.run(["git", "init", "-q", "-b", "main", str(repo)], check=True)
    _git(repo, "config", "user.email", "test@example.invalid")
    _git(repo, "config", "user.name", "Test")
    return repo


def _commit(repo: Path, files: dict[str, str], message: str) -> str:
    for rel, content in files.items():
        target = repo / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content, encoding="utf-8")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", message)
    return _git(repo, "rev-parse", "HEAD")


def _run_organ(repo: Path, *args: str) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, str(ORGAN), *args],
                          cwd=str(repo), capture_output=True, text=True,
                          encoding="utf-8")


def test_e2e_perdu_exercices_exit_1(tmp_path):
    repo = _init_repo(tmp_path)
    _commit(repo, {"README.md": _read("perte_exercices_base.md")}, "base")
    head = _commit(repo, {"README.md": _read("perte_exercices_head.md")}, "reecriture")
    result = _run_organ(repo, "--commit", head)
    assert result.returncode == 1, result.stdout + result.stderr
    assert "PERDU [titre_exercice] Exercice 1" in result.stdout
    assert "PERDU [titre_exercice] Exercice 4" in result.stdout


def test_e2e_deplace_vers_annexe_exit_0(tmp_path):
    repo = _init_repo(tmp_path)
    _commit(repo, {"README.md": _read("deplace_base.md")}, "base")
    head = _commit(repo, {"README.md": _read("deplace_head.md"),
                          "Annexe.md": _read("deplace_annexe_head.md")}, "deplace")
    result = _run_organ(repo, "--commit", head)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "DEPLACE [titre_exercice] Exercice 1 — Le premier pas -> Annexe.md" in result.stdout


def test_e2e_grandit_sans_perte_exit_0(tmp_path):
    repo = _init_repo(tmp_path)
    base = _commit(repo, {"README.md": _read("grandit_base.md")}, "base")
    _commit(repo, {"README.md": _read("grandit_head.md")}, "grandit")
    result = _run_organ(repo, "--base", base, "--head", "HEAD")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "[VERDICT] 0 PERDU bloquant(s)" in result.stdout


def test_e2e_json_output(tmp_path):
    import json
    repo = _init_repo(tmp_path)
    _commit(repo, {"README.md": _read("perte_exercices_base.md")}, "base")
    head = _commit(repo, {"README.md": _read("perte_exercices_head.md")}, "reecriture")
    result = _run_organ(repo, "--commit", head, "--json")
    assert result.returncode == 1
    payload = json.loads(result.stdout)
    assert payload["perdus_bloquants"] >= 4
    assert payload["readmes"][0]["chemin"] == "README.md"


def test_e2e_ref_inconnue_exit_2(tmp_path):
    repo = _init_repo(tmp_path)
    _commit(repo, {"README.md": "# Vide\n"}, "base")
    result = _run_organ(repo, "--commit", "0" * 40)
    assert result.returncode == 2
