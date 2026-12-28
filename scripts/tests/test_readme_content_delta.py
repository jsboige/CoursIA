"""Tests de l'organe readme_content_delta.py (#33379).

Inventaire pur (titres, liens, carnets, blocs de code, tableaux, nombres),
verdicts DEPLACE/PERDU avec une recherche injectee, et bout en bout sur un
depot git temporaire local (aucun acces reseau : les temoins reels sont
verifies manuellement, cf. acceptance #33379).
"""

from __future__ import annotations

import json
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


def test_link_target_resolved_from_source_dir():
    assert mod._norm_link_target("Guide.md", "series/README.md") == "series/Guide.md"
    assert mod._norm_link_target("../Guide.md", "series/sub/README.md") == "series/Guide.md"
    assert mod._norm_link_target("./Guide.md", "README.md") == "Guide.md"
    assert mod._norm_link_target("https://example.invalid/x", "series/README.md") == "https://example.invalid/x"


def test_bare_notebook_name_distinct_from_long_name():
    """Le nom nu n'est pas couvert par le nom long (temoin Aspire #33249)."""
    base = mod.inventory(_read("notebook_base.md"))
    head = mod.inventory(_read("notebook_head.md"))
    long_name = "SemanticKernel-04-Filters-Observability-Python.ipynb"
    assert long_name in [i.key for i in base.by_class("carnet")]
    assert long_name in [i.key for i in head.by_class("carnet")]
    removed = mod.removed_items(base, head)
    assert [i.key for i in removed if i.cls == "carnet"] == ["04-Filters-Observability.ipynb"]
    # Et la forme longue, presente des deux cotes, n'est pas un retrait.
    assert all(i.key != long_name for i in removed)


def test_notebook_regex_accepts_relative_prefixes_and_keeps_boundary():
    inv = mod.inventory("| `../X/Nom.ipynb` | `My-Nom.ipynb` |\n", "README.md")
    assert [i.key for i in inv.by_class("carnet")] == ["Nom.ipynb", "My-Nom.ipynb"]
    bare = mod.Item("carnet", "Nom.ipynb", "Nom.ipynb", "Nom.ipynb")
    assert mod._line_accepts(bare, "voir ../X/Nom.ipynb", "README.md")
    assert not mod._line_accepts(bare, "voir My-Nom.ipynb", "README.md")


def test_exercise_headings_au_pluriel_sont_bloquantes():
    inv = mod.inventory(
        "# Doc\n\n## Exercices\n\n## Checklists\n\n## Demarrage rapide\n",
        "README.md")
    assert [i.value for i in inv.by_class("titre_exercice")] == [
        "Exercices", "Checklists", "Demarrage rapide"]


def test_heading_regex_ne_retire_les_dieses_que_precedes_d_un_espace():
    inv = mod.inventory("## C##\n\n## Titre ##\n", "README.md")
    assert [i.value for i in inv.by_class("titre")] == ["C##", "Titre"]


def test_inventory_ignore_les_blocs_de_code_vides():
    inv = mod.inventory("```bash\n\n   \n```\n", "README.md")
    assert inv.by_class("bloc_code") == []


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
            if any(mod._line_accepts(item, line, path) for line in text.splitlines()):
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
    base = mod.inventory(_read("deplace_base.md"), "README.md")
    head = mod.inventory(_read("deplace_head.md"), "README.md")
    tree = {"Annexe.md": _read("deplace_annexe_head.md")}
    removed = mod.removed_items(base, head)
    verdicts = mod.classify_removed(
        removed, _fake_hits(removed, tree, "README.md"))
    assert verdicts
    assert all(v["verdict"] == "DEPLACE" and v["deplace_vers"] == "Annexe.md"
               for v in verdicts)


def test_classify_deplace_ligne_tableau_avec_majuscules():
    base = mod.inventory(
        "| Critere | Seuil |\n|---|---|\n| Couverture | 90 % |\n", "README.md")
    tree = {"Annexe.md": "| Critere | Seuil |\n|---|---|\n| Couverture | 90 % |\n"}
    removed = mod.removed_items(base, mod.Inventory())
    verdicts = mod.classify_removed(
        removed, _fake_hits(removed, tree, "README.md"))
    assert any(v["classe"] == "ligne_tableau" for v in verdicts)
    assert all(v["verdict"] == "DEPLACE" and v["deplace_vers"] == "Annexe.md"
               for v in verdicts)


def test_ipynb_line_decodes_heading_and_code_line():
    base = mod.inventory(
        "## Exercice 2 — Creer un assistant\n\n```bash\npython x.py --help\n```\n",
        "README.md")
    heading = next(i for i in base.by_class("titre_exercice")
                   if i.value == "Exercice 2 — Creer un assistant")
    block = base.by_class("bloc_code")[0]
    assert mod._line_accepts(
        heading, '    "## Exercice 2 — Creer un assistant\\n",', "Carnet.ipynb")
    assert mod._line_accepts(
        block, '    "python x.py --help\\n",', "Carnet.ipynb")
    assert not mod._line_accepts(
        heading, '    "## Exercice 2 — Creer un assistant\\n",', "README.md")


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


def test_e2e_pr_fetche_la_ref_pull(tmp_path):
    source = _init_repo(tmp_path)
    _commit(source, {"README.md": _read("perte_exercices_base.md")}, "base")
    remote = tmp_path / "origin.git"
    subprocess.run(["git", "init", "-q", "--bare", "-b", "main", str(remote)],
                   check=True)
    _git(source, "remote", "add", "origin", str(remote))
    _git(source, "push", "-q", "origin", "main:refs/heads/main")
    _commit(source, {"README.md": _read("perte_exercices_head.md")}, "reecriture")
    _git(source, "push", "-q", "origin", "HEAD:refs/pull/42/head")
    clone = tmp_path / "clone"
    subprocess.run(["git", "clone", "-q", str(remote), str(clone)], check=True)
    absent = subprocess.run(
        ["git", "-C", str(clone), "show-ref", "--verify", "--quiet",
         "refs/pull/42/head"], check=False)
    assert absent.returncode != 0
    result = _run_organ(clone, "--pr", "42")
    assert result.returncode == 1, result.stdout + result.stderr
    assert "PERDU [titre_exercice] Exercice 1" in result.stdout


def test_e2e_perte_section_exercices_pluriel_exit_1(tmp_path):
    repo = _init_repo(tmp_path)
    _commit(repo, {"README.md": "# Doc\n\n## Exercices\n\nFaites ceci.\n"}, "base")
    head = _commit(repo, {"README.md": "# Doc\n\nVersion courte.\n"}, "perte")
    result = _run_organ(repo, "--commit", head)
    assert result.returncode == 1, result.stdout + result.stderr
    assert "PERDU [titre_exercice] Exercices" in result.stdout


def test_e2e_deplacement_vers_carnet_ipynb_exit_0(tmp_path):
    repo = _init_repo(tmp_path)
    base_md = (
        "# Serie\n\n"
        "## Exercice 2 — Creer un assistant\n\n"
        "```bash\n"
        'print("bonjour")\n'
        "```\n")
    head_md = "# Serie\n\nLe contenu vit dans le carnet.\n"
    notebook = json.dumps({
        "cells": [
            {"cell_type": "markdown", "metadata": {}, "source": [
                "## Exercice 2 — Creer un assistant\n"]},
            {"cell_type": "code", "execution_count": None, "metadata": {},
             "outputs": [], "source": [
                'print("bonjour")\n']},
        ],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
    }, ensure_ascii=False, indent=1) + "\n"
    _commit(repo, {"README.md": base_md}, "base")
    head = _commit(repo, {"README.md": head_md, "Carnet.ipynb": notebook},
                   "deplace")
    result = _run_organ(repo, "--commit", head)
    assert result.returncode == 0, result.stdout + result.stderr
    assert ("DEPLACE [titre_exercice] Exercice 2 — Creer un assistant"
            " -> Carnet.ipynb") in result.stdout
    assert 'DEPLACE [bloc_code] print("bonjour") -> Carnet.ipynb' in result.stdout


def test_e2e_lien_resolu_depuis_le_dossier_du_fichier(tmp_path):
    repo = _init_repo(tmp_path)
    _commit(repo, {"series/README.md": "# Serie\n\n[Guide](Guide.md)\n"}, "base")
    head = _commit(repo, {
        "series/README.md": "# Serie\n\nPlus de lien.\n",
        "series/sub/README.md": "# Sous\n\n[Guide](../Guide.md)\n",
    }, "deplace")
    result = _run_organ(repo, "--commit", head)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "DEPLACE [lien] Guide.md -> series/sub/README.md" in result.stdout


def test_e2e_lien_absent_n_est_pas_masque_par_un_autre_fichier(tmp_path):
    repo = _init_repo(tmp_path)
    _commit(repo, {"series/README.md": "# Serie\n\n[Accueil](../README.md)\n"},
            "base")
    head = _commit(repo, {
        "series/README.md": "# Serie\n\nPlus de lien.\n",
        "series/sub/README.md": "# Sous\n\n[Parent](../README.md)\n",
    }, "perte")
    result = _run_organ(repo, "--commit", head)
    assert result.returncode == 1, result.stdout + result.stderr
    assert "PERDU [lien] ../README.md" in result.stdout
    assert "DEPLACE [lien] ../README.md" not in result.stdout


def test_e2e_titre_change_de_niveau_dans_le_meme_readme_exit_0(tmp_path):
    repo = _init_repo(tmp_path)
    _commit(repo, {"README.md": "# Serie\n\n## Exercice 1 — Premier pas\n\nTexte.\n"},
            "base")
    head = _commit(repo, {
        "README.md": "# Serie\n\n### Exercice 1 — Premier pas\n\nTexte.\n",
    }, "niveau")
    result = _run_organ(repo, "--commit", head)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "PERDU [titre_exercice]" not in result.stdout


def test_search_items_leve_input_error_si_git_grep_echoue(tmp_path):
    repo = _init_repo(tmp_path)
    _commit(repo, {"README.md": "# Doc\n"}, "base")
    item = mod.Item("titre", "Doc", "1:doc", "doc")
    with pytest.raises(mod.InputError):
        mod.search_items(repo, "refs/inconnue/head", [item], "README.md")


def test_e2e_pr_refraichit_la_ref_apres_un_second_push(tmp_path):
    """Un second push de l'auteur doit etre vu : la ref locale est
    refaite a chaque passage (relecture myia-ai-01 du 2026-12-22)."""
    source = _init_repo(tmp_path)
    _commit(source, {"README.md": _read("perte_exercices_base.md")}, "base")
    remote = tmp_path / "origin.git"
    subprocess.run(["git", "init", "-q", "--bare", "-b", "main", str(remote)],
                   check=True)
    _git(source, "remote", "add", "origin", str(remote))
    _git(source, "push", "-q", "origin", "main:refs/heads/main")
    _commit(source, {"README.md": _read("perte_exercices_head.md")}, "reecriture")
    _git(source, "push", "-q", "origin", "HEAD:refs/pull/42/head")
    clone = tmp_path / "clone"
    subprocess.run(["git", "clone", "-q", str(remote), str(clone)], check=True)

    premier = _run_organ(clone, "--pr", "42")
    assert premier.returncode == 1, premier.stdout + premier.stderr
    assert "PERDU [titre_exercice] Exercice 1" in premier.stdout

    # L'auteur restaure le titre et pousse ; le passage suivant doit lire la
    # NOUVELLE tete, pas l'ancienne ref locale.
    _commit(source, {"README.md": _read("perte_exercices_base.md")}, "restauration")
    _git(source, "push", "-q", "origin", "HEAD:refs/pull/42/head")
    nouveau = _git(source, "rev-parse", "HEAD")

    second = _run_organ(clone, "--pr", "42")
    assert second.returncode == 0, second.stdout + second.stderr
    assert "PERDU [titre_exercice]" not in second.stdout
    # Le SHA mesure est affiche : on sait quel commit a ete lu.
    assert nouveau[:12] in second.stdout


# ---------------------------------------------------------------------------
# Perimetre de recherche (#34824) : la forme non bornee ne rendait rien
# en 15 min sur une branche de six README.
# ---------------------------------------------------------------------------

def test_perimetre_borne_par_defaut_au_dossier_du_readme(tmp_path):
    """Le defaut est borne au dossier ; la forme complete est en option.

    Avant le correctif, la recherche portait sur tout l'arbre : ce test
    echouait (l'element hors dossier etait retrouve, donc DEPLACE).
    """
    repo = _init_repo(tmp_path)
    _commit(repo, {"series/README.md": "# Serie\n\n## Exercice 1 — Premier pas\n\nTexte.\n"},
             "base")
    head = _commit(repo, {
        "series/README.md": "# Serie\n\nVersion courte.\n",
        "docs/Autre.md": "# Autre\n\n## Exercice 1 — Premier pas\n\nTexte.\n",
    }, "deplace hors dossier")
    borne = _run_organ(repo, "--commit", head)
    assert "PERDU [titre_exercice] Exercice 1" in borne.stdout
    complet = _run_organ(repo, "--commit", head, "--scope", "depot")
    assert "DEPLACE [titre_exercice] Exercice 1" in complet.stdout


def test_sortie_identique_entre_perimetres_sur_un_cas_temoin(tmp_path):
    """Quand le contenu reste dans le dossier, les deux perimetres concordent."""
    repo = _init_repo(tmp_path)
    _commit(repo, {"series/README.md": "# Serie\n\n## Exercice 1 — Premier pas\n\nTexte.\n"},
             "base")
    head = _commit(repo, {
        "series/README.md": "# Serie\n\nVersion courte.\n",
        "series/Serie.md": "# Serie\n\n## Exercice 1 — Premier pas\n\nTexte.\n",
    }, "deplace dans le dossier")
    borne = json.loads(_run_organ(repo, "--commit", head, "--json").stdout)
    complet = json.loads(_run_organ(repo, "--commit", head, "--scope", "depot",
                                   "--json").stdout)
    assert borne["perimetre"]["mode"] == "dossier"
    assert complet["perimetre"]["mode"] == "depot"
    borne.pop("perimetre")
    complet.pop("perimetre")
    assert borne == complet
    assert borne["readmes"][0]["perdus_bloquants"] == 0
    assert (borne["readmes"][0]["elements_retires"][0]["deplace_vers"]
            == "series/Serie.md")


def test_recherche_groupee_par_dossier(tmp_path, monkeypatch):
    """Six README d'un meme dossier : une seule recherche, pas six."""
    repo = _init_repo(tmp_path)
    base_files = {f"series/README-{i}.md": f"# S{i}\n\n## Exercice {i} — Pas {i}\n\nTexte.\n"
                  for i in range(1, 7)}
    _commit(repo, base_files, "base")
    head_files = {path: "# Version courte.\n" for path in base_files}
    head = _commit(repo, head_files, "reecriture")
    calls: list[str] = []
    original = mod._grep

    def spy(repo_path, head_ref, patterns, pathspec):
        calls.append(pathspec)
        return original(repo_path, head_ref, patterns, pathspec)

    monkeypatch.setattr(mod, "_grep", spy)
    result = mod.analyze(repo, mod._first_parent(repo, head), head)
    assert calls == ["series"]
    assert len(result["readmes"]) == 6
    assert result["perdus_bloquants"] == 6


def test_sortie_annonce_le_perimetre_et_son_caractere_majorant(tmp_path):
    repo = _init_repo(tmp_path)
    _commit(repo, {"series/README.md": "# Serie\n\n## Exercice 1 — Premier pas\n\nTexte.\n"},
             "base")
    head = _commit(repo, {"series/README.md": "# Serie\n\nVersion courte.\n"}, "court")
    result = _run_organ(repo, "--commit", head)
    assert "[PERIMETRE]" in result.stdout
    assert "series" in result.stdout
    assert "majorant" in result.stdout
    complet = _run_organ(repo, "--commit", head, "--scope", "depot")
    assert "[PERIMETRE] tout le depot" in complet.stdout


def test_lecture_par_lot_rend_le_meme_contenu_que_git_show(tmp_path):
    """La lecture en un seul processus remplace `git show` fichier par fichier.

    Elle doit rendre le meme contenu, octet pour octet, et None pour un
    chemin absent de la revision (comme le retour None de `git show` en
    echec).
    """
    repo = _init_repo(tmp_path)
    head = _commit(repo, {"series/README.md": "# Serie\n\nTexte accentue.\n",
                          "series/Autre.md": "# Autre\n"}, "base")
    lus = mod._read_many_at_ref(repo, head,
                                ["series/README.md", "series/Autre.md",
                                 "series/Absent.md"])
    for path in ("series/README.md", "series/Autre.md"):
        attendu = subprocess.run(
            ["git", "-C", str(repo), "show", f"{head}:{path}"],
            capture_output=True, check=True).stdout.decode("utf-8")
        assert lus[path] == attendu
    assert lus["series/Absent.md"] is None


def test_ref_inconnue_non_resolue(tmp_path):
    """`_ref_resolves` se leve de `rev-parse` : le nom se suffit."""
    repo = _init_repo(tmp_path)
    _commit(repo, {"README.md": "# Doc\n"}, "base")
    assert mod._ref_resolves(repo, "HEAD")
    assert not mod._ref_resolves(repo, "refs/inconnue/head")
