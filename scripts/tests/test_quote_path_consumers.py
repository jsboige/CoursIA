"""Les consommateurs Git lisent les chemins accentués malgré quotePath."""

import os
import subprocess
import sys
from pathlib import Path

import pytest

SCRIPTS = Path(__file__).resolve().parents[1]
_chemin_initial = sys.path[:]
try:
    # conftest expose déjà scripts/, ci/ et coordination/.
    sys.path.insert(0, str(SCRIPTS / "lean"))
    import anti_entropy_register as registre
    import check_added_axioms_cliquet as cliquet
    import check_docs_links as liens
    import check_grothendieck_readme as grothendieck
    import orphan_branch_scan as orphelins
finally:
    sys.path[:] = _chemin_initial


def chemin_cite(chemin):
    """Forme C produite par Git pour nos chemins UTF-8."""
    return '"' + ''.join(chr(o) if 32 <= o < 127 else f"\\{o:03o}"
                         for o in chemin.encode("utf-8")) + '"'


@pytest.fixture
def depot(tmp_path, monkeypatch):
    for cle in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR",
                "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES",
                "GIT_TEMPLATE_DIR", "GIT_CONFIG_COUNT", "GIT_CONFIG", "GIT_CONFIG_PARAMETERS"):
        monkeypatch.delenv(cle, raising=False)
    monkeypatch.setenv("GIT_CONFIG_NOSYSTEM", "1")
    monkeypatch.setenv("GIT_CONFIG_GLOBAL", os.devnull)

    def git(*args):
        return subprocess.run(["git", *args], cwd=tmp_path, check=True,
                              capture_output=True, text=True, encoding="utf-8").stdout.strip()

    def ecrire(chemin, contenu):
        fichier = tmp_path / chemin
        fichier.parent.mkdir(parents=True, exist_ok=True)
        fichier.write_text(contenu, encoding="utf-8")

    git("init", "-q")
    for cle, valeur in (("user.name", "Test"), ("user.email", "test@example.org"),
                        ("commit.gpgsign", "false"), ("core.autocrlf", "false"),
                        ("core.quotePath", "true")):
        git("config", "--local", cle, valeur)
    carnet = "MyIA.AI.Notebooks/GameTheory/Dynamics/Créateur de mail personnalisé.ipynb"
    ecrire(carnet, "{}\n")
    ecrire("Épreuve.lean", "-- base\n")
    ecrire("donnée suivie.txt", "base\n")
    ecrire("source.md", "[cible](café.md)\n[absente](absente.md)\n")
    ecrire("café.md", "présente\n")
    for chemin in ("Études/Grothendieck/Foo.lean", "Études/Grothendieck/Foo_en.lean",
                   "Études/Grothendieck.lean"):
        ecrire(chemin, "-- module\n")
    git("add", "-A")
    git("commit", "-qm", "base")
    base = git("rev-parse", "HEAD")
    git("update-ref", "refs/remotes/origin/main", base)
    ecrire("Épreuve.lean", "-- base\ntheorem foo : True := by sorry\n")
    ecrire("donnée suivie.txt", "modifiée\n")
    (tmp_path / "café.md").unlink()
    git("add", "-A")
    git("commit", "-qm", "tête")
    head = git("rev-parse", "HEAD")
    return tmp_path, base, head, carnet, git, ecrire


def test_cliquet(depot):
    repo, base, head, _, git, _ = depot
    assert chemin_cite("Épreuve.lean") in git(
        "diff", "--name-only", "--diff-filter=AM", f"{base}...{head}").splitlines()
    rapport = cliquet.scan_added_lines(base, head, repo_root=repo)
    assert any(h.file == "Épreuve.lean" and h.token == "sorry" for h in rapport.hits)


def test_inventaire_grothendieck(depot, monkeypatch):
    repo, _, head, _, git, _ = depot
    assert chemin_cite("Études/Grothendieck/Foo.lean") in git(
        "ls-tree", "-r", "--name-only", head, "Études").splitlines()
    monkeypatch.setattr(grothendieck, "REPO_ROOT", repo)
    assert grothendieck._git_ls_tree_disk(repo / "Études", head) == ({"Foo"}, {"Foo"}, 1)


def test_difference_branche(depot, monkeypatch):
    repo, base, head, _, git, _ = depot
    assert "M\t" + chemin_cite("donnée suivie.txt") in git(
        "diff", "--name-status", base, head).splitlines()
    monkeypatch.chdir(repo)
    assert {"path": "donnée suivie.txt", "status": "DIFF"} in orphelins.content_diff("branche", head)


def test_mesure_registre(depot, monkeypatch):
    repo, _, _, carnet, git, _ = depot
    rayon = "MyIA.AI.Notebooks/GameTheory/Dynamics/"
    assert chemin_cite(carnet) in git(
        "ls-tree", "-r", "--name-only", "origin/main", "--", rayon).splitlines()
    monkeypatch.setattr(registre, "RACINE", repo)
    entree = next(e for e in registre.REGISTRE if e.cle == "dynamics-escalier")
    assert registre.mesurer(entree) == (1.0, "", "")


def test_arbre_aligne(depot, monkeypatch):
    repo, base, _, carnet, git, ecrire = depot
    monkeypatch.setattr(registre, "RACINE", repo)
    rayon = "MyIA.AI.Notebooks/GameTheory/Dynamics/"
    commande = ("outil", "--base", base)
    assert registre.arbre_aligne(commande, rayon)[0]
    ecrire(carnet, '{"modifié": true}\n')
    assert chemin_cite(carnet) in git("diff", "--name-only", base, "--", rayon).splitlines()
    aligne, raison = registre.arbre_aligne(commande, rayon)
    assert not aligne and carnet in raison


def test_liens_preexistants(depot, monkeypatch):
    repo, base, _, _, git, _ = depot
    assert chemin_cite("café.md") in git("ls-tree", "-r", "--name-only", base).splitlines()
    monkeypatch.setattr(liens, "REPO_ROOT", repo)
    refs = liens.scan_content((repo / "source.md").read_text(encoding="utf-8"), "source.md")
    assert {ref.target for ref in refs} == {"café.md", "absente.md"}
    assert liens.preexisting_broken(refs, base) == {("source.md", "absente.md")}
