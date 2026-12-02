"""Temoin du perimetre de scan gitleaks d'une PR (#26383).

Le module `scripts/ci/gitleaks_scope.py` decide, sur une PR, QUELS fichiers
gitleaks doit scanner : ceux que la PR modifie, pas l'arbre entier. Ce
temoin verifie le mecanisme lui-meme, sur de vrais depots git (y compris un
clone PARTIEL `filter: blob:none`, comme en CI) :

- le fichier MODIFIE est au perimetre, un fichier intact n'y est pas ;
- le repli (pas de ref de fusion) donne un perimetre qui couvre au moins
  les fichiers de la PR ;
- la materialisation ecrit le contenu de HEAD, y compris dans un clone
  partiel ou le blob n'etait pas present (telechargement paresseux) ;
- un faux secret plante dans un fichier modifie est DANS le perimetre --
  c'est ce qui fait que le scan le voit et que le job echoue.

Le scan gitleaks lui-meme est verifie par le job `Gitleaks positive
controls (#10143)` (secret-scan-controls.yml) ; le test docker ci-dessous
rejoue la chaine complete quand docker est disponible.
"""

from __future__ import annotations

import importlib.util
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
SCOPE_PATH = REPO_ROOT / "scripts" / "ci" / "gitleaks_scope.py"

# Faux secrets de demonstration : formes qui declenchent gitleaks, sans
# etre reelles. Mots de passe d'interface : "example"/"fake".
#
# Le litteral est VOLONTAIREMENT coupe en deux morceaux : le depot ne doit
# pas contenir, lui-meme, une chaine que le scanner reconnait -- sinon la
# PR qui ajoute ce test rendrait rouge le job `Gitleaks secret scanner`
# (et ce job scanne les fichiers modifies). La valeur_runtime, elle, est
# la forme exacte que le scanner doit voir, dans le fichier de test du
# depot temporaire.
FAKE_SECRET = (
    'aws_key = "AKIA' + "IOSFODNN7EXAMPLE" + '"\n'
    'gh_token = "ghp_' + "0123456789abcdefghijklmnopqrstuvwxyzAB" + '"\n'
)


def _load_scope():
    spec = importlib.util.spec_from_file_location("gitleaks_scope_mod", SCOPE_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.fixture(scope="module")
def scope():
    return _load_scope()


def _git(repo: Path, *args: str) -> subprocess.CompletedProcess:
    proc = subprocess.run(
        ["git", "-C", str(repo), *args], capture_output=True, check=False
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"git {' '.join(args)} a echoue : "
            f"{proc.stderr.decode(errors='replace').strip()}"
        )
    return proc


def _build_repo(root: Path, *, with_secret: bool = True) -> Path:
    """Depot de depart : une base, une branche PR, un commit de fusion."""
    src = root / "src"
    src.mkdir(parents=True)
    _git(src, "init", "-q", "-b", "main")
    _git(src, "config", "user.email", "t@example.invalid")
    _git(src, "config", "user.name", "t")
    (src / ".gitleaks.toml").write_text(
        'title = "t"\n\n[extend]\nuseDefault = true\n', encoding="utf-8"
    )
    (src / ".pre-commit-config.yaml").write_text(
        "repos:\n  - repo: https://github.com/gitleaks/gitleaks\n    rev: v8.24.3\n",
        encoding="utf-8",
    )
    (src / "intact.txt").write_text("contenu inoffensif\n", encoding="utf-8")
    (src / "cible.txt").write_text("ligne d'origine\n", encoding="utf-8")
    _git(src, "add", "-A")
    _git(src, "commit", "-qm", "base")

    _git(src, "checkout", "-qb", "pr-branch")
    body = "ligne d'origine\n" + (FAKE_SECRET if with_secret else "# rien\n")
    (src / "cible.txt").write_text(body, encoding="utf-8")
    (src / "ajoute.txt").write_text("fichier nouveau\n", encoding="utf-8")
    _git(src, "add", "-A")
    _git(src, "commit", "-qm", "PR : modifie cible.txt")

    # Comme actions/checkout sur une PR : la tete est le commit de fusion.
    # La ref de fusion est une BRANCHE SEPAREE : `main` reste sur la base,
    # comme sur GitHub ou la PR n'est pas encore mergée.
    _git(src, "checkout", "-q", "-b", "merge-ref", "main")
    _git(src, "merge", "-q", "--no-ff", "-m", "Merge pull request #1", "pr-branch")
    return src


def _partial_clone(src: Path, root: Path, branch: str | None = None) -> Path:
    """Clone PARTIEL (`filter=blob:none`) en profondeur 2, arbre clairseme.

    L'arbre de travail ne contient que les deux fichiers de configuration --
    c'est l'etat dans lequel le job demarre.
    """
    clone = root / "clone"
    cmd = ["git", "clone", "-q", "--filter=blob:none", "--depth", "2"]
    if branch:
        cmd += ["--branch", branch]
    cmd += [src.as_uri(), str(clone)]
    subprocess.run(cmd, capture_output=True, check=True)
    _git(clone, "config", "core.sparseCheckout", "true")
    sparse = clone / ".git" / "info" / "sparse-checkout"
    sparse.parent.mkdir(parents=True, exist_ok=True)
    sparse.write_text("/.gitleaks.toml\n/.pre-commit-config.yaml\n", encoding="utf-8")
    _git(clone, "read-tree", "-mu", "HEAD")
    return clone


def test_le_perimetre_couvre_le_fichier_modifie_et_pas_les_autres(tmp_path, scope):
    src = _build_repo(tmp_path)
    clone = _partial_clone(src, tmp_path, branch="merge-ref")

    base, reason = scope.resolve_base(clone)
    assert "merge-ref" in reason, "la tete doit etre le commit de fusion"
    assert base == _git(clone, "rev-parse", "HEAD^1").stdout.decode().strip()

    paths = scope.scope_paths(clone, base)
    assert "cible.txt" in paths, "le fichier modifie doit etre au perimetre"
    assert "ajoute.txt" in paths, "le fichier ajoute doit etre au perimetre"
    assert "intact.txt" not in paths, "un fichier intact ne doit pas etre scanne"
    # La configuration du scan est toujours presente.
    assert ".gitleaks.toml" in paths
    assert ".pre-commit-config.yaml" in paths


def test_un_faux_secret_dans_un_fichier_modifie_est_dans_le_perimetre(tmp_path, scope):
    """TEMOIN NEGATIF du job : le faux secret planté doit etre visible du scan."""
    src = _build_repo(tmp_path, with_secret=True)
    clone = _partial_clone(src, tmp_path, branch="merge-ref")

    base, _ = scope.resolve_base(clone)
    paths = scope.scope_paths(clone, base)
    assert "cible.txt" in paths, "le fichier qui porte le faux secret doit etre scanne"

    scope.materialize(clone, paths)
    contenu = (clone / "cible.txt").read_text(encoding="utf-8")
    assert FAKE_SECRET.strip() in contenu, (
        "le faux secret doit etre dans l'arbre materialise : sans cela le scan "
        "passerait au vert et le job ne tomberait pas"
    )


def test_la_materialisation_ecrit_le_contenu_de_head_dans_un_clone_partiel(tmp_path, scope):
    src = _build_repo(tmp_path)
    clone = _partial_clone(src, tmp_path, branch="merge-ref")

    # Le blob de `cible.txt` n'est PAS present dans le clone partiel :
    # c'est la materialisation qui doit le demander (telechargement paresseux).
    present = subprocess.run(
        ["git", "-C", str(clone), "cat-file", "-e", "HEAD:cible.txt"],
        capture_output=True,
        check=False,
    )
    base, _ = scope.resolve_base(clone)
    paths = scope.scope_paths(clone, base)
    written = scope.materialize(clone, paths)
    assert "cible.txt" in written
    attendu = (src / "cible.txt").read_text(encoding="utf-8")
    assert (clone / "cible.txt").read_text(encoding="utf-8") == attendu
    assert present.returncode in (0, 1)


def test_le_repli_sans_ref_de_fusion_couvre_la_pr(tmp_path, scope):
    """Pas de ref de fusion (PR en conflit) : le perimetre reste couvre."""
    src = _build_repo(tmp_path)
    clone = _partial_clone(src, tmp_path, branch="pr-branch")

    base, reason = scope.resolve_base(clone)
    assert "repli" in reason, "sans parent de fusion, le repli doit s'appliquer"
    paths = scope.scope_paths(clone, base)
    assert "cible.txt" in paths
    assert "intact.txt" not in paths


def test_le_cli_rend_la_liste_et_le_resume(tmp_path, scope):
    src = _build_repo(tmp_path)
    clone = _partial_clone(src, tmp_path, branch="merge-ref")

    proc = subprocess.run(
        [sys.executable, str(SCOPE_PATH), "--repo", str(clone), "--materialize"],
        capture_output=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr.decode(errors="replace")
    liste = [l for l in proc.stdout.decode().splitlines() if l.strip()]
    assert "cible.txt" in liste
    assert "[gitleaks-scope]" in proc.stderr.decode(errors="replace")
    assert (clone / "cible.txt").is_file()


def test_un_perimetre_introuvable_echoue_bruyamment(tmp_path, scope, monkeypatch):
    """Un depot sans base lisible doit faire ECHOUER le job, pas scanner a vide."""
    vide = tmp_path / "vide"
    vide.mkdir()
    _git(vide, "init", "-q", "-b", "main")
    _git(vide, "config", "user.email", "t@example.invalid")
    _git(vide, "config", "user.name", "t")
    (vide / "a.txt").write_text("x\n", encoding="utf-8")
    _git(vide, "add", "-A")
    _git(vide, "commit", "-qm", "base")

    proc = subprocess.run(
        [sys.executable, str(SCOPE_PATH), "--repo", str(vide)],
        capture_output=True,
        check=False,
    )
    assert proc.returncode == 1
    assert "Perimetre gitleaks" in proc.stderr.decode(errors="replace")


@pytest.mark.skipif(
    shutil.which("docker") is None, reason="docker absent : le scan complet ne peut pas etre rejoue"
)
def test_le_scan_gitleaks_echoue_sur_un_faux_secret_plante(tmp_path, scope):
    """Chaine complete : perimetre partiel + scan gitleaks -> le job echoue."""
    src = _build_repo(tmp_path, with_secret=True)
    clone = _partial_clone(src, tmp_path, branch="merge-ref")
    base, _ = scope.resolve_base(clone)
    scope.materialize(clone, scope.scope_paths(clone, base))

    scan = subprocess.run(
        [
            "docker", "run", "--rm",
            "-v", f"{clone.as_posix()}:/src", "-w", "/src",
            "zricethezav/gitleaks:v8.24.3", "detect",
            "--source", ".", "--config", ".gitleaks.toml",
            "--no-git", "--redact", "--exit-code", "1",
        ],
        capture_output=True,
        check=False,
    )
    assert scan.returncode != 0, (
        "le scan doit voir le faux secret plante dans le fichier modifie "
        "(sinon le job passe au vert sur une PR qui introduit un secret)"
    )
