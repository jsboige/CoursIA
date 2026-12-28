"""Non-regression : le motif d'absence ne doit plusdependre de la longueur du chemin.

#31333 — `scripts/notebook_tools/check_kernel_drift.py` tronquait le message
d'erreur de git a 200 caracteres AVANT de chercher le motif
`exists on disk, but not in`. Or le message git est

    fatal: path '<chemin>' exists on disk, but not in '<ref>'

le motif commence a l'offset ``len(chemin) + 15`` et finit a
``len(chemin) + 41`` : il n'est visible dans les 200 premiers caracteres que
si ``len(chemin) <= 159``. Un chemin de 160 caracteres est pourtant LEGAL
(garde `scripts/ci/check_path_length.py` : limite 160) : le verdict « absent »
devenait alors un faux `infrastructure_error` (en CI : le message tronque
`... exists on disk, but n`, job 147955402895).

Ces tests figent le seuil : un chemin absent de 159, 160 et 164 caracteres
reste « absent », et le stderr complet reste disponible sur l'exception.
"""

import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import check_kernel_drift as ckd


# --- outillage du depot temporaire ---------------------------------------

def _git(repo, *args):
    subprocess.run(
        ["git", "-c", "commit.gpgsign=false", *args],
        cwd=str(repo), check=True, capture_output=True,
        text=True, encoding="utf-8", errors="replace",
    )


def _init_repo(tmp_path):
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.invalid")
    _git(repo, "config", "user.name", "test")
    (repo / "base.txt").write_text("base\n", encoding="utf-8")
    _git(repo, "add", "base.txt")
    _git(repo, "commit", "-q", "-m", "base")
    return repo


def _rel_path(length: int) -> str:
    """Chemin repo-relative de longueur EXACTE, un seul segment final.

    `git show <ref>:<chemin>` imprime le chemin tel qu'il est passe sur la
    ligne de commande : c'est donc cette longueur-la qui decale le motif
    dans le message.
    """
    suffix = "n.ipynb"
    assert length >= len(suffix) + 2, "chemin trop court pour le test"
    head = "d" * (length - len(suffix) - 1)
    return f"{head}/{suffix}"


def _repo_with_untracked_file(tmp_path, length):
    """Depot avec un fichier NON suivi d'un chemin de longueur donnee.

    `git show HEAD:<chemin>` echoue alors sur
    `fatal: path '<chemin>' exists on disk, but not in 'HEAD'`.
    """
    repo = _init_repo(tmp_path)
    rel = _rel_path(length)
    target = repo / rel
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text("x\n", encoding="utf-8")
    return repo, rel


# --- le seuil fige (#31333) ----------------------------------------------

@pytest.mark.parametrize("length", [158, 159, 160, 164])
def test_read_blob_long_absent_path_is_absent_not_infrastructure(tmp_path, length):
    """Un chemin absent de la revision reste « absent », quelle que soit sa longueur.

    Avant le correctif, 160 et 164 caracteres donnaient `BaseUnreadable`
    (faux `infrastructure_error`) : le motif etait coupe par la troncature.
    """
    repo, rel = _repo_with_untracked_file(tmp_path, length)
    assert len(rel) == length
    assert ckd.read_blob("HEAD", rel, cwd=str(repo)) is None


def test_read_blob_path_absent_from_disk_and_ref_is_absent(tmp_path):
    """Chemin absent du disque ET de la revision : motif « does not exist »."""
    repo = _init_repo(tmp_path)
    assert ckd.read_blob("HEAD", "absent.ipynb", cwd=str(repo)) is None


# --- le stderr complet reste disponible ---------------------------------

def test_git_failure_keeps_the_full_stderr_beyond_200_chars(tmp_path):
    """L'exception porte le stderr INTEGRAL ; seule la copie d'affichage est tronquee."""
    repo, rel = _repo_with_untracked_file(tmp_path, 200)
    with pytest.raises(ckd.GitFailure) as exc:
        ckd.git("show", f"HEAD:{rel}", cwd=str(repo))
    assert "exists on disk, but not in" in exc.value.stderr
    assert len(exc.value.stderr) > 200
    # la copie lisible reste tronquee : le motif y est absent
    assert "exists on disk, but not in" not in str(exc.value)


# --- fail-closed preserve ------------------------------------------------

def test_read_blob_unrelated_git_failure_stays_infrastructure(tmp_path, monkeypatch):
    """Une panne git qui n'est pas un « absent » reste un `infrastructure_error`."""

    def boom(*args, cwd=None):
        raise ckd.GitFailure("git failed (rc=128): boom", "fatal: the remote end hung up unexpectedly")

    monkeypatch.setattr(ckd, "git", boom)
    with pytest.raises(ckd.BaseUnreadable):
        ckd.read_blob("HEAD", "a.ipynb", cwd=str(tmp_path))
