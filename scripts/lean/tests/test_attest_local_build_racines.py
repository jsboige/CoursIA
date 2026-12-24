r"""Tests des RACINES de `scripts/lean/attest_local_build.py` (#34120).

Depuis le 23/12, la racine des disques des machines est tenue propre : tout
ce qu'un organe ecrit passe par `<clone principal>/.tmp/`. Trois emplacements
vivaient A COTE du depot -- donc a la racine du disque quand le clone y est
pose (`D:\coursia-lean-pivots`, `D:\attest-lean-cache`,
`D:\attest-lean-wt-pr-<PR>`).

Ce fichier pinne les quatre regles :
- le defaut vient du **clone principal**, resolu par git -- y compris depuis
  un worktree lie (la ou `REPO_ROOT.parent` designe le dossier du worktree,
  pas celui du clone) ;
- un dossier ANCIEN deja populate reste **trouve** : il sert tant que le
  nouveau n'existe pas, et une ligne dit lequel des deux sert ;
- les surcharges (variable d'environnement, option explicite) sont
  inchangees ;
- le nom du worktree reste **court** : `lean.exe` n'est pas `longPathAware`
  et le chemin de l'artefact ecrit compte (plafond mesure : 249 caracteres).

Fixtures synthetiques : de vrais depots git crees sous `tmp_path`. Aucun lake,
aucun reseau.
"""

import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import attest_local_build as organ  # noqa: E402


#: Longueur du chemin absolu, telle que `lean.exe` la voit.
def _longueur(chemin: Path) -> int:
    return len(str(chemin))


def _git(cwd: Path, *args: str) -> None:
    proc = subprocess.run(
        ["git", "-C", str(cwd), *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    assert proc.returncode == 0, "git {} a echoue : {}".format(
        " ".join(args), (proc.stderr or proc.stdout).strip()
    )


def _clone(tmp_path: Path) -> Path:
    """Un clone git minimal (un commit), pret a porter un worktree lie."""
    racine = tmp_path / "clone"
    racine.mkdir()
    _git(racine, "init")
    (racine / "README.md").write_text("x\n", encoding="utf-8")
    _git(racine, "add", "README.md")
    _git(
        racine,
        "-c",
        "user.email=tests@example.invalid",
        "-c",
        "user.name=tests",
        "commit",
        "-m",
        "init",
    )
    return racine


def _worktree_lie(clone: Path, chemin: Path) -> Path:
    """Un worktree lie du clone, pose ailleurs que dans le clone."""
    _git(clone, "worktree", "add", "--detach", str(chemin), "HEAD")
    return chemin


@pytest.fixture(autouse=True)
def _etat_propre(monkeypatch):
    """Les memos de l'organe sont globaux au processus : on les remet a zero.

    Sans cela, une racine annoncee par un test resterait annoncee pour les
    suivants, et le clone resolu d'une fixture synthetique fuiterait. La
    variable de surcharge est aussi neutralisee : un autre fichier de tests
    peut la laisser posee dans l'environnement (la CLI ecrit `os.environ`
    directement).
    """
    monkeypatch.delenv(organ.PIVOT_ROOT_ENV, raising=False)
    organ._RACINES_ANNONCEES.clear()
    organ._CLONE_PRINCIPAL.clear()
    yield
    organ._RACINES_ANNONCEES.clear()
    organ._CLONE_PRINCIPAL.clear()


def test_le_defaut_vient_du_clone_principal(tmp_path, monkeypatch):
    """Depuis le clone principal, le defaut est `<clone>/.tmp/...`."""
    clone = _clone(tmp_path)
    monkeypatch.setattr(organ, "REPO_ROOT", clone)

    assert organ.main_clone_root() == clone
    assert organ.scratch_root() == clone / ".tmp"
    assert organ.pivot_root() == clone / ".tmp" / "pivots"
    assert organ.build_cache_root() == clone / ".tmp" / "cache"
    assert organ._worktree_path(4242) == clone / ".tmp" / "wt-4242"
    assert organ._worktree_path_backend(4242, "wsl") == (
        clone / ".tmp" / "wt-4242-wsl"
    )


def test_le_defaut_vient_du_clone_principal_meme_depuis_un_worktree_lie(
    tmp_path, monkeypatch
):
    """Depuis un worktree lie, c'est le clone COMMUN qui fait foi.

    `REPO_ROOT.parent` y designe le dossier du worktree -- l'ancien defaut y
    ecrivait donc hors du clone. La resolution par git (`--git-common-dir`)
    ramene le scratch du clone principal.
    """
    clone = _clone(tmp_path)
    wt = _worktree_lie(clone, tmp_path / "wt-lie")
    monkeypatch.setattr(organ, "REPO_ROOT", wt)

    assert organ.main_clone_root() == clone
    assert organ.pivot_root() == clone / ".tmp" / "pivots"
    assert organ.build_cache_root() == clone / ".tmp" / "cache"
    assert organ._worktree_path(4242) == clone / ".tmp" / "wt-4242"
    # Et jamais du dossier du worktree : ce serait ecrit hors du clone.
    assert organ.pivot_root() != wt.parent / "coursia-lean-pivots"


def test_aucune_racine_par_defaut_n_est_a_la_racine_d_un_disque(
    tmp_path, monkeypatch
):
    """L'invariant du #34120 : rien n'est ecrit a la racine d'un disque."""
    clone = _clone(tmp_path)
    monkeypatch.setattr(organ, "REPO_ROOT", clone)

    for chemin in (
        organ.pivot_root(),
        organ.build_cache_root(),
        organ._worktree_path(4242),
        organ._worktree_path_backend(4242, "wsl"),
    ):
        assert organ.main_clone_root() in chemin.parents
        assert chemin != organ.main_clone_root().parent


def test_le_repli_sur_le_dossier_ancien_peuple(tmp_path, monkeypatch, capsys):
    """Un dossier ancien deja populate reste TROUVE, et il est nomme.

    Un cache chaud se reconstruit en heures : tant que le nouveau
    emplacement n'existe pas, l'ancien sert. Rien n'est deplace ni
    supprime.
    """
    clone = _clone(tmp_path)
    ancien = tmp_path / "coursia-lean-pivots"
    ancien.mkdir()
    (ancien / "marqueur").write_text("chaud\n", encoding="utf-8")
    monkeypatch.setattr(organ, "REPO_ROOT", clone)

    assert organ.pivot_root() == ancien
    sortie = capsys.readouterr()
    assert str(ancien) in sortie.err
    assert "racine des pivots" in sortie.err
    # La ligne ne se repete pas : l'organe resolve la racine plusieurs fois.
    organ.pivot_root()
    assert capsys.readouterr().err == ""
    # `stdout` porte le JSON de l'organe : l'annonce ne doit pas le polluer.
    assert sortie.out == ""


def test_le_nouveau_emplacement_est_prefere_a_l_ancien(tmp_path, monkeypatch, capsys):
    """Des que le nouveau existe, c'est lui qui sert -- l'ancien reste en
    place, non deplace."""
    clone = _clone(tmp_path)
    ancien = tmp_path / "coursia-lean-pivots"
    ancien.mkdir()
    (clone / ".tmp" / "pivots").mkdir(parents=True)
    monkeypatch.setattr(organ, "REPO_ROOT", clone)

    assert organ.pivot_root() == clone / ".tmp" / "pivots"
    sortie = capsys.readouterr()
    assert str(clone / ".tmp" / "pivots") in sortie.err
    assert ancien.exists()


def test_le_repli_du_cache_de_build_suit_la_meme_regle(tmp_path, monkeypatch, capsys):
    """Le cache de build a le meme sort que les pivots."""
    clone = _clone(tmp_path)
    ancien = tmp_path / "attest-lean-cache"
    ancien.mkdir()
    monkeypatch.setattr(organ, "REPO_ROOT", clone)

    assert organ.build_cache_root() == ancien
    assert "cache de build" in capsys.readouterr().err

    (clone / ".tmp" / "cache").mkdir(parents=True)
    organ._RACINES_ANNONCEES.clear()
    assert organ.build_cache_root() == clone / ".tmp" / "cache"


def test_la_surcharge_par_la_variable_reste_inchangee(tmp_path, monkeypatch):
    """`COURSIA_LEAN_PIVOT_ROOT` prime : aucun defaut ne passe devant."""
    clone = _clone(tmp_path)
    monkeypatch.setattr(organ, "REPO_ROOT", clone)
    monkeypatch.setenv(organ.PIVOT_ROOT_ENV, str(tmp_path / "ailleurs"))

    assert organ.pivot_root() == tmp_path / "ailleurs"


def test_la_surcharge_explicite_du_cache_reste_inchangee(tmp_path, monkeypatch):
    """Un cache impose est rendu tel quel, racine comprise."""
    clone = _clone(tmp_path)
    monkeypatch.setattr(organ, "REPO_ROOT", clone)

    explicite = tmp_path / "mon-cache"
    assert organ.build_cache_root(explicite) == explicite


def test_le_nom_du_worktree_reste_court(tmp_path, monkeypatch):
    """Le chemin ecrit par `lean.exe` compte : le nom ne doit pas grandir.

    `lean.exe` n'est pas `longPathAware` et le plafond d'ecriture mesure
    vaut 249 caracteres (`LEAN_WRITE_MAX_PATH`) : un defaut plus long que
    l'ancien rendrait chaque build un peu moins viable.
    """
    clone = _clone(tmp_path)
    monkeypatch.setattr(organ, "REPO_ROOT", clone)

    ancien = clone.parent / ("attest-lean-wt-pr-%d" % 4242)
    assert _longueur(organ._worktree_path(4242)) <= _longueur(ancien)
    ancien_wsl = clone.parent / ("attest-lean-wt-pr-%d-wsl" % 4242)
    assert _longueur(organ._worktree_path_backend(4242, "wsl")) <= _longueur(
        ancien_wsl
    )
    # Et la racine des pivots, elle non plus.
    ancien_pivots = clone.parent / "coursia-lean-pivots"
    assert _longueur(organ.pivot_root()) <= _longueur(ancien_pivots)


def test_le_worktree_reste_deterministe_par_pr(tmp_path, monkeypatch):
    """Le determinisme par PR ne depend plus du lieu d'execution."""
    clone = _clone(tmp_path)
    monkeypatch.setattr(organ, "REPO_ROOT", clone)

    assert organ._worktree_path(4242) == organ._worktree_path(4242)
    assert organ._worktree_path(4242) != organ._worktree_path(4243)


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(pytest.main([__file__, "-v"]))
