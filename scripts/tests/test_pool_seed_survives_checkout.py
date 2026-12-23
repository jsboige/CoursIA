"""#26468 : le semis du miroir doit survivre au premier `actions/checkout@v4`.

Mesure du 20/12/2026 -- 17 logs de jobs `Scripts Tests (CPU)` sur l'hote
`myia-po-2026-wsl`, fenetre du 18/12 06:00Z au 19/12 23:39Z, sans exception :

- 11/11 jobs dont le work dir vient de `seed_work` (pool.sh) portent
  `remote.origin.url = https://github.com/jsboige/CoursIA.git` ; checkout@v4
  les efface (`Deleting the contents`), re-initialise le depot, fetch en
  `blob:none` : `git checkout` reste muet 185,9 a 721,6 s (24 051 fichiers) ;
- 6/6 jobs dont le work dir porte l'URL sans `.git` sont conserves :
  phase muette 0,0 a 2,1 s.

Regle de l'action (actions/checkout@v4, commit 11d5960a, fichier
`src/git-directory-helper.ts` l.27-31) : `remove = true` des que
`repositoryUrl !== git config --local --get remote.origin.url` (comparaison
textuelle, `git-command-manager.ts` l.516-532). `repositoryUrl` vaut
`https://github.com/<owner>/<repo>` SANS `.git` (`url-helper.ts` l.20) ; le
log du job 155867824977 l.103 le confirme : `git remote add origin
https://github.com/jsboige/CoursIA`.

Le semis pose l'URL de `MIRROR_REMOTE`, dont la valeur par defaut porte le
suffixe (pool.sh l.99, entrypoint.sh l.248). Le depot seme -- et son fichier
`objects/info/alternates` vers le miroir -- est donc detruit au premier job
qui devrait en beneficier.

Ce temoin execute les VRAIS scripts (le vrai `pool.sh` en sonde `seed`, le
vrai bloc `TEST-ENTRYPOINT-MIRROR` de `entrypoint.sh`) sur une fixture
locale, puis rejoue la decision de l'action et sa sequence de conservation.
Aucun reseau : l'origin pose est l'URL GitHub, jamais contactee par ce qui
est rejoue.
"""
from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
POOL_SH = Path(os.environ.get("POOL_SH") or REPO_ROOT / "scripts/ci/docker/linux-runner/persist/po-2026/pool.sh")
ENTRYPOINT_SH = Path(os.environ.get("ENTRYPOINT_SH") or REPO_ROOT / "scripts/ci/docker/linux-runner/entrypoint.sh")

# L'URL que actions/checkout@v4 ecrit et compare (url-helper.ts l.20 ; log du
# job 155867824977 l.103). C'est la seule valeur qui garde un depot existant.
URL_CHECKOUT_V4 = "https://github.com/jsboige/CoursIA"

MARQUEUR_DEBUT = "# TEST-ENTRYPOINT-MIRROR-START"
MARQUEUR_FIN = "# TEST-ENTRYPOINT-MIRROR-END"


def _bash_posix() -> str | None:
    """Un bash qui execute un script local et rend une sortie lisible."""
    candidats: list[str] = []
    if os.name == "nt":
        for chemin in (r"C:\Program Files\Git\bin\bash.exe",
                       r"C:\Program Files\Git\usr\bin\bash.exe"):
            if Path(chemin).exists():
                candidats.append(chemin)
    trouve = shutil.which("bash")
    if trouve:
        candidats.append(trouve)
    for candidat in candidats:
        try:
            probe = subprocess.run([candidat, "-c", "echo probe"],
                                   capture_output=True, text=True,
                                   encoding="utf-8", errors="replace", timeout=20)
        except (OSError, subprocess.SubprocessError):
            continue
        if probe.returncode == 0 and probe.stdout.strip() == "probe":
            return candidat
    return None


BASH = _bash_posix()
pytestmark = pytest.mark.skipif(BASH is None,
                                reason="aucun bash POSIX executable (le bash du PATH "
                                       "peut etre le lanceur WSL)")


def _git(*args: str, cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["git", *args], cwd=str(cwd) if cwd else None, check=True,
                          capture_output=True, text=True, encoding="utf-8",
                          errors="replace", timeout=120)


def _origin(repo: Path) -> str:
    return _git("config", "--local", "--get", "remote.origin.url", cwd=repo).stdout.strip()


def _copie_lf(source: Path, dest: Path) -> None:
    dest.write_text(source.read_text(encoding="utf-8"), encoding="utf-8", newline="\n")


def _terrain(tmp_path: Path) -> Path:
    """Un depot source a deux fichiers, pose en miroir bare sous un HOME fictif.

    Rend le HOME : `<home>/CoursIA-runners-p0/objects-mirror.git` est le chemin
    exact que pool.sh attend (l.8 et l.98), donc `seed_work` travaille vraiment.
    """
    src = tmp_path / "src"
    (src / "sous").mkdir(parents=True)
    (src / "f1.txt").write_text("un\n", encoding="utf-8")
    (src / "sous" / "f2.txt").write_text("deux\n", encoding="utf-8")
    _git("init", "-q", "-b", "main", cwd=src)
    _git("-c", "user.email=t@t", "-c", "user.name=t", "add", "-A", cwd=src)
    _git("-c", "user.email=t@t", "-c", "user.name=t", "commit", "-q", "-m", "c1", cwd=src)
    home = tmp_path / "home"
    (home / "CoursIA-runners-p0").mkdir(parents=True)
    _git("clone", "--bare", "-q", str(src), str(home / "CoursIA-runners-p0" / "objects-mirror.git"))
    return home


def _semer(tmp_path: Path, home: Path) -> dict[str, str]:
    """Execute le VRAI pool.sh (sonde seed) et le VRAI bloc miroir d'entrypoint.sh.

    Les chemins passes aux scripts sont POSIX, calcules DANS bash (`$(pwd)` du
    repertoire de la fixture) : aucune conversion Windows/POSIX a supposer.
    `MIRROR_REMOTE` et `COURSIA_RUNNER_MIRROR_REMOTE` sont retirees de
    l'environnement : les valeurs PAR DEFAUT des scripts sont exercees -- c'est
    elles que le parc utilise quand l'operateur ne les surcharge pas.
    """
    _copie_lf(POOL_SH, tmp_path / "pool.sh")
    lignes = ENTRYPOINT_SH.read_text(encoding="utf-8").splitlines()
    debut = next(i for i, ligne in enumerate(lignes) if MARQUEUR_DEBUT in ligne)
    fin = next(i for i, ligne in enumerate(lignes) if MARQUEUR_FIN in ligne)
    (tmp_path / "bloc.sh").write_text("\n".join(lignes[debut:fin + 1]) + "\n",
                                      encoding="utf-8", newline="\n")
    (tmp_path / "entry-work").mkdir(exist_ok=True)
    wrapper = """set -u
export HOME="$(pwd)/home"
POOL_PROBE=seed bash "$(pwd)/pool.sh" > pool.out 2>&1; echo "pool_rc=$?"
ACTIONS_RUNNER_INPUT_WORK="$(pwd)/entry-work" \\
COURSIA_RUNNER_MIRROR_PATH="$HOME/CoursIA-runners-p0/objects-mirror.git" \\
bash "$(pwd)/bloc.sh" > entry.out 2>&1; echo "entry_rc=$?"
"""
    (tmp_path / "wrapper.sh").write_text(wrapper, encoding="utf-8", newline="\n")
    env = {k: v for k, v in os.environ.items()
           if k not in ("MIRROR_REMOTE", "COURSIA_RUNNER_MIRROR_REMOTE",
                        "COURSIA_RUNNER_MIRROR_PATH", "COURSIA_RUNNER_MIRROR_SLUG",
                        "POOL_PROBE", "ACTIONS_RUNNER_INPUT_WORK")}
    proc = subprocess.run([BASH, "wrapper.sh"], cwd=str(tmp_path), env=env,
                          capture_output=True, text=True, encoding="utf-8",
                          errors="replace", timeout=180)
    assert proc.returncode == 0, f"wrapper: rc={proc.returncode}\n{proc.stdout}\n{proc.stderr}"
    return {"pool": (tmp_path / "pool.out").read_text(encoding="utf-8", errors="replace"),
            "entry": (tmp_path / "entry.out").read_text(encoding="utf-8", errors="replace"),
            "stdout": proc.stdout}


def _decision_checkout_v4(repo: Path) -> str:
    """La decision de `prepareExistingDirectory` (git-directory-helper.ts l.27-31)."""
    if not (repo / ".git").is_dir():
        return "remove"
    if URL_CHECKOUT_V4 != _origin(repo):
        return "remove"
    return "keep"


def _sequence_de_conservation(repo: Path) -> None:
    """Ce que l'action fait d'un depot qu'elle garde (meme fichier, l.48-108).

    Detache HEAD, supprime les branches locales, `clean -ffdx`, `reset --hard
    HEAD`. Un echec de branche est un avertissement dans l'action : il est
    tolere ici aussi.
    """
    attachee = subprocess.run(["git", "-C", str(repo), "symbolic-ref", "-q", "HEAD"],
                              capture_output=True, text=True, encoding="utf-8",
                              errors="replace", timeout=60)
    if attachee.returncode == 0:
        _git("checkout", "-q", "--detach", cwd=repo)
    for branche in _git("for-each-ref", "--format=%(refname:short)", "refs/heads", cwd=repo).stdout.split():
        subprocess.run(["git", "-C", str(repo), "branch", "-D", branche],
                       capture_output=True, text=True, encoding="utf-8",
                       errors="replace", timeout=60)
    _git("clean", "-ffdx", cwd=repo)
    _git("reset", "-q", "--hard", "HEAD", cwd=repo)


@pytest.fixture(scope="module")
def semis(tmp_path_factory: pytest.TempPathFactory) -> dict[str, object]:
    base = tmp_path_factory.mktemp("semis")
    home = _terrain(base)
    journaux = _semer(base, home)
    return {"home": home, "pool_repo": home / "CoursIA-runners-p0" / "slot-probe" / "_work" / "CoursIA" / "CoursIA",
            "entry_repo": base / "entry-work" / "CoursIA" / "CoursIA", "journaux": journaux}


def test_le_vrai_pool_sh_seme_effectivement(semis: dict[str, object]) -> None:
    """Controle du temoin : la fixture produit bien un semis (sinon tout est vide)."""
    repo = semis["pool_repo"]
    assert isinstance(repo, Path) and (repo / ".git").is_dir(), semis["journaux"]
    alternates = (repo / ".git" / "objects" / "info" / "alternates").read_text(encoding="utf-8")
    assert "objects-mirror.git" in alternates


def test_pool_sh_pose_l_origine_que_checkout_v4_attend(semis: dict[str, object]) -> None:
    """pool.sh:169 -- l'origin du semis doit EGALER l'URL que l'action compare."""
    repo = semis["pool_repo"]
    assert isinstance(repo, Path)
    assert _origin(repo) == URL_CHECKOUT_V4, (
        f"origin={_origin(repo)!r} : checkout@v4 la juge differente de {URL_CHECKOUT_V4!r} "
        "et repond `Deleting the contents` (log du job 155867824977 l.87-89)")


def test_entrypoint_sh_pose_l_origine_que_checkout_v4_attend(semis: dict[str, object]) -> None:
    """entrypoint.sh:375 -- meme regle pour les slots docker."""
    repo = semis["entry_repo"]
    assert isinstance(repo, Path) and (repo / ".git").is_dir(), semis["journaux"]
    assert _origin(repo) == URL_CHECKOUT_V4


def test_le_semis_du_pool_survit_a_la_decision_de_checkout_v4(semis: dict[str, object]) -> None:
    """La decision de l'action, rejouee sur le semis, doit etre `keep`."""
    repo = semis["pool_repo"]
    assert isinstance(repo, Path)
    assert _decision_checkout_v4(repo) == "keep"


def test_un_semis_conserve_materialise_l_arbre_depuis_le_miroir(semis: dict[str, object]) -> None:
    """Le gain : apres la sequence de conservation, l'arbre est la, sans reseau.

    C'est la promesse de `seed_work` (pool.sh l.159-163) -- « checkout@v4 trouve
    un repo existant (...) et checkout --force materialise l'arbre depuis les
    objets locaux ». Elle ne tient que si le depot survit a la decision.
    """
    repo = semis["pool_repo"]
    assert isinstance(repo, Path)
    if _decision_checkout_v4(repo) != "keep":
        pytest.fail("le semis serait supprime avant cette sequence (decision = remove)")
    # La decision est prise ; la sequence elle-meme ne relit pas l'origin. On la
    # rend injoignable pour que tout objet venu du reseau soit impossible.
    _git("remote", "set-url", "origin", "https://example.invalid/jsboige/CoursIA", cwd=repo)
    _sequence_de_conservation(repo)
    assert (repo / "f1.txt").read_text(encoding="utf-8") == "un\n"
    assert (repo / "sous" / "f2.txt").read_text(encoding="utf-8") == "deux\n"
    alternates = repo / ".git" / "objects" / "info" / "alternates"
    assert alternates.is_file() and "objects-mirror.git" in alternates.read_text(encoding="utf-8")
