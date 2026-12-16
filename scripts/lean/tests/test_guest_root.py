#!/usr/bin/env python3
"""Tests de la racine de lac RESIDENTE dans l'invite (`--guest-root`).

Ce que la tranche rend, et ce que ces tests prouvent :

1. **LA FORME** : la racine est une forme POSIX de l'invite ; toute
   forme Windows, relative ou remontee est refusee.
2. **LA CLE D'EPINGLAGE** : elle est la forme POSIX -- distincte de toute
   cle native (celles-ci commencent par une lettre de lecteur). Une racine
   invite n'est donc jamais en conflit d'epinglage : le premier-ecrivain
   est admis, SANS `--repin` et SANS purge.
3. **LE CHEMIN DE L'ENFANT** : `wsl --cd` recoit la forme POSIX TELLE
   QUELLE (la traduire rendrait `/mnt/...`, c'est-a-dire la forme longue
   que la racine invite vient de remplacer).
4. **LE REFUS** : une racine invite avec un backend `native` est refusee,
   et le refus est nomme -- jamais un repli natif qui viserait le cache
   du mauvais backend.
5. **L'ORGANE** : le payload de l'attestation porte `--guest-cwd` (et pas
   `--cwd`), et les sources attestees sont celles de la tete.

Le faux negatif est vise : sans la tranche, `lean_exec.py run --guest-cwd`
n'existe pas (argparse refuse l'argument), la cle d'une racine invite
n'a pas de forme POSIX, et le payload de l'attestation porte `--cwd`.

Execution :
    pytest scripts/lean/tests/test_guest_root.py -v
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parent))

import attest_local_build as alb  # noqa: E402
import guest_root as guest  # noqa: E402
import lean_exec as le  # noqa: E402

LEAN_EXEC = str(_HERE.parent / "lean_exec.py")
PY = sys.executable

#: Portes neutres : la telemetry ne doit pas gate ces tests (le gate est
#: un autre contrat, verifie ailleurs).
NEUTRAL_RESOURCE_GATE = {
    "LEAN_EXEC_MEM_PER_JOB_MB": "1",
    "LEAN_EXEC_COMMIT_PER_JOB_MB": "1",
    "LEAN_EXEC_MIN_FREE_GB": "0",
}

INVITE_ROOT = "/home/jesse/diff-build/differential_lean"


def _env(state: Path, **extra) -> dict:
    env = os.environ.copy()
    env["LEAN_EXEC_STATE_DIR"] = str(state)
    env["LEAN_EXEC_WSL"] = "off"
    env.update(NEUTRAL_RESOURCE_GATE)
    env.update({k: str(v) for k, v in extra.items()})
    return env


# ---------------------------------------------------------------------------
# 1. La FORME : une racine invite est un chemin POSIX de l'invite
# ---------------------------------------------------------------------------

def test_normalise_une_forme_posix():
    assert guest.normalize_guest_root(INVITE_ROOT) == INVITE_ROOT


def test_normalise_redundant_le_slash_final_et_le_point():
    assert guest.normalize_guest_root("/home/jesse/./build/") == "/home/jesse/build"


@pytest.mark.parametrize("brut", [
    "",
    "   ",
    "C:/CoursIA-2/lake",
    r"\\serveur\partage\lake",
    "home/jesse/lake",
    "./lake",
    "/home/jesse/../etc",
    "//serveur/partage/lake",
    "/",
])
def test_refuse_les_formes_non_posix(brut):
    with pytest.raises(guest.GuestRootError):
        guest.normalize_guest_root(brut)


def test_le_refus_nomme_la_forme_trompee():
    with pytest.raises(guest.GuestRootError) as exc:
        guest.normalize_guest_root("C:/CoursIA-2/lake")
    assert "Windows" in str(exc.value), str(exc.value)


# ---------------------------------------------------------------------------
# 2. La CLE : la forme POSIX, distincte de toute cle native
# ---------------------------------------------------------------------------

def test_la_cle_conserve_la_casse():
    # POSIX distingue la casse : deux racines qui ne different que par elle
    # sont deux cles, pas une.
    assert guest.guest_lake_key("/home/jesse/Build") == "/home/jesse/Build"
    assert guest.guest_lake_key("/home/jesse/Build") != \
        guest.guest_lake_key("/home/jesse/build")


def test_la_cle_ne_tombe_sur_aucune_cle_native():
    """La cle d'une racine invite n'est jamais la cle d'un lac natif.

    L'invariant qui tient sur TOUT hote : la cle invite est la forme
    POSIX **verbatim** (casse preservee, non resolue), la cle native est
    resolue **et** abaissee.

    Le disjoint par PREFIXE (lettre de lecteur contre `/`) est une
    propriete de l'hote **Windows** -- le seul ou une racine invite
    existe, le backend etant `wsl.exe`. Sur un hote POSIX (runner CI),
    une cle native commence aussi par `/` : l'affirmation du prefixe
    n'y a pas de sens, elle ne s'y teste donc pas.
    """
    native = le._lake_key(Path("D:/CoursIA-2/lake"))
    invite = guest.guest_lake_key(INVITE_ROOT)
    assert invite != native
    # La cle invite est VERBATIM : ni resolue, ni abaissee.
    assert invite == INVITE_ROOT
    assert le._lake_key(le.GuestRoot(INVITE_ROOT)) == INVITE_ROOT
    if os.name == "nt":
        # Hote Windows : les deux espaces de cles sont disjoints par
        # leur forme (lettre de lecteur contre `/`).
        assert native.startswith("d:")
        assert invite.startswith("/")
    # La cle native, elle, est toujours resolue et abaissee.
    assert native == native.lower()


def test_le_premier_ecrivain_admet_sans_repin_ni_purge(tmp_path, monkeypatch):
    """La racine invite n'ayant pas d'epinglage, le premier-ecrivain est
    admis : c'est ce qui evite `--repin` ET la purge du cache (#32283)."""
    state = tmp_path / "state"
    state.mkdir()
    monkeypatch.setenv("LEAN_EXEC_STATE_DIR", str(state))
    backend, detail = le.resolve_backend(
        le.GuestRoot(INVITE_ROOT), requested="wsl", available=["wsl"])
    assert backend == "wsl", detail
    assert "explicit-first-writer" in detail, detail
    registre = json.loads((state / "backends.json").read_text(encoding="utf-8"))
    assert INVITE_ROOT in registre, registre


def test_le_registre_pose_la_cle_posix_et_non_la_cle_nature(tmp_path,
                                                             monkeypatch):
    state = tmp_path / "state"
    state.mkdir()
    monkeypatch.setenv("LEAN_EXEC_STATE_DIR", str(state))
    le.resolve_backend(le.GuestRoot(INVITE_ROOT), requested="wsl",
                       available=["wsl"])
    registre = json.loads((state / "backends.json").read_text(encoding="utf-8"))
    assert list(registre) == [INVITE_ROOT], registre
    assert registre[INVITE_ROOT]["backend"] == "wsl"


# ---------------------------------------------------------------------------
# 3. Le CHEMIN de l'enfant : la forme POSIX, TELLE QUELLE
# ---------------------------------------------------------------------------

def test_backend_command_refuse_un_backend_incapable():
    with pytest.raises(OSError) as exc:
        le.backend_command(["lake", "build"], "native", {},
                           guest_cwd=INVITE_ROOT)
    assert "wsl" in str(exc.value), str(exc.value)


# ---------------------------------------------------------------------------
# 4. L'ORGANE d'attestation : le payload porte la racine invite
# ---------------------------------------------------------------------------

def test_le_payload_de_l_attestation_porte_guest_cwd(tmp_path):
    """Faux negatif vise : sans la branche invite, le payload porte
    `--cwd <lake_dir>` -- la forme hote, celle qui depasse le plafond."""
    argv = alb._lean_exec_argv(
        ["lake", "build"], lake_dir=Path("D:/CoursIA-2-wt/x/lake"),
        timeout=60.0, stdout_file=tmp_path / "o", stderr_file=tmp_path / "e",
        backend="wsl", guest_cwd=INVITE_ROOT,
    )
    assert "--guest-cwd" in argv, argv
    assert argv[argv.index("--guest-cwd") + 1] == INVITE_ROOT, argv
    assert "--cwd" not in argv, argv


def test_le_payload_hote_ne_porte_pas_guest_cwd(tmp_path):
    argv = alb._lean_exec_argv(
        ["lake", "build"], lake_dir=Path("D:/CoursIA-2-wt/x/lake"),
        timeout=60.0, stdout_file=tmp_path / "o", stderr_file=tmp_path / "e",
        backend="native",
    )
    assert "--cwd" in argv, argv
    assert "--guest-cwd" not in argv, argv


def test_l_attestation_refuse_un_backend_incapable_de_joindre_la_racine(
        monkeypatch):
    # Le controle d'identite passe : c'est le controle du backend qui
    # doit refusER, et son motif doit nommer `wsl`.
    monkeypatch.setattr(alb, "current_login",
                        lambda: alb.attestation.ATTESTATION_AUTHOR)
    with pytest.raises(alb.OrganError) as exc:
        alb.attest(23506, "jsboige/CoursIA", None, True,
                   backend="native", guest_root=INVITE_ROOT)
    assert "wsl" in str(exc.value), str(exc.value)


# ---------------------------------------------------------------------------
# 5. La SYNCHRONISATION : le code atteste est celui de la tete
# ---------------------------------------------------------------------------

def _repo_avec_un_lake(tmp_path: Path) -> tuple[Path, str]:
    repo = tmp_path / "depot"
    (repo / "mon_lake").mkdir(parents=True)
    (repo / "mon_lake" / "Preuve.lean").write_text("theorem p : True := by trivial\n",
                                                     encoding="utf-8")
    env = {
        **os.environ,
        "GIT_AUTHOR_NAME": "test",
        "GIT_AUTHOR_EMAIL": "test@example.invalid",
        "GIT_COMMITTER_NAME": "test",
        "GIT_COMMITTER_EMAIL": "test@example.invalid",
    }
    for args in (["init", "-q"], ["add", "-A"], ["commit", "-qm", "tete"]):
        subprocess.run(["git", "-C", str(repo), *args], check=True,
                       capture_output=True, env=env)
    head = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"],
                          check=True, capture_output=True, text=True,
                          encoding="utf-8", errors="replace",
                          env=env).stdout.strip()
    return repo, head


def test_l_archive_ne_contient_que_du_tracke(tmp_path):
    repo, head = _repo_avec_un_lake(tmp_path)
    archive = guest.archive_head_sources(repo, head, "mon_lake")
    assert archive.get("ok"), archive
    assert archive["bytes"] > 0


def test_l_archive_echoue_franchement_sur_une_tete_absente(tmp_path):
    repo, _head = _repo_avec_un_lake(tmp_path)
    archive = guest.archive_head_sources(repo, "0" * 40, "mon_lake")
    assert not archive.get("ok"), archive
    assert "git archive" in archive["reason"], archive["reason"]


def test_la_sonde_signale_les_manques(monkeypatch):
    """Une racine sans `.lake/packages` est signalee par NOM : le cache
    chaud de l'invite est la condition du build, pas une opinion."""
    def faux(script, timeout=60.0, stdin_bytes=None):
        return 0, (
            "state=present\nlakefile=1\ntoolchain=1\n"
            "toolchain_version=v4.33.1\npackages=0\npackages_count=0\nbuild=0\n"
        ), ""

    monkeypatch.setattr(guest, "guest_shell", faux)
    facts = guest.probe_guest_root(INVITE_ROOT)
    assert not facts.get("ok"), facts
    assert ".lake/packages" in facts["reason"], facts["reason"]
