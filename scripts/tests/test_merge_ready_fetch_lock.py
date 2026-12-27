"""Verrou de fetch de `merge_ready` -- mono-observateur sur un clone (#32353).

Deux instances de l'organe sur le MEME clone se disputaient la ref
`refs/remotes/origin/main` : le perdant du `git fetch` echouait sur
`cannot lock ref 'refs/remotes/origin/main'` (incident #32109, cite par le
coordinateur le 15/12), et sa PR sortait en skip `...-unreadable:fetch` --
alors qu'elle etait approuvee et clean.

Le verrou mono-observateur de la tache planifiee
(`CoursIA\\merge_ready`, `MultipleInstances = IgnoreNew`) ne couvre QUE la
tache : le mode `--pr` manuel du coordinateur est une instance distincte du
meme clone, lancee hors de la tache.

Ces tests sont le CONTRAT du verrou :

  * un sous-processus qui tient le verrou fait REFUSER l'acquisition au
    parent (avant le correctif, le parent l'itere sans attendre) ;
  * le verrou est rendu quand le corps de la section critique echoue ;
  * les TROIS sites de fetch de l'organe passent par le verrou ;
  * un verrou tenu par un tiers ecarte la PR avec un MOTIF NOMME
    (`...-lock-timeout`), distinct de `...-unreadable:fetch`, et sans
    lancer le fetch.

Temoin negatif : sans le correctif, `merge_ready.fetch_lock` n'existe pas --
les quatre tests echouent.
"""

from __future__ import annotations

import subprocess
import sys
import threading
import time
from contextlib import contextmanager
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "coordination"))
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import merge_ready as mr  # noqa: E402


#: Le sous-processus qui tient le verrou : il importe l'organe du meme
#: depot (donc la MEME clef de verrou), acquiert, ecrit le temoin, dort.
_HOLDER = """
import sys, time
sys.path.insert(0, {scripts!r})
import merge_ready as mr
with mr.fetch_lock():
    open({marker!r}, "w", encoding="utf-8").write("held")
    time.sleep({hold_s})
"""


class _StopAfterFetch(Exception):
    """Le faux runner s'arrete au fetch : au-dela, on sort de la fonction."""


class _RunnerFaux:
    """Runner qui rend le fetch puis leve : on observe l'entree en verrou."""

    def __init__(self) -> None:
        self.calls: list[list[str]] = []

    def run(self, cmd: list[str], env: dict | None = None) -> mr.RunResult:
        self.calls.append(list(cmd))
        raise _StopAfterFetch()

    def sleep(self, seconds: float) -> None:
        return None


def _holder_process(marker: Path, hold_s: float = 20.0) -> subprocess.Popen:
    """Lance un sous-processus qui tient le verrou, et rend son processus."""
    script = _HOLDER.format(
        scripts=str((REPO_ROOT / "scripts" / "coordination")),
        marker=str(marker),
        hold_s=hold_s,
    )
    return subprocess.Popen(
        [sys.executable, "-c", script],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )


def _attendre_le_tenu(marker: Path, proc: subprocess.Popen) -> None:
    """Attend le temoin du sous-processus : le verrou est alors tenu."""
    limite = time.monotonic() + 30.0
    while time.monotonic() < limite:
        if marker.exists():
            return
        if proc.poll() is not None:
            raise AssertionError(
                "le sous-processus tenant le verrou a rendu "
                f"rc={proc.returncode} sans ecrire le temoin")
        time.sleep(0.05)
    raise AssertionError("le sous-processus n'a pas pris le verrou a temps")


def _fichiers_twin() -> list[dict]:
    return [{"path": "scripts/notebook_tools/twin_pairs.d/paire.yaml"}]


def _fichiers_slot() -> list[dict]:
    return [{"path": "MyIA.AI.Notebooks/Serie-01/carnet.ipynb"}]


# --- le verrou lui-meme --------------------------------------------------------


def test_le_verrou_refuse_un_second_processus(tmp_path: Path) -> None:
    """Un sous-processus qui tient le verrou fait REFUSER le parent."""
    marker = tmp_path / "tenu"
    proc = _holder_process(marker)
    try:
        _attendre_le_tenu(marker, proc)
        with pytest.raises(mr.FetchLockTimeout):
            with mr.fetch_lock(timeout_s=1.0):
                pytest.fail("le verrou a ete pris alors qu'un tiers le tenait")
    finally:
        proc.kill()
        proc.wait(timeout=30)


def test_le_verrou_se_relache_apres_le_corps(tmp_path: Path) -> None:
    """Le verrou est rendu même quand le corps de la section echoue."""
    with pytest.raises(RuntimeError):
        with mr.fetch_lock(timeout_s=5.0):
            raise RuntimeError("echec du corps")
    # Un second passage doit aboutir : le verrou n'a pas ete conserve.
    with mr.fetch_lock(timeout_s=5.0):
        pass


def test_le_delai_est_surchargeable_par_l_environnement(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """`MERGE_READY_FETCH_LOCK_TIMEOUT_S` porte le delai, sans toucher au code."""
    monkeypatch.setenv(mr.FETCH_LOCK_TIMEOUT_ENV, "0.25")
    marker = tmp_path / "tenu"
    proc = _holder_process(marker)
    try:
        _attendre_le_tenu(marker, proc)
        depart = time.monotonic()
        with pytest.raises(mr.FetchLockTimeout):
            with mr.fetch_lock(timeout_s=60.0):
                pytest.fail("le verrou a ete pris alors qu'un tiers le tenait")
        # Le delai surcharge est celui qui s'applique (60 s n'ont pas ete
        # attends : le refus vient en moins de 10 s).
        assert time.monotonic() - depart < 10.0
    finally:
        proc.kill()
        proc.wait(timeout=30)


# --- les sites de fetch de l'organe -------------------------------------------


def test_les_trois_sites_de_fetch_prennent_le_verrou(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Les trois fetches de l'organe passent par le verrou."""
    entrees: list[int] = []

    @mr.contextmanager
    def _verrou_spy(*args, **kwargs):
        entrees.append(1)
        yield

    monkeypatch.setattr(mr, "fetch_lock", _verrou_spy)

    cas = [
        (mr.twin_collision_reason, (_fichiers_twin(),)),
        (mr.twin_attestation_reason, (_fichiers_twin(),)),
        (mr.slot_reservation_reason, (_fichiers_slot(),)),
    ]
    for fonction, (fichiers,) in cas:
        runner = _RunnerFaux()
        with pytest.raises(_StopAfterFetch):
            fonction(runner, 42, "deadbeef" * 5, fichiers)
        assert runner.calls, f"{fonction.__name__} n'a pas lance de fetch"
        assert "fetch" in runner.calls[0], (
            f"{fonction.__name__} : premiere commande {runner.calls[0]}")
    assert len(entrees) == 3, (
        f"les trois sites de fetch doivent prendre le verrou, vus {len(entrees)}")


def test_un_verrou_tenu_ecarte_la_pr_avec_un_motif_nomme(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Verrou tenu par un tiers : motif nomme, et AUCUN fetch lance."""
    # Le delai de l'organe (300 s) laisse un fetch concurrent ABOUTIR : c'est
    # le comportement voulu (attendre, puis fetch). Pour mesurer l'ecarte
    # fail-closed, on abaisse le delai par la surcharge operateur.
    monkeypatch.setenv(mr.FETCH_LOCK_TIMEOUT_ENV, "1")
    marker = tmp_path / "tenu"
    proc = _holder_process(marker)
    try:
        _attendre_le_tenu(marker, proc)
        runner = _RunnerFaux()
        motif = mr.twin_collision_reason(
            runner, 42, "deadbeef" * 5, _fichiers_twin())
        assert motif == "twin-collision-lock-timeout"
        # Le motif est distinct de celui d'un registre illisible.
        assert motif != "twin-collision-unreadable:fetch"
        assert runner.calls == [], (
            f"aucun fetch ne doit partir quand le verrou est tenu : "
            f"{runner.calls}")
    finally:
        proc.kill()
        proc.wait(timeout=30)


def test_le_motif_de_verrou_est_propre_a_chaque_site(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Chaque site nomme SON motif de verrou : pas de motif partage."""
    monkeypatch.setenv(mr.FETCH_LOCK_TIMEOUT_ENV, "1")
    marker = tmp_path / "tenu"
    proc = _holder_process(marker)
    try:
        _attendre_le_tenu(marker, proc)
        runner = _RunnerFaux()
        motifs = {
            mr.twin_collision_reason(
                runner, 42, "deadbeef" * 5, _fichiers_twin()),
            mr.twin_attestation_reason(
                runner, 42, "deadbeef" * 5, _fichiers_twin()),
            mr.slot_reservation_reason(
                runner, 42, "deadbeef" * 5, _fichiers_slot()),
        }
        assert motifs == {
            "twin-collision-lock-timeout",
            "twin-attestation-lock-timeout",
            "slot-collision-lock-timeout",
        }
    finally:
        proc.kill()
        proc.wait(timeout=30)


# --- la serialisation, au niveau de la fenetre de fetch ------------------------


class _RunnerChronometre:
    """Runner qui mesure la FENETRE du fetch et la ralentit."""

    def __init__(self, duree: float = 0.4) -> None:
        self.duree = duree
        self.fenetres: list[tuple[float, float]] = []

    def run(self, cmd: list[str], env: dict | None = None) -> mr.RunResult:
        depart = time.monotonic()
        time.sleep(self.duree)
        self.fenetres.append((depart, time.monotonic()))
        raise _StopAfterFetch()

    def sleep(self, seconds: float) -> None:
        return None


def _deux_instances_concurrentes(runner: _RunnerChronometre) -> None:
    """Lance deux appels concurrents du site de fetch."""
    erreurs: list[BaseException] = []

    def _appel() -> None:
        try:
            mr.twin_collision_reason(
                runner, 42, "deadbeef" * 5, _fichiers_twin())
        except BaseException as exc:  # noqa: BLE001 -- le témoin est capture
            erreurs.append(exc)

    fils = [threading.Thread(target=_appel) for _ in range(2)]
    for fil in fils:
        fil.start()
    for fil in fils:
        fil.join(timeout=60)
    assert len(erreurs) == 2, f"les deux appels doivent aboutir au fetch : {erreurs}"


def _chevauchement(fenetres: list[tuple[float, float]]) -> bool:
    """Vrai si deux fenetres de fetch se recouvrent."""
    triees = sorted(fenetres)
    for un, deux in zip(triees, triees[1:]):
        if deux[0] < un[1]:
            return True
    return False


def test_deux_instances_n_ecrivent_pas_la_ref_en_meme_temps() -> None:
    """Avec le verrou, les deux fetches ne se CHEVAUCHENT pas.

    Temoin du defaut : la course sur `refs/remotes/origin/main` est une
    course d'OPTIMISTIC REF UPDATE (`cannot lock ref ... is at X but
    expected Y`), non reproductible de facon deterministe -- ce que la
    fenetre de fetch mesure, elle, l'est.
    """
    runner = _RunnerChronometre()
    _deux_instances_concurrentes(runner)
    assert len(runner.fenetres) == 2, runner.fenetres
    assert not _chevauchement(runner.fenetres), (
        f"les deux fetches se sont chevauches : {runner.fenetres}")


def test_sans_le_verrou_les_deux_fetches_se_chevauchent(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Temooin negatif : sans verrou, les deux fetches se chevauchent.

    Le controle prouve que le harnais SAIT detecter un chevauchement : le
    test precedent ne passe pas par une mesure qui ne mesurerait rien.
    """
    @contextmanager
    def _sans_verrou(*args, **kwargs):
        yield

    monkeypatch.setattr(mr, "fetch_lock", _sans_verrou)
    runner = _RunnerChronometre()
    _deux_instances_concurrentes(runner)
    assert len(runner.fenetres) == 2, runner.fenetres
    assert _chevauchement(runner.fenetres), (
        f"le controle doit voir un chevauchement : {runner.fenetres}")
