r"""Tests de ``check_scheduled_organs`` (scripts/coordination/session_hygiene.py) -- #17748.

Cas fondateur (2026-09-25, ai-01) : le siege ``D:\CoursIA-wt-merge-ready`` purge, la
tache ``merge_ready`` se declenchait toutes les 20 min et mourait avant d'ouvrir son
journal (le siege s'appelle aujourd'hui ``D:\CoursIA\.tmp\wt-merge-ready``, #34120).
Les quatre cas ci-dessous pinnent les deux predicats (siege present, journal
qui avance) et le cas « non installe ici ». Aucun appel git : ces tests tournent
aussi sous xdist.
"""

from __future__ import annotations

import importlib.util
import os
import sys
from pathlib import Path

_SCRIPT = Path(__file__).resolve().parent.parent / "coordination" / "session_hygiene.py"
_spec = importlib.util.spec_from_file_location("session_hygiene_organs", _SCRIPT)
sh = importlib.util.module_from_spec(_spec)
sys.modules["session_hygiene_organs"] = sh
_spec.loader.exec_module(sh)

NOW = 1_800_000_000.0


def _install(appdata: Path, repo: Path, log_age_min: float | None) -> Path:
    """Installe un faux organe merge_ready : lanceur VBS + journal date de log_age_min."""
    state = appdata / "CoursIA" / "merge_ready"
    (state / "logs").mkdir(parents=True)
    (state / "run_hidden.vbs").write_text(
        'WScript.Quit WshShell.Run("C:\\Python314\\python.exe '
        f'{repo}\\scripts\\coordination\\install_merge_ready_task.py --run --repo {repo}", 0, True)\n',
        encoding="utf-8",
    )
    if log_age_min is not None:
        log = state / "logs" / "merge_ready_20260925.log"
        log.write_text("=== run end rc=0 ===\n", encoding="utf-8")
        t = NOW - log_age_min * 60
        os.utime(log, (t, t))
    return state


def _only(checks):
    assert len(checks) == 1
    return checks[0]


def test_not_installed_is_green(tmp_path):
    c = _only(sh.check_scheduled_organs(local_appdata=tmp_path, now=NOW))
    assert c.level == sh.GREEN
    assert "non installe" in c.detail


def test_missing_seat_is_red(tmp_path):
    """Le cas mesure : le lanceur nomme un siege purge -> RED, meme avec un journal frais."""
    _install(tmp_path, tmp_path / "wt-merge-ready-purged", log_age_min=1)
    c = _only(sh.check_scheduled_organs(local_appdata=tmp_path, now=NOW))
    assert c.level == sh.RED
    assert "absent" in c.detail
    assert "git worktree add --detach" in c.fix


def test_silent_log_is_red(tmp_path):
    """Siege present mais journal plus vieux que 3 intervalles (2 h 20 mesurees) -> RED."""
    seat = tmp_path / "seat"
    seat.mkdir()
    _install(tmp_path, seat, log_age_min=140)
    c = _only(sh.check_scheduled_organs(local_appdata=tmp_path, now=NOW))
    assert c.level == sh.RED
    assert c.data["age_min"] == 140


def test_fresh_log_is_green(tmp_path):
    """Controle negatif : siege present, journal a 12 min (< 3 x 20) -> GREEN."""
    seat = tmp_path / "seat"
    seat.mkdir()
    _install(tmp_path, seat, log_age_min=12)
    c = _only(sh.check_scheduled_organs(local_appdata=tmp_path, now=NOW))
    assert c.level == sh.GREEN
    assert c.data["age_min"] == 12


def test_installed_without_any_log_is_amber(tmp_path):
    seat = tmp_path / "seat"
    seat.mkdir()
    _install(tmp_path, seat, log_age_min=None)
    c = _only(sh.check_scheduled_organs(local_appdata=tmp_path, now=NOW))
    assert c.level == sh.AMBER


def test_siege_deplace_nomme_l_autre_emplacement(tmp_path, monkeypatch):
    """Le siege s'est deplace (transition #34120) : l'ancien existe encore.

    L'organe LIT le siege que nomme le lanceur (le lieu reel), donc les DEUX
    emplacements sont acceptes. Quand celui que nomme le lanceur manque et
    que l'autre existe, le verdict nomme l'autre : le siege s'est deplace, il
    n'a pas disparu.
    """
    nouveau = tmp_path / "nouveau"
    ancien = tmp_path / "ancien"
    ancien.mkdir()
    monkeypatch.setattr(
        sh, "SIEGES_CONNUS", {"merge_ready": (nouveau, ancien)}
    )
    _install(tmp_path, nouveau, log_age_min=1)
    c = _only(sh.check_scheduled_organs(local_appdata=tmp_path, now=NOW))
    assert c.level == sh.RED
    assert "absent" in c.detail
    assert str(ancien) in c.detail
    assert c.data["siege_alternatif"] == str(ancien)
    # Le geste reste celui qui REFAIT le siege vise par le lanceur.
    assert "git worktree add --detach" in c.fix


def test_siege_lu_dans_le_lanceur_accepte_les_deux_emplacements(tmp_path, monkeypatch):
    """Le siege que nomme le lanceur fait foi : les deux emplacements passent.

    Controle negatif de la transition : le siegeAncient (nomme par le
    lanceur, encore installe) est GREEN, comme le siege nouveau.
    """
    ancien = tmp_path / "ancien"
    ancien.mkdir()
    nouveau = tmp_path / "nouveau"
    nouveau.mkdir()
    monkeypatch.setattr(
        sh, "SIEGES_CONNUS", {"merge_ready": (nouveau, ancien)}
    )
    _install(tmp_path, ancien, log_age_min=1)
    c = _only(sh.check_scheduled_organs(local_appdata=tmp_path, now=NOW))
    assert c.level == sh.GREEN
