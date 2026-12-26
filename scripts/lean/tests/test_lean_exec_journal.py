"""Tests du journal durable des runs de l'organe Lean (#31773, point 3).

Le temoin central : un organe qui meurt apres son `debut` sans atteindre
`_emit` doit rester NOMMABLE apres coup -- run_id, appelant, pid de l'organe
et de son parent -- meme quand le balayage a retire son registre. Avant ce
journal, `sweep_stale_runs` effacait la seule trace et rien ne la remplacait.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import textwrap
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import lean_exec as le  # noqa: E402
import lean_exec_journal as lj  # noqa: E402

HOST = "hote-test/nt"


def _state(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    state = tmp_path / "state"
    monkeypatch.setenv("LEAN_EXEC_STATE_DIR", str(state))
    return state


# ---------------------------------------------------------------------------
# Module pur : construction, ecriture, lecture, analyse
# ---------------------------------------------------------------------------

def test_debut_fin_ecrits_et_relus(tmp_path: Path) -> None:
    assert lj.debut(tmp_path, "r1", "appelant", ["lake", "build"], HOST)
    assert lj.fin(tmp_path, {"run_id": "r1", "status": "ok", "exit_code": 0,
                             "child_exit_code": 0, "duration_s": 1.5,
                             "reason": None})
    evenements, illisibles = lj.lire(tmp_path)
    assert illisibles == 0
    assert [e["evenement"] for e in evenements] == ["debut", "fin"]
    assert evenements[0]["organe_pid"] == os.getpid()
    assert evenements[0]["organe_ppid"] == os.getppid()
    assert evenements[0]["caller"] == "appelant"
    assert lj.runs_sans_fin(evenements) == []


def test_debut_sans_fin_est_nomme(tmp_path: Path) -> None:
    lj.debut(tmp_path, "mort", "nb:Galois", ["lake", "env", "lean"], HOST)
    lj.debut(tmp_path, "sain", "nb:Galois", ["lake", "build"], HOST)
    lj.fin(tmp_path, {"run_id": "sain", "status": "ok", "exit_code": 0})
    morts = lj.runs_sans_fin(lj.lire(tmp_path)[0])
    assert [m["run_id"] for m in morts] == ["mort"]
    assert morts[0]["caller"] == "nb:Galois"
    assert morts[0]["balayages"] == []


def test_organe_encore_vivant_n_est_pas_mort(tmp_path: Path) -> None:
    lj.debut(tmp_path, "en-cours", "c", ["lake"], HOST)
    evenements = lj.lire(tmp_path)[0]
    assert lj.runs_sans_fin(evenements, lambda pid: True, HOST) == []
    # meme run vu depuis un autre hote : pid non comparable, garde
    assert [m["run_id"] for m in
            lj.runs_sans_fin(evenements, lambda pid: True, "autre/nt")] == [
        "en-cours"]
    # organe disparu sur cet hote : mort sans verdict
    assert [m["run_id"] for m in
            lj.runs_sans_fin(evenements, lambda pid: False, HOST)] == [
        "en-cours"]


def test_balayage_rattache_au_run(tmp_path: Path) -> None:
    lj.debut(tmp_path, "r", "c", ["lake"], HOST)
    lj.balaye(tmp_path, "r", {"pid": 4242, "host": HOST, "caller": "c",
                              "started_utc": "2026-12-16T07:00:00Z"}, "runs")
    lj.balaye(tmp_path, "r", {"pid": 4243, "host": HOST, "caller": "c",
                              "since_utc": "2026-12-16T06:59:00Z"}, "queue")
    morts = lj.runs_sans_fin(lj.lire(tmp_path)[0])
    assert morts[0]["balayages"] == ["queue", "runs"]


def test_lignes_illisibles_comptees_et_ignorees(tmp_path: Path) -> None:
    lj.debut(tmp_path, "r", "c", ["lake"], HOST)
    with lj.chemin_journal(tmp_path).open("a", encoding="utf-8") as fh:
        fh.write('{"evenement": "fin", "run_id": "r"\n')  # ligne tronquee
        fh.write('["pas", "un", "objet"]\n')
        fh.write("\n")
    evenements, illisibles = lj.lire(tmp_path)
    assert illisibles == 2
    assert [m["run_id"] for m in lj.runs_sans_fin(evenements)] == ["r"]


def test_bornes_commande_et_raison() -> None:
    ev = lj.evenement_debut("r", "c", [str(i) for i in range(20)], HOST, 1, 2)
    assert len(ev["cmd"]) == lj.ARGS_CMD_MAX + 1
    assert ev["cmd"][-1] == "... (+12 args)"
    fin = lj.evenement_fin({"run_id": "r", "reason": "x" * 5000})
    assert len(fin["reason"]) < 500


def test_rotation_garde_deux_generations(tmp_path: Path,
                                         monkeypatch: pytest.MonkeyPatch
                                         ) -> None:
    monkeypatch.setattr(lj, "TAILLE_MAX", 200)
    for i in range(10):
        lj.debut(tmp_path, f"r{i}", "c", ["lake"], HOST)
    assert lj.chemin_journal(tmp_path).with_name(
        lj.NOM_JOURNAL + ".1").exists()
    assert lj.chemin_journal(tmp_path).stat().st_size <= 200 + 400
    ids = [e["run_id"] for e in lj.lire(tmp_path)[0]]
    assert ids == sorted(ids, key=lambda r: int(r[1:]))  # ancien d'abord
    assert ids[-1] == "r9"


def test_ecriture_impossible_rend_false_sans_lever(tmp_path: Path) -> None:
    bloque = tmp_path / "fichier"
    bloque.write_text("pas un repertoire", encoding="utf-8")
    assert lj.debut(bloque, "r", "c", ["lake"], HOST) is False
    assert lj.lire(bloque) == ([], 0)


# ---------------------------------------------------------------------------
# Branchement dans l'organe
# ---------------------------------------------------------------------------

def test_refus_de_l_organe_ecrit_debut_et_fin(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Un run refuse avant admission rend un verdict : debut ET fin."""
    state = _state(tmp_path, monkeypatch)
    rc = le.run_command(["lake", "build"], cwd=str(tmp_path),
                        guest_cwd="/home/x/lac", as_json=True,
                        caller="test-journal")
    assert rc == le.EXIT_REFUSED
    evenements, _ = lj.lire(state)
    natures = [(e["evenement"], e["run_id"]) for e in evenements]
    assert len(natures) == 2
    assert natures[0][0] == "debut" and natures[1][0] == "fin"
    assert natures[0][1] == natures[1][1]
    assert evenements[0]["caller"] == "test-journal"
    assert evenements[1]["status"] == "refused"
    assert lj.runs_sans_fin(evenements) == []


def test_balayage_des_runs_journalise_le_registre_retire(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    state = _state(tmp_path, monkeypatch)
    le._write_run_record("abc123", {"pid": 999999, "host": le.host_id(),
                                    "caller": "c", "started_utc": "t"})
    monkeypatch.setattr(le, "pid_alive", lambda pid: False)
    assert le.sweep_stale_runs() == ["abc123"]
    evenements, _ = lj.lire(state)
    assert [(e["evenement"], e["run_id"], e["famille"], e["pid"])
            for e in evenements] == [("balaye", "abc123", "runs", 999999)]


def test_balayage_de_la_file_journalise_l_entree_retiree(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    state = _state(tmp_path, monkeypatch)
    le.queue_dir().mkdir(parents=True)
    (le.queue_dir() / "q1.json").write_text(json.dumps(
        {"pid": 999998, "host": le.host_id(), "caller": "c"}),
        encoding="utf-8")
    monkeypatch.setattr(le, "pid_alive", lambda pid: False)
    assert le._sweep_stale_queue() == ["q1"]
    evenements, _ = lj.lire(state)
    assert [(e["evenement"], e["run_id"], e["famille"])
            for e in evenements] == [("balaye", "q1", "queue")]


def test_organe_tue_avant_verdict_reste_nommable(tmp_path: Path) -> None:
    """Temoin du cas #31773 : l'organe meurt entre son debut et `_emit`.

    Un processus fils importe l'organe, ecrit le debut comme `run_command`,
    puis meurt par `os._exit` (aucun `finally`, aucun `_emit`) -- l'analogue
    d'un organe tue de l'exterieur. Le journal le nomme ensuite, avec le pid
    de l'organe mort et celui de son parent."""
    state = tmp_path / "state"
    script = textwrap.dedent(f"""
        import os, sys
        sys.path.insert(0, {str(Path(le.__file__).parent)!r})
        import lean_exec as le
        le.journal.debut(le.state_dir(), "tue-net", "nb:temoin",
                         ["lake", "env", "lean", "X.lean"], le.host_id())
        os._exit(137)
    """)
    env = dict(os.environ, LEAN_EXEC_STATE_DIR=str(state))
    proc = subprocess.Popen([sys.executable, "-c", script], env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            text=True, encoding="utf-8")
    out, err = proc.communicate(timeout=120)
    assert proc.returncode == 137, err
    assert out == ""  # rien rendu a l'appelant, comme dans l'incident
    morts = lj.runs_sans_fin(lj.lire(state)[0], le.pid_alive, le.host_id())
    assert [m["run_id"] for m in morts] == ["tue-net"]
    assert morts[0]["caller"] == "nb:temoin"
    assert morts[0]["organe_pid"] == proc.pid
    assert morts[0]["organe_ppid"] == os.getpid()


def test_ligne_de_commande_json(tmp_path: Path,
                                capsys: pytest.CaptureFixture[str]) -> None:
    lj.debut(tmp_path, "r", "c", ["lake"], "hote-etranger/posix")
    assert lj.main(["--state-dir", str(tmp_path), "--json"]) == 0
    sortie = json.loads(capsys.readouterr().out)
    assert sortie["evenements"] == 1
    assert [m["run_id"] for m in sortie["sans_fin"]] == ["r"]
