"""Temoin de la PRISE du verrou de lane quand une AUTRE session vit (#33188).

Mandat (coordinateur `myia-ai-01:CoursIA`, DM `ai01-c0387-sister`, mandat
direct du user) : le verrou d'une autre session devient une **INFORMATION**.
La session courante le **sauvegarde**, le **remplace** et **continue** --
constat **AMBER**, jamais ROUGE, jamais un refus d'ecrire. Un doute de role
ne fait **jamais** supprimer un cron.

Ce fichier ECHOUE sur le code d'avant (constat ROUGE `session-double`, remede
« CronList puis CronDelete », verrou NON repris, la session ne peut pas
ecrire) et PASSE apres le correctif.

Ce qu'il pine :

* le cas « autre session VIVANTE, pas de passation, transcript non muet »
  rend un constat AMBER **et** declenche la prise ;
* la prise ecrit une copie de sauvegarde `.bak-<stamp>` qui contient l'entree
  PRECEDENTE (preuve de conservation) ;
* l'entree de la lane porte desormais le PID de la session courante, et les
  entrees des AUTRES lanes sont preservees ;
* le remede ne contient ni `CronDelete` ni aucune instruction de supprimer un
  cron ;
* l'echec de la sauvegarde est un constat AMBER qui ne bloque pas la lane.
"""
from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path

# Module plat importe via spec, comme test_session_hygiene_lane_lock.py.
if "session_hygiene" in sys.modules:
    session_hygiene = sys.modules["session_hygiene"]
else:
    _HERE = Path(__file__).resolve().parent
    _SCRIPT = _HERE.parent / "coordination" / "session_hygiene.py"
    _spec = importlib.util.spec_from_file_location("session_hygiene", _SCRIPT)
    session_hygiene = importlib.util.module_from_spec(_spec)
    sys.modules["session_hygiene"] = session_hygiene
    _spec.loader.exec_module(session_hygiene)

lib_checks = session_hygiene.lib_checks

LANE = "myia-po-2027:CoursIA"
AUTRE_LANE = "myia-po-2028:CoursIA"
VERROU = ".tmp/lane-session.json"


def _etat_par_pid(fronteau: dict):
    """Un faux `pid_etat` pilote par table : PID -> (vivant, creation epoch s)."""
    def etat(pid):
        return fronteau.get(pid, (False, None))
    return etat


def _poser_verrou(root: Path, lane: str, pid: int, debut_proc=1.0,
                  debut: str = "2026-12-20T08:00:00Z",
                  session: str = "sess-autre", proc: str = "") -> Path:
    path = root / VERROU
    path.parent.mkdir(parents=True, exist_ok=True)
    verrous = {}
    if path.exists():
        verrous = json.loads(path.read_text(encoding="utf-8"))
    verrous[lane] = {"pid": pid, "debut": debut, "debut_proc": debut_proc,
                     "session": session, "proc": proc, "machine": "test"}
    path.write_text(json.dumps(verrous), encoding="utf-8")
    return path


# --- le MODULE PUR : la forme du verdict ----------------------------------


def test_le_doublon_vivant_est_amber_et_une_prise():
    """Une autre session vivante, sans passation : AMBER + action de prise.

    Avant #33188 : ROUGE `session-double` et action `RIEN` (la session ne
    pouvait plus ecrire).
    """
    mesure = lib_checks.LaneLockMesure(
        lane=LANE,
        mon_pid=100,
        ma_session="sess-1",
        entree={"pid": 200, "debut": "2026-12-20T08:00:00Z", "session": "sess-2"},
        autre_vivant=True,
        autre_creation=1.0,
    )
    checks, action = lib_checks.lane_lock_findings(mesure)
    assert checks[0].name == "session-double"
    assert checks[0].level == lib_checks.AMBER, "le doublon est une information, pas un blocage"
    assert action == lib_checks.REPRENDRE_DOUBLE, "la session courante prend le verrou"
    assert checks[0].data["bloque"] is False


def test_le_remede_ne_supprime_jamais_un_cron():
    """Un doute de role ne fait jamais supprimer un cron."""
    mesure = lib_checks.LaneLockMesure(
        lane=LANE,
        mon_pid=100,
        ma_session="sess-1",
        entree={"pid": 200, "session": "sess-2"},
        autre_vivant=True,
        autre_creation=1.0,
    )
    checks, _action = lib_checks.lane_lock_findings(mesure)
    assert "CronDelete" not in checks[0].fix
    assert "supprime aucun cron" in checks[0].fix
    assert "n'edite rien" not in checks[0].fix


# --- l'ORGANE : la sauvegarde et le remplacement ----------------------------


def test_la_prise_sauvegarde_puis_remplace_le_verrou(tmp_path):
    """Le cas mandé : sauvegarde `.bak-<stamp>`, entree remplacee, session continue."""
    path = _poser_verrou(tmp_path, LANE, pid=200, debut_proc=1.0)
    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-1",
        maintenant=1_700_000_000.0,
        etat_pid=_etat_par_pid({200: (True, 1.0)}))
    assert checks[0].level == session_hygiene.AMBER, "jamais ROUGE : la lane n'est pas gelee"

    sauvegardes = list(tmp_path.glob(".tmp/lane-session.json.bak-*"))
    assert len(sauvegardes) == 1, "la copie de sauvegarde doit etre ecrite AVANT la reprise"
    avant = json.loads(sauvegardes[0].read_text(encoding="utf-8"))
    assert avant[LANE]["pid"] == 200, "la sauvegarde conserve l'entree precedente"
    assert avant[LANE]["session"] == "sess-autre"

    apres = json.loads(path.read_text(encoding="utf-8"))[LANE]
    assert apres["pid"] == 100, "l'entree porte desormais la session courante"
    assert apres["session"] == "sess-1"


def test_les_autres_lanes_sont_preservees(tmp_path):
    """La prise ne touche que l'entree de CETTE lane."""
    path = _poser_verrou(tmp_path, LANE, pid=200, debut_proc=1.0)
    verrous = json.loads(path.read_text(encoding="utf-8"))
    verrous[AUTRE_LANE] = {"pid": 999, "session": "sess-9"}
    path.write_text(json.dumps(verrous), encoding="utf-8")
    session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-1",
        maintenant=1_700_000_000.0,
        etat_pid=_etat_par_pid({200: (True, 1.0)}))
    apres = json.loads(path.read_text(encoding="utf-8"))
    assert apres[AUTRE_LANE]["pid"] == 999, "les entrees des autres lanes sont preservees"
    assert apres[LANE]["pid"] == 100


def test_une_sauvegarde_impossible_ne_bloque_pas_la_lane(tmp_path, monkeypatch):
    """Echec de la sauvegarde : constat AMBER, la session continue, rien n'est touche."""
    path = _poser_verrou(tmp_path, LANE, pid=200, debut_proc=1.0)
    monkeypatch.setattr(session_hygiene, "_reprendre_verrou_residuel",
                        lambda *a, **k: None)
    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-1",
        maintenant=1_700_000_000.0,
        etat_pid=_etat_par_pid({200: (True, 1.0)}))
    assert checks[0].level == session_hygiene.AMBER
    assert checks[0].data["sauvegarde"] == "echec"
    assert checks[0].data["bloque"] is False
    assert "n'est pas un refus" in checks[0].detail
    apres = json.loads(path.read_text(encoding="utf-8"))[LANE]
    assert apres["pid"] == 200, "sans preuve de conservation, l'entree reste intacte"
