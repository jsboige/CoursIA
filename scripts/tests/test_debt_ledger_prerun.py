#!/usr/bin/env python3
"""L'observation `held` est PRE-RUN -- la regle et son temoin.

#32537 : le protocole du ledger GPU exige de publier l'observation `held`
AVANT le geste de lancement (« pas apres -- sinon collision possible »), et
rien ne l'imposait a l'organe : une observation publiee apres le lancement
qu'elle annonce etait indistinguable d'une reservation pre-run.

Ce fichier porte deux temoins :

* les **fonctions pures** du module `scripts/coordination/debt_ledger_prerun.py`
  -- l'ecart, le refus, les fenetres deja annoncees (le renouvellement) ;
* le **temoin de discrimination** : sur la meme entite, une observation
  pre-run est ADMISE et une observation publiee 12 h 44 apres le debut de sa
  fenetre est REFUSEE au build (rien n'est ecrit, l'appelant corrige). Sur
  l'organe d'AVANT le fix, le second cas etait accepte (exit 0, enveloppe
  ecrase dans le spool) : ce test echouait donc.

La LECTURE reste tolérante, et c'est deliberé : une enveloppe deja publiee
demeure lisible et le contrat de la gate ne bouge pas (temoin en fin de
fichier).

Aucun test de ce fichier ne parle au reseau.
"""
from __future__ import annotations

import json
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import debt_ledger as dl  # noqa: E402
import debt_ledger_prerun as prerun  # noqa: E402
from debt_ledger_parsing import Record  # noqa: E402

#: La machine et le device du scenario mesure (le GPU 2 de ce siege).
ENTITY = {"machine": "myia-ai-01", "gpu_index": 2}
LANE = "myia-ai-01:CoursIA-2"

#: Les trois instants du scenario : le debut de la fenetre annoncee, la
#: publication de l'observation, et le moment ou la gate est interrogee.
STARTED = datetime(2026, 12, 16, 8, 32, 24, tzinfo=timezone.utc)
PUBLISHED_LATE = datetime(2026, 12, 16, 21, 17, 0, tzinfo=timezone.utc)
PUBLISHED_PRE_RUN = datetime(2026, 12, 16, 8, 32, 24, tzinfo=timezone.utc)
NOW = datetime(2026, 12, 16, 22, 0, 0, tzinfo=timezone.utc)

STARTED_Z = "2026-12-16T08:32:24Z"
EXPECTED_END_Z = "2026-12-17T18:00:00Z"


def _state_dir(tmp_path):
    """Un etat local initialise (spool du registre GPU)."""
    state_dir = tmp_path / "state"
    assert (
        dl.main(
            [
                "init",
                "--state-dir",
                str(state_dir),
                "--ledger",
                dl.GPU_RESERVATION,
                "--apply",
            ]
        )
        == 0
    )
    return state_dir


def _append(
    state_dir,
    *,
    observed_at: str,
    started_at: str | None = STARTED_Z,
    state: str = "held",
    holder: str = LANE,
    entity: str = "myia-ai-01#gpu2",
    actor: str = LANE,
):
    """Une observation `held` publiee par le poste local."""
    fields = {"state": state, "holder": holder, "workload": "chaine 8B"}
    if started_at is not None:
        fields["started_at"] = started_at
    fields["expected_end"] = EXPECTED_END_Z
    return dl.main(
        [
            "append",
            "--ledger",
            dl.GPU_RESERVATION,
            "--entity",
            entity,
            "--actor",
            actor,
            "--observed-at",
            observed_at,
            "--evidence",
            "sonde locale",
            "--confidence",
            "high",
            "--fields-json",
            json.dumps(fields),
            "--state-dir",
            str(state_dir),
            "--quiet",
        ]
    )


def _spool_count(state_dir) -> int:
    spool = state_dir / dl.GPU_RESERVATION / "spool"
    return len([path for path in spool.glob("*.json")])


def _record(
    *,
    observed_at: datetime,
    started_at: str | None,
    state: str = "held",
    holder: str = LANE,
    observation_id: str = "obs-1",
) -> Record:
    """Un enregistrement du ledger, avec les champs d'une reservation GPU."""
    fields = {"state": state, "holder": holder, "workload": "chaine 8B"}
    if started_at is not None:
        fields["started_at"] = started_at
    fields["expected_end"] = EXPECTED_END_Z
    return Record(
        entity=dict(ENTITY),
        key="myia-ai-01#gpu2",
        actor=LANE,
        observed_at=observed_at,
        confidence="high",
        evidence="sonde locale",
        observation_id=observation_id,
        message_id=None,
        source="test",
        fields=fields,
    )


# --- le module pur -----------------------------------------------------------


def test_l_ecart_est_none_pour_une_observation_pre_run():
    assert (
        prerun.pre_run_gap(
            state="held", started_at=PUBLISHED_PRE_RUN, observed_at=PUBLISHED_PRE_RUN
        )
        is None
    )


def test_l_ecart_none_pour_une_fenetre_future():
    assert (
        prerun.pre_run_gap(
            state="held",
            started_at=NOW + timedelta(hours=2),
            observed_at=PUBLISHED_PRE_RUN,
        )
        is None
    )


def test_l_ecart_est_none_pour_un_etat_qui_n_est_pas_un_held():
    assert (
        prerun.pre_run_gap(state="released", started_at=STARTED, observed_at=PUBLISHED_LATE)
        is None
    )


def test_l_ecart_est_none_sans_fenetre_datee():
    assert (
        prerun.pre_run_gap(state="held", started_at=None, observed_at=PUBLISHED_LATE)
        is None
    )


def test_la_tolerance_d_horloge_absorbe_un_decalage_court():
    assert (
        prerun.pre_run_gap(
            state="held",
            started_at=PUBLISHED_PRE_RUN - timedelta(seconds=45),
            observed_at=PUBLISHED_PRE_RUN,
        )
        is None
    )


def test_l_ecart_compte_les_secondes_de_retard():
    gap = prerun.pre_run_gap(state="held", started_at=STARTED, observed_at=PUBLISHED_LATE)
    assert gap is not None
    assert 45_000 < gap < 46_000


def test_le_refus_nomme_l_ecart_et_la_regle():
    reason = prerun.prerun_refusal(
        state="held",
        holder=LANE,
        started_at=STARTED,
        observed_at=PUBLISHED_LATE,
    )
    assert reason is not None
    assert "PRE-RUN" in reason
    assert "2026-12-16T08:32:24+00:00" in reason


def test_une_observation_pre_run_n_est_pas_refusee():
    assert (
        prerun.prerun_refusal(
            state="held",
            holder=LANE,
            started_at=PUBLISHED_PRE_RUN,
            observed_at=PUBLISHED_PRE_RUN,
        )
        is None
    )


def test_les_fenetres_deja_annoncees_sont_reconnues():
    observations = [
        {"fields": {"state": "held", "holder": LANE, "started_at": STARTED_Z}},
        {"fields": {"state": "released", "holder": LANE, "started_at": STARTED_Z}},
        {"fields": {"state": "held", "holder": LANE}},
        {"fields": {"state": "held", "holder": LANE, "started_at": "pas une date"}},
        "pas une observation",
    ]
    windows = prerun.announced_windows(observations)
    assert windows == {(LANE, STARTED.isoformat())}


def test_un_renouvellement_d_une_fenetre_deja_annoncee_est_admis_par_la_decision():
    """La flotte connait deja cette occupation : l'enveloppe ne reserve rien
    de neuf, et la refuser empecherait la liberation du device."""
    announced = prerun.announced_windows(
        [{"fields": {"state": "held", "holder": LANE, "started_at": STARTED_Z}}]
    )
    assert (
        prerun.prerun_refusal(
            state="held",
            holder=LANE,
            started_at=STARTED,
            observed_at=PUBLISHED_LATE,
            announced=announced,
        )
        is None
    )


def test_un_renouvellement_d_une_fenetre_inconnue_est_refuse():
    announced = prerun.announced_windows(
        [{"fields": {"state": "held", "holder": LANE, "started_at": STARTED_Z}}]
    )
    reason = prerun.prerun_refusal(
        state="held",
        holder=LANE,
        started_at=STARTED + timedelta(hours=1),
        observed_at=PUBLISHED_LATE,
        announced=announced,
    )
    assert reason is not None
    assert "PRE-RUN" in reason


# --- le temoin de discrimination (l'organe) -----------------------------------


def test_une_observation_publiee_apres_le_lancement_est_refusee(tmp_path, capsys):
    """Le cas mesure du 16/12 : la chaine lancee a 08:32:24Z, l'enveloppe
    `held` publiee a 21:17Z. Le build refuse, et RIEN n'est ecrit."""
    state_dir = _state_dir(tmp_path)
    assert _append(state_dir, observed_at="2026-12-16T21:17:00Z") == 1
    err = capsys.readouterr().err
    assert "PRE_RUN_HOLD" in err
    assert "PRE-RUN" in err
    assert _spool_count(state_dir) == 0


def test_une_observation_pre_run_est_admise(tmp_path, capsys):
    state_dir = _state_dir(tmp_path)
    assert _append(state_dir, observed_at="2026-12-16T08:32:24Z") == 0
    capsys.readouterr()
    assert _spool_count(state_dir) == 1


def test_un_renouvellement_d_une_fenetre_deja_annoncee_est_admis(tmp_path, capsys):
    """La meme fenetre, re-annoncee apres son debut : admis, parce que la
    flotte la connait deja. C'est la forme mesuree dans le registre reel
    (4 renouvellements sur 154 enveloppes `held`)."""
    state_dir = _state_dir(tmp_path)
    assert _append(state_dir, observed_at="2026-12-16T08:32:24Z") == 0
    assert _append(state_dir, observed_at="2026-12-16T21:17:00Z") == 0
    capsys.readouterr()
    assert _spool_count(state_dir) == 2


def test_les_autres_formes_ne_bougent_pas(tmp_path, capsys):
    """Une liberation, une fenetre non datee, une annonce d'un autre device :
    rien de tout cela n'est concerne par la regle PRE-RUN."""
    state_dir = _state_dir(tmp_path)
    assert _append(state_dir, observed_at="2026-12-16T21:17:00Z", state="released") == 0
    assert _append(state_dir, observed_at="2026-12-16T21:17:00Z", started_at=None) == 0
    assert (
        _append(
            state_dir,
            observed_at="2026-12-16T08:32:24Z",
            entity="myia-po-2025#gpu0",
            actor="myia-po-2025:CoursIA-2",
        )
        == 0
    )
    capsys.readouterr()
    assert _spool_count(state_dir) == 3


def test_le_refus_ne_depend_pas_de_la_lane(tmp_path, capsys):
    """La regle porte sur l'ENVELOPPE, pas sur la lane : une autre machine
    qui annonce une fenetre deja commencee est refusee de meme."""
    state_dir = _state_dir(tmp_path)
    assert (
        _append(
            state_dir,
            observed_at="2026-12-16T21:17:00Z",
            entity="myia-po-2025#gpu0",
            actor="myia-po-2025:CoursIA-2",
            holder="myia-po-2025:CoursIA-2",
        )
        == 1
    )
    capsys.readouterr()
    assert _spool_count(state_dir) == 0


def test_la_lecture_reste_tolerante_et_la_gate_ne_bouge_pas():
    """Choix deliberé : le refus est au BUILD. Une enveloppe deja publiee
    reste lisible, et la gate rend le meme verdict qu'avant le fix."""
    verdict, _reason = dl.evaluate_gpu_pending(
        [_record(observed_at=PUBLISHED_LATE, started_at=STARTED_Z)],
        ENTITY,
        NOW,
        LANE,
    )
    assert verdict == "OK_TO_RUN"
