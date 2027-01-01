"""Dispatch GPU : ce que l'organe refuse, et pourquoi.

L'organe (`scripts/coordination/gpu_dispatch.py`) calcule l'occupation d'un
device dans la duree et associe des jobs a des devices. Ses erreurs possibles
sont toutes du meme genre : **accepter un device ou un job qui ne le meritait
pas**. Les tests ci-dessous sont donc ecrits comme des **temoins negatifs** :
chaque cas refuse doit l'etre pour un motif nomme, et un cas qui doit etre
refuse ne doit pas passer.

Ce qui est prouve :

- une liberation **sans** `held` qui la precede ne compte **aucune**
  occupation (temoin negatif : un device jamais tenu n'a pas de taux) ;
- un second `held` pendant une reservation ouverte ne rouvre pas la fenetre ;
- les intervalles qui se recouvrent sont fusionnes par l'union, sans double compte ;
- une liberation publiee **tardivement** ferme la fenetre a la fin **annoncee**
  (le delai de publication n'est pas de l'occupation) ;
- une fenetre **ouverte** (held sans liberation) compte jusqu'a la fin de la
  fenetre demandee, et elle est signalee ;
- la serie journaliere ne depasse jamais 24 h ;
- le plan **refuse** un device tenu, un device en reservation perimee, un device
  dont la preuve d'etat est perimee, et un job trop gros pour tous les devices ;
- le plan choisit le device **le moins charge** (il decharge la carte deja la
  plus chargee) et respecte une preference de machine explicite ;
- l'admission locale refusee (charge de commit au plafond) ecarte le device
  local ;
- la commande de reservation nomme le device et le job, et passe par l'organe
  du registre (jamais un `observation_id` ecrit a la main).
"""
from __future__ import annotations

import datetime
import json
import re
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from coordination import gpu_dispatch as gd  # noqa: E402

UTC = datetime.timezone.utc


def _obs(machine="myia-ai-01", gpu=2, state="held", observed="2026-12-01T10:00:00Z",
         started=None, expected=None, holder="myia-ai-01:CoursIA-2", workload="w",
         issue="", obs_id="obs-x"):
    return {
        "actor": f"{machine}:CoursIA",
        "confidence": "high",
        "entity": {"gpu_index": gpu, "machine": machine},
        "evidence": "e",
        "fields": {
            "state": state,
            "holder": holder,
            "workload": workload,
            "started_at": started,
            "expected_end": expected,
            "issue": issue,
        },
        "ledger": "gpu-reservation",
        "observation_id": obs_id,
        "observed_at": observed,
        "schema": "debt-ledger-observation/v1",
    }


def _journal(*payloads) -> str:
    return "\n".join("[OBS] " + json.dumps(p, ensure_ascii=False) for p in payloads)


# --------------------------------------------------------------------------
# Occupation
# --------------------------------------------------------------------------

def test_released_sans_held_ne_compte_aucune_occupation():
    """TEMOIN NEGATIF : une liberation isolee ne fabrique pas d'occupation."""
    observations = gd.parse_journal(_journal(
        _obs(state="released", observed="2026-12-01T10:00:00Z"),
    ))
    windows = gd.build_windows(observations)
    assert windows == []
    since = gd.parse_ts("2026-12-01T00:00:00Z")
    until = gd.parse_ts("2026-12-02T00:00:00Z")
    assert gd.union_seconds(windows, since, until) == 0.0


def test_reannonce_held_ne_rouvre_pas_la_fenetre():
    """Un second held pendant la reservation active reste dans la meme fenetre."""
    observations = gd.parse_journal(_journal(
        _obs(state="held", observed="2026-12-01T10:00:00Z",
             started="2026-12-01T10:00:00Z", expected="2026-12-01T12:00:00Z"),
        _obs(state="held", observed="2026-12-01T11:00:00Z",
             started="2026-12-01T11:00:00Z", expected="2026-12-01T12:00:00Z"),
        _obs(state="released", observed="2026-12-01T12:00:00Z",
             started="2026-12-01T10:00:00Z", expected="2026-12-01T12:00:00Z"),
    ))
    windows = gd.build_windows(observations)
    assert len(windows) == 1
    assert windows[0].start == gd.parse_ts("2026-12-01T10:00:00Z")
    assert windows[0].end == gd.parse_ts("2026-12-01T12:00:00Z")


def test_union_fusionne_deux_intervalles_recouvrants():
    """Temoin negatif : l'union de [10,12) et [11,13) vaut trois heures."""
    start = gd.parse_ts("2026-12-01T10:00:00Z")
    windows = [
        gd.Window(device="myia-ai-01#gpu2", start=start,
                  end=gd.parse_ts("2026-12-01T12:00:00Z")),
        gd.Window(device="myia-ai-01#gpu2", start=gd.parse_ts("2026-12-01T11:00:00Z"),
                  end=gd.parse_ts("2026-12-01T13:00:00Z")),
    ]
    since = gd.parse_ts("2026-12-01T00:00:00Z")
    until = gd.parse_ts("2026-12-02T00:00:00Z")
    busy = gd.union_seconds(windows, since, until)
    assert busy == 3 * 3600.0
    assert busy / (until - since).total_seconds() < 1.0


def test_fenetre_quotidienne_reste_bornee_a_24h():
    """La série journalière ne dépasse pas une journée pour une fenêtre unique."""
    observations = gd.parse_journal(_journal(
        _obs(state="held", observed="2026-12-01T08:00:00Z",
             started="2026-12-01T08:00:00Z", expected="2026-12-01T20:00:00Z"),
        _obs(state="released", observed="2026-12-01T20:00:00Z",
             started="2026-12-01T08:00:00Z", expected="2026-12-01T20:00:00Z"),
    ))
    windows = gd.build_windows(observations)
    since = gd.parse_ts("2026-12-01T00:00:00Z")
    until = gd.parse_ts("2026-12-02T00:00:00Z")
    daily = gd.daily_series(windows, since, until)
    assert daily["2026-12-01"] == 12 * 3600.0
    assert max(daily.values()) <= 24 * 3600.0


def test_liberation_tardive_ferme_a_la_fin_annoncee():
    """Cas reel mesure : liberation publiee 43 jours apres la fin du run."""
    observations = gd.parse_journal(_journal(
        _obs(machine="myia-po-2023", gpu=1, state="held",
             observed="2026-10-21T16:29:30Z", started="2026-10-21T16:41:00Z",
             expected="2026-10-21T20:00:00Z", holder="myia-po-2023:CoursIA"),
        _obs(machine="myia-po-2023", gpu=1, state="released",
             observed="2026-12-03T04:30:09Z", started="2026-10-21T16:41:00Z",
             expected="2026-10-21T20:00:00Z", holder="myia-po-2023:CoursIA"),
    ))
    windows = gd.build_windows(observations)
    assert len(windows) == 1
    assert windows[0].end == gd.parse_ts("2026-10-21T20:00:00Z")
    assert windows[0].closed_by == "released-late"
    since = gd.parse_ts("2026-10-21T00:00:00Z")
    until = gd.parse_ts("2026-12-03T00:00:00Z")
    busy = gd.union_seconds(windows, since, until)
    assert busy == pytest.approx((3 * 3600 + 19 * 60), abs=60)


def test_liberation_normale_ferme_a_l_horodatage_de_publication():
    """Une liberation publiee dans les temps ferme a l'heure de publication."""
    observations = gd.parse_journal(_journal(
        _obs(state="held", observed="2026-12-01T10:00:00Z",
             started="2026-12-01T10:00:00Z", expected="2026-12-01T12:00:00Z"),
        _obs(state="released", observed="2026-12-01T10:30:00Z",
             started="2026-12-01T10:00:00Z", expected="2026-12-01T12:00:00Z"),
    ))
    windows = gd.build_windows(observations)
    assert windows[0].end == gd.parse_ts("2026-12-01T10:30:00Z")
    assert windows[0].closed_by == "released"


def test_fenetre_ouverte_comptee_jusqua_la_fin_et_signalee():
    """Un `held` jamais libere occupe jusqu'a la fin de la fenetre, et se voit."""
    observations = gd.parse_journal(_journal(
        _obs(state="held", observed="2026-12-01T10:00:00Z",
             started="2026-12-01T10:00:00Z", expected="2026-12-01T11:00:00Z"),
    ))
    windows = gd.build_windows(observations)
    assert windows[0].end is None
    since = gd.parse_ts("2026-12-01T00:00:00Z")
    until = gd.parse_ts("2026-12-01T12:00:00Z")
    states = gd.device_states(observations, windows, since, until)
    assert states[0].open_windows == 1
    assert states[0].busy_seconds == 2 * 3600.0


def test_etat_vivant_est_la_derniere_observation_publiee():
    observations = gd.parse_journal(_journal(
        _obs(state="held", observed="2026-12-01T10:00:00Z",
             started="2026-12-01T10:00:00Z", expected="2026-12-01T12:00:00Z"),
        _obs(state="released", observed="2026-12-01T11:00:00Z",
             started="2026-12-01T10:00:00Z", expected="2026-12-01T12:00:00Z"),
    ))
    windows = gd.build_windows(observations)
    states = gd.device_states(observations, windows,
                              gd.parse_ts("2026-12-01T00:00:00Z"),
                              gd.parse_ts("2026-12-01T12:00:00Z"))
    assert states[0].state == "released"


def test_fraicheur_de_la_preuve_est_mesuree():
    observations = gd.parse_journal(_journal(
        _obs(state="released", observed="2026-12-01T10:00:00Z"),
    ))
    windows = gd.build_windows(observations)
    states = gd.device_states(observations, windows,
                              gd.parse_ts("2026-12-01T00:00:00Z"),
                              gd.parse_ts("2026-12-02T10:00:00Z"))
    assert states[0].evidence_age_h == pytest.approx(24.0)


def test_roster_sans_source_n_est_pas_une_capacite():
    """TEMOIN NEGATIF : une capacite sans ligne qui l'etablit n'est pas retenue."""
    roster = gd.load_fleet(Path(__file__).resolve().parents[1] / "gpu_fleet.json")
    assert roster, "le roster de la flotte doit etre livre"
    for device, entry in roster.items():
        assert entry.get("source"), f"{device} : capacite sans source"
        assert entry.get("vram_gib"), f"{device} : capacite absente"


# --------------------------------------------------------------------------
# Plan de routage
# --------------------------------------------------------------------------

def _devices():
    since = gd.parse_ts("2026-12-01T00:00:00Z")
    until = gd.parse_ts("2026-12-02T00:00:00Z")
    observations = gd.parse_journal(_journal(
        _obs(state="released", observed="2026-12-01T10:00:00Z"),
    ))
    windows = gd.build_windows(observations)
    states = gd.device_states(observations, windows, since, until)
    gd._apply_fleet(states, gd.load_fleet())
    return states


def test_plan_refuse_un_device_tenu():
    states = _devices()
    states[0].state = "held"
    states[0].holder = "myia-po-2023:CoursIA"
    job = gd.Job(job_id="j1", vram_gib=4.0)
    assignments = gd.plan_jobs([job], states, max_evidence_age_h=24.0)
    assert assignments[0].verdict == gd.VERDICT_NO_DEVICE
    assert any("tenu" in reason for reason in assignments[0].reasons)


def test_plan_refuse_une_preuve_d_etat_perimee():
    states = _devices()
    states[0].evidence_age_h = 648.9
    job = gd.Job(job_id="j1", vram_gib=4.0)
    assignments = gd.plan_jobs([job], states, max_evidence_age_h=24.0)
    assert assignments[0].verdict == gd.VERDICT_NO_DEVICE
    assert any("perimee" in reason for reason in assignments[0].reasons)


def test_plan_refuse_un_job_trop_gros_pour_tous_les_devices():
    states = _devices()
    job = gd.Job(job_id="geant", vram_gib=80.0)
    assignments = gd.plan_jobs([job], states, max_evidence_age_h=1000.0)
    assert assignments[0].verdict == gd.VERDICT_NO_DEVICE
    assert assignments[0].reasons


def test_plan_choisit_le_device_le_moins_charge():
    states = _devices()
    states[0].device = "myia-ai-01#gpu2"
    states[0].machine = "myia-ai-01"
    states[0].occupancy_pct = 40.0
    states[0].vram_gib = 24.0
    states[0].evidence_age_h = 0.5
    second = gd.DeviceState(device="myia-po-2024#gpu0", machine="myia-po-2024",
                            gpu_index=0, state="released", evidence_age_h=0.5,
                            occupancy_pct=2.0, vram_gib=8.0)
    job = gd.Job(job_id="j1", vram_gib=4.0)
    assignments = gd.plan_jobs([job], [states[0], second], max_evidence_age_h=24.0)
    assert assignments[0].verdict == gd.VERDICT_ASSIGNED
    assert assignments[0].device == "myia-po-2024#gpu0"


def test_plan_respecte_la_preference_de_machine():
    states = _devices()
    states[0].device = "myia-ai-01#gpu2"
    states[0].machine = "myia-ai-01"
    states[0].occupancy_pct = 90.0
    states[0].vram_gib = 24.0
    states[0].evidence_age_h = 0.5
    second = gd.DeviceState(device="myia-po-2024#gpu0", machine="myia-po-2024",
                            gpu_index=0, state="released", evidence_age_h=0.5,
                            occupancy_pct=1.0, vram_gib=8.0)
    job = gd.Job(job_id="j1", vram_gib=4.0, preferred_machine="myia-ai-01")
    assignments = gd.plan_jobs([job], [states[0], second], max_evidence_age_h=24.0)
    assert assignments[0].device == "myia-ai-01#gpu2"


def test_plan_refuse_le_device_local_si_admission_refusee():
    states = _devices()
    states[0].machine = "myia-ai-01"
    states[0].evidence_age_h = 0.5
    states[0].vram_gib = 24.0
    job = gd.Job(job_id="j1", vram_gib=4.0)
    local = {"machine": "myia-ai-01", "blocked": True,
             "reason": "charge de commit de l'hote 91.0 % >= plafond 90 %"}
    assignments = gd.plan_jobs([job], states, max_evidence_age_h=24.0,
                                local_admission=local)
    assert assignments[0].verdict == gd.VERDICT_NO_DEVICE
    assert any("admission locale refusee" in reason for reason in assignments[0].reasons)


def test_plan_refuse_le_device_local_si_la_vram_libre_manque():
    states = _devices()
    states[0].machine = "myia-ai-01"
    states[0].evidence_age_h = 0.5
    states[0].vram_gib = 24.0
    job = gd.Job(job_id="j1", vram_gib=20.0)
    local = {"machine": "myia-ai-01", "blocked": False, "reason": "",
             "commit_pct": 40.0, "free_gib": 6.0}
    assignments = gd.plan_jobs([job], states, max_evidence_age_h=24.0,
                                local_admission=local)
    assert assignments[0].verdict == gd.VERDICT_NO_DEVICE
    assert any("Go libres" in reason for reason in assignments[0].reasons)


def test_plan_refuse_le_device_local_si_la_porte_de_ram_est_orange():
    """Mesure du 28/12 : commit a 67 % (sous le plafond) mais RAM ORANGE.

    La porte de RAM est celle du workspace Maintenance ; le commit sous le
    plafond ne suffit pas : c'est la place **restante** qui decide.
    """
    states = _devices()
    states[0].machine = "myia-ai-01"
    states[0].evidence_age_h = 0.5
    states[0].vram_gib = 24.0
    job = gd.Job(job_id="j1", vram_gib=4.0, ram_gib=16.0)
    local = {
        "machine": "myia-ai-01", "blocked": False, "reason": "",
        "commit_pct": 67.0, "free_gib": 23.9,
        "memory": {"level": "ORANGE", "available_gb": 33,
                   "vmmem_wsl_commit_gb": 162.2, "commit_pct": 67.1},
    }
    assignments = gd.plan_jobs([job], states, max_evidence_age_h=24.0,
                                local_admission=local)
    assert assignments[0].verdict == gd.VERDICT_NO_DEVICE
    assert any("RAM" in reason for reason in assignments[0].reasons)


def test_porte_de_ram_n_invente_pas_de_seuil_pour_un_job_sans_besoin_declare():
    """Un job qui ne declare pas de besoin de RAM n'est pas refuse : le verdict
    est rapporte, pas converti en seuil."""
    states = _devices()
    states[0].machine = "myia-ai-01"
    states[0].evidence_age_h = 0.5
    states[0].vram_gib = 24.0
    job = gd.Job(job_id="leger", vram_gib=4.0)
    local = {
        "machine": "myia-ai-01", "blocked": False, "reason": "",
        "commit_pct": 67.0, "free_gib": 23.9,
        "memory": {"level": "ORANGE", "available_gb": 33,
                   "vmmem_wsl_commit_gb": 162.2, "commit_pct": 67.1},
    }
    assignments = gd.plan_jobs([job], states, max_evidence_age_h=24.0,
                                local_admission=local)
    assert assignments[0].verdict == gd.VERDICT_ASSIGNED
    assert any("RAM ORANGE" in reason for reason in assignments[0].reasons)


def test_porte_de_ram_par_lot_prime_sur_le_verdict_general():
    """Le verdict general est VERT, celui du lot de 16 Go est ORANGE : c'est le
    second qui tranche (c'est lui qui est interroge avec `-NeedGB`)."""
    states = _devices()
    states[0].machine = "myia-ai-01"
    states[0].evidence_age_h = 0.5
    states[0].vram_gib = 24.0
    job = gd.Job(job_id="j1", vram_gib=4.0, ram_gib=16.0)
    local = {
        "machine": "myia-ai-01", "blocked": False, "reason": "",
        "commit_pct": 67.0, "free_gib": 23.9,
        "memory": {"level": "VERT", "available_gb": 33, "commit_pct": 67.1},
    }
    gates = {"j1": {"level": "ORANGE", "available_gb": 33,
                    "vmmem_wsl_commit_gb": 162.2, "commit_pct": 67.1,
                    "reason": "un lot de 16 Go laisserait 17 Go, plancher 24.9"}}
    assignments = gd.plan_jobs([job], states, max_evidence_age_h=24.0,
                                local_admission=local, memory_gates=gates)
    assert assignments[0].verdict == gd.VERDICT_NO_DEVICE
    assert any("RAM de l'hote ORANGE" in reason for reason in assignments[0].reasons)


def test_commande_de_reservation_nome_le_device_et_le_job():
    device = gd.DeviceState(device="myia-ai-01#gpu2", machine="myia-ai-01", gpu_index=2)
    job = gd.Job(job_id="relecture-sondes", vram_gib=6.0, issue="jsboige/CoursIA#35181")
    command = gd.reservation_command(device, job)
    assert "myia-ai-01#gpu2" in command
    assert "relecture-sondes" in command
    assert "debt_ledger.py append" in command
    # jamais d'observation_id ecrit a la main : l'organe le calcule.
    assert "observation_id" not in command


# --------------------------------------------------------------------------
# Rendu — le bloc publie sur le dashboard
# --------------------------------------------------------------------------

def test_rendu_occupation_formate_les_heures_occupees():
    """TEMOIN : le rendu passe par le formateur d'heures partage.

    Symptome mesure le 28/12 : apres le decoupage du module en quatre, le
    rendu appelait `human_hours` sans l'importer — `NameError` a l'execution
    de la commande `occupancy`, alors que la suite de tests restait verte
    (aucun test ne rendait). Ce test rend la branche qui leve.
    """
    since = gd.parse_ts("2026-12-01T00:00:00Z")
    until = gd.parse_ts("2026-12-02T00:00:00Z")
    observations = gd.parse_journal(_journal(
        _obs(state="held", observed="2026-12-01T10:00:00Z",
             started="2026-12-01T10:00:00Z", expected="2026-12-01T12:00:00Z"),
        _obs(state="released", observed="2026-12-01T12:00:00Z",
             started="2026-12-01T10:00:00Z", expected="2026-12-01T12:00:00Z"),
    ))
    windows = gd.build_windows(observations)
    states = gd.device_states(observations, windows, since, until)
    rendered = gd.render_occupancy(states, windows, since, until,
                                   daily=gd.daily_series(windows, since, until))
    assert "2.0 h" in rendered, rendered
    assert "`myia-ai-01#gpu2`" in rendered
    assert "2026-12-01 : 2.00 h" in rendered


def test_rendu_plan_nomme_le_device_et_le_verdict():
    states = _devices()
    states[0].machine = "myia-ai-01"
    states[0].evidence_age_h = 0.5
    states[0].vram_gib = 24.0
    job = gd.Job(job_id="petit", vram_gib=2.0)
    assignments = gd.plan_jobs([job], states, max_evidence_age_h=24.0)
    rendered = gd.render_plan(assignments)
    assert "`petit`" in rendered
    assert gd.VERDICT_ASSIGNED in rendered


def test_roster_declare_la_lane_qui_porte_chaque_device():
    """TEMOIN NEGATIF : un device sans lane declaree n'a pas de proprietaire.

    La lane est ce qui permet de dire **qui publie** la reservation : le
    registre est un etat par machine. Un roster qui l'omet laisserait le plan
    attribuer la reservation d'une carte distante a la machine du demandeur,
    qui ne peut pas la mesurer.
    """
    roster = gd.load_fleet(Path(__file__).resolve().parents[1] / "gpu_fleet.json")
    for device, entry in roster.items():
        assert entry.get("lane"), f"{device} : lane proprietaire absente"
        assert entry.get("lane_source"), f"{device} : source de la lane absente"


def test_reservation_distant_est_publiee_par_la_lane_du_device():
    """TEMOIN : un device distant se reserve par la lane de SA machine.

    L'observation d'une carte ne peut etre publiee que par la machine qui la
    porte : une reservation attributee a une autre lane attribue l'evidence a
    quelqu'un qui ne l'a pas vue.
    """
    device = gd.DeviceState(device="myia-po-2024#gpu0", machine="myia-po-2024",
                             gpu_index=0, lane="myia-po-2024:CoursIA")
    job = gd.Job(job_id="sondes-m3-relecture", vram_gib=5.0,
                 actor="myia-ai-01:CoursIA-2")
    command = gd.reservation_command(device, job)
    assert '--actor "myia-po-2024:CoursIA"' in command
    assert '"holder": "myia-po-2024:CoursIA"' in command
    # le demandeur reste trace : il ne disparait pas du registre.
    assert "sondes-m3-relecture (demande myia-ai-01:CoursIA-2)" in command
    # la mesure d'admission est celle de la machine qui porte la carte.
    assert "sur myia-po-2024" in command


def test_reservation_distant_ne_fige_pas_l_heure_de_depart():
    """TEMOIN : un `started_at` fige a l'heure du plan ouvrirait la fenetre
    d'occupation avant le debut reel du job."""
    device = gd.DeviceState(device="myia-po-2024#gpu0", machine="myia-po-2024",
                             gpu_index=0, lane="myia-po-2024:CoursIA")
    job = gd.Job(job_id="sondes-m3-relecture", vram_gib=5.0,
                 actor="myia-ai-01:CoursIA-2")
    command = gd.reservation_command(device, job)
    assert "UTC_DEPART" in command
    assert "2026-12-28T20" not in command


def test_reservation_locale_conserve_l_actor_demandeur():
    """La carte locale reste reservee par la lane qui la tient."""
    device = gd.DeviceState(device="myia-ai-01#gpu2", machine="myia-ai-01",
                             gpu_index=2, lane="myia-ai-01:CoursIA-2")
    job = gd.Job(job_id="grpo-qwen3-8b-seed-0", vram_gib=20.0,
                 actor="myia-ai-01:CoursIA-2")
    command = gd.reservation_command(device, job)
    assert '--actor "myia-ai-01:CoursIA-2"' in command
    assert "UTC_DEPART" not in command
    # L'heure de depart est figee a l'heure du plan : un horodatage ISO reel,
    # proche de l'instant present -- jamais une annee figee dans le test
    # (l'assertion en "2026-" a fait échouer la suite au passage a 2027).
    match = re.search(r'"started_at": "([^"]+)"', command)
    assert match, command
    depart = gd.parse_ts(match.group(1))
    assert abs((datetime.datetime.now(UTC) - depart).total_seconds()) < 300


def test_le_plan_nomme_la_lane_pour_un_device_distant():
    """Le plan dit a qui la commande est destinee : le demandeur ne doit pas
    croire qu'il execute lui-meme sur une carte qu'il ne mesure pas."""
    states = _devices()
    states[0].device = "myia-po-2024#gpu0"
    states[0].machine = "myia-po-2024"
    states[0].lane = "myia-po-2024:CoursIA"
    states[0].evidence_age_h = 0.5
    states[0].vram_gib = 8.0
    job = gd.Job(job_id="sondes-m3-relecture", vram_gib=5.0,
                 actor="myia-ai-01:CoursIA-2")
    assignments = gd.plan_jobs([job], states, max_evidence_age_h=24.0)
    assert assignments[0].device == "myia-po-2024#gpu0"
    assert any("reservation a publier par myia-po-2024:CoursIA" in reason
               for reason in assignments[0].reasons)


def test_commande_de_lancement_epingle_le_device():
    """TEMOIN : la commande porte le device, pas l'inverse.

    `CUDA_VISIBLE_DEVICES` designe la carte : un job lance sans epinglage
    peut prendre la carte du vLLM (GPU 0/1) au lieu de celle reservee.
    """
    device = gd.DeviceState(device="myia-ai-01#gpu2", machine="myia-ai-01", gpu_index=2)
    job = gd.Job(job_id="grpo-seed-0", vram_gib=20.0,
                 cmd="python -u probe_15099_dapo_grpo.py run --model qwen3_8b --seed 0")
    command = gd.launch_command(device, job)
    assert command.startswith("CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=2 ")
    assert "--seed 0" in command
    # un job sans commande declaree n'invente pas de commande.
    assert gd.launch_command(device, gd.Job(job_id="vide")) == ""


def test_le_plan_rend_la_commande_de_lancement_du_job_route():
    states = _devices()
    states[0].machine = "myia-ai-01"
    states[0].evidence_age_h = 0.5
    states[0].vram_gib = 24.0
    job = gd.Job(job_id="grpo-seed-0", vram_gib=20.0,
                 cmd="python -u probe_15099_dapo_grpo.py run --model qwen3_8b --seed 0")
    assignments = gd.plan_jobs([job], states, max_evidence_age_h=24.0)
    rendered = gd.render_plan(assignments)
    assert "CUDA_VISIBLE_DEVICES=2" in rendered
    assert "debt_ledger.py append" in rendered


def test_jobs_sont_ordonnes_par_priorite_puis_par_taille():
    states = _devices()
    states[0].evidence_age_h = 0.5
    states[0].vram_gib = 24.0
    jobs = [
        gd.Job(job_id="petit", vram_gib=1.0, priority=0),
        gd.Job(job_id="gros", vram_gib=8.0, priority=0),
        gd.Job(job_id="urgent", vram_gib=2.0, priority=5),
    ]
    assignments = gd.plan_jobs(jobs, states, max_evidence_age_h=24.0)
    assert [a.job.job_id for a in assignments] == ["urgent", "gros", "petit"]


def test_le_registre_des_jobs_gpu_ne_comporte_aucune_entree_muette():
    """Aucun job du registre ne doit etre muet.

    Un job sans `cmd` ni `blocked` n'est ni launchable (le plan n'invente pas
    de commande : cf. `launch_command`) ni explicable (personne ne sait ce
    qui l'attend) ; il occupe une place dans la file sans rien dire.

    Ce temoin garde l'invariant le plus faible, qui reste vrai **hors ligne** :
    la peremption des conditions (une condition qui nomme un evenement deja
    passe) ne se voit qu'avec GitHub, et elle a ete traitee a la main le
    30/12 -- la PR #35380 etait fusionnee depuis le 30/12 05:53Z alors que la
    condition du job `sondes-m3-relecture` disait encore « non mergee ».
    """
    registre = Path(__file__).resolve().parents[1] / "gpu_jobs.json"
    jobs = gd._load_jobs(registre)
    assert jobs, "le registre des jobs GPU est vide"

    for job in jobs:
        assert job.cmd or job.blocked, (
            f"job {job.job_id} muet : ni commande ni condition bloquante")
        assert job.vram_gib > 0, f"job {job.job_id} : besoin de VRAM absent"
        assert job.est_minutes > 0, f"job {job.job_id} : duree estimee absente"
        assert job.issue, f"job {job.job_id} : issue absente"
        assert job.actor, f"job {job.job_id} : acteur absent"


def test_les_commandes_du_registre_designent_un_interpreteur_explicite():
    """TEMOIN NEGATIF : une commande qui dit « python » sans dire lequel echoue.

    Mesure du 30/12 18:33Z sur la machine de la lane : le `python` du PATH est
    `C:\\Python314\\python.exe`, qui n'a **ni `trl` ni `peft`** — la commande
    declaree pour le bras GRPO 9B echouait donc au premier import, sans
    toucher la carte. La commande doit nommer l'interpreteur qui porte la
    pile (ici `coursia-ml-training`, valide par le selftest du probe :
    60/60 le 30/12 18:29Z).
    """
    registre = Path(__file__).resolve().parents[1] / "gpu_jobs.json"
    jobs = gd._load_jobs(registre)

    for job in jobs:
        if not job.cmd:
            continue
        first = job.cmd.split()[0]
        assert first not in ("python", "python3", "python.exe"), (
            f"job {job.job_id} : commande ambigue ({first}) — "
            "l'interpreteur doit etre nomme (le `python` du PATH n'a pas la pile)")
        assert "/" in first or "\\" in first, (
            f"job {job.job_id} : interpreteur non explicite ({first})")


def test_les_conditions_statiques_ne_figent_pas_la_porte_de_ram():
    """TEMOIN NEGATIF : une porte instantanee figee dans le registre le tue.

    La porte de RAM de l'hote est interrogee a **chaque plan** par l'organe
    (`gpu_dispatch.py plan` interroge `check_memory_headroom.ps1` avec le
    besoin declare du job et refuse en `MEMORY_GATE`). Ecrire son verdict
    dans la condition statique d'un job figeait une mesure qui perime en
    quelques minutes : les sept jobs du registre etaient `BLOCKED` sur des
    verdicts de RAM deja depasses (lecon : une condition bloquante perimee
    garde le plan mort).
    """
    registre = Path(__file__).resolve().parents[1] / "gpu_jobs.json"
    jobs = gd._load_jobs(registre)

    for job in jobs:
        if not job.blocked:
            continue
        assert "check_memory_headroom" not in job.blocked, (
            f"job {job.job_id} : condition statique figee sur la porte de RAM "
            "(elle est interrogee a chaque plan)")
        assert "ORANGE" not in job.blocked, (
            f"job {job.job_id} : condition statique figee sur un verdict "
            "instantane (ORANGE) — le plan la lit comme une cause permanente")


def test_job_bloque_est_lu_et_ne_recoit_aucune_commande(tmp_path):
    jobs_path = tmp_path / "jobs.json"
    jobs_path.write_text(json.dumps({
        "jobs": [{
            "id": "sondes-m3-relecture",
            "vram_gib": 5.0,
            "cmd": "python run_probe.py",
            "blocked": "PR #35380 non mergee",
        }],
    }), encoding="utf-8")

    job = gd._load_jobs(jobs_path)[0]
    states = _devices()
    states[0].machine = "myia-ai-01"
    states[0].evidence_age_h = 0.5
    states[0].vram_gib = 24.0
    assignment = gd.plan_jobs([job], states, max_evidence_age_h=24.0)[0]

    assert assignment.verdict == gd.VERDICT_BLOCKED
    assert assignment.device == ""
    assert "PR #35380 non mergee" in assignment.reasons[0]
    assert assignment.reservation == ""
    assert assignment.launch == ""
    assert assignment.to_dict()["blocked"] == "PR #35380 non mergee"


# --------------------------------------------------------------------------
# Les sources citees par les jobs : elles doivent exister, ou nommer leur PR
# --------------------------------------------------------------------------

REPO_ROOT = Path(__file__).resolve().parents[3]
CITED_PATH = re.compile(r"(?:MyIA\.AI\.Notebooks|scripts|docs)/[A-Za-z0-9_./+-]+")
CITED_RELATIVE = re.compile(
    r"[A-Za-z0-9_.-]+/[A-Za-z0-9_./+-]*\.(?:md|json|py|ps1|ipynb|txt|yml|yaml|cfg|toml)"
)


def _cited_paths(text: str) -> set[str]:
    """Les chemins cites par un texte, sans les doublons de suffixe.

    Le chemin a prefixe de depot (`MyIA.AI.Notebooks/...`, `scripts/...`,
    `docs/...`) est prioritaire : une sous-chaine du meme chemin relevee par
    la forme relative ne se resout pas depuis la racine, elle est donc
    ecartee. Les chemins absolus (Windows, POSIX) et les outils locaux sans
    barre oblique restent hors perimetre : ils ne sont pas des chemins du
    depot.
    """
    prefixes = list(CITED_PATH.finditer(text))
    cites = {match.group(0).rstrip(".") for match in prefixes}
    for match in CITED_RELATIVE.finditer(text):
        if any(match.start() < p.end() and p.start() < match.end() for p in prefixes):
            continue
        cites.add(match.group(0).rstrip("."))
    return cites


def test_les_sources_citees_par_les_jobs_se_resolvent_ou_nominent_leur_pr():
    """TEMOIN : une source citee est un chemin **vivant** dans le depot.

    Constat du 29/12 : le job `grpo-qwen35-9b-seed-0` citait
    `scripts/results/m19_minicpm5_grpo/qwen35_9b_seed42_smoke.json` — un chemin
    qui n'existe pas : l'artefact est sous
    `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/`. Le cout annonce du
    smoke 9B (247,1 s/step) n'etait donc pas verifiable depuis le depot, et
    l'agent qui lisait la source ne pouvait pas la retrouver.

    Regle : une source citee doit **se resoudre** dans le depot ; si elle
    n'existe pas encore, le job doit nommer la PR qui l'apporte.

    Perimetre (borne, et dit) : la garde lit **toutes les valeurs texte** du
    job — pas seulement `source`, `note` et `blocked` : une citation dans
    `cmd` l'echappait. Elle couvre les chemins a prefixe de depot et les
    chemins relatifs termines par une extension connue ; un chemin absolu
    (machine) ou un outil local sans barre oblique n'est pas un chemin du
    depot et reste hors perimetre.
    """
    jobs_path = REPO_ROOT / "scripts" / "coordination" / "gpu_jobs.json"
    payload = json.loads(jobs_path.read_text(encoding="utf-8"))
    jobs = payload["jobs"] if isinstance(payload, dict) else payload

    for job in jobs:
        text = " ".join(
            str(value) for value in job.values() if isinstance(value, str)
        )
        for path in sorted(_cited_paths(text)):
            if (REPO_ROOT / path).exists():
                continue
            assert re.search(r"PR #\d+", text), (
                f"{job['id']} cite {path}, qui n'existe pas dans le depot, "
                f"sans nommer la PR qui l'apporte"
            )


def test_le_taux_annonce_est_un_taux_de_reservation():
    """TEMOIN : le rendu dit ce que le registre sait, et rien de plus.

    Le registre enregistre des **reservations**, pas une occupation de carte
    mesuree : un `held` compte jusqu'a sa liberation, ou jusqu'a la fin de la
    fenetre demandee s'il reste ouvert. Le bloc publie doit le dire, sinon le
    lecteur prend un taux de reservation pour une mesure de calcul.
    """
    since = gd.parse_ts("2026-12-01T00:00:00Z")
    until = gd.parse_ts("2026-12-02T00:00:00Z")
    observations = gd.parse_journal(_journal(
        _obs(state="held", observed="2026-12-01T10:00:00Z",
             started="2026-12-01T10:00:00Z", expected="2026-12-01T12:00:00Z"),
        _obs(state="released", observed="2026-12-01T12:00:00Z",
             started="2026-12-01T10:00:00Z", expected="2026-12-01T12:00:00Z"),
    ))
    windows = gd.build_windows(observations)
    states = gd.device_states(observations, windows, since, until)
    rendered = gd.render_occupancy(states, windows, since, until,
                                   daily=gd.daily_series(windows, since, until))

    assert "taux de reservation" in rendered, rendered
    assert "mesuree" not in rendered, rendered
