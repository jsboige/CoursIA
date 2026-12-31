"""Dispatch GPU : la MARGE d'un device distant, pas sa capacite.

Fichier dedie (et non `test_gpu_dispatch.py`) : la PR meree sur les
conditions du plan touche deja ce dernier fichier ; deux PR ouvertes de la
meme lane sur le **meme** fichier se marchent dessus au merge (#33188).

Ce qui est prouve :

- une carte de 24 Go dont il ne reste que 8,09 Go libres **refuse** un job
  de 12 Go (la marge prime sur la capacite) ;
- la porte de RAM de l'hote **distant** est une porte : ORANGE refuse un job
  qui declare un besoin de RAM ;
- un device distant VERT et ample est accepte (la porte ne bloque que ce
  qu'elle doit bloquer) ;
- une marge absente se **dit** dans le plan : un plan qui n'a mesure que la
  capacite ne doit pas se lire comme un plan qui a mesure la carte ;
- la lecture d'une observation tolerate un champ mal forme.
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from coordination import gpu_dispatch as gd  # noqa: E402



# ---------------------------------------------------------------------------
# La MARGE d'un device distant : ce que le plan ne savait pas le 30/12
# ---------------------------------------------------------------------------
#
# Incident mesure (myia-po-2023:CoursIA, 30/12) : la carte 1 du po-2023
# portait 16 287 MiB occupes sur 24 576, son hote etait en porte de RAM
# ORANGE, et les trois sondes ICT de l'issue #35181 lui etaient routees malgre
# tout. Le plan ne l'a pas su parce qu'il jugeait la CAPACITE (24 Go) et la
# FRAICHEUR de la reservation ("released"), jamais l'OCCUPATION reelle.
#
# Une reservation qui dit "released" prouve qu'aucune lane ne tient la carte ;
# elle ne prouve pas que la carte est libre.

def _device_distant(**kwargs):
    """Le device distant du cas mesure, avec des defauts explicites."""
    base = dict(
        device="myia-po-2023#gpu1",
        machine="myia-po-2023",
        gpu_index=1,
        state="released",
        evidence_age_h=0.5,
        occupancy_pct=1.0,
        vram_gib=24.0,
    )
    base.update(kwargs)
    return gd.DeviceState(**base)


def test_le_plan_juge_la_marge_mesuree_d_un_device_distant():
    """TEMOIN NEGATIF : 24 Go de capacite ne valent pas 24 Go de marge.

    La carte porte 16 287 MiB occupes : il reste 8,09 Go libres. Un job de
    12 Go y refusait le plan d'avant, qui ne voyait que la capacite.
    """
    device = _device_distant(vram_free_gib=8.09)
    job = gd.Job(job_id="sondes-m1-fidelite", vram_gib=12.0, ram_gib=5.0)

    assignments = gd.plan_jobs([job], [device], max_evidence_age_h=24.0)

    assert assignments[0].verdict == gd.VERDICT_NO_DEVICE
    assert any("marge libre mesuree" in reason for reason in assignments[0].reasons)


def test_le_plan_refuse_un_device_dont_la_porte_de_ram_distante_n_est_pas_verte():
    """TEMOIN NEGATIF : la porte de RAM de l'hote distant est une porte.

    C'est celle qui a refuse le lot chez po-2023 (ORANGE, 10,84 Go
    disponibles) : le plan ne l'interrogeait que sur la machine locale.
    """
    device = _device_distant(vram_free_gib=8.09, ram_level="ORANGE")
    job = gd.Job(job_id="sondes-m1-fidelite", vram_gib=8.0, ram_gib=5.0)

    assignments = gd.plan_jobs([job], [device], max_evidence_age_h=24.0)

    assert assignments[0].verdict == gd.VERDICT_NO_DEVICE
    assert any("porte de RAM de l'hote ORANGE" in reason
               for reason in assignments[0].reasons)


def test_le_plan_accepte_un_device_distant_vert_et_ample():
    """TEMOIN POSITIF : la porte ne bloque que ce qu'elle doit bloquer."""
    device = _device_distant(vram_free_gib=20.0, ram_level="VERT")
    job = gd.Job(job_id="sondes-m1-fidelite", vram_gib=8.0, ram_gib=5.0)

    assignments = gd.plan_jobs([job], [device], max_evidence_age_h=24.0)

    assert assignments[0].verdict == gd.VERDICT_ASSIGNED
    assert assignments[0].device == "myia-po-2023#gpu1"


def test_le_plan_dit_quand_la_marge_n_est_pas_mesuree():
    """TEMOIN : une marge absente se DIT, elle ne se cache pas.

    Sans cette ligne, un plan qui n'a mesure que la capacite se lit comme
    un plan qui a mesure la carte -- c'est exactement la confusion du 30/12.
    """
    device = _device_distant()
    job = gd.Job(job_id="sondes-m3-relecture", vram_gib=5.0)

    assignments = gd.plan_jobs([job], [device], max_evidence_age_h=24.0)

    assert assignments[0].verdict == gd.VERDICT_ASSIGNED
    assert any("marge libre NON mesuree" in reason for reason in assignments[0].reasons)


def test_une_observation_publiee_transporte_la_marge_et_la_porte_de_ram():
    """La lecture de l'observation : les deux champs montants sont lus."""
    payload = {
        "actor": "myia-po-2023:CoursIA",
        "entity": {"gpu_index": 1, "machine": "myia-po-2023"},
        "observed_at": "2026-12-30T20:32:09Z",
        "observation_id": "obs-x",
        "evidence": "nvidia-smi : 16 287 MiB occupes sur 24 576",
        "fields": {
            "state": "released",
            "holder": "",
            "workload": "",
            "vram_free_gib": 8.09,
            "ram_level": "orange",
        },
    }
    observation = gd.parse_observation(payload)
    assert observation is not None
    assert observation.vram_free_gib == 8.09
    assert observation.ram_level == "ORANGE"


def test_une_marge_illisible_ne_casse_pas_la_lecture_de_l_observation():
    """Une observation publiee par une machine tierce reste lisible."""
    payload = {
        "actor": "myia-po-2023:CoursIA",
        "entity": {"gpu_index": 1, "machine": "myia-po-2023"},
        "observation_id": "obs-x",
        "evidence": "e",
        "fields": {"state": "released", "vram_free_gib": "beaucoup"},
    }
    observation = gd.parse_observation(payload)
    assert observation is not None
    assert observation.vram_free_gib is None


def test_le_plan_privilegie_la_marge_et_non_la_capacite():
    """TEMOIN : deux cartes a taux egal, le plan prend celle qui a de la marge.

    La regle ecrite du plan dit « celui qui a le plus de marge VRAM » ; le
    code comparait la **capacite**. Sur le registre reel du 30/12, cela
    expediait les trois sondes vers la carte de 24 Go du po-2023 (24 Go de
    capacite, 8,09 Go libres) plutot que vers une carte de 8 Go mesuree libre.
    """
    grosse_marginale = gd.DeviceState(
        device="myia-po-2023#gpu1", machine="myia-po-2023", gpu_index=1,
        state="released", evidence_age_h=0.6, occupancy_pct=0.2,
        vram_gib=24.0, vram_free_gib=1.0,
    )
    petite_ample = gd.DeviceState(
        device="myia-po-2024#gpu0", machine="myia-po-2024", gpu_index=0,
        state="released", evidence_age_h=0.5, occupancy_pct=0.2,
        vram_gib=8.0, vram_free_gib=7.5,
    )
    job = gd.Job(job_id="sondes-m3-relecture", vram_gib=5.0, ram_gib=4.0)

    assignments = gd.plan_jobs(
        [job], [grosse_marginale, petite_ample], max_evidence_age_h=24.0,
    )

    assert assignments[0].verdict == gd.VERDICT_ASSIGNED
    assert assignments[0].device == "myia-po-2024#gpu0"


# ---------------------------------------------------------------------------
# Le SCHEMA : les champs de marge doivent etre PUBLIABLES
# ---------------------------------------------------------------------------
#
# Le plan lit `vram_free_gib` et `ram_level` sur la ligne de reservation du
# device. Sans les declarer dans le schema de la LECTURE, l'ecriture est
# refusee (`unknown_field`) : la machine qui porte la carte ne peut pas
# publier sa marge, et le plan ne peut jamais la voir -- la porte que la PR
# ajoute resterait donc un verrou sans clef.

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "coordination" / "ledger"))

import debt_ledger as dl  # noqa: E402
import debt_ledger_parsing as parsing  # noqa: E402


def _spec_gpu(nom: str):
    """La spec d'un champ de la reservation GPU, lue dans le vocabulaire du module."""
    return dl.LEDGER_FIELD_SPECS[dl.GPU_RESERVATION][nom]


def test_le_schema_declare_les_deux_champs_de_marge():
    """Le schema nomme la marge et la porte de RAM : sans cela, rien n'est publiable."""
    noms = {spec.name for spec in parsing.GPU_RESERVATION_FIELDS}
    assert "vram_free_gib" in noms
    assert "ram_level" in noms


def test_la_marge_se_publie_avec_un_nombre_et_un_verdict_de_porte():
    """Un nombre non signe et un verdict de porte : rien d'autre n'est accepte."""
    entite = {"machine": "myia-ai-01", "gpu_index": 2}
    assert parsing.normalize_field_value(
        _spec_gpu("vram_free_gib"), 24.0, entite
    ) == 24.0
    assert parsing.normalize_field_value(
        _spec_gpu("ram_level"), "VERT", entite
    ) == "VERT"
    with pytest.raises(dl.ObservationError):
        parsing.normalize_field_value(_spec_gpu("vram_free_gib"), -1.0, entite)
    with pytest.raises(dl.ObservationError):
        parsing.normalize_field_value(_spec_gpu("ram_level"), "VERT_FOX", entite)


def test_une_observation_de_marge_se_lit():
    """TEMOIN DE BOUT EN BOUT : l'observation publiee par la carte se relit."""
    observation = dl.parse_observation(
        {
            "schema": dl.OBSERVATION_SCHEMA,
            "ledger": dl.GPU_RESERVATION,
            "actor": "myia-ai-01:CoursIA-2",
            "observed_at": "2026-12-30T21:45:20Z",
            "confidence": "high",
            "evidence": "nvidia-smi -i 2 : 46 MiB sur 24 564",
            "entity": {"machine": "myia-ai-01", "gpu_index": 2},
            "fields": {
                "state": "released",
                "holder": "myia-ai-01:CoursIA-2",
                "workload": "sonde M1 (fidelite SAE sur le jumeau)",
                "started_at": "2026-12-30T21:50:00Z",
                "expected_end": "2026-12-30T22:40:00Z",
                "issue": "jsboige/CoursIA#35181",
                "vram_free_gib": 24.0,
                "ram_level": "VERT",
            },
        },
        dl.GPU_RESERVATION,
    )
    assert observation["fields"]["vram_free_gib"] == 24.0
    assert observation["fields"]["ram_level"] == "VERT"
