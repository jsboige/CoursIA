"""Tests de la preuve de service venue de l'INVENTAIRE (#28813).

`fetch_inventory` lit deja `actions/runners` : son champ `busy` dit qu'un
runner du label execute un job. Cette preuve est payee d'avance, et la
passe 2 de la sonde n'a alors plus besoin de lire les runs in_progress
jeunes -- c'est le cout que #28813 mesure.

Module separe le 2026-11-30 : le fichier voisin
`test_runner_starvation_probe.py` franchissait le plafond de 800 lignes
des scripts neufs (829). Le faux API et les aideaux sont repris du voisin
par import, sans copie : la sonde y est chargee une seule fois, sous un
seul nom de module.
"""

from __future__ import annotations

import sys
from pathlib import Path

# Import du voisin (forme des `scripts/tests/test_debt_ledger_tolerance.py`
# et consorts) : le dossier du fichier de test passe sur `sys.path` avant
# l'import, pytest tournant ici en mode `importlib`.
sys.path.insert(0, str(Path(__file__).resolve().parent))

from test_runner_starvation_probe import (  # noqa: E402
    FakeApi,
    _fetch,
    _job,
    _patch,
    _run,
    mod,
)


# --- 3 bis. La preuve peut venir de l'INVENTAIRE (#28813) -------------------

def test_le_service_prouve_par_l_inventaire_ne_coute_aucune_lecture_jobs(
        monkeypatch):
    """L'inventaire est deja paye : un runner du label `busy` prouve qu'un job
    du label tourne. La passe 2 ne doit alors lire AUCUN run jeune -- c'est le
    cout que #28813 mesure (15 lectures sur un passage reel du 30/11)."""
    api = _patch(monkeypatch, FakeApi(
        in_progress=[_run(1000 + i, 1 + i) for i in range(5)],
        jobs={1000 + i: [_job(9000 + i, "in_progress", 1)] for i in range(5)},
    ))
    st = _fetch(api, in_progress_sample=5,
                skip_young_in_progress_after_proof=True, service_proven=True)
    assert api.job_reads == [], api.job_reads
    assert st.job_reads == 0
    # Preuve venue d'ailleurs : compteur distinct de `satisfied_exit`, et
    # jamais confondu avec le non-lu faute de budget.
    assert st.in_progress_skipped_proven == 5
    assert st.in_progress_satisfied_exit == 0
    assert st.in_progress_unread == 0
    assert len(st.in_progress) == 0, st.in_progress
    v = mod.evaluate(mod.RunnerInventory(online=["a"], busy=["a"]), st, 2)
    assert not v.errors
    # L'occupation est publiee telle quelle : pas de « 0 job in_progress ».
    assert any("1 slot(s) du label occupes (inventaire)" in n for n in v.notes), v.notes


def test_le_service_prouve_ne_saute_pas_un_run_plus_vieux_que_le_seuil(
        monkeypatch):
    """La borne d'AGE survit a la preuve externe : un run in_progress plus
    vieux que le seuil peut porter un job du label reste queued (faux negatif
    #22215), il reste lu meme quand l'inventaire prouve le service."""
    api = _patch(monkeypatch, FakeApi(
        in_progress=[_run(1000, 5), _run(1001, 40)],
        jobs={1000: [_job(9000, "in_progress", 4)],
              1001: [_job(9001, "queued", 40)]},
    ))
    st = _fetch(api, in_progress_sample=5,
                skip_young_in_progress_after_proof=True, service_proven=True)
    assert api.job_reads == [1001], api.job_reads
    assert len(st.starved) == 1, st.starved
    assert st.starved[0].run_id == 1001
    assert st.in_progress_skipped_proven == 1
    v = mod.evaluate(mod.RunnerInventory(online=["a"], busy=["a"]), st, 2)
    assert not v.errors
    assert any("file profonde mais saine" in n for n in v.notes), v.notes


def test_un_starvation_n_est_pas_prononce_quand_l_inventaire_prouve_le_service(
        monkeypatch):
    """Garde anti-faux-positif : un job affame dans la file ne fait pas un
    STARVATION rouge si un slot du label est en train de servir. La preuve
    vient ici de l'inventaire, sans la moindre lecture de jobs."""
    api = _patch(monkeypatch, FakeApi(
        queued=[_run(2000, 40)],
        jobs={2000: [_job(9100, "queued", 40)]},
    ))
    st = _fetch(api, in_progress_sample=5,
                skip_young_in_progress_after_proof=True, service_proven=True)
    assert len(st.starved) == 1
    assert st.in_progress == []
    v = mod.evaluate(mod.RunnerInventory(online=["a"], busy=["a"]), st, 2)
    assert not v.errors, v.errors
    assert any("file profonde mais saine" in n for n in v.notes), v.notes


def test_inventaire_muet_laisse_le_comportement_d_avant(monkeypatch):
    """Fail-CLOSED : sans droit admin (`busy` absent), il n'y a pas de preuve
    -- la passe 2 lit donc ses runs jeunes comme avant, et le passage coute
    ce qu'il coutait."""
    api = _patch(monkeypatch, FakeApi(
        in_progress=[_run(1000, 5)],
        jobs={1000: [_job(9000, "in_progress", 4)]},
    ))
    st = _fetch(api, in_progress_sample=5,
                skip_young_in_progress_after_proof=True,
                service_proven=bool(mod._busy_slots(
                    mod.InventoryUnavailable(reason="sans PAT"))))
    assert api.job_reads == [1000], api.job_reads
    assert st.in_progress_skipped_proven == 0
    assert len(st.in_progress) == 1
