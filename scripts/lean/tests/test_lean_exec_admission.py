"""Admission machine-wide de `lean_exec` — la decision est une fonction pure,
et chaque palier de refus a son temoin (tranche T7 de #26364).

Avant cette tranche, les six paliers vivaient inline dans
`run_command._attempt`, melanges aux effets (verrou, lease d'arbre, spawn,
enregistrement). La decision est desormais `evaluer_admission`, qui prend des
mesures deja faites et rend un verdict nomme.

Deux invariants sont epingles ici :

- **les textes de refus ne bougent pas** : ce sont eux que lisent les runs
  refuses et leurs journaux, donc ils sont compares au caractere pres ;
- **l'ordre des paliers est une regle** : population et telemetrie priment sur
  budget, budget sur cap, cap sur memoire — une machine qui violerait
  plusieurs conditions doit nommer la meme cause qu'avant.

Les tests sont sans Windows, sans Lake et sans toolchain : `compute_granted`
est simule quand le palier vise est posterieur, et exerce reellement quand
c'est lui qui decide (porte disque, budget nominal).
"""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parent))

import lean_exec as le  # noqa: E402

_BUDGETS = {
    "requested": 2,
    "cpu": 6,
    "ram": 12,
    "commit": 9,
    "commit_binding": True,
    "population": 0,
    "reserve_cores": 2,
    "mem_per_job_mb": 2048,
    "commit_per_job_mb": 3072,
    "disk_free_gb": 1.5,
    "min_free_gb": 2.0,
    "binding": "disk",
}


def _resources(avail_mb=64000, cores=16, commit_mb=64000, free_gb=100.0):
    return {
        "cpu": {"ok": True, "logical_cores": cores},
        "ram": {"ok": True, "avail_mb": avail_mb},
        "commit": {"ok": True, "avail_mb": commit_mb, "binding": True},
        "disk": {"ok": True, "free_gb": free_gb},
    }


def _admission(**over):
    """Appel par defaut : tout est confortable, seul `over` decide."""
    kwargs = dict(
        native_pop=0,
        population_source="probe",
        resources=_resources(),
        registered=0,
        jobs=4,
        budget=2,
        cap=8,
        mem_per_job_mb=2048,
    )
    kwargs.update(over)
    return le.evaluer_admission(**kwargs)


def _grants(granted, budgets=None):
    return lambda *_a, **_k: (granted, dict(budgets or _BUDGETS))


# -- palier 1 : population inconnue -----------------------------------------

def test_population_inconnue_refuse_sans_rien_mesurer():
    verdict = _admission(
        native_pop=-1, population_source="access-denied", resources={})
    assert verdict.kind == "telemetry"
    assert verdict.reason == "population unmeasurable (access-denied)"
    # Fail-closed : aucune place n'est accordee, aucune mesure n'est publiee.
    assert verdict.granted == 0
    assert verdict.budgets is None


# -- palier 2 : telemetrie absente ------------------------------------------

def test_telemetrie_absente_nomme_les_sources_et_prime_sur_le_budget(
        monkeypatch):
    # CONTROLE D'ORDRE : le budget vaut 0 (insuffisant) et la telemetrie
    # manque ; c'est la telemetrie qui se nomme, comme avant la tranche.
    monkeypatch.setattr(le, "compute_granted", _grants(0))
    resources = _resources()
    resources["ram"] = {"ok": False}
    resources["commit"] = {"ok": False}
    verdict = _admission(resources=resources)
    assert verdict.kind == "telemetry"
    assert verdict.reason == (
        "telemetry unavailable: commit, ram (fail-closed, spec #15666 §2)")
    assert verdict.population == 0


# -- palier 3 : budget insuffisant ------------------------------------------

def test_budget_nul_rend_le_texte_du_refus_au_caractere_pres(monkeypatch):
    monkeypatch.setattr(le, "compute_granted", _grants(0))
    verdict = _admission()
    assert verdict.kind == "insufficient"
    assert verdict.reason == (
        "insufficient budget (binding=disk): "
        "cpu=6 ram=12 commit=9 disk_free=1.5GB")
    assert verdict.granted == 0
    assert verdict.budgets == _BUDGETS


def _fixed_config(**over):
    """`config()` deterministe : les tests ne dependent pas de la machine."""
    cfg = {
        "jobs": 4,
        "mem_per_job_mb": 2048,
        "commit_per_job_mb": 2048,
        "reserve_cores": 2,
        "min_free_gb": 2.0,
    }
    cfg.update(over)
    return lambda: cfg


def test_disque_sous_le_seuil_refuse_par_le_vrai_compute_granted(monkeypatch):
    # Integre le vrai `compute_granted` : la porte disque rend 0 et nomme
    # `disk`, ce que le texte de refus doit refleter.
    monkeypatch.setattr(le, "config", _fixed_config(min_free_gb=50.0))
    verdict = _admission(resources=_resources(free_gb=1.0))
    assert verdict.kind == "insufficient"
    assert "insufficient budget (binding=disk)" in verdict.reason
    assert "disk_free=1.0GB" in verdict.reason


# -- palier 4 : cap machine-wide --------------------------------------------

def test_cap_sur_la_population_native(monkeypatch):
    monkeypatch.setattr(le, "compute_granted", _grants(4))
    verdict = _admission(native_pop=5, budget=2, cap=6)
    assert verdict.kind == "cap"
    assert verdict.reason == (
        "machine-wide cap 6: native population 5 + requested budget 2 > cap")
    # La parallelisme annoncee reste bornee par les places reservees, meme
    # sur un refus : 4 accordees, budget 2 -> 2 (#26480).
    assert verdict.granted == 2
    assert verdict.population == 5


def test_cap_sur_les_budgets_enregistres(monkeypatch):
    monkeypatch.setattr(le, "compute_granted", _grants(4))
    verdict = _admission(native_pop=0, registered=5, budget=2, cap=6)
    assert verdict.kind == "cap"
    assert verdict.reason == (
        "machine-wide cap 6: live registered budgets 5 + requested budget "
        "2 > cap")


def test_le_cap_prime_sur_la_borne_memoire(monkeypatch):
    # CONTROLE D'ORDRE : cap et memoire violes ensemble -> `cap`, comme avant.
    monkeypatch.setattr(le, "compute_granted", _grants(4))
    verdict = _admission(
        native_pop=5, budget=2, cap=6, resources=_resources(avail_mb=2048))
    assert verdict.kind == "cap"


# -- palier 5 : borne memoire ----------------------------------------------

def test_borne_memoire_structurelle_quand_le_budget_depasse_a_lui_seul(
        monkeypatch):
    # 2048 Mo libres / 2048 Mo par compilation = 1 place ; le run en demande
    # 4 a lui seul : attendre ne changerait rien, donc non retentable.
    monkeypatch.setattr(le, "compute_granted", _grants(4))
    verdict = _admission(
        budget=4, cap=99, resources=_resources(avail_mb=2048))
    assert verdict.kind == "memory"
    assert verdict.reason == (
        "memory bound: native population 0 + requested budget 4 -> "
        "concurrence effective 4 compilations > borne memoire 1 "
        "(2048 Mo disponibles / 2048 Mo par compilation)")
    assert verdict.memory_transient is False


def test_borne_memoire_transitoire_quand_la_contention_peut_se_liberer(
        monkeypatch):
    # 4096 Mo libres = 2 places ; le run demande 2 (il tient seul) et la
    # population native en occupe 1 : 3 > 2 -> retentable.
    monkeypatch.setattr(le, "compute_granted", _grants(2))
    verdict = _admission(
        native_pop=1, budget=2, cap=99, resources=_resources(avail_mb=4096))
    assert verdict.kind == "memory"
    assert verdict.reason.startswith("memory bound: native population 1 + ")
    assert verdict.memory_transient is True


def test_borne_memoire_s_applique_aussi_aux_budgets_enregistres(monkeypatch):
    monkeypatch.setattr(le, "compute_granted", _grants(1))
    verdict = _admission(
        native_pop=0, registered=2, budget=1, cap=99,
        resources=_resources(avail_mb=4096))
    assert verdict.kind == "memory"
    assert verdict.reason.startswith(
        "memory bound: live registered budgets 2 + ")


# -- palier 6 : admission accordee -----------------------------------------

def test_admission_accordee_rend_la_parallelisme_effective(monkeypatch):
    # `compute_granted` accorde 6, le budget reserve 3 places : la
    # parallelisme annoncee est la plus petite des deux (#26480).
    monkeypatch.setattr(le, "compute_granted", _grants(6))
    verdict = _admission(budget=3)
    assert verdict.kind == "ok"
    assert verdict.reason is None
    assert verdict.granted == 3
    assert verdict.budgets == _BUDGETS
    assert verdict.memory_transient is False


def test_admission_nominale_par_le_vrai_compute_granted(monkeypatch):
    # 16 coeurs dont 2 reserves et 64 Go disponibles pour des compilations de
    # 2048 Mo : quatre places tiennent ; le budget en reserve 3.
    monkeypatch.setattr(le, "config", _fixed_config())
    verdict = _admission(native_pop=0, budget=3)
    assert verdict.kind == "ok"
    assert verdict.granted == 3
    assert verdict.budgets["binding"] is None


@pytest.mark.parametrize("kind", ["telemetry", "insufficient", "cap", "memory"])
def test_un_verdict_de_refus_porte_toujours_sa_raison(kind, monkeypatch):
    # Le contrat que `_attempt` consomme : un refus a un texte, jamais None.
    monkeypatch.setattr(le, "compute_granted", _grants(0 if kind == "insufficient" else 4))
    cases = {
        "telemetry": dict(native_pop=-1),
        "insufficient": dict(),
        "cap": dict(native_pop=5, budget=2, cap=6),
        "memory": dict(budget=4, cap=99, resources=_resources(avail_mb=2048)),
    }
    verdict = _admission(**cases[kind])
    assert verdict.kind == kind
    assert isinstance(verdict.reason, str) and verdict.reason
