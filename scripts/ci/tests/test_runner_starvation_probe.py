"""Tests du cout et de l'honnetete d'un passage de la sonde de starvation.

#22215 : le passage lisait les jobs de chaque run de la fenetre (~380 appels
a 15:20Z le 2026-10-23) et `_gh_json` avalait les echecs -- un appel `jobs`
en panne ne laissait aucune trace, et le passages concluait « AUCUN job
in_progress », c'est-a-dire STARVATION, sur une lecture trouee.

Ce fichier verrouille les trois proprietes qui repondent a ce constat :
  - chaque echec d'appel est compte, nomme (endpoint, code, message), et un
    passage troue ne conclut NI `OK` NI `STARVATION` ;
  - le cout est borne : aucun appel jobs sur un run queued trop jeune pour
    porter un job affame, budget sur les runs queued, echantillon sur les
    runs in_progress -- et le non-lu est DIT ;
  - la restriction `--workflow` change bien l'endpoint de listing.
"""

from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check_runner_starvation.py"
_spec = importlib.util.spec_from_file_location("check_runner_starvation", SCRIPT)
mod = importlib.util.module_from_spec(_spec)
# `@dataclass` resout ses annotations via sys.modules[cls.__module__] : le
# module doit etre enregistre AVANT exec_module (sinon AttributeError sur
# None.__dict__).
sys.modules[_spec.name] = mod
_spec.loader.exec_module(mod)

NOW = datetime(2026, 10, 23, 15, 0, tzinfo=timezone.utc)
LABEL = "coursia-linux"


def _iso(minutes_ago: float) -> str:
    return (NOW - timedelta(minutes=minutes_ago)).isoformat().replace("+00:00", "Z")


def _run(rid: int, minutes_ago: float, name: str = "wf") -> dict:
    return {"id": rid, "name": name, "run_number": rid,
            "created_at": _iso(minutes_ago)}


def _job(jid: int, status: str, minutes_ago: float,
         label: str = LABEL, name: str = "job") -> dict:
    return {"id": jid, "name": name, "labels": [label],
            "status": status, "created_at": _iso(minutes_ago)}


class FakeApi:
    """Routeur d'API : rend les listings, les jobs et les runs directs."""

    def __init__(self, queued=(), in_progress=(), jobs=None,
                 direct=None, fail_on=(), malformed=()):
        self.queued = list(queued)
        self.in_progress = list(in_progress)
        self.jobs = jobs or {}          # run_id -> list[job]
        self.direct = direct or {}      # run_id -> status
        self.fail_on = set(fail_on)     # "queued" | "in_progress" | "jobs"
        # Statuts dont le listing revient en TABLEAU (JSON valide, non-dict) :
        # `_gh_json` ne le compte PAS comme echec -- seul listing_failed le
        # trace (temoin #22234).
        self.malformed = set(malformed)
        self.calls: list[str] = []
        self.job_reads: list[int] = []

    def __call__(self, args, token=None, stats=None):
        url = args[0]
        self.calls.append(url)
        if stats is not None:
            stats.calls += 1

        def fail(why: str):
            if stats is not None:
                stats.record(url, 1, why)
            return None

        if "/jobs?filter=latest" in url:
            rid = int(url.rsplit("/", 2)[-2])
            self.job_reads.append(rid)
            if "jobs" in self.fail_on:
                return fail("API rate limit exceeded")
            return {"jobs": self.jobs.get(rid, [])}
        if "status=queued" in url:
            if "queued" in self.fail_on:
                return fail("503 Service Unavailable")
            if "queued" in self.malformed:
                return [{"id": 1, "created_at": _iso(40)}]
            page = 1 if "page=1" in url else 2
            runs = self.queued if page == 1 else []
            return {"total_count": len(self.queued), "workflow_runs": runs}
        if "status=in_progress" in url:
            if "in_progress" in self.fail_on:
                return fail("502 Bad Gateway")
            if "in_progress" in self.malformed:
                return [{"id": 2, "created_at": _iso(5)}]
            page = 1 if "page=1" in url else 2
            runs = self.in_progress if page == 1 else []
            return {"total_count": len(self.in_progress), "workflow_runs": runs}
        if "/actions/runs/" in url:
            rid = int(url.rsplit("/", 1)[-1])
            return {"id": rid, "status": self.direct.get(rid, "queued")}
        raise AssertionError(f"endpoint inattendu : {url}")


def _patch(monkeypatch, api):
    monkeypatch.setattr(mod, "_gh_json", api)
    return api


def _fetch(api, **kwargs):
    kwargs.setdefault("window_max_minutes", 360.0)
    return mod.fetch_starvation("o/r", LABEL, 15.0, now=NOW, **kwargs)


# --- 1. Comptage et nommage des echecs -------------------------------------

def test_gh_json_compte_et_nomme_un_echec(monkeypatch):
    def fake_run(cmd, **kwargs):
        return subprocess.CompletedProcess(
            cmd, 1, stdout="", stderr="API rate limit exceeded for installation\n")

    monkeypatch.setattr(mod.time, "sleep", lambda s: None)
    monkeypatch.setattr(mod.subprocess, "run", fake_run)
    stats = mod.CallStats()
    assert mod._gh_json(["repos/o/r/actions/runs?status=queued"], stats=stats) is None
    # Message TRANSITOIRE : une reprise est tentee (#22234 reserve 4) -- les
    # deux tentatives comptent, seul le resultat final est enregistre.
    assert stats.calls == 2
    assert stats.failed == 1
    endpoint, code, message = stats.failures[0]
    assert "actions/runs" in endpoint
    assert code == 1
    assert "rate limit" in message
    assert "rate limit" in stats.examples()


def test_gh_json_compte_aussi_une_sortie_vide_ou_non_json(monkeypatch):
    def vide(cmd, **kwargs):
        return subprocess.CompletedProcess(cmd, 0, stdout="  ", stderr="")

    monkeypatch.setattr(mod.subprocess, "run", vide)
    stats = mod.CallStats()
    assert mod._gh_json(["x"], stats=stats) is None
    assert stats.failures[0][2] == "stdout vide"

    def tronque(cmd, **kwargs):
        return subprocess.CompletedProcess(cmd, 0, stdout="{pas du json", stderr="")

    monkeypatch.setattr(mod.subprocess, "run", tronque)
    stats = mod.CallStats()
    assert mod._gh_json(["x"], stats=stats) is None
    assert stats.failures[0][2] == "stdout non-JSON"


# --- 1bis. Reprise bornee sur transitoire (#22234 reserve 4) ---------------

def test_un_503_transitoire_est_rejoue_et_recupere(monkeypatch):
    """Un seul 5xx isole ne doit pas aveugler le passage : reprise UNE fois,
    la reussite n'est pas un echec (stats.failed == 0)."""
    essais = []

    def fake_run(cmd, **kwargs):
        essais.append(1)
        if len(essais) == 1:
            return subprocess.CompletedProcess(
                cmd, 1, stdout="", stderr="gh: Server Error (HTTP 503)")
        return subprocess.CompletedProcess(cmd, 0, stdout='{"ok": 1}', stderr="")

    monkeypatch.setattr(mod.time, "sleep", lambda s: None)
    monkeypatch.setattr(mod.subprocess, "run", fake_run)
    stats = mod.CallStats()
    out = mod._gh_json(["repos/o/r/actions/runs"], stats=stats)
    assert out == {"ok": 1}
    assert stats.calls == 2
    assert stats.failed == 0


def test_un_503_persistant_est_declare_apres_sa_reprise(monkeypatch):
    """Reprise epuisee : l'echec est declare (une seule entree), le passage
    reste fail-closed -- et un echec NON transitoire n'est pas rejoue."""
    monkeypatch.setattr(mod.time, "sleep", lambda s: None)

    def toujours_503(cmd, **kwargs):
        return subprocess.CompletedProcess(
            cmd, 1, stdout="", stderr="gh: Service Unavailable (HTTP 503)")

    monkeypatch.setattr(mod.subprocess, "run", toujours_503)
    stats = mod.CallStats()
    assert mod._gh_json(["x"], stats=stats) is None
    assert stats.calls == 2
    assert stats.failed == 1

    def pas_transitoire(cmd, **kwargs):
        return subprocess.CompletedProcess(
            cmd, 1, stdout="", stderr="gh: Not Found (HTTP 404)")

    monkeypatch.setattr(mod.subprocess, "run", pas_transitoire)
    stats = mod.CallStats()
    assert mod._gh_json(["x"], stats=stats) is None
    assert stats.calls == 1
    assert stats.failed == 1


def test_le_motif_d_echec_de_l_inventaire_est_rendu(monkeypatch):
    """Reserve #22234 : le stats jetable de l'inventaire etait lu par
    personne -- son motif se rend maintenant dans la raison."""
    def fake_gh(args, token=None, stats=None):
        if stats is not None:
            stats.calls += 1
            stats.record(args[0], 1, "403 Forbidden")
        return None

    _patch(monkeypatch, fake_gh)
    inv = mod.fetch_inventory("o/r", "coursia-linux", token=None)
    assert isinstance(inv, mod.InventoryUnavailable)
    assert "403 Forbidden" in inv.reason, inv.reason

    def inattendu(args, token=None, stats=None):
        return {"pas": "de runners"}

    _patch(monkeypatch, inattendu)
    inv = mod.fetch_inventory("o/r", "coursia-linux", token=None)
    assert "reponse inattendue" in inv.reason, inv.reason


def test_un_passage_troue_ne_conclut_pas_starvation(monkeypatch):
    """Le defaut fondateur : « AUCUN job in_progress » sur une lecture trouee."""
    api = _patch(monkeypatch, FakeApi(
        queued=[_run(1, 40), _run(2, 50)],
        in_progress=[],
        jobs={1: [_job(11, "queued", 39)], 2: [_job(21, "queued", 49)]},
        fail_on={"jobs"},
    ))
    st = _fetch(api)
    assert st.stats.failed > 0
    # Les deux runs ont ete lus, les duex appels ont echoue : rien d'observe.
    assert st.starved == []
    assert st.complete is False

    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    assert v.status == "ERROR"
    assert any(e.startswith("LECTURE API INCOMPLETE") for e in v.errors), v.errors
    assert not any(e.startswith("STARVATION") for e in v.errors), v.errors


def test_absence_non_prouvee_d_in_progress_est_un_warning_pas_un_rouge(
    monkeypatch,
):
    """Queued affame observe, mais la passe in_progress a echoue."""
    api = _patch(monkeypatch, FakeApi(
        queued=[_run(1, 40)], in_progress=[],
        jobs={1: [_job(11, "queued", 39)]},
        fail_on={"in_progress"},
    ))
    st = _fetch(api)
    assert len(st.starved) == 1
    assert st.listing_failed == {"in_progress"}

    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    assert any(e.startswith("LECTURE API INCOMPLETE") for e in v.errors)
    assert any("NON CONCLU" in w for w in v.warnings), v.warnings
    assert not any(e.startswith("STARVATION") for e in v.errors)


def test_un_passage_complet_conclut_starvation(monkeypatch):
    api = _patch(monkeypatch, FakeApi(
        queued=[_run(1, 40)], in_progress=[],
        jobs={1: [_job(11, "queued", 39)]},
    ))
    st = _fetch(api)
    assert st.complete is True
    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    assert v.status == "ERROR"
    assert any(e.startswith("STARVATION") for e in v.errors)


# --- 2. Bornes de cout -----------------------------------------------------

def test_les_runs_queued_trop_jeunes_ne_coutent_aucun_appel_jobs(monkeypatch):
    """Un job ne peut pas etre plus vieux que son run : sous le seuil, rien a lire."""
    api = _patch(monkeypatch, FakeApi(
        queued=[_run(i, 5) for i in range(1, 6)],
        jobs={i: [_job(100 + i, "queued", 4)] for i in range(1, 6)},
    ))
    st = _fetch(api)
    assert st.skipped_young == 5
    assert st.job_reads == 0
    assert api.job_reads == []
    assert st.starved == []


def test_le_budget_borne_les_lectures_et_les_prend_du_plus_vieux(monkeypatch):
    # run_id 1 = le plus vieux (120 min), 10 = le plus recent (30 min).
    queued = [_run(i, 130 - 10 * i) for i in range(1, 11)]
    api = _patch(monkeypatch, FakeApi(
        queued=queued,
        jobs={i: [_job(100 + i, "queued", 130 - 10 * i)] for i in range(1, 11)},
    ))
    st = _fetch(api, job_read_budget=3)
    assert st.job_reads == 3
    assert sorted(api.job_reads) == [1, 2, 3], api.job_reads
    assert len(st.budget_unread) == 7
    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    assert any(w.startswith("BUDGET DE LECTURE") for w in v.warnings), v.warnings


def test_l_echantillon_in_progress_borne_les_lectures(monkeypatch):
    """Borne d'echantillon. Depuis #28552 elle ne mord que tant que la garde
    anti-faux-positif n'est pas satisfaite : les jobs de ce temoin portent un
    AUTRE label, donc aucune preuve n'est faite et la sonde va au bout de
    l'echantillon (le cas « preuve faite » est couvert en 2ter)."""
    api = _patch(monkeypatch, FakeApi(
        in_progress=[_run(1000 + i, 1 + i) for i in range(40)],
        jobs={1000 + i: [_job(9000 + i, "in_progress", 1, label="autre-label")]
              for i in range(40)},
    ))
    st = _fetch(api, in_progress_sample=5)
    assert len(api.job_reads) == 5
    assert st.in_progress_unread == 35
    assert st.in_progress_satisfied_exit == 0
    assert len(st.in_progress) == 0


def test_le_budget_global_couvre_aussi_l_echantillon_in_progress(monkeypatch):
    """Les deux passes partagent le meme budget : pas de depassement en cumul."""
    api = _patch(monkeypatch, FakeApi(
        queued=[_run(1, 40)],
        in_progress=[_run(1000 + i, 1) for i in range(10)],
        jobs={1: [_job(11, "queued", 39)],
              1000: [_job(9000, "in_progress", 1)]},
    ))
    st = _fetch(api, job_read_budget=2, in_progress_sample=20)
    assert st.job_reads == 2
    assert len(api.job_reads) == 2


# --- 2ter. Saut des runs in_progress jeunes apres la preuve (#28552) --------
#
# La passe in_progress PROUVE qu'un slot du label sert (garde anti-faux-positif)
# ET classe les jobs queued au-dela du seuil des runs qu'elle lit (faux negatif
# #22215). Le saut est donc borne par l'AGE : une fois la preuve faite, seuls
# les runs plus jeunes que `starve_minutes` sont sautes -- un job n'est jamais
# plus vieux que son run, donc ils ne peuvent porter aucun job affame, et la
# passe 1 ne les a pas lus. Les runs plus vieux restent lus. Le saut est compte
# separement du budget (`in_progress_satisfied_exit`), et le compte de jobs en
# cours devient une borne inferieure, dite « au moins N ».

def test_la_preuve_saute_les_runs_jeunes_et_les_compte(monkeypatch):
    """Un seul run lu suffit : les 4 suivants sont jeunes, donc sautes."""
    api = _patch(monkeypatch, FakeApi(
        in_progress=[_run(1000 + i, 1 + i) for i in range(5)],
        jobs={1000 + i: [_job(9000 + i, "in_progress", 1)] for i in range(5)},
    ))
    st = _fetch(api, in_progress_sample=5,
                skip_young_in_progress_after_proof=True)
    assert api.job_reads == [1000], api.job_reads
    assert st.job_reads == 1
    assert st.in_progress_satisfied_exit == 4
    # Ces runs ne sont PAS « non lus faute de budget » : ils ne peuvent rien
    # porter d'affame, et le compte le dit separement.
    assert st.in_progress_unread == 0
    assert len(st.in_progress) == 1
    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    assert any(n.startswith("au moins 1 job(s) in_progress")
               for n in v.notes), v.notes
    assert not v.errors


def test_la_preuve_ne_saute_pas_un_run_plus_vieux_que_le_seuil(monkeypatch):
    """Temoin mixte de la review ai-01 (25/11) : le premier run prouve qu'un
    job du label tourne, le second est plus vieux que le seuil et porte un job
    du label queued depuis 40 min -- un run in_progress peut affamer. La sortie
    anticipee ne doit PAS le masquer."""
    api = _patch(monkeypatch, FakeApi(
        in_progress=[_run(1000, 5), _run(1001, 40)],
        jobs={1000: [_job(9000, "in_progress", 4)],
              1001: [_job(9001, "queued", 40)]},
    ))
    st = _fetch(api, in_progress_sample=5,
                skip_young_in_progress_after_proof=True)
    assert api.job_reads == [1000, 1001], api.job_reads
    assert len(st.starved) == 1, st.starved
    assert st.starved[0].run_id == 1001
    assert st.in_progress_satisfied_exit == 0
    # La detection est preservee : profil « drain lent », pas « file morte ».
    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    assert not v.errors
    assert any("file profonde mais saine" in n for n in v.notes), v.notes


def test_la_preuve_distingue_les_sauts_des_hors_echantillon(monkeypatch):
    """40 runs, limite 5, preuve au premier : 4 sauts par preuve (jeunes) et
    35 hors echantillon, comptes SEPAREMENT -- et l'echantillon reste dit tel
    quel sur les affames, sans promesse de completude."""
    api = _patch(monkeypatch, FakeApi(
        in_progress=[_run(1000 + i, 1 + i) for i in range(40)],
        jobs={1000 + i: [_job(9000 + i, "in_progress", 1)] for i in range(40)},
    ))
    st = _fetch(api, in_progress_sample=5,
                skip_young_in_progress_after_proof=True)
    assert api.job_reads == [1000], api.job_reads
    assert st.in_progress_satisfied_exit == 4
    assert st.in_progress_unread == 35
    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    assert any(n.startswith("4 run(s) in_progress plus jeune(s)")
               for n in v.notes), v.notes
    assert any(n.startswith("35 run(s) in_progress hors echantillon")
               for n in v.notes), v.notes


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


def test_les_runs_non_lus_interdisent_la_conclusion_absolue(monkeypatch):
    """Seconde moitie de la review ai-01 (25/11) : quand des runs restent non
    lus, le decompte d'affames ne vaut que pour l'echantillon. Le verdict ne
    doit donc pas dire « rien d'affame -- OK » dans l'absolu -- la formulation
    exacte est conservee quand tout est lu (temoin precedent), et qualifiee
    des qu'un run echappe a la lecture."""
    api = _patch(monkeypatch, FakeApi(
        in_progress=[_run(1000 + i, 1 + i) for i in range(40)],
        jobs={1000 + i: [_job(9000 + i, "in_progress", 1)] for i in range(40)},
    ))
    st = _fetch(api, in_progress_sample=5,
                skip_young_in_progress_after_proof=True)
    assert st.in_progress_unread == 35, st.in_progress_unread
    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    note = next(n for n in v.notes if "job(s) in_progress," in n)
    assert "-- OK" not in note, note
    assert "35 run(s) non lu(s)" in note, note
    # Le rouge n'est PAS demande ici : l'echantillon reste le contrat d'avant,
    # seule la conclusion cesse de se dire complete.
    assert not v.errors


def test_defaut_lecture_complete_meme_apres_la_preuve(monkeypatch):
    """Sans l'option (defaut), rien ne change pour les consommateurs existants
    -- dont `ci_overflow_controller`, qui lit `in_progress` comme une CHARGE :
    l'echantillon est lu en entier et le compte reste exact."""
    api = _patch(monkeypatch, FakeApi(
        in_progress=[_run(1000 + i, 1 + i) for i in range(5)],
        jobs={1000 + i: [_job(9000 + i, "in_progress", 1)] for i in range(5)},
    ))
    st = _fetch(api, in_progress_sample=5)
    assert api.job_reads == [1000, 1001, 1002, 1003, 1004], api.job_reads
    assert st.in_progress_satisfied_exit == 0
    assert len(st.in_progress) == 5
    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    assert any(n.startswith("5 job(s) in_progress") for n in v.notes), v.notes


def test_un_etat_connu_rend_la_meme_sortie_qu_avant(monkeypatch):
    """Temoin de semantique inchangee : quand la preuve n'arrive qu'au dernier
    run eligible, la sonde lit tout l'echantillon et rend le compte EXACT,
    identique a ce que rendait la sonde avant #28552."""
    api = _patch(monkeypatch, FakeApi(
        in_progress=[_run(1000 + i, 1 + i) for i in range(3)],
        jobs={1000: [_job(9000, "completed", 1)],
              1001: [_job(9001, "in_progress", 1, label="autre-label")],
              1002: [_job(9002, "in_progress", 1)]},
    ))
    st = _fetch(api, in_progress_sample=3,
                skip_young_in_progress_after_proof=True)
    assert sorted(api.job_reads) == [1000, 1001, 1002], api.job_reads
    assert st.in_progress_satisfied_exit == 0
    assert len(st.in_progress) == 1
    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    assert "1 job(s) in_progress, rien d'affame -- OK" in v.notes, v.notes
    assert not v.errors


def test_aucun_job_du_label_en_cours_lit_tout_l_echantillon(monkeypatch):
    """Sans preuve, pas de saut : la garde ne se satisfait pas d'un silence,
    et les runs restants restent des non-lus faute de budget/echantillon."""
    api = _patch(monkeypatch, FakeApi(
        in_progress=[_run(1000 + i, 1 + i) for i in range(4)],
        jobs={1000 + i: [_job(9000 + i, "queued", 1)] for i in range(4)},
    ))
    st = _fetch(api, in_progress_sample=2,
                skip_young_in_progress_after_proof=True)
    assert len(api.job_reads) == 2
    assert st.in_progress_satisfied_exit == 0
    assert st.in_progress_unread == 2
    assert st.in_progress == []


def test_une_lecture_jobs_en_echec_ne_satisfait_pas_la_garde(monkeypatch):
    """Un appel `jobs` en panne ne prouve rien : aucun saut anticipe, et le
    passage ne conclut pas OK sur ce silence (#22215/#22234)."""
    api = _patch(monkeypatch, FakeApi(
        in_progress=[_run(1000 + i, 1 + i) for i in range(3)],
        jobs={1000 + i: [_job(9000 + i, "in_progress", 1)] for i in range(3)},
        fail_on=("jobs",),
    ))
    st = _fetch(api, in_progress_sample=3,
                skip_young_in_progress_after_proof=True)
    assert st.in_progress_satisfied_exit == 0
    assert len(api.job_reads) == 3
    assert st.in_progress == []
    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    assert not any(n.endswith("rien d'affame -- OK") for n in v.notes), v.notes


# --- 2bis. Budget epuise / listing illisible : jamais de conclusion
#            fabriquee sur un angle mort (#22234) ---------------------------

def test_budget_epuise_par_la_file_queued_ne_fabrique_pas_un_starvation(
    monkeypatch,
):
    """Temoin du dossier #22234 : 3 affames lus (budget 3 entierement consomme
    par la passe queued), 2 runs in_progress sains JAMAIS regardes (sample=0).
    L'ancien evaluate lisait ce silence comme « AUCUN job in_progress » et
    rendait ERROR STARVATION sur une file en train de drainer."""
    api = _patch(monkeypatch, FakeApi(
        queued=[_run(i, 40 + i) for i in range(1, 4)],
        in_progress=[_run(1000 + i, 5) for i in range(2)],
        jobs={**{i: [_job(100 + i, "queued", 39 + i)] for i in range(1, 4)},
              **{1000 + i: [_job(9000 + i, "in_progress", 4)] for i in range(2)}},
    ))
    st = _fetch(api, job_read_budget=3, in_progress_sample=20)
    assert len(st.starved) == 3
    assert st.in_progress == []           # sample=0 : jamais lus...
    assert st.in_progress_unread == 2     # ...mais traces comme tels

    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    assert not any(e.startswith("STARVATION") for e in v.errors), v.errors
    assert any("NON CONCLU" in w and "hors echantillon" in w
               for w in v.warnings), v.warnings
    assert v.status == "OK"


def test_budget_epuise_sans_run_in_progress_conclut_starvation(monkeypatch):
    """Controle negatif : le NON CONCLU ne protege que l'absence NON LUE.
    Listing in_progress lu et VIDE (aucun run dans la fenetre) -> l'absence
    est etablie, le vrai positif reste un rouge."""
    api = _patch(monkeypatch, FakeApi(
        queued=[_run(i, 40 + i) for i in range(1, 4)],
        in_progress=[],
        jobs={i: [_job(100 + i, "queued", 39 + i)] for i in range(1, 4)},
    ))
    st = _fetch(api, job_read_budget=3)
    assert len(st.starved) == 3
    assert st.in_progress_unread == 0
    assert st.complete is True

    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    assert v.status == "ERROR"
    assert any(e.startswith("STARVATION") for e in v.errors), v.errors


def test_listing_rendu_en_tableau_ne_rend_pas_ok(monkeypatch):
    """Temoin #22234 : le listing queued revient en TABLEAU -- JSON valide,
    donc aucun echec d'appel compte (`stats.failed == 0`), seul
    `listing_failed` le trace. L'ancien evaluate rendait OK sur une file
    jamais lue (fail-open)."""
    api = _patch(monkeypatch, FakeApi(
        queued=[_run(1, 40)],
        in_progress=[],
        jobs={1: [_job(11, "queued", 39)]},
        malformed={"queued"},
    ))
    st = _fetch(api)
    assert st.listing_failed == {"queued"}
    assert st.stats.failed == 0
    assert st.complete is False
    assert st.starved == []

    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    assert any(e.startswith("LISTING INCOMPLET") for e in v.errors), v.errors
    assert v.status == "ERROR"


def test_listing_in_progress_illisible_ne_fabrique_pas_un_starvation(
    monkeypatch,
):
    """Meme famille, sens STARVATION : des affames lus + le listing
    in_progress illisible (tableau) -- l'absence de job en cours n'est pas
    etablie, le rouge STARVATION ne doit pas partir sur cet angle mort."""
    api = _patch(monkeypatch, FakeApi(
        queued=[_run(1, 40)],
        in_progress=[_run(1000, 5)],
        jobs={1: [_job(11, "queued", 39)],
              1000: [_job(9000, "in_progress", 4)]},
        malformed={"in_progress"},
    ))
    st = _fetch(api)
    assert len(st.starved) == 1
    assert st.in_progress == []
    assert st.listing_failed == {"in_progress"}
    assert st.stats.failed == 0

    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    assert not any(e.startswith("STARVATION") for e in v.errors), v.errors
    assert any("NON CONCLU" in w and "illisible" in w
               for w in v.warnings), v.warnings
    assert any(e.startswith("LISTING INCOMPLET") for e in v.errors), v.errors


# --- 3. Restriction a un workflow -----------------------------------------

def test_workflow_restreint_le_listing_a_son_endpoint(monkeypatch):
    api = _patch(monkeypatch, FakeApi(queued=[], in_progress=[]))
    _fetch(api, workflow="pr-gate.yml")
    assert api.calls, "aucun appel"
    assert all("/actions/workflows/pr-gate.yml/runs" in c for c in api.calls), \
        api.calls


def test_sans_workflow_le_listing_reste_depot_entier(monkeypatch):
    api = _patch(monkeypatch, FakeApi(queued=[], in_progress=[]))
    _fetch(api)
    assert all("/actions/runs?status=" in c for c in api.calls), api.calls


# --- 4. Regression : la semantique « observation recente gagne » ----------

def test_un_run_devenu_terminal_purge_ses_entrees(monkeypatch):
    api = _patch(monkeypatch, FakeApi(
        queued=[_run(1, 40)], in_progress=[],
        jobs={1: [_job(11, "queued", 39)]},
        direct={1: "completed"},
    ))
    st = _fetch(api)
    assert st.starved == []


def test_le_payload_json_expose_les_compteurs(monkeypatch, capsys):
    api = _patch(monkeypatch, FakeApi(queued=[_run(1, 5)]))
    st = _fetch(api)
    v = mod.evaluate(mod.RunnerInventory(online=["a", "b"]), st, 2)
    assert "appels gh" in " ".join(v.notes)
    assert st.stats.calls > 0
    assert st.skipped_young == 1


# --- 5. Label inconnu != extinction (#22215, mesure du 2026-10-23) ---------

def test_un_label_absent_de_tout_runner_est_un_warning_pas_une_extinction(
    monkeypatch,
):
    """`coursia-lean` a rougi « superviseur(s) mort(s) ? » pendant 24 h.

    Mesure du 2026-10-23 : 40 runners online, aucun ne porte `coursia-lean`,
    et plus aucun workflow de main ne route vers ce label. Le pool a ete
    migre, la sonde est restee -- le rouge permanent que la garde anti-FP
    du predicat STARVATION interdit ailleurs.
    """
    api = _patch(monkeypatch, FakeApi(queued=[], in_progress=[]))
    st = _fetch(api)
    v = mod.evaluate(mod.RunnerInventory(), st, 1, label="coursia-lean")
    assert v.errors == [], v.errors
    assert any(w.startswith("LABEL INCONNU") for w in v.warnings), v.warnings
    assert v.status == "OK"


def test_un_label_dont_les_runners_sont_tous_offline_reste_une_extinction():
    v = mod.evaluate(mod.RunnerInventory(offline=["host-1", "host-2"]),
                     mod.Starvation(), 1, label="coursia-linux")
    assert any(e.startswith("EXTINCTION") for e in v.errors), v.errors
    assert not any(w.startswith("LABEL INCONNU") for w in v.warnings)
    assert v.status == "ERROR"


# --- 6. Predicat EXTINCTION/STARVATION sur les etats mesures -----------------
#
# Ces cinq cas viennent de PR #22200 (#22183), qui les portait dans son propre
# exemplaire de ce fichier. Deux PR ouvertes de la meme lane sur le meme
# nouveau fichier se seraient affrontees au merge : le fichier appartient a la
# PR qui modifie l'organe, et #22200 en garde la sonde (le workflow).

_WAITER = "coursia-waiter"
_HOST = "myia-ai-01-wsl"


def _online(n: int) -> list[str]:
    return [f"{_HOST}-{i}" for i in range(1, n + 1)]


def _pr_gate_job(run_id: int, age_min: float, status: str = "queued") -> mod.JobRow:
    return mod.JobRow(
        workflow="PR gate",
        run_number=run_id,
        run_id=run_id,
        job_name="gate",
        status=status,
        age_min=age_min,
    )


def test_cas_2026_10_23_extinction_et_starvation():
    """0 online + 126 jobs PR gate queued > 2 h + 0 in_progress -> 2 erreurs."""
    inv = mod.RunnerInventory(online=[], offline=_online(16))
    st = mod.Starvation(
        starved=[_pr_gate_job(90000 + i, 130.0 + (i % 400)) for i in range(126)],
        in_progress=[],
    )
    v = mod.evaluate(inv, st, warn_floor=2, label=_WAITER)
    assert v.status == "ERROR"
    assert any("EXTINCTION" in e for e in v.errors)
    starv = [e for e in v.errors if "STARVATION" in e]
    assert starv, "STARVATION doit tirer : file qui ne draine pas"
    assert "126" in starv[0] and "PR gate" in starv[0]


def test_pool_vivant_file_profonde_ok():
    """16 slots online, queue > seuil MAIS des jobs in_progress -> OK."""
    inv = mod.RunnerInventory(online=_online(16), offline=[])
    st = mod.Starvation(
        starved=[_pr_gate_job(90000 + i, 200.0) for i in range(126)],
        in_progress=[_pr_gate_job(90126, 10.0, status="in_progress")],
    )
    v = mod.evaluate(inv, st, warn_floor=2, label=_WAITER)
    assert v.status == "OK"
    assert not v.errors, f"une file qui draine ne rougit pas : {v.errors}"


def test_pool_vivant_queue_vide_ok():
    inv = mod.RunnerInventory(online=_online(16), offline=[])
    v = mod.evaluate(inv, mod.Starvation(), warn_floor=2, label=_WAITER)
    assert v.status == "OK"
    assert not v.errors


def test_perte_partielle_warning_pas_erreur():
    """15 des 16 slots online avec un floor au-dessus -> warning, pas d'erreur.

    (Le floor est une borne : 15 online passe sans avertissement au floor 2 --
    c'est le cas nominal du pool de 16 avec un slot en redemarrage.)
    """
    inv = mod.RunnerInventory(online=_online(15), offline=[f"{_HOST}-16"])
    v = mod.evaluate(inv, mod.Starvation(), warn_floor=16, label=_WAITER)
    assert v.status == "OK"
    assert any("perte partielle" in w for w in v.warnings)


def test_sans_pat_pas_extinction_mais_starvation_gardee():
    """Inventaire non lisible : pas d'EXTINCTION (on ne sait pas), mais le
    symptome STARVATION tire quand meme -- degradation propre du docstring."""
    inv = mod.InventoryUnavailable(reason="RUNNERS_READ_PAT absent (test)")
    st = mod.Starvation(starved=[_pr_gate_job(90000, 300.0)], in_progress=[])
    v = mod.evaluate(inv, st, warn_floor=2, label=_WAITER)
    assert v.status == "ERROR"
    assert not any("EXTINCTION" in e for e in v.errors)
    assert any("STARVATION" in e for e in v.errors)
