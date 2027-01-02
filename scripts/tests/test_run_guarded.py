"""Tests du lanceur plafonne ``scripts/ci/run_guarded.py`` (issue #21661).

Ce que ces tests doivent prouver, mecanisme par mecanisme :

* le **plafond dur de memoire** du Job Object arrete bien l'entrainement quand
  l'allocation depasse le plafond, et l'arret vient du **noyau** (MemoryError
  chez l'enfant) -- pas d'une heurique du lanceur ;
* le **controle negatif** : sans Job Object (``--no-job``), la meme allocation
  passe. Sans ce contre-tour, le test positif ne prouve rien (il pourrait
  passer pour une raison étrangère au plafond) ;
* la **garde de charge de commit** refuse un demarrage au-dessus du seuil, et
  refuse **aussi** quand la mesure est illisible (fail-CLOSED) ;
* la **projection d'engagement** (#23531, #23546) refuse le demarrage quand la
  charge de commit, une fois l'engagement du job ajoute, depasse le plafond
  de l'hote -- et refuse quand l'engagement n'est pas borne, sauf opt-in
  explicite ; la lecture de la charge est **unique** ;
* le **verrou N=1** refuse un second lancement concurrent ;
* le **fichier de PID** est ecrit ;
* la **garde GPU** (#22456) : sans ``--gpu-entity`` AUCUN appel au ledger ;
  avec ``--gpu-entity`` vers un device tenu (HOLD) le lancement est refuse ;
  reservation impossible a ecrire = lancement refuse ; source du gate
  indisponible = lancement refuse ; et la sequence codee held -> travail ->
  released, y compris le signal d'un released manquant (rc 7).

Ces tests ne s'executent que sur Windows : le Job Object est une API
Windows. Hors Windows, ils sont ignores (le lanceur y mesure et tue, mais ne
plafonne pas l'allocation).

Les tests GPU sont HERMETIQUES : l'appel a l'organe ``debt_ledger.py`` est
remplace par un faux injecte par monkeypatch (aucun sous-processus de
l'organe, aucun reseau, aucun depot du parc touche, aucun git invoque).
Exception assumee, en fin de fichier : le temoin du finding 1 de la revue de
la PR #22755 lance l'organe REEL sur un bac a sable git local (bare + clone
sous ``tmp_path``) -- toujours sans reseau ni depot du parc, parce qu'un faux
organe qui repond HOLD ne peut pas voir un gate qui rend OK_TO_RUN a tort.
"""
import importlib.util
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
GUARDED = REPO_ROOT / "scripts" / "ci" / "run_guarded.py"
LAUNCHER = (REPO_ROOT / "MyIA.AI.Notebooks" / "QuantConnect" / "ML-Training-Pipeline"
            / "scripts" / "launchers" / "launch_capped.ps1")

pytestmark = pytest.mark.skipif(os.name != "nt", reason="Job Object : API Windows")

# Enfant qui alloue plus que le plafond. Il alloue par blocs pour que
# l'echec d'allocation soit net (MemoryError) et non un crash du process.
ALLOC_CHILD = (
    "import sys\n"
    "blocks = []\n"
    "try:\n"
    "    for _ in range(64):\n"
    "        blocks.append(bytearray(16 * 1024 * 1024))\n"
    "except MemoryError:\n"
    "    print('MEMORYERROR', flush=True)\n"
    "    sys.exit(1)\n"
    "print('ALLOC_OK', flush=True)\n"
)

TRIVIAL_CHILD = "print('TRIVIAL_OK', flush=True)\n"


def _load_guarded():
    spec = importlib.util.spec_from_file_location("run_guarded_mod", GUARDED)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.fixture(scope="module")
def guarded():
    return _load_guarded()


def _run(guarded, argv, tmp_path, extra=()):
    """Lance le lanceur et rend ``(rc, stdout_console, journal)``."""
    log = tmp_path / "run.log"
    cmd = [sys.executable, str(GUARDED), "--log", str(log), *extra, "--", *argv]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=300,
                          encoding="utf-8", errors="replace")
    journal = log.read_text(encoding="utf-8") if log.exists() else ""
    return proc.returncode, proc.stdout, journal


def test_plafond_job_arrete_l_allocation(guarded, tmp_path):
    """Le plafond du Job Object fait ECHOUE l'allocation chez l'enfant.

    Le plafond RSS du lanceur (``--limit-gib``) est volontairement laisse
    haut : l'arret observe doit venir du noyau (rc de l'enfant), pas de la
    garde de RSS (rc 3).
    """
    rc, out, journal = _run(
        guarded,
        [sys.executable, "-c", ALLOC_CHILD],
        tmp_path,
        extra=["--limit-gib", "8", "--reserve-gib", "1",
               "--job-memory-limit-gib", "0.25"],
    )
    # La sortie de l'enfant est redirigee vers le journal (--log), pas vers la
    # console du lanceur : c'est la que se lit la preuve de l'echec.
    assert "MEMORYERROR" in journal, f"l'enfant aurait du echouer d'allocation :\n{out}\n{journal}"
    assert rc == 1, f"rc {rc} attendu (MemoryError de l'enfant), journal :\n{journal}"
    assert "plafond job" in journal, journal


def test_controle_negatif_sans_job_object_l_allocation_passe(guarded, tmp_path):
    """CONTROLE NEGATIF : sans Job Object, la meme allocation reussit.

    C'est ce test qui prouve que l'arret du test precedent vient bien du
    plafond et pas d'une coincidence de l'environnement.
    """
    rc, out, journal = _run(
        guarded,
        [sys.executable, "-c", ALLOC_CHILD],
        tmp_path,
        extra=["--limit-gib", "8", "--reserve-gib", "1", "--no-job"],
    )
    assert "ALLOC_OK" in journal, f"l'allocation aurait du reussir sans plafond :\n{out}\n{journal}"
    assert rc == 0, f"rc {rc} attendu (0) sans plafond, journal :\n{journal}"


def test_plancher_commit_refuse_et_tue_si_marge_insuffisante(
        guarded, tmp_path, monkeypatch):
    """La marge sous le plancher arrete le job en cours via l'organe ICT-25."""
    from types import SimpleNamespace

    appels = []

    def status():
        appels.append(1)
        return SimpleNamespace(avail_bytes=2 * 2**30, avail_gb=2.0)

    monkeypatch.setattr(guarded, "_commit_status", status)
    monkeypatch.setattr(guarded.time, "sleep", lambda _delay: None)
    monkeypatch.setattr(guarded, "_kill_tree", lambda _pid: None)
    monkeypatch.setattr(guarded.subprocess.Popen, "poll", lambda _self: None)
    monkeypatch.setattr(guarded.subprocess.Popen, "wait", lambda _self, **_kw: None)
    monkeypatch.setattr(guarded, "_rss_bytes", lambda _pid: 0)
    monkeypatch.setattr(guarded, "_available_bytes", lambda: 8 * 2**30)
    log = tmp_path / "commit-floor.log"
    rc = guarded.main([
        "--limit-gib", "8", "--reserve-gib", "1",
        "--min-commit-headroom-gib", "4", "--poll", "0.01",
        "--log", str(log), "--", sys.executable, "-c", "pass",
    ])
    journal = log.read_text(encoding="utf-8")
    assert rc == 4, journal
    assert appels, "l'organe commit_status doit etre consulte"
    assert "plancher de marge de commit franchi" in journal


def test_plancher_commit_par_defaut_inactif(guarded, tmp_path, monkeypatch):
    """Sans option, la voie commit_status n'est jamais appelee."""
    monkeypatch.setattr(
        guarded, "_commit_status",
        lambda: pytest.fail("commit_status appele sans option active"))
    log = tmp_path / "commit-floor-disabled.log"
    rc = guarded.main([
        "--limit-gib", "8", "--reserve-gib", "1", "--log", str(log),
        "--", sys.executable, "-c", TRIVIAL_CHILD,
    ])
    assert rc == 0, log.read_text(encoding="utf-8")


def test_garde_de_charge_de_commit_refuse_au_dessus_du_seuil(guarded, tmp_path):
    """Un seuil de 1 % est franchi par toute machine vivante : refus garanti."""
    rc, out, journal = _run(
        guarded,
        [sys.executable, "-c", TRIVIAL_CHILD],
        tmp_path,
        extra=["--limit-gib", "8", "--reserve-gib", "1", "--max-commit-charge-pct", "1"],
    )
    assert rc == 5, f"rc {rc} attendu (5 = refus), journal :\n{journal}"
    assert "charge de commit" in journal, journal
    assert "TRIVIAL_OK" not in journal, "rien ne doit avoir ete lance"


def test_garde_de_charge_de_commit_illisible_refuse(guarded, tmp_path, monkeypatch):
    """Fail-CLOSED : une mesure ILLISIBLE refuse aussi le demarrage."""
    monkeypatch.setattr(guarded, "_commit_charge", lambda: None)
    log = tmp_path / "illisible.log"
    rc = guarded.main([
        "--limit-gib", "8", "--reserve-gib", "1",
        "--max-commit-charge-pct", "50",
        "--log", str(log),
        "--", sys.executable, "-c", TRIVIAL_CHILD,
    ])
    assert rc == 5, f"rc {rc} attendu (5 = refus fail-CLOSED)"
    journal = log.read_text(encoding="utf-8")
    assert "ILLISIBLE" in journal, journal


# --- Projection de l'engagement (#23531, #23546) ----------------------------
#
# Le seuil de charge de l'hote compare un etat AVANT engagement a une valeur
# qui ne dit rien de ce que le job va engager ensuite. Ces tests prouvent que
# l'admission tient compte de l'engagement : une PR qui touche 356 GiB sur un
# plafond de 400 GiB passe le seuil de 90 %, mais son job de 48 GiB porterait
# l'hote a 101 % -- donc refus.
#
# La projection est bornee par le MEME seuil de sante que l'etat d'avant
# (``--max-commit-charge-pct``), pas par 100 % du plafond de commit : 100 %,
# c'est la famine de commit meme, et le vLLM de flotte (GPU 0/1) n'a alors
# aucune marge. Le cas limite est donc celui ou l'etat AVANT passe et l'etat
# APRES franchit le seuil : 80 % de charge + 48 GiB sur un plafond de
# 399,8 GiB donnent 92 % de projection -> refus.
#
# La lecture est simulee (monkeypatch de `_commit_charge`) : aucun sous-processus
# PowerShell, aucune mesure reelle de la machine dans les assertions.


def _lecture(pct, committed_gib, limit_gib):
    """Fabrique une lecture de charge de commit : (pct, engage, plafond)."""
    return (pct, int(committed_gib * (2 ** 30)), int(limit_gib * (2 ** 30)))


def test_projection_au_dela_du_plafond_refuse_le_lancement(guarded, tmp_path,
                                                            monkeypatch):
    """L'hote passe le seuil, mais pas avec l'engagement du job.

    La projection est bornee par le meme seuil de sante que l'etat d'avant
    (90 %), pas par 100 % du plafond de commit : ici 404 > 400 %, donc refus
    au double titre.
    """
    monkeypatch.setattr(
        guarded, "_commit_charge",
        lambda: _lecture(89, 356.0, 400.0))   # 356 + 48 = 404 > 400
    log = tmp_path / "projection.log"
    rc = guarded.main([
        "--limit-gib", "8", "--reserve-gib", "1",
        "--max-commit-charge-pct", "90",
        "--job-memory-limit-gib", "48",
        "--log", str(log),
        "--", sys.executable, "-c", TRIVIAL_CHILD,
    ])
    journal = log.read_text(encoding="utf-8")
    assert rc == 5, f"rc {rc} attendu (5 = refus), journal :\n{journal}"
    assert "projection" in journal.lower(), journal
    assert "TRIVIAL_OK" not in journal, "rien ne doit avoir ete lance"
    # Le refus doit nommer les quantites qui le produisent.
    assert "48.0" in journal or "48 GiB" in journal, journal
    assert "400.0" in journal or "400 GiB" in journal, journal


def test_projection_sous_le_plafond_laisse_passer(guarded, tmp_path, monkeypatch):
    """Temoin : a 78 % de charge, un job de 48 GiB laisse 89,5 % de projection.

    C'est le cas limite favorable : sur un plafond de 400 GiB, la projection
    franchit le seuil de sante (90 %) a partir de 80 % de charge courante.
    """
    monkeypatch.setattr(
        guarded, "_commit_charge",
        lambda: _lecture(78, 310.0, 400.0))   # 310 + 48 = 358 -> 89,5 %
    log = tmp_path / "projection_ok.log"
    rc = guarded.main([
        "--limit-gib", "8", "--reserve-gib", "1",
        "--max-commit-charge-pct", "90",
        "--job-memory-limit-gib", "48",
        "--log", str(log),
        "--", sys.executable, "-c", TRIVIAL_CHILD,
    ])
    journal = log.read_text(encoding="utf-8")
    assert rc == 0, f"rc {rc} attendu (0 = admis), journal :\n{journal}"
    assert "TRIVIAL_OK" in journal, journal
    assert "projection" in journal.lower(), journal


def test_projection_au_dela_du_seuil_de_sante_refuse_le_lancement(
        guarded, tmp_path, monkeypatch):
    """Point limite : 80 % de charge + 48 GiB sur 399,8 GiB -> 92 % -> refus.

    C'est le cas que la revue nomme : l'etat AVANT engagement (80 %) passe le
    seuil de 90 %, l'etat APRES engagement (92 %) le franchit. Borne par 100 %
    du plafond de commit, ce cas etait ADMIS -- et 100 % du plafond, c'est la
    famine de commit qui affamerait le vLLM de flotte (GPU 0/1) autant que le
    job. Mesure sur le plafond reel de `myia-ai-01` (399,8 GiB).
    """
    monkeypatch.setattr(
        guarded, "_commit_charge",
        lambda: _lecture(80, 319.84, 399.8))   # 319,84 + 48 = 367,84 -> 92,0 %
    log = tmp_path / "projection_limite.log"
    rc = guarded.main([
        "--limit-gib", "8", "--reserve-gib", "1",
        "--max-commit-charge-pct", "90",
        "--job-memory-limit-gib", "48",
        "--log", str(log),
        "--", sys.executable, "-c", TRIVIAL_CHILD,
    ])
    journal = log.read_text(encoding="utf-8")
    assert rc == 5, f"rc {rc} attendu (5 = refus), journal :\n{journal}"
    assert "projection" in journal.lower(), journal
    assert "TRIVIAL_OK" not in journal, "rien ne doit avoir ete lance"
    # Le refus doit nommer la projection refusee et le plafond mesure.
    assert "92.0" in journal, journal
    assert "399.8" in journal, journal


def test_le_seuil_de_charge_reste_un_predicat_independant(guarded, tmp_path,
                                                         monkeypatch):
    """Le seuil de l'hote (90 %) continue de refuser meme si la projection passe.

    Les deux predicats ne se remplacent pas : le seuil borne l'etat de la
    machine, la projection borne l'etat APRES engagement.
    """
    monkeypatch.setattr(
        guarded, "_commit_charge",
        lambda: _lecture(95, 100.0, 400.0))   # 95 % > 90 %, projection 37 %
    log = tmp_path / "seuil.log"
    rc = guarded.main([
        "--limit-gib", "8", "--reserve-gib", "1",
        "--max-commit-charge-pct", "90",
        "--job-memory-limit-gib", "48",
        "--log", str(log),
        "--", sys.executable, "-c", TRIVIAL_CHILD,
    ])
    journal = log.read_text(encoding="utf-8")
    assert rc == 5, f"rc {rc} attendu (5 = refus), journal :\n{journal}"
    assert "charge de commit 95 %" in journal, journal
    assert "TRIVIAL_OK" not in journal


def test_engagement_non_borne_refuse_sans_opt_in(guarded, tmp_path, monkeypatch):
    """Sans plafond de commit du job, la projection est INDEMONTRABLE : refus.

    C'est le cas ou le predicat ne peut pas dire ce que le job va engager.
    Refuser (fail-CLOSED) plutot que laisser passer : le lanceur ne
    pretendant pas proteger la limite de commit de l'hote, il le dit.
    """
    monkeypatch.setattr(
        guarded, "_commit_charge", lambda: _lecture(10, 40.0, 400.0))
    log = tmp_path / "non_borne.log"
    rc = guarded.main([
        "--limit-gib", "8", "--reserve-gib", "1",
        "--max-commit-charge-pct", "90",
        "--log", str(log),
        "--", sys.executable, "-c", TRIVIAL_CHILD,
    ])
    journal = log.read_text(encoding="utf-8")
    assert rc == 5, f"rc {rc} attendu (5 = refus), journal :\n{journal}"
    assert "NON BORNE" in journal, journal
    assert "TRIVIAL_OK" not in journal


def test_engagement_non_borne_assume_explicitement(guarded, tmp_path, monkeypatch):
    """L'opt-in explicite laisse passer, et le journal dit que la limite n'est
    PAS protegee : le risque reste visible, il n'est pas efface."""
    monkeypatch.setattr(
        guarded, "_commit_charge", lambda: _lecture(10, 40.0, 400.0))
    log = tmp_path / "non_borne_assume.log"
    rc = guarded.main([
        "--limit-gib", "8", "--reserve-gib", "1",
        "--max-commit-charge-pct", "90",
        "--allow-unbounded-commit",
        "--log", str(log),
        "--", sys.executable, "-c", TRIVIAL_CHILD,
    ])
    journal = log.read_text(encoding="utf-8")
    assert rc == 0, f"rc {rc} attendu (0 = admis sous opt-in), journal :\n{journal}"
    assert "NON BORNE" in journal, journal
    assert "TRIVIAL_OK" in journal, journal


def test_la_lecture_de_charge_est_unique(guarded, tmp_path, monkeypatch):
    """Une SEULE lecture par admission : pourcentage, engagement et plafond
    viennent du meme instant.

    Deux sondes successives pourraient voir deux etats differents -- la
    projection ne serait alors pas un etat coherent de la machine.
    """
    appels = []

    def faux():
        appels.append(1)
        return _lecture(78, 310.0, 400.0)

    monkeypatch.setattr(guarded, "_commit_charge", faux)
    log = tmp_path / "lecture_unique.log"
    guarded.main([
        "--limit-gib", "8", "--reserve-gib", "1",
        "--max-commit-charge-pct", "90",
        "--job-memory-limit-gib", "48",
        "--log", str(log),
        "--", sys.executable, "-c", TRIVIAL_CHILD,
    ])
    assert len(appels) == 1, f"la lecture doit etre unique, appels : {appels}"


def test_la_charge_de_commit_est_lue_d_un_bloc(guarded):
    """L'instrument rend le trio (pourcentage, engage, plafond) en une lecture.

    Le pourcentage seul ne permet pas de projeter : il faut le PLAFOND de
    commit de l'hote, qui n'est pas la memoire physique (RAM + pagefile).
    """
    lecture = guarded._commit_charge()
    assert lecture is not None, "lecture impossible sur cette machine"
    pct, committed, limit = lecture
    assert 0 <= pct <= 100, lecture
    assert 0 < committed <= limit, lecture
    assert limit > committed, "la machine ne devrait pas etre au-dela de son plafond"


# --- canal de secours de la charge de commit (2026-11-20) --------------------
#
# Mesure fondatrice : sur `myia-ai-01`, le fournisseur WMI s'est wedged le
# 2026-11-20 -- TOUTE lecture CIM pendait, et le client `powershell` etait
# intuable (il tenait son pipeline). La garde rendait alors `None` et
# refusait tout lancement, et la sonde elle-meme pouvait figer le lanceur
# (> 27 min observees). Deux corrections sont verifiees ici :
#   1. la sonde de reference est BORDEE et lit sa sortie dans un FICHIER ;
#   2. un canal de secours lit la MEME grandeur nommee (la charge de
#      commit) sans WMI.


def test_le_canal_de_secours_lit_la_charge_de_commit(guarded):
    """Le canal de secours rend le trio (pourcentage, engage, plafond).

    Meme grandeur nommee que la voie de reference : l'engagement de commit
    et son plafond, pas la memoire physique.
    """
    lecture = guarded._commit_charge_global_memory()
    assert lecture is not None, "canal de secours illisible sur cette machine"
    pct, committed, limit = lecture
    assert 0 <= pct <= 100, lecture
    assert 0 < committed <= limit, lecture
    assert limit > committed, "la machine ne devrait pas etre au-dela de son plafond"


def test_le_canal_de_secours_ne_depend_pas_de_wmi(guarded, monkeypatch):
    """Le canal de secours ne passe par aucun compteur de performance.

    Si le fournisseur WMI est wedged, la voie de reference pend : le canal
    de secours doit rester lisible, sinon le repli ne sert a rien.
    """
    import subprocess as real_subprocess

    def percuteur_qui_pend(*args, **kwargs):
        raise real_subprocess.TimeoutExpired(cmd="powershell", timeout=1)

    monkeypatch.setattr(
        guarded.subprocess, "run", percuteur_qui_pend, raising=False)
    lecture = guarded._commit_charge_global_memory()
    assert lecture is not None, "le canal de secours ne doit dependre d'aucune sonde WMI"


def test_le_canal_de_secours_prend_le_relais_d_une_sonde_wmi_pendante(
        guarded, monkeypatch):
    """Sonde de reference illisible -> le canal de secours prend le relais.

    La grandeur rendue reste la charge de commit : la panne d'instrument ne
    doit pas se lire comme une machine sous le seuil.
    """
    monkeypatch.setattr(guarded, "_probe_perf_counter_commit", lambda *a, **k: None)
    lecture = guarded._commit_charge()
    assert lecture is not None, "le repli doit rendre une lecture exploitable"
    pct, committed, limit = lecture
    assert 0 <= pct <= 100, lecture
    assert 0 < committed <= limit, lecture


def test_deux_canaux_illisibles_refusent_le_lancement(guarded, monkeypatch):
    """Les DEUX canaux illisibles -> lecture `None` -> refus (fail-CLOSED).

    Une panne d'instrument ne doit JAMAIS se lire comme une machine sous le
    seuil : sans lecture, la garde refuse.
    """
    monkeypatch.setattr(guarded, "_probe_perf_counter_commit", lambda *a, **k: None)
    monkeypatch.setattr(guarded, "_commit_charge_global_memory", lambda: None)
    assert guarded._commit_charge() is None
    assert guarded._commit_charge_pct() is None


def test_la_voie_de_reference_est_preferencee(guarded, monkeypatch):
    """Quand la voie de reference rend une lecture, elle est retenue.

    Le canal de secours est un repli, pas un remplacement : il ne doit pas
    ecraser une lecture de reference valide.
    """
    reference = (42, 4000, 10000)
    monkeypatch.setattr(
        guarded, "_probe_perf_counter_commit", lambda *a, **k: reference)
    monkeypatch.setattr(
        guarded, "_commit_charge_global_memory",
        lambda: (99, 9900, 10000))
    assert guarded._commit_charge() == reference


def test_la_sonde_wmi_pendante_ne_fige_pas_le_lanceur(guarded, monkeypatch):
    """Une sonde qui ne rend jamais est ABANDONNEE au delai, sans second wait.

    Regression mesuree le 2026-11-20 : le client WMI wedged tient son
    pipeline, un `communicate()` attend un EOF qui ne vient jamais, et le
    `timeout` de `subprocess.run` ne rendait pas la main -- le lanceur
    restait bloque (> 27 min). Ici l'enfant pend reellement (dormant de 60 s),
    la sonde doit rendre `None` en quelques secondes.
    """
    import subprocess as real_subprocess

    vrai_popen = real_subprocess.Popen

    def dormeur(*args, **kwargs):
        # On garde le vrai Popen (donc le vrai comportement de processus et
        # de capture de sortie) mais on remplace l'interpreteur par un
        # dormant : la sonde pend exactement comme un client WMI wedge.
        args = list(args)
        args[0] = [sys.executable, "-c", "import time; time.sleep(60)"]
        return vrai_popen(*args, **kwargs)

    monkeypatch.setattr(guarded.subprocess, "Popen", dormeur)
    debut = time.time()
    lecture = guarded._probe_perf_counter_commit(timeout_s=3)
    duree = time.time() - debut
    assert lecture is None, "une sonde pendante ne doit pas rendre de lecture"
    assert duree < 30, f"la sonde a fige le lanceur pendant {duree:.1f} s"


def test_verrou_n1_refuse_un_second_lancement(guarded, tmp_path):
    """Un verrou deja pris refuse le second lancement (N = 1)."""
    lock = tmp_path / "train.lock"
    holder = guarded._acquire_exclusive_lock(str(lock))
    assert holder is not None, "verrou impossible a prendre sur un fichier libre"
    try:
        rc, out, journal = _run(
            guarded,
            [sys.executable, "-c", TRIVIAL_CHILD],
            tmp_path,
            extra=["--limit-gib", "8", "--reserve-gib", "1",
                   "--exclusive-lock", str(lock)],
        )
        assert rc == 5, f"rc {rc} attendu (5 = refus), journal :\n{journal}"
        assert "verrou exclusif" in journal, journal
        assert "TRIVIAL_OK" not in out, "rien ne doit avoir ete lance"
    finally:
        holder.close()


def test_fichier_de_pid_ecrit(guarded, tmp_path):
    """Le PID du processus lance est ecrit dans le fichier demande."""
    pidfile = tmp_path / "pid.txt"
    rc, out, journal = _run(
        guarded,
        [sys.executable, "-c", TRIVIAL_CHILD],
        tmp_path,
        extra=["--limit-gib", "8", "--reserve-gib", "1", "--pid-file", str(pidfile)],
    )
    assert rc == 0, journal
    assert pidfile.exists(), "fichier de PID absent"
    pid = int(pidfile.read_text(encoding="utf-8").strip())
    assert pid > 0


def test_defaut_de_production_48_go():
    """Le lanceur de production porte 48 Go et 90 % (mandat user 2026-10-29)."""
    texte = LAUNCHER.read_text(encoding="utf-8")
    assert "[double]$MemoryCapGiB = 48" in texte, "defaut de memoire absent du lanceur"
    assert "[int]$MaxCommitChargePct = 90" in texte, "defaut de charge de commit absent"
    assert "--job-memory-limit-gib" in texte, "le lanceur ne pose pas de plafond de job"
    assert "--exclusive-lock" in texte, "le lanceur ne pose pas de verrou N=1"
    assert "--max-commit-charge-pct" in texte, "le lanceur ne pose pas de garde d'admission"


# --- Garde GPU (#22456) : gate + reservation ledger --------------------------
#
# Hermeticite : l'appel a l'organe scripts/coordination/ledger/debt_ledger.py est
# remplace par un faux injecte par monkeypatch -- aucun sous-processus de
# l'organe, aucun reseau, aucun depot du parc touche, aucun git invoque.
# Seul l'enfant trivial (python -c local) tourne reellement.

def _faux_organ_factory(calls, gate_verdict="NO_OBS", gate_rc=0,
                        gate_unavailable=False, fail_states=()):
    """Construit un faux ``_run_ledger_organ`` pilotant les verdicts du gate.

    Chaque appel est enregistre dans ``calls`` (spy). ``gate_unavailable``
    simule une panne de l'organe (rc=None) ; ``fail_states`` fait echouer
    l'append pour les etats listes.
    """
    def faux_organ(args, timeout=120):
        calls.append(list(args))
        if args[0] == "check_pending":
            if gate_unavailable:
                return None, "", "organe introuvable (faux hermetique)"
            payload = {"verdict": gate_verdict, "reason": "faux organ",
                       "entity": "myia-ai-01#gpu2"}
            return gate_rc, json.dumps(payload), ""
        if args[0] == "append":
            fields = json.loads(args[args.index("--fields-json") + 1])
            if fields.get("state") in fail_states:
                return 2, "", f"ERROR FAUX: append refuse pour state={fields.get('state')}"
            return 0, "[OBS] " + json.dumps({"observation_id": "obs-faux"}), ""
        return 0, "", ""
    return faux_organ


#: La carte designee dans les tests du lanceur (#35490). Elle est FIGEE : les
#: tests ne doivent dependre ni de la machine qui les porte, ni de la presence
#: d'un GPU -- et le lanceur REFUSE un lancement dont la carte ne peut pas etre
#: etablie (fail-CLOSED).
CARTE_TEST = "GPU-test0000-1111-2222-3333-444444444444"


@pytest.fixture(autouse=True)
def _carte_de_test(guarded, monkeypatch):
    """Fige la carte designee par la reservation.

    La mesure reelle (`nvidia-smi`) n'est pas une dependance de test : elle
    rendrait le resultat different d'une machine a l'autre, et elle ferait
    echouer les tests sur une machine sans GPU. Un test qui veut la mesure
    reelle la declare explicitement.
    """
    monkeypatch.setattr(
        guarded, "_gpu_designer_carte",
        lambda entity, gpu_uuid=None: (CARTE_TEST, "carte de test"))


def _gpu_argv(log, expected_end=None):
    """Argv type d'un lancement garde avec device declare."""
    argv = ["--limit-gib", "8", "--reserve-gib", "1", "--poll", "0.2",
            "--gpu-entity", "myia-ai-01#gpu2",
            "--gpu-holder", "myia-ai-01:CoursIA-2",
            "--gpu-workload", "smoke-test",
            "--log", str(log)]
    if expected_end:
        argv += ["--gpu-expected-end", expected_end]
    return argv


def test_sans_gpu_entity_aucun_appel_au_ledger(guarded, tmp_path, monkeypatch):
    """Non-regression : sans device declare, le ledger n'est JAMAIS sollicite."""
    calls = []
    monkeypatch.setattr(guarded, "_run_ledger_organ", _faux_organ_factory(calls))
    log = tmp_path / "no_gpu.log"
    rc = guarded.main([
        "--limit-gib", "8", "--reserve-gib", "1", "--poll", "0.2",
        "--log", str(log), "--", sys.executable, "-c", TRIVIAL_CHILD])
    journal = log.read_text(encoding="utf-8")
    assert rc == 0, f"rc {rc} attendu (0), journal :\n{journal}"
    assert "TRIVIAL_OK" in journal, journal
    assert calls == [], "le ledger ne doit etre appele en aucun point sans --gpu-entity"


def test_gpu_gate_hold_refuse_le_lancement(guarded, tmp_path, monkeypatch):
    """Un device tenu (verdict HOLD) refuse le lancement, sans poser de held."""
    calls = []
    monkeypatch.setattr(
        guarded, "_run_ledger_organ",
        _faux_organ_factory(calls, gate_verdict="HOLD", gate_rc=1))
    log = tmp_path / "gpu_hold.log"
    rc = guarded.main(_gpu_argv(log) + ["--", sys.executable, "-c", TRIVIAL_CHILD])
    journal = log.read_text(encoding="utf-8")
    assert rc == 5, f"rc {rc} attendu (5 = refus), journal :\n{journal}"
    assert "HOLD" in journal, journal
    assert "TRIVIAL_OK" not in journal, "rien ne doit avoir ete lance sur un device tenu"
    assert [c[0] for c in calls] == ["check_pending"], (
        "le gate doit etre consulte une seule fois, et AUCUN append ne doit "
        f"suivre sur un device refuse ; appels : {calls}")


def test_gpu_gate_indisponible_refuse_le_lancement(guarded, tmp_path, monkeypatch):
    """Fail-CLOSED : une source de gate illisible refuse aussi le lancement."""
    calls = []
    monkeypatch.setattr(
        guarded, "_run_ledger_organ",
        _faux_organ_factory(calls, gate_unavailable=True))
    log = tmp_path / "gpu_unreachable.log"
    rc = guarded.main(_gpu_argv(log) + ["--", sys.executable, "-c", TRIVIAL_CHILD])
    journal = log.read_text(encoding="utf-8")
    assert rc == 5, f"rc {rc} attendu (5 = refus), journal :\n{journal}"
    assert "INDISPONIBLE" in journal, journal
    assert "TRIVIAL_OK" not in journal
    assert [c[0] for c in calls] == ["check_pending"], calls


def test_gpu_reservation_illisible_refuse_le_lancement(guarded, tmp_path, monkeypatch):
    """Fail-CLOSED : un held qui ne peut pas etre ecrit refuse le lancement."""
    calls = []
    monkeypatch.setattr(
        guarded, "_run_ledger_organ",
        _faux_organ_factory(calls, fail_states=("held",)))
    log = tmp_path / "gpu_nowrite.log"
    rc = guarded.main(_gpu_argv(log) + ["--", sys.executable, "-c", TRIVIAL_CHILD])
    journal = log.read_text(encoding="utf-8")
    assert rc == 5, f"rc {rc} attendu (5 = refus), journal :\n{journal}"
    assert "n'a pas pu etre ecrite" in journal, journal
    assert "TRIVIAL_OK" not in journal, "rien ne doit etre lance sans reservation portee"
    # le gate a ete consulte PUIS l'ecriture tentee : c'est l'ordre code
    assert [c[0] for c in calls] == ["check_pending", "append"], calls


def test_gpu_sequence_hold_puis_released(guarded, tmp_path, monkeypatch):
    """La sequence codee : gate -> held AVANT l'enfant -> released au teardown.

    C'est le test de la sequence mesuree par le regisseur : la reservation
    existe avant le premier appel CUDA (le held precede le lancement), et le
    released ferme le hold avec started_at = instant du held et expected_end =
    heure reelle de fin.
    """
    calls = []
    monkeypatch.setattr(guarded, "_run_ledger_organ", _faux_organ_factory(calls))
    log = tmp_path / "gpu_seq.log"
    rc = guarded.main(
        _gpu_argv(log, expected_end="2026-10-26T18:00:00Z")
        + ["--", sys.executable, "-c", TRIVIAL_CHILD])
    journal = log.read_text(encoding="utf-8")
    assert rc == 0, f"rc {rc} attendu (0), journal :\n{journal}"
    assert "TRIVIAL_OK" in journal, "l'enfant doit avoir tourne"
    appends = []
    for call in calls:
        if call[0] == "append":
            appends.append(json.loads(call[call.index("--fields-json") + 1]))
    assert len(appends) == 2, f"held + released attendus, appels : {calls}"
    held, released = appends
    assert held["state"] == "held"
    assert held["holder"] == "myia-ai-01:CoursIA-2"
    assert held["workload"] == f"smoke-test carte={CARTE_TEST}", (
        "la reservation doit nommer la carte qu'elle designe (#35490)")
    assert held["expected_end"] == "2026-10-26T18:00:00Z"
    assert held["started_at"].endswith("Z"), "le stamp doit etre UTC explicite"
    assert released["state"] == "released"
    assert released["workload"] == held["workload"], (
        "le released doit fermer LA MEME reservation : la carte qu'il cite "
        "est celle que le held designait")
    assert released["started_at"] == held["started_at"], (
        "le released doit citer l'instant du held qu'il ferme")
    assert released["expected_end"] >= held["started_at"], (
        "l'expected_end du released est l'heure reelle de fin")
    assert "held ecrit" in journal and "released ecrit" in journal, journal


def test_le_gate_recoit_la_carte_que_le_job_va_occuper(guarded, tmp_path, monkeypatch):
    """Le gate doit savoir QUELLE carte le job va occuper (#35490).

    Sans cette identite, le gate ne peut comparer la carte designee par la
    reservation a la carte reellement occupee : la reservation suivrait
    silencieusement l'emplacement.
    """
    calls = []
    monkeypatch.setattr(guarded, "_run_ledger_organ", _faux_organ_factory(calls))
    log = tmp_path / "gpu_carte.log"
    rc = guarded.main(_gpu_argv(log) + ["--", sys.executable, "-c", TRIVIAL_CHILD])
    journal = log.read_text(encoding="utf-8")
    assert rc == 0, f"rc {rc} attendu (0), journal :\n{journal}"
    gates = [c for c in calls if c[0] == "check_pending"]
    assert len(gates) == 1, calls
    assert "--card-uuid" in gates[0], (
        f"le gate doit recevoir la carte occupee : {gates[0]}")
    assert gates[0][gates[0].index("--card-uuid") + 1] == CARTE_TEST, gates[0]


def test_sans_carte_etablie_le_lancement_est_refuse(guarded, tmp_path, monkeypatch):
    """Fail-CLOSED : une reservation qui ne nomme pas sa carte ne reserve rien.

    Le launcher refuse AVANT le gate : inutile de consulter un registre pour
    une reservation dont on ne sait pas ce qu'elle designe.
    """
    calls = []
    monkeypatch.setattr(guarded, "_run_ledger_organ", _faux_organ_factory(calls))
    monkeypatch.setattr(
        guarded, "_gpu_designer_carte",
        lambda entity, gpu_uuid=None: (None, "carte illisible sur l'emplacement 2"))
    log = tmp_path / "gpu_sans_carte.log"
    rc = guarded.main(_gpu_argv(log) + ["--", sys.executable, "-c", TRIVIAL_CHILD])
    journal = log.read_text(encoding="utf-8")
    assert rc == 5, f"rc {rc} attendu (5 = refus), journal :\n{journal}"
    assert "TRIVIAL_OK" not in journal, "rien ne doit etre lance sans carte designee"
    assert calls == [], f"le registre ne doit pas etre consulte : {calls}"
    assert "carte" in journal, journal


def test_la_carte_declaree_par_l_appelant_est_la_carte_designee(guarded, monkeypatch):
    """Une carte DECLAREE par l'appelant est designee telle quelle.

    La declaration est une PAROLE, la mesure une MESURE : un emprunt de carte
    entre machines ne se mesure pas ici. Elle n'est remplacee par la mesure
    que si l'appelant n'en donne pas.
    """
    monkeypatch.undo()  # la carte figee du fixture laisse la place a la vraie
    carte, detail = guarded._gpu_designer_carte(
        "myia-ai-01#gpu2", "GPU-declaree-1111-2222-3333-444444444444")
    assert carte == "GPU-declaree-1111-2222-3333-444444444444"
    assert "declar" in detail.lower()


def test_gpu_released_manquant_est_signale(guarded, tmp_path, monkeypatch):
    """Un held dont le released echoue laisse le rc non nul (7) + un message.

    Le defaut a eviter est un held vivant sur un device libre : le travail a
    reussi, mais l'appelant ne doit pas croire que tout va bien.
    """
    calls = []
    monkeypatch.setattr(
        guarded, "_run_ledger_organ",
        _faux_organ_factory(calls, fail_states=("released",)))
    log = tmp_path / "gpu_stuck.log"
    rc = guarded.main(_gpu_argv(log) + ["--", sys.executable, "-c", TRIVIAL_CHILD])
    journal = log.read_text(encoding="utf-8")
    assert rc == 7, f"rc {rc} attendu (7 = released non ecrit), journal :\n{journal}"
    assert "TRIVIAL_OK" in journal, "le travail lui-meme doit avoir tourne"
    assert "VIVANTE" in journal, journal


def test_gpu_entity_sans_holder_est_une_erreur_usage(guarded, tmp_path):
    """--gpu-entity incomplet (pas de holder/workload) = erreur d'usage argparse."""
    with pytest.raises(SystemExit) as excinfo:
        guarded.main([
            "--limit-gib", "8", "--gpu-entity", "myia-ai-01#gpu2",
            "--log", str(tmp_path / "usage.log"),
            "--", sys.executable, "-c", TRIVIAL_CHILD])
    assert excinfo.value.code == 2, "ap.error doit sortir avec le code d'usage argparse"


# --- publication de la reservation (#22456) ---------------------------------
#
# Le gate lit l'etat PUBLIE (branche `ops/gpu-ledger`). Une observation restee
# dans le spool local rend `UNPOSTED`, qui BLOQUE le lancement suivant -- y
# compris celui de la machine qui vient de reserver. Ces tests mesurent le
# maillon de publication : present, il bloque sur echec de publication.


def _faux_organ_publish(calls, *, gate_verdict="NO_OBS", fail_publish=False):
    """Faux organe qui repond a `publish` (succes par defaut, refus simule)."""
    def faux_organ(args, timeout=120):
        calls.append(list(args))
        if args[0] == "check_pending":
            payload = {"verdict": gate_verdict, "reason": "faux organ",
                       "entity": "myia-ai-01#gpu2"}
            return 0, json.dumps(payload), ""
        if args[0] == "append":
            fields = json.loads(args[args.index("--fields-json") + 1])
            return 0, "[OBS] " + json.dumps(
                {"observation_id": f"obs-faux-{fields.get('state')}"}), ""
        if args[0] == "publish":
            if fail_publish:
                return 3, "", "ERROR FAUX: push refuse (concurrence)"
            return 0, "PUBLISHED 1 observation(s) -> origin/ops/gpu-ledger", ""
        return 0, "", ""
    return faux_organ


def test_gpu_reservation_est_publiee_avant_le_lancement(guarded, tmp_path, monkeypatch):
    """Le held est PUBLIE sur la branche avant que l'enfant ne tourne : la
    flotte voit la reservation pendant le job, pas apres."""
    calls = []
    monkeypatch.setattr(guarded, "_run_ledger_organ", _faux_organ_publish(calls))
    log = tmp_path / "gpu_publish.log"
    rc = guarded.main(
        _gpu_argv(log) + ["--", sys.executable, "-c", TRIVIAL_CHILD])
    journal = log.read_text(encoding="utf-8")
    assert rc == 0, f"rc {rc} attendu (0), journal :\n{journal}"
    assert "TRIVIAL_OK" in journal
    publishes = [c for c in calls if c[0] == "publish"]
    assert len(publishes) == 2, f"un publish par observation (held, released) : {calls}"
    assert "--emit" in publishes[0]
    assert "--machine" in publishes[0]
    assert "myia-ai-01" in publishes[0]
    assert "PUBLIE" in journal, journal


def test_gpu_publication_refusee_empêche_le_lancement(guarded, tmp_path, monkeypatch):
    """Une reservation non PUBLIEE = invisible de la flotte : fail-CLOSED, le
    travail ne demarre pas (le held reste ecrit localement, et le journal dit
    comment publier)."""
    calls = []
    monkeypatch.setattr(
        guarded, "_run_ledger_organ", _faux_organ_publish(calls, fail_publish=True))
    log = tmp_path / "gpu_publish_fail.log"
    rc = guarded.main(_gpu_argv(log) + ["--", sys.executable, "-c", TRIVIAL_CHILD])
    journal = log.read_text(encoding="utf-8")
    assert rc == 5, f"rc {rc} attendu (5 = refus), journal :\n{journal}"
    assert "TRIVIAL_OK" not in journal, "l'enfant ne doit pas avoir demarre"
    assert "PUBLIEE" in journal or "PUBLIE" in journal, journal
    assert "publish --git" in journal, journal


# --- defauts trouves par la revue adversariale (#22456) ----------------------
#
# Quatre defauts, chacun avec son temoin : la reservation liberee au refus de
# publication, l'ORDRE publish-avant-enfant, la borne par defaut du hold, et
# le verdict vert rendu depuis une source non autoritaire.


def test_gpu_publication_refusee_libere_la_reservation(guarded, tmp_path, monkeypatch):
    """Un held ecrit puis une publication refusee : le hold doit etre CLOSE.

    Sans ce release, la reservation reste VIVANTE -- et, si le push a atterri
    avant l'echec de sa verification, elle est VISIBLE de la flotte sur un
    device qui ne porte aucun job.
    """
    calls = []
    monkeypatch.setattr(
        guarded, "_run_ledger_organ", _faux_organ_publish(calls, fail_publish=True))
    log = tmp_path / "gpu_publish_fail_release.log"
    rc = guarded.main(_gpu_argv(log) + ["--", sys.executable, "-c", TRIVIAL_CHILD])
    journal = log.read_text(encoding="utf-8")
    assert rc == 5, f"rc {rc} attendu (5 = refus), journal :\n{journal}"
    etats = []
    for call in calls:
        if call[0] == "append":
            etats.append(json.loads(call[call.index("--fields-json") + 1]).get("state"))
    assert "released" in etats, (
        f"le hold doit etre clos par un released, etats vus : {etats}")


def test_le_publish_precede_le_demarrage_de_l_enfant(guarded, tmp_path, monkeypatch):
    """Le publish se produit AVANT que l'enfant ne tourne.

    Un test qui verifie seulement « il y a eu un publish » ne prouve pas
    l'ordre : le publier apres le lancement laisserait le test vert. On
    mesure donc l'ordre par un marqueur que l'enfant ecrit au demarrage.
    """
    marqueur = tmp_path / "enfant_demarre.txt"
    etat = {"enfant_present": []}
    calls = []

    def faux_organ(args, timeout=120):
        calls.append(list(args))
        if args[0] == "publish":
            # L'enfant a-t-il deja demarre au moment ou on publie ?
            etat["enfant_present"].append(marqueur.exists())
        return _faux_organ_publish(calls)(args, timeout=timeout)

    monkeypatch.setattr(guarded, "_run_ledger_organ", faux_organ)
    log = tmp_path / "gpu_ordre.log"
    rc = guarded.main(_gpu_argv(log) + [
        "--", sys.executable, "-c",
        f"open({str(marqueur)!r}, 'w').write('x')\nprint('TRIVIAL_OK')\n"])
    journal = log.read_text(encoding="utf-8")
    assert rc == 0, f"rc {rc} attendu (0), journal :\n{journal}"
    assert marqueur.exists(), "l'enfant a bien tourne"
    assert etat["enfant_present"], "aucun publish observe"
    assert etat["enfant_present"][0] is False, (
        "le PREMIER publish (le held) a ete appele apres le demarrage de "
        "l'enfant : la flotte n'aurait pas vu la reservation pendant le job")


def test_hold_sans_borne_recoit_une_borne_par_defaut(guarded, tmp_path, monkeypatch):
    """Sans `--gpu-expected-end`, le hold est BORE par defaut (+24 h).

    Un hold sans borne n'est jamais STALE : un lanceur tue brutalement
    laisserait le device pris pour TOUTE la flotte, sans aucune sortie.
    """
    calls = []
    monkeypatch.setattr(guarded, "_run_ledger_organ", _faux_organ_publish(calls))
    log = tmp_path / "gpu_borne.log"
    rc = guarded.main(_gpu_argv(log) + ["--", sys.executable, "-c", TRIVIAL_CHILD])
    journal = log.read_text(encoding="utf-8")
    assert rc == 0, f"rc {rc} attendu (0), journal :\n{journal}"
    holds = []
    for call in calls:
        if call[0] == "append":
            fields = json.loads(call[call.index("--fields-json") + 1])
            if fields.get("state") == "held":
                holds.append(fields)
    assert holds, "aucun hold ecrit"
    assert holds[0].get("expected_end"), "le hold doit porter une borne"
    assert holds[0]["expected_end"].endswith("Z"), holds[0]
    assert "borne par defaut" in journal, journal


def test_verdict_vert_depuis_une_source_non_autorisee_refuse(guarded, tmp_path, monkeypatch):
    """Un verdict vert rendu depuis le CACHE local ne peut pas autoriser un
    lancement : le cache peut dater d'avant le hold d'autrui."""

    def faux_organ(args, timeout=120):
        if args[0] == "check_pending":
            payload = {"verdict": "RELEASED", "reason": "cache local",
                       "entity": "myia-ai-01#gpu2",
                       "source": "local (branche origin/ops/gpu-ledger absente)"}
            return 0, json.dumps(payload), ""
        return _faux_organ_publish([])(args, timeout=timeout)

    monkeypatch.setattr(guarded, "_run_ledger_organ", faux_organ)
    log = tmp_path / "gpu_non_authoritaire.log"
    rc = guarded.main(_gpu_argv(log) + ["--", sys.executable, "-c", TRIVIAL_CHILD])
    journal = log.read_text(encoding="utf-8")
    assert rc == 5, f"rc {rc} attendu (5 = refus), journal :\n{journal}"
    assert "TRIVIAL_OK" not in journal, "l'enfant ne doit pas avoir demarre"
    assert "NON_AUTORITAIRE" in journal, journal


# --- revue Hermes de la PR #22755 -------------------------------------------
#
# Finding 1 : le lanceur consultait le gate SANS la lane appelante, et le gate
# rendait alors OK_TO_RUN sur le hold vivant d'une autre lane. Les faux organes
# ci-dessus repondent HOLD directement : ils ne pouvaient pas voir le defaut.
# Le premier test fixe le contrat d'appel ; le second rejoue le defaut de bout
# en bout, avec l'organe reel et le vrai transport git (bare local, aucun
# reseau, aucun depot du parc touche).


def test_gpu_gate_recoit_la_lane_appelante(guarded, tmp_path, monkeypatch):
    """`check_pending` est appele avec `--my-lane <--gpu-holder>`."""
    calls = []
    monkeypatch.setattr(guarded, "_run_ledger_organ", _faux_organ_publish(calls))
    log = tmp_path / "gpu_lane.log"
    rc = guarded.main(_gpu_argv(log) + ["--", sys.executable, "-c", TRIVIAL_CHILD])
    assert rc == 0, log.read_text(encoding="utf-8")
    gate = [c for c in calls if c[0] == "check_pending"]
    assert len(gate) == 1, calls
    assert "--my-lane" in gate[0], gate[0]
    assert gate[0][gate[0].index("--my-lane") + 1] == "myia-ai-01:CoursIA-2", gate[0]


def _cmd_ok(cmd):
    proc = subprocess.run(cmd, capture_output=True, text=True,
                          encoding="utf-8", errors="replace")
    assert proc.returncode == 0, f"{cmd} -> rc={proc.returncode} : {proc.stderr}"
    return proc.stdout


def _ledger_sandbox(tmp_path):
    """Un bare (le remote) + un clone, identite git LOCALE au clone."""
    remote = tmp_path / "remote.git"
    _cmd_ok(["git", "init", "-q", "--bare", str(remote)])
    _cmd_ok(["git", "--git-dir", str(remote), "symbolic-ref", "HEAD", "refs/heads/main"])
    work = tmp_path / "work"
    _cmd_ok(["git", "clone", "-q", str(remote), str(work)])
    _cmd_ok(["git", "-C", str(work), "config", "user.email", "ledger@test.invalid"])
    _cmd_ok(["git", "-C", str(work), "config", "user.name", "ledger test"])
    (work / "README.md").write_text("seed", encoding="utf-8")
    _cmd_ok(["git", "-C", str(work), "add", "README.md"])
    _cmd_ok(["git", "-C", str(work), "commit", "-q", "-m", "seed"])
    # Meme nom de remote que le defaut de publication : le bac a sable exerce
    # ainsi le chemin par defaut (l'URL reste locale).
    remote_name = _load_guarded().GPU_LEDGER_REMOTE_DEFAULT
    _cmd_ok(["git", "-C", str(work), "remote", "rename", "origin", remote_name])
    _cmd_ok(["git", "-C", str(work), "push", "-q", remote_name, "main"])
    return remote, work


def _organe_reel_sur_bac_a_sable(guarded, monkeypatch, work, state_dir):
    """L'organe REEL (sous-processus), pointe sur le bac a sable : `--repo`
    injecte pour la lecture et la publication, state-dir par l'environnement
    herite. Rien d'autre n'est remplace."""
    reel = guarded._run_ledger_organ

    def organe(args, timeout=120):
        if args and args[0] in ("check_pending", "publish"):
            args = [*args, "--repo", str(work)]
        return reel(args, timeout=timeout)

    monkeypatch.setattr(guarded, "_run_ledger_organ", organe)
    monkeypatch.setenv("COURSIA_LEDGER_STATE_DIR", str(state_dir))


def _lignes_publiees(remote):
    out = _cmd_ok(["git", "--git-dir", str(remote), "show",
                   "refs/heads/ops/gpu-ledger:gpu-reservation/myia-ai-01.jsonl"])
    return [json.loads(line.split(" ", 1)[1]) for line in out.splitlines() if line.strip()]


def test_gpu_hold_publie_par_une_autre_lane_refuse_le_lancement(guarded, tmp_path, monkeypatch):
    """De bout en bout : la lane A publie (via le lanceur reel) un hold sur
    myia-ai-01#gpu2 ; la lane B demande le meme device -> REFUS (rc 5),
    l'enfant ne tourne pas, rien n'est reserve au nom de B. Puis A, tenant,
    relance dans sa fenetre : admis (OK_TO_RUN), son travail tourne."""
    from datetime import datetime, timedelta, timezone

    remote, work = _ledger_sandbox(tmp_path)
    organ = str(guarded._ledger_organ_path())
    state_a = tmp_path / "state-a"
    state_b = tmp_path / "state-b"
    for state in (state_a, state_b):
        _cmd_ok([sys.executable, organ, "init", "--state-dir", str(state),
                 "--ledger", "gpu-reservation", "--apply"])

    # A pose et PUBLIE un hold vivant, par l'organe reel. Horloge reelle :
    # l'organe est exerce en sous-processus, qui lit l'horloge reelle
    # (#36374).
    now = datetime.fromtimestamp(time.time_ns() / 1e9, timezone.utc)
    stamp = lambda h: (now + timedelta(hours=h)).strftime("%Y-%m-%dT%H:%M:%SZ")  # noqa: E731
    _cmd_ok([sys.executable, organ, "append", "--ledger", "gpu-reservation",
             "--entity", "myia-ai-01#gpu2", "--actor", "myia-ai-01:CoursIA",
             "--observed-at", stamp(-1), "--evidence", "nvidia-smi",
             "--confidence", "high", "--state-dir", str(state_a), "--quiet",
             "--fields-json", json.dumps({
                 "state": "held", "holder": "myia-ai-01:CoursIA",
                 "workload": "job de A", "started_at": stamp(-1),
                 "expected_end": stamp(2)})])
    _cmd_ok([sys.executable, organ, "publish", "--git", "--ledger", "gpu-reservation",
             "--state-dir", str(state_a), "--repo", str(work),
             "--machine", "myia-ai-01", "--emit"])
    avant = _lignes_publiees(remote)

    # B demande le device tenu par A : refus.
    _organe_reel_sur_bac_a_sable(guarded, monkeypatch, work, state_b)
    log_b = tmp_path / "lane_b.log"
    rc = guarded.main([
        "--limit-gib", "8", "--reserve-gib", "1", "--poll", "0.2",
        "--gpu-entity", "myia-ai-01#gpu2", "--gpu-holder", "myia-ai-01:CoursIA-2",
        "--gpu-workload", "job de B", "--log", str(log_b),
        "--", sys.executable, "-c", TRIVIAL_CHILD])
    journal_b = log_b.read_text(encoding="utf-8")
    assert rc == 5, f"rc {rc} attendu (5 = refus), journal :\n{journal_b}"
    assert "HOLD" in journal_b, journal_b
    assert "TRIVIAL_OK" not in journal_b, "B ne doit pas tourner sur le device de A"
    assert _lignes_publiees(remote) == avant, "aucune reservation au nom de B"

    # A, tenant, relance dans sa fenetre : admis.
    _organe_reel_sur_bac_a_sable(guarded, monkeypatch, work, state_a)
    log_a = tmp_path / "lane_a.log"
    rc = guarded.main([
        "--limit-gib", "8", "--reserve-gib", "1", "--poll", "0.2",
        "--gpu-entity", "myia-ai-01#gpu2", "--gpu-holder", "myia-ai-01:CoursIA",
        "--gpu-workload", "job de A", "--log", str(log_a),
        "--", sys.executable, "-c", TRIVIAL_CHILD])
    journal_a = log_a.read_text(encoding="utf-8")
    assert rc == 0, f"rc {rc} attendu (0 = tenant admis), journal :\n{journal_a}"
    assert "OK_TO_RUN" in journal_a, journal_a
    assert "TRIVIAL_OK" in journal_a, journal_a
    apres = _lignes_publiees(remote)
    assert apres[: len(avant)] == avant, "les lignes deja publiees restent en tete"
    assert apres[-1]["fields"]["state"] == "released", apres[-1]


@pytest.mark.parametrize("verdict,source", [
    # La sortie exacte de l'organe avant le correctif du finding 3 : elle
    # passait l'ancien test de PREFIXE `git`.
    ("RELEASED", "git (fetch impossible : fatal: reseau coupe ; lecture du dernier ref local)"),
    ("OK_TO_RUN", "git (fetch impossible : fatal: reseau coupe ; lecture du dernier ref local)"),
    # Une sortie qui ne nomme pas sa source n'affirme rien non plus.
    ("RELEASED", None),
])
def test_verdict_vert_hors_lecture_git_fraiche_refuse(guarded, tmp_path, monkeypatch,
                                                      verdict, source):
    """Finding Hermes 3 (PR #22755), cote lanceur : seul `source == "git"`
    (lecture fraiche de la branche) peut porter un verdict vert autre que
    NO_OBS. Un ref perime ou une source muette est NON_AUTORITAIRE."""
    calls = []

    def faux_organ(args, timeout=120):
        calls.append(list(args))
        if args[0] == "check_pending":
            payload = {"verdict": verdict, "reason": "ref perime",
                       "entity": "myia-ai-01#gpu2"}
            if source is not None:
                payload["source"] = source
            return 0, json.dumps(payload), ""
        return _faux_organ_publish([])(args, timeout=timeout)

    monkeypatch.setattr(guarded, "_run_ledger_organ", faux_organ)
    log = tmp_path / "gpu_ref_perime.log"
    rc = guarded.main(_gpu_argv(log) + ["--", sys.executable, "-c", TRIVIAL_CHILD])
    journal = log.read_text(encoding="utf-8")
    assert rc == 5, f"rc {rc} attendu (5 = refus), journal :\n{journal}"
    assert "NON_AUTORITAIRE" in journal, journal
    assert "TRIVIAL_OK" not in journal, "l'enfant ne doit pas avoir demarre"
    assert [c[0] for c in calls] == ["check_pending"], calls


# ---------------------------------------------------------------------------
# Pic de commit du job, mesure par le noyau (issue #15099 / #21661)
#
# Pourquoi ce temoin : le 02/01, un chargement de poids s'est termine quatre
# fois sur cinq par un `ACCESS_VIOLATION` sans traceback Python. La cause
# pressentee -- le plafond dur de commit du Job Object, qui fait ECHOUE les
# allocations au lieu de swapper -- ne se tranche pas a l'ceil : il faut la
# grandeur que le plafond borne, mesuree par le noyau. Le lanceur ne la
# rendait pas : il ne parlait que de RSS (resident), qui est une autre
# grandeur. Ces tests prouvent que le lancer rend desormais le PIC DE COMMIT
# du job, et que la marge contre le plafond est nommee quand la fin est opaque.
# ---------------------------------------------------------------------------

ALLOC_COMMIT_CHILD = (
    "import time\n"
    "blocks = [bytearray(64 * 1024 * 1024) for _ in range(8)]\n"
    "print('ALLOC_OK', flush=True)\n"
    "time.sleep(3)\n"
)

OPAQUE_RC_CHILD = "import sys\nsys.exit(3221225477)\n"

GIB = 1024 ** 3


def test_le_masque_retrouve_le_code_opaque_quand_le_code_est_signe(guarded):
    """Le masque `& 0xFFFFFFFF` est ce qui fait la correspondance.

    Sur Windows, le noyau rend le code de sortie NON signe : un enfant qui
    rend `3221225477` donne deja la bonne forme, et le masque ne sert a rien
    dans ce test de bout en bout. Le cas que le masque traite -- un code lu
    **signe**, donc negatif -- ne peut pas etre produit par un processus sur
    cette plateforme ; il se prouve donc sur la **decision** elle-meme.
    """
    signe = 3221225477 - 2 ** 32                      # -1073741819
    assert signe < 0, signe
    assert guarded._opaque_reason(signe) == "ACCESS_VIOLATION (0xC0000005)"
    # la forme non signee donne la MEME reponse : c'est le masque qui equate
    assert guarded._opaque_reason(3221225477) == guarded._opaque_reason(signe)


def test_un_code_signe_negatif_hors_dictionnaire_nest_pas_opaque(guarded):
    """CONTROLE NEGATIF : le masque n'invente pas de correspondance.

    `-11` n'est pas `139` : sans masque, un code signe negatif ne trouve
    rien ; avec le masque, `-11` donne 4294967285, qui n'est toujours pas
    dans le dictionnaire. Un code hors liste reste un code hors liste.
    """
    assert guarded._opaque_reason(-11) is None
    assert guarded._opaque_reason(4294967285) is None
    assert guarded._opaque_reason(None) is None


def test_la_marge_negative_du_bilan_est_qualifiee(guarded):
    """Un pic AU-DESSUS du plafond est qualifie, pas lu comme « proche ».

    C'est le cas que le bilan doit departager : un pic qui depasse le
    plafond est la preuve la plus forte que le plafond a borne
    l'engagement. Sans qualification, la phrase laissait le lecteur
    classer un pic au-dessus du plafond parmi les pics proches.
    """
    au_dessus = guarded._commit_report(int(5.2 * GIB), 4 * GIB)
    assert "plafond DEPASSE" in au_dessus, au_dessus
    assert "marge -1.2 GiB" in au_dessus, au_dessus
    # le cas sous plafond garde sa forme d'origine
    au_dessous = guarded._commit_report(int(0.5 * GIB), 4 * GIB)
    assert "marge 3.5 GiB" in au_dessous, au_dessous
    assert "DEPASSE" not in au_dessous, au_dessous


def test_le_bilan_rend_le_pic_de_commit_du_job(guarded, tmp_path):
    """Le pic de commit du job est rendu par le bilan, mesure par le noyau.

    L'enfant alloue 512 Mio de memoire **commitee** et les garde. Le pic
    mesure par le Job Object doit le voir : avant le correctif, le bilan ne
    parlait que de RSS, et le test echouait (aucune mention du commit).
    """
    rc, out, journal = _run(
        guarded,
        [sys.executable, "-c", ALLOC_COMMIT_CHILD],
        tmp_path,
        extra=["--limit-gib", "8", "--reserve-gib", "1", "--poll", "0.5",
               "--job-memory-limit-gib", "4"],
    )
    assert "ALLOC_OK" in journal, f"l'enfant aurait du allouer :\n{out}\n{journal}"
    assert "pic de commit du job" in journal, (
        "le bilan doit rendre le pic de commit du job :\n" + journal)
    pic = re.search(r"pic de commit du job ([0-9.]+) GiB", journal)
    assert pic, journal
    assert float(pic.group(1)) >= 0.4, (
        f"le pic mesure ({pic.group(1)} GiB) doit voir les 512 Mio alloues :\n"
        f"{journal}")
    # borne SUPERIEURE : l'enfant a tenu sous le plafond de 4.0 GiB, donc
    # le pic ne peut pas le depasser. Sans cette borne, une valeur rendue
    # dans la mauvaise unite (GiB au lieu d'octets) passerait le test.
    assert float(pic.group(1)) <= 4.0, (
        f"le pic mesure ({pic.group(1)} GiB) ne peut pas depasser le plafond "
        f"de 4.0 GiB : l'unite rendue n'est pas l'octet ?\n{journal}")
    assert "plafond 4.0 GiB" in journal, journal


def test_sans_job_object_le_pic_de_commit_est_dit_non_mesurable(guarded, tmp_path):
    """CONTROLE NEGATIF : sans Job Object, il n'y a pas de pic de commit.

    Le lanceur le DIT au lieu d'inventer un chiffre : la degradation est
    nommee, pas masquee par une valeur fabricate.
    """
    rc, out, journal = _run(
        guarded,
        [sys.executable, "-c", TRIVIAL_CHILD],
        tmp_path,
        extra=["--limit-gib", "8", "--reserve-gib", "1", "--no-job"],
    )
    assert rc == 0, journal
    assert "pic de commit du job non mesurable" in journal, journal


def test_fin_opaque_nomme_la_marge_de_commit(guarded, tmp_path):
    """Un rc opaque (acces refuse) est accompagne de la marge de commit.

    C'est la ligne qui manquait le 02/01 : sans elle, l'operateur ne pouvait
    pas distinguer "le plafond du job a fait echouer l'allocation" de
    "la cause est ailleurs".

    Portee de ce test : il prouve que la **ligne** est emise et qu'elle
    nomme la marge. Il ne prouve pas le masque `& 0xFFFFFFFF` -- sur
    Windows, le noyau rend le code deja non signe : le masque se prouve sur
    la decision (`test_le_masque_retrouve_le_code_opaque_quand_le_code_est_signe`).
    """
    rc, out, journal = _run(
        guarded,
        [sys.executable, "-c", OPAQUE_RC_CHILD],
        tmp_path,
        extra=["--limit-gib", "8", "--reserve-gib", "1",
               "--job-memory-limit-gib", "4"],
    )
    assert "FIN OPAQUE" in journal, journal
    assert "ACCESS_VIOLATION" in journal, journal
    assert "pic de commit du job" in journal, journal
    assert "ECHOUE l'allocation" in journal, journal
