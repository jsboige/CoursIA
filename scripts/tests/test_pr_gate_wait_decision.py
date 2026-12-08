#!/usr/bin/env python3
"""La couche de DECISION de l'attente, testee sur des fixtures enregistrees.

#26364 (T7) : la fonction `wait_and_decide` de `scripts/pr_gate.py` melangeait
deux choses -- ce qui parle au reseau et a l'horloge (lecture des checks,
`sleep`, `now`, `epoch_now`, `print`) et ce qui se DECIDE (bornes de la
re-tentative, escalade d'une famille de quota, arbitrage de la re-lecture au
deadline, compteur de la file saturee, messages). La deuxieme moitie est
desormais dans `scripts/ci/pr_gate_wait.py` : des fonctions pures, sans
reseau ni horloge, dont voici les witnesses.

Les fixtures sont ENREGISTREES, pas inventees : les signatures `gh api` sont
celles du production (les memes octets que `test_pr_gate_transient_retry.py`),
les instants sont ceux des incidents mesures (#26739, #26869, #11751,
#13363), et les noms de checks sont ceux des jobs du depot.

Ce que ces tests prouvent :
  * les BORNES de la re-tentative sont les memes qu'avant (plafond de
    tentatives, deadline, plafond cumule de 300 s, reset annonce) ;
  * les MESSAGES rendus sont les memes octets -- la chaine (le selecteur de
    titre du balayage, `parse_inconclusive_message`) les relit ;
  * le module ne parle a PERSONNE : ni reseau, ni horloge, ni journal.

Run: python -m pytest scripts/tests/test_pr_gate_wait_decision.py
"""
from __future__ import annotations

import ast
import itertools
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import pr_gate  # noqa: E402
import pr_gate_wait  # noqa: E402

# --- fixtures ENREGISTREES --------------------------------------------------
#
# Signature de production, verbatim : le 403 du quota d'installation du
# GitHub App (mesure du 2026-09-24, #17681).
RATE_LIMIT_INSTALLATION = (
    "gh api repos/o/r/commits/sha/check-runs?per_page=100&page=1 failed "
    "(exit 1): gh: API rate limit exceeded for installation. (HTTP 403)"
)
# Signature de production, verbatim : le quota du TITULAIRE du jeton (#30383).
RATE_LIMIT_USER = (
    "gh api repos/o/r/commits/sha/check-runs?per_page=100&page=1 failed "
    "(exit 1): gh: API rate limit exceeded for user ID 424242. (HTTP 403)"
)
# Bruit generique : un 5xx amont, qui n'a pas de famille de quota.
GENERIC_5XX = (
    "gh api repos/o/r/commits/sha/check-runs?per_page=100&page=1 failed "
    "(exit 1): gh: Server Error (HTTP 503)"
)
# Un 404 : permanent, jamais re-essaie (le gate ne le classe meme pas
# transitoire -- ce triage reste dans l'organe, pas ici).
NOT_FOUND = (
    "gh api repos/o/r/commits/deadbeef/check-runs failed (exit 1): "
    "gh: Not Found (HTTP 404)"
)

# Le reset annonce par l'API est un instant EPOCH (secondes depuis 1970).
# Ces deux valeurs sont ENREGISTREES : l'une pour un reset proche (donc
# attendu), l'autre pour un reset lointain (au-dela de la borne de 300 s).
EPOCH_DE_RESET_PROCHE = 1_800_000_000
EPOCH_DE_RESET_LOINTAIN = EPOCH_DE_RESET_PROCHE + 360

# Les jobs reels du depot, tels que GitHub les nomme.
JOB_VERTE = "Scripts Tests (CPU) (1)"
JOB_ROUGE = "Lean CI (grothendieck_lean)"


def _erreur(message: str, reset_epoch: float | None = None):
    """L'erreur de lecture, avec son reset annonce quand elle en porte un."""
    exc = pr_gate.GateError(message)
    if reset_epoch is not None:
        exc.reset_epoch = reset_epoch  # type: ignore[attr-defined]
    return exc


# --- 1. les bornes de la re-tentative ----------------------------------------


def test_la_borne_de_tentatives_ferme_la_re_tentative():
    """Au-dela du plafond de tentatives consecutives, l'etat reste illisible."""
    exc = _erreur(RATE_LIMIT_INSTALLATION)
    decision = pr_gate_wait.transient_retry_bound(
        exc, "installation", 6, now_ts=0.0, deadline=2700.0
    )
    assert decision is not None
    assert decision.kind == "inconclusive"
    assert decision.family == "installation"
    assert decision.raise_message == (
        f"{RATE_LIMIT_INSTALLATION} -- 6 installation-quota read failure(s) "
        "in a row: the check state stayed unreadable (rule 1)"
    )


def test_la_borne_de_tentatives_ferme_au_bout_du_plafond():
    """Le plafond est STRICT : la cinquieme tentative est encore permise."""
    exc = _erreur(RATE_LIMIT_INSTALLATION)
    for reads in range(1, pr_gate_wait.MAX_CONSECUTIVE_TRANSIENT_RETRIES + 1):
        assert (
            pr_gate_wait.transient_retry_bound(
                exc, "installation", reads, now_ts=0.0, deadline=2700.0
            )
            is None
        ), f"la tentative {reads} doit encore etre permise"


def test_la_deadline_ferme_la_re_tentative_meme_premiere_fois():
    """Hors budget, meme la premiere re-tentative est refusee."""
    exc = _erreur(GENERIC_5XX)
    decision = pr_gate_wait.transient_retry_bound(
        exc, None, 1, now_ts=2700.0, deadline=2700.0
    )
    assert decision is not None
    assert decision.kind == "fatal"
    assert decision.raise_message == (
        f"{GENERIC_5XX} -- 1 transient read failure(s) in a row: "
        "the check state stayed unreadable (rule 1)"
    )


def test_la_borne_sans_famille_de_quota_est_un_echec_naming_le_cause():
    """Sans famille de quota, l'etat illisible est un GateError (regle 1)."""
    exc = _erreur(GENERIC_5XX)
    decision = pr_gate_wait.transient_retry_bound(
        exc, None, 6, now_ts=0.0, deadline=2700.0
    )
    assert decision is not None
    assert decision.kind == "fatal"
    assert decision.family is None
    assert "transient read failure(s) in a row" in decision.raise_message
    assert "stayed unreadable (rule 1)" in decision.raise_message


# --- 2. l'espacement d'une famille de quota ----------------------------------


@pytest.mark.parametrize(
    "reads,kind,expected",
    [
        (1, "retry", 30.0),
        (2, "retry", 120.0),
        (3, "retry", 300.0),
        # Au-dela, le CUMULE franchit la borne de 300 s : la porte rend
        # INCONCLUSIVE plutot que de retenir un runner (#26739).
        (4, "inconclusive", 0.0),
        (5, "inconclusive", 0.0),
    ],
)
def test_l_escalade_du_repli_sans_reset_annonce(reads, kind, expected):
    """L'echelle escaladee, bornee par la deadline ET par le cumul de 300 s
    (mesure #26739)."""
    exc = _erreur(RATE_LIMIT_INSTALLATION)
    decision = pr_gate_wait.quota_retry_timing(
        exc, "installation", reads, now_ts=0.0, deadline=2700.0,
        epoch_ts=EPOCH_DE_RESET_PROCHE, quota_fallback_sleeped=0.0,
    )
    assert decision.kind == kind
    assert decision.wait_sec == expected
    assert decision.quota_fallback_sleeped == (
        expected if kind == "retry" else 0.0
    )


def test_le_repli_est_borne_par_la_deadline_absolue():
    """Le budget declare n'est jamais prolonge par la re-tentative."""
    exc = _erreur(RATE_LIMIT_INSTALLATION)
    decision = pr_gate_wait.quota_retry_timing(
        exc, "installation", 5, now_ts=2700.0, deadline=2712.0,
        epoch_ts=EPOCH_DE_RESET_PROCHE, quota_fallback_sleeped=0.0,
    )
    assert decision.kind == "retry"
    assert decision.wait_sec == 12.0, "le repli est ecrete par le budget"


def test_le_plafond_cumule_du_repli_sans_reset_ferme_la_porte():
    """Le cumul ne depasse pas 300 s : le runner est relache (#26739)."""
    exc = _erreur(RATE_LIMIT_INSTALLATION)
    decision = pr_gate_wait.quota_retry_timing(
        exc, "installation", 1, now_ts=0.0, deadline=2700.0,
        epoch_ts=EPOCH_DE_RESET_PROCHE, quota_fallback_sleeped=280.0,
    )
    assert decision.kind == "inconclusive"
    assert decision.family == "installation"
    assert "cumulative no-reset fallback cap reached" in decision.raise_message
    assert "cumulative no-reset backoff would reach 310s" in decision.log
    assert "pr-gate-stale-sweep replays this leg" in decision.log


def test_le_repli_cumule_eteint_la_porte_apres_deux_sommeils():
    """Le scenario ENREGISTRE de #26739 : 30 s puis 120 s, puis INCONCLUSIVE."""
    exc = _erreur(RATE_LIMIT_INSTALLATION)
    premiere = pr_gate_wait.quota_retry_timing(
        exc, "installation", 1, now_ts=0.0, deadline=2700.0,
        epoch_ts=EPOCH_DE_RESET_PROCHE, quota_fallback_sleeped=0.0,
    )
    seconde = pr_gate_wait.quota_retry_timing(
        exc, "installation", 2, now_ts=30.0, deadline=2700.0,
        epoch_ts=EPOCH_DE_RESET_PROCHE,
        quota_fallback_sleeped=premiere.quota_fallback_sleeped,
    )
    assert (premiere.wait_sec, seconde.wait_sec) == (30.0, 120.0)
    troisieme = pr_gate_wait.quota_retry_timing(
        exc, "installation", 3, now_ts=150.0, deadline=2700.0,
        epoch_ts=EPOCH_DE_RESET_PROCHE,
        quota_fallback_sleeped=seconde.quota_fallback_sleeped,
    )
    assert troisieme.kind == "inconclusive"
    assert "cumulative" in troisieme.raise_message.lower()


def test_un_reset_annonce_proche_est_attendu_sur_son_echelle():
    """Le reset annonce est un instant EPOCH : il se compare a l'horloge EPOCH."""
    exc = _erreur(RATE_LIMIT_INSTALLATION, reset_epoch=EPOCH_DE_RESET_PROCHE + 60)
    decision = pr_gate_wait.quota_retry_timing(
        exc, "installation", 1, now_ts=0.0, deadline=2700.0,
        epoch_ts=EPOCH_DE_RESET_PROCHE, quota_fallback_sleeped=0.0,
    )
    assert decision.kind == "retry"
    assert decision.wait_sec == 60.0


def test_le_reset_annonce_ne_se_melange_jamais_a_l_horloge_monotonique():
    """#26869 : soustraire l'instant EPOCH d'une lecture MONOTONIQUE mesurait
    ~1,79e9 s pour chaque reset, et rendait la branche « reset proche »
    inatteignable. Les deux echelles ne se melangent jamais."""
    exc = _erreur(RATE_LIMIT_INSTALLATION, reset_epoch=EPOCH_DE_RESET_PROCHE + 60)
    decision = pr_gate_wait.quota_retry_timing(
        exc, "installation", 1, now_ts=1_700_000_000.0,
        deadline=1_700_002_700.0,
        epoch_ts=EPOCH_DE_RESET_PROCHE, quota_fallback_sleeped=0.0,
    )
    assert decision.kind == "retry"
    assert decision.wait_sec == 60.0, (
        "le reset a ete mesure sur l'echelle epoch, jamais sur l'echelle "
        "monotonique"
    )


def test_un_reset_lointain_rend_inconclusive_sans_dormir():
    """Au-dela de 300 s, le runner est relache : le balayage rejouera (#26739)."""
    exc = _erreur(RATE_LIMIT_INSTALLATION, reset_epoch=EPOCH_DE_RESET_LOINTAIN)
    decision = pr_gate_wait.quota_retry_timing(
        exc, "installation", 1, now_ts=0.0, deadline=2700.0,
        epoch_ts=EPOCH_DE_RESET_PROCHE, quota_fallback_sleeped=0.0,
    )
    assert decision.kind == "inconclusive"
    assert decision.family == "installation"
    assert "announced reset 360s away (> 300s)" in decision.log
    assert "replays this leg after the hourly reset" in decision.log
    assert decision.wait_sec == 0.0, "un reset lointain ne se dort pas"


def test_un_reset_annonce_dans_le_passe_prend_le_repli():
    """Un reset deja passe n'est pas un reset : le repli Escalade s'applique."""
    exc = _erreur(RATE_LIMIT_INSTALLATION, reset_epoch=EPOCH_DE_RESET_PROCHE - 60)
    decision = pr_gate_wait.quota_retry_timing(
        exc, "installation", 1, now_ts=0.0, deadline=2700.0,
        epoch_ts=EPOCH_DE_RESET_PROCHE, quota_fallback_sleeped=0.0,
    )
    assert decision.kind == "retry"
    assert decision.wait_sec == 30.0


def test_le_seau_de_l_utilisateur_a_son_propre_nom():
    """Les deux seaux ont un nom distinct dans le message (#30383)."""
    exc = _erreur(RATE_LIMIT_USER)
    decision = pr_gate_wait.quota_retry_timing(
        exc, "user", 1, now_ts=0.0, deadline=2700.0,
        epoch_ts=EPOCH_DE_RESET_PROCHE, quota_fallback_sleeped=0.0,
    )
    assert decision.kind == "retry"
    assert "user-quota 403" in decision.log
    assert "token holder quota" in decision.log
    assert decision.family == "user"


# --- 3. le bruit generique ----------------------------------------------------


def test_le_bruit_generique_garde_la_cadence_du_poll():
    """Seule la signature de quota merite le long repli."""
    exc = _erreur(GENERIC_5XX)
    decision = pr_gate_wait.generic_retry_timing(
        exc, 3, poll_sec=30.0, quota_fallback_sleeped=0.0
    )
    assert decision.kind == "retry"
    assert decision.wait_sec == 30.0
    assert decision.log == (
        f"[pr-gate] transient API error, retry 3/5 in 30s: {GENERIC_5XX}"
    )


def test_une_503_generique_ne_remet_pas_a_zero_le_cumul_du_repli():
    """Le cumul du repli de quota traverse une 503 generique.

    Le cumul mesure ce que le runner a DEJA depense, pas la derniere
    decision : une 503 sans signature de quota est un bruit, pas un
    oubli. La reponse 503 remettait le cumul a zero, ce qui laissait la
    Sequence depasser le plafond cumule de 300 s sans jamais l'atteindre.
    """
    quota = pr_gate_wait.quota_retry_timing(
        _erreur(RATE_LIMIT_INSTALLATION), "installation", 1,
        now_ts=0.0, deadline=2700.0,
        epoch_ts=EPOCH_DE_RESET_PROCHE, quota_fallback_sleeped=0.0,
    )
    assert quota.quota_fallback_sleeped == 30.0

    hiccup = pr_gate_wait.generic_retry_timing(
        _erreur(GENERIC_5XX), 2, poll_sec=30.0,
        quota_fallback_sleeped=quota.quota_fallback_sleeped,
    )
    assert hiccup.quota_fallback_sleeped == 30.0, (
        "une 503 generique ne doit pas effacer le cumul du repli de quota"
    )
    assert hiccup.wait_sec == 30.0, "la cadence du bruit generique ne change pas"


def test_le_cumul_du_repli_survit_a_une_503_intercalee(capsys):
    """L'entrelacement [quota, generique, quota, quota] : meme comportement que sur `main`.

    Le defaut mesure (#30871) : le chemin generique rendait la valeur par
    defaut du cumul (zero), et la boucle relisait ce cumul depuis la
    decision. Une 503 intercalee entre deux 403 de quota effacait donc le
    cumul : la porte dormait 300 s de plus et le message annoncait un
    cumul de 900 s au lieu de 330 s.

    Le comportement attendu (celui de `main` avant l'extraction) : les
    sommeils sont [30 s (quota), 10 s (bruit generique)] et la porte se
    ferme au troisieme echec, sur un cumul de 30 + 300 = 330 s, au-dela du
    plafond de 300 s.
    """
    erreurs = [
        _erreur(RATE_LIMIT_INSTALLATION),
        _erreur(GENERIC_5XX),
        _erreur(RATE_LIMIT_INSTALLATION),
        _erreur(RATE_LIMIT_INSTALLATION),
    ]
    lectures = []
    sommeils = []

    def fetch(_repo, _sha):
        lectures.append(len(lectures) + 1)
        raise erreurs[len(lectures) - 1]

    with pytest.raises(pr_gate.QuotaInconclusive) as capture:
        pr_gate.wait_and_decide(
            "o/r", "sha", "PR gate", timeout_min=45, poll_sec=10,
            settle_polls=2, sleep=sommeils.append, fetch=fetch,
            now=itertools.count(0, 10).__next__,
        )
    journal = capsys.readouterr().out
    assert sommeils == [30.0, 10.0], (
        f"les sommeils doivent rester ceux du comportement de `main`, ils sont {sommeils}"
    )
    assert len(lectures) == 3, (
        f"la porte doit se fermer au troisieme echec, elle a lu {len(lectures)} fois"
    )
    assert "would reach 330s (> 300s cap)" in journal, (
        "le cumul annonce doit etre celui du comportement de `main` (330 s)"
    )
    assert "cumulative no-reset fallback cap reached" in str(capture.value)


# --- 4. l'arbitrage de la re-lecture au deadline -----------------------------


def test_le_deadline_qui_retrouve_un_ensemble_vert_est_un_phantom_fail_recupere():
    """#11751 : la re-lecture retrouve un ensemble vert, le verdict est un PASS."""
    decision = pr_gate_wait.decide_deadline([], [], [JOB_VERTE], canary=None)
    assert decision.kind == "settled"
    assert decision.log == (
        "[pr-gate] settled at deadline: 1 check(s) green "
        "(phantom-FAIL recovered, #11751)"
    )


def test_le_deadline_laisse_tirer_le_canari_de_livraison():
    """Regle 8 : un bouquet vide n'est jamais un PASS."""
    canary = (
        1,
        "FAIL -- platform did not deliver: no always-on check observed "
        "(expected one of: Scripts Tests (CPU) (1)). A settled set with none "
        "of the always-on workflows means CI was never created for this PR "
        "(#9858).",
    )
    decision = pr_gate_wait.decide_deadline([], [], [], canary=canary)
    assert decision.kind == "canary"
    assert decision.canary == canary
    assert decision.log == f"[pr-gate] {canary[1]}"


def test_le_deadline_qui_voit_un_rouge_le_nomme():
    """Un rouge observe par la re-lecture est un echec, pas une attente."""
    decision = pr_gate_wait.decide_deadline(
        [], [f"{JOB_ROUGE} (failure)"], [JOB_VERTE], canary=None
    )
    assert decision.kind == "red"


def test_le_deadline_qui_attend_encore_rend_un_starve():
    """Encore pending au deadline : l'etat est inconnu, donc pas un PASS."""
    decision = pr_gate_wait.decide_deadline(
        [f"{JOB_VERTE} [in_progress/]"], [], [], canary=None
    )
    assert decision.kind == "starved"
    assert decision.log == ""


# --- 5. la stabilisation et la file saturee ------------------------------------


def test_le_plancher_de_stabilisation_exige_des_polls_consecutifs():
    """Un seul poll muet ne suffit pas : un workflow vient d'etre cree."""
    assert pr_gate_wait.advance_quiet_streak([JOB_VERTE], 0, 2) == (0, False)
    assert pr_gate_wait.advance_quiet_streak([], 0, 2) == (1, False)
    assert pr_gate_wait.advance_quiet_streak([], 1, 2) == (2, True)


def test_un_constituant_en_attente_remet_la_serie_a_zero():
    """Un retour du pending casse la serie muette."""
    assert pr_gate_wait.advance_quiet_streak([JOB_VERTE], 1, 2) == (0, False)


def test_le_compteur_de_file_saturee_advance_ou_se_remet_a_zero():
    """Un runner qui prend un job remet le compteur a zero (#13363)."""
    assert pr_gate_wait.advance_all_queued_streak(0, True) == 1
    assert pr_gate_wait.advance_all_queued_streak(3, True) == 4
    assert pr_gate_wait.advance_all_queued_streak(3, False) == 0


# --- 6. les messages : le contrat de la chaine --------------------------------


def test_le_message_de_tenue_nomme_les_constituants():
    """Le selecteur de titre du balayage relit ces lignes : les octets sont
    un contrat, pas un decor."""
    message = pr_gate_wait.holding_message(["A", "B"])
    assert message == (
        "[pr-gate] holding: 2 cancelled check(s) whose replacement run "
        "already exists -- waiting for its check-run: A, B"
    )
    assert message.endswith(", B")


def test_le_message_de_tenue_tranche_la_liste():
    """Au-dela de six noms, la ligne tronque -- elle reste lisible dans un log."""
    message = pr_gate_wait.holding_message([f"job-{i}" for i in range(8)])
    assert "job-0, job-1, job-2, job-3, job-4, job-5 ..." in message
    assert "job-6" not in message


def test_les_constituants_supersedes_rejoignent_l_attente():
    """Le reunion est un ensemble trie : l'ordre ne depend pas de l'arrivee."""
    assert pr_gate_wait.join_pending(["b", "a"], ["c"]) == ["a", "b", "c"]
    assert pr_gate_wait.join_pending(["a"], ["a"]) == ["a"]


def test_les_messages_de_settlement_et_d_attente_nombrent_les_constituants():
    assert pr_gate_wait.settled_message(3) == "[pr-gate] settled: 3 check(s) green"
    assert pr_gate_wait.waiting_message(["a", "b"]) == (
        "[pr-gate] waiting on 2 check(s): a, b"
    )


def test_le_verdict_de_file_saturee_commence_par_starved():
    """Le jeton compte : l'auto-annulation de `main` et le remede du
    balayage s'appliquent sur ce verdict, inchange."""
    verdict = pr_gate_wait.starved_pool_verdict(["A", "B"])
    assert verdict.startswith("STARVED -- ")
    assert "pool saturated" in verdict
    assert "A, B" in verdict
    assert pr_gate_wait.starved_pool_message(3) == (
        "[pr-gate] every pending constituent queued with no runner for 3 "
        "poll(s) -- early STARVED instead of polling a parked queue (#13363)"
    )


# --- 7. le round-trip avec l'organe ------------------------------------------


@pytest.mark.parametrize(
    "signature,family,kind",
    [
        (RATE_LIMIT_INSTALLATION, "installation", "quota-installation"),
        (RATE_LIMIT_USER, "user", "quota-user"),
    ],
)
def test_le_message_du_module_est_relu_par_le_lecteur_de_l_organe(
    signature, family, kind
):
    """Le format est ecrit une fois et relu par l'organe : les deux doivent
    se reconnaitre (#26542, #30383)."""
    exc = _erreur(signature)
    message = pr_gate_wait.quota_inconclusive_message(exc, 6, family)
    parsed = pr_gate.parse_inconclusive_message(f"INCONCLUSIVE -- {message}")
    assert parsed is not None
    assert parsed["kind"] == kind


def test_le_message_de_borne_est_le_meme_par_les_deux_organes():
    """L'alias de l'organe et le module rendent le MEME texte."""
    exc = _erreur(RATE_LIMIT_INSTALLATION)
    assert (
        pr_gate._quota_inconclusive_message(exc, 6)
        == pr_gate_wait.quota_inconclusive_message(exc, 6)
    )


def test_le_plafond_de_tentatives_est_le_meme_des_deux_cotes():
    """La borne est definie UNE fois : l'organe la re-exporte."""
    assert (
        pr_gate.MAX_CONSECUTIVE_TRANSIENT_RETRIES
        == pr_gate_wait.MAX_CONSECUTIVE_TRANSIENT_RETRIES
    )


# --- 8. le module ne parle a personne ------------------------------------------


def test_le_module_de_decision_ne_parle_a_ni_reseau_ni_horloge_ni_journal():
    """Un module de decision pur n'importe ni le reseau, ni l'horloge, ni le
    systeme de fichiers, et n'appelle ni le journal ni la sortie : c'est ce
    qui permet de le tester hors ligne, sur des fixtures enregistrees.

    La lecture se fait sur l'ARBRE SYNTAXTIQUE, pas sur le texte : la
    docstring du module parle de `time.sleep` pour dire ce que le module ne
    fait PAS, et un tri par motif la confondrait avec un appel reel.
    """
    source = (REPO_ROOT / "scripts" / "ci" / "pr_gate_wait.py").read_text(
        encoding="utf-8"
    )
    arbre = ast.parse(source)
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "datetime",
        "os", "sys", "shutil", "pathlib",
    }
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module de decision n'importe pas {alias.name}"
                )
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                f"le module de decision n'importe pas {noeud.module}"
            )
    appels_interdits = {"print", "sleep", "exit", "open", "read_text"}
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"le module de decision n'appelle pas {nom}()"
            )


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
