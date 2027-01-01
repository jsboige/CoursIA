"""Contrats du lecteur machine pour le message DWELL du PR gate (#35736)."""

from datetime import datetime, timedelta, timezone
from pathlib import Path
import sys

CI = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CI))
sys.path.insert(0, str(CI.parent))

import merge_dwell_decision  # noqa: E402
import pr_gate  # noqa: E402
import pr_gate_main  # noqa: E402
import pr_gate_red_classify as organ  # noqa: E402


JOURNAL_DWELL_REEL = """2026-12-16T02:59:55.1778309Z ##[error][pr-gate] DWELL -- tete du 2026-12-16T02:17:38Z, 42 min -- plancher 120 min, reste 78 min ; ecoule a 2026-12-16T05:07:00Z. Rien a corriger dans le code : cette jambe est un minuteur. NE PAS ATTENDRE -- enchainer un autre grain ; c'est la candidate qui attend, pas la lane. Passe cette heure, la jambe se re-agrege au balayage suivant (pr-gate-stale-sweep.yml ; cadence MESUREE 2 h 33 - 5 h 18 entre tirs, pas horaire malgre son cron '7 * * * *' -- #15197), ou tout de suite en la rejouant soi-meme (`gh run rerun <run_id> --job <job_id>`). Urgence (main rouge) : poser le label `merge-dwell-waived` sur la PR.
"""


def _journal_dwell_emis():
    """Le journal du DWELL, tel que le gate l'ecrit aujourd'hui."""
    committed_at = datetime(2026, 12, 16, 2, 17, 38, tzinfo=timezone.utc)
    now = committed_at + timedelta(minutes=42)
    ok, reste, dwell_msg = merge_dwell_decision.evaluate(committed_at, now, 120)
    assert not ok, "le plancher n'est pas ecoule : le cas n'est pas un DWELL"
    assert reste == 78
    detail = pr_gate_main.dwell_attente_detail(dwell_msg, "2026-12-16T05:07:00Z")
    return "##[error][pr-gate] " + pr_gate.VERDICT_FORMS["dwell"] + detail


def test_le_dwell_attente_emis_est_toujours_lu():
    """Le message reellement emis doit rester lisible par le lecteur.

    Regression : le prefixe d'attente s'intercale entre la FORME et la
    clause, et `parse_dwell` rendait None -- les outils qui expliquent un
    rouge ne reconnaissaient plus une simple attente.
    """
    dwell = organ.parse_dwell(_journal_dwell_emis())
    assert dwell is not None
    assert dwell["head"] == "2026-12-16T02:17:38Z"
    assert dwell["age"] == 42
    assert dwell["floor"] == 120
    assert dwell["rest"] == 78


def test_l_attente_et_l_ancien_texte_donnent_les_memes_chiffres():
    """Les deux formes se lisent pareil : l'attente ne perd pas le minuteur.

    `JOURNAL_DWELL_REEL` est le journal VERBATIM du 16/12, ecrit avant
    #35729 (forme sans prefixe) ; il doit rester lisible.
    """
    assert organ.parse_dwell(_journal_dwell_emis()) == organ.parse_dwell(
        JOURNAL_DWELL_REEL
    )
