"""Tests du rouge porte par un **PAS** de workflow (pas par un test).

Le trou mesure le 2026-12-18 sur #32802 (tete `eeac7df639`) : les trois
jambes « Scripts Tests (CPU) » sont rouges au pas « Recensement des lectures
hors filtre (#31204) » -- un script qui sort en 1, pas un test pytest. Un
organe limite aux identifiants de test y reste **muet** : il rendait « aucun
test ni check en echec releve sur les jambes rouges de la PR », et le rouge
disparaitait du verdict. Trois lanes ont rediagnostique le meme run a la
main le 18/12 (#32802, #32811, #32812).

Ce fichier est **neuf** : le fichier de tests voisin
(`scripts/ci/tests/test_classify_pr_gate_red.py`) etait a 789 lignes, sur le
plafond des scripts neufs (800 lignes, `scripts/tests/test_script_size_ratchet.py`).

Le CONTROLE NEGATIF compte autant que le positif : un pas `skipped` ou
`neutral` ne doit jamais etre rendu comme un rouge, et une charge utile
illisible ne doit jamais se lire comme « pas de pas rouge ».
"""

import pathlib
import sys


HERE = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE))

import pr_gate_red_classify as pur  # noqa: E402
import pr_gate_red_jobs as jobs  # noqa: E402


#: La charge utile reelle du job 154969919036 (run 50246072312, #32802),
#: releve le 2026-12-18 : `GET /repos/jsboige/CoursIA/actions/jobs/154969919036`.
CHARGE_UTILE_REELLE = {
    "id": 154969919036,
    "name": "Scripts Tests (CPU) (1)",
    "conclusion": "failure",
    "steps": [
        {"number": 23, "name": "Configurer Python", "conclusion": "success"},
        {
            "number": 24,
            "name": "Recensement des lectures hors filtre (#31204)",
            "conclusion": "failure",
        },
        {"number": 47, "name": "Post Run actions/setup-python@v5", "conclusion": "skipped"},
    ],
}

#: Le check-run de la meme jambe, tel que l'organe le replie.
LEG_REELLE = {
    "details_url": (
        "https://github.com/jsboige/CoursIA/actions/runs/50246072312/job/154969919036"
    ),
    "conclusion": "failure",
}


def test_le_pas_rouge_est_lu_dans_la_charge_utile_du_job():
    steps = pur.failing_steps(CHARGE_UTILE_REELLE)
    assert steps == [
        {
            "number": 24,
            "name": "Recensement des lectures hors filtre (#31204)",
            "conclusion": "failure",
        }
    ]


def test_un_pas_skipped_nest_pas_un_pas_rouge():
    """Un pas `skipped` est normal (etape conditionnelle) : il n'est pas rendu."""
    charge = {
        "steps": [
            {"number": 1, "name": "Post Run actions/setup-python@v5", "conclusion": "skipped"},
            {"number": 2, "name": "Un pas neutre", "conclusion": "neutral"},
        ]
    }
    assert pur.failing_steps(charge) == []


def test_un_pas_coupe_est_rendu_mais_pas_comme_un_echec():
    """Un pas `cancelled` est une coupe : le rendu le dit, il ne le cache pas."""
    steps = pur.failing_steps({"steps": [{"number": 5, "name": "Un pas coupe", "conclusion": "cancelled"}]})
    assert [step["conclusion"] for step in steps] == ["cancelled"]


def test_une_charge_utile_sans_pas_ne_rend_rien():
    assert pur.failing_steps({}) == []
    assert pur.failing_steps({"steps": "pas une liste"}) == []


def test_le_verdict_des_pas_nomme_le_pas_qui_a_echoue():
    """Le rouge porte par un pas sort en `etape_de_jeu`, avec son nom.

    C'est le coeur du correctif : sans cette ligne, le rouge disparait du
    verdict de l'organe.
    """
    rows = pur.classify_steps(
        [{"name": "Scripts Tests (CPU) (1)", "steps": pur.failing_steps(CHARGE_UTILE_REELLE)}],
        base_green=True,
    )
    assert len(rows) == 1
    row = rows[0]
    assert row["verdict"] == pur.VERDICT_ETAPE
    assert row["kind"] == "etape"
    assert "Recensement des lectures hors filtre (#31204)" in row["test"]
    assert "pas 24" in row["test"]
    # La base verte oriente le remede : mettre a jour la base avant de
    # chercher un defaut dans le diff.
    assert "update-branch" in row["raison"]


def test_une_base_muette_ne_promet_pas_le_remede_de_la_base_verte():
    rows = pur.classify_steps(
        [{"name": "Scripts Tests (CPU) (1)", "steps": pur.failing_steps(CHARGE_UTILE_REELLE)}],
        base_green=False,
    )
    assert rows[0]["verdict"] == pur.VERDICT_ETAPE
    assert "update-branch" not in rows[0]["raison"]


def test_un_pas_coupe_donne_le_verdict_d_infra():
    rows = pur.classify_steps(
        [{"name": "PR gate", "steps": [{"number": 3, "name": "Aggregate check verdicts", "conclusion": "cancelled"}]}],
        base_green=False,
    )
    assert rows[0]["verdict"] == pur.VERDICT_INFRA
    assert "COUPE" in rows[0]["raison"]


def test_une_jambe_sans_pas_rouge_ne_rend_aucune_ligne():
    rows = pur.classify_steps(
        [{"name": "Scripts Tests (CPU) (1)", "steps": []}], base_green=True
    )
    assert rows == []


def test_collect_red_legs_porte_les_pas_de_la_jambe():
    """La lecture des jambes range les pas rouges dans la ligne du job."""
    lectures = {"log": "", "payload": CHARGE_UTILE_REELLE}

    def read_job_log(job_id):
        return lectures["log"]

    def read_job_payload(job_id):
        return lectures["payload"]

    pr_tests, pr_jobs, pr_checks = jobs.collect_red_legs(
        {"Scripts Tests (CPU) (1)": LEG_REELLE}, read_job_log, read_job_payload
    )
    assert pr_tests == []
    assert pr_checks["failing"] == []
    assert len(pr_jobs) == 1
    job = pr_jobs[0]
    assert job["name"] == "Scripts Tests (CPU) (1)"
    assert job["job_id"] == 154969919036
    assert job["run_id"] == 50246072312
    assert job["steps"] == pur.failing_steps(CHARGE_UTILE_REELLE)
    # Le verdict nomme alors le pas.
    rows = pur.classify_steps(pr_jobs, base_green=True)
    assert rows and rows[0]["verdict"] == pur.VERDICT_ETAPE


def test_une_charge_utile_illisible_ne_vaut_pas_pas_de_pas_rouge():
    """La lecture perdue est DECLAREE : elle ne se lit pas comme « pas de pas »."""
    def read_job_log(job_id):
        return ""

    def read_job_payload(job_id):
        raise RuntimeError("job 154969919036 : charge utile indisponible")

    _tests, pr_jobs, _checks = jobs.collect_red_legs(
        {"Scripts Tests (CPU) (1)": LEG_REELLE}, read_job_log, read_job_payload
    )
    job = pr_jobs[0]
    assert job["steps"] == []
    assert job["journal_illisible"] is True
    assert "charge utile indisponible" in job["raison_illisible"]


def test_le_compte_par_verdict_connait_le_verdict_des_pas():
    counts = pur.summarize(
        [
            {"verdict": pur.VERDICT_ETAPE},
            {"verdict": pur.VERDICT_ETAPE},
            {"verdict": pur.VERDICT_INFRA},
        ]
    )
    assert counts[pur.VERDICT_ETAPE] == 2
    assert counts[pur.VERDICT_INFRA] == 1


# --------------------------------------------------------------------------
# La jambe ANNULEE (le gate s'annule lui-meme a la famine)
# --------------------------------------------------------------------------
#: Le journal reel du `PR gate` annule (run 50282334375, PR #32549), releve le
#: 2026-12-18 : la conclusion est `cancelled`, et le gate dit pourquoi.
JOURNAL_GATE_ANNULE = """2026-12-18T11:10:28.1234567Z ##[error]Process completed with exit code 1.
2026-12-18T11:10:28.2000000Z [pr-gate] STARVED -- constituents still pending, nothing red; cancelling own run 155091480838 so the leg concludes CANCELLED, not FAILURE (#13510/#27768). The PR stays blocked; pr-gate-stale-sweep will re-aggregate.
"""


def test_le_marqueur_de_famine_est_dans_le_journal_du_gate():
    assert pur.parse_starved(JOURNAL_GATE_ANNULE) is True
    assert pur.parse_starved("rien a signaler ici") is False
    assert pur.parse_starved("") is False


def test_une_jambe_annulee_par_famine_est_nommee_sans_etre_un_rouge():
    row = pur.classify_cancelled("PR gate", JOURNAL_GATE_ANNULE)
    assert row["verdict"] == pur.VERDICT_INFRA
    assert row["kind"] == "legende"
    assert "ANNULEE par le gate lui-meme" in row["raison"]
    assert "STARVED" in row["raison"]
    # Le remede ne dit pas de relancer le gate : il relit le meme check-run.
    assert "NE PAS relancer le gate" in row["remede"]


def test_une_annulation_sans_marqueur_ne_prete_pas_de_cause():
    """Sans le marqueur du gate, l'annulation reste une annulation."""
    row = pur.classify_cancelled("PR gate", "2026-12-18T11:10:28Z ##[error]exit 1")
    assert row["verdict"] == pur.VERDICT_INFRA
    assert "ne porte pas le marqueur de famine" in row["raison"]
    assert "STARVED" in row["raison"]


def test_collect_cancelled_logs_lit_le_journal_de_la_jambe_annulee():
    logs = {"155091480838": JOURNAL_GATE_ANNULE}

    def read_job_log(job_id):
        return logs[str(job_id)]

    rows = jobs.collect_cancelled_logs(
        {
            "PR gate": {
                "details_url": (
                    "https://github.com/jsboige/CoursIA/actions/runs/50282334375"
                    "/job/155091480838"
                )
            }
        },
        read_job_log,
    )
    assert len(rows) == 1
    assert rows[0]["name"] == "PR gate"
    assert rows[0]["job_id"] == 155091480838
    assert pur.parse_starved(rows[0]["log"]) is True
    assert rows[0]["journal_illisible"] is False


def test_un_journal_illisible_est_declare_et_ne_vaut_pas_cause():
    def read_job_log(job_id):
        raise RuntimeError("journal indisponible")

    rows = jobs.collect_cancelled_logs(
        {
            "PR gate": {
                "details_url": (
                    "https://github.com/jsboige/CoursIA/actions/runs/1/job/2"
                )
            }
        },
        read_job_log,
    )
    assert rows[0]["journal_illisible"] is True
    assert pur.parse_starved(rows[0]["log"]) is False
    # Une annulation dont le journal est muet reste une annulation : on ne
    # lui prête pas la cause de la famine.
    row = pur.classify_cancelled(rows[0]["name"], rows[0]["log"])
    assert row["verdict"] == pur.VERDICT_INFRA
    assert "STARVED" in row["raison"]

