"""Temoin du module de SELECTION de la base : ``scripts/ci/pr_gate_red_base.py``.

Ce module porte la partie *pure* de l'organe
``scripts/ci/classify_pr_gate_red.py`` : le choix du run de base de reference
(les candidats, leur ordre, les exclusions), la raison pour laquelle une
base muette ne dit rien, et le balayage qui va chercher un run **lisible**.

Aucune lecture n'est reelle ici : le module recoit ses lectures d'un
collaborateur **maquete** (`_gh_json`, `run_evidence`), il ne parle jamais a
`gh` lui-meme. Le temoin verifie donc :

- la **raison** du silence : « je n'ai pas pu lire » et « il n'y avait rien »
  sont deux phrases distinctes, et le verdict rendu ne couvre pas une
  lecture perdue ;
- la **selection** : les rouges d'abord, les verts ensuite, chaque groupe
  **borne** a MAX_BASE_RUNS, le plus recent d'abord dans chaque groupe ;
- les **exclusions** : `before`, `exclude_run_id`, `exclude_head_sha` ;
- le **balayage** : la fenetre couvre les DEUX groupes -- un vert lisible
  doit rester atteignable derriere des rouges morts (mesure du 2026-12-17 :
  52 rouges morts pour 15 verts lisibles).

Run: python -m pytest scripts/tests/test_pr_gate_red_base.py -q
"""
from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPTS_DIR = HERE.parent
CI_DIR = SCRIPTS_DIR / "ci"
MODULE_PATH = CI_DIR / "pr_gate_red_base.py"

if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))


def _load_module():
    spec = importlib.util.spec_from_file_location("pr_gate_red_base_witness", MODULE_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


mod = _load_module()

MAX = mod.MAX_BASE_RUNS


# --------------------------------------------------------------------------
# Collaborateurs maquettes
# --------------------------------------------------------------------------
class Lectures:
    """Collaborateur de lectures : aucune sortie de `gh` ici.

    `_payload` est la charge utile rendue par l'API des runs ;
    `run_evidence` rend une preuve **par run**, et `errors` porte la raison
    des lectures impossibles.
    """

    REPO = "jsboige/CoursIA"

    def __init__(self, payload=None, evidences=None):
        self.payload = payload if payload is not None else {"workflow_runs": []}
        self.evidences = evidences or {}
        self.calls = []
        self.evidence_calls = []
        self.base_runs_kwargs = {}

    def _gh_json(self, args):
        self.calls.append(list(args))
        return self.payload

    def base_runs_for(self, workflow_path, base_branch, before=None,
                      exclude_run_id=None, exclude_head_sha=None):
        self.base_runs_kwargs = {
            "before": before,
            "exclude_run_id": exclude_run_id,
            "exclude_head_sha": exclude_head_sha,
        }
        return mod.base_runs_for(
            self,
            workflow_path,
            base_branch,
            before=before,
            exclude_run_id=exclude_run_id,
            exclude_head_sha=exclude_head_sha,
        )

    def run_evidence(self, run_id, errors=None):
        self.evidence_calls.append(run_id)
        found = self.evidences.get(run_id)
        if found is None:
            if errors is not None:
                errors.append(f"journal du run {run_id} illisible")
            return (set(), False, {"failing": 0, "timed_out": 0, "other": 0})
        return found


def run(run_id, created_at, conclusion="success", status="completed", head_sha="sha"):
    return {
        "id": run_id,
        "created_at": created_at,
        "conclusion": conclusion,
        "status": status,
        "head_sha": head_sha,
    }


def payload_of(*runs):
    return {"workflow_runs": list(runs)}


# --------------------------------------------------------------------------
# La raison du silence
# --------------------------------------------------------------------------
def test_la_raison_sans_erreur_dit_qu_aucun_verdict_n_est_exploitable():
    assert mod.base_reason([]) == "aucun verdict exploitable dans les runs candidats"


def test_la_raison_sans_erreur_et_sans_verdict_nomme_les_lectures_perdues():
    raison = mod.base_reason(["journal A illisible", "journal B absent"])
    assert raison.startswith("aucun journal de la base lisible : ")
    assert "journal A illisible" in raison and "journal B absent" in raison


def test_un_verdict_rendu_ne_couvre_pas_la_lecture_perdue():
    raison = mod.base_reason(["journal A illisible"], True)
    assert "son silence ne vaut pas absence d'echec" in raison
    assert "journal A illisible" in raison


def test_les_deux_silences_ne_se_confondent_pas():
    sans_verdict = mod.base_reason(["journal A illisible"], False)
    avec_verdict = mod.base_reason(["journal A illisible"], True)
    assert sans_verdict != avec_verdict


# --------------------------------------------------------------------------
# La selection des candidats
# --------------------------------------------------------------------------
def test_une_charge_inutile_ne_rend_aucun_candidat():
    lectures = Lectures(payload=["pas", "une", "charge", "utile"])
    assert mod.base_runs_for(lectures, "pr-gate.yml", "main") == []


def test_la_lecture_interroge_le_workflow_et_la_branche_demandes():
    lectures = Lectures()
    mod.base_runs_for(lectures, "pr-gate.yml", "main")
    assert lectures.calls == [[
        "repos/jsboige/CoursIA/actions/workflows/pr-gate.yml/runs"
        "?branch=main&per_page=100"
    ]]


def test_un_run_non_termine_est_ecarte():
    lectures = Lectures(payload=payload_of(
        run(1, "2026-12-01T00:00:00Z", status="in_progress"),
        run(2, "2026-12-02T00:00:00Z", status="queued"),
    ))
    assert mod.base_runs_for(lectures, "pr-gate.yml", "main") == []


def test_une_annulation_est_ecartee_car_elle_n_est_ni_rouge_ni_verte():
    lectures = Lectures(payload=payload_of(
        run(1, "2026-12-01T00:00:00Z", conclusion="cancelled"),
        run(2, "2026-12-02T00:00:00Z", conclusion="skipped"),
    ))
    assert mod.base_runs_for(lectures, "pr-gate.yml", "main") == [2]


def test_les_rouges_viennent_avant_les_verts():
    lectures = Lectures(payload=payload_of(
        run(10, "2026-12-05T00:00:00Z", conclusion="success"),
        run(20, "2026-12-04T00:00:00Z", conclusion="failure"),
    ))
    assert mod.base_runs_for(lectures, "pr-gate.yml", "main") == [20, 10]


def test_l_ordre_est_le_plus_recent_dans_chaque_groupe_independant_de_l_api():
    lectures = Lectures(payload=payload_of(
        run(11, "2026-12-01T00:00:00Z", conclusion="failure"),
        run(12, "2026-12-03T00:00:00Z", conclusion="failure"),
        run(13, "2026-12-02T00:00:00Z", conclusion="failure"),
    ))
    assert mod.base_runs_for(lectures, "pr-gate.yml", "main") == [12, 13, 11]


def test_le_timed_out_est_un_rouge():
    lectures = Lectures(payload=payload_of(
        run(30, "2026-12-01T00:00:00Z", conclusion="timed_out"),
        run(31, "2026-12-01T00:00:00Z", conclusion="success"),
    ))
    assert mod.base_runs_for(lectures, "pr-gate.yml", "main") == [30, 31]


def test_avant_ne_garde_que_les_runs_strictement_anterieurs():
    lectures = Lectures(payload=payload_of(
        run(40, "2026-12-01T00:00:00Z"),
        run(41, "2026-12-02T00:00:00Z"),
    ))
    assert mod.base_runs_for(lectures, "pr-gate.yml", "main",
                             before="2026-12-02T00:00:00Z") == [40]


def test_le_run_analyse_est_exclu_par_son_identifiant():
    lectures = Lectures(payload=payload_of(
        run(50, "2026-12-01T00:00:00Z"),
        run(51, "2026-12-02T00:00:00Z"),
    ))
    assert mod.base_runs_for(lectures, "pr-gate.yml", "main",
                             exclude_run_id=51) == [50]


def test_les_runs_de_la_meme_tete_sont_exclus():
    lectures = Lectures(payload=payload_of(
        run(60, "2026-12-01T00:00:00Z", head_sha="aaa"),
        run(61, "2026-12-02T00:00:00Z", head_sha="bbb"),
    ))
    assert mod.base_runs_for(lectures, "pr-gate.yml", "main",
                             exclude_head_sha="bbb") == [60]


# --------------------------------------------------------------------------
# La borne par groupe -- le defaut que le module corrige
# --------------------------------------------------------------------------
def test_la_borne_est_par_groupe_les_rouges_ne_douffent_pas_les_verts():
    runs = [run(100 + i, f"2026-12-{i + 1:02d}T00:00:00Z", conclusion="failure")
            for i in range(MAX + 2)]
    runs += [run(200 + i, f"2026-11-{i + 1:02d}T00:00:00Z", conclusion="success")
             for i in range(2)]
    lectures = Lectures(payload=payload_of(*runs))
    candidats = mod.base_runs_for(lectures, "pr-gate.yml", "main")
    rouges = [r for r in candidats if r < 200]
    verts = [r for r in candidats if r >= 200]
    # Les deux verts sont **atteignables** : ils ne sont pas etouffes par les
    # rouges, qui sont bornes dans le premier groupe.
    assert len(verts) == 2
    assert len(rouges) == MAX + 2
    # ... et les verts apparaissent AVANT le debordement des rouges.
    assert candidats.index(verts[0]) < candidats.index(rouges[MAX])


def test_la_borne_par_groupe_ne_pas_perdu_de_candidats():
    runs = [run(300 + i, f"2026-12-{i + 1:02d}T00:00:00Z", conclusion="failure")
            for i in range(MAX + 2)]
    lectures = Lectures(payload=payload_of(*runs))
    candidats = mod.base_runs_for(lectures, "pr-gate.yml", "main")
    assert len(candidats) == MAX + 2


def test_le_premier_candidat_est_le_run_de_base():
    lectures = Lectures(payload=payload_of(
        run(70, "2026-12-01T00:00:00Z", conclusion="failure"),
        run(71, "2026-12-02T00:00:00Z", conclusion="success"),
    ))
    assert mod.base_run_for(lectures, "pr-gate.yml", "main") == 70


def test_sans_candidat_le_run_de_base_est_none():
    lectures = Lectures()
    assert mod.base_run_for(lectures, "pr-gate.yml", "main") is None


# --------------------------------------------------------------------------
# Le balayage du run lisible
# --------------------------------------------------------------------------
def test_le_balayage_choisit_le_premier_candidat_lisible():
    lectures = Lectures(
        payload=payload_of(
            run(80, "2026-12-02T00:00:00Z", conclusion="failure"),
            run(81, "2026-12-01T00:00:00Z", conclusion="success"),
        ),
        evidences={81: ({"test_x"}, True, {"failing": 1, "timed_out": 0})},
    )
    preuves, run_id, essayes = mod.pick_base_run(lectures, "pr-gate.yml", "main")
    assert run_id == 81
    assert preuves[0] == {"test_x"}
    assert preuves[1] is True
    assert essayes == [80, 81]


def test_un_candidat_avec_un_echec_de_check_est_lisible():
    lectures = Lectures(
        payload=payload_of(run(90, "2026-12-01T00:00:00Z")),
        evidences={90: (set(), False, {"failing": 2, "timed_out": 0})},
    )
    preuves, run_id, _ = mod.pick_base_run(lectures, "pr-gate.yml", "main")
    assert run_id == 90
    assert preuves[2]["failing"] == 2


def test_sans_candidat_lisible_le_balayage_rend_rien_et_dit_ce_qu_il_a_essaye():
    lectures = Lectures(payload=payload_of(
        run(95, "2026-12-01T00:00:00Z"),
        run(96, "2026-12-02T00:00:00Z"),
    ))
    preuves, run_id, essayes = mod.pick_base_run(lectures, "pr-gate.yml", "main")
    assert preuves is None and run_id is None
    assert essayes == [96, 95]


def test_la_raison_du_silence_est_recuee_dans_les_erreurs():
    lectures = Lectures(payload=payload_of(run(97, "2026-12-01T00:00:00Z")))
    erreurs: list[str] = []
    mod.pick_base_run(lectures, "pr-gate.yml", "main", errors=erreurs)
    assert erreurs and "97" in erreurs[0]
    # La raison produite par le module dit « je n'ai pas pu lire », jamais
    # « il n'y avait rien ».
    assert mod.base_reason(erreurs).startswith("aucun journal de la base lisible : ")


def test_la_fenetre_du_balayage_couvre_les_deux_groupes():
    """Un vert lisible reste atteignable derriere MAX rouges morts.

    Mesure du 2026-12-17 : sur `perimeter-review-guard.yml`, `main` portait
    52 runs rouges (tous morts) et 15 verts (dont celui du 15/12 se lit). Un
    balayage arrete au quatrieme candidat rendait « base absente » la ou un
    vert lisible permet de trancher.
    """
    runs = [run(400 + i, f"2026-12-{i + 1:02d}T00:00:00Z", conclusion="failure")
            for i in range(MAX + 1)]
    runs.append(run(500, "2026-11-15T00:00:00Z", conclusion="success"))
    lectures = Lectures(
        payload=payload_of(*runs),
        evidences={500: ({"test_y"}, True, {"failing": 1, "timed_out": 0})},
    )
    preuves, run_id, essayes = mod.pick_base_run(lectures, "pr-gate.yml", "main")
    assert run_id == 500
    assert preuves[0] == {"test_y"}
    assert len(essayes) > MAX


def test_le_balayage_transmet_les_exclusions_a_la_selection():
    lectures = Lectures(payload=payload_of(
        run(600, "2026-12-01T00:00:00Z"),
        run(601, "2026-12-02T00:00:00Z"),
    ))
    mod.pick_base_run(
        lectures,
        "pr-gate.yml",
        "main",
        before="2026-12-03T00:00:00Z",
        exclude_run_id=601,
        exclude_head_sha="sha",
    )
    assert lectures.base_runs_kwargs == {
        "before": "2026-12-03T00:00:00Z",
        "exclude_run_id": 601,
        "exclude_head_sha": "sha",
    }


def test_les_exclusions_par_le_balayage_effectivement_retiennent_le_candidat():
    lectures = Lectures(
        payload=payload_of(
            run(700, "2026-12-01T00:00:00Z", head_sha="aaa"),
            run(701, "2026-12-02T00:00:00Z", head_sha="bbb"),
        ),
        evidences={700: ({"test_z"}, True, {"failing": 1, "timed_out": 0})},
    )
    _, run_id, _ = mod.pick_base_run(lectures, "pr-gate.yml", "main",
                                     exclude_head_sha="bbb")
    assert run_id == 700
