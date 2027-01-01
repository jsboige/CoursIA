"""Le chemin court de la sentinelle `main-red` (#25510).

La sentinelle remontee l'historique de `main` jusqu'au dernier commit qui
porte un VERDICT DE CODE, en lisant les check-runs de chaque commit. Quand
la fenetre est pleine de commits dont le run a ete annule AVANT de demarrer
(concurrence du workflow), cette lecture coute une requete par commit --
~200 requetes par passage, mesure du 31/12.

Le listing des runs repond a la meme question en une lecture par page. Ces
tests prouvent trois choses :

1. le listing se lit, se groupe par commit, et dit ce qu'il a COUVERT ;
2. l'ecart n'est prononce que sur un commit couvert, et jamais quand un run
   porte une conclusion de CODE (le fail-OPEN serait un rouge passe) ;
3. branche dans l'organe, le nombre de lectures de check-runs TOMBE, sans
   que le verdict change.

Aucun reseau, aucun `gh` reel : tout passe par un runner scripte.
"""

import importlib.util
import json
import sys
from pathlib import Path
from types import SimpleNamespace

import main_red_runs

HERE = Path(__file__).resolve().parent
MERGE_READY_PATH = HERE.parent / "coordination" / "merge_ready.py"
_spec = importlib.util.spec_from_file_location(
    "merge_ready_sentinelle_under_test", MERGE_READY_PATH
)
mr = importlib.util.module_from_spec(_spec)
sys.modules["merge_ready_sentinelle_under_test"] = mr
_spec.loader.exec_module(mr)

#: Quatre commits de `main`, du plus recent au plus ancien.
SHAS = ["a" * 40, "b" * 40, "c" * 40, "d" * 40]


def _run(sha, conclusion, status="completed"):
    return {"sha": sha, "conclusion": conclusion, "status": status}


def _check_run(conclusion: str, status: str = "completed", name: str = "Scripts Tests (CPU)") -> str:
    return json.dumps(
        {"name": name, "conclusion": conclusion, "status": status,
         "started_at": "2026-12-31T03:00:00Z", "id": 1,
         "output": {"summary": ""}, "details_url": ""}
    )


class FauxRunner:
    """Runner scripte : sert le listing des runs et les check-runs."""

    def __init__(self, pages=None, checks=None, *, rc_runs=0, history=None):
        self.pages = pages or {}
        self.checks = checks or {}
        self.rc_runs = rc_runs
        self.history = list(history if history is not None else SHAS)
        self.appels = []

    def run(self, cmd, env=None):
        self.appels.append(list(cmd))
        chemin = cmd[2] if len(cmd) > 2 else ""
        if "commits?sha=main" in chemin:
            return SimpleNamespace(returncode=0, stdout="\n".join(self.history), stderr="")
        if "/actions/workflows/" in chemin:
            if self.rc_runs:
                return SimpleNamespace(returncode=self.rc_runs, stdout="", stderr="panne")
            page = 1
            for morceau in chemin.split("&"):
                if morceau.startswith("page="):
                    page = int(morceau[len("page="):])
            lignes = self.pages.get(page, [])
            return SimpleNamespace(
                returncode=0,
                stdout="\n".join(json.dumps(l, sort_keys=True) for l in lignes),
                stderr="")
        if "/check-runs?" in chemin:
            sha = chemin.split("/commits/")[1].split("/check-runs")[0]
            return SimpleNamespace(returncode=0, stdout=self.checks.get(sha, ""), stderr="")
        return SimpleNamespace(returncode=0, stdout="", stderr="")

    def sleep(self, seconds: float) -> None:  # noqa: D401 - contrat Runner
        return None

    def lectures_check_runs(self) -> int:
        return len([c for c in self.appels if "/check-runs?" in c[2]])

    def lectures_listing(self) -> int:
        return len([c for c in self.appels if "/actions/workflows/" in c[2]])


# --- le listing ------------------------------------------------------------

def test_le_listing_groupe_les_runs_par_commit_et_donne_la_couverture():
    runner = FauxRunner(pages={1: [_run(SHAS[0], "success"), _run(SHAS[1], "cancelled")]})
    runs, couvert = main_red_runs.listing(runner, {}, SHAS)
    assert set(runs) == {SHAS[0], SHAS[1]}
    assert runs[SHAS[1]][0]["conclusion"] == "cancelled"
    assert couvert == 1, "le listing atteint le deuxieme commit"


def test_un_listing_illisible_ne_couvre_rien():
    """Une lecture en echec rend la couverture nulle : l'appelant retombe
    sur la lecture des check-runs, qui est plus chere mais identique."""
    runner = FauxRunner(rc_runs=1)
    runs, couvert = main_red_runs.listing(runner, {}, SHAS)
    assert runs == {}
    assert couvert == -1


def test_le_listing_continue_quand_la_fenetre_nest_pas_couverte():
    """La fenetre a 4 commits ; la page 1 n'atteint que le premier. La page 2
    est donc lue -- et la couverture s'arrete a l'index atteint."""
    runner = FauxRunner(pages={1: [_run(SHAS[0], "success")],
                              2: [_run(SHAS[1], "cancelled"),
                                  _run(SHAS[2], "cancelled"),
                                  _run(SHAS[3], "success")]})
    runs, couvert = main_red_runs.listing(runner, {}, SHAS)
    assert couvert == 3
    assert runner.lectures_listing() == 2


def test_le_listing_arrete_des_que_la_fenetre_est_couverte():
    runner = FauxRunner(pages={1: [_run(sha, "success") for sha in SHAS]})
    runs, couvert = main_red_runs.listing(runner, {}, SHAS)
    assert couvert == 3
    assert runner.lectures_listing() == 1


def test_une_page_invalide_invalide_le_listing():
    """Une page qui ne rend pas des objets JSON invalide le listing : mieux
    vaut retomber sur la lecture des check-runs que classer sur du faux."""

    class _R:
        def run(self, cmd, env=None):
            return SimpleNamespace(returncode=0, stdout="[]", stderr="")

        def sleep(self, s):
            return None

    runs, couvert = main_red_runs.listing(_R(), {}, SHAS)
    assert runs == {}
    assert couvert == -1


def test_le_listing_s_arrete_a_la_borne_de_pagination():
    """La borne existe : une fenetre que le listing n'atteint pas ne fait
    pas lire les pages sans fin. Trois pages lues, pas quatre."""
    runner = FauxRunner(pages={1: [_run(SHAS[0], "success")],
                              2: [_run(SHAS[0], "success")],
                              3: [_run(SHAS[0], "success")]})
    runs, couvert = main_red_runs.listing(runner, {}, SHAS, pages_max=3)
    assert runner.lectures_listing() == 3
    assert couvert == 0


# --- l'ecart ---------------------------------------------------------------

def test_un_commit_couvert_sans_run_est_ecarte_sans_lecture():
    runs = {SHAS[0]: [_run(SHAS[0], "success")]}
    motif = main_red_runs.ecart(SHAS[1], 1, runs, couvert=1)
    assert motif == main_red_runs.ECART_ABSENT


def test_un_commit_annule_est_ecarte_sans_lecture():
    runs = {SHAS[0]: [_run(SHAS[0], "cancelled")]}
    motif = main_red_runs.ecart(SHAS[0], 0, runs, couvert=0)
    assert motif == main_red_runs.ECART_ANNULE


def test_un_commit_non_couvert_nest_jamais_ecarte():
    """L'absence d'un commit dans le listing ne prouve rien tant que le
    listing n'a pas depasse ce commit : il faut le lire."""
    runs = {SHAS[0]: [_run(SHAS[0], "success")]}
    assert main_red_runs.ecart(SHAS[3], 3, runs, couvert=0) is None


def test_un_run_vert_ou_en_cours_demande_la_lecture():
    for conclusion in ("success", "failure", ""):
        runs = {SHAS[0]: [_run(SHAS[0], conclusion)]}
        assert main_red_runs.ecart(SHAS[0], 0, runs, couvert=0) is None


def test_un_run_annule_avec_une_conclusion_de_code_nest_pas_ecarte():
    """Garde anti-fail-OPEN : si un des runs porte une conclusion de CODE,
    le commit n'est PAS ecarte sans lecture -- un run annule peut avoir eu
    une jambe rouge, et l'ecarter serait un rouge passe."""
    runs = {SHAS[0]: [_run(SHAS[0], "cancelled"), _run(SHAS[0], "failure")]}
    assert main_red_runs.ecart(SHAS[0], 0, runs, couvert=0) is None


# --- branche dans l'organe -------------------------------------------------

def test_la_sentinelle_ne_lit_plus_les_check_runs_des_commits_annules(tmp_path):
    """Le temoin : meme etat de `main`, meme verdict, moins de lectures.

    Fenetre de quatre commits : le plus recent a un run EN COURS, les deux
    suivants ont un run annule (donc aucune jambe), le plus ancien est vert.
    Sans le chemin court : quatre lectures de check-runs. Avec : deux.
    """
    pages = {1: [_run(SHAS[0], "", status="in_progress"),
                 _run(SHAS[1], "cancelled"),
                 _run(SHAS[2], "cancelled"),
                 _run(SHAS[3], "success")]}
    checks = {
        SHAS[0]: _check_run("", status="in_progress"),
        SHAS[3]: _check_run("success"),
    }
    runner = FauxRunner(pages=pages, checks=checks)
    hold = tmp_path / "hold.txt"
    mr.refresh_main_red_hold(runner, {}, hold)
    assert runner.lectures_listing() == 1, runner.appels
    assert runner.lectures_check_runs() == 2, runner.appels
    assert not hold.exists(), "un verdict vert ne pose aucune retenue"


def test_sans_listing_l_organe_lit_comme_avant(tmp_path):
    """Le repli : un listing illisible rend la couverture nulle, et l'organe
    lit les check-runs de chaque commit -- le verdict, lui, ne change pas.

    Les trois premiers commits n'ont aucune jambe (comme les commits dont le
    run a ete annule) : sans listing, il faut les lire un par un pour
    decouvrir qu'ils ne portent rien.
    """
    checks = {SHAS[3]: _check_run("success")}
    runner = FauxRunner(checks=checks, rc_runs=1)
    hold = tmp_path / "hold.txt"
    mr.refresh_main_red_hold(runner, {}, hold)
    assert runner.lectures_check_runs() == 4, runner.appels
    assert not hold.exists(), "un verdict vert ne pose aucune retenue"
