"""Tests du mode « run » de l'organe de classification des rouges (#32169).

Le mode run repond a une question que le mode PR ne repond pas : « quels
tests ont echoue dans **ce** shard, et la base les echoue-t-elle aussi ? ».

Il a son propre module (`scripts/ci/pr_gate_red_run.py`) depuis la scission
qui a suivi la reunion des deux modes dans un seul fichier : reunis, ils
depassaient le plafond des scripts neufs. Ses tests vivent ici, avec lui.
"""

import pathlib
import sys

import pytest

HERE = pathlib.Path(__file__).resolve().parent.parent
SCRIPT = HERE / "classify_pr_gate_red.py"

sys.path.insert(0, str(HERE))
import classify_pr_gate_red as organ  # noqa: E402


TEST_UN = "scripts/notebook_tools/tests/test_check_lib_versions.py::test_census_returns_rc_zero_and_reports_the_dispersion"
TEST_DEUX = "scripts/notebook_tools/tests/test_check_lib_versions.py::test_divergence_declaree_pour_une_version_absente_est_signalee"

JOURNAL_SHARD_REEL = """2026-12-15T23:14:29.5502495Z =========================== short test summary info ============================
2026-12-15T23:14:29.5503111Z FAILED scripts/notebook_tools/tests/test_check_lib_versions.py::test_census_returns_rc_zero_and_reports_the_dispersion - AssertionError: CsvHelper a converge : ce controle est a reposer sur une bibliotheque encore divergente
2026-12-15T23:14:29.5504823Z FAILED scripts/notebook_tools/tests/test_check_lib_versions.py::test_divergence_declaree_pour_une_version_absente_est_signalee - assert [{'library': ...i : #27787.'}] == []
2026-12-15T23:14:29.5510287Z = 2 failed, 13027 passed, 184 skipped, 2 xfailed, 2 warnings in 437.25s (0:07:17) =
"""

#: Verbatim de la ligne de DWELL du `PR gate` du run 49700853648 (job
#: 153110441702), lue le 2026-12-16 a 03:10Z sur le rouge de #32390.
JOURNAL_DWELL_REEL = """2026-12-16T02:59:55.1778309Z ##[error][pr-gate] DWELL -- tete du 2026-12-16T02:17:38Z, 42 min -- plancher 120 min, reste 78 min ; ecoule a 2026-12-16T05:07:00Z. Rien a corriger dans le code : cette jambe est un minuteur. NE PAS ATTENDRE -- enchainer un autre grain ; c'est la candidate qui attend, pas la lane. Passe cette heure, la jambe se re-agrege au balayage suivant (pr-gate-stale-sweep.yml ; cadence MESUREE 2 h 33 - 5 h 18 entre tirs, pas horaire malgre son cron '7 * * * *' -- #15197), ou tout de suite en la rejouant soi-meme (`gh run rerun <run_id> --job <job_id>`). Urgence (main rouge) : poser le label `merge-dwell-waived` sur la PR.
"""

# --------------------------------------------------------------------------
# Le mode « run » : la question d'une issue de CI (#32169)
# --------------------------------------------------------------------------
#: Le mode « run » repond a une question que le mode PR ne repond pas :
#: « quels tests ont echoue dans CE shard de la base, et la base les
#: echoue-t-elle aussi ? » -- une question qu'on repondait en lisant les
#: journaux a la main.
RUN_FICTIF = {
    "path": ".github/workflows/scripts-tests.yml",
    "created_at": "2026-12-15T23:00:00Z",
    "head_sha": "f0b2a188" + "0" * 32,
    "conclusion": "failure",
    "event": "pull_request",
    "display_title": "Scripts Tests (CPU) (1)",
}

JOBS_FICTIFS = [
    {
        "id": 152989907902,
        "name": "Scripts Tests (CPU) (1)",
        "conclusion": "failure",
        "html_url": "https://github.com/jsboige/CoursIA/actions/runs/49669614468/job/152989907902",
    },
    {
        "id": 152989907903,
        "name": "Scripts Tests (CPU) (2)",
        "conclusion": "success",
        "html_url": "https://github.com/jsboige/CoursIA/actions/runs/49669614468/job/152989907903",
    },
]


def _base_evidence(tests: set[str]):
    """Preuves d'un run de base fictif, dans la forme de `pick_base_run`.

    La forme est `(preuves, run retenu, candidats essayes)` ; les preuves
    sont elles-memes `(tests, verdict, checks du gate)`.
    """
    checks = {"failing": [], "timed_out": [], "unconcluded": []}
    return (set(tests), True, checks), 49669614467, [49669614467]


@pytest.fixture(autouse=True)
def _charge_utile_de_fausse_lecture(monkeypatch):
    """La fausse lecture sert une charge utile **sans pas rouge**.

    Le mode run lit la charge utile de chaque jambe rouge pour nommer le
    pas qui porte le rouge (#32825). Sans ce stub, chaque test de ce fichier
    partirait sur le reseau ; avec un pas rouge, les verdicts attendus par
    les autres tests changent. Les tests qui exerce le nouveau chemin
    surchargent ce stub.
    """
    monkeypatch.setattr(organ, "read_job_payload", lambda job_id: {"steps": []})


def test_le_mode_run_n_ouvre_que_les_jambes_rouges(monkeypatch):
    """Une jambe verte ne porte pas d'echec : son journal ne s'ouvre pas."""
    lus: list[int] = []
    monkeypatch.setattr(organ, "read_run", lambda run_id: RUN_FICTIF)
    monkeypatch.setattr(organ, "read_run_jobs", lambda run_id: JOBS_FICTIFS)
    monkeypatch.setattr(
        organ,
        "read_job_log",
        lambda job_id: lus.append(job_id) or JOURNAL_SHARD_REEL,
    )
    monkeypatch.setattr(organ, "pick_base_run", lambda *a, **k: _base_evidence({TEST_UN, TEST_DEUX}))
    result = organ.analyse_run(49669614468, "main")
    assert lus == [152989907902]
    assert result["mode"] == "run"
    assert result["workflow"] == "scripts-tests.yml"
    assert result["event"] == "pull_request"


def test_le_mode_run_classe_les_echecs_du_shard(monkeypatch):
    """Meme test des deux cotes : le rouge du shard n'est pas nouveau."""
    monkeypatch.setattr(organ, "read_run", lambda run_id: RUN_FICTIF)
    monkeypatch.setattr(organ, "read_run_jobs", lambda run_id: JOBS_FICTIFS)
    monkeypatch.setattr(organ, "read_job_log", lambda job_id: JOURNAL_SHARD_REEL)
    monkeypatch.setattr(organ, "pick_base_run", lambda *a, **k: _base_evidence({TEST_UN, TEST_DEUX}))
    result = organ.analyse_run(49669614468, "main")
    assert [row["verdict"] for row in result["classification"]] == [
        "herite_de_la_base",
        "herite_de_la_base",
    ]
    assert result["counts"]["herite_de_la_base"] == 2


def test_le_mode_run_dit_ce_qui_est_introduit(monkeypatch):
    """Controle NEGATIF : un echec absent de la base reste un candidat."""
    monkeypatch.setattr(organ, "read_run", lambda run_id: RUN_FICTIF)
    monkeypatch.setattr(organ, "read_run_jobs", lambda run_id: JOBS_FICTIFS)
    monkeypatch.setattr(organ, "read_job_log", lambda job_id: JOURNAL_SHARD_REEL)
    monkeypatch.setattr(organ, "pick_base_run", lambda *a, **k: _base_evidence({TEST_DEUX}))
    result = organ.analyse_run(49669614468, "main")
    verdicts = {row["test"]: row["verdict"] for row in result["classification"]}
    assert verdicts[TEST_DEUX] == "herite_de_la_base"
    assert verdicts[TEST_UN] == "candidat_introduit_par_la_pr"


def test_la_base_du_mode_run_est_anterieure_au_run_analyse(monkeypatch):
    """La base est l'etat d'AVANT : le filtre temporel est transmis.

    Sans ce filtre, le mode run comparerait le shard a un run de base
    **posterieur** -- la question « la base les echoue-t-elle aussi ? »
    n'aurait plus de sens.
    """
    vues: list[str | None] = []

    def faux_pick(workflow, base_branch, before=None, **kwargs):
        vues.append(before)
        return None, None, []

    monkeypatch.setattr(organ, "read_run", lambda run_id: RUN_FICTIF)
    monkeypatch.setattr(organ, "read_run_jobs", lambda run_id: JOBS_FICTIFS)
    monkeypatch.setattr(organ, "read_job_log", lambda job_id: JOURNAL_SHARD_REEL)
    monkeypatch.setattr(organ, "pick_base_run", faux_pick)
    organ.analyse_run(49669614468, "main")
    assert vues[0] == RUN_FICTIF["created_at"]


# --------------------------------------------------------------------------
# La base n'est jamais le run qu'on analyse (revue NanoClaw de #32409, P2)
# --------------------------------------------------------------------------


def test_le_mode_run_exclut_le_run_analyse_de_ta_base(monkeypatch):
    """Le run analyse et les runs de sa tete ne peuvent pas etre la base.

    Sinon le repli « posterieur » retenait le run analyse lui-meme comme
    base : le verdict s'annonçait « herite de la base » sans qu'aucune
    comparaison n'ait eu lieu.
    """
    vues: list[dict] = []

    def faux_pick(workflow, base_branch, before=None, **kwargs):
        vues.append(kwargs)
        return None, None, []

    monkeypatch.setattr(organ, "read_run", lambda run_id: RUN_FICTIF)
    monkeypatch.setattr(organ, "read_run_jobs", lambda run_id: JOBS_FICTIFS)
    monkeypatch.setattr(organ, "read_job_log", lambda job_id: JOURNAL_SHARD_REEL)
    monkeypatch.setattr(organ, "pick_base_run", faux_pick)
    organ.analyse_run(49669614468, "main")
    assert vues[0]["exclude_run_id"] == 49669614468
    assert vues[0]["exclude_head_sha"] == RUN_FICTIF["head_sha"]
    # Le repli posterieur porte la meme exclusion.
    assert vues[1]["exclude_run_id"] == 49669614468


def test_le_mode_run_rend_la_raison_d_une_base_illisible(monkeypatch):
    """La raison d'une base muette n'est jamais jetee.

    Le mode PR la rend (« aucun journal de la base lisible : … ») ; le mode
    run la jetait et rendait un verdict inverse sans dire pourquoi.
    """

    def faux_pick(workflow, base_branch, before=None, errors=None, **kwargs):
        if errors is not None:
            errors.append("job 1 : journal illisible")
        return None, None, [123]

    monkeypatch.setattr(organ, "read_run", lambda run_id: RUN_FICTIF)
    monkeypatch.setattr(organ, "read_run_jobs", lambda run_id: JOBS_FICTIFS)
    monkeypatch.setattr(organ, "read_job_log", lambda job_id: JOURNAL_SHARD_REEL)
    monkeypatch.setattr(organ, "pick_base_run", faux_pick)
    result = organ.analyse_run(49669614468, "main")
    base = result["base_sources"][0]
    assert "journal illisible" in base["raison"]
    assert base["chrono"] == "absente"


def test_le_chrono_anterieur_et_posterieur_sont_nommes(monkeypatch):
    """Le repli sur un run posterieur est **dit**, pas melange a l'anterieur."""
    appels: list[str | None] = []

    def faux_pick(workflow, base_branch, before=None, **kwargs):
        appels.append(before)
        if before is None:
            return _base_evidence({TEST_UN})
        return None, None, []

    monkeypatch.setattr(organ, "read_run", lambda run_id: RUN_FICTIF)
    monkeypatch.setattr(organ, "read_run_jobs", lambda run_id: JOBS_FICTIFS)
    monkeypatch.setattr(organ, "read_job_log", lambda job_id: JOURNAL_SHARD_REEL)
    monkeypatch.setattr(organ, "pick_base_run", faux_pick)
    result = organ.analyse_run(49669614468, "main")
    assert result["base_sources"][0]["chrono"] == "posterieur"


def test_une_jambe_illisible_en_mode_run_sort_en_inconnu(monkeypatch):
    """La jambe muette n'est pas verte : elle sort en `inconnu`, avec sa raison."""
    monkeypatch.setattr(organ, "read_run", lambda run_id: RUN_FICTIF)
    monkeypatch.setattr(organ, "read_run_jobs", lambda run_id: JOBS_FICTIFS)

    def _illisible(job_id: int) -> str:
        raise RuntimeError("gh api .../logs -> 1 : lecture refusee")

    monkeypatch.setattr(organ, "read_job_log", _illisible)
    monkeypatch.setattr(organ, "pick_base_run", lambda *a, **k: _base_evidence(set()))
    result = organ.analyse_run(49669614468, "main")
    verdicts = [row["verdict"] for row in result["classification"]]
    assert "inconnu" in verdicts
    assert result["red_jobs"][0]["journal_illisible"] is True
    assert "lecture refusee" in result["red_jobs"][0]["raison_illisible"]


def test_une_base_sans_verdict_ne_donne_pas_d_heritage(monkeypatch):
    """Une base muette ne prouve rien : le verdict reste `inconnu`."""
    checks = {"failing": [], "timed_out": [], "unconcluded": []}
    monkeypatch.setattr(organ, "read_run", lambda run_id: RUN_FICTIF)
    monkeypatch.setattr(organ, "read_run_jobs", lambda run_id: JOBS_FICTIFS)
    monkeypatch.setattr(organ, "read_job_log", lambda job_id: JOURNAL_SHARD_REEL)
    monkeypatch.setattr(
        organ, "pick_base_run", lambda *a, **k: ((set(), False, checks), 42, [42])
    )
    result = organ.analyse_run(49669614468, "main")
    verdicts = {row["verdict"] for row in result["classification"]}
    assert verdicts == {"inconnu"}
    assert result["base_verdict"] is False


def test_le_remede_du_rouge_herite_s_adapte_a_un_run_de_push(monkeypatch):
    """`gh pr update-branch` ne parle que d'une PR : sur un `push`, il ne dit rien."""
    run_push = dict(RUN_FICTIF, event="push")
    monkeypatch.setattr(organ, "read_run", lambda run_id: run_push)
    monkeypatch.setattr(organ, "read_run_jobs", lambda run_id: JOBS_FICTIFS)
    monkeypatch.setattr(organ, "read_job_log", lambda job_id: JOURNAL_SHARD_REEL)
    monkeypatch.setattr(
        organ, "pick_base_run", lambda *a, **k: _base_evidence({TEST_UN, TEST_DEUX})
    )
    result = organ.analyse_run(49669614468, "main")
    remede = result["classification"][0]["remede"]
    assert "update-branch" not in remede
    assert "branche de base" in remede


def test_un_run_sans_horodatage_n_est_pas_dit_anterieur(monkeypatch):
    """Sans horodatage, le filtre temporel ne s'applique pas : on le dit.

    Annoncer « base anterieure » quand aucun horodatage n'a permis le
    filtre serait faux -- et le mode run ne s'appuie que sur ces etiquettes.
    """
    run_sans_date = {k: v for k, v in RUN_FICTIF.items() if k != "created_at"}
    monkeypatch.setattr(organ, "read_run", lambda run_id: run_sans_date)
    monkeypatch.setattr(organ, "read_run_jobs", lambda run_id: JOBS_FICTIFS)
    monkeypatch.setattr(organ, "read_job_log", lambda job_id: JOURNAL_SHARD_REEL)
    monkeypatch.setattr(organ, "pick_base_run", lambda *a, **k: _base_evidence({TEST_UN}))
    result = organ.analyse_run(49669614468, "main")
    assert result["base_sources"][0]["chrono"] == "sans_horodatage"


def test_le_mode_run_refuse_le_rejeu_local():
    """Un drapeau ignore en silence est un mensonge : il est refuse.

    Le mode run compare a un run de la base ; il ne rejoue aucun test en
    local. `--replay` et `--base-ref` n'ont donc pas de sens ici.
    """
    for argv in (["--run", "1", "--replay"], ["--run", "1", "--base-ref", "origin/main2"]):
        with pytest.raises(SystemExit) as sortie:
            organ.main(argv)
        assert sortie.value.code == 2


def test_le_filtre_temporel_ne_garde_que_les_runs_d_avant(monkeypatch):
    """Le filtre porte sur l'horodatage de creation, pas sur l'ordre rendu.

    L'API rend les runs du plus recent au plus ancien : un filtre par
    position dependrait de l'ordre de l'API, un filtre par horodatage non.
    """
    payload = {
        "workflow_runs": [
            {"id": 3, "status": "completed", "conclusion": "success",
             "created_at": "2026-12-16T02:00:00Z"},
            {"id": 2, "status": "completed", "conclusion": "failure",
             "created_at": "2026-12-15T02:00:00Z"},
            {"id": 1, "status": "completed", "conclusion": "success",
             "created_at": "2026-12-14T02:00:00Z"},
            {"id": 4, "status": "in_progress", "conclusion": None,
             "created_at": "2026-12-13T02:00:00Z"},
        ]
    }
    monkeypatch.setattr(organ, "_gh_json", lambda args: payload)
    assert organ.base_runs_for(
        "scripts-tests.yml", "main", before="2026-12-16T00:00:00Z"
    ) == [2, 1]
    # Sans filtre : les rouges d'abord (le run 2), puis les verts dans
    # l'ordre de l'API (3, puis 1). Le run en cours (4) n'est jamais candidat.
    assert organ.base_runs_for("scripts-tests.yml", "main") == [2, 3, 1]


def test_le_mode_run_passe_par_le_module_pur(monkeypatch):
    """Les jambes sont classees par la moitie pure, jamais par l'organe.

    Le DWELL remonte en tete : il dit qu'il n'y a rien a corriger dans le
    code, et passer apres les tests le laisserait lire comme un defaut.
    """
    legs = [{"name": "Scripts Tests (CPU) (1)", "log": JOURNAL_DWELL_REEL}]
    rows = organ.classify_legs(
        legs, set(), False, {"failing": [], "timed_out": [], "unconcluded": []}
    )
    assert rows[0]["verdict"] == organ.VERDICT_DWELL


def test_la_cli_exige_un_seul_mode():
    """`--pr` et `--run` sont exclusifs, et l'un des deux est obligatoire.

    Sans cette garde, `--run` seul passerait la lecture d'une PR et
    repondrait a l'autre question.
    """
    for argv in ([], ["--pr", "1", "--run", "2"]):
        with pytest.raises(SystemExit) as sortie:
            organ.main(argv)
        assert sortie.value.code == 2


def test_la_cli_du_mode_run_rend_le_verdict(monkeypatch, capsys):
    """Le mode run est atteignable depuis la ligne de commande."""
    monkeypatch.setattr(
        organ,
        "analyse_run",
        lambda run_id, base_branch: {
            "mode": "run",
            "run": run_id,
            "workflow": "scripts-tests.yml",
            "head": "f0b2a188" + "0" * 32,
            "created_at": "2026-12-15T23:00:00Z",
            "conclusion": "failure",
            "event": "pull_request",
            "base_branch": base_branch,
            "base_sources": [],
            "base_verdict": True,
            "classification": [],
            "counts": organ.summarize([]),
        },
    )
    code = organ.main(["--run", "49669614468"])
    assert code == 0
    printed = capsys.readouterr().out
    assert "run 49669614468" in printed
    assert "scripts-tests.yml" in printed


def test_le_rejeu_local_est_importe_et_non_recopie(monkeypatch):
    """Le rejeu vit dans son module : une copie divergerait du module lu.

    Le module `scripts/ci/pr_gate_red_replay.py` est **importe** par
    l'organe ; l'organe ne fait que le relayer.
    """
    appels: dict[str, object] = {}

    def faux(base_ref, test_files, timeout=0):
        appels["args"] = (base_ref, test_files, timeout)
        return {"a.py": []}

    monkeypatch.setattr(organ._replay, "replay_on_base", faux)
    assert organ.replay_on_base("origin/main", ["a.py"]) == {"a.py": []}
    assert appels["args"] == ("origin/main", ["a.py"], organ.REPLAY_TIMEOUT)


# --------------------------------------------------------------------------
# Le chemin mixte : rouge recent illisible + vert ancien lisible
# --------------------------------------------------------------------------
# Revue du coordinateur sur #32409 (2026-12-17) : « pick_base_run saute le
# rouge dont le journal est illisible, puis accepte un vert plus ancien.
# [...] Le test nouvellement en echec est donc encore imputé au candidat sans
# signaler la lecture perdue. »
#
# Le chemin est ici rejoue **par le vrai `pick_base_run`** : la selection
# des candidats (rouges d'abord, le plus recent d'abord) et la lecture des
# preuves ne sont pas simulees.


RUN_ROUGE_RECENT = 49669614470
RUN_VERT_ANCIEN = 49669614460


def _branche_le_chemin_mixte(monkeypatch) -> None:
    """Branche l'organe sur le chemin mixte : le rouge recent est illisible.

    Le **vrai** `pick_base_run` est utilise : il voit les deux candidats
    (le rouge recent, puis le vert ancien), eprouve le rouge, ne peut pas
    lire son journal, et accepte le vert.
    """
    monkeypatch.setattr(organ, "read_run", lambda run_id: RUN_FICTIF)
    monkeypatch.setattr(organ, "read_run_jobs", lambda run_id: JOBS_FICTIFS)
    monkeypatch.setattr(organ, "read_job_log", lambda job_id: JOURNAL_SHARD_REEL)
    monkeypatch.setattr(
        organ,
        "base_runs_for",
        lambda path, branch, before=None, **kwargs: [RUN_ROUGE_RECENT, RUN_VERT_ANCIEN],
    )

    def faux_run_evidence(run_id, max_jobs=None, errors=None, **kwargs):
        if run_id == RUN_ROUGE_RECENT:
            # Le journal du rouge recent ne peut pas etre lu.
            if errors is not None:
                errors.append(f"job 152989907902 : journal illisible")
            return set(), False, {"failing": [], "timed_out": [], "unconcluded": []}
        # Le vert ancien est lisible : il rend un verdict (rien n'y echoue).
        return set(), True, {"failing": [], "timed_out": [], "unconcluded": []}

    monkeypatch.setattr(organ, "run_evidence", faux_run_evidence)


def test_le_chemin_mixte_n_impute_pas_sur_le_silence(monkeypatch):
    """Une lecture de base perdue **suspend** l'imputation « candidat ».

    Le vert ancien a rendu un verdict, mais le rouge **plus recent** n'a pas
    pu etre lu : son echec -- le meme que celui de la PR -- est peut-etre
    exactement ce qui est recherche. Imputer « candidat » sur ce silence
    accuserait la PR d'un echec que la base n'a pas pu montrer.
    """
    _branche_le_chemin_mixte(monkeypatch)
    result = organ.analyse_run(49669614468, "main")
    verdicts = {row["test"]: row["verdict"] for row in result["classification"]}
    assert verdicts[TEST_UN] == "inconnu", (
        "le test est encore impute au candidat sur une base incomplete : "
        f"{result['classification']}"
    )
    assert verdicts[TEST_DEUX] == "inconnu"


def test_le_chemin_mixte_perte_la_lecture_dans_le_json(monkeypatch):
    """La lecture perdue est portee par le JSON : elle ne se perd pas."""
    _branche_le_chemin_mixte(monkeypatch)
    result = organ.analyse_run(49669614468, "main")
    assert result["base_read_errors"], "la lecture perdue n'est pas dans le JSON"
    assert "journal illisible" in " ".join(result["base_read_errors"])
    assert result["base_lecture"] == "incomplete"
    source = result["base_sources"][0]
    assert source["verdict"] is True
    assert source["read_errors"]
    assert "lecture" in source["raison"]


def test_le_chemin_mixte_perte_la_lecture_dans_le_texte(monkeypatch, capsys):
    """La lecture perdue est rendue en texte, meme quand la base a un verdict.

    Le masquage etait le point de la revue : la raison n'etait rendue que
    « si la base n'avait pas rendu de verdict ».
    """
    _branche_le_chemin_mixte(monkeypatch)
    result = organ.analyse_run(49669614468, "main")
    organ._print_report(result)
    printed = capsys.readouterr().out
    assert "journal illisible" in printed
    assert "INCOMPLETE" in printed


# --------------------------------------------------------------------------
# Le rouge porte par un PAS du workflow (#32825, reprise en mode run)
# --------------------------------------------------------------------------
#: Journal d'une jambe dont le rouge n'est dans **aucun** test : c'est le
#: cas mesure le 2026-12-18 sur #32802 (les trois jambes « Scripts Tests
#: (CPU) » rouges au pas « Recensement des lectures hors filtre (#31204) »).
JOURNAL_PAS_DE_TEST_ROUGE = """2026-12-22T04:00:00.0000000Z =========================== short test summary info ============================
2026-12-22T04:00:01.0000000Z = 13027 passed, 184 skipped, 2 xfailed, 2 warnings in 437.25s (0:07:17) =
"""

#: Charge utile d'un job dont le pas « Recensement des lectures hors filtre »
#: a echoue (verbatim des `steps[]` du job 154969919036).
CHARGE_UTILE_PAS_ROUGE = {
    "steps": [
        {"number": 23, "name": "Checkout du depot", "conclusion": "success"},
        {
            "number": 24,
            "name": "Recensement des lectures hors filtre (#31204)",
            "conclusion": "failure",
        },
    ]
}


def _mode_run_avec_charge_utile(monkeypatch, charge_utile):
    """Branche le mode run sur une charge utile donnee."""
    monkeypatch.setattr(organ, "read_run", lambda run_id: RUN_FICTIF)
    monkeypatch.setattr(organ, "read_run_jobs", lambda run_id: JOBS_FICTIFS)
    monkeypatch.setattr(organ, "read_job_log", lambda job_id: JOURNAL_PAS_DE_TEST_ROUGE)
    monkeypatch.setattr(organ, "read_job_payload", lambda job_id: charge_utile)
    monkeypatch.setattr(organ, "pick_base_run", lambda *a, **k: _base_evidence(set()))


def test_le_mode_run_nomme_le_pas_qui_porte_le_rouge(monkeypatch):
    """Le rouge porte par un pas ne disparait plus du verdict.

    Avant, le mode run rendait « aucun test ni check en echec releve sur les
    jambes rouges du run » sur une jambe reellement rouge (mesure du
    2026-12-18 sur #32802, reprise en mode run).
    """
    _mode_run_avec_charge_utile(monkeypatch, CHARGE_UTILE_PAS_ROUGE)
    result = organ.analyse_run(49669614468, "main")
    lignes = [row for row in result["classification"] if row["kind"] == "etape"]
    assert len(lignes) == 1
    assert lignes[0]["verdict"] == "etape_de_jeu"
    assert "Recensement des lectures hors filtre (#31204)" in lignes[0]["test"]
    assert result["counts"]["etape_de_jeu"] == 1


def test_le_pas_qui_porte_le_rouge_est_dans_la_sortie_en_texte(monkeypatch, capsys):
    """Le pas est nomme dans le rapport : c'est ce que la lane cherchait."""
    _mode_run_avec_charge_utile(monkeypatch, CHARGE_UTILE_PAS_ROUGE)
    result = organ.analyse_run(49669614468, "main")
    organ._print_report(result)
    printed = capsys.readouterr().out
    assert "Recensement des lectures hors filtre (#31204)" in printed
    assert "aucun test ni check en echec releve" not in printed


def test_un_pas_saute_n_est_pas_rendu_et_un_pas_coupe_est_un_coupe(monkeypatch):
    """`skipped` n'est pas rouge ; `cancelled` est une coupe, pas un echec."""
    _mode_run_avec_charge_utile(
        monkeypatch,
        {
            "steps": [
                {"number": 24, "name": "Pas saute", "conclusion": "skipped"},
                {"number": 25, "name": "Pas coupe", "conclusion": "cancelled"},
            ]
        },
    )
    result = organ.analyse_run(49669614468, "main")
    verdicts = {row["verdict"] for row in result["classification"]}
    assert "etape_de_jeu" not in verdicts
    assert "infra_pas_contenu" in verdicts
    assert result["counts"]["etape_de_jeu"] == 0


def test_une_charge_utile_illisible_est_declaree(monkeypatch):
    """Une lecture qui echoue est declaree : le pas reste inconnu.

    Une charge utile illisible ne vaut pas « pas de pas rouge » : elle est
    dite, et l'organe ne se tait pas dessus.
    """

    def _illisible(job_id: int) -> dict:
        raise RuntimeError("gh api .../jobs/1 -> 1 : lecture refusee")

    monkeypatch.setattr(organ, "read_run", lambda run_id: RUN_FICTIF)
    monkeypatch.setattr(organ, "read_run_jobs", lambda run_id: JOBS_FICTIFS)
    monkeypatch.setattr(organ, "read_job_log", lambda job_id: JOURNAL_PAS_DE_TEST_ROUGE)
    monkeypatch.setattr(organ, "read_job_payload", _illisible)
    monkeypatch.setattr(organ, "pick_base_run", lambda *a, **k: _base_evidence(set()))
    result = organ.analyse_run(49669614468, "main")
    assert result["red_jobs"][0]["charge_utile_illisible"] is True
    causes = {
        row.get("cause") for row in result["classification"]
    }
    assert "charge_utile_illisible" in causes
    assert result["counts"]["inconnu"] >= 1


def test_une_charge_utile_de_structure_inattendue_est_declaree(monkeypatch):
    """Une charge utile lisible mais inattendue n'est pas « pas de pas rouge ».

    Le journal est lisible, aucun test n'y est nomme, la jambe est rouge :
    si la charge utile ne porte pas une liste `steps[]`, le mode run doit le
    dire -- sinon la jambe rouge disparait du verdict en silence (revue du
    22/12 sur #33688).
    """
    _mode_run_avec_charge_utile(monkeypatch, {})
    result = organ.analyse_run(49669614468, "main")
    assert result["red_jobs"][0]["charge_utile_illisible"] is True
    assert result["red_jobs"][0]["steps"] == []
    causes = {row.get("cause") for row in result["classification"]}
    assert "charge_utile_illisible" in causes
    assert result["counts"]["inconnu"] >= 1


def test_un_steps_d_un_type_inattendu_est_declare(monkeypatch):
    """Meme cas, `steps` present mais d'un type inattendu."""
    _mode_run_avec_charge_utile(monkeypatch, {"steps": "pas une liste"})
    result = organ.analyse_run(49669614468, "main")
    assert result["red_jobs"][0]["charge_utile_illisible"] is True
    causes = {row.get("cause") for row in result["classification"]}
    assert "charge_utile_illisible" in causes


def test_une_liste_de_pas_vide_est_valide(monkeypatch):
    """Controle de non-regression : une liste `steps[]` vide est une
    structure valide -- elle ne rend pas la charge utile illisible."""
    _mode_run_avec_charge_utile(monkeypatch, {"steps": []})
    result = organ.analyse_run(49669614468, "main")
    assert result["red_jobs"][0]["charge_utile_illisible"] is False
    assert result["red_jobs"][0]["steps"] == []
