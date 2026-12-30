"""Tests de scripts/ci/classify_pr_gate_red.py.

L'organe repond a UNE question -- « le test qui echoue ici echoue-t-il deja
sans la PR ? » -- et sa reponse doit etre **fiable dans les deux sens** :

* un controle POSITIF : le cas reel du 16/12 (le meme identifiant de test
  echoue sur `main` et sur une PR qui ne touche pas ces fichiers) doit etre
  classe ``herite_de_la_base`` ;
* un controle NEGATIF : un test qui echoue seulement avec la PR ne doit
  **jamais** etre classe comme herite -- un faux positif ici enverrait une
  lane chercher un defaut qui est le sien.

Les extraits de journaux sont ceux, verbatim, lus dans les runs du 16/12
(shard `Scripts Tests (CPU) (1)` du run 49669614468, tete `f0b2a188`).
"""

import ast
import contextlib
import io
import pathlib
import subprocess
import sys
from datetime import datetime, timedelta, timezone


HERE = pathlib.Path(__file__).resolve().parent.parent
SCRIPT = HERE / "classify_pr_gate_red.py"

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
import classify_pr_gate_red as organ  # noqa: E402
import merge_dwell_decision  # noqa: E402
import pr_gate  # noqa: E402
import pr_gate_main  # noqa: E402


JOURNAL_SHARD_REEL = """2026-12-15T23:14:29.5502495Z =========================== short test summary info ============================
2026-12-15T23:14:29.5503111Z FAILED scripts/notebook_tools/tests/test_check_lib_versions.py::test_census_returns_rc_zero_and_reports_the_dispersion - AssertionError: CsvHelper a converge : ce controle est a reposer sur une bibliotheque encore divergente
2026-12-15T23:14:29.5504823Z FAILED scripts/notebook_tools/tests/test_check_lib_versions.py::test_divergence_declaree_pour_une_version_absente_est_signalee - assert [{'library': ...i : #27787.'}] == []
2026-12-15T23:14:29.5510287Z = 2 failed, 13027 passed, 184 skipped, 2 xfailed, 2 warnings in 437.25s (0:07:17) =
"""

TEST_UN = "scripts/notebook_tools/tests/test_check_lib_versions.py::test_census_returns_rc_zero_and_reports_the_dispersion"
TEST_DEUX = "scripts/notebook_tools/tests/test_check_lib_versions.py::test_divergence_declaree_pour_une_version_absente_est_signalee"


def test_extrait_reel_rend_les_deux_identifiants():
    tests = organ.parse_failing_tests(JOURNAL_SHARD_REEL)
    assert tests == [TEST_UN, TEST_DEUX]


def test_le_resume_de_pytest_n_est_pas_un_test():
    """La ligne « 2 failed, 13027 passed » ne porte aucun identifiant de test.

    Une erreur de parsing ici transformerait un resume de journal en liste de
    « tests en echec » -- le verdict herite porterait alors sur des
    identifiants fabriques.
    """
    resume = "2026-12-15T23:14:29.5510287Z = 2 failed, 13027 passed, 184 skipped in 437.25s ="
    assert organ.parse_failing_tests(resume) == []


def test_les_doublons_sont_elimines():
    assert organ.parse_failing_tests(JOURNAL_SHARD_REEL + JOURNAL_SHARD_REEL) == [
        TEST_UN,
        TEST_DEUX,
    ]


def test_un_journal_sans_echec_ne_rend_rien():
    assert organ.parse_failing_tests("2026-12-15T23:14:29.5510287Z = 2 passed in 0.4s =") == []


def test_run_et_job_sont_lus_dans_l_url_reelle():
    url = "https://github.com/jsboige/CoursIA/actions/runs/49669614468/job/152989907902"
    assert organ.parse_run_id(url) == 49669614468
    assert organ.parse_job_id(url) == 152989907902


def test_url_sans_job_ne_rend_pas_de_job():
    url = "https://github.com/jsboige/CoursIA/actions/runs/49669614468"
    assert organ.parse_run_id(url) == 49669614468
    assert organ.parse_job_id(url) is None


def test_url_hors_format_ne_rend_rien():
    assert organ.parse_run_id("https://example.invalid/x") is None
    assert organ.parse_job_id("") is None


def test_le_test_present_des_deux_cotes_est_herite():
    """Cas reel du 16/12 : le meme test echoue sur `main` et sur la PR."""
    rows = organ.classify([TEST_UN, TEST_DEUX], {TEST_UN, TEST_DEUX}, base_verdict=True)
    assert [row["verdict"] for row in rows] == [
        "herite_de_la_base",
        "herite_de_la_base",
    ]


def test_le_test_absent_des_echecs_de_la_base_est_un_candidat():
    """Controle NEGATIF : un echec absent de la base ne doit PAS etre herite."""
    rows = organ.classify([TEST_UN], {TEST_DEUX}, base_verdict=True)
    assert rows[0]["verdict"] == "candidat_introduit_par_la_pr"


def test_sans_verdict_de_la_base_le_verdict_reste_inconnu():
    """Une base muette ne prouve rien : l'absence du test n'est pas une preuve."""
    rows = organ.classify([TEST_UN], set(), base_verdict=False)
    assert rows[0]["verdict"] == "inconnu"


def test_le_compte_par_verdict_est_complet():
    rows = organ.classify([TEST_UN, TEST_DEUX], {TEST_UN}, base_verdict=True)
    counts = organ.summarize(rows)
    assert counts["herite_de_la_base"] == 1
    assert counts["candidat_introduit_par_la_pr"] == 1
    assert counts["inconnu"] == 0


def test_le_fold_emploie_la_regle_du_module_voisin():
    """Le fold par nom vient de `scripts/check_run_state.py`, jamais d'une copie.

    Une copie divergerait sur les collisions de noms et sur le cas de la
    jambe `skipped` -- le module voisin est la source unique du « dernier
    verdict par nom ».
    """
    legs = [
        {
            "name": "PR gate",
            "conclusion": "failure",
            "started_at": "2026-12-15T23:00:00Z",
            "id": 1,
        },
        {
            "name": "PR gate",
            "conclusion": "success",
            "started_at": "2026-12-15T23:10:00Z",
            "id": 2,
        },
    ]
    folded = organ.fold_latest(legs)
    assert folded["PR gate"]["conclusion"] == "success"


def test_le_rejeu_ne_touche_pas_a_git_sans_fichier():
    """Sans fichier a rejouer, aucun worktree n'est cree."""
    assert organ.replay_on_base("origin/main", []) == {}


def test_le_help_rend_un_code_nul_avec_usage():
    """L'instrument doit rendre son contrat (`--help` rc=0, usage present).

    C'est le meme critere que `scripts/ci/check_cli_help_coverage.py` : un
    agent qui decouvre l'outil doit pouvoir lire son contrat sans ecrire un
    wrapper.
    """
    try:
        organ.main(["--help"])
    except SystemExit as exit_code:
        assert exit_code.code == 0
    else:
        raise AssertionError("--help doit quitter sur SystemExit")


def test_le_rapport_affiche_le_remede():
    """La sortie lue par l'agent doit porter le remede, pas seulement le verdict.

    L'organe est lu par un tiers qui ne lit pas le code : un remede present
    dans le JSON mais absent de l'ecran ne remede rien.
    """
    rows = organ.classify([TEST_UN], {TEST_UN}, base_verdict=True)
    result = {
        "pr": 1,
        "head": "0" * 40,
        "base_branch": "main",
        "base_sources": [],
        "base_verdict": True,
        "classification": rows,
        "counts": organ.summarize(rows),
        "base_failing_tests": [],
        "replay": {},
    }
    buffer = io.StringIO()
    with contextlib.redirect_stdout(buffer):
        organ._print_report(result)
    printed = buffer.getvalue()
    assert "update-branch" in printed
    assert "herite_de_la_base" in printed


def test_le_remede_du_rouge_herite_est_update_branch_pas_un_rerun():
    """Le remede du rouge `herite_de_la_base` est `gh pr update-branch`.

    Mesure du 2026-12-16 (DM du coordinateur, 02:42Z) : `scripts-tests.yml`
    checkout le commit de fusion calcule au declenchement de l'evenement ;
    un rerun seul rejoue le MEME commit et resterait rouge. La fusion de base
    sans conflit ne rearme pas le DWELL (git-workflow §9).

    L'organe doit donc nommer le remede, pas seulement classer le verdict.
    """
    rows = organ.classify([TEST_UN], {TEST_UN}, base_verdict=True)
    remede = rows[0]["remede"]
    assert "update-branch" in remede
    assert "rerun" in remede  # le texte explique pourquoi le rerun ne suffit pas


def test_chaque_verdict_porte_son_remede():
    """Les trois verdicts portent un remede distinct et non vide.

    Un verdict sans remede rendrait l'organe muet sur le geste a faire --
    exactement la faute que la relecture du coordinateur a relevee.
    """
    rows = organ.classify([TEST_UN, TEST_DEUX], {TEST_UN}, base_verdict=True)
    remedes = {row["verdict"]: row["remede"] for row in rows}
    assert set(remedes) == {"herite_de_la_base", "candidat_introduit_par_la_pr"}
    for remede in remedes.values():
        assert remede.startswith("remede : ")
    assert remedes["herite_de_la_base"] != remedes["candidat_introduit_par_la_pr"]


# --------------------------------------------------------------------------
# Le gate nomme des CHECKS, pas des tests -- cas reel mesure le 16/12 (#32389)
# --------------------------------------------------------------------------
#: Verbatim de la ligne de verdict du `PR gate` du run 49696575279 (job
#: 153083214088), lue le 2026-12-16 a 02:53Z sur le rouge de #32389. Le gate y
#: nomme un check mort de son mur declare, et AUCUN test en echec.
JOURNAL_GATE_REEL = """2026-12-16T02:46:09.3762058Z ##[error][pr-gate] FAIL -- checks that hit their declared timeout-minutes: Scripts Tests (CPU) (2) (cancelled, 47m29s, declared timeout-minutes: 44) -- rerunning the gate re-reads the same frozen check-run: rerun the CHILD run that owns the job (gh run rerun <id>), never the gate (#15905)
2026-12-16T02:46:09.3801187Z [pr-gate] FAIL -- checks that hit their declared timeout-minutes: Scripts Tests (CPU) (2) (cancelled, 47m29s, declared timeout-minutes: 44) -- rerunning the gate re-reads the same frozen check-run: rerun the CHILD run that owns the job (gh run rerun <id>), never the gate (#15905)
"""


def test_le_verdict_du_gate_nomme_le_check_mort():
    """Le gate nomme un CHECK, pas un test : le parsing doit le lire.

    Controle negatif du controle positif : le journal reel ne contient
    aucun identifiant pytest, donc un organe limite aux tests y est muet.
    """
    assert organ.parse_failing_tests(JOURNAL_GATE_REEL) == []
    checks = organ.parse_gate_checks(JOURNAL_GATE_REEL)
    assert len(checks["timed_out"]) == 1
    entry = checks["timed_out"][0]
    assert entry["name"] == "Scripts Tests (CPU) (2)"
    assert entry["conclusion"] == "cancelled"
    assert entry["duration"] == "47m29s"
    assert entry["limit"] == "44"
    assert checks["failing"] == []
    assert checks["unconcluded"] == []


def test_un_check_mort_sans_verdict_est_classe_infra_pas_contenu():
    """Un check mort de son mur n'est pas un echec de contenu.

    C'est le cas mesure sur le rouge reel de #32389 : le verdict est
    `infra_pas_contenu`, et son remede est le rerun de la jambe ENFANT --
    jamais celui du gate (le gate relit le meme check-run fige, #15905).
    """
    checks = organ.parse_gate_checks(JOURNAL_GATE_REEL)
    rows = organ.classify_checks(checks, {"failing": [], "timed_out": [], "unconcluded": []}, True)
    assert len(rows) == 1
    row = rows[0]
    assert row["verdict"] == organ.VERDICT_INFRA
    assert row["test"] == "Scripts Tests (CPU) (2)"
    assert "timeout declare 44 min" in row["raison"]
    assert "gh run rerun" in row["remede"]
    assert "jamais le gate" in row["remede"]


def test_le_compte_par_verdict_connait_le_verdict_infra():
    rows = organ.classify_checks(
        organ.parse_gate_checks(JOURNAL_GATE_REEL),
        {"failing": [], "timed_out": [], "unconcluded": []},
        True,
    )
    counts = organ.summarize(rows)
    assert counts[organ.VERDICT_INFRA] == 1


def test_un_check_rouge_des_deux_cotes_est_herite():
    """Meme check rouge sur la PR et sur la base : le rouge n'est pas a la PR."""
    pr = {"failing": [{"name": "Scripts Tests (CPU) (1)", "conclusion": "failure",
                       "duration": "1m2s", "limit": ""}], "timed_out": [], "unconcluded": []}
    base = {"failing": [{"name": "Scripts Tests (CPU) (1)", "conclusion": "failure",
                         "duration": "1m2s", "limit": ""}], "timed_out": [], "unconcluded": []}
    rows = organ.classify_checks(pr, base, True)
    assert [row["verdict"] for row in rows] == ["herite_de_la_base"]
    assert "update-branch" in rows[0]["remede"]


def test_un_check_rouge_seulement_ici_est_un_candidat():
    pr = {"failing": [{"name": "Scripts Tests (CPU) (3)", "conclusion": "failure",
                       "duration": "1m2s", "limit": ""}], "timed_out": [], "unconcluded": []}
    base = {"failing": [{"name": "Scripts Tests (CPU) (1)", "conclusion": "failure",
                         "duration": "1m2s", "limit": ""}], "timed_out": [], "unconcluded": []}
    rows = organ.classify_checks(pr, base, True)
    assert [row["verdict"] for row in rows] == ["candidat_introduit_par_la_pr"]


def test_un_check_sans_clause_comparable_reste_inconnu():
    """Une base qui n'a rendu **aucune** clause ne peut rien dire du check.

    Mesure du 2026-12-16 sur le rouge de #32384 : la base du shard est un run
    de `scripts-tests.yml`, dont le journal ne contient aucune clause de
    gate. Un « candidat » fonde sur cette base muette enverrait la lane
    corriger un defaut **herite** de la base -- l'erreur que l'organe
    existe pour empecher.
    """
    pr = {"failing": [{"name": "Scripts Tests (CPU) (1)", "conclusion": "failure",
                       "duration": "1m2s", "limit": ""}], "timed_out": [], "unconcluded": []}
    base = {"failing": [], "timed_out": [], "unconcluded": []}
    rows = organ.classify_checks(pr, base, True)
    assert [row["verdict"] for row in rows] == ["inconnu"]
    assert "aucune clause de gate comparable" in rows[0]["raison"]


def test_les_codes_ansi_du_journal_ne_brouillent_pas_la_lecture():
    """Le journal du gate porte des codes couleur autour de ses segments."""
    log = (
        "2026-12-16T02:46:09.3762058Z \x1b[36;1m[pr-gate]\x1b[0m "
        "\x1b[36;1mFAIL -- \x1b[0mfailing checks: Validation notebooks (PR) "
        "(failure, 3m04s)\n"
    )
    checks = organ.parse_gate_checks(log)
    assert checks["failing"][0]["name"] == "Validation notebooks (PR)"
    assert checks["failing"][0]["conclusion"] == "failure"


def test_un_check_annule_sans_verdict_est_aussi_infra():
    """« checks that never concluded » : annule sans verdict, pas un echec."""
    log = (
        "[pr-gate] FAIL -- checks that never concluded (rerun the CHILD run -- "
        "the cause is not established from the check-run alone): "
        "Scripts Tests (CPU) (2) (cancelled, 12m03s)\n"
    )
    checks = organ.parse_gate_checks(log)
    assert checks["unconcluded"][0]["name"] == "Scripts Tests (CPU) (2)"
    rows = organ.classify_checks(checks, {"failing": [], "timed_out": [], "unconcluded": []}, True)
    assert rows[0]["verdict"] == organ.VERDICT_INFRA


def test_le_rejeu_ne_porte_sur_que_les_tests():
    """Un check n'a pas de fichier de test : le rejeu local ne peut rien dire."""
    checks = organ.parse_gate_checks(JOURNAL_GATE_REEL)
    rows = organ.classify_checks(checks, {"failing": [], "timed_out": [], "unconcluded": []}, True)
    candidats = {
        row["test"].split("::", 1)[0]
        for row in rows
        if row["verdict"] != "herite_de_la_base" and row.get("kind") == "test"
    }
    assert candidats == set()


# --------------------------------------------------------------------------
# Le DWELL : un rouge qui n'est pas un defaut de code (cas reel, #32390)
# --------------------------------------------------------------------------
#: Verbatim de la ligne de DWELL du `PR gate` du run 49700853648 (job
#: 153110441702), lue le 2026-12-16 a 03:10Z sur le rouge de #32390.
JOURNAL_DWELL_REEL = """2026-12-16T02:59:55.1778309Z ##[error][pr-gate] DWELL -- tete du 2026-12-16T02:17:38Z, 42 min -- plancher 120 min, reste 78 min ; ecoule a 2026-12-16T05:07:00Z. Rien a corriger dans le code : cette jambe est un minuteur. NE PAS ATTENDRE -- enchainer un autre grain ; c'est la candidate qui attend, pas la lane. Passe cette heure, la jambe se re-agrege au balayage suivant (pr-gate-stale-sweep.yml ; cadence MESUREE 2 h 33 - 5 h 18 entre tirs, pas horaire malgre son cron '7 * * * *' -- #15197), ou tout de suite en la rejouant soi-meme (`gh run rerun <run_id> --job <job_id>`). Urgence (main rouge) : poser le label `merge-dwell-waived` sur la PR.
"""


def test_le_dwell_est_lu_avec_ses_chiffres():
    dwell = organ.parse_dwell(JOURNAL_DWELL_REEL)
    assert dwell is not None
    assert dwell["head"] == "2026-12-16T02:17:38Z"
    assert dwell["age"] == 42
    assert dwell["floor"] == 120
    assert dwell["rest"] == 78


def test_un_journal_sans_dwell_ne_rend_rien():
    assert organ.parse_dwell(JOURNAL_GATE_REEL) is None


def test_le_rouge_de_dwell_est_classe_minuteur_pas_defaut():
    """Un rouge de DWELL n'est pas un defaut : le remede dit de ne rien corriger."""
    dwell = organ.parse_dwell(JOURNAL_DWELL_REEL)
    row = organ.classify_dwell("PR gate", dwell)
    assert row["verdict"] == organ.VERDICT_DWELL
    assert row["kind"] == "dwell"
    assert "plancher 120 min" in row["raison"]
    assert "rien a corriger" in row["remede"]
    assert "enchaîne un autre grain" in row["remede"]


def test_le_compte_par_verdict_connait_le_dwell():
    counts = organ.summarize([organ.classify_dwell("PR gate", organ.parse_dwell(JOURNAL_DWELL_REEL))])
    assert counts[organ.VERDICT_DWELL] == 1


# ---------------------------------------------------------------------------
# La moitie pure : la preuve sur l'arbre syntaxique du module
# ---------------------------------------------------------------------------
ARBRE_MODULE_PUR = ast.parse((HERE / "pr_gate_red_classify.py").read_text(encoding="utf-8"))

#: Les seules bibliotheques que le module pur a le droit d'importer : la
#: standard, et pure. Un module qui n'importe rien d'autre ne peut ni lire
#: un fichier, ni ouvrir un socket, ni consulter une horloge.
BIBLIOTHEQUES_PURES = {"__future__", "re"}

#: Les appels qui touchent au monde.
APPELS_INTERDITS = {"open", "print", "input", "exec", "eval", "compile",
                     "__import__", "breakpoint", "globals", "locals", "vars"}

#: Les racines d'attribut qui donnent acces au monde.
RACINES_INTERDITES = {"os", "sys", "subprocess", "socket", "time", "datetime",
                      "random", "logging", "urllib", "requests", "httpx",
                      "json", "pathlib", "shutil", "tempfile", "io",
                      "asyncio", "threading", "multiprocessing", "pickle"}


def test_le_module_pur_n_importe_que_des_bibliotheques_pures():
    intrus: list[tuple[str, int]] = []
    for noeud in ast.walk(ARBRE_MODULE_PUR):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine not in BIBLIOTHEQUES_PURES:
                    intrus.append((racine, 0))
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine not in BIBLIOTHEQUES_PURES or (noeud.level or 0) != 0:
                intrus.append((racine, noeud.level or 0))
    assert not intrus, f"le module pur importe hors bibliotheque standard pure : {intrus}"


def test_le_module_pur_ne_touche_au_monde():
    """Ni lecture, ni reseau, ni horloge, ni journal : la preuve est faite
    sur l'AST du module, pas sur une convention lue."""
    appels = {noeud.func.id for noeud in ast.walk(ARBRE_MODULE_PUR)
              if isinstance(noeud, ast.Call) and isinstance(noeud.func, ast.Name)}
    assert not appels & APPELS_INTERDITS, f"appels interdits : {appels & APPELS_INTERDITS}"
    racines = {noeud.value.id for noeud in ast.walk(ARBRE_MODULE_PUR)
               if isinstance(noeud, ast.Attribute) and isinstance(noeud.value, ast.Name)}
    assert not racines & RACINES_INTERDITES, f"racines interdites : {racines & RACINES_INTERDITES}"


def test_le_module_pur_n_importe_jamais_l_organe():
    """Le module ne doit JAMAIS importer l'organe : le cycle serait oriente
    vers l'organe, et le module ne serait plus testable seul."""
    for noeud in ast.walk(ARBRE_MODULE_PUR):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "classify_pr_gate_red" not in alias.name
        if isinstance(noeud, ast.ImportFrom):
            assert "classify_pr_gate_red" not in (noeud.module or "")


def test_l_organe_reexporte_le_module_pur():
    """L'organe garde les memes noms publics : les tests et les appels
    existants ne changent pas d'adresse."""
    for nom in ("parse_failing_tests", "parse_gate_checks", "classify_checks",
                "parse_dwell", "classify_dwell", "classify", "summarize",
                "classify_legs", "VERDICT_INFRA", "VERDICT_DWELL", "REMEDES"):
        assert hasattr(organ, nom), f"l'organe ne reexporte plus {nom}"




# --------------------------------------------------------------------------
# Un journal illisible ne se lit pas comme « rien a corriger » (#32384)
# --------------------------------------------------------------------------
# Mesure du 2026-12-16 (revue Hermes de #32384, 2 P1) : la branche PR de
# l'organe avalait l'echec de lecture (`log = ""`) et rendait « aucun test ni
# check en echec releve » -- un silence presente comme une absence de rouge.
# La branche base, elle, rendait « base ABSENT » : les deux branches ne
# disaient pas la meme chose sur la meme situation.


def _organe_sur_un_rouge_illisible(monkeypatch) -> None:
    """Branche le reseau de l'organe sur un rouge dont AUCUN journal n'est lisible."""
    monkeypatch.setattr(organ, "_gh_json", lambda args: {"head": {"sha": "a" * 40}})
    monkeypatch.setattr(
        organ,
        "read_check_runs",
        lambda sha: [
            {
                "name": "PR gate",
                "conclusion": "failure",
                "details_url": (
                    "https://github.com/jsboige/CoursIA/actions/runs/1/job/2"
                ),
            }
        ],
    )
    monkeypatch.setattr(
        organ,
        "read_run_jobs",
        lambda run_id: [{"id": 999, "conclusion": "failure"}],
    )
    monkeypatch.setattr(
        organ,
        "read_run",
        lambda run_id: {"path": ".github/workflows/scripts-tests.yml"},
    )
    monkeypatch.setattr(
        organ, "base_runs_for", lambda path, branch, before=None, **kwargs: [123]
    )

    def _journal_illisible(job_id: int) -> str:
        raise RuntimeError(f"gh api .../jobs/{job_id}/logs -> 1 : lecture refusee")

    monkeypatch.setattr(organ, "read_job_log", _journal_illisible)


def test_un_journal_illisible_ne_rend_pas_le_rapport_muet(monkeypatch):
    """Une jambe rouge dont le journal est illisible sort en `inconnu`.

    Elle ne doit ni disparaitre (silence presente comme une absence de
    rouge) ni etre presente comme un verdict de contenu.
    """
    _organe_sur_un_rouge_illisible(monkeypatch)
    result = organ.analyse(
        pr=1, base_branch="main", base_ref="origin/main", with_replay=False
    )
    verdicts = [row["verdict"] for row in result["classification"]]
    assert "inconnu" in verdicts, f"la jambe illisible a disparu : {result['classification']}"
    row = result["classification"][0]
    assert row["test"] == "PR gate"
    assert "illisible" in row["raison"]
    assert row["remede"].startswith("remede : ")
    assert result["red_jobs"][0]["journal_illisible"] is True

    buffer = io.StringIO()
    with contextlib.redirect_stdout(buffer):
        organ._print_report(result)
    printed = buffer.getvalue()
    assert "aucun test ni check en echec releve" not in printed
    assert "inconnu" in printed


def test_la_base_et_la_pr_disent_le_meme_verdict_d_illisibilite(monkeypatch):
    """Les deux branches rendent la meme chose sur la meme situation.

    La base dit « je n'ai pas pu lire » ; la PR disait « il n'y avait rien ».
    C'est la seconde phrase qui est fausse (revue Hermes de #32384).
    """
    _organe_sur_un_rouge_illisible(monkeypatch)
    result = organ.analyse(
        pr=1, base_branch="main", base_ref="origin/main", with_replay=False
    )
    base = result["base_sources"][0]
    assert base["verdict"] is False
    assert "journal de la base lisible" in base["raison"]
    assert "lecture refusee" in base["raison"]
    # La PR, elle, ne pretend plus que rien n'echoue : elle dit inconnu.
    assert result["classification"][0]["verdict"] == "inconnu"


def test_une_jambe_illisible_compte_dans_les_inconnus():
    row = organ.classify_unreadable("PR gate", "gh api -> 1 : lecture refusee")
    assert row["verdict"] == "inconnu"
    assert "illisible" in row["raison"]
    assert "lecture refusee" in row["raison"]
    assert organ.summarize([row])["inconnu"] == 1


def test_le_lecteur_de_journal_retire_les_sequences_d_echappement(monkeypatch):
    """Les journaux CI portent des sequences d'echappement terminal.

    Elles sont retirees avant lecture : sinon une sequence glissee entre
    « FAILED » et l'identifiant produit un identifiant qui n'existe pas dans
    le depot (mesure : 540 sequences dans le seul journal d'un shard).
    """
    monkeypatch.setattr(
        organ, "_gh", lambda args: "\x1b[31mFAILED x.py::test_y\x1b[0m\n"
    )
    log = organ.read_job_log(1)
    assert "\x1b" not in log
    assert organ.parse_failing_tests(log) == ["x.py::test_y"]


def test_une_sequence_ansi_au_milieu_du_resume_ne_casse_pas_l_identifiant():
    journal = (
        "2026-12-16T00:00:00Z \x1b[31mFAILED\x1b[0m "
        "scripts/tests/test_x.py::test_y\n"
    )
    assert organ.parse_failing_tests(journal) == [
        "scripts/tests/test_x.py::test_y"
    ]


def test_le_repli_du_fold_echoue_en_fermant(monkeypatch):
    """Sans le module voisin, l'organe **echoue** au lieu de replier.

    Le repli « on garde la premiere jambe rencontree » depend de l'ordre
    REST, qui n'est pas une garantie : il rendait `failure` la ou le voisin
    rendait `success` (revue Hermes de #32384, P2).
    """
    monkeypatch.setitem(sys.modules, "check_run_state", None)
    legs = [
        {
            "name": "PR gate",
            "conclusion": "failure",
            "started_at": "2026-12-15T23:00:00Z",
            "id": 1,
        },
    ]
    try:
        organ.fold_latest(legs)
    except RuntimeError as exc:
        assert "fail-closed" in str(exc)
    else:
        raise AssertionError("le repli doit echouer, pas rendre un fold faux")


# --------------------------------------------------------------------------
# Les journaux colores : `gh` les refuse sans le drapeau (revue NanoClaw
# de #32409, P2-1) -- et la base ne peut pas etre le run analyse (P2-3)
# --------------------------------------------------------------------------


def test_le_gh_passe_le_dapeau_d_echappement_et_replie_chez_une_vieille_gh(monkeypatch):
    """`gh` refuse un journal colore sans `--allow-escape-sequences`.

    Mesure : gh 2.106.0 refuse le journal (« the response contains terminal
    escape sequences ») ; gh 2.83.2 (ce siege) ne connait pas le drapeau.
    L'organe tente le drapeau, **retombe sans lui** quand `gh` le refuse, et
    ne le retentera plus ensuite.
    """
    appels: list[list[str]] = []

    def faux_run(cmd, **kwargs):
        appels.append(list(cmd))
        if "--allow-escape-sequences" in cmd:
            return subprocess.CompletedProcess(
                cmd, 1, "", "unknown flag: --allow-escape-sequences"
            )
        return subprocess.CompletedProcess(cmd, 0, "journal lu", "")

    monkeypatch.setattr(organ.subprocess, "run", faux_run)
    monkeypatch.setattr(organ, "_GH_ESCAPE_SUPPORT", None)
    assert organ._gh(["repos/x/actions/jobs/1/logs"]) == "journal lu"
    assert organ._GH_ESCAPE_SUPPORT is False
    assert appels[0][:3] == ["gh", "api", "--allow-escape-sequences"]
    assert "--allow-escape-sequences" not in appels[1]
    # Le support etant connu, le drapeau n'est plus tente.
    organ._gh(["repos/x/actions/jobs/2/logs"])
    assert len(appels) == 3
    assert "--allow-escape-sequences" not in appels[2]


def test_une_gh_qui_connait_le_dapeau_ne_rejoue_pas_l_appel(monkeypatch):
    """Sur une version qui connait le drapeau, un seul appel par lecture."""
    appels: list[list[str]] = []

    def faux_run(cmd, **kwargs):
        appels.append(list(cmd))
        return subprocess.CompletedProcess(cmd, 0, "journal lu", "")

    monkeypatch.setattr(organ.subprocess, "run", faux_run)
    monkeypatch.setattr(organ, "_GH_ESCAPE_SUPPORT", None)
    organ._gh(["repos/x/actions/jobs/1/logs"])
    assert organ._GH_ESCAPE_SUPPORT is True
    assert len(appels) == 1
    assert appels[0][:3] == ["gh", "api", "--allow-escape-sequences"]


def test_la_base_ne_peut_pas_etre_le_run_analyse_ni_sa_tete(monkeypatch):
    """Le run analyse et les runs de sa tete sont exclus des candidats."""
    payload = {
        "workflow_runs": [
            {"id": 10, "status": "completed", "conclusion": "failure",
             "created_at": "2026-12-16T03:00:00Z", "head_sha": "aaa"},
            {"id": 11, "status": "completed", "conclusion": "failure",
             "created_at": "2026-12-16T02:00:00Z", "head_sha": "aaa"},
            {"id": 12, "status": "completed", "conclusion": "failure",
             "created_at": "2026-12-16T01:00:00Z", "head_sha": "bbb"},
        ]
    }
    monkeypatch.setattr(organ, "_gh_json", lambda args: payload)
    assert organ.base_runs_for(
        "w.yml", "main", exclude_run_id=10, exclude_head_sha="aaa"
    ) == [12]


def test_le_scan_des_candidats_est_ordonne_par_horodatage(monkeypatch):
    """L'ordre des candidats est **explicite**, pas celui de l'API.

    Le balayage s'arrete au quatrieme candidat : un run plus ancien mais
    lisible ne doit pas pouvoir sortir du balayage par le seul fait que
    l'API l'a rendu plus tard.
    """
    payload = {
        "workflow_runs": [
            {"id": 30, "status": "completed", "conclusion": "success",
             "created_at": "2026-12-16T01:00:00Z"},
            {"id": 20, "status": "completed", "conclusion": "failure",
             "created_at": "2026-12-16T05:00:00Z"},
            {"id": 10, "status": "completed", "conclusion": "failure",
             "created_at": "2026-12-16T03:00:00Z"},
        ]
    }
    monkeypatch.setattr(organ, "_gh_json", lambda args: payload)
    # Les rouges d'abord, du plus recent au plus ancien ; puis les verts.
    assert organ.base_runs_for("w.yml", "main") == [20, 10, 30]


def test_le_rapport_ne_double_pas_la_preposition():
    """La phrase de synthèse ne doit pas dire « ... de du run ».

    Mesure du 2026-12-17 (adjoint, sur la tête `cb645f241ef0f`) : la
    concaténation brute rendait « les jambes rouges **de du** run » en mode
    run — la préposition « de » du début de phrase et celle du complément se
    cumulaient. Le mode PR ne le faisait pas (« de la PR ») : les deux modes
    ne doivent donc pas utiliser deux prépositions différentes sur la même
    phrase.
    """
    base = {
        "counts": {},
        "head": "a" * 40,
        "base_branch": "main",
        "base_sources": [],
        "base_verdict": False,
        "classification": [],
    }
    rendu = {}
    for mode in ("run", "pr"):
        result = dict(base)
        result["mode"] = mode
        result.update(
            {"run": 1, "workflow": "w.yml", "event": "push",
             "conclusion": "failure", "created_at": "2026-12-16T00:00:00Z"}
            if mode == "run"
            else {"pr": 42}
        )
        buffer = io.StringIO()
        with contextlib.redirect_stdout(buffer):
            organ._print_report(result)
        rendu[mode] = buffer.getvalue()

    assert "de du run" not in rendu["run"]
    assert "jambes rouges du run" in rendu["run"]
    assert "jambes rouges de la PR" in rendu["pr"]


def test_un_vert_lisible_reste_atteignable_malgre_des_rouges_morts(monkeypatch):
    """Les runs rouges morts ne doivent pas etouffer la base (2026-12-17).

    Mesure : sur `perimeter-review-guard.yml`, la branche `main` portait 52
    runs rouges et 15 verts ; les 52 rouges ne rendent **aucune** jambe
    (l'API ne sert plus leurs enregistrements) et le vert du 15/12 se lit.
    Le balayage s'arretait au quatrieme candidat -- tous rouges, tous morts
    -- et la base rendait « absente » : le verdict sortait `inconnu` la ou
    un run lisible permittait de trancher.

    Le controle est **positif** : la base verte est atteinte, et elle est
    retenue comme base.
    """
    payload = {
        "workflow_runs": [
            {"id": 100 + i, "status": "completed", "conclusion": "failure",
             "created_at": f"2026-12-10T0{i}:00:00Z"}
            for i in range(6)
        ] + [
            {"id": 200, "status": "completed", "conclusion": "success",
             "created_at": "2026-12-15T10:00:00Z"},
        ]
    }
    monkeypatch.setattr(organ, "_gh_json", lambda args: payload)

    def _run_evidence(run_id, errors=None):
        # Les rouges ne rendent aucune jambe : ils sont morts.
        if run_id < 200:
            return set(), False, {"failing": [], "timed_out": [],
                                  "unconcluded": []}
        return set(), True, {"failing": [], "timed_out": [], "unconcluded": []}

    monkeypatch.setattr(organ, "run_evidence", _run_evidence)
    preuves, run, tried = organ.pick_base_run("w.yml", "main")
    assert run == 200, f"la base verte n'a pas ete atteinte : {tried}"
    assert preuves is not None and preuves[1] is True


def test_la_population_des_check_runs_est_complete(monkeypatch):
    """Une tete qui porte plus de cent check-runs doit etre lue entierement.

    Mesure du 2026-12-17 : la tete `80860f81219c` de #31701 porte 132
    check-runs ; le `PR gate` en echec et les `Always-on guards -- 18
    organes` en echec sont sur la **deuxieme** page, la premiere ne portant
    ni l'un ni l'autre. Sans pagination, l'organe classait une PR dont le
    gate est rouge sur une population qui ne contenait pas le gate.
    """
    page_1 = [{"id": i, "name": f"check-{i}", "conclusion": "success"}
              for i in range(100)]
    page_2 = [{"id": 200, "name": "PR gate", "conclusion": "failure"}]

    def _gh_json(args):
        url = args[-1]
        return {"check_runs": page_2 if "page=2" in url else page_1}

    monkeypatch.setattr(organ, "_gh_json", _gh_json)
    runs = organ.read_check_runs("a" * 40)
    assert len(runs) == 101, f"population tronquee : {len(runs)} check-runs"
    assert any(run.get("name") == "PR gate" for run in runs)


# --- Le message REELLEMENT emis par le gate (#35736) --------------------
#
# Depuis #35729, le gate ne rend plus « DWELL -- tete du ... » : le
# detail porte l'ATTENTE en tete (`pr_gate_main.dwell_attente_detail`),
# et la FORME « DWELL -- » est posee devant par `pr_gate.VERDICT_FORMS`.
# Le message emis est donc « DWELL -- EN ATTENTE jusqu'a ... : tete du
# ... ». Ce test le reconstruit par la CHAINE DE PRODUCTION (evaluate ->
# dwell_attente_detail -> VERDICT_FORMS), jamais par une recopie : une
# recopie deriverait en silence, exactement comme la premiere version.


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
    rouge ne reconnaisaient plus une simple attente.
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
