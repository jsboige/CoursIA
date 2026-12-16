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

import contextlib
import io
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent.parent
SCRIPT = HERE / "classify_pr_gate_red.py"

sys.path.insert(0, str(HERE))
import classify_pr_gate_red as organ  # noqa: E402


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
