"""Temoins du garde « tests des modules modifies » (volet c0440, #25510).

Le garde `scripts/ci/run_changed_module_tests.py` rejoue sur une PR les seuls
fichiers de test LIES aux modules modifies. Ce que ces temoins verrouillent :

1. le filtrage est une purete : seules les regles de LIEN (`R2-convention`,
   `R3-reference`, `R5-suite-locale`) retiennent ; un test selectionne par le
   seul `R4` / `R4-bis` (parcours d'arborescence) n'est PAS rejoue -- mesure
   du 27/12 sur `scripts/lean/attest_local_build.py` : 105 des 128 fichiers
   selectionnes l'etaient par `R4-bis`, 15 seulement par une regle de lien ;
2. le temoin de #35110 : `scripts/lean/attest_local_build.py` lie
   `scripts/tests/test_attest_local_build_pivots.py` (le fichier dont huit
   tests sont tombes sur `main` apres #35110), et la selection reste sous le
   plafond de 60 fichiers -- le garde aurait ete rouge sur la PR ;
3. de bout en bout : un test lie rouge rend un code non nul ; vert, zero ;
   au-dela du plafond rien n'est joue et le texte le dit ; un fichier de test
   modifie est ajoute tel quel ; racine introuvable ou diff illisible = 2.
4. une FICHE DE REGISTRE modifiee selectionne les tests qui la citent : un
   registre n'est pas un module, mais son temoin existe ;
5. la phase de COLLECTE precede la phase de tests : un import oublie
   (classe #35189) est un echec de collecte, nomme comme tel, et aucun test
   n'est joue.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
sys.path.insert(0, str(CI_DIR))

import run_changed_module_tests as organe  # noqa: E402
import select_tests  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]


def _write(root: Path, rel: str, content: str = "") -> Path:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    return path


def _git(root: Path, *args: str) -> None:
    subprocess.run(
        ["git", "-C", str(root), "-c", "user.email=test@example.invalid",
         "-c", "user.name=test", *args],
        check=True, capture_output=True, text=True, encoding="utf-8", errors="replace",
    )


def _reason(rule: str) -> SimpleNamespace:
    return SimpleNamespace(rule=rule)


@pytest.fixture()
def depot(tmp_path: Path) -> Path:
    """Depot synthetique sans git : lien textuel, convention, parcours."""
    _write(tmp_path, "scripts/lean/tampon_alpha.py", "VALEUR = 1\n")
    _write(
        tmp_path,
        "scripts/tests/test_tampon_alpha.py",
        "# regarde scripts/lean/tampon_alpha.py\ndef test_alpha():\n    assert True\n",
    )
    _write(
        tmp_path,
        "scripts/tests/test_scan_large.py",
        "from pathlib import Path\n"
        "def test_scan():\n"
        "    here = Path(__file__).parent\n"
        "    assert list(here.glob('*.py'))\n",
    )
    _write(
        tmp_path,
        "tests/test_root_scan.py",
        "from pathlib import Path\n"
        "REPO_ROOT = Path(__file__).resolve().parents[1]\n"
        "def test_scan():\n"
        "    for p in REPO_ROOT.rglob('*.py'):\n"
        "        assert p\n",
    )
    _write(tmp_path, "tests/test_autre.py", "def test_autre():\n    assert True\n")
    return tmp_path


@pytest.fixture()
def depot_git(tmp_path: Path) -> Path:
    """Depot git minimal : un module et son test, l'un importe l'autre."""
    _git(tmp_path, "init", "-q")
    _write(tmp_path, "scripts/lean/tampon_alpha.py", "VALEUR = 1\n")
    _write(
        tmp_path,
        "scripts/tests/test_tampon_alpha.py",
        "import sys\n"
        "from pathlib import Path\n"
        "sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'lean'))\n"
        "from tampon_alpha import VALEUR\n"
        "def test_valeur():\n"
        "    assert VALEUR == 1\n",
    )
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "initial")
    return tmp_path


# --- la purete `linked_tests` ----------------------------------------------


def test_linked_tests_garde_les_regles_de_lien() -> None:
    selected = {
        "tests/test_b.py": [_reason("R4-bis-parcours"), _reason("R3-reference")],
        "tests/test_a.py": [_reason("R2-convention")],
        "tests/test_c.py": [_reason("R5-suite-locale")],
        "tests/test_scan.py": [_reason("R4-bis-parcours")],
        "tests/test_root.py": [_reason("R4-portee-depot")],
        "tests/test_parcours.py": [_reason("R7-lecteur-carnets")],
    }
    assert organe.linked_tests(selected) == [
        "tests/test_a.py",
        "tests/test_b.py",
        "tests/test_c.py",
    ]


def test_linked_tests_accepte_les_raisons_en_dict() -> None:
    selected = {
        "tests/test_x.py": [{"rule": "R3-reference"}],
        "tests/test_y.py": [{"rule": "R4-bis-parcours"}],
    }
    assert organe.linked_tests(selected) == ["tests/test_x.py"]


def test_link_rules_ne_porte_que_des_regles_de_lien() -> None:
    assert set(organe.LINK_RULES) == {
        "R2-convention",
        "R3-reference",
        "R5-suite-locale",
    }


# --- la selection sur le depot synthetique ----------------------------------


def test_select_synthetique_les_tests_lies_excluent_les_parcours(depot: Path) -> None:
    selection = select_tests.select(depot, ["scripts/lean/tampon_alpha.py"])
    lies = organe.linked_tests(selection.selected)
    assert "scripts/tests/test_tampon_alpha.py" in lies
    assert "scripts/tests/test_scan_large.py" not in lies
    assert "tests/test_root_scan.py" not in lies
    assert "tests/test_autre.py" not in lies


# --- le temoin reel de #35110 -----------------------------------------------


def test_temoin_35110_le_test_des_pivots_est_lie_au_module_attest() -> None:
    selection = select_tests.select(ROOT, ["scripts/lean/attest_local_build.py"])
    lies = organe.linked_tests(selection.selected)
    assert "scripts/tests/test_attest_local_build_pivots.py" in lies
    assert len(lies) <= organe.DEFAULT_MAX_FILES


# --- de bout en bout, sur un depot git --------------------------------------


def test_un_test_lie_rouge_rend_un_code_non_nul(depot_git: Path) -> None:
    _write(depot_git, "scripts/lean/tampon_alpha.py", "VALEUR = 2\n")
    _git(depot_git, "commit", "-qam", "casse")
    assert organe.main(["--repo-root", str(depot_git), "--base", "HEAD~1"]) != 0


def test_un_test_lie_vert_rend_zero(depot_git: Path) -> None:
    _write(depot_git, "scripts/lean/tampon_alpha.py", "VALEUR = 1  # retouche\n")
    _git(depot_git, "commit", "-qam", "retouche")
    assert organe.main(["--repo-root", str(depot_git), "--base", "HEAD~1"]) == 0


def test_dry_run_liste_sans_jouer(depot_git: Path, capsys: pytest.CaptureFixture[str]) -> None:
    _write(depot_git, "scripts/lean/tampon_alpha.py", "VALEUR = 2\n")
    _git(depot_git, "commit", "-qam", "casse")
    rc = organe.main(["--repo-root", str(depot_git), "--base", "HEAD~1", "--dry-run"])
    out = capsys.readouterr().out
    assert rc == 0
    assert "scripts/tests/test_tampon_alpha.py" in out
    assert "1 a jouer" in out


def test_au_dela_du_plafond_rien_n_est_joue_et_le_texte_le_dit(
    depot_git: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    _write(depot_git, "scripts/lean/tampon_alpha.py", "VALEUR = 2\n")
    _git(depot_git, "commit", "-qam", "casse")
    rc = organe.main(["--repo-root", str(depot_git), "--base", "HEAD~1", "--max-files", "0"])
    out = capsys.readouterr().out
    assert rc == 0
    assert "plafond" in out


def test_un_fichier_de_test_modifie_est_ajoute_tel_quel(
    depot_git: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    _write(depot_git, "tests/test_neuf.py", "def test_ok():\n    assert True\n")
    _git(depot_git, "add", "tests/test_neuf.py")
    _git(depot_git, "commit", "-q", "-m", "test neuf")
    rc = organe.main(["--repo-root", str(depot_git), "--base", "HEAD~1", "--dry-run"])
    out = capsys.readouterr().out
    assert rc == 0
    assert "tests/test_neuf.py" in out


# --- les fiches de registre (donnees, pas modules) ---------------------------


def test_un_registre_modifie_selectionne_les_tests_qui_le_citent(
    depot_git: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Un registre n'est pas un module, mais un test qui cite son chemin est son temoin."""
    _write(depot_git, "scripts/ci/registre.yaml", "a: 1\n")
    _write(
        depot_git,
        "scripts/tests/test_registre.py",
        "# relit scripts/ci/registre.yaml\ndef test_registre():\n    assert True\n",
    )
    _git(depot_git, "add", "-A")
    _git(depot_git, "commit", "-q", "-m", "registre")
    rc = organe.main(["--repo-root", str(depot_git), "--base", "HEAD~1", "--dry-run"])
    out = capsys.readouterr().out
    assert rc == 0
    assert "scripts/tests/test_registre.py" in out
    assert "1 donnee(s)" in out


def test_une_collecte_en_echec_rouge_sans_jouer_les_tests(
    depot_git: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Classe #35189 : un import oublie est un echec de collecte, nomme comme tel."""
    _write(
        depot_git,
        "scripts/tests/test_import_manquant.py",
        "import module_qui_nexiste_pas\ndef test_x():\n    assert True\n",
    )
    _git(depot_git, "add", "-A")
    _git(depot_git, "commit", "-q", "-m", "import casse")
    rc = organe.main(["--repo-root", str(depot_git), "--base", "HEAD~1"])
    err = capsys.readouterr().err
    assert rc != 0
    assert "collecte en echec" in err


def test_un_budget_de_temps_atteint_rend_un_verdict_neutre(
    depot_git: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Le garde est leger : un budget coupe le jeu, la suite lourde reste le filet."""
    _write(
        depot_git,
        "scripts/tests/test_lent.py",
        "import time\ndef test_lent():\n    time.sleep(30)\n",
    )
    _git(depot_git, "add", "-A")
    _git(depot_git, "commit", "-q", "-m", "test lent")
    rc = organe.main(["--repo-root", str(depot_git), "--base", "HEAD~1",
                      "--run-budget", "2"])
    err = capsys.readouterr().err
    assert rc == 0
    assert "budget de temps atteint" in err


def test_aucun_module_py_change_rend_zero(
    depot_git: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    _write(depot_git, "notes.md", "x\n")
    _git(depot_git, "add", "notes.md")
    _git(depot_git, "commit", "-q", "-m", "doc")
    rc = organe.main(["--repo-root", str(depot_git), "--base", "HEAD~1"])
    out = capsys.readouterr().out
    assert rc == 0
    assert "aucun test lie" in out


def test_racine_introuvable_rend_deux(tmp_path: Path) -> None:
    assert organe.main(["--repo-root", str(tmp_path / "absent"), "--base", "HEAD"]) == 2


def test_diff_illisible_rend_deux(tmp_path: Path) -> None:
    assert organe.main(["--repo-root", str(tmp_path), "--base", "HEAD"]) == 2


# --- l'environnement enfant : canaux de body de la PR retires (#35339) ------


def test_child_env_retire_les_canaux_de_body_de_la_pr() -> None:
    env = {
        "PATH": "/usr/bin",
        "MD_CONTENT_LOSS_PR_BODY": "corps de la PR du job",
        "COLLAPSE_PR_BODY": "corps de la PR du job",
        "FAST_LANE_PR_BODY": "corps de la PR du job",
        "MD_CONTENT_LOSS_PR_BODY_FILE": "/tmp/body.md",
    }
    enfant = organe.child_env(env)
    assert "MD_CONTENT_LOSS_PR_BODY" not in enfant
    assert "COLLAPSE_PR_BODY" not in enfant
    assert "FAST_LANE_PR_BODY" not in enfant
    assert enfant["PATH"] == "/usr/bin"
    assert enfant["MD_CONTENT_LOSS_PR_BODY_FILE"] == "/tmp/body.md"


def test_tout_canal_de_body_du_workflow_finit_par_le_suffixe() -> None:
    """La regle de `child_env` couvre les canaux que le job exporte vraiment."""
    import yaml

    workflow = yaml.safe_load(
        (ROOT / ".github" / "workflows" / "always-on-guards.yml").read_text(encoding="utf-8")
    )
    etapes = [
        s
        for job in workflow.get("jobs", {}).values()
        for s in job.get("steps", [])
        if s.get("id") == "fastlane"
    ]
    assert etapes, "etape fastlane introuvable dans always-on-guards.yml"
    canaux = [
        cle
        for cle, valeur in (etapes[0].get("env") or {}).items()
        if "pull_request.body" in str(valeur)
    ]
    assert canaux, "aucun canal de body dans l'etape fastlane"
    assert all(c.endswith(organe.BODY_ENV_SUFFIX) for c in canaux), canaux


def test_un_canal_de_body_du_job_n_atteint_pas_les_tests_joues(
    depot_git: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _write(
        depot_git,
        "scripts/tests/test_tampon_alpha.py",
        "import os\n"
        "import sys\n"
        "from pathlib import Path\n"
        "sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'lean'))\n"
        "from tampon_alpha import VALEUR\n"
        "def test_valeur():\n"
        "    assert VALEUR == 1\n"
        "def test_sans_corps_de_pr_du_job():\n"
        "    assert 'MD_CONTENT_LOSS_PR_BODY' not in os.environ\n",
    )
    _git(depot_git, "add", "-A")
    _git(depot_git, "commit", "-q", "-m", "test hermetique")
    _write(depot_git, "scripts/lean/tampon_alpha.py", "VALEUR = 1  # retouche\n")
    _git(depot_git, "commit", "-qam", "retouche")
    monkeypatch.setenv("MD_CONTENT_LOSS_PR_BODY", "corps de la PR du job")
    assert organe.main(["--repo-root", str(depot_git), "--base", "HEAD~1"]) == 0
