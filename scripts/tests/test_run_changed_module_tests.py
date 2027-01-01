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
5. la phase de COLLECTE precede la phase de tests et distingue deux causes :
   un module du depot introuvable (deplace, renomme, import oublie : classe
   #35189) est un echec de collecte, nomme, et aucun test n'est joue ; une
   bibliotheque externe absente de la voie rapide (numpy, torch) rend un
   verdict NEUTRE pour ce seul fichier, nomme, et les autres fichiers sont
   joues ;
6. `missing_module_names` lit le nom dans `No module named '...'` et
   `repo_owns_module` cherche un `<nom>.py` ou un `<nom>/` suivi a HEAD, ou
   suivi a la base (un module renomme par la PR n'est plus a HEAD) ;
7. un « script de test » lie (il s'importe sans definir de test : exit 5 sans
   motif de saut) que la PR n'a pas modifie est NEUTRE, nomme (#36428) ;
   modifie par la PR, il reste rouge.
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


def test_missing_module_names_lit_le_nom_dans_la_sortie() -> None:
    out = (
        "ERROR collecting scripts/tests/test_x.py\n"
        "E   ModuleNotFoundError: No module named 'numpy'\n"
        'E   ModuleNotFoundError: No module named "torch"\n'
        "E   ModuleNotFoundError: No module named 'numpy'\n"
    )
    assert organe.missing_module_names(out) == ["numpy", "torch"]


def test_repo_owns_module_lit_head_et_la_base(depot_git: Path) -> None:
    assert organe.repo_owns_module(depot_git, "tampon_alpha") is True
    assert organe.repo_owns_module(depot_git, "numpy") is False
    _git(depot_git, "rm", "-q", "scripts/lean/tampon_alpha.py")
    _git(depot_git, "commit", "-q", "-m", "retrait")
    assert organe.repo_owns_module(depot_git, "tampon_alpha") is False
    base = organe.files_at(depot_git, "HEAD~1")
    assert organe.repo_owns_module(depot_git, "tampon_alpha", base) is True


def test_une_collecte_en_echec_rouge_sans_jouer_les_tests(
    depot_git: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Classe #35189 : un module du depot introuvable est un echec de collecte."""
    _write(
        depot_git,
        "scripts/tests/test_import_local_casse.py",
        "from tampon_alpha import VALEUR\n"
        "def test_x():\n    assert VALEUR == 1\n",
    )
    _git(depot_git, "add", "-A")
    _git(depot_git, "commit", "-q", "-m", "import casse")
    rc = organe.main(["--repo-root", str(depot_git), "--base", "HEAD~1"])
    err = capsys.readouterr().err
    assert rc != 0
    assert "collecte en echec" in err
    assert "module du depot introuvable : tampon_alpha" in err


def test_un_module_local_deplace_rend_rouge(
    depot_git: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Module du depot renomme par la PR, temoin non mis a jour : rouge.

    Le module n'est plus suivi a HEAD, mais il l'etait a la base : c'est un
    module du depot, pas une bibliotheque externe.
    """
    temoin = (
        "import sys\n"
        "from pathlib import Path\n"
        "sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'lean'))\n"
        "from tampon_deplace import VALEUR\n"
        "def test_valeur():\n    assert VALEUR == 1\n"
    )
    _write(depot_git, "scripts/lean/tampon_deplace.py", "VALEUR = 1\n")
    _write(depot_git, "scripts/tests/test_tampon_deplace.py", temoin)
    _git(depot_git, "add", "-A")
    _git(depot_git, "commit", "-q", "-m", "temoin")
    (depot_git / "scripts/lean/tampon_deplace.py").rename(
        depot_git / "scripts/lean/tampon_deplace_v2.py")
    _write(depot_git, "scripts/tests/test_tampon_deplace.py",
           temoin.replace("VALEUR == 1", "VALEUR == 1  # retouche"))
    _git(depot_git, "add", "-A")
    _git(depot_git, "commit", "-q", "-m", "deplacement")
    rc = organe.main(["--repo-root", str(depot_git), "--base", "HEAD~1"])
    err = capsys.readouterr().err
    assert rc != 0
    assert "collecte en echec" in err
    assert "module du depot introuvable : tampon_deplace" in err


def test_une_bibliotheque_externe_absente_rend_un_verdict_neutre(
    depot_git: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Bibliotheque absente de la voie rapide (numpy, torch) : neutre et nomme.

    Le fichier fautif est ecarte, les autres fichiers selectionnes sont joues.
    """
    _write(depot_git, "scripts/lean/tampon_alpha.py", "VALEUR = 1  # retouche\n")
    _write(
        depot_git,
        "scripts/tests/test_biblio_externe.py",
        "import bibliotheque_absente_de_la_voie_rapide\n"
        "def test_x():\n    assert True\n",
    )
    _git(depot_git, "add", "-A")
    _git(depot_git, "commit", "-q", "-m", "biblio absente")
    rc = organe.main(["--repo-root", str(depot_git), "--base", "HEAD~1"])
    captured = capsys.readouterr()
    assert rc == 0
    assert "NEUTRE scripts/tests/test_biblio_externe.py" in captured.out
    assert "bibliotheque_absente_de_la_voie_rapide" in captured.out
    assert "1 joue(s)" in captured.out


def test_suite_of_nomme_le_dossier_de_lancement_et_la_suite() -> None:
    """Le cas du depot : deux suites sous `ICT-Series`, un seul lancement."""
    serie = "MyIA.AI.Notebooks/IIT/ICT-Series"
    assert organe.suite_of(ROOT, f"{serie}/tests/test_x.py") == (serie, serie)
    assert organe.suite_of(ROOT, f"{serie}/ict/tests/test_x.py") == (
        serie, f"{serie}/ict/tests")
    assert organe.suite_of(ROOT, "scripts/tests/test_x.py") == ("", "")


def test_une_suite_se_joue_depuis_son_dossier(
    depot_git: Path, capfd: pytest.CaptureFixture[str]
) -> None:
    """Une suite garde ses propres paquets, meme homonymes de ceux de la racine.

    Le `conftest.py` de la racine importe le paquet `scripts/` de la racine : le
    `scripts.outil` de la suite devenait introuvable (#36067), et `noyau`,
    importable depuis le dossier de la suite, aussi (#35809).
    """
    _write(depot_git, "scripts/__init__.py")
    _write(depot_git, "conftest.py", "import scripts\n")
    _write(depot_git, "serie/pyproject.toml", "[project]\nname = 'serie'\n")
    _write(depot_git, "serie/noyau/__init__.py", "UN = 1\n")
    _write(depot_git, "serie/scripts/__init__.py")
    _write(depot_git, "serie/scripts/outil.py", "DEUX = 2\n")
    _git(depot_git, "add", "-A")
    _git(depot_git, "commit", "-q", "-m", "serie")
    _write(depot_git, "scripts/lean/tampon_alpha.py", "VALEUR = 1  # retouche\n")
    _write(
        depot_git,
        "serie/tests/test_suite.py",
        "from noyau import UN\n"
        "from scripts.outil import DEUX\n"
        "def test_suite():\n    assert UN + DEUX == 3\n",
    )
    _git(depot_git, "add", "-A")
    _git(depot_git, "commit", "-q", "-m", "test de la suite")
    argv = ["--repo-root", str(depot_git), "--base", "HEAD~1"]
    assert organe.main(argv) == 0
    assert capfd.readouterr().out.count("1 passed") == 2

    _write(depot_git, "serie/noyau/__init__.py", "UN = 7\n")
    assert organe.main(argv) == 1


def test_un_module_saute_a_la_collecte_est_neutre_avec_sa_raison(
    depot_git: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """`importorskip` rend 5 : ce n'est pas un echec. Un fichier vide, si."""
    _write(depot_git, "scripts/lean/tampon_alpha.py", "VALEUR = 1  # retouche\n")
    _write(depot_git, "serie/pyproject.toml", "[project]\nname = 'serie'\n")
    _write(
        depot_git,
        "serie/tests/test_saute.py",
        "import pytest\n"
        "pytest.importorskip('bibliotheque_absente', reason='demande une carte')\n"
        "def test_x():\n    assert True\n",
    )
    _git(depot_git, "add", "-A")
    _git(depot_git, "commit", "-q", "-m", "module saute")
    argv = ["--repo-root", str(depot_git), "--base", "HEAD~1"]
    assert organe.main(argv) == 0
    out = capsys.readouterr().out
    assert "NEUTRE serie/tests/test_saute.py : module saute a la collecte" in out
    assert "demande une carte" in out
    assert "1 joue(s)" in out

    _write(depot_git, "serie/tests/test_saute.py", "VIDE = True\n")
    assert organe.main(argv) == organe.NO_TESTS_COLLECTED
    assert "collecte en echec : serie/tests/test_saute.py" in capsys.readouterr().err


def test_un_script_de_test_non_modifie_sans_test_pytest_est_neutre(
    depot_git: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Script de test lie par `R5-suite-locale`, non modifie par la PR : neutre (#36428).

    Mesure du 01/01 : `dm_test.py` et `m11c_sharpe_test.py`, dans le dossier du
    module neuf de la PR, s'importent sans exposer aucun test pytest (exit 5,
    sans motif de saut). Leur zero est celui de la base : la PR n'a rien fait
    disparaitre. Modifie par la PR, le meme fichier reste rouge.
    """
    _write(depot_git, "scripts/lean/tampon_gamma.py", "VALEUR = 3\n")
    _write(depot_git, "scripts/lean/rapport_delta_test.py", "BILAN = 'script de test'\n")
    _git(depot_git, "add", "-A")
    _git(depot_git, "commit", "-q", "-m", "script de test a la base")
    _write(depot_git, "scripts/lean/tampon_gamma.py", "VALEUR = 3  # retouche\n")
    _git(depot_git, "commit", "-qam", "retouche")
    argv = ["--repo-root", str(depot_git), "--base", "HEAD~1"]

    # Le lien est bien celui de la mesure : un dossier commun, rien d'autre.
    selection = select_tests.select(depot_git, ["scripts/lean/tampon_gamma.py"])
    assert organe.linked_tests(selection.selected) == ["scripts/lean/rapport_delta_test.py"]

    assert organe.main(argv) == 0
    out = capsys.readouterr().out
    assert "NEUTRE scripts/lean/rapport_delta_test.py : aucun test pytest" in out
    assert "aucun fichier collectable : 1 neutre(s)" in out

    # Controle negatif : modifie par la PR, le meme fichier reste rouge.
    _write(depot_git, "scripts/lean/rapport_delta_test.py",
           "BILAN = 'script de test'  # retouche\n")
    _git(depot_git, "commit", "-qam", "script retouche")
    assert organe.main(argv) == organe.NO_TESTS_COLLECTED
    assert "collecte en echec : scripts/lean/rapport_delta_test.py" in capsys.readouterr().err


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


# --- les tests qu'aucune jambe de CI ne collecte (#35521) -------------------


def _inventaire(root: Path, contenu: str) -> None:
    _write(root, organe.INVENTORY, contenu)
    _git(root, "add", organe.INVENTORY)
    _git(root, "commit", "-q", "-m", "inventaire")


def test_un_test_que_la_ci_ne_joue_pas_est_ecarte_et_nomme(
    depot_git: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Le test lie est ROUGE ; declare `unplayed`, il ne se joue pas -- et il
    est nomme, jamais tu."""
    _inventaire(depot_git, '{"unplayed": ["scripts/tests/test_tampon_alpha.py"]}')
    _write(depot_git, "scripts/lean/tampon_alpha.py", "VALEUR = 2\n")
    _git(depot_git, "commit", "-qam", "casse")
    rc = organe.main(["--repo-root", str(depot_git), "--base", "HEAD~1"])
    out = capsys.readouterr().out
    assert rc == 0
    assert "ecarte, aucune jambe de CI ne le joue : scripts/tests/test_tampon_alpha.py" in out
    assert "aucun test lie" in out


def test_un_inventaire_qui_ne_cite_pas_le_test_ne_change_rien(depot_git: Path) -> None:
    """Temoin negatif : le meme rouge, non declare, reste rouge."""
    _inventaire(depot_git, '{"unplayed": ["scripts/tests/test_un_autre.py"]}')
    _write(depot_git, "scripts/lean/tampon_alpha.py", "VALEUR = 2\n")
    _git(depot_git, "commit", "-qam", "casse")
    assert organe.main(["--repo-root", str(depot_git), "--base", "HEAD~1"]) != 0


@pytest.mark.parametrize("contenu", ["{", "{}"])
def test_un_inventaire_illisible_ne_passe_pas_vert(depot_git: Path, contenu: str) -> None:
    _inventaire(depot_git, contenu)
    with pytest.raises((ValueError, KeyError)):
        organe.unplayed_tests(depot_git)


def test_l_inventaire_du_depot_porte_le_cas_fondateur() -> None:
    ecartes = organe.unplayed_tests(ROOT)
    assert (
        "MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/prover/test_fleet_bench.py" in ecartes
    )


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
