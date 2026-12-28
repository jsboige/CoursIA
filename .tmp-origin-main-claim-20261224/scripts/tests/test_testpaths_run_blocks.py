"""Tests de classification des commandes pytest dans les blocs run."""
import sys
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import testpaths_inventory as inv  # noqa: E402


class TestCoupeDesBlocsRun:
    """Ce qu'un bloc `run:` couvre, et ce qu'il ne fait que sonder."""

    def test_un_bloc_d_execution_va_en_covered(self):
        """Un step d'exécution pure met ses cibles en covered, jamais en floor."""
        texte = (
            "        run: |\n"
            "          pytest scripts/tests scripts/lean/tests --tb=short -q\n"
        )
        covered, floors = inv.partition_run_blocks(texte)
        assert "scripts/tests" in covered
        assert "scripts/lean/tests" in covered
        assert "scripts/tests" not in floors

    def test_un_bloc_de_collecte_va_en_floor(self):
        """Un step `--collect-only` ne COUVRE pas : il ne fait que sonder."""
        texte = (
            "        run: |\n"
            "          N=$(python -m pytest scripts/audit/tests "
            "--collect-only -q 2>/dev/null)\n"
        )
        covered, floors = inv.partition_run_blocks(texte)
        assert "scripts/audit/tests" not in covered
        assert "scripts/audit/tests" in floors

    def test_les_lignes_neutres_n_invalident_pas_le_floor(self):
        """`if`, `echo`, `exit` et `fi` qui citent `--collect-only` sont neutres."""
        texte = (
            "- name: Audit floor\n"
            "        run: |\n"
            "          N=$(python -m pytest scripts/audit/tests "
            "--collect-only -q 2>/dev/null)\n"
            "          if [ -z \"$N\" ] || [ \"$N\" -eq 0 ]; then\n"
            "            echo \"::error::--collect-only returned no tests.\"\n"
            "            exit 1\n"
            "          fi\n"
        )
        covered, floors = inv.partition_run_blocks(texte)
        assert "scripts/audit/tests" in floors
        assert "scripts/audit/tests" not in covered

    def test_un_bloc_qui_melange_collecte_et_execution_est_couvert(self):
        """Un vrai pytest sans `--collect-only` rend le bloc couvert."""
        texte = (
            "        run: |\n"
            "          python -m pytest scripts/audit/tests --collect-only -q\n"
            "          pytest scripts/lean/tests -q\n"
        )
        covered, floors = inv.partition_run_blocks(texte)
        assert "scripts/lean/tests" in covered
        assert "scripts/lean/tests" not in floors
        assert "scripts/audit/tests" in floors
        assert "scripts/audit/tests" not in covered

    def test_commandes_multilignes_de_roles_distincts(self):
        texte = (
            "        run: |\n"
            "          python -m pytest \\\n"
            "            scripts/audit/tests \\\n"
            "            --collect-only -q\n"
            "          echo scripts/fantome/tests\n"
            "          pytest \\\n"
            "            scripts/lean/tests -q\n"
        )
        covered, floors = inv.partition_run_blocks(texte)
        assert "scripts/audit/tests" in floors
        assert "scripts/audit/tests" not in covered
        assert "scripts/lean/tests" in covered
        assert "scripts/fantome/tests" not in covered | floors

    def test_lanceur_controles_reste_couvert(self):
        texte = (
            "        run: |\n"
            "          python scripts/ci/run_control_tests.py \\\n"
            "            --pytest-arg=-v \\\n"
            "            scripts/secrets/tests/test_control.py\n"
        )
        covered, floors = inv.partition_run_blocks(texte)
        assert "scripts/secrets/tests/test_control.py" in covered
        assert "scripts/secrets/tests/test_control.py" not in floors

    def test_lanceur_controles_collecte_seule(self):
        texte = (
            "        run: |\n"
            "          python scripts/ci/run_control_tests.py \\\n"
            "            --pytest-arg=--collect-only \\\n"
            "            scripts/secrets/tests/test_control.py\n"
        )
        covered, floors = inv.partition_run_blocks(texte)
        assert "scripts/secrets/tests/test_control.py" in floors
        assert "scripts/secrets/tests/test_control.py" not in covered

    def test_collecte_inline_ne_couvre_pas(self):
        covered, floors = inv.partition_run_blocks(
            "        run: pytest scripts/audit/tests --collect-only -q\n"
        )
        assert "scripts/audit/tests" in floors
        assert "scripts/audit/tests" not in covered

    def test_deux_blocs_freres_sont_isoles(self):
        """Un floor et un run principal dans deux steps frères ne se melent pas."""
        texte = (
            "      - name: Audit floor\n"
            "        run: |\n"
            "          N=$(python -m pytest scripts/audit/tests "
            "--collect-only -q 2>/dev/null)\n"
            "      - name: Real coverage\n"
            "        run: |\n"
            "          pytest \\\n"
            "            scripts/tests \\\n"
            "            scripts/lean/tests \\\n"
            "            --tb=short -q\n"
        )
        covered, _floors = inv.partition_run_blocks(texte)
        assert "scripts/audit/tests" not in covered
        assert "scripts/tests" in covered

    def test_un_run_inline_est_une_cible_couverte(self):
        """Un `run: pytest <chemin>` sur une ligne est une cible de couverture."""
        covered, floors = inv.partition_run_blocks("        run: pytest scripts/tests -q\n")
        assert "scripts/tests" in covered
        assert not floors

    def test_une_cible_entre_guillemets_est_retiree_des_guillemets(self):
        """Une cible entre guillemets EST jouée (#26759)."""
        covered, _floors = inv.partition_run_blocks(
            '        run: pytest "scripts/tests/test_adk_runtime_contracts.py" -q\n'
        )
        assert "scripts/tests/test_adk_runtime_contracts.py" in covered

    def test_les_drapeaux_et_variables_ne_sont_pas_des_cibles(self):
        """Un drapeau (`-q`) et une variable (`$N`) ne sont jamais des cibles."""
        cibles: set[str] = set()
        inv.maybe_target("-q", cibles)
        inv.maybe_target("$N", cibles)
        inv.maybe_target("\\", cibles)
        assert not cibles

    def test_un_texte_vide_ne_donne_rien(self):
        """Un texte vide ne couvre rien et ne sonde rien."""
        assert inv.partition_run_blocks("") == (set(), set())

    def test_un_texte_sans_bloc_run_ne_donne_rien(self):
        """Un fichier sans bloc `run:` ne couvre rien."""
        texte = "# un commentaire qui cite scripts/tests\nname: t\njobs: {}\n"
        assert inv.partition_run_blocks(texte) == (set(), set())

    def test_maybe_target_accepte_un_chemin_avec_un_slash(self):
        """Un token contenant un `/` est un chemin relatif."""
        cibles: set[str] = set()
        inv.maybe_target("scripts/tests", cibles)
        assert cibles == {"scripts/tests"}

    def test_maybe_target_accepte_un_fichier_py(self):
        """Un token qui finit en `.py` est un fichier de test."""
        cibles: set[str] = set()
        inv.maybe_target("scripts/tests/test_a.py", cibles)
        assert cibles == {"scripts/tests/test_a.py"}

    def test_maybe_target_accepte_un_token_nu_sans_shell(self):
        """Un token nu sans slash ni caractère shell est un chemin (#14615)."""
        cibles: set[str] = set()
        inv.maybe_target("GradeBookApp", cibles)
        assert cibles == {"GradeBookApp"}
