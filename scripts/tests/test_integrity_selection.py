"""Tests de la selection des tests d'integrite joues sur l'arbre fusionne.

Le module est une fonction PURE : ces tests n'ont besoin ni de disque, ni
de reseau, ni d'horloge. Le cas fondateur est le fail-CLOSED : un chemin
modifie que personne ne declare fait jouer TOUTE la suite.
"""

import importlib.util
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SELECTION_PATH = HERE.parent / "coordination" / "integrity_selection.py"
ORGAN_PATH = HERE.parent / "coordination" / "premerge_combined_check.py"

_spec = importlib.util.spec_from_file_location("integrity_selection_under_test",
                                               SELECTION_PATH)
sel = importlib.util.module_from_spec(_spec)
sys.modules["integrity_selection_under_test"] = sel
_spec.loader.exec_module(sel)

_spec_organ = importlib.util.spec_from_file_location("premerge_under_test",
                                                      ORGAN_PATH)
pc = importlib.util.module_from_spec(_spec_organ)
sys.modules["premerge_under_test"] = pc
_spec_organ.loader.exec_module(pc)

ENTREES = list(pc.INTEGRITY_TESTS)


def test_le_diff_vide_fait_jouer_toute_la_suite():
    assert sel.selectionner(ENTREES, []) == ENTREES


def test_un_chemin_non_declare_fait_jouer_toute_la_suite():
    """Fail-CLOSED : un chemin inconnu declenche la liste ENTIERE."""
    assert sel.selectionner(ENTREES, ["config/inconnu.binaire"]) == ENTREES


def test_un_test_sans_lecture_declaree_est_toujours_joue():
    """On ne suppose pas qu'un test sans declaration ne lit rien."""
    entraie = "scripts/tests/test_inconnu_de_la_selection.py"
    assert sel.selectionner([entraie], ["docs/une-note.md"]) == [entraie]


def test_la_selection_reduit_la_suite_quand_le_diff_est_connu():
    modifies = ["MyIA.AI.Notebooks/GameTheory/jeu-du-tictactac.lean"]
    retenues = sel.selectionner(ENTREES, modifies)
    assert retenues, "un diff connu ne doit pas vider la selection"
    # L'action heal-worktree ne lit que .github/ : elle ne joue pas.
    assert "scripts/tests/test_heal_worktree_action.py" not in retenues
    # L'inventaire Lean lit les .lean : il joue.
    assert "scripts/lean/tests/test_check_lean_inventory.py" in retenues


def test_le_diff_deterministe_ne_change_pas_la_selection():
    modifies = ["scripts/ci/un_garde.py"]
    assert sel.selectionner(ENTREES, modifies) == sel.selectionner(ENTREES, modifies)


def test_la_selection_ne_depend_que_des_deux_entrees():
    """Purete : meme entrees, meme sortie ; les entrees ne sont pas modifiees."""
    avant = list(ENTREES)
    sel.selectionner(ENTREES, ["scripts/ci/un_garde.py"])
    assert ENTREES == avant


def test_tout_test_d_integrite_declare_ses_lectures():
    """Le cliquet : un test ajoute a la suite sans declaration fait rougir.

    Sans ce temoin, un test d'integrite nouveau disparaitrait
    silencieusement de la selection -- c'est-a-dire qu'un test qui devrait
    garder une PR ne le ferait plus.
    """
    declares = {sel.fichier_de(entree) for entree in ENTREES}
    non_declares = sorted(f for f in declares if f not in sel.LECTURES)
    assert not non_declares, (
        "test(s) d'integrite sans lecture declaree : "
        + ", ".join(non_declares)
    )


def test_chaque_lecture_declaree_est_un_motif_non_vide():
    for fichier, motifs in sel.LECTURES.items():
        assert motifs, f"{fichier} declare une lecture vide"


def test_les_jeux_de_lectures_sont_larges():
    """Chaque jeu couvre au moins un prefixe de dossier ou une extension.

    Un jeu trop etroit (un seul fichier exact) met en danger : le test
    jouerait moins souvent qu'il ne le doit. La surface est relue a la main,
    ce temoin en garde la forme.
    """
    for fichier, motifs in sel.LECTURES.items():
        assert any(motif == "**" or motif.endswith("/**") or motif.startswith("*.")
                   for motif in motifs), (
            f"{fichier} : jeu trop etroit ({', '.join(motifs)})"
        )


def test_le_semantique_des_motifs():
    assert sel.matche("scripts/ci/x.py", "scripts/**")
    assert not sel.matche("scriptsx/ci/x.py", "scripts/**")
    assert sel.matche("MyIA.AI.Notebooks/GameTheory/x.md", "MyIA.AI.Notebooks/**")
    assert sel.matche("a/b/c.lean", "*.lean")
    assert sel.matche("a/b/c.lean", "**/c.lean")
    assert sel.matche("scripts/ci/x.py", "scripts/ci/x.py")
    assert not sel.matche("scripts/ci/y.py", "scripts/ci/x.py")


def test_le_motif_arbre_entier_touche_tout():
    assert sel.matche("scripts/ci/x.py", "**")
    assert sel.matche("MyIA.AI.Notebooks/x.ipynb", "**")


def test_un_test_qui_lit_l_arbre_entier_est_toujours_joue():
    """L instrument anti-entropie inventorie le depot : son verdict ne
    depend pas du diff, donc le test se joue quel que soit le diff."""
    entrees = ["scripts/tests/test_anti_entropy_register.py::test_x"]
    for modifies in (["scripts/ci/un_garde.py"],
                     ["MyIA.AI.Notebooks/GameTheory/x.ipynb"],
                     ["docs/une-note.md"]):
        assert "scripts/tests/test_anti_entropy_register.py::test_x" in \
            sel.selectionner(entrees, modifies)


def test_le_chemin_hors_champ_est_connu_mais_played_by_nobody():
    """Un chemin declare hors-champ ne declenche pas le fail-CLOSED."""
    assert sel.chemin_connu("une/table.csv")
    assert not sel.chemin_connu("config/inconnu.binaire")


def test_le_fichier_d_une_entree_avec_noeud():
    assert sel.fichier_de("scripts/tests/x.py::test_y") == "scripts/tests/x.py"
    assert sel.fichier_de("scripts/tests/x.py") == "scripts/tests/x.py"
