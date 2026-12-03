"""Le picker voit les jambes d'une matrice (#29389).

Le job `Scripts Tests (CPU)` porte une `strategy.matrix.shard: [1, 2]` :
GitHub rend un check-run par jambe -- `Scripts Tests (CPU) (1)` et
`Scripts Tests (CPU) (2)`. Le nom DECLARE du job n'apparait donc plus tel
quel dans le rollup.

`_WORKFLOW_YML_TO_CHECK_NAMES` declare le nom DECLARE. La propagation
« workflow rouge sur `main` » -> « check rouge » compare le nom declare au
nom OBSERVE : sans resolution de la jambe, une jambe rouge de `main` ne
serait jamais designee, et le picker enverrait la lane reparer un rouge
qui n'est pas le sien.

Ces tests sont purs : aucune lecture reseau, aucun `gh`.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))

import pick_idle_grain as pig  # noqa: E402

DECLARE = "Scripts Tests (CPU)"


def test_les_jambes_observees_sont_designees_par_le_nom_declare():
    names = {DECLARE + " (1)", DECLARE + " (2)", "PR gate"}
    assert pig._observed_legs(names, DECLARE) == {DECLARE + " (1)", DECLARE + " (2)"}


def test_le_nom_declare_lui_meme_reste_designable():
    """Avant la matrice, le nom observe PORTait le nom declare tel quel."""
    names = {DECLARE, "PR gate"}
    assert pig._observed_legs(names, DECLARE) == {DECLARE}


def test_un_autre_check_n_est_pas_designe():
    names = {"PR gate", "Always-on guards"}
    assert pig._observed_legs(names, DECLARE) == set()


def test_le_mapping_declare_bien_le_job_du_cpu():
    assert DECLARE in pig._WORKFLOW_YML_TO_CHECK_NAMES["scripts-tests.yml"]


def test_le_suffixe_non_numerique_ne_cree_pas_de_jambe():
    """`(CPU)` n'est pas numerique : le nom declare ne se resout pas en lui-meme."""
    names = {"Autres Tests (CPU)", "PR gate"}
    assert pig._observed_legs(names, DECLARE) == set()
