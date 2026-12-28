"""Tests du module pur de mesure de la dérive de noyau (#26364, tranche T7).

Le module 'scripts/notebook_tools/kernel_drift_measure.py' porte la COUCHE DE
MESURE de la dérive : ce qui se décide, à partir de structures DÉJÀ LUES. Il
ne parle à personne : ni réseau, ni disque, ni horloge, ni journal, ni code de
sortie. Ces tests pintent les trois propriétés qui rendent ce contrat
tenable : la DÉCISION est exacte (cas nominaux, bords, entrées vides ou
absentes, et les cas propres au domaine) ; la PURETE est vérifiée sur l'ARBRE
SYNTAXIQUE du module, avec son TÉMOIN NÉGATIF ; l'ORGANE expose toujours les
noms extraits, et tranche bien dans le module (témoin du câblage).
"""

import ast
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import kernel_drift_measure as kdm  # noqa: E402

CHEMIN_MODULE = Path(kdm.__file__)

MARQUEUR = ("# kernel-drift: machine -- temps d'horloge murale "
            "(perf_counter), non reproductible\n")


# --- outils de construction ------------------------------------------------


def _cell(cid=None, source="x()\n", output=None, kind="code"):
    cell = {"cell_type": kind, "execution_count": 1, "source": source,
            "outputs": ([] if output is None else
                        [{"output_type": "stream", "name": "stdout",
                          "text": output}])}
    if cid is not None:
        cell["id"] = cid
    return cell


def _nb(cells=None, kernel="python3", version="3.13.3"):
    return {
        "cells": [] if cells is None else cells,
        "metadata": {
            "kernelspec": {"name": kernel, "display_name": "Python 3"},
            "language_info": {"version": version},
        },
        "nbformat": 4,
        "nbformat_minor": 5,
    }
# --- les déclarations non reproductibles (#29907) ---------------------------


def test_le_marqueur_est_lu_avec_sa_classe_et_sa_justification():
    declarations, erreurs = kdm.declared_non_reproducible_cells(
        _nb([_cell("boot", MARQUEUR + "mesure()\n", "[1.629, 2.135]")]))
    assert erreurs == []
    assert declarations == {
        "boot": {"class": "machine",
                 "justification": ("temps d'horloge murale (perf_counter), "
                                   "non reproductible")},
    }


def test_un_marqueur_sans_justification_est_quand_meme_une_declaration():
    declarations, erreurs = kdm.declared_non_reproducible_cells(
        _nb([_cell("boot", "# kernel-drift: stochastic\nx()\n")]))
    assert erreurs == []
    assert declarations["boot"] == {"class": "stochastic", "justification": ""}


def test_une_classe_inconnante_n_exempte_rien_et_est_signalee():
    declarations, erreurs = kdm.declared_non_reproducible_cells(
        _nb([_cell("boot", "# kernel-drift: timing -- horloge\nx()\n")]))
    assert declarations == {}
    assert len(erreurs) == 1
    assert erreurs[0]["cell"] == "boot"
    assert erreurs[0]["class"] == "timing"
    assert "classe inconnue" in erreurs[0]["reason"]


def test_un_marqueur_sur_une_cellule_sans_id_est_signale():
    cell = _cell(None, MARQUEUR + "x()\n")
    declarations, erreurs = kdm.declared_non_reproducible_cells(_nb([cell]))
    assert declarations == {}
    assert erreurs and erreurs[0]["cell"] is None
    assert "sans id" in erreurs[0]["reason"]


def test_un_marqueur_dans_une_cellule_markdown_est_ignore():
    nb = _nb([_cell("md", MARQUEUR, kind="markdown"), _cell("boot")])
    declarations, erreurs = kdm.declared_non_reproducible_cells(nb)
    assert declarations == {}
    assert erreurs == []


def test_une_source_en_liste_est_lue_comme_une_source_en_texte():
    en_liste = _nb([_cell("boot", [MARQUEUR, "x()\n"])])
    en_texte = _nb([_cell("boot", MARQUEUR + "x()\n")])
    assert kdm.declared_non_reproducible_cells(en_liste) == (
        kdm.declared_non_reproducible_cells(en_texte))


def test_un_carnet_vide_ou_sans_cellule_ne_declaire_rien():
    assert kdm.declared_non_reproducible_cells(_nb([])) == ({}, [])
    assert kdm.declared_non_reproducible_cells({}) == ({}, [])


def test_une_liste_de_cellules_absente_leve_comme_avant():
    """Le module TRANSPORTE le comportement de l'organe, il ne le corrige pas.

    Une cellule 'cells' a None lève une TypeError -- exactement comme dans
    l'organe d'avant. Le refactor ne doit pas changer le comportement
    observable : ce test le verrouille pour que l'écart soit visible s'il
    apparaît un jour.
    """
    with pytest.raises(TypeError):
        kdm.declared_non_reproducible_cells({"cells": None})


def test_la_classe_du_marqueur_est_insensible_a_la_casse():
    declarations, erreurs = kdm.declared_non_reproducible_cells(
        _nb([_cell("boot", "# kernel-drift: MACHINE\nx()\n")]))
    assert erreurs == []
    assert declarations["boot"]["class"] == "machine"


def test_deux_marqueurs_dans_la_meme_cellule_iennissent_le_dernier():
    declarations, _ = kdm.declared_non_reproducible_cells(
        _nb([_cell("boot", "# kernel-drift: machine\n# kernel-drift: stochastic\n")]))
    assert declarations["boot"]["class"] == "stochastic"


# --- la FORME d'une signature (#29907) --------------------------------------


def test_la_forme_ignore_les_valeurs_garde_les_arites_et_les_kinds():
    assert kdm.signature_shape(("[1.629, 2.135]",)) == kdm.signature_shape(
        ("[9.000, 8.000]",))


def test_la_forme_compte_les_arrays_et_leur_arity():
    forme = kdm.signature_shape(("[1.0, 2.0]", "[3.0]"))
    assert forme[0] == 2
    assert forme[1] == ((2, (False, False)), (1, (False,)))


def test_la_forme_distingue_le_reel_du_complexe():
    assert kdm.signature_shape(("[1.0+2.0j]",)) != kdm.signature_shape(
        ("[1.0, 2.0]",))


def test_une_signature_vide_a_une_forme_vide():
    assert kdm.signature_shape(()) == (0, ())


def test_la_forme_d_un_array_est_un_couple_arity_et_kinds():
    assert kdm._array_shape("[1.0, 2.0j]") == (2, (False, True))


# --- la tolérance numérique (1 ULP, #19961) --------------------------------


def test_un_ecart_d_un_ulp_est_du_bruit__presume_ce_nest_pas_un_drift():
    assert kdm._within_ulp(1.0, 0.9999999999999999) is True
    assert kdm._within_ulp(0.9999999999999999, 1.0) is True


def test_deux_ulps_restent_un_drift():
    assert kdm._within_ulp(1.0, 0.9999999999999998) is False


def test_les_cas_degeneres_de_la_comparaison():
    """Égalité, NaN (deux exécutions non branchées) et infini : même signe."""
    assert kdm._within_ulp(2.5, 2.5) is True
    assert kdm._within_ulp(float("nan"), float("nan")) is True
    assert kdm._within_ulp(float("nan"), 1.0) is False
    assert kdm._within_ulp(float("inf"), float("inf")) is True
    assert kdm._within_ulp(float("inf"), float("-inf")) is False


def test_un_complexe_est_compare_partie_par_partie():
    assert kdm._within_ulp(complex(1.0, 2.0), complex(1.0, 2.0)) is True
    assert kdm._within_ulp(complex(1.0, 2.0), complex(1.5, 2.0)) is False
    assert kdm._within_ulp(1.0, complex(1.0, 0.0)) is True


def test_des_signatures_equivalentes_a_un_ulp_sont_equivalentes():
    base = ("[1.0, 2.0]",)
    tete = ("[0.9999999999999999, 2.0]",)
    assert kdm._signatures_equivalent(base, tete) is True


def test_des_signatures_qui_different_de_plus_d_un_ulp_ne_sont_pas_equivalentes():
    base = ("[1.0, 2.0]",)
    tete = ("[0.9999999999999998, 2.0]",)
    assert kdm._signatures_equivalent(base, tete) is False


def test_des_signatures_de_longueurs_differentes_ne_sont_pas_equivalentes():
    assert kdm._signatures_equivalent(("[1.0]",), (("[1.0]", "[2.0]"))) is False


def test_un_token_illisible_retombe_sur_l_egalite_textuelle():
    """Fail-closed : jamais d'équivalence fabricée sur un token illisible."""
    assert kdm._signatures_equivalent(("pas un nombre",), ("pas un nombre",)) is True
    assert kdm._signatures_equivalent(("pas un nombre",), ("autre chose",)) is False


def test_les_valeurs_illisibles_ne_produisent_pas_de_tuple():
    assert kdm._parse_array_values("[1.0, pas un nombre]") is None
    assert kdm._parse_array_values("[1.0, 2.0]") == (1.0, 2.0)


def test_un_token_complexe_est_parse_comme_un_complexe():
    valeurs = kdm._parse_array_values("[1.0+2.0j]")
    assert valeurs is not None
    assert valeurs[0] == complex(1.0, 2.0)


# --- la comparaison des signatures, alignée par identifiant ----------------


def test_l_alignement_par_id_nomme_la_cellule_qui_a_change():
    base = _nb([_cell("a", output="[1.0, 2.0]")])
    tete = _nb([_cell("a", output="[1.0, 3.0]")])
    assert kdm._diff_signatures_raw((("[1.0, 2.0]",),), (("[1.0, 3.0]",),),
                                    base, tete) == ["a"]


def test_sans_id_commun_l_alignement_ordinal_rend_des_indices():
    base = _nb([_cell(None, output="[1.0]")])
    tete = _nb([_cell(None, output="[2.0]")])
    assert kdm._diff_signatures_raw((("[1.0]",),), (("[2.0]",),),
                                    base, tete) == [0]


def test_une_cellule_reidentifiee_est_rapportee():
    """Une cellule qui change d'id mais garde sa source a une base a comparer."""
    base = _nb([_cell("keep", "a()", "[1.0]"), _cell("old", "b()", "[2.0]")])
    tete = _nb([_cell("keep", "a()", "[1.0]"), _cell("new", "b()", "[3.0]")])
    base_sig = (("[1.0]",), ("[2.0]",))
    tete_sig = (("[1.0]",), ("[3.0]",))
    assert kdm._diff_signatures_raw(base_sig, tete_sig, base, tete) == ["new"]


def test_une_cellule_vraiment_ajoutee_n_est_pas_un_drift():
    """#23364 : une cellule NOUVELLE n'a pas de base a comparer."""
    base = _nb([_cell("keep", "a()", "[1.0]"), _cell("old", "b()", "[2.0]")])
    tete = _nb([_cell("keep", "a()", "[1.0]"), _cell("new", "c()", "[3.0]")])
    base_sig = (("[1.0]",), ("[2.0]",))
    tete_sig = (("[1.0]",), ("[3.0]",))
    assert kdm._diff_signatures_raw(base_sig, tete_sig, base, tete) == []


def test_un_ecart_d_un_ulp_dans_une_signature_n_est_pas_un_drift():
    base = _nb([_cell("a", output="[1.0]")])
    tete = _nb([_cell("a", output="[0.9999999999999999]")])
    assert kdm._diff_signatures_raw((("[1.0]",),), (("[0.9999999999999999]",),),
                                    base, tete) == []


def test_des_signatures_vides_ne_produisent_aucune_derive():
    base = _nb([_cell("a")])
    tete = _nb([_cell("a")])
    assert kdm._diff_signatures_raw(((),), ((),), base, tete) == []


# --- le partage entre dérive RÉELLE et ADDITION de sortie (#25413) ---------


def test_une_sortie_ajoutee_a_une_cellule_vide_part_en_advisory():
    base = _nb([_cell("a")])
    tete = _nb([_cell("a", output="[1.0, 2.0]")])
    derives = kdm._diff_signatures_raw(((),), (("[1.0, 2.0]",),), base, tete)
    derive, ajouts = kdm._partition_output_added(derives, base, tete,
                                                  base_sig=((),))
    assert ajouts == ["a"]
    assert derive == []


def test_une_sortie_de_base_remplacee_reste_un_drift():
    base = _nb([_cell("a", output="hello [1.0]")])
    tete = _nb([_cell("a", output="world [2.0]")])
    derives = kdm._diff_signatures_raw((("[1.0]",),), (("[2.0]",),), base, tete)
    derive, ajouts = kdm._partition_output_added(derives, base, tete,
                                                  base_sig=(("[1.0]",),))
    assert derive == ["a"]
    assert ajouts == []


def test_un_print_ajoute_a_une_sortie_existante_est_un_advisory():
    """#27915 : le texte de base survit -- c'est un ajout, pas une dérive."""
    base = _nb([_cell("a", output="hello")])
    tete = _nb([_cell("a", output="hello [1.0]")])
    derives = kdm._diff_signatures_raw(((),), (("[1.0]",),), base, tete)
    derive, ajouts = kdm._partition_output_added(derives, base, tete,
                                                  base_sig=((),))
    assert ajouts == ["a"]
    assert derive == []


def test_sans_signature_de_base_connue_l_advisory_ne_se_prouve_pas():
    """Sans base_sig, rien n'établit que la sortie de base était vide : le
    drift reste bloquant (fail-closed)."""
    base = _nb([_cell("a", output="[1.0]")])
    tete = _nb([_cell("a", output="[2.0]")])
    derives = kdm._diff_signatures_raw((("[1.0]",),), (("[2.0]",),), base, tete)
    derive, ajouts = kdm._partition_output_added(derives, base, tete)
    assert derive == ["a"]
    assert ajouts == []


def test_le_texte_de_sortie_conserve_les_deux_formes():
    base = _nb([_cell("a", output="hello")])
    tete = _nb([_cell("a", output="hello [1.0]")])
    assert kdm._output_text_survives(base["cells"][0], tete["cells"][0]) is True
    assert kdm._output_text_survives(tete["cells"][0], base["cells"][0]) is False
    vide = _nb([_cell("a")])
    vide["cells"][0]["outputs"] = [
        {"output_type": "execute_result", "data": {"text/plain": "[1.0]"}}]
    assert kdm._cell_output_text(vide["cells"][0]) == "[1.0]"
    assert kdm._cell_output_text(_nb([_cell("a")])["cells"][0]) == ""


# --- l'intervalle épinglé face à l'interpréteur de la base (#22297) --------


def test_la_table_de_verite_de_l_intervalle_eingle():
    """Héberge, refuse, ou non mesurable -- jamais une autorisation fabricée."""
    allows = kdm._requires_python_allows
    # Héberge : la base est dans l'intervalle épinglé.
    assert allows(">=3.9,<3.10", "3.9.25") is True
    assert allows(">=3.11,<3.14", "3.13.14") is True
    assert allows("==3.9", "3.9.25") is True
    # N'héberge pas : le cas fondateur #22297 (base 3.13, pin 3.9).
    assert allows(">=3.9,<3.10", "3.13.14") is False
    assert allows(">=3.9,<3.10", "3.12.13") is False
    assert allows(">=3.11,<3.14", "3.9.25") is False
    assert allows("!=3.13", "3.13.14") is False
    # Non mesurable : on ne rend PAS une autorisation, on rend None.
    assert allows("~=3.9", "3.13.14") is None
    assert allows("", "3.13.14") is None
    assert allows("n importe quoi", "3.13.14") is None
    assert allows(">=3.9,<3.10", "") is None


def test_un_intervalle_vide_absent_ou_illisible_ne_heberge_personne():
    """Une borne non numérique : la mesure est impossible, pas une autorisation."""
    assert kdm._requires_python_allows(None, "3.13.14") is None
    assert kdm._requires_python_allows("   ", "3.13.14") is None
    assert kdm._requires_python_allows(">=abc", "3.13.14") is None


def test_la_version_est_lue_sans_remplissage_artificiel():
    assert kdm._version_tuple("3.9.25") == (3, 9, 25)
    assert kdm._version_tuple("3.13") == (3, 13)
    assert kdm._version_tuple("pas une version") is None
    assert kdm._cmp_pad((3, 13), (3, 13, 0)) == ((3, 13, 0), (3, 13, 0))


# --- le hint d'environnement épingle, rendu à partir du TEXTE --------------


def test_le_hint_nomme_le_pin_de_version_de_base():
    hint = kdm.env_hint_from_artifact(
        "Serie/pyproject.toml", '[project]\nrequires-python = ">=3.11,<3.12"\n')
    assert hint == {"artifact": "Serie/pyproject.toml",
                    "requires_python": ">=3.11,<3.12"}


def test_le_hint_nomme_le_pin_numpy():
    hint = kdm.env_hint_from_artifact(
        "Serie/requirements.txt", "numpy>=1.26,<2.0\nscipy\n")
    assert hint["numpy_pin"] == "numpy>=1.26,<2.0"
    assert "requires_python" not in hint


def test_la_table_d_env_de_serie_prime_sur_le_plancher_d_installation():
    """#25381 : pour les carnets de la série, c'est l'env de série qui compte."""
    texte = ('[project]\nrequires-python = ">=3.9"\n'
              'dependencies = ["numpy>=1.21"]\n'
              '\n[tool.coursia.pinned_env]\n'
              'requires-python = ">=3.9,<3.10"\n'
              'numpy = ">=1.21,<2.0"\n')
    hint = kdm.env_hint_from_artifact("Serie/pyproject.toml", texte)
    assert hint["requires_python"] == ">=3.9,<3.10"
    assert "<2.0" in hint["numpy_pin"]


def test_un_pin_qui_n_heberge_pas_la_base_nomme_le_conflit():
    hint = kdm.env_hint_from_artifact(
        "Serie/pyproject.toml", '[project]\nrequires-python = ">=3.9,<3.10"\n',
        base_language_version="3.13.14")
    assert "version_conflict" in hint
    assert "3.13.14" in hint["version_conflict"]
    assert "DOWNGRADE" in hint["version_conflict"]


def test_un_pin_qui_heberge_la_base_ne_nomme_aucun_conflit():
    hint = kdm.env_hint_from_artifact(
        "Serie/pyproject.toml", '[project]\nrequires-python = ">=3.9,<3.10"\n',
        base_language_version="3.9.25")
    assert "version_conflict" not in hint


def test_une_base_plus_ancienne_que_la_borne_basse_est_une_montee():
    """#32289 : une base 3.8 peut suivre le pin 3.9 en MONTANT de version.

    Ce n'est pas une descente : le hint ne nomme donc aucun conflit, alors
    que la même plage face à une base 3.13 en nomme un.
    """
    texte = '[project]\nrequires-python = ">=3.9,<3.10"\n'
    montee = kdm.env_hint_from_artifact(
        "Serie/pyproject.toml", texte, base_language_version="3.8.0")
    assert montee["requires_python"] == ">=3.9,<3.10"
    assert "version_conflict" not in montee
    descente = kdm.env_hint_from_artifact(
        "Serie/pyproject.toml", texte, base_language_version="3.13.14")
    assert "version_conflict" in descente


def test_une_plage_qui_commence_au_dessus_de_la_base_est_reconnue():
    assert kdm._pinned_range_starts_above_base(">=3.9,<3.10", "3.8.0") is True
    assert kdm._pinned_range_starts_above_base(
        ">=3.9,<3.10", "3.13.14") is False
    assert kdm._pinned_range_starts_above_base(
        ">=3.9,<3.10", "3.9.25") is False
    assert kdm._pinned_range_starts_above_base(">=3.9,<3.10", "") is False


def test_sans_version_de_base_le_hint_garde_sa_forme():
    hint = kdm.env_hint_from_artifact(
        "Serie/pyproject.toml", '[project]\nrequires-python = ">=3.9,<3.10"\n')
    assert "version_conflict" not in hint


def test_le_hint_signale_l_object_store():
    hint = kdm.env_hint_from_artifact("Serie/pyproject.toml", "",
                                       from_object_store=True)
    assert hint["from_object_store"] is True
    assert hint["artifact"] == "Serie/pyproject.toml"


def test_un_artefact_vide_ne_donne_qu_un_artefact():
    assert kdm.env_hint_from_artifact("Serie/pyproject.toml", "") == {
        "artifact": "Serie/pyproject.toml"}


# --- l'exemption des cellules déclarées non reproductibles ----------------


def test_une_cellule_declaree_de_forme_preservee_est_exemptee():
    base = _nb([_cell("boot", MARQUEUR + "mesure()\n", "[1.629, 2.135]")])
    tete = _nb([_cell("boot", MARQUEUR + "mesure()\n", "[2.135, 3.141]")])
    declarations, _ = kdm.declared_non_reproducible_cells(tete)
    restantes, declarees, formes = kdm.apply_declaration_exemptions(
        ["boot"], declarations, base, tete,
        (("[1.629, 2.135]",),), (("[2.135, 3.141]",),), nb_path="nb.ipynb")
    assert restantes == []
    assert formes == []
    assert declarees == [{"notebook": "nb.ipynb", "cell": "boot",
                          "class": "machine",
                          "justification": ("temps d'horloge murale "
                                            "(perf_counter), non reproductible")}]


def test_une_cellule_declaree_dont_la_forme_change_bloque_toujours():
    base = _nb([_cell("boot", MARQUEUR + "mesure()\n", "[1.629, 2.135]")])
    tete = _nb([_cell("boot", MARQUEUR + "mesure()\n", "[2.135]")])
    declarations, _ = kdm.declared_non_reproducible_cells(tete)
    restantes, declarees, formes = kdm.apply_declaration_exemptions(
        ["boot"], declarations, base, tete,
        (("[1.629, 2.135]",),), (("[2.135]",),), nb_path="nb.ipynb")
    assert restantes == ["boot"]
    assert declarees == []
    assert formes == ["boot"]


def test_sans_declaration_ou_sans_id_le_drift_reste_bloquant():
    """Sans id (alignement ordinal) ou sans déclaration, le drift bloque."""
    base = _nb([_cell("boot", MARQUEUR + chr(10) + "mesure()", "[1.629, 2.135]")])
    tete = _nb([_cell("boot", MARQUEUR + chr(10) + "mesure()", "[2.135, 3.141]")])
    declarations, _ = kdm.declared_non_reproducible_cells(tete)
    base_sig = (("[1.629, 2.135]",),)
    tete_sig = (("[2.135, 3.141]",),)
    restantes, declarees, formes = kdm.apply_declaration_exemptions(
        [0], declarations, base, tete, base_sig, tete_sig, nb_path="nb.ipynb")
    assert restantes == [0]
    assert declarees == [] and formes == []
    declares, _ = kdm.declared_non_reproducible_cells(tete)
    restantes, declarees, formes = kdm.apply_declaration_exemptions(
        ["a"], declares, base, tete, base_sig, tete_sig, nb_path="nb.ipynb")
    assert restantes == ["a"]
    assert declarees == [] and formes == []


def test_une_declaration_sans_cellule_correspondante_ne_leve_pas():
    """Les deux formes vides se ressemblent : la déclaration s'applique, sans
    erreur. C'est le comportement de l'organe, transporte tel quel -- le
    module ne le corrige pas."""
    base = _nb([_cell("a", output="[1.0]")])
    tete = _nb([_cell("a", output="[2.0]")])
    declarations = {"b": {"class": "machine", "justification": ""}}
    restantes, declarees, formes = kdm.apply_declaration_exemptions(
        ["b"], declarations, base, tete, (("[1.0]",),), (("[2.0]",),),
        nb_path="nb.ipynb")
    assert restantes == []
    assert formes == []
    assert declarees == [{"notebook": "nb.ipynb", "cell": "b",
                          "class": "machine", "justification": ""}]


# --- le finding rendu -------------------------------------------------------


def _finding(**kwargs):
    defauts = {
        "nb_path": "nb.ipynb",
        "base_kernel": {"kernelspec_name": "python3", "language_version": "3.11"},
        "head_kernel": {"kernelspec_name": "python3", "language_version": "3.13"},
        "kernel_diffs": ["language_info.version: '3.11' -> '3.13'"],
        "sig_diffs": ["cell"], "added_cells": [],
        "declared_here": [], "declared_shape_changed": [],
        "body_exempts": False, "canonical_transition": False,
    }
    defauts.update(kwargs)
    return kdm.build_finding(**defauts)


def test_le_finding_porte_ses_cles_dans_leur_ordre():
    finding = _finding()
    assert list(finding) == [
        "notebook", "kernel_diffs", "signature_drift_cells", "output_added_cells",
        "declared_non_reproducible_cells", "declared_shape_changed_cells",
        "base_kernel", "head_kernel", "body_exemption", "canonical_transition",
    ]
    assert _finding(kernel_diffs=[], sig_diffs=[])["kernel_diffs"] == []


def test_le_finding_nomme_les_cellules_declarees_exemptees():
    finding = _finding(declared_here=[{"notebook": "nb.ipynb", "cell": "boot"}])
    assert finding["declared_non_reproducible_cells"] == ["boot"]


def test_un_corps_de_pr_exemptant_acquitte_le_finding():
    finding = _finding(body_exempts=True)
    assert finding["acknowledged"] is True
    assert "Diagnostic dérive" in finding["acknowledgment_reason"]


def test_sans_exemption_le_finding_n_est_pas_acquitte():
    assert "acknowledged" not in _finding(body_exempts=False)


# --- les causes mécaniques --------------------------------------------------


def test_les_causes_mecaniques_nomment_le_mecanisme_du_drift():
    causes = kdm.base_probable_causes(["kernel"], ["cell1", "cell2"])
    assert len(causes) == 2
    assert "language_version changed" in causes[0]
    assert "2 code cells" in causes[1]
    assert kdm.base_probable_causes([], []) == []
    assert len(kdm.base_probable_causes(["kernel"], [])) == 1
    assert len(kdm.base_probable_causes([], ["cell"])) == 1


# --- la PURETE, vérifiée sur l'ARBRE SYNTAXIQUE du module ------------------
#
# Le module ne parle à PERSONNE : ni réseau, ni disque, ni horloge, ni
# journal, ni code de sortie. Le détecteur ci-dessous lit l'arbre syntaxique
# et nomme les violations ; son TÉMOIN NÉGATIF (un fragment qui viole la
# règle) prouve que le détecteur mord -- sans lui, ce test ne prouverait rien.

MODULES_INTERDITS = ("os", "subprocess", "pathlib", "time", "datetime",
                      "socket", "urllib", "http", "requests", "shutil",
                      "tempfile", "sys", "pickle", "sqlite3", "ctypes")

#: Les BUILTINS qui lisent, écrivent ou rendent : interdits.
APPELS_INTERDITS = ("open", "print", "exec", "eval", "compile", "input",
                     "__import__", "breakpoint", "globals", "locals", "vars")

#: Les MÉTHODE qui lisent, écrivent ou rendent : interdites. re.compile
#: n'en fait pas partie : compiler une expression n'est ni lire ni ecrire.
METHODE_INTERDITES = ("read_text", "write_text", "read_bytes", "write_bytes",
                      "unlink", "rmdir", "mkdir", "open", "system", "popen",
                      "check_output", "listdir", "walk", "sleep", "now",
                      "utcnow", "monotonic", "perf_counter", "today")


def violations(source):
    """Les violations de pureté d'un source Python (liste de chaines)."""
    trouvees = []
    for noeud in ast.walk(ast.parse(source)):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in MODULES_INTERDITS:
                    trouvees.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            if (noeud.module or "").split(".")[0] in MODULES_INTERDITS:
                trouvees.append(f"from {noeud.module} import ...")
        elif isinstance(noeud, ast.Call):
            if isinstance(noeud.func, ast.Name):
                if noeud.func.id in APPELS_INTERDITS:
                    trouvees.append(f"appel {noeud.func.id}()")
            elif isinstance(noeud.func, ast.Attribute):
                if noeud.func.attr in METHODE_INTERDITES:
                    trouvees.append(f"appel .{noeud.func.attr}()")
    return trouvees


def _est_garde_d_entree(noeud):
    """Vrai pour un bloc if __name__ == ... (une porte de CLI)."""
    if not (isinstance(noeud, ast.If) and isinstance(noeud.test, ast.Compare)):
        return False
    return (isinstance(noeud.test.left, ast.Name)
            and noeud.test.left.id == "__name__")


TEMOIN_NEGATIF = """
import os
from pathlib import Path


def lire(chemin):
    with open(chemin) as fh:
        return fh.read()
"""


def test_le_module_ne_viole_pas_la_regle_de_purete():
    source = CHEMIN_MODULE.read_text(encoding="utf-8")
    assert violations(source) == [], (
        "le module pur ne doit ni lire, ni ecrire, ni appeler l'horloge : "
        f"{violations(source)}")


def test_le_temoin_negatif_est_bien_detecte():
    """Le détecteur doit mordre sur un fragment qui viole la règle."""
    trouvees = violations(TEMOIN_NEGATIF)
    assert trouvees, "le temoin negatif n'a pas ete detecte : le test ne "
    "prouverait rien"
    assert any("import os" in v for v in trouvees)
    assert any("pathlib" in v for v in trouvees)
    assert any("open()" in v for v in trouvees)


def test_le_module_n_importe_que_la_bibliotheque_standard():
    source = CHEMIN_MODULE.read_text(encoding="utf-8")
    importes = set()
    for noeud in ast.walk(ast.parse(source)):
        if isinstance(noeud, ast.Import):
            importes.update(a.name.split(".")[0] for a in noeud.names)
        elif isinstance(noeud, ast.ImportFrom) and noeud.module:
            importes.add(noeud.module.split(".")[0])
    assert importes <= {"math", "re"}, importes


def test_le_module_ne_rend_aucun_code_de_sortie():
    """Pas de bloc '__main__', pas de fonction 'main' : le module ne rend rien."""
    source = CHEMIN_MODULE.read_text(encoding="utf-8")
    arbre = ast.parse(source)
    entrees = [n for n in ast.walk(arbre) if _est_garde_d_entree(n)]
    assert not entrees, "le module porte un bloc conditionnel de garde d'entree"
    assert "main" not in {n.name for n in arbre.body
                          if isinstance(n, ast.FunctionDef)}


# --- l'organe expose toujours les noms extraits -----------------------------


def test_l_organe_expose_toujours_les_noms_extraits():
    import check_kernel_drift as ckd
    for nom in ("_measure", "_diff_signatures_raw", "canonical_env_hint",
                "_partition_output_added", "_requires_python_allows",
                "_pinned_range_starts_above_base",
                "declared_non_reproducible_cells"):
        assert hasattr(ckd, nom), f"le nom extrait {nom} a disparu de l'organe"


def test_l_organe_delegue_la_decision_au_module(monkeypatch):
    """La décision vit dans le module : l'organe l'appelle, il ne la refait pas."""
    import check_kernel_drift as ckd
    appele = {}

    def faux(sig_diffs, declarations, base_nb, head_nb, base_sig, head_sig,
             nb_path=""):
        appele["nb_path"] = nb_path
        return [], [], []

    monkeypatch.setattr(ckd.kernel_drift_measure,
                        "apply_declaration_exemptions", faux)
    base = {"cells": [], "metadata": {}}
    tete = {"cells": [], "metadata": {}}
    monkeypatch.setattr(ckd, "changed_notebooks", lambda _: ["nb.ipynb"])
    monkeypatch.setattr(ckd, "read_blob",
                        lambda ref, _: base if ref == "base" else tete)
    import types
    ckd._measure("base", types.SimpleNamespace(explain=False))
    assert appele.get("nb_path") == "nb.ipynb"


# --- le CÂBLAGE : l'organe tranche-t-il vraiment dans le module ? -----------
#
# Le harnais d'équivalence (hors dépôt) rejoue l'organe d'avant contre
# l'organe d'après et prouve l'équivalence ; son témoin négatif sabote le
# module. Ces deux tests portent le MÊME témoin dans la suite du dépôt : si
# l'organe tranchait encore de son cote, le verdict ne bougerait pas et le
# câblage ne serait pas prouve.


def _copier_le_couple(tmp_path, sabotage=None):
    """Copie l'organe ET le module qu'il charge : le couple, pas l'organe seul."""
    import shutil
    import check_kernel_drift as ckd
    source = Path(ckd.__file__).resolve().parent
    for nom in ("check_kernel_drift.py", "kernel_drift_measure.py"):
        shutil.copy2(source / nom, tmp_path / nom)
    if sabotage is not None:
        cible = tmp_path / "kernel_drift_measure.py"
        texte = cible.read_text(encoding="utf-8")
        sabote = texte.replace(*sabotage)
        assert sabote != texte, "le sabotage n'a pas mordu sur le module"
        cible.write_text(sabote, encoding="utf-8")
    return tmp_path / "check_kernel_drift.py"


def _charger_un_organe(chemin, nom):
    """Charge un organe depuis un chemin, sans polluer le module courant."""
    import importlib.util
    precedent = sys.modules.get("kernel_drift_measure")
    sys.modules.pop("kernel_drift_measure", None)
    spec = importlib.util.spec_from_file_location(nom, str(chemin))
    module = importlib.util.module_from_spec(spec)
    sys.modules[nom] = module
    try:
        spec.loader.exec_module(module)
    finally:
        if precedent is not None:
            sys.modules["kernel_drift_measure"] = precedent
    return module


def _verdict(organe, base, tete, monkeypatch):
    """Le verdict de l'organe sur une paire de carnets, lectures remplacées."""
    import types
    monkeypatch.setattr(organe, "changed_notebooks", lambda _base: ["nb.ipynb"])
    monkeypatch.setattr(organe, "read_blob",
                        lambda ref, _p: base if ref == "base" else tete)
    return organe._measure("base", types.SimpleNamespace(explain=False))


def test_une_copie_non_sabotee_rend_le_meme_verdict(tmp_path, monkeypatch):
    """La copie elle-même est neutre : le module, et lui seul, décide."""
    import check_kernel_drift as ckd
    base = _nb([_cell("a", output="[1.0, 2.0]")])
    tete = _nb([_cell("a", output="[0.9999999999999999, 2.0]")])
    copie = _charger_un_organe(_copier_le_couple(tmp_path), "organe_copie")
    assert _verdict(copie, base, tete, monkeypatch) == _verdict(
        ckd, base, tete, monkeypatch)


def test_le_sabotage_du_module_change_le_verdict_de_l_organe(tmp_path,
                                                             monkeypatch):
    """Le témoin NÉGATIF du câblage : la décision vit dans le module."""
    import check_kernel_drift as ckd
    base = _nb([_cell("a", output="[1.0, 2.0]")])
    tete = _nb([_cell("a", output="[0.9999999999999999, 2.0]")])
    chemin = _copier_le_couple(tmp_path, ("_within_ulp(b, h, max_ulp)",
                                          "_within_ulp(b, h, 0)"))
    sabote = _charger_un_organe(chemin, "organe_sabote")
    reference = _verdict(ckd, base, tete, monkeypatch)
    altere = _verdict(sabote, base, tete, monkeypatch)
    assert reference["findings"] == [], "le bruit d'un ULP n'est pas un drift"
    assert altere["findings"], (
        "le sabotage du module n'a pas change le verdict : l'organe tranche "
        "encore de son cote, le module ne decide pas")
    assert altere["findings"][0]["signature_drift_cells"] == ["a"]
