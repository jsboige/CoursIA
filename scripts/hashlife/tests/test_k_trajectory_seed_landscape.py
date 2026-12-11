"""Tests de la COUPE DE DECISION du paysage de seeds (#26364, tranche T7).

`scripts/hashlife/k_trajectory.py` faisait, dans le corps meme de
`measure_seed_instrument_landscape`, la conversion de ses MESURES en
RANGEES PUBLIEES : le nom et l'ORDRE des cles, les UNITES (KSF en bits par
cellule, blocs en LZ76 normalisee par bloc), la valeur de VERDICT de chaque
instrument, le resume en une phrase, et le REFUS d'un instrument inconnu.

Cette conversion vit desormais dans `scripts/ci/k_trajectory_seed_landscape.py`,
un module PUR : ni reseau, ni disque, ni horloge, ni journal, ni import de
l'organe, ni numpy. Ces tests verrouillent :

* la PURETE du module, lue sur son ARBRE SYNTAXTIQUE ;
* la FORME publiee de chaque instrument (cles, ORDRE, unites), sur des entrees
  REELLES (trajectoires de Wolfram, compression zlib, distributions par bloc) ;
* le REFUS d'un instrument inconnu, au mot pres ;
* les CAS LIMITES : fenetre vide, `k_first` nul, liste vide ;
* le RACCORD de l'organe : il appelle le module, et les valeurs publiees
  n'ont pas bouge -- comparees a des fixtures ENREGISTREES avant le
  deplacement.

Run: python -m pytest scripts/hashlife/tests/test_k_trajectory_seed_landscape.py
"""
from __future__ import annotations

import ast
import json
import sys
import zlib
from pathlib import Path

import pytest

HASHLIFE_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = Path(__file__).resolve().parents[3]
MODULE_PATH = REPO_ROOT / "scripts" / "ci" / "k_trajectory_seed_landscape.py"
ORGAN_PATH = HASHLIFE_DIR / "k_trajectory.py"

for chemin in (HASHLIFE_DIR, REPO_ROOT / "scripts" / "ci"):
    if str(chemin) not in sys.path:
        sys.path.insert(0, str(chemin))

import k_trajectory_seed_landscape as seed_landscape  # noqa: E402


# ---------------------------------------------------------------------------
# fixtures ENREGISTREES
#
# Ces trois rangees sont celles que l'ancien organe publiait pour
# (regle 0, preset single-cell, 16 cellules, 16 pas). Elles ont ete
# relevees AVANT le deplacement de la conversion dans le module : une
# valeur publiee qui bouge, une cle qui change d'ordre ou de nom, un
# resume qui change de texte -- le test le voit.
# ---------------------------------------------------------------------------

RANGEE_LZ_ENREGISTREE = {
    "rule": 0,
    "preset": "single-cell",
    "n_cells": 16,
    "n_steps": 16,
    "instrument": "lz",
    "lz_W": {
        "2": 96, "4": 45, "16": 12, "256": 12, "65536": 12, "4294967296": 12,
    },
    "lz_k_over_n": {
        "2": 96.0, "4": 22.5, "16": 3.0, "256": 1.5, "65536": 0.75,
        "4294967296": 0.375,
    },
    "k_last": 12,
    "k_first": 96,
    "k_last_over_first": 0.125,
    "summary": "LZ K_last=12 K_first=96 ratio=0.125",
}

RANGEE_KSF_ENREGISTREE = {
    "rule": 0,
    "preset": "single-cell",
    "n_cells": 16,
    "n_steps": 16,
    "instrument": "ksf",
    "ksf_W": {
        "1": 2.0, "2": -0.9285714285714286, "4": 0.0, "8": 0.0, "16": 0.0,
        "32": 0.0,
    },
    "ksf_W_bits_per_cell": {
        "1": 1.0, "2": -0.4643, "4": 0.0, "8": 0.0, "16": 0.0, "32": 0.0,
    },
    "ksf_last": 0.0,
    "ksf_first": 2.0,
    "ksf_last_minus_first": -2.0,
    "ksf_last_bits_per_cell": 0.0,
    "summary": "KSF W=32: 0.000 bits/cellule (0.000 octets)",
}

RANGEE_BLOCKS_ENREGISTREE = {
    "rule": 0,
    "preset": "single-cell",
    "n_cells": 16,
    "n_steps": 16,
    "instrument": "blocks",
    "blocks_W": [
        {
            "W": 1,
            "entropy_mean": 0.0211,
            "entropy_std": 0.0816,
            "complexity_mean": 0.5156,
            "complexity_std": 0.0605,
            "n_blocks": 16,
        },
        {
            "W": 2,
            "entropy_mean": 0.0251,
            "entropy_std": 0.0663,
            "complexity_mean": 0.3516,
            "complexity_std": 0.1033,
            "n_blocks": 8,
        },
        {
            "W": 4,
            "entropy_mean": 0.029,
            "entropy_std": 0.0503,
            "complexity_mean": 0.2344,
            "complexity_std": 0.0812,
            "n_blocks": 4,
        },
        {
            "W": 8,
            "entropy_mean": 0.033,
            "entropy_std": 0.033,
            "complexity_mean": 0.1641,
            "complexity_std": 0.0547,
            "n_blocks": 2,
        },
        {
            "W": 16,
            "entropy_mean": 0.0369,
            "entropy_std": 0.0,
            "complexity_mean": 0.125,
            "complexity_std": 0.0,
            "n_blocks": 1,
        },
        {
            "W": 32,
            "entropy_mean": 0.0,
            "entropy_std": 0.0,
            "complexity_mean": 0.0,
            "complexity_std": 0.0,
            "n_blocks": 0,
        },
    ],
    "blocks_lz76_mean_at_Wmax": 0.0,
    "blocks_lz76_std_at_Wmax": 0.0,
    "summary": "Blocks LZ76 mean@W32=0.000 std@W32=0.000 (n_blocks=0)",
}

CLEFS_LZ = [
    "rule", "preset", "n_cells", "n_steps", "instrument",
    "lz_W", "lz_k_over_n", "k_last", "k_first", "k_last_over_first", "summary",
]

CLEFS_KSF = [
    "rule", "preset", "n_cells", "n_steps", "instrument",
    "ksf_W", "ksf_W_bits_per_cell", "ksf_last", "ksf_first",
    "ksf_last_minus_first", "ksf_last_bits_per_cell", "summary",
]

CLEFS_BLOCKS = [
    "rule", "preset", "n_cells", "n_steps", "instrument",
    "blocks_W", "blocks_lz76_mean_at_Wmax", "blocks_lz76_std_at_Wmax",
    "summary",
]

CLEFS_ENTREE_BLOCK = [
    "W", "entropy_mean", "entropy_std",
    "complexity_mean", "complexity_std", "n_blocks",
]


def _organe():
    """L'organe, importe depuis le dossier hashlife (conftest : ict)."""
    import k_trajectory
    return k_trajectory


def _trajectoire_reelle(rule: int = 30, preset: str = "single-cell",
                        n_cells: int = 16, n_steps: int = 16):
    """Une trajectoire REELLE de Wolfram, mesuree par l'organe."""
    organe = _organe()
    etat = organe.wolfram_seed_preset(preset, n_cells)
    return organe.wolfram_trajectory_from_state(etat, rule, n_steps)


class TestPureteDuModule:
    """Le module ne parle a PERSONNE : il est lisible hors ligne."""

    def test_le_module_n_importe_rien_d_interdit(self):
        """Aucun import de l'organe, de numpy, ni d'un acces au monde.

        La lecture se fait sur l'ARBRE SYNTAXTIQUE, pas sur le texte : la
        docstring du module parle de `ict.wolfram_step` pour dire ce que le
        module ne fait PAS, et un tri par motif la confondrait avec un
        import reel.
        """
        arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
        modules_interdits = {
            "numpy", "k_trajectory", "ict", "os", "sys", "shutil", "pathlib",
            "time", "datetime", "subprocess", "urllib", "requests", "socket",
            "tempfile", "importlib", "pickle", "ctypes",
        }
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                for alias in noeud.names:
                    assert alias.name.split(".")[0] not in modules_interdits, (
                        f"le module de decision n'importe pas {alias.name}"
                    )
            elif isinstance(noeud, ast.ImportFrom):
                racine = (noeud.module or "").split(".")[0]
                assert racine not in modules_interdits, (
                    f"le module de decision n'importe pas {noeud.module}"
                )

    def test_le_module_n_appelle_ni_le_monde_ni_le_journal(self):
        """Ni lecture, ni ecriture, ni horloge, ni sortie standard."""
        arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
        appels_interdits = {
            "print", "open", "read_text", "write_text", "sleep", "input",
            "exec", "eval", "compile", "__import__", "now", "utcnow",
            "time", "monotonic", "getcwd", "mkdir",
        }
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Call):
                nom = ast.unparse(noeud.func)
                assert nom not in appels_interdits, (
                    f"le module de decision n'appelle pas {nom}()"
                )

    def test_le_module_ne_donne_aucun_code_de_sortie(self):
        """Le module propose, il ne fait pas autorite : il ne decide rien
        de l'execution, il rend des rangees."""
        arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Call):
                nom = ast.unparse(noeud.func)
                assert nom not in {"exit", "quit", "sys.exit"}, (
                    f"le module de decision n'appelle pas {nom}()"
                )


class TestFormePubliee:
    """La FORME publiee : les cles, leur ORDRE, leur NOM."""

    def test_la_rangee_lz_publie_les_cles_attendues_dans_l_ordre(self):
        row = seed_landscape.lz_row(
            [{"n": 0, "W": 1, "k_trajectory": 4, "k_over_n": 4.0}],
            rule=30, preset="single-cell", n_cells=16, n_steps=16,
        )
        assert list(row.keys()) == CLEFS_LZ

    def test_la_rangee_ksf_publie_les_cles_attendues_dans_l_ordre(self):
        row = seed_landscape.ksf_row(
            {1: [1, 2]}, rule=30, preset="single-cell", n_cells=16, n_steps=16,
        )
        assert list(row.keys()) == CLEFS_KSF

    def test_la_rangee_blocks_publie_les_cles_attendues_dans_l_ordre(self):
        row = seed_landscape.blocks_row(
            [{
                "W": 4,
                "entropy": {"mean": 0.5, "std": 0.1},
                "complexity": {"mean": 0.25, "std": 0.05, "n_blocks": 3},
            }],
            rule=30, preset="single-cell", n_cells=16, n_steps=16,
        )
        assert list(row.keys()) == CLEFS_BLOCKS

    def test_les_entrees_de_blocks_W_publient_leurs_cles_dans_l_ordre(self):
        """Le module APPLATE les distributions brutes : il decide du nom et
        de l'ordre des cles de chaque entree publiee."""
        row = seed_landscape.blocks_row(
            [{
                "W": 4,
                "entropy": {"mean": 0.5, "std": 0.1},
                "complexity": {"mean": 0.25, "std": 0.05, "n_blocks": 3},
            }],
            rule=30, preset="single-cell", n_cells=16, n_steps=16,
        )
        assert list(row["blocks_W"][0].keys()) == CLEFS_ENTREE_BLOCK

    def test_les_instruments_connus_sont_ceux_de_la_liste(self):
        assert seed_landscape.INSTRUMENTS == ("lz", "ksf", "blocks")
        assert seed_landscape.INSTRUMENT_LZ == "lz"
        assert seed_landscape.INSTRUMENT_KSF == "ksf"
        assert seed_landscape.INSTRUMENT_BLOCKS == "blocks"


class TestInstrumentLz:
    """L'instrument LZ, sur une mesure REELLE de l'organe."""

    def test_le_verdict_lz_est_le_rapport_k_last_sur_k_first(self):
        organe = _organe()
        traj = _trajectoire_reelle()
        grille = organe._traj_states_to_grid(traj)
        lz_results = organe.measure_k_trajectory(
            "wolfram_R30_preset_single-cell", grille, n_values=(1, 2, 4, 8)
        )
        row = seed_landscape.lz_row(
            lz_results, rule=30, preset="single-cell", n_cells=16, n_steps=16,
        )
        assert row["k_last"] == lz_results[-1]["k_trajectory"]
        assert row["k_first"] == lz_results[0]["k_trajectory"]
        assert row["k_last_over_first"] == row["k_last"] / row["k_first"]

    def test_le_resume_lz_nomme_les_deux_complexites_et_le_rapport(self):
        organe = _organe()
        traj = _trajectoire_reelle()
        grille = organe._traj_states_to_grid(traj)
        lz_results = organe.measure_k_trajectory(
            "wolfram_R30_preset_single-cell", grille, n_values=(1, 2, 4, 8)
        )
        row = seed_landscape.lz_row(
            lz_results, rule=30, preset="single-cell", n_cells=16, n_steps=16,
        )
        assert row["summary"] == (
            f"LZ K_last={row['k_last']} K_first={row['k_first']} "
            f"ratio={row['k_last_over_first']:.3f}"
        )

    def test_les_fenetres_publiees_sont_celles_de_la_mesure(self):
        organe = _organe()
        traj = _trajectoire_reelle()
        grille = organe._traj_states_to_grid(traj)
        lz_results = organe.measure_k_trajectory(
            "wolfram_R30_preset_single-cell", grille, n_values=(1, 2, 4, 8)
        )
        row = seed_landscape.lz_row(
            lz_results, rule=30, preset="single-cell", n_cells=16, n_steps=16,
        )
        assert row["lz_W"] == {
            str(r["W"]): r["k_trajectory"] for r in lz_results
        }
        assert row["lz_k_over_n"] == {
            str(r["W"]): r["k_over_n"] for r in lz_results
        }


class TestInstrumentKsf:
    """L'instrument KSF, sur une mesure REELLE de l'organe."""

    def test_la_ksf_publiee_est_en_bits_par_cellule(self):
        """Port pli 7 (#19826) : la trace est en octets, l'unite des seuils
        est en bits par cellule (facteur 8 divise par n_cells)."""
        organe = _organe()
        traj = _trajectoire_reelle()
        valeurs = organe._mesure_ksf(traj, (1, 2, 4, 8))
        row = seed_landscape.ksf_row(
            valeurs, rule=30, preset="single-cell", n_cells=16, n_steps=16,
        )
        for w, bits in row["ksf_W_bits_per_cell"].items():
            octets = row["ksf_W"][w]
            assert bits == round(octets * 8.0 / 16, 4)

    def test_le_verdict_ksf_est_la_plus_grande_fenetre(self):
        organe = _organe()
        traj = _trajectoire_reelle()
        valeurs = organe._mesure_ksf(traj, (1, 2, 4, 8))
        row = seed_landscape.ksf_row(
            valeurs, rule=30, preset="single-cell", n_cells=16, n_steps=16,
        )
        plus_grand = str(max(valeurs))
        assert row["ksf_last_bits_per_cell"] == row["ksf_W_bits_per_cell"][plus_grand]
        assert row["ksf_last"] == row["ksf_W"][plus_grand]
        assert row["ksf_first"] == row["ksf_W"][str(min(valeurs))]
        assert row["ksf_last_minus_first"] == row["ksf_last"] - row["ksf_first"]

    def test_le_resume_ksf_nomme_la_fenetre_et_l_unite(self):
        organe = _organe()
        traj = _trajectoire_reelle()
        valeurs = organe._mesure_ksf(traj, (1, 2, 4, 8))
        row = seed_landscape.ksf_row(
            valeurs, rule=30, preset="single-cell", n_cells=16, n_steps=16,
        )
        assert row["summary"] == (
            f"KSF W={max(valeurs)}: {row['ksf_last_bits_per_cell']:.3f} "
            f"bits/cellule ({row['ksf_last']:.3f} octets)"
        )


class TestInstrumentBlocks:
    """L'instrument blocks, sur une mesure REELLE de l'organe."""

    def test_le_verdict_blocks_est_la_complexite_lz76(self):
        """Port pli 8 (#19836) : la statistique de verdict est la
        complexite LZ76 normalisee par bloc, pas l'entropie de Shannon."""
        organe = _organe()
        traj = _trajectoire_reelle()
        mesures = organe._mesure_blocks(traj, (1, 2, 4))
        row = seed_landscape.blocks_row(
            mesures, rule=30, preset="single-cell", n_cells=16, n_steps=16,
        )
        dernier = row["blocks_W"][-1]
        assert row["blocks_lz76_mean_at_Wmax"] == dernier["complexity_mean"]
        assert row["blocks_lz76_std_at_Wmax"] == dernier["complexity_std"]

    def test_l_entropie_reste_tracee_sous_ses_propres_clefs(self):
        organe = _organe()
        traj = _trajectoire_reelle()
        mesures = organe._mesure_blocks(traj, (1, 2, 4))
        row = seed_landscape.blocks_row(
            mesures, rule=30, preset="single-cell", n_cells=16, n_steps=16,
        )
        for entree, mesure in zip(row["blocks_W"], mesures):
            assert entree["entropy_mean"] == mesure["entropy"]["mean"]
            assert entree["entropy_std"] == mesure["entropy"]["std"]
            assert entree["n_blocks"] == mesure["complexity"]["n_blocks"]

    def test_le_resume_blocks_nomme_le_moyen_l_ecart_et_le_nombre(self):
        organe = _organe()
        traj = _trajectoire_reelle()
        mesures = organe._mesure_blocks(traj, (1, 2, 4))
        row = seed_landscape.blocks_row(
            mesures, rule=30, preset="single-cell", n_cells=16, n_steps=16,
        )
        dernier = row["blocks_W"][-1]
        assert row["summary"] == (
            f"Blocks LZ76 mean@W{dernier['W']}={dernier['complexity_mean']:.3f} "
            f"std@W{dernier['W']}={dernier['complexity_std']:.3f} "
            f"(n_blocks={dernier['n_blocks']})"
        )


class TestRefusInstrumentInconnu:
    """Le refus d'un instrument inconnu : le meme mot, la meme erreur."""

    def test_landscape_row_refuse_un_instrument_inconnu(self):
        with pytest.raises(ValueError) as info:
            seed_landscape.landscape_row(
                "inconnu", [], rule=30, preset="single-cell",
                n_cells=16, n_steps=16,
            )
        assert str(info.value) == "Instrument inconnu: inconnu"

    def test_unknown_instrument_donne_le_message_attendu(self):
        erreur = seed_landscape.unknown_instrument("kolmogorov")
        assert isinstance(erreur, ValueError)
        assert str(erreur) == "Instrument inconnu: kolmogorov"

    def test_l_organe_refuse_le_meme_instrument_avec_le_meme_message(self):
        organe = _organe()
        with pytest.raises(ValueError) as info:
            organe.measure_seed_instrument_landscape(
                rules=(30,), presets=("single-cell",), instruments=("inconnu",),
                n_cells=16, n_steps=16,
            )
        assert str(info.value) == "Instrument inconnu: inconnu"

    def test_un_instrument_vide_est_refuse_comme_un_inconnu(self):
        with pytest.raises(ValueError) as info:
            seed_landscape.landscape_row(
                "", [], rule=30, preset="single-cell", n_cells=16, n_steps=16,
            )
        assert str(info.value) == "Instrument inconnu: "


class TestCasLimites:
    """Fenetre vide, k_first nul, liste vide."""

    def test_fenetre_vide_ksf_donne_une_moyenne_nulle(self):
        """Un contexte plus long que la trajectoire ne donne AUCUNE mesure :
        la moyenne publiee est nulle, pas une division par zero."""
        row = seed_landscape.ksf_row(
            {32: []}, rule=30, preset="single-cell", n_cells=16, n_steps=16,
        )
        assert row["ksf_W"]["32"] == 0.0
        assert row["ksf_W_bits_per_cell"]["32"] == 0.0
        assert row["ksf_last"] == 0.0
        assert row["ksf_last_bits_per_cell"] == 0.0

    def test_fenetre_vide_dans_une_trajectoire_reelle(self):
        """Meme cas, sur une trajectoire REELLE plus courte que le contexte."""
        organe = _organe()
        traj = _trajectoire_reelle(n_steps=4)
        valeurs = organe._mesure_ksf(traj, (1, 2, 4, 8, 16, 32))
        assert valeurs[32] == [] and valeurs[16] == []
        row = seed_landscape.ksf_row(
            valeurs, rule=30, preset="single-cell", n_cells=16, n_steps=4,
        )
        assert row["ksf_W"]["32"] == 0.0
        assert row["ksf_last_bits_per_cell"] == 0.0

    def test_k_first_nul_donne_un_ratio_nul_sans_division_par_zero(self):
        """Une trajectoire VIDE donne une complexite nulle : le rapport
        publie est nul, jamais une ZeroDivisionError."""
        organe = _organe()
        lz_results = organe.measure_k_trajectory("vide", [], n_values=(0, 1))
        assert lz_results[0]["k_trajectory"] == 0
        row = seed_landscape.lz_row(
            lz_results, rule=30, preset="single-cell", n_cells=16, n_steps=16,
        )
        assert row["k_first"] == 0
        assert row["k_last_over_first"] == 0.0

    def test_liste_vide_d_instruments_publie_un_paysage_vide(self):
        organe = _organe()
        paysage = organe.measure_seed_instrument_landscape(
            rules=(30,), presets=("single-cell",), instruments=(),
            n_cells=16, n_steps=16,
        )
        assert paysage == []

    def test_liste_vide_de_regles_publie_un_paysage_vide(self):
        organe = _organe()
        paysage = organe.measure_seed_instrument_landscape(
            rules=(), presets=("single-cell",), n_cells=16, n_steps=16,
        )
        assert paysage == []

    def test_liste_vide_de_presets_publie_un_paysage_vide(self):
        organe = _organe()
        paysage = organe.measure_seed_instrument_landscape(
            rules=(30,), presets=(), n_cells=16, n_steps=16,
        )
        assert paysage == []

    def test_contexte_vide_est_refuse_comme_avant(self):
        """Sans fenetre, l'ancien bloc levait sur un max() vide : le
        module leve toujours, et l'organe refuse de publier."""
        organe = _organe()
        with pytest.raises(ValueError):
            seed_landscape.ksf_row(
                {}, rule=30, preset="single-cell", n_cells=16, n_steps=16,
            )
        with pytest.raises(ValueError):
            organe.measure_seed_instrument_landscape(
                rules=(30,), presets=("single-cell",), instruments=("ksf",),
                n_cells=16, n_steps=16, context_sizes=(),
            )


class TestRaccordAvecLOrgane:
    """L'organe appelle le module, et la conversion n'y est plus."""

    def test_l_organe_appelle_le_module_de_decision(self):
        """Le module n'est pas un parallel : l'organe l'appelle."""
        source = ORGAN_PATH.read_text(encoding="utf-8")
        assert "seed_landscape.landscape_row(" in source
        assert "import k_trajectory_seed_landscape as seed_landscape" in source

    def test_la_conversion_n_est_plus_dans_l_organe(self):
        """Les resumes, les cles de verdict et le refus ont QUITTE l'organe."""
        source = ORGAN_PATH.read_text(encoding="utf-8")
        for trace in (
            "LZ K_last=",
            "bits/cellule (",
            "Blocks LZ76 mean@W",
            "Instrument inconnu:",
        ):
            assert trace not in source, (
                f"la conversion est encore dans l'organe : {trace}"
            )

    def test_la_mesure_est_restee_dans_l_organe(self):
        """L'organe garde la mesure : zlib, numpy et les distributions."""
        source = ORGAN_PATH.read_text(encoding="utf-8")
        assert "lz_compressed_length(" in source
        assert "block_entropy_distribution(" in source
        assert "block_complexity_distribution(" in source
        assert "measure_k_trajectory(" in source


class TestValeursPublieesInchangees:
    """Les valeurs publiees n'ont pas bouge (fixtures enregistrees)."""

    def test_la_rangee_lz_publiee_est_celle_d_avant(self):
        organe = _organe()
        paysage = organe.measure_seed_instrument_landscape(
            rules=(0,), presets=("single-cell",), instruments=("lz",),
            n_cells=16, n_steps=16,
        )
        assert (
            json.dumps(paysage[0], ensure_ascii=False)
            == json.dumps(RANGEE_LZ_ENREGISTREE, ensure_ascii=False)
        )

    @pytest.mark.skipif(
        "zlib-ng" in zlib.ZLIB_RUNTIME_VERSION,
        reason=("la fixture KSF a ete relevee avec le zlib de reference : "
                "zlib-ng compresse autrement, donc la rangee KSF n'a pas "
                "les memes valeurs -- l'invariant 'l'extraction n'a rien "
                "change' reste couvert, sur TOUT zlib, par le controle "
                "organe/module dans le meme processus "
                "(TestOrganeEtModuleDansLeMemeProcessus)"),
    )
    def test_la_rangee_ksf_publiee_est_celle_d_avant(self):
        organe = _organe()
        paysage = organe.measure_seed_instrument_landscape(
            rules=(0,), presets=("single-cell",), instruments=("ksf",),
            n_cells=16, n_steps=16,
        )
        assert (
            json.dumps(paysage[0], ensure_ascii=False)
            == json.dumps(RANGEE_KSF_ENREGISTREE, ensure_ascii=False)
        )

    def test_la_rangee_blocks_publiee_est_celle_d_avant(self):
        organe = _organe()
        paysage = organe.measure_seed_instrument_landscape(
            rules=(0,), presets=("single-cell",), instruments=("blocks",),
            n_cells=16, n_steps=16,
        )
        assert (
            json.dumps(paysage[0], ensure_ascii=False)
            == json.dumps(RANGEE_BLOCKS_ENREGISTREE, ensure_ascii=False)
        )

    @pytest.mark.skipif(
        "zlib-ng" in zlib.ZLIB_RUNTIME_VERSION,
        reason=("le paysage entier contient la rangee KSF, dont la fixture "
                "a ete relevee avec le zlib de reference : zlib-ng compresse "
                "autrement -- l'invariant reste couvert, sur TOUT zlib, par "
                "le controle organe/module dans le meme processus "
                "(TestOrganeEtModuleDansLeMemeProcessus)"),
    )
    def test_le_paysage_entier_est_celui_d_avant(self):
        """Les trois instruments, dans l'ordre."""
        organe = _organe()
        paysage = organe.measure_seed_instrument_landscape(
            rules=(0,), presets=("single-cell",), n_cells=16, n_steps=16,
        )
        assert [r["instrument"] for r in paysage] == ["lz", "ksf", "blocks"]
        for publie, attendu in zip(
            paysage,
            (RANGEE_LZ_ENREGISTREE, RANGEE_KSF_ENREGISTREE, RANGEE_BLOCKS_ENREGISTREE),
        ):
            assert (
                json.dumps(publie, ensure_ascii=False)
                == json.dumps(attendu, ensure_ascii=False)
            )


def _rangee_ksf_de_l_organe_avant(valeurs, *, rule, preset, n_cells, n_steps):
    """Ce que l'ORGANE publiait AVANT l'extraction, recalcule ICI.

    Le calcul est repris de la conversion que l'organe portait lui-meme
    avant le deplacement vers `scripts/ci/k_trajectory_seed_landscape.py` :
    la moyenne des deltas par contexte, les bits par cellule (facteur 8
    divise par `n_cells`), la valeur de verdict (la plus grande fenetre)
    et le resume. Il est ecrit ici **independamment** du module : c'est un
    TEMOIN, pas un miroir -- si le module change, ce calcul ne change pas.
    """
    moyennes = {W: (sum(vs) / len(vs) if vs else 0.0)
                for W, vs in valeurs.items()}
    bits = {W: moyenne * 8.0 / n_cells for W, moyenne in moyennes.items()}
    last_w = max(moyennes)
    first_w = min(moyennes)
    row = {
        "rule": rule,
        "preset": preset,
        "n_cells": n_cells,
        "n_steps": n_steps,
        "instrument": "ksf",
        "ksf_W": {str(W): v for W, v in moyennes.items()},
        "ksf_W_bits_per_cell": {str(W): round(v, 4) for W, v in bits.items()},
        "ksf_last": moyennes[last_w],
        "ksf_first": moyennes[first_w],
        "ksf_last_minus_first": moyennes[last_w] - moyennes[first_w],
        "ksf_last_bits_per_cell": round(bits[last_w], 4),
    }
    row["summary"] = (
        f"KSF W={last_w}: {row['ksf_last_bits_per_cell']:.3f} "
        f"bits/cellule ({row['ksf_last']:.3f} octets)"
    )
    return row


def _rangee_lz_de_l_organe_avant(resultats, *, rule, preset, n_cells, n_steps):
    """Ce que l'ORGANE publiait AVANT l'extraction pour l'instrument LZ.

    Comme pour le KSF, le calcul est repris ici, independamment du module :
    les complexites par contexte, le rapport de verdict `k_last / k_first`
    (0.0 si `k_first` est nul) et le resume.
    """
    row = {
        "rule": rule,
        "preset": preset,
        "n_cells": n_cells,
        "n_steps": n_steps,
        "instrument": "lz",
        "lz_W": {str(r["W"]): r["k_trajectory"] for r in resultats},
        "lz_k_over_n": {str(r["W"]): r["k_over_n"] for r in resultats},
    }
    dernier = max(resultats, key=lambda r: int(r["W"]))
    premier = min(resultats, key=lambda r: int(r["W"]))
    row["k_last"] = dernier["k_trajectory"]
    row["k_first"] = premier["k_trajectory"]
    row["k_last_over_first"] = (
        row["k_last"] / row["k_first"] if row["k_first"] > 0 else 0.0
    )
    row["summary"] = (
        f"LZ K_last={row['k_last']} K_first={row['k_first']} "
        f"ratio={row['k_last_over_first']:.3f}"
    )
    return row


class TestOrganeEtModuleDansLeMemeProcessus:
    """L'ancien organe et le module compares DANS LE MEME PROCESSUS.

    Les fixtures enregistrees plus haut sont liees a l'implementation zlib
    du poste qui les a relevees : une implementation differente (zlib-ng)
    compresse autrement, et la rangee KSF n'a plus les memes valeurs. Ce
    controle ne s'appuie sur AUCUNE fixture : il RECALCULE, dans le test,
    ce que l'organe d'avant l'extraction publiait, et le compare a ce que
    l'organe publie aujourd'hui -- la publication passant par le module.

    Le calcul du test est independant de celui du module : c'est un
    temoin, pas un miroir. L'invariant tient donc sur TOUT zlib, sans
    dependre du poste qui l'execute, et le skip des fixtures KSF ne laisse
    aucun invariant sans controle.
    """

    def test_la_rangee_ksf_publiee_est_celle_de_l_organe_avant(self):
        """L'organe publie ce que l'organe d'avant publiait.

        La MESURE vient de l'organe (c'est lui qui compresse, donc les
        valeurs dependent du zlib de la machine) ; la PUBLICATION attendue
        est recalculee ici, sans passer par le module. Les deux sont
        comparees en JSON : l'ordre des cles compte autant que les
        valeurs.
        """
        organe = _organe()
        rules, preset = (0, 30), "single-cell"
        n_cells, n_steps = 16, 16
        contextes = (1, 2, 4, 8, 16, 32)
        publiees = organe.measure_seed_instrument_landscape(
            rules=rules, presets=(preset,), instruments=("ksf",),
            n_cells=n_cells, n_steps=n_steps,
        )
        assert len(publiees) == len(rules)
        for rule, publiee in zip(rules, publiees):
            trajectoire = organe.wolfram_trajectory_from_state(
                organe.wolfram_seed_preset(preset, n_cells), rule, n_steps)
            valeurs = organe._mesure_ksf(trajectoire, contextes)
            attendue = _rangee_ksf_de_l_organe_avant(
                valeurs, rule=rule, preset=preset, n_cells=n_cells,
                n_steps=n_steps)
            assert (
                json.dumps(publiee, ensure_ascii=False)
                == json.dumps(attendue, ensure_ascii=False)
            )

    def test_la_rangee_lz_publiee_est_celle_de_l_organe_avant(self):
        """Meme comparaison pour l'instrument LZ, lui aussi zlib-sensible.

        La mesure sort de l'organe (`measure_k_trajectory`), la publication
        attendue est recalculee ici sans passer par le module.
        """
        organe = _organe()
        rule, preset = 0, "single-cell"
        n_cells, n_steps = 16, 16
        publiee = organe.measure_seed_instrument_landscape(
            rules=(rule,), presets=(preset,), instruments=("lz",),
            n_cells=n_cells, n_steps=n_steps,
        )[0]
        etat = organe.wolfram_seed_preset(preset, n_cells)
        trajectoire = organe.wolfram_trajectory_from_state(etat, rule, n_steps)
        grille = organe._traj_states_to_grid(trajectoire)
        resultats = organe.measure_k_trajectory(
            "wolfram_R30_preset_single-cell", grille,
            n_values=(1, 2, 4, 8, 16, 32),
        )
        attendue = _rangee_lz_de_l_organe_avant(
            resultats, rule=rule, preset=preset, n_cells=n_cells,
            n_steps=n_steps)
        assert (
            json.dumps(publiee, ensure_ascii=False)
            == json.dumps(attendue, ensure_ascii=False)
        )


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
