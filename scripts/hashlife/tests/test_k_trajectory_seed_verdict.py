"""Tests de la COUPE DE DECISION du verdict de discrimination des seeds
(#26364, tranche T7).

`scripts/hashlife/k_trajectory.py` faisait, dans `seed_discrimination_verdict`,
la CONFRONTATION de ses MESURES : le verdict par cellule, le plancher
absolu du delta, les seuils de ratio, la garde d'echelle, le verdict global
et les mesures brutes publiees.

Cette confrontation vit desormais dans `scripts/ci/k_trajectory_seed_verdict.py`,
un module PUR : ni reseau, ni disque, ni horloge, ni journal, ni import de
l'organe, ni numpy. Ces tests verrouillent : la PURETE du module (ARBRE
SYNTAXTIQUE), chaque VERDICT de cellule (graine discriminante, non
discriminante, ecart sous le plancher, paire manquante, cellule nulle), la
GARDE D'ECHELLE (SATURATED) et son message au mot pres, le VERDICT GLOBAL,
les MESURES PUBLIEES (le verdict reste falsifiable sans relancer la mesure)
et le RACCORD de l'organe -- compare a la fixture ENREGISTREE (le JSON
commite, mesure reelle a n=512) et a un recalcul independant (temoin).

Run: python -m pytest scripts/hashlife/tests/test_k_trajectory_seed_verdict.py
"""
from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

import pytest

HASHLIFE_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = Path(__file__).resolve().parents[3]
MODULE_PATH = REPO_ROOT / "scripts" / "ci" / "k_trajectory_seed_verdict.py"
ORGAN_PATH = HASHLIFE_DIR / "k_trajectory.py"
COMMITTED_JSON = HASHLIFE_DIR / "wolfram_seed_test_results.json"

for chemin in (HASHLIFE_DIR, REPO_ROOT / "scripts" / "ci"):
    if str(chemin) not in sys.path:
        sys.path.insert(0, str(chemin))

import k_trajectory_seed_verdict as seed_verdict  # noqa: E402

#: La cle qui porte la valeur de verdict, par instrument.
CLEF_VERDICT = {
    "lz": "k_last_over_first",
    "ksf": "ksf_last_bits_per_cell",
    "blocks": "blocks_lz76_std_at_Wmax",
}


def _rangee(
    instrument: str,
    preset: str,
    rule: int,
    valeur: float,
    n_cells: int = 512,
) -> dict:
    """Une rangee de paysage synthetique, comme l'organe en publie."""
    return {
        "instrument": instrument,
        "preset": preset,
        "rule": rule,
        "n_cells": n_cells,
        CLEF_VERDICT[instrument]: valeur,
    }


def _paire(
    instrument: str,
    preset: str,
    v30: float,
    v110: float,
    n_cells: int = 512,
) -> list[dict]:
    """La paire R30 / R110 d'une cellule, au-dessus du plancher d'echelle."""
    return [
        _rangee(instrument, preset, 30, v30, n_cells),
        _rangee(instrument, preset, 110, v110, n_cells),
    ]


def _organe():
    """L'organe, importe depuis le dossier hashlife (conftest : ict)."""
    import k_trajectory
    return k_trajectory


def _paysage_commite() -> dict:
    """Le JSON commite : la mesure reelle a n=512 (48 rangees)."""
    return json.loads(COMMITTED_JSON.read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# La PURETE du module
# ---------------------------------------------------------------------------

class TestPureteDuModule:
    """Le module ne parle a PERSONNE : il est lisible hors ligne.

    Le module est lu sur son ARBRE SYNTAXTIQUE, pas sur son texte : sa
    docstring parle de `ict.wolfram_step` pour dire ce que le module ne
    fait PAS, et un tri par motif confondrait la mention avec l'import.
    """

    def test_le_module_n_importe_rien_d_interdit(self):
        """Aucun import de l'organe, de numpy, ni d'un acces au monde."""
        arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
        modules_interdits = {
            "numpy", "k_trajectory", "ict", "os", "sys", "shutil", "pathlib",
            "time", "datetime", "subprocess", "urllib", "requests", "socket",
            "tempfile", "importlib", "pickle", "ctypes", "argparse", "json",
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
            "time", "monotonic", "getcwd", "mkdir", "system", "popen",
        }
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Call):
                nom = ast.unparse(noeud.func)
                assert nom not in appels_interdits, (
                    f"le module de decision n'appelle pas {nom}()"
                )

    def test_le_module_ne_donne_aucun_code_de_sortie(self):
        """Un module propose, il ne fait pas autorite : il ne decide rien
        de l'execution, il rend un verdict."""
        arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Call):
                nom = ast.unparse(noeud.func)
                assert nom not in {"exit", "quit", "sys.exit"}, (
                    f"le module de decision n'appelle pas {nom}()"
                )

    def test_le_module_ne_depend_d_aucun_module_du_depot(self):
        """Le module est autonome : il n'importe que la bibliotheque
        standard (le typage), jamais un autre module du depot -- il ne
        depend donc d'aucun etat de travail."""
        arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
        imports = set()
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                imports.update(a.name for a in noeud.names)
            elif isinstance(noeud, ast.ImportFrom):
                imports.add(noeud.module or "")
        assert imports == {"__future__", "typing"}, (
            f"le module de decision n'importe que le typage : {imports}"
        )

    def test_le_module_expose_les_constantes_de_decision(self):
        """Les seuils sont PUBLIES par le module : la decision, pas l'organe."""
        assert seed_verdict.MIN_N_CELLS == 512
        assert seed_verdict.ABS_DELTA_FLOOR == 0.05
        assert seed_verdict.RATIO_DISCRIMINANT == 0.20
        assert seed_verdict.RATIO_WEAK == 0.05
        assert seed_verdict.RULE_CONTROLE == 30
        assert seed_verdict.RULE_REFERENCE == 110

    def test_les_instruments_du_module_sont_ceux_du_paysage(self):
        """Les deux modules PURs ne doivent pas diverger sur les noms."""
        import k_trajectory_seed_landscape as seed_landscape
        assert seed_verdict.INSTRUMENTS == seed_landscape.INSTRUMENTS
        assert seed_verdict.INSTRUMENT_LZ == seed_landscape.INSTRUMENT_LZ
        assert seed_verdict.INSTRUMENT_KSF == seed_landscape.INSTRUMENT_KSF
        assert seed_verdict.INSTRUMENT_BLOCKS == seed_landscape.INSTRUMENT_BLOCKS


# ---------------------------------------------------------------------------
# Le VERDICT d'une cellule
# ---------------------------------------------------------------------------

class TestVerdictDeCellule:
    """Chaque cellule (instrument x preset) a un verdict, et un seul."""

    def test_une_graine_discriminante_donne_DISCRIMINANT(self):
        """Un vrai signal (delta 0.414, ratio 0.55) reste DISCRIMINANT."""
        paysage = _paire("lz", "wolfram-0001000", 0.752, 0.338)
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["lz"]["wolfram-0001000"] == "DISCRIMINANT"

    def test_une_graine_non_discriminante_donne_NONDISCRIMINANT(self):
        """Les deux regles rendent la meme valeur : rien a dire."""
        paysage = _paire("ksf", "single-cell", 0.42, 0.42)
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["ksf"]["single-cell"] == "NONDISCRIMINANT"

    def test_un_ecart_sous_le_plancher_donne_NONDISCRIMINANT(self):
        """Le CONTRE-MESURE mesuree (c.6078963240) : ratio 0.307 pour un
        delta absolu de 0.027 -- le ratio seul fabriquait un DISCRIMINANT
        sur du bruit."""
        paysage = _paire("lz", "random-dense", 0.088, 0.061)
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["lz"]["random-dense"] == "NONDISCRIMINANT"
        mesure = v["measurements"]["lz"]["random-dense"]
        assert mesure["ratio"] > 0.20
        assert mesure["abs_delta"] < seed_verdict.ABS_DELTA_FLOOR

    def test_un_ecart_juste_sous_le_plancher_est_du_bruit(self):
        """0.35 - 0.30 vaut 0.04999999999999999 : sous le plancher, le
        ratio (0.1428...) ne suffit pas, la cellule est NONDISCRIMINANT
        -- sans le plancher elle serait WEAK-DISCRIMINANT."""
        paysage = _paire("lz", "p", 0.35, 0.30)
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["lz"]["p"] == "NONDISCRIMINANT"

    def test_un_ecart_juste_au_dessus_du_plancher_passe_le_plancher(self):
        """1.0 - 0.95 vaut 0.050000000000000044 : le plancher est franchi,
        le ratio (0.05000000000000004) donne WEAK-DISCRIMINANT."""
        paysage = _paire("lz", "p", 1.0, 0.95)
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["lz"]["p"] == "WEAK-DISCRIMINANT"

    def test_un_ratio_sous_le_seuil_de_discrimination_donne_WEAK(self):
        """Delta au-dessus du plancher mais ratio sous 0.20 : la difference
        existe, elle est petite."""
        paysage = _paire("lz", "p", 1.000, 0.850)
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["lz"]["p"] == "WEAK-DISCRIMINANT"

    def test_un_ratio_de_0_20_pile_donne_WEAK(self):
        """1.0 - 0.8 vaut 0.19999999999999996 : le seuil est STRICT (ratio >
        0.20), la cellule reste WEAK-DISCRIMINANT."""
        paysage = _paire("lz", "p", 1.0, 0.8)
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["lz"]["p"] == "WEAK-DISCRIMINANT"

    def test_un_ratio_de_0_20_franchi_donne_DISCRIMINANT(self):
        """1.0 - 0.79 vaut 0.21000000000000002, ratio 0.21000000000000002 :
        le seuil franchi, la cellule est DISCRIMINANT."""
        paysage = _paire("lz", "p", 1.0, 0.79)
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["lz"]["p"] == "DISCRIMINANT"

    def test_un_ratio_sous_le_seuil_faible_donne_NONDISCRIMINANT(self):
        """Delta au-dessus du plancher, ratio sous 0.05 : la difference
        existe, elle est negligeable."""
        paysage = _paire("lz", "p", 1.0, 0.951)
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["lz"]["p"] == "NONDISCRIMINANT"

    def test_une_cellule_nulle_donne_NONDISCRIMINANT(self):
        """Deux valeurs nulles : le ratio n'a pas de denominateur, la
        cellule est NONDISCRIMINANT et les mesures restent publiees."""
        paysage = _paire("ksf", "p", 0.0, 0.0)
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["ksf"]["p"] == "NONDISCRIMINANT"
        assert v["measurements"]["ksf"]["p"] == {
            "v30": 0.0, "v110": 0.0, "abs_delta": 0.0, "ratio": 0.0,
        }

    def test_une_paire_manquante_donne_INCOMPLETE(self):
        """Pas de R110 dans le paysage : la cellule n'est pas complete, et
        AUCUNE mesure n'est publiee pour elle."""
        paysage = [_rangee("lz", "p", 30, 0.9)]
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["lz"]["p"] == "INCOMPLETE"
        assert v["measurements"]["lz"] == {}

    def test_un_instrument_inconnu_vaut_zero_et_ne_plante_pas(self):
        """Un instrument hors nomenclature ne vaut aucune mesure : la
        cellule est NONDISCRIMINANT, la mesure brute (0.0) reste publiee."""
        paysage = [
            {"instrument": "kolmogorov", "preset": "p", "rule": 30, "n_cells": 512},
            {"instrument": "kolmogorov", "preset": "p", "rule": 110, "n_cells": 512},
        ]
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["kolmogorov"]["p"] == "NONDISCRIMINANT"
        assert v["measurements"]["kolmogorov"]["p"]["v30"] == 0.0

    def test_une_cellule_dupliquee_est_tranchee_par_le_paysage(self):
        """Deux rangees pour la meme cellule : la PREMIERE du paysage
        gagne, comme avant l'extraction."""
        paysage = _paire("lz", "p", 0.9, 0.1) + _paire("lz", "p", 0.2, 0.2)
        v = seed_verdict.verdict(paysage)
        assert v["measurements"]["lz"]["p"]["v30"] == 0.9
        assert v["per_instrument"]["lz"]["p"] == "DISCRIMINANT"

    def test_les_presets_sont_publies_par_order_alphabetique(self):
        paysage = (
            _paire("lz", "zzz", 0.9, 0.1) + _paire("lz", "aaa", 0.9, 0.1)
        )
        v = seed_verdict.verdict(paysage)
        assert list(v["per_instrument"]["lz"]) == ["aaa", "zzz"]
        assert list(v["measurements"]["lz"]) == ["aaa", "zzz"]

    def test_les_instruments_sont_publies_par_order_alphabetique(self):
        paysage = (
            _paire("lz", "p", 0.9, 0.1) + _paire("ksf", "p", 0.9, 0.1)
            + _paire("blocks", "p", 0.9, 0.1)
        )
        v = seed_verdict.verdict(paysage)
        assert list(v["per_instrument"]) == ["blocks", "ksf", "lz"]
        assert list(v["measurements"]) == ["blocks", "ksf", "lz"]

    def test_chaque_instrument_a_sa_cle_de_verdict(self):
        """La valeur de verdict d'une cellule vient de la MESURE de son
        instrument : LZ, KSF et blocks n'ont pas la meme unite."""
        paysage = (
            _paire("lz", "p", 0.9, 0.1)
            + _paire("ksf", "p", 0.9, 0.1)
            + _paire("blocks", "p", 0.9, 0.1)
        )
        v = seed_verdict.verdict(paysage)
        for instrument in ("lz", "ksf", "blocks"):
            assert v["per_instrument"][instrument]["p"] == "DISCRIMINANT"
            assert v["measurements"][instrument]["p"]["v30"] == 0.9


# ---------------------------------------------------------------------------
# La GARDE D'ECHELLE
# ---------------------------------------------------------------------------

class TestGardeDEchelle:
    """Sous le plancher de cadrage zlib, aucune discrimination n'est
    publiable."""

    def test_sous_le_plancher_toutes_les_cellules_sont_SATUREES(self):
        paysage = (
            _paire("lz", "p", 0.9, 0.1, n_cells=64)
            + _paire("ksf", "p", 0.9, 0.1, n_cells=64)
        )
        v = seed_verdict.verdict(paysage)
        for verdicts in v["per_instrument"].values():
            assert all(val == "SATURATED" for val in verdicts.values())

    def test_le_verdict_global_sature_dit_pourquoi(self):
        """Le message dit pourquoi : la fenetre packee est sous le plancher
        de cadrage zlib, R30 et R110 y rendent la meme constante."""
        paysage = _paire("lz", "p", 0.9, 0.1, n_cells=64)
        v = seed_verdict.verdict(paysage)
        assert v["global"] == (
            "WOLFRAM-SEED-SATURATED (n_cells=64 < 512 : la fenetre packee "
            "est sous le plancher de cadrage zlib, R30 et R110 y rendent la "
            "meme constante -- toute discrimination publiee a cette echelle "
            "est un artefact)"
        )

    def test_le_verdict_sature_ne_publie_aucune_mesure(self):
        paysage = _paire("lz", "p", 0.9, 0.1, n_cells=64)
        v = seed_verdict.verdict(paysage)
        assert v["measurements"] == {}
        assert v["discriminative_presets"] == 0

    def test_le_verdict_sature_compte_toute_ses_cellules(self):
        """Le total des cellules compte meme quand le verdict est SATURE :
        le compte dit ce qui a ete mesure, pas ce qui est publiable."""
        paysage = (
            _paire("lz", "a", 0.9, 0.1, n_cells=64)
            + _paire("ksf", "a", 0.9, 0.1, n_cells=64)
            + _paire("blocks", "b", 0.9, 0.1, n_cells=64)
        )
        v = seed_verdict.verdict(paysage)
        assert v["total_presets"] == 6

    def test_la_garde_prend_le_plus_grand_n_cells_vu(self):
        """Une seule rangee a l'echelle canonique suffit a lever la garde :
        c'est le MAXIMUM des n_cells vus qui fait foi."""
        paysage = (
            _paire("lz", "p", 0.9, 0.1, n_cells=64)
            + _paire("lz", "q", 0.9, 0.1, n_cells=512)
        )
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["lz"]["p"] == "DISCRIMINANT"

    def test_a_511_cellules_le_verdict_est_sature(self):
        paysage = _paire("lz", "p", 0.9, 0.1, n_cells=511)
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["lz"]["p"] == "SATURATED"

    def test_a_512_cellules_le_verdict_est_publie(self):
        paysage = _paire("lz", "p", 0.9, 0.1, n_cells=512)
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["lz"]["p"] == "DISCRIMINANT"


# ---------------------------------------------------------------------------
# Le VERDICT GLOBAL
# ---------------------------------------------------------------------------

class TestVerdictGlobal:
    """L'agregat : combien de cellules sont franchement discriminantes."""

    def test_un_paysage_vide_donne_un_verdict_VIDE(self):
        v = seed_verdict.verdict([])
        assert v == {
            "per_instrument": {},
            "global": "EMPTY",
            "discriminative_presets": 0,
            "total_presets": 0,
            "measurements": {},
        }

    def test_aucune_cellule_discriminante_donne_NONDISCRIMINANT_CONFIRME(self):
        paysage = (
            _paire("lz", "a", 0.42, 0.42)
            + _paire("ksf", "a", 0.42, 0.42)
        )
        v = seed_verdict.verdict(paysage)
        assert v["global"] == "NONDISCRIMINANT_CONFIRME"
        assert v["discriminative_presets"] == 0

    def test_toutes_les_cellules_discriminantes_donnent_DISCRIMINANT_FORT(self):
        """3 cellules (3 instruments x 1 preset), 3 discriminantes."""
        paysage = (
            _paire("lz", "a", 0.90, 0.10)
            + _paire("ksf", "a", 0.90, 0.10)
            + _paire("blocks", "a", 0.90, 0.10)
        )
        v = seed_verdict.verdict(paysage)
        assert v["global"] == "DISCRIMINANT_FORT"
        assert v["discriminative_presets"] == 3
        assert v["total_presets"] == 3

    def test_une_seule_cellule_discriminante_donne_DISCRIMINANT_FAIBLE(self):
        paysage = (
            _paire("lz", "a", 0.90, 0.10)
            + _paire("ksf", "a", 0.42, 0.42)
        )
        v = seed_verdict.verdict(paysage)
        assert v["global"] == "DISCRIMINANT_FAIBLE"
        assert v["discriminative_presets"] == 1
        assert v["total_presets"] == 2

    def test_une_cellule_faible_ne_compte_pas_comme_discriminante(self):
        """Seule une cellule franchement discriminante compte dans le
        compte ; une WEAK reste faible."""
        paysage = (
            _paire("lz", "a", 1.0, 0.85)
            + _paire("ksf", "a", 0.90, 0.10)
        )
        v = seed_verdict.verdict(paysage)
        assert v["per_instrument"]["lz"]["a"] == "WEAK-DISCRIMINANT"
        assert v["discriminative_presets"] == 1

    def test_le_total_des_cellules_compte_les_couples_preset_instrument(self):
        """Le total est le nombre de couples (preset x instrument) du
        paysage -- les cellules incompletes comptent aussi."""
        paysage = (
            _paire("lz", "a", 0.90, 0.10)
            + [_rangee("ksf", "b", 30, 0.9)]
        )
        v = seed_verdict.verdict(paysage)
        assert v["total_presets"] == 4


# ---------------------------------------------------------------------------
# Les MESURES PUBLIEES
# ---------------------------------------------------------------------------

class TestMesuresPubliees:
    """Le verdict est falsifiable sans relancer la mesure."""

    def test_chaque_cellule_publie_ses_quatre_mesures(self):
        paysage = _paire("lz", "p", 0.9, 0.1)
        v = seed_verdict.verdict(paysage)
        assert set(v["measurements"]["lz"]["p"]) == {
            "v30", "v110", "abs_delta", "ratio",
        }

    def test_les_mesures_sont_arrondies_a_quatre_decimales(self):
        paysage = _paire("lz", "p", 0.123456789, 0.1)
        v = seed_verdict.verdict(paysage)
        mesure = v["measurements"]["lz"]["p"]
        assert mesure["v30"] == 0.1235
        assert mesure["v110"] == 0.1
        assert mesure["abs_delta"] == 0.0235
        assert mesure["ratio"] == 0.19

    def test_le_ratio_vale_le_delta_sur_le_max_des_valeurs(self):
        paysage = _paire("ksf", "p", 0.6, 0.2)
        v = seed_verdict.verdict(paysage)
        mesure = v["measurements"]["ksf"]["p"]
        assert mesure["ratio"] == round(
            mesure["abs_delta"] / max(mesure["v30"], mesure["v110"]), 4
        )

    def test_une_cellule_incomplete_ne_publie_aucune_mesure(self):
        paysage = [_rangee("lz", "p", 30, 0.9)]
        v = seed_verdict.verdict(paysage)
        assert v["measurements"]["lz"] == {}

    def test_le_verdict_permet_de_refaire_la_decision(self):
        """Les mesures publiees suffisent a refaire le verdict : le module
        n'est pas une boite noire."""
        paysage = _paire("lz", "random-dense", 0.088, 0.061)
        v = seed_verdict.verdict(paysage)
        mesure = v["measurements"]["lz"]["random-dense"]
        if mesure["abs_delta"] < seed_verdict.ABS_DELTA_FLOOR:
            attendu = "NONDISCRIMINANT"
        elif mesure["ratio"] > seed_verdict.RATIO_DISCRIMINANT:
            attendu = "DISCRIMINANT"
        elif mesure["ratio"] > seed_verdict.RATIO_WEAK:
            attendu = "WEAK-DISCRIMINANT"
        else:
            attendu = "NONDISCRIMINANT"
        assert v["per_instrument"]["lz"]["random-dense"] == attendu


# ---------------------------------------------------------------------------
# La fixture ENREGISTREE : le JSON commite (mesure reelle a n=512)
# ---------------------------------------------------------------------------

class TestVerdictPublieDansLeJsonCommitte:
    """Le verdict publie dans le depot est celui que le module refait."""

    def test_le_verdict_du_module_est_celui_publie_dans_le_json_commite(self):
        """Le paysage REEL mesure a n=512 (48 rangees) donne exactement le
        verdict publie dans `wolfram_seed_test_results.json` -- memes
        cles, meme ordre, memes valeurs."""
        commite = _paysage_commite()
        v = seed_verdict.verdict(commite["landscape"])
        assert (
            json.dumps(v, ensure_ascii=False)
            == json.dumps(commite["verdict"], ensure_ascii=False)
        )

    def test_le_verdict_commite_compte_neuf_cellules_discriminantes(self):
        commite = _paysage_commite()
        v = seed_verdict.verdict(commite["landscape"])
        assert v["global"] == "DISCRIMINANT_FAIBLE"
        assert v["discriminative_presets"] == 9
        assert v["total_presets"] == 12

    def test_la_graine_0001000_est_discriminante_sur_les_trois_instruments(self):
        commite = _paysage_commite()
        v = seed_verdict.verdict(commite["landscape"])
        for instrument in ("lz", "ksf", "blocks"):
            assert v["per_instrument"][instrument]["wolfram-0001000"] == (
                "DISCRIMINANT"
            )

    def test_le_controle_random_dense_reste_nondiscriminant(self):
        """Le controle doit rester nondiscriminant a n=512 : un ratio eleve
        sur un delta de bruit ne fait pas une discrimination."""
        commite = _paysage_commite()
        v = seed_verdict.verdict(commite["landscape"])
        for instrument in ("lz", "ksf", "blocks"):
            assert v["per_instrument"][instrument]["random-dense"] == (
                "NONDISCRIMINANT"
            )
        mesure = v["measurements"]["lz"]["random-dense"]
        assert mesure["ratio"] > 0.20
        assert mesure["abs_delta"] < seed_verdict.ABS_DELTA_FLOOR


# ---------------------------------------------------------------------------
# Le RACCORD avec l'organe
# ---------------------------------------------------------------------------

class TestRaccordAvecLOrgane:
    """L'organe appelle le module, et la decision n'y est plus."""

    def test_l_organe_appelle_le_module_de_decision(self):
        """Le module n'est pas un parallel : l'organe l'appelle."""
        source = ORGAN_PATH.read_text(encoding="utf-8")
        assert "import k_trajectory_seed_verdict as seed_verdict" in source
        assert "seed_verdict.verdict(landscape)" in source

    def test_la_decision_n_est_plus_dans_l_organe(self):
        """Les libelles de verdict ont QUITTE l'organe : il ne decide plus,
        il mesure et il delegue.

        Le controle est fait sur l'ARBRE SYNTAXTIQUE (les constantes de
        chaine), pas sur le texte : la docstring peut nommer les verdicts
        que l'organe ne produit plus. `SATURATED` reste dans l'organe pour
        les AUTRES verdicts (mode wolfram, mode 4classes).
        """
        arbre = ast.parse(ORGAN_PATH.read_text(encoding="utf-8"))
        libelles = {
            "DISCRIMINANT", "WEAK-DISCRIMINANT", "NONDISCRIMINANT",
            "INCOMPLETE", "EMPTY", "NONDISCRIMINANT_CONFIRME",
            "DISCRIMINANT_FORT", "DISCRIMINANT_FAIBLE",
        }
        trouves = sorted({
            noeud.value
            for noeud in ast.walk(arbre)
            if isinstance(noeud, ast.Constant)
            and isinstance(noeud.value, str)
            and noeud.value in libelles
        })
        assert not trouves, (
            f"la decision est encore dans l'organe : {trouves}"
        )

    def test_la_mesure_est_restee_dans_l_organe(self):
        """L'organe garde la mesure : zlib, numpy et les distributions."""
        source = ORGAN_PATH.read_text(encoding="utf-8")
        assert "lz_compressed_length(" in source
        assert "block_entropy_distribution(" in source
        assert "measure_k_trajectory(" in source

    def test_les_constantes_partagees_vautent_le_meme(self):
        """Le plancher d'echelle et le plancher absolu ont UNE source de
        verite : le module. L'organe les relit, il ne les redemande pas."""
        organe = _organe()
        assert organe.WOLFRAM_SEED_MIN_N_CELLS == seed_verdict.MIN_N_CELLS
        assert organe.WOLFRAM_SEED_ABS_DELTA_FLOOR == (
            seed_verdict.ABS_DELTA_FLOOR
        )

    def test_l_organe_et_le_module_donnent_le_meme_verdict(self):
        """Sur le paysage REEL, l'organe (qui delegue) et le module
        donnent le meme verdict, au mot et a la virgule pres."""
        commite = _paysage_commite()
        organe = _organe()
        par_organe = organe.seed_discrimination_verdict(commite["landscape"])
        par_module = seed_verdict.verdict(commite["landscape"])
        assert (
            json.dumps(par_organe, ensure_ascii=False)
            == json.dumps(par_module, ensure_ascii=False)
        )


# ---------------------------------------------------------------------------
# Le TEMOIN : le verdict de l'organe d'AVANT, recalcule ici
# ---------------------------------------------------------------------------

def _verdict_temoin(landscape: list[dict]) -> dict:
    """Ce que l'ORGANE publiait AVANT l'extraction, recalcule ICI.

    Le calcul est repris de la fonction que l'organe portait lui-meme avant
    le deplacement vers `scripts/ci/k_trajectory_seed_verdict.py` : la
    confrontation R30 / R110 cellule par cellule, le plancher absolu AVANT
    le ratio, les seuils, le compte des cellules discriminantes et
    l'agregat global.

    Il est ecrit ici **independamment** du module : c'est un TEMOIN, pas un
    miroir -- si le module change, ce calcul ne change pas.
    """
    if not landscape:
        return {
            "per_instrument": {},
            "global": "EMPTY",
            "discriminative_presets": 0,
            "total_presets": 0,
            "measurements": {},
        }

    presets = sorted({r["preset"] for r in landscape})
    instruments = sorted({r["instrument"] for r in landscape})

    n_cells_seen = {r.get("n_cells", 0) for r in landscape}
    n_cells = max(n_cells_seen) if n_cells_seen else 0
    if n_cells < 512:
        return {
            "per_instrument": {
                instr: {p: "SATURATED" for p in presets}
                for instr in instruments
            },
            "global": (
                f"WOLFRAM-SEED-SATURATED (n_cells={n_cells} < "
                f"512 : la fenetre packee est sous le "
                f"plancher de cadrage zlib, R30 et R110 y rendent la meme "
                f"constante -- toute discrimination publiee a cette echelle "
                f"est un artefact)"
            ),
            "discriminative_presets": 0,
            "total_presets": len(presets) * len(instruments),
            "measurements": {},
        }

    def mesure_valeur(row: dict) -> float:
        if row["instrument"] == "lz":
            return row["k_last_over_first"]
        if row["instrument"] == "ksf":
            return row["ksf_last_bits_per_cell"]
        if row["instrument"] == "blocks":
            return row["blocks_lz76_std_at_Wmax"]
        return 0.0

    per_instrument: dict[str, dict[str, str]] = {}
    measurements: dict[str, dict[str, dict]] = {}
    discriminatives = 0
    for instrument in instruments:
        per_instrument[instrument] = {}
        measurements[instrument] = {}
        for preset in presets:
            def trouve(regle, instrument=instrument, preset=preset):
                return next(
                    (
                        r for r in landscape
                        if r["instrument"] == instrument
                        and r["preset"] == preset
                        and r["rule"] == regle
                    ),
                    None,
                )

            r30 = trouve(30)
            r110 = trouve(110)
            if r30 is None or r110 is None:
                per_instrument[instrument][preset] = "INCOMPLETE"
                continue
            v30 = mesure_valeur(r30)
            v110 = mesure_valeur(r110)
            abs_delta = abs(v30 - v110)
            denom = max(abs(v30), abs(v110), 1e-9)
            ratio = abs_delta / denom
            measurements[instrument][preset] = {
                "v30": round(v30, 4),
                "v110": round(v110, 4),
                "abs_delta": round(abs_delta, 4),
                "ratio": round(ratio, 4),
            }
            if v30 == 0 and v110 == 0:
                per_instrument[instrument][preset] = "NONDISCRIMINANT"
                continue
            if abs_delta < 0.05:
                per_instrument[instrument][preset] = "NONDISCRIMINANT"
                continue
            if ratio > 0.20:
                cellule = "DISCRIMINANT"
            elif ratio > 0.05:
                cellule = "WEAK-DISCRIMINANT"
            else:
                cellule = "NONDISCRIMINANT"
            per_instrument[instrument][preset] = cellule
            if cellule == "DISCRIMINANT":
                discriminatives += 1

    total = len(presets) * len(instruments)
    if discriminatives == 0:
        global_verdict = "NONDISCRIMINANT_CONFIRME"
    elif discriminatives == total:
        global_verdict = "DISCRIMINANT_FORT"
    else:
        global_verdict = "DISCRIMINANT_FAIBLE"

    return {
        "per_instrument": per_instrument,
        "global": global_verdict,
        "discriminative_presets": discriminatives,
        "total_presets": total,
        "measurements": measurements,
    }


class TestTemoinContreModule:
    """Le module contre le temoin : l'implementation d'AVANT, reecrite ici.

    Le temoin ne depend d'aucune fixture : il RECALCULE ce que l'organe
    d'avant publiait -- l'invariant tient sur TOUT zlib et toute mesure.
    """

    def test_le_verdict_du_module_est_celui_du_temoin(self):
        """Sur le paysage REEL mesure a n=512, mot pour mot."""
        commite = _paysage_commite()
        attendu = _verdict_temoin(commite["landscape"])
        obtenu = seed_verdict.verdict(commite["landscape"])
        assert (
            json.dumps(obtenu, ensure_ascii=False)
            == json.dumps(attendu, ensure_ascii=False)
        )

    @pytest.mark.parametrize(
        "paysage",
        [
            [],
            _paire("lz", "p", 0.9, 0.1),
            _paire("lz", "p", 0.088, 0.061),
            _paire("lz", "p", 1.0, 0.85),
            _paire("ksf", "p", 0.0, 0.0),
            _paire("blocks", "p", 0.9, 0.1, n_cells=64),
            [_rangee("lz", "p", 30, 0.9)],
            _paire("lz", "a", 0.9, 0.1) + _paire("ksf", "b", 0.2, 0.2),
        ],
    )
    def test_les_paysages_synthetiques_donnent_le_meme_verdict(self, paysage):
        """Les cas limites -- paysage vide, graine discriminante, ecart
        sous le plancher, cellule nulle, garde d'echelle, paire
        manquante -- donnent le meme verdict des deux cotes."""
        attendu = _verdict_temoin(paysage)
        obtenu = seed_verdict.verdict(paysage)
        assert (
            json.dumps(obtenu, ensure_ascii=False)
            == json.dumps(attendu, ensure_ascii=False)
        )


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
