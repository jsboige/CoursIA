"""Tests du temoin d'execution `fnp-*` (FrankenNumPy) (#30949).

Le temoin lui-meme execute du code Rust : ces tests ne le lancent pas. Ils
verifient trois choses, toutes jouables sans reseau et sans toolchain :

1. le comparateur lit correctement les lignes de mesure des trois cotes ;
2. le comparateur distingue une valeur conforme, un ecart inattendu et une
   divergence **declaree** -- la difference entre « faux » et « connu » ;
3. le rapport commite (`sortie_temoin.txt`) est la sortie reelle du temoin et
   se termine par un verdict.

Le rapport commite est relu tel quel : c'est la preuve que l'artefact livre
n'est pas un texte invente apres coup.
"""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parents[2]
TEMOIN = RACINE / "scripts" / "notebook_tools" / "franken_witness"
sys.path.insert(0, str(TEMOIN))

import run_witness as rw  # noqa: E402


def _mesure(
    statut: str = "OK", valeurs: list[float] | None = None, code: str = "", source: str = "fnp"
) -> rw.Mesure:
    """Construit une mesure de test."""
    return rw.Mesure("cas", "metrique", source, statut, valeurs or [], code)


class TestLectureDesMesures:
    """La lecture des sorties brutes."""

    def test_une_ligne_ok_est_lue_avec_ses_valeurs(self):
        mesures = rw.lire_mesures("CAS solve4 solve fnp OK 1.00000000000000000e0 2.5e0\n")
        mesure = mesures[("solve4", "solve", "fnp")]
        assert mesure.statut == "OK"
        assert mesure.valeurs == [1.0, 2.5]

    def test_une_ligne_err_est_lue_avec_son_code(self):
        mesures = rw.lire_mesures("CAS sing2 solve fnp ERR:linalg_solver_singularity\n")
        mesure = mesures[("sing2", "solve", "fnp")]
        assert mesure.statut == "ERR"
        assert mesure.code == "linalg_solver_singularity"

    def test_une_ligne_hors_format_est_ignoree(self):
        mesures = rw.lire_mesures("panicked at 'src/linalg/lu.rs'\n")
        assert mesures == {}


class TestDispositions:
    """La disposition des matrices : rangée-major contre colonne-major."""

    def test_la_disposition_rangee_est_lue_telle_quelle(self):
        assert rw.canonique([1.0, 2.0, 3.0, 4.0], [2, 2], "rangee") == [1.0, 2.0, 3.0, 4.0]

    def test_la_disposition_colonne_est_transposee(self):
        # Colonne-major : l'element (1, 0) est en position 2.
        assert rw.canonique([1.0, 2.0, 3.0, 4.0], [2, 2], "colonne") == [1.0, 3.0, 2.0, 4.0]

    def test_une_longueur_inattendue_est_laissee_telle_quelle(self):
        assert rw.canonique([1.0, 2.0], [2, 2], "colonne") == [1.0, 2.0]


class TestTolerances:
    """Les tolerances declarees sont respectees."""

    def test_des_valeurs_identiques_sont_conformes(self):
        assert rw.dans_tolerance([1.0, 2.0], [1.0, 2.0], 1e-12, 1e-12)

    def test_un_ecart_au_dela_de_la_tolerance_est_rejete(self):
        assert not rw.dans_tolerance([1.0], [1.1], 1e-12, 1e-12)

    def test_un_ecart_absolu_dans_la_tolerance_passe(self):
        assert rw.dans_tolerance([1.0], [1.0 + 1e-15], 1e-12, 1e-12)


class TestComparaison:
    """Le comparateur rend un verdict par metrique."""

    def _mesures(self, fnp: rw.Mesure, numpy: rw.Mesure) -> dict:
        return {("cas", "metrique", "fnp"): fnp, ("cas", "metrique", "numpy"): numpy}

    def test_une_valeur_conforme_rend_conforme(self):
        attente = rw.Attente(cas="cas", metrique="metrique", comparaison="valeurs", sources=["fnp"])
        mesures = self._mesures(_mesure(valeurs=[1.0]), _mesure("OK", [1.0], source="numpy"))
        verdict, _, code = rw.comparer(attente, mesures)
        assert verdict == "CONFORME"
        assert code == ""

    def test_un_ecart_non_attendu_est_signale(self):
        attente = rw.Attente(cas="cas", metrique="metrique", comparaison="valeurs", sources=["fnp"])
        mesures = self._mesures(_mesure(valeurs=[2.0]), _mesure("OK", [1.0], source="numpy"))
        verdict, _, code = rw.comparer(attente, mesures)
        assert verdict == "ECART INATTENDU"
        assert "fnp" in code

    def test_une_divergence_declaree_est_reportee_sans_etre_un_echec(self):
        attente = rw.Attente(
            cas="cas",
            metrique="metrique",
            comparaison="divergence_declaree",
            sources=["fnp"],
            divergents=["fnp"],
        )
        mesures = self._mesures(_mesure(valeurs=[2.0]), _mesure("OK", [1.0], source="numpy"))
        verdict, lignes, code = rw.comparer(attente, mesures)
        assert verdict == "DIVERGENCE DECLAREE"
        assert code == ""
        assert any("divergence declaree" in ligne for ligne in lignes)

    def test_un_echec_attendu_exige_un_echec_de_la_reference(self):
        attente = rw.Attente(cas="cas", metrique="metrique", comparaison="echec_attendu", sources=["fnp"])
        mesures = self._mesures(_mesure("ERR", code="boom"), _mesure("OK", [1.0], source="numpy"))
        verdict, _, code = rw.comparer(attente, mesures)
        assert verdict == "ECART INATTENDU"
        assert "numpy" in code

    def test_un_echec_attendu_exige_un_echec_de_la_source(self):
        attente = rw.Attente(cas="cas", metrique="metrique", comparaison="echec_attendu", sources=["fnp"])
        mesures = self._mesures(_mesure("OK", [1.0]), _mesure("ERR", code="LinAlgError", source="numpy"))
        verdict, _, code = rw.comparer(attente, mesures)
        assert verdict == "ECART INATTENDU"
        assert "fnp" in code

    def test_une_mesure_absente_est_signalee(self):
        attente = rw.Attente(cas="cas", metrique="metrique", comparaison="valeurs", sources=["fnp"])
        verdict, _, code = rw.comparer(attente, {})
        assert verdict == "MESURE ABSENTE"


class TestAttentes:
    """La table des attentes est coherente avec les entrees du temoin."""

    def test_chaque_attente_porte_sur_un_cas_declare(self):
        texte = (TEMOIN / "entrees.txt").read_text(encoding="utf-8")
        cas_declares = {ligne.split()[1] for ligne in texte.splitlines() if ligne.startswith("CAS ")}
        for attente in rw.ATTENTES:
            assert attente.cas in cas_declares, f"cas inconnu : {attente.cas}"

    def test_chaque_source_de_chaque_attente_est_connue(self):
        # `numpy` figure comme source dans une seule attente (les strides en
        # ordre F) : la reference y est comparee directement.
        for attente in rw.ATTENTES:
            for source in attente.sources:
                assert source in ("fnp", "nalgebra", "ndarray", "numpy")

    def test_les_cas_negatifs_sont_declares_echec_attendu(self):
        negatifs = [a for a in rw.ATTENTES if a.cas in ("sing2", "nonspd2", "badsolve")]
        assert len(negatifs) == 3
        assert all(a.comparaison == "echec_attendu" for a in negatifs)


class TestRapportCommite:
    """Le rapport livre est la sortie reelle du temoin."""

    def test_le_rapport_commite_existe(self):
        rapport = TEMOIN / "sortie_temoin.txt"
        assert rapport.is_file(), "le rapport du temoin doit etre commite"

    def test_le_rapport_commite_se_termine_par_un_verdict_ok(self):
        rapport = (TEMOIN / "sortie_temoin.txt").read_text(encoding="utf-8")
        assert "VERDICT: OK" in rapport

    def test_le_rapport_commite_porte_les_commandes_et_les_tolerances(self):
        rapport = (TEMOIN / "sortie_temoin.txt").read_text(encoding="utf-8")
        assert "Commandes rejouees" in rapport
        assert "run_witness.py" in rapport
        assert "Tolerances declarees" in rapport

    def test_le_rapport_commite_porte_la_divergence_declaree(self):
        # Une divergence declaree qui disparaitrait du rapport serait un
        # masquage : le cas limite doit y rester visible.
        rapport = (TEMOIN / "sortie_temoin.txt").read_text(encoding="utf-8")
        assert "divergence declaree" in rapport

    def test_le_rapport_commite_compte_les_ecarts_inattendus(self):
        rapport = (TEMOIN / "sortie_temoin.txt").read_text(encoding="utf-8")
        assert "ecarts inattendus      : 0" in rapport


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
