"""Tests pytest pour causal_representation_organs.py -- representation causale
et identifiabilite (Epic #19309, pli 4 ; issue #29240).

La suite verifie six choses, dans l'ordre ou elles s'enchainent :

(a) la **non-identifiabilite est demontrable** : sans hypothese, l'objectif de
    reconstruction est exactement plat sous rotation (le decodeur et son
    biais suivent la rotation), et le verdict le dit mot pour mot ;
(b) le **plancher** du sous-espace est une borne basse reelle : aucune base
    du sous-espace n'est plus proche de la verite que lui, et la base
    retenue par une hypothese reste **au-dessus** (le gap brut est
    strictement positif, jamais tronque a zero) ;
(c) le **classifieur** respecte son contrat : objectif plat -> rien ;
    reunion des trois criteres -> identifie ; un seul critere en echec ->
    rien ;
(d) la **diagonale** (monde, hypothese naturelle) est exactement l'ensemble
    des couples identifies, sur plusieurs graines ;
(e) une hypothese qui identifie sur **une graine sur trois** ne suffit pas :
    l'agregat par mediane la rejette ;
(f) les **conventions** du depot sont respectees (pas d'usage de `cuda`, pas
    d'emoji dans le code).

Tout est execute pour de vrai : aucun mock, aucun resultat fige. Les
seuils epingles sont ceux mesures par l'organe lui-meme, pas des valeurs
recopiees ailleurs.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

import numpy as np
import pytest
import torch

_PARENT_DIR = Path(__file__).resolve().parent.parent
if str(_PARENT_DIR) not in sys.path:
    sys.path.insert(0, str(_PARENT_DIR))

import causal_representation_organs as org  # noqa: E402

# Configuration reduite : elle donne exactement les memes verdicts que la
# configuration par defaut (verifie sur les trois graines du carnet), pour une
# duree de l'ordre de 25 s au lieu de 75 s.
CONFIG_REDUITE = {
    "epoques_autoencodeur": 300,
    "epoques_base": 200,
    "nombre_rotations": 16,
}
GRAINES = (20261129, 20261130, 20261131)

TOLERANCE = 1e-9


def _orthogonale_aleatoire(k: int, graine: int) -> np.ndarray:
    """Une matrice orthogonale tiree au sort, hors de l'organe sous test."""
    rng = np.random.default_rng(graine)
    Q, R = np.linalg.qr(rng.normal(size=(k, k)))
    return Q * np.sign(np.diag(R))


@pytest.fixture(scope="module")
def tableau_unitaire() -> list[dict]:
    """Le tableau de verdicts d'une seule graine, en configuration reduite."""
    return org.tableau_verdicts(graine=GRAINES[0], **CONFIG_REDUITE)


@pytest.fixture(scope="module")
def agregat() -> list[dict]:
    """Le tableau de verdicts agrege sur trois graines."""
    return org.tableau_verdicts_multi_graines(graines=GRAINES, **CONFIG_REDUITE)


@pytest.fixture(scope="module")
def contexte_sans_hypothese() -> dict:
    """Un monde prepare, base arbitraire : le cas « aucune »."""
    monde = "sparse"
    graine = GRAINES[0]
    donnees = org.GENERATEURS[monde](n=300, p=8, k=3, graine=graine, bruit=0.35)
    entraine = org.entrainer_autoencodeur(
        donnees.X,
        k=3,
        graine=graine,
        epoques=CONFIG_REDUITE["epoques_autoencodeur"],
    )
    Z_blanche, W = org.blanchir(entraine["Z0"])
    D_blanche, b_blanche = org.transporter_decodeur(
        entraine["modele"].D.detach(),
        W,
        entraine["Z0"],
        entraine["modele"].b_d.detach(),
    )
    Q0 = org._rotations_aleatoires(3, 1, graine + 3)[0]
    Z_blanche = torch.as_tensor(
        Z_blanche.detach().cpu().numpy() @ Q0, dtype=torch.float32
    )
    D_blanche = torch.as_tensor(
        Q0.T @ D_blanche.detach().cpu().numpy(), dtype=torch.float32
    )
    return {
        "monde": monde,
        "donnees": donnees,
        "Z_blanche": Z_blanche,
        "D_blanche": D_blanche,
        "b_blanche": b_blanche,
    }


# ---------------------------------------------------------------------------
# (a) La non-identifiabilite est demontrable
# ---------------------------------------------------------------------------


def test_sans_hypothese_l_objectif_de_reconstruction_est_exactement_plat(
    contexte_sans_hypothese,
) -> None:
    """Sans hypothese, tourner la base ne change rien a l'objectif.

    C'est le temoin central de la non-identifiabilite : les donnees
    determinent l'espace des latentes, pas la base a l'interieur.
    """
    donnees = contexte_sans_hypothese["donnees"]
    Z = contexte_sans_hypothese["Z_blanche"]
    D = contexte_sans_hypothese["D_blanche"]
    b = contexte_sans_hypothese["b_blanche"]
    X = torch.as_tensor(donnees.X, dtype=torch.float32)

    temoin = org.temoigner_non_identifiabilite(
        Z,
        D,
        "aucune",
        graine=GRAINES[0] + 2,
        X=X,
        b=b,
        Z_vrais=donnees.Z_vrais,
        nombre_rotations=CONFIG_REDUITE["nombre_rotations"],
    )

    # L'objectif est plat : la variation relative est nulle au bruit
    # numerique pres (le calcul se fait en float32).
    assert temoin["variation_relative"] <= org.SEUIL_VARIATION_DEFAUT
    assert len(temoin["valeurs_rotations"]) == CONFIG_REDUITE["nombre_rotations"]

    # ... alors que le recouvrement, lui, **varie** : l'espace est identifie,
    # la base ne l'est pas.
    assert (
        temoin["recouvrement_max"] - temoin["recouvrement_min"] > 1e-3
    ), "le recouvrement doit varier sous rotation, sinon le test ne prouve rien"

    # La base retenue par « aucune » est un membre typique de la distribution
    # nulle : elle n'est pas meilleure que le hasard.
    distance = org.distance_appariement(Z, donnees.Z_vrais)["distance"]
    nulles = np.asarray(temoin["distances"], dtype=np.float64)
    p_chance = float((nulles < distance).sum()) / float(nulles.size)
    assert p_chance > org.SEUIL_P_DEFAUT


def test_les_lignes_aucune_portent_le_verdict_de_l_objectif_plat(
    tableau_unitaire,
) -> None:
    """Le tableau dit « objectif plat » la ou aucune hypothese n'est posee."""
    lignes = [ligne for ligne in tableau_unitaire if ligne["critere"] == "aucune"]
    assert len(lignes) == 3
    for ligne in lignes:
        assert ligne["verdict"] == "n'identifie pas (objectif plat)"
        assert ligne["variation_relative"] <= org.SEUIL_VARIATION_DEFAUT
        assert not ligne["identifie"]


def test_l_agregat_reporte_le_meme_constat_graine_par_graine(agregat) -> None:
    """Toutes les graines ont vu le meme constat sur la ligne « aucune »."""
    lignes = [ligne for ligne in agregat if ligne["critere"] == "aucune"]
    assert len(lignes) == 3
    for ligne in lignes:
        assert set(ligne["verdicts_par_graine"]) == {"n'identifie pas (objectif plat)"}
        assert ligne["variation_relative"] <= org.SEUIL_VARIATION_DEFAUT


# ---------------------------------------------------------------------------
# (b) Le plancher est une borne basse reelle
# ---------------------------------------------------------------------------


def test_le_plancher_borne_par_en_bas_la_distance_de_toute_base_du_sous_espace(
    contexte_sans_hypothese,
) -> None:
    """Aucune base du sous-espace n'est plus proche de la verite que le plancher.

    Le plancher est calcule par une route independante (projection des
    facteurs vrais sur le sous-espace appris) ; le test le confronte a des
    bases que l'organe n'a pas vues.
    """
    donnees = contexte_sans_hypothese["donnees"]
    Z = contexte_sans_hypothese["Z_blanche"]

    plancher = org.plancher_sous_espace(Z, donnees.Z_vrais)["plancher"]
    assert 0.0 <= plancher <= 1.0

    Z_np = Z.detach().cpu().numpy()
    distances = [
        org.distance_appariement(
            Z_np @ _orthogonale_aleatoire(3, 9000 + i), donnees.Z_vrais
        )["distance"]
        for i in range(16)
    ]
    assert min(distances) >= plancher - TOLERANCE
    # La base retenue par « aucune » n'est pas non plus en dessous.
    assert (
        org.distance_appariement(Z, donnees.Z_vrais)["distance"]
        >= plancher - TOLERANCE
    )


def test_le_gap_brut_est_strictement_positif_sur_toutes_les_lignes(
    tableau_unitaire,
) -> None:
    """Aucune ligne n'est tronquee a zero : le plancher n'est jamais atteint.

    Le ``gap_au_plancher`` du module est tronque a zero par prudence ; on
    verifie ici que la tronncure n'a pas lieu d'etre : la distance retenue
    reste reellement **au-dessus** du plancher.
    """
    for ligne in tableau_unitaire:
        brut = float(ligne["distance"]) - float(ligne["plancher"])
        assert brut > 0.0, (
            f"{ligne['monde']}/{ligne['critere']} : le gap brut est nul "
            f"(distance={ligne['distance']:.4f}, plancher={ligne['plancher']:.4f})"
        )


# ---------------------------------------------------------------------------
# (c) Le contrat du classifieur
# ---------------------------------------------------------------------------


def test_classer_verdict_respecte_son_contrat() -> None:
    """Le classifieur est une fonction pure, aux trois branches lisibles."""
    # Objectif plat : rien n'identifie, meme avec des criteres parfaits.
    assert (
        org.classer_verdict(0.0, 10.0, 0.0, 0.0)
        == "n'identifie pas (objectif plat)"
    )
    # Reunion des trois criteres : identifie.
    assert org.classer_verdict(0.5, 3.0, 0.05, 0.01) == "identifie"
    # Un seul critere en echec suffit a ne pas identifier.
    assert org.classer_verdict(0.5, 1.0, 0.05, 0.01) == "n'identifie pas"
    assert org.classer_verdict(0.5, 3.0, 0.5, 0.01) == "n'identifie pas"
    assert org.classer_verdict(0.5, 3.0, 0.05, 0.5) == "n'identifie pas"
    # Exactement sur les seuils, la comparaison reste inclusive.
    assert org.classer_verdict(0.5, org.SEUIL_Z_DEFAUT, 0.0, 0.0) == "identifie"
    assert (
        org.classer_verdict(0.5, org.SEUIL_Z_DEFAUT, org.SEUIL_GAP_DEFAUT, 0.0)
        == "identifie"
    )
    assert (
        org.classer_verdict(0.5, org.SEUIL_Z_DEFAUT, 0.0, org.SEUIL_P_DEFAUT)
        == "identifie"
    )
    # Temoin du seuil de plat : un appel a variation_relative == 1e-3 PILE est
    # plat (la comparaison est inclusive, ``<=``) ; juste au-dessus, il ne
    # l'est plus. Pin explicite de la valeur du seuil, pas seulement sa lecture.
    assert org.SEUIL_VARIATION_DEFAUT == 1e-3
    assert (
        org.classer_verdict(1e-3, 10.0, 0.0, 0.0)
        == "n'identifie pas (objectif plat)"
    )
    assert org.classer_verdict(1.1e-3, 10.0, 0.0, 0.0) == "identifie"
    # Temoin du plancher z : sa valeur vaut 2.0 explicitement (les tests plus
    # haut le lisent par constante ; ceci epingle la valeur elle-meme).
    assert org.SEUIL_Z_DEFAUT == 2.0


# ---------------------------------------------------------------------------
# (d) La diagonale des verdicts
# ---------------------------------------------------------------------------


def test_le_tableau_couvre_tous_les_couples(agregat) -> None:
    """Trois mondes x quatre hypotheses, sans doublon."""
    couples = [(ligne["monde"], ligne["critere"]) for ligne in agregat]
    assert len(couples) == 12
    assert len(set(couples)) == 12
    for monde in ("sparse", "multimodal", "temporel"):
        critere_du_monde = [critere for m, critere in couples if m == monde]
        assert set(critere_du_monde) == set(org.CRITERES)


def test_la_diagonale_naturelle_est_exactement_l_ensemble_des_identifies(
    agregat,
) -> None:
    """Le tableau identifie exactement les hypotheses naturelles de chaque monde."""
    identifies = {
        (ligne["monde"], ligne["critere"])
        for ligne in agregat
        if ligne["identifie"]
    }
    attendus = {(monde, org.MONDE_NATUREL[monde]) for monde in org.MONDE_NATUREL}
    assert identifies == attendus

    for ligne in agregat:
        naturelle = ligne["critere"] == ligne["hypothese_naturelle"]
        assert ligne["identifie"] == naturelle, (
            f"{ligne['monde']}/{ligne['critere']} : {ligne['verdict']}"
        )
        if naturelle:
            assert ligne["verdict"] == "identifie"
        else:
            # La ligne « aucune » porte la variante « objectif plat », les
            # six autres hypotheses fausses la variante simple.
            assert ligne["verdict"].startswith("n'identifie pas")


def test_chaque_hypothese_naturelle_batte_le_chance_et_atteint_le_plancher(
    agregat,
) -> None:
    """Les trois criteres de l'hypothese naturelle sont satisfaits ensemble.

    C'est la **conjonction** qui fait le verdict : c'est elle qui est
    epinglee ici, pas un critere isole.
    """
    for ligne in agregat:
        if ligne["critere"] != ligne["hypothese_naturelle"]:
            continue
        assert ligne["z"] >= org.SEUIL_Z_DEFAUT, ligne
        assert ligne["gap_au_plancher"] <= org.SEUIL_GAP_DEFAUT, ligne
        assert ligne["p_chance"] <= org.SEUIL_P_DEFAUT, ligne
        assert ligne["taux_reussite"] == 1.0, ligne
        assert ligne["nombre_graines"] == len(GRAINES)


def test_une_hypothese_qui_reussit_sur_une_seule_graine_ne_suffit_pas(
    agregat,
) -> None:
    """L'agregat par mediane rejette ce qu'une graine sur trois accepte.

    ``multimodal`` x ``parcimonie_causale`` est le cas mesure : une graine
    sur trois l'identifie (le bruit domine la separation), l'agregat la
    rejette. Le taux de reussite compte ce qui s'est passe graine par
    graine ; le verdict porte sur la mediane.
    """
    ligne = next(
        ligne
        for ligne in agregat
        if ligne["monde"] == "multimodal"
        and ligne["critere"] == "parcimonie_causale"
    )
    assert 0.0 < ligne["taux_reussite"] < 1.0
    assert ligne["verdict"] == "n'identifie pas"
    assert not ligne["identifie"]


def test_les_hypotheses_faus_restent_au_dessus_du_plancher(agregat) -> None:
    """Ce qu'une hypothese **ne suffit pas** a acheter : le plancher.

    Pour les six couples (monde, hypothese) qui ne sont pas naturels, la
    base retenue reste au-dessus du seuil du plancher : l'hypothese n'a
    pas rapproche la base de la verite.
    """
    faux = [
        ligne
        for ligne in agregat
        if ligne["critere"] != ligne["hypothese_naturelle"]
        and ligne["critere"] != "aucune"
    ]
    assert len(faux) == 6
    for ligne in faux:
        assert ligne["gap_au_plancher"] > org.SEUIL_GAP_DEFAUT, ligne
        assert ligne["verdict"] == "n'identifie pas"


# ---------------------------------------------------------------------------
# (e) Determinisme et forme des livrables
# ---------------------------------------------------------------------------


def test_le_tableau_est_deterministe_a_graine_fixe() -> None:
    """Deux appels avec la meme graine rendent les memes nombres."""
    config = {
        "n": 150,
        "p": 6,
        "k": 3,
        "epoques_autoencodeur": 200,
        "epoques_base": 150,
        "nombre_rotations": 8,
    }
    premier = org.tableau_verdicts(graine=GRAINES[0], **config)
    second = org.tableau_verdicts(graine=GRAINES[0], **config)
    assert len(premier) == len(second)
    for gauche, droite in zip(premier, second):
        for cle in (
            "distance",
            "plancher",
            "gap_au_plancher",
            "z",
            "p_chance",
            "variation_relative",
            "verdict",
        ):
            assert gauche[cle] == droite[cle], (cle, gauche[cle], droite[cle])


def test_resume_tableau_accepte_les_deux_formes(tableau_unitaire, agregat) -> None:
    """Le resume tabulaire se lit sur une ligne unitaire comme sur l'agregat."""
    unitaire = org.resume_tableau(tableau_unitaire)
    assert len(unitaire) == 12
    for cle in ("plancher", "gap_au_plancher", "z", "p_chance", "verdict"):
        assert cle in unitaire[0]

    agrege = org.resume_tableau(agregat)
    assert len(agrege) == 12
    for cle in ("plancher", "gap_au_plancher", "z", "p_chance", "verdict"):
        assert cle in agrege[0]


# ---------------------------------------------------------------------------
# (f) Conventions du depot
# ---------------------------------------------------------------------------


def test_le_module_ne_requiert_pas_cuda() -> None:
    """Le carnet tourne sur CPU : aucun usage de CUDA dans le module."""
    source = (_PARENT_DIR / "causal_representation_organs.py").read_text(
        encoding="utf-8"
    )
    for motif in ("torch.cuda", ".cuda()", 'device="cuda"', "device='cuda'"):
        assert motif not in source, motif


def test_le_module_ne_contient_pas_d_emoji() -> None:
    """Pas d'emoji dans le code (regle de style du depot)."""
    source = (_PARENT_DIR / "causal_representation_organs.py").read_text(
        encoding="utf-8"
    )
    # Blocs emoji. La sous-plage des indicateurs regionaux (U+1F1E6-U+1F1FF)
    # est un SOUS-ENSEMBLE de U+1F000-U+1FAFF : on ne la repete pas. La classe
    # ne contient aucun U+FFFD (verifie : `emoji.search(chr(0xFFFD))` est None).
    emoji = re.compile(
        "[\U0001f000-\U0001faff\u2600-\u27bf\u2b00-\u2bff\ufe0f]"
    )
    trouves = sorted({caractere for caractere in emoji.findall(source)})
    assert not trouves, f"emoji dans le module : {trouves}"
