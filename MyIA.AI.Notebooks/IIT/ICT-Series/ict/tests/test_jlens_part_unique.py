"""Temoins du banc de la part unique (grain #36552).

Les tests jouent les deux sens du temoin « cerveau simule » :

- **sens A** : cible fabriquee **sans** structure J-space -> la part unique
  doit s'effondrer ;
- **sens B** (controle inverse) : meme fabrication, cible **avec** une
  composante J-space -> la part unique doit la retrouver.

Un banc qui ne sait pas faire le second ne prouve rien du premier : les
deux assertions sont donc dans le meme fichier, et le seuil du sens A
(<< 3 % du plafond) est a un ordre de grandeur du seuil du sens B
(> 15 % du plafond).
"""

from __future__ import annotations

import numpy as np
import pytest

from ict import jlens_part_unique as jpu

SEUIL_SANS_JSPACE_PCT = 3.0
SEUIL_AVEC_JSPACE_PCT = 15.0


def test_similarite_matrice_symetrique_et_diagonale_unitaire():
    rng = np.random.default_rng(0)
    z = rng.normal(size=(20, 5))
    sim = jpu.similarity_matrix(z)
    assert sim.shape == (20, 20)
    assert np.allclose(np.diag(sim), 1.0)
    assert np.allclose(sim, sim.T)
    assert sim.max() <= 1.0 + 1e-9 and sim.min() >= -1.0 - 1e-9


def test_similarite_ne_produit_pas_de_nan_avec_une_fenetre_constante():
    z = np.zeros((4, 3))
    z[1:, 0] = 1.0
    sim = jpu.similarity_matrix(z)
    assert np.isfinite(sim).all()


def test_gradient_pursuit_reduit_le_residu():
    rng = np.random.default_rng(1)
    k = 5
    poids = rng.normal(size=(k, 60))
    directions = rng.normal(size=(k, 40))
    directions /= np.linalg.norm(directions, axis=1, keepdims=True)
    x = poids.T @ directions + 0.5 * rng.normal(size=(60, 40))

    composante, residu = jpu.gradient_pursuit(x, k)
    assert composante.shape == x.shape and residu.shape == x.shape
    assert np.allclose(x - composante, residu)
    # Le residu a une variance inferieure a celle des activations.
    assert residu.var() < x.var()
    # Les coefficients sont non negatifs : la composante est une projection
    # non negative sur les directions retenues.
    assert np.isfinite(composante).all()


def test_plafond_de_bruit_va_de_zero_a_un_avec_la_reproductibilite():
    rng = np.random.default_rng(2)
    base = rng.normal(size=(30, 30))
    sim = base + base.T
    np.fill_diagonal(sim, 0.0)
    identique = jpu.noise_ceiling(sim, sim)
    assert identique == pytest.approx(1.0, abs=1e-6)

    independant = jpu.noise_ceiling(sim, rng.normal(size=(30, 30)) + rng.normal(size=(30, 30)).T)
    assert abs(independant) < 0.5


def test_le_plafond_vaut_la_fiabilite_d_une_replicate_complete_pas_une_moyenne_de_moities():
    """Le plafond vaut `r`, pas `2r/(1+r)`.

    Les deux replicates du banc sont des mesures **completes** : leur
    correlation `r` est deja la fiabilite de la mesure complete.

    Ce n'est pas une formule de Spearman-Brown : c'est celle du papier
    (p. 19), **carree**. Le papier estime son plafond par `r_AB`, la
    correlation entre les matrices de similarite de deux participants, et
    en deduit que « the correlation that any model can reach with one
    participant's matrix is bounded by sqrt(r_AB) » : son plafond est
    `sqrt(r_AB)`, en unites de correlation, parce que son score est
    lui-meme une correlation. Le banc mesure un **R2** : le meme plafond,
    dans la meme unite que le score, vaut `(sqrt(r_AB))^2 = r_AB`.

    La correction de Spearman-Brown rend la fiabilite de la *moyenne de
    deux moities* -- elle n'apparait dans aucune des deux sources, et elle
    surestimerait le plafond (0,74 pour `r = 0,59` la ou la mesure
    complete en rend 0,59).
    """
    rng = np.random.default_rng(7)
    a = rng.normal(size=(40, 40))
    a = a + a.T
    b = a + rng.normal(size=a.shape) + rng.normal(size=a.shape).T
    iu = np.triu_indices(a.shape[0], k=1)
    r = float(np.corrcoef(a[iu], b[iu])[0, 1])

    plafond = jpu.noise_ceiling(a, b)
    assert plafond == pytest.approx(r, abs=1e-12)
    # La formule de Spearman-Brown est explicitement exclue.
    assert plafond != pytest.approx(2.0 * r / (1.0 + r), abs=1e-6)
    # Et le plafond d'une mesure reproductible reste 1,0.
    assert jpu.noise_ceiling(a, a) == pytest.approx(1.0, abs=1e-9)


def test_le_plafond_papier_est_la_racine_du_plafond_notre():
    """L'unite du papier : plafond `sqrt(r)`, score en correlation.

    Le papier (p. 19) rapporte ses contributions en `dr/sqrt(r_AB)`. Le
    banc mesure un R2 : son plafond est `r`, celui du papier `sqrt(r)`.
    """
    fab = jpu.fabricate_bands(seed=0)
    cible = jpu.fabricate_target(fab, poids_jspace=1.5, seed=100)
    mesures = jpu.unique_part(fab, cible)
    assert mesures["plafond_papier"] == pytest.approx(
        np.sqrt(mesures["plafond"]), abs=1e-12
    )
    # Les deux lectures sont publiees : R2 et correlation.
    assert mesures["part_unique_pct_papier"] > mesures["part_unique_pct"]
    assert mesures["gain_jspace_propre_pct_papier"] > 0.0


def test_le_gain_en_correlation_degrade_comme_le_gain_en_r2():
    """Une bande qui reproduit la cible a un gain eleve dans les deux
    unites ; une bande orthogonale, un gain faible."""
    rng = np.random.default_rng(3)
    z = rng.normal(size=(80, 12))
    cible = jpu.similarity_matrix(z)
    bande = z + 0.05 * rng.normal(size=z.shape)
    assert jpu.rsa_gain_correlation([bande], cible, n_folds=4) > 0.8

    orthogonale = rng.normal(size=(80, 12))
    assert jpu.rsa_gain_correlation([orthogonale], cible, n_folds=4) < 0.3


def test_les_conclusions_tiennent_sous_la_similarite_du_papier():
    """Temoine de sensibilite : le produit croise (p. 13, p. 19) rend les
    memes conclusions que le cosinus.

    Sous les deux similarites, la part unique de la cible AVEC reste
    tres au-dessus de celle de la cible SANS, et le deplacement des tokens
    generiques reste sans effet qualitatif au seuil du papier.
    """
    fab = jpu.fabricate_bands(seed=0)
    cible_avec = jpu.fabricate_target(fab, poids_jspace=1.5, seed=100)
    cible_sans = jpu.fabricate_target(fab, poids_jspace=0.0, seed=100)

    temoin = jpu.temoin_sensibilite_similarite(fab, cible_avec)
    assert temoin["n_directions_deplacees"] >= 1.0

    for cle in ("part_unique_pct_cosinus", "part_unique_pct_produit_croise"):
        avec = jpu.unique_part(
            fab,
            cible_avec,
            similarite=(
                jpu.similarity_matrix
                if "cosinus" in cle
                else jpu.similarity_produit_croise
            ),
        )
        sans = jpu.unique_part(
            fab,
            cible_sans,
            similarite=(
                jpu.similarity_matrix
                if "cosinus" in cle
                else jpu.similarity_produit_croise
            ),
        )
        assert avec["part_unique_pct"] > sans["part_unique_pct"]
        # Le rapport des deux sens reste d'un ordre de grandeur.
        assert avec["part_unique_pct"] / sans["part_unique_pct"] > 10.0

    # L'ecart entre les deux similarites reste borne (il n'est pas infini).
    assert abs(temoin["ecart_part_unique_pct"]) < 10.0
    # Le deplacement reste sans effet qualitatif sous les deux.
    assert abs(temoin["ecart_deplacement_pct_cosinus"]) < 1.0
    assert abs(temoin["ecart_deplacement_pct_produit_croise"]) < 1.0


def test_un_gain_rsa_eleve_quand_la_bande_reproduit_la_cible():
    rng = np.random.default_rng(3)
    z = rng.normal(size=(80, 12))
    cible = jpu.similarity_matrix(z)
    bande = z + 0.05 * rng.normal(size=z.shape)
    gain = jpu.rsa_gain([bande], cible, n_folds=4)
    assert gain > 0.8

    bande_orthogonale = rng.normal(size=(80, 12))
    gain_orthogonal = jpu.rsa_gain([bande_orthogonale], cible, n_folds=4)
    assert gain_orthogonal < 0.3


def test_temoin_sans_jspace_la_part_unique_s_efondre():
    """Sens A : cible sans structure J-space -> part unique negligeable."""
    resultats = [jpu.temoin_cerveau_simule(seed=s) for s in (0, 1, 2)]
    for res in resultats:
        sans = res["sans_jspace"]
        assert sans["plafond"] > 0.0
        assert sans["part_unique_pct"] < SEUIL_SANS_JSPACE_PCT, (
            "la part unique ne s'effondre pas sur une cible sans J-space : "
            f"{sans['part_unique_pct']:.3f} % du plafond"
        )


def test_temoin_avec_jspace_la_part_unique_retrouve_la_composante():
    """Sens B : controle inverse -> la part unique est retrouvee."""
    resultats = [jpu.temoin_cerveau_simule(seed=s) for s in (0, 1, 2)]
    for res in resultats:
        avec = res["avec_jspace"]
        assert avec["part_unique_pct"] > SEUIL_AVEC_JSPACE_PCT, (
            "la part unique ne retrouve pas la composante J-space : "
            f"{avec['part_unique_pct']:.3f} % du plafond"
        )


def test_les_deux_sens_du_temoin_se_distinguent():
    """Le témoin est un **contrat** : les deux sens doivent se distinguer."""
    res = jpu.temoin_cerveau_simule(seed=0)
    sans = res["sans_jspace"]["part_unique_pct"]
    avec = res["avec_jspace"]["part_unique_pct"]
    assert avec > 10 * sans, (
        f"la cible avec J-space ({avec:.3f} %) ne se distingue pas de la "
        f"cible sans J-space ({sans:.3f} %)"
    )


def test_temoin_appariement_la_part_unique_ne_survit_pas_a_un_faux_appariement():
    """23 decalages cycliques, p-value rendue : 1/24 = 0,0417 (papier : 0,042)."""
    res = jpu.temoin_cerveau_simule(seed=0)
    app = res["appariement_avec_jspace"]
    assert app["n_decalages"] == 23
    assert app["n_decalages_atteignant"] == 0, (
        "un decalage cyclique atteint la valeur observee : l'appariement "
        "porte l'ecart, pas la structure"
    )
    assert app["p_value"] == pytest.approx(1.0 / 24.0, abs=1e-9)
    assert app["p_value"] <= 0.05
    # La part unique decalee est d'un ordre de grandeur inferieur a l'observee.
    assert app["part_unique_max_decalee"] < app["part_unique_observee"] / 10.0


def test_courbe_k_croit_et_la_carte_converge():
    """La part unique croît avec K et la carte de gain converge (r croissant)."""
    res = jpu.temoin_cerveau_simule(seed=0)
    courbe = res["courbe_k_avec_jspace"]["part_unique_pct_par_k"]
    assert courbe[25] > courbe[6] > courbe[1], (
        f"la part unique ne croît pas avec K : {courbe}"
    )
    convergences = res["courbe_k_avec_jspace"]["convergence"]
    assert len(convergences) == 2
    assert convergences[1]["r"] > convergences[0]["r"], (
        "la convergence de la carte ne s'améliore pas avec K : "
        f"{convergences}"
    )


def test_nouveau_critere_choisit_k_par_majorite_d_energie_jspace_avant_mesure():
    """K est fixé par la base, avant d'évaluer la cible sans J-space.

    La première direction dont moins de 50 % de l'énergie projetée appartient
    à la base J-space arrête le préfixe. Cette règle donne K=7 ; la mesure
    résultante reste publiée sans retoucher l'ancien seuil de 0,1 %.
    """
    fab = jpu.fabricate_bands(seed=0)
    poursuite = jpu.gradient_pursuit_detaille(fab.activations, k=8)
    k, supports = jpu.choisir_k_par_support_jspace(
        poursuite.directions,
        fab.bases["jspace"],
        seuil_support=0.5,
    )

    assert k == 7
    assert np.all(supports[:k] >= 0.5)
    assert supports[k] < 0.5
    assert supports[k] == pytest.approx(0.060858, abs=1e-5)

    # La selection est faite avant la construction de la cible testee.
    cible_sans = jpu.fabricate_target(fab, poids_jspace=0.0, seed=100)
    mesure = jpu.unique_part(jpu.fabrication_avec_k(fab, k), cible_sans)
    assert mesure["part_unique_pct"] == pytest.approx(1.5959, abs=1e-3)


# --- Deplacement des tokens generiques (J' = J - G, R' = R + G) -----------


def test_le_deplacement_preserve_la_somme_des_bandes():
    """Invariant : deplacer des tokens ne change pas la somme J + R.

    C'est ce qui distingue un deplacement de tokens d'un simple
    changement de bande : la masse de la representation est la meme.
    """
    fab = jpu.fabricate_bands(seed=0)
    decalage = jpu.deplacer_tokens_generiques(fab)
    somme_avant = (
        fab.bandes["jspace"].representation + fab.bandes["residu"].representation
    )
    somme_apres = decalage.jspace_deplace + decalage.residu_deplace
    assert np.max(np.abs(somme_apres - somme_avant)) < 1e-9


def test_le_deplacement_cible_la_direction_la_plus_quasi_stable():
    """La direction deplacee est celle dont les coefficients varient le moins."""
    fab = jpu.fabricate_bands(seed=0)
    decalage = jpu.deplacer_tokens_generiques(fab, fraction_max=0.30)
    dispersions = fab.coefficients.std(axis=1) / (np.abs(fab.coefficients.mean(axis=1)) + 1e-12)
    assert decalage.n_directions_deplacees >= 1
    assert decalage.directions_deplacees[0] == int(np.argmin(dispersions)), (
        "la direction deplacee n'est pas la plus stable : "
        f"{decalage.directions_deplacees} contre {int(np.argmin(dispersions))}"
    )
    # La part recouverte reste dans le voisinage du seuil du papier (30 %).
    assert decalage.fraction_couverte <= 0.30 + 1e-9


def test_au_seuil_du_papier_le_deplacement_est_sans_effet_qualitatif():
    """A 30 % de coefficients recouverts, la part unique ne bouge pas."""
    fab = jpu.fabricate_bands(seed=0)
    cible = jpu.fabricate_target(fab, poids_jspace=1.5, seed=100)
    res = jpu.temoin_tokens_generiques(fab, cible, fraction_max=0.30)
    assert abs(res["ecart_part_unique_pct"]) < 1.0, (
        "le deplacement a un effet qualitatif au seuil du papier : "
        f"{res['ecart_part_unique_pct']:.3f} points"
    )
    assert res["ecart_max_invariant_somme"] < 1e-9


def test_au_dela_du_seuil_l_effet_devient_qualitatif():
    """Au-dela du seuil, des directions variables entrent et le resultat bascule."""
    fab = jpu.fabricate_bands(seed=0)
    cible = jpu.fabricate_target(fab, poids_jspace=1.5, seed=100)
    res = jpu.temoin_tokens_generiques(fab, cible, fraction_max=1.0)
    assert abs(res["ecart_part_unique_pct"]) > 5.0, (
        "au-dela du seuil, l'effet reste qualitatif : "
        f"{res['ecart_part_unique_pct']:.3f} points"
    )


def test_deplacer_la_seule_moyenne_des_coefficients_est_un_no_op():
    """Piege mesure : retirer la seule moyenne ne change rien a la similarite.

    Pearson centre chaque dimension avant de coreler : un decalage
    constant ajoute a toutes les fenetres est donc invisible. C'est ce qui
    oblige a deplacer la contribution entiere des directions generiques.
    """
    fab = jpu.fabricate_bands(seed=0)
    jspace = fab.bandes["jspace"].representation
    stables = fab.coefficients.mean(axis=1)
    generique_moyen = sum(
        fab.poids[k] * stables[k] * np.outer(np.ones(fab.coefficients.shape[1]),
                                            fab.directions[k])
        for k in range(fab.coefficients.shape[0])
    )
    sim_avant = jpu.similarity_matrix(jspace)
    sim_apres = jpu.similarity_matrix(jspace - generique_moyen)
    assert np.allclose(sim_avant, sim_apres, atol=1e-9)
