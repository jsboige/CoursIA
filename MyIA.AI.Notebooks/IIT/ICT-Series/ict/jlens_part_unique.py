"""Part unique du J-space face au flux residuel (grain #36552).

Ce module implemente le protocole de lecture **correlative** decrit dans
Orhan et al., « Assessing consciousness during text processing: Neural
correlates of the J-space in large language models » (arXiv:2612.38943,
23/12/2026), dans la seule partie qui ne demande **aucune carte GPU** : le
banc de la part unique et son **temoin « cerveau simule »**.

**Ce que ce module ne fait pas : il ne calcule aucun jacobien.** Le J-space
du papier est l'espace ** defini par la lentille jacobienne** — « l'ensemble
des representations reportables que cet outil isole » (Gurnee et al., 2026,
cites par Orhan et al., p. 2). Ici, les directions « J » sont produites par
*gradient pursuit* sur une structure **fabriquee** : ce module est un
**simulateur du protocole** (les trois bandes, le gain, les temoins), pas une
lecture d'un modele reel.

L'**instrument reel est deja dans ce depot** : `ict/jlens_scales.py`
(registre des sept dorsales et de leurs ajustements),
`scripts/extract_jlens_fidelity.py` et `scripts/extract_jlens_traces.py`
(llecture de la lentille jacobienne), et les calibrations
`traces/calib_jlens_*.npz` commitees pour 1,7B / 2B / 8B / 9B / 27B. La
tranche « lectures reelles » de #36552 doit **consommer ces organes**, pas
reimplementer la lentille. Une seule porte reste ouverte, et elle est notee
dans le depot : l'API `jlens` n'expose pas la decomposition spectrale du
jacobien (`scripts/extract_jlens_traces.py`, point 3 ouvert) — c'est la que
se joue l'acces aux directions.

Trois bandes entrent dans le modele, chacune avec **un seul parametre libre**
(l'echelle de sa similarite predite) :

- les **controles** (traits d'activite connus) ;
- le **J-space** (combinaison non negative de `K` directions de lecture) ;
- le **residu** (activations moins la composante J-space).

Le **gain** d'un ensemble de bandes est le R2 d'une regression **en
validation croisee** (plis contigus de fenetres) de la similarite de la
cible sur les similarites predites par ces bandes. Il est exprime en **% du
plafond de bruit**, plafond mesure par la **fiabilite d'une replicate
complete** du dispositif cible : les deux replicates du banc sont des
mesures de longueur complete, chacune avec son propre bruit independant,
donc leur correlation `r` est deja la part de la variance de la cible
qu'un modele sans bruit peut expliquer.

**Ce plafond n'est pas une extrapolation, c'est l'attenuation du papier.**
Le papier (p. 19) estime son plafond par la correlation `r_AB` entre les
matrices de similarite de **deux participants** et en deduit que « the
correlation that any model can reach with one participant's matrix is
bounded by sqrt(r_AB) » : son plafond est `sqrt(r_AB)`, en unites de
**correlation**, parce que son score est lui-meme une correlation (p. 19 :
« scored by the Pearson correlation between predicted and measured
similarities over the held-out pairs »). Le banc mesure un **R2** : le
meme plafond, exprime dans la meme unite que le score, vaut
`(sqrt(r_AB))^2 = r_AB`. D'ou `plafond = r`. Ce n'est donc ni une
formule de Spearman-Brown ni une convention a nous : c'est la formule du
papier, **carree** parce que notre score est un R2. La correction de
Spearman-Brown (`2r/(1+r)`) n'intervient dans aucune des deux sources : elle
extrapole la fiabilite de deux **moities** a la mesure complete, ce qui
n'a de sens ni pour deux participants (mesures distinctes) ni pour deux
replicates de longueur complete.

Comme les deux unites different (correlation d'un cote, R2 de l'autre), les
pourcentages du banc ne sont **pas** directement comparables a ceux du
papier : meme mesure, 48,998 % dans l'unite du papier contre 31,626 % dans
la notre (`rsa_gain_correlation`, `unique_part`).

**Les deux ecritures de la part unique, et pourquoi.** Le papier donne ses
chiffres par une definition operationnelle qu'il faut lire avec attention :
les controles expliquent 9,3 % du plafond, le J-space ajoute **+2,9 %** par
dessus cette part partagee, et « le residu seul predit 98 % du gain du
J-space ». La lecture qui reconcile ces trois chiffres est :

    part_unique = gain(controles + J-space + residu) - gain(controles + residu)

c'est-a-dire **ce que le J-space ajoute par-dessus le residu** — son
residu etant le concurrent declare. L'autre ecriture, litteralement citee
dans l'issue #36552, est

    ecart_j_residu = gain(controles + J-space) - gain(controles + residu)

elle coincide avec la precedente dans le regime du papier (98 % du gain du
J-space deja predit par le residu) ; elle en differe des que le J-space
apporte quelque chose que le residu ne predit pas. **Les deux sont
calculees et publiees** : la premiere porte le temoin, la seconde est
l'ecart brut entre les deux bandes.

Le **temoin cerveau simule** est le point de vigilance du papier : sur un
cerveau simule (cible fabriquee a partir des structures controles et
residuelles, **sans** structure J-space), la part unique doit s'effondrer ;
sur la meme fabrication **avec** une composante J-space, elle doit la
retrouver. Un banc qui ne sait pas faire le second ne peut rien dire du
premier : les deux sens sont donc joues ensemble, sur donnees synthetiques
dont le sol est connu par construction.

**Ce que ce module ne fait pas.** Il ne lit aucun modele : les lectures
reelles (1,7B / 4B / 8B) demandent des activations neuves sur carte device
(reserve de `myia-po-2023:CoursIA-2` du 01/01 : les traces commitees ne
gardent que des metriques precalculees). Ce module est le **banc** : il
recevra plus tard des activations reelles sans changer la definition de la
part unique.

**Portee des mesures.** Les gains sont des R2 de validation croisee ; le
plafond est le meme type de grandeur, calcule sur le dispositif cible
lui-meme (une replicate predit l'autre). Les pourcentages sont donc
comparables entre eux et **internement** : ils ne pretendent rien imiter
des valeurs du papier, qui relevent d'un dispositif IRM que nous n'avons pas.

**Le regime de notre banc n'est pas celui du papier, et le module le dit.**
Le papier publie un regime ou le flux residuel explique l'essentiel du
gain du J-space (98 %). Notre fabrication met le residu et le J-space
**presque orthogonaux** : la part du gain propre du J-space que le residu
obtient de son cote y est de l'ordre de **1 %**, pas de 98 %. Les
pourcentages de part unique de ce banc mesurent donc une **sensibilité de
la mesure**, pas un partage : ils disent ce que la mesure sait distinguer,
pas ce que le cerveau fait.
"""

from __future__ import annotations

from dataclasses import dataclass, field

import numpy as np

__all__ = [
    "BandeFabriquee",
    "CibleFabriquee",
    "DecompositionGradientPursuit",
    "DecalageTokensGeneriques",
    "Fabrication",
    "similarity_matrix",
    "similarity_produit_croise",
    "gradient_pursuit",
    "gradient_pursuit_detaille",
    "choisir_k_par_support_jspace",
    "rsa_gain",
    "rsa_gain_correlation",
    "noise_ceiling",
    "fabricate_bands",
    "fabricate_target",
    "unique_part",
    "fabrication_avec_k",
    "courbe_k",
    "temoin_appariement",
    "temoin_cerveau_simule",
    "deplacer_tokens_generiques",
    "temoin_tokens_generiques",
    "temoin_sensibilite_similarite",
]


def _as_2d(x: np.ndarray) -> np.ndarray:
    """Rend `x` en matrice 2D (une seule ligne -> une seule colonne)."""
    x = np.asarray(x, dtype=float)
    if x.ndim == 1:
        return x.reshape(-1, 1)
    return x


def similarity_matrix(z: np.ndarray) -> np.ndarray:
    """Similarite entre les lignes de `z` (fenetres x dim), centree par
    dimension.

    La diagonale vaut 1 ; la matrice est symmetrique. Une dimension nulle
    (fenetre constante) donne une correlation nulle plutot qu'un NaN.

    **Ce que fait le centrage.** Chaque dimension est centree sur sa
    moyenne **prise sur les fenetres** (`z.mean(axis=0)`) avant le
    produit scalaire : la similarite compare deux fenetres sur la
    **variation** de chaque dimension d'une fenetre a l'autre, et la
    composante **constante** de chaque dimension (son niveau moyen)
    est retiree. C'est donc une correlation de lignes **sur donnees
    centrees par colonne**, et non la correlation de Pearson de deux
    lignes de `z` : Pearson centrerait chaque ligne sur sa propre
    moyenne (c'est-a-dire sur ses dimensions), la ou ici le centrage
    porte sur les dimensions, moyenne prise sur les fenetres. Les deux
    ne coincident pas, et la difference est **nommee** ici parce que
    elle decide : c'est cette retiree de la composante constante qui
    rend le deplacement de la seule moyenne des coefficients un
    **no-op** pour la similarite (voir `deplacer_tokens_generiques`).

    **Ce que fait le papier.** Sa similarite de bande est le **produit
    croise** de deux motifs centres (p. 13 : the inner product of its two
    bins ; p. 19 : Continuous features took the mean of their samples in
    each bin minus their mean over all bins) : meme centrage par
    dimension sur les bins, mais **sans** normalisation par ligne. Le banc
    utilise le **cosinus** de ces memes lignes : meme centrage,
    normalisation differente. `similarity_produit_croise` donne la
    variante du papier, et l'ecart mesure entre les deux est **publie**
    (temoine `temoin_sensibilite_similarite`).
    """
    z = _as_2d(z)
    centred = z - z.mean(axis=0, keepdims=True)
    norms = np.sqrt((centred ** 2).sum(axis=1))
    norms[norms == 0.0] = np.inf
    unit = centred / norms[:, None]
    sim = unit @ unit.T
    np.fill_diagonal(sim, 1.0)
    return np.clip(sim, -1.0, 1.0)


def similarity_produit_croise(z: np.ndarray) -> np.ndarray:
    """Variante du papier : produit croise des lignes centrees par
    dimension, **sans** normalisation par ligne (p. 13 et p. 19).

    Sert de temoin de sensibilite : les conclusions du banc doivent
    tenir sous les deux similarites.
    """
    z = _as_2d(z)
    centred = z - z.mean(axis=0, keepdims=True)
    return centred @ centred.T


@dataclass
class DecompositionGradientPursuit:
    """Decomposition complete : composante, residu, directions et coefficients.

    Les `coefficients` portent la valeur de chaque direction **par fenetre**
    (matrice `directions x fenetres`) : c'est la grandeur que le papier
    manipule quand il deplace les tokens generiques (la partie quasi stable
    de ces coefficients est deplacee vers le residu). Les `poids` sont les
    scalaires de non-negativite associes a chaque direction.
    """

    composante: np.ndarray
    residu: np.ndarray
    directions: np.ndarray
    coefficients: np.ndarray
    poids: np.ndarray


def gradient_pursuit_detaille(x: np.ndarray, k: int) -> DecompositionGradientPursuit:
    """Gradient pursuit detaille : directions et coefficients par fenetre.

    Meme algorithme que `gradient_pursuit`, mais la decomposition expose
    aussi les **directions** retenues et le **coefficient de chaque direction
    par fenetre** — c'est ce qui permet de mesurer la partie quasi stable
    des coefficients (les « tokens generiques » du papier).
    """
    x = _as_2d(x)
    if k <= 0:
        return DecompositionGradientPursuit(
            composante=np.zeros_like(x),
            residu=x.copy(),
            directions=np.zeros((0, x.shape[1])),
            coefficients=np.zeros((0, x.shape[0])),
            poids=np.zeros(0),
        )
    k = min(k, min(x.shape))
    composante = np.zeros_like(x)
    residu = x.copy()
    directions: list[np.ndarray] = []
    poids: list[float] = []
    for _ in range(k):
        # Direction candidate : axe principal du residu courant.
        _, singular, vt = np.linalg.svd(residu, full_matrices=False)
        if singular.size == 0 or singular[0] <= 0.0:
            break
        direction = vt[0]
        norm = np.linalg.norm(direction)
        if norm == 0.0:
            break
        direction = direction / norm
        # Convention de signe **canonique** : le signe d'un vecteur propre de
        # la SVD n'est fixe que par convention de la bibliotheque, et deux
        # versions de numpy ne choisissent pas la meme. On impose donc que
        # la coordonnee de plus grande amplitude soit positive : la
        # decomposition devient reproductible d'un environnement a l'autre.
        pivot = int(np.argmax(np.abs(direction)))
        if direction[pivot] < 0.0:
            direction = -direction
        # Correlation entre l'activation le long de la direction et le residu.
        activ = x @ direction
        proj_residu = residu @ direction
        if activ.std() == 0.0 or proj_residu.std() == 0.0:
            break
        coeff = float(np.corrcoef(activ, proj_residu)[0, 1])
        if coeff <= 0.0:
            # Contrainte de non-negativite : une direction anticorrellee au
            # residu n'est pas retenue (coefficient ramene a zero).
            coeff = 0.0
        composante += coeff * np.outer(activ, direction)
        residu = x - composante
        directions.append(direction)
        poids.append(coeff)
    if directions:
        dirs = np.stack(directions)
        coeffs = (x @ dirs.T).T      # (n_directions, n_fenetres)
    else:
        dirs = np.zeros((0, x.shape[1]))
        coeffs = np.zeros((0, x.shape[0]))
    return DecompositionGradientPursuit(
        composante=composante,
        residu=residu,
        directions=dirs,
        coefficients=coeffs,
        poids=np.asarray(poids, dtype=float),
    )


def choisir_k_par_support_jspace(
    directions: np.ndarray,
    base_jspace: np.ndarray,
    seuil_support: float = 0.5,
) -> tuple[int, np.ndarray]:
    """Choisit `K` comme le prefixe majoritairement porte par le J-space.

    La regle, fixee sans regarder la cible mesuree, arrete la poursuite a la
    premiere direction dont moins de `seuil_support` (50 % par defaut) de
    l'energie appartient au sous-espace J-space connu. Le support est le
    rapport energie projetee / energie totale de chaque direction. K est un
    prefixe : aucune direction apres la premiere direction non supportee n'est
    retenue, ce qui garde la decomposition imbriquee en K.

    Retourne `(K, supports)`, ou `supports[i]` est la fraction d'energie de la
    direction `i` dans la base. Cette regle ne valide pas a elle seule le
    critere d'effondrement de la part unique ; elle fixe seulement la selection
    de K avant d'evaluer ce critere.
    """
    directions = np.asarray(directions, dtype=float)
    base_jspace = np.asarray(base_jspace, dtype=float)
    if directions.ndim == 1:
        directions = directions.reshape(1, -1)
    if base_jspace.ndim == 1:
        base_jspace = base_jspace.reshape(1, -1)
    if directions.ndim != 2 or base_jspace.ndim != 2:
        raise ValueError("directions et base_jspace doivent etre des matrices 2D")
    if directions.shape[1] != base_jspace.shape[1]:
        raise ValueError("directions et base_jspace doivent avoir la meme dimension")
    if not 0.0 <= seuil_support <= 1.0:
        raise ValueError("seuil_support doit etre compris entre 0 et 1")
    if directions.shape[0] == 0 or base_jspace.shape[0] == 0:
        return 0, np.zeros(directions.shape[0], dtype=float)

    # La base peut contenir des vecteurs non orthogonaux : QR en extrait le
    # sous-espace sans compter deux fois une direction colineaire.
    q, _ = np.linalg.qr(base_jspace.T, mode="reduced")
    rang = int(np.linalg.matrix_rank(base_jspace))
    q = q[:, :rang]
    normes_carrees = np.sum(directions ** 2, axis=1)
    energie_projetee = np.sum((directions @ q) ** 2, axis=1)
    supports = np.divide(
        energie_projetee,
        normes_carrees,
        out=np.zeros_like(energie_projetee),
        where=normes_carrees > 0.0,
    )
    non_supportee = np.flatnonzero(supports < seuil_support)
    k = int(non_supportee[0]) if non_supportee.size else int(directions.shape[0])
    return k, supports


def gradient_pursuit(x: np.ndarray, k: int) -> tuple[np.ndarray, np.ndarray]:
    """Decompose `x` (fenetres x dim) en composante J-space et residu.

    Le gradient pursuit ajoute les directions **une a une**, chacune
    maximisee par correlation avec le residu restant, coefficients
    reajustes sous contrainte de **non-negativite** (protocole du papier).

    Parametres
    ----------
    x : ndarray (n_fenetres, dim)
        Activations brutes.
    k : int
        Nombre de directions retenues (K = 25 dans le papier).

    Retourne
    -------
    (composante, residu) : deux ndarray (n_fenetres, dim).
        `composante` est la projection non negative sur les `k` directions ;
        `residu` vaut `x - composante`.
    """
    decomposition = gradient_pursuit_detaille(x, k)
    return decomposition.composante, decomposition.residu


def _plis_contigus(n: int, n_folds: int) -> list[np.ndarray]:
    """Decoupe les `n` fenetres en `n_folds` plis contigus."""
    n_folds = max(1, min(n_folds, n))
    bords = np.linspace(0, n, n_folds + 1).astype(int)
    return [np.arange(bords[i], bords[i + 1]) for i in range(n_folds)]


def rsa_gain(
    bandes: list[np.ndarray],
    cible: np.ndarray,
    n_folds: int = 4,
    similarite=None,
) -> float:
    """Gain en RSA : R2 en validation croisee de la cible sur les bandes.

    Chaque bande entre avec **un seul parametre libre** (son echelle) :
    la regression est donc `cible ~ 1 + somme(beta_b * similarite_bande_b)`.
    Les plis sont **contigus** en fenetres ; les paires de fenetres dont au
    moins un membre appartient au pli tenu a l'ecart sont **exclues de
    l'ajustement** et servent de test.

    Parametres
    ----------
    bandes : liste de ndarray (n_fenetres, dim)
        Representations des bandes entrees dans le modele.
    cible : ndarray (n_fenetres, n_fenetres)
        Matrice de similarite de la cible (cerveau simule ou, plus tard,
        donnees reelles).
    n_folds : int
        Nombre de plis contigus.

    Retourne
    -------
    float
        R2 moyen de validation croisee (peut etre negatif : une bande qui
        n'explique rien degrade l'ajustement sur les paires tenues a l'ecart).
    """
    sim = similarity_matrix if similarite is None else similarite
    bandes = [_as_2d(b) for b in bandes]
    if not bandes:
        return 0.0
    n = cible.shape[0]
    iu = np.triu_indices(n, k=1)
    x_bandes = np.stack([sim(b)[iu] for b in bandes], axis=1)
    y = np.asarray(cible, dtype=float)[iu]
    design = np.hstack([np.ones((x_bandes.shape[0], 1)), x_bandes])

    r2_folds = []
    for pli in _plis_contigus(n, n_folds):
        if pli.size == 0:
            continue
        tenue = np.isin(iu[0], pli) | np.isin(iu[1], pli)
        if tenue.all() or (~tenue).sum() < design.shape[1] + 1:
            continue
        beta, *_ = np.linalg.lstsq(design[~tenue], y[~tenue], rcond=None)
        pred = design[tenue] @ beta
        vrai = y[tenue]
        ss_res = float(((vrai - pred) ** 2).sum())
        ss_tot = float(((vrai - vrai.mean()) ** 2).sum())
        if ss_tot <= 0.0:
            continue
        r2_folds.append(1.0 - ss_res / ss_tot)
    if not r2_folds:
        return 0.0
    return float(np.mean(r2_folds))


def rsa_gain_correlation(
    bandes: list[np.ndarray],
    cible: np.ndarray,
    n_folds: int = 4,
    similarite=None,
) -> float:
    """Gain en **correlation** (l'unite du papier), companion de `rsa_gain`.

    Le papier (p. 19) note ses modeles « scored by the Pearson
    correlation between predicted and measured similarities over the
    held-out pairs ». Cette fonction rend la meme grandeur dans cette
    unite-la : la correlation de Pearson entre les similarites **predites**
    et les similarites **mesurees**, sur les paires tenues a l'ecart.

    Le banc mesure ailleurs un **R2** (`rsa_gain`). Les deux grandeurs ne
    sont pas interchangeables : un meme ecart se lit 48,998 % dans l'unite
    du papier (correlation / sqrt(r)) et 31,626 % dans la notre (R2 / r).
    C'est pourquoi les deux sont calculees et publiees.
    """
    sim = similarity_matrix if similarite is None else similarite
    bandes = [_as_2d(b) for b in bandes]
    if not bandes:
        return 0.0
    n = cible.shape[0]
    iu = np.triu_indices(n, k=1)
    x_bandes = np.stack([sim(b)[iu] for b in bandes], axis=1)
    y = np.asarray(cible, dtype=float)[iu]
    design = np.hstack([np.ones((x_bandes.shape[0], 1)), x_bandes])

    rs = []
    for pli in _plis_contigus(n, n_folds):
        if pli.size == 0:
            continue
        tenue = np.isin(iu[0], pli) | np.isin(iu[1], pli)
        if tenue.all() or (~tenue).sum() < design.shape[1] + 1:
            continue
        beta, *_ = np.linalg.lstsq(design[~tenue], y[~tenue], rcond=None)
        pred = design[tenue] @ beta
        vrai = y[tenue]
        if pred.std() == 0.0 or vrai.std() == 0.0:
            continue
        rs.append(float(np.corrcoef(pred, vrai)[0, 1]))
    if not rs:
        return 0.0
    return float(np.mean(rs))


def noise_ceiling(replicate_a: np.ndarray, replicate_b: np.ndarray) -> float:
    """Plafond de bruit : la part de la variance de la cible qu'un modele
    sans bruit peut expliquer.

    Les deux replicates sont des mesures **completes** (une fenetre par
    echantillon), chacune avec son propre bruit independant : leur
    correlation `r` est donc **deja** la fiabilite de la mesure complete,
    et le plafond est :

        plafond = r

    **Ce n'est pas une formule de Spearman-Brown, et ce n'est pas une
    convention a nous : c'est celle du papier, carree.** Le papier (p. 19)
    estime son plafond par la correlation `r_AB` entre les matrices de
    similarite de deux participants et en deduit que « the correlation that
    any model can reach with one participant's matrix is bounded by
    sqrt(r_AB) » ; son plafond est donc `sqrt(r_AB)`, en unites de
    **correlation**, parce que son score est lui-meme une correlation. Le
    banc mesure un **R2** : le meme plafond, exprime dans la meme unite que
    le score, vaut `(sqrt(r_AB))^2 = r_AB`.

    La correction de Spearman-Brown (`2 * r / (1 + r)`) n'apparait dans
    aucune des deux sources : elle extrapole la fiabilite de deux
    **moities** a la mesure complete, ce qui n'a de sens ni pour deux
    participants (deux mesures distinctes) ni pour deux replicates de
    longueur complete.

    Une cible parfaitement reproductible donne 1,0 ; deux replicates
    independantes donnent 0,0.
    """
    a = np.asarray(replicate_a, dtype=float)
    b = np.asarray(replicate_b, dtype=float)
    if a.shape != b.shape:
        raise ValueError("les deux replicates doivent avoir la meme forme")
    iu = np.triu_indices(a.shape[0], k=1)
    va, vb = a[iu], b[iu]
    if va.std() == 0.0 or vb.std() == 0.0:
        return 0.0
    r = float(np.corrcoef(va, vb)[0, 1])
    if r <= -1.0:
        return 0.0
    return float(r)


@dataclass
class BandeFabriquee:
    """Une bande de la fabrication synthetique (controles, J-space, residu)."""

    nom: str
    activite: np.ndarray
    representation: np.ndarray

    def similarite(self) -> np.ndarray:
        return similarity_matrix(self.representation)


@dataclass
class CibleFabriquee:
    """Cible simulee : activite, et ses deux replicates de mesure."""

    activite: np.ndarray
    replicate_a: np.ndarray
    replicate_b: np.ndarray

    def similarite(self) -> np.ndarray:
        return similarity_matrix(self.activite)


@dataclass
class Fabrication:
    """Bandes, structures latentes, bases et activations d'une fabrication.

    Les `latents` portent les **structures** que la cible peut fabriquer
    (`controles`, `jspace`, `bulk`) ; la cible n'est jamais une combinaison
    lineaire exacte des bandes, mais une **mesure bruitee** de ces
    structures : sans cela, la bande « residu » predirait la cible
    parfaitement et le temoin perdrait son sens.

    Les `activations` sont conservees pour pouvoir **rejouer la
    decomposition** avec un autre nombre de directions (courbe en K).
    """

    bandes: dict[str, BandeFabriquee] = field(default_factory=dict)
    latents: dict[str, np.ndarray] = field(default_factory=dict)
    bases: dict[str, np.ndarray] = field(default_factory=dict)
    activations: np.ndarray | None = None
    directions: np.ndarray | None = None
    poids: np.ndarray | None = None
    coefficients: np.ndarray | None = None


def fabricate_bands(
    n_fenetres: int = 120,
    dim: int = 64,
    n_controles: int = 3,
    k: int = 8,
    rank_bulk: int = 12,
    variance_controles: float = 1.0,
    variance_jspace: float = 3.0,
    variance_bulk: float = 1.0,
    bruit: float = 0.5,
    n_generiques: int = 2,
    variance_generiques: float = 0.05,
    constante_generique: float = 1.5,
    seed: int = 0,
) -> Fabrication:
    """Fabrique des bandes **de subspaces disjoints** : controles, J-space, residu.

    La fabrication est **deliberement** construite pour que le temoin ait un
    sol connu :

    - les controles, le J-space et la structure « bulk » vivent dans des
      sous-espaces **orthogonaux** ;
    - le J-space porte la variance la plus forte : le gradient pursuit
      trouve donc **ses** directions, et le residu garde les controles et
      le bulk ;
    - le bruit est isotropic et independant.

    Les `n_generiques` premieres directions du J-space portent une
    structure **quasi stable** : leur coefficient varie peu d'une fenetre a
    l'autre (variance `variance_generiques` autour de `constante_generique`).
    C'est l'homologue des « tokens generiques » du papier — sans elle, la
    partie quasi stable des coefficients serait nulle et le deplacement
    `J' = J - G, R' = R + G` ne deplacerait rien : le temoin serait vide.

    Le residu est ici `x - composante J-space` : il porte donc les
    controles et le bulk. **Ce n'est pas le regime du papier** : le
    papier observe que le residu predit l'essentiel du gain du J-space,
    la ou le banc mesure l'inverse (le residu n'explique qu'une part
    marginale du gain du J-space -- 0,9 % au seuil de la mesure
    publiee). Le banc **ne reproduit donc pas** ce regime, et le carnet
    le dit ; c'est une limite de la fabrication synthetique, pas un
    resultat du papier.
    """
    rng = np.random.default_rng(seed)
    q, _ = np.linalg.qr(rng.normal(size=(dim, dim)))
    n_axe = n_controles + k + rank_bulk
    if n_axe > dim:
        raise ValueError("dimension insuffisante pour les sous-espaces demandes")
    if n_generiques > k:
        raise ValueError("plus de directions generiques que de directions J-space")
    axes_controles = q[:n_controles]
    axes_jspace = q[n_controles:n_controles + k]
    axes_bulk = q[n_controles + k:n_axe]

    poids_controles = rng.normal(size=(n_controles, n_fenetres))
    poids_jspace = rng.normal(size=(k, n_fenetres))
    if n_generiques > 0:
        poids_generiques = constante_generique + (variance_generiques ** 0.5) * rng.normal(
            size=(n_generiques, n_fenetres)
        )
        poids_jspace[:n_generiques] = poids_generiques
    poids_bulk = rng.normal(size=(rank_bulk, n_fenetres))

    activite_controles = (variance_controles ** 0.5) * (poids_controles.T @ axes_controles)
    activite_jspace = (variance_jspace ** 0.5) * (poids_jspace.T @ axes_jspace)
    activite_bulk = (variance_bulk ** 0.5) * (poids_bulk.T @ axes_bulk)
    bruit_matrice = bruit * rng.normal(size=(n_fenetres, dim))
    x = activite_controles + activite_jspace + activite_bulk + bruit_matrice

    composante, residu = gradient_pursuit(x, k)
    decomposition = gradient_pursuit_detaille(x, k)

    bandes = {
        "controles": BandeFabriquee("controles", activite_controles, activite_controles),
        "jspace": BandeFabriquee("jspace", composante, composante),
        "residu": BandeFabriquee("residu", residu, residu),
    }
    latents = {
        "controles": activite_controles,
        "jspace": activite_jspace,
        "bulk": activite_bulk,
    }
    bases = {
        "controles": axes_controles,
        "jspace": axes_jspace,
        "bulk": axes_bulk,
    }
    return Fabrication(
        bandes=bandes,
        latents=latents,
        bases=bases,
        activations=x,
        directions=decomposition.directions,
        poids=decomposition.poids,
        coefficients=decomposition.coefficients,
    )


def fabricate_target(
    fabrication: Fabrication,
    poids_controles: float = 1.0,
    poids_bulk: float = 1.0,
    poids_jspace: float = 0.0,
    dim_cible: int = 16,
    bruit: float = 0.6,
    seed: int = 1,
) -> CibleFabriquee:
    """Fabrique la cible simulee (le « cerveau » de la cible simulee).

    La cible est une **mesure bruitee** des structures latentes : elle est
    projetee dans un espace de dimension `dim_cible` (bien plus petit que
    celui des activations) et bruitee. Une cible qui serait une combinaison
    lineaire exacte des bandes serait predite parfaitement par le residu —
    le temoin y perdrait toute sensibility.

    Le parametre `poids_jspace` est **le** levier du temoin :

    - `poids_jspace = 0` -> cible sans structure J-space : la part unique
      doit s'effondrer ;
    - `poids_jspace > 0` -> controle inverse : la part unique doit
      retrouver la composante J-space.

    Les deux replicates independantes (bruits distincts, **projection
    partagee** : le dispositif de mesure est stable d'une replicate a
    l'autre, comme dans le papier ou le plafond vient des sessions et
    pas des appareils) servent au calcul du plafond de bruit.
    """
    rng = np.random.default_rng(seed)
    latents = fabrication.latents
    melange = (
        poids_controles * latents["controles"]
        + poids_bulk * latents["bulk"]
        + poids_jspace * latents["jspace"]
    )
    dim = melange.shape[1]

    def _replicate(graine: int) -> np.ndarray:
        r = np.random.default_rng(graine)
        return melange @ projection + bruit * r.normal(size=(melange.shape[0], dim_cible))

    # Le dispositif de mesure est **stable** d'une replicate a l'autre
    # (meme projection) : seule la variabilite de la mesure change, comme
    # dans le papier ou le plafond vient des sessions, pas des appareils.
    projection = rng.normal(size=(dim, dim_cible)) / np.sqrt(dim)

    activite = _replicate(seed + 1)
    replicate_a = _replicate(seed + 2)
    replicate_b = _replicate(seed + 3)
    return CibleFabriquee(activite=activite, replicate_a=replicate_a, replicate_b=replicate_b)


def unique_part(
    fabrication: Fabrication,
    cible: CibleFabriquee,
    n_folds: int = 4,
    jspace_override: np.ndarray | None = None,
    residu_override: np.ndarray | None = None,
    similarite=None,
) -> dict[str, float]:
    """Mesure la part unique du J-space face au flux residu.

    Grandeurs calculees :

    - `gain_controles`, `gain_controles_jspace`, `gain_controles_residu`,
      `gain_controles_jspace_residu` : R2 en validation croisee ;
    - `plafond` : fiabilite d'une replicate complete de la cible, c'est-a-dire
      la part de sa variance qu'un modele sans bruit peut expliquer ;
    - `part_unique` : `gain(controles + J + residu) - gain(controles + residu)`
      (ce que le J-space ajoute par-dessus le residu) ;
    - `part_unique_pct` : cette difference en **% du plafond** ;
    - `ecart_j_residu` : `gain(controles + J) - gain(controles + residu)`,
      l'ecart brut entre les deux bandes (ecriture litterale de l'issue
      #36552) ;
    - `gain_jspace_propre_pct` : ce que le J-space ajoute aux controles
      seuls, en % du plafond (le « 9,3 % » du papier) ;
    - `part_partagee_du_gain_pct` : la part du gain que le J-space ajoute
      aux controles que le **flux residu** obtient de son cote, en % :
      c'est le « le residu seul predit X % du gain du J-space » du
      papier. Ce ratio peut **depasser 100 %** : il n'a de sens que
      lorsque le J-space apporte reellement quelque chose.

    `jspace_override` remplace la representation de la bande J-space :
    c'est ainsi que le temoin d'appariement decale l'appariement sans
    toucher a la cible. `residu_override` fait de meme pour le flux
    residu : c'est ainsi que le deplacement des tokens generiques
    (J' = J - G, R' = R + G) se mesure sans reconstruire la fabrication.
    """
    sim = similarity_matrix if similarite is None else similarite
    bandes = fabrication.bandes
    ctrl = bandes["controles"].representation
    jspace = bandes["jspace"].representation if jspace_override is None else jspace_override
    residu = bandes["residu"].representation if residu_override is None else residu_override
    # La similarite de la cible est calculee par la **meme** fonction que
    # celle des bandes : le papier construit ses matrices de similarite de
    # la meme maniere pour les donnees et pour les fonctions.
    cible_sim = sim(cible.activite)

    gain_c = rsa_gain([ctrl], cible_sim, n_folds=n_folds, similarite=sim)
    gain_cj = rsa_gain([ctrl, jspace], cible_sim, n_folds=n_folds, similarite=sim)
    gain_cr = rsa_gain([ctrl, residu], cible_sim, n_folds=n_folds, similarite=sim)
    gain_cjr = rsa_gain(
        [ctrl, jspace, residu], cible_sim, n_folds=n_folds, similarite=sim
    )

    # Le plafond est la correlation de Pearson entre les matrices de
    # similarite des deux replicates (c'est `r_AB` du papier, p. 19) ; les
    # matrices sont construites par la meme fonction que les bandes.
    plafond = noise_ceiling(
        sim(cible.replicate_a),
        sim(cible.replicate_b),
    )
    part = gain_cjr - gain_cr
    ecart = gain_cj - gain_cr
    gain_j_propre = gain_cj - gain_c
    gain_r_propre = gain_cr - gain_c

    # Meme mesure, dans l'**unite du papier** : score de correlation,
    # plafond sqrt(r) (p. 19). Les deux lectures sont publiees parce
    # qu'elles ne sont pas interchangeables.
    corr_c = rsa_gain_correlation([ctrl], cible_sim, n_folds=n_folds, similarite=sim)
    corr_cj = rsa_gain_correlation(
        [ctrl, jspace], cible_sim, n_folds=n_folds, similarite=sim
    )
    corr_cr = rsa_gain_correlation(
        [ctrl, residu], cible_sim, n_folds=n_folds, similarite=sim
    )
    corr_cjr = rsa_gain_correlation(
        [ctrl, jspace, residu], cible_sim, n_folds=n_folds, similarite=sim
    )
    plafond_papier = float(np.sqrt(plafond)) if plafond > 0.0 else float("nan")
    part_corr = corr_cjr - corr_cr
    gain_j_corr = corr_cj - corr_c
    gain_r_corr = corr_cr - corr_c

    return {
        "gain_controles": gain_c,
        "gain_controles_jspace": gain_cj,
        "gain_controles_residu": gain_cr,
        "gain_controles_jspace_residu": gain_cjr,
        "plafond": plafond,
        "part_unique": part,
        "part_unique_pct": (100.0 * part / plafond) if plafond > 0.0 else float("nan"),
        "ecart_j_residu": ecart,
        "ecart_j_residu_pct": (100.0 * ecart / plafond) if plafond > 0.0 else float("nan"),
        "gain_jspace_propre_pct": (
            (100.0 * gain_j_propre / plafond) if plafond > 0.0 else float("nan")
        ),
        "part_partagee_du_gain_pct": (
            (100.0 * gain_r_propre / gain_j_propre) if gain_j_propre > 0.0 else float("nan")
        ),
        # --- unite du papier (correlation, plafond sqrt(r)) ---
        "plafond_papier": plafond_papier,
        "gain_controles_correlation": corr_c,
        "gain_controles_jspace_correlation": corr_cj,
        "gain_controles_residu_correlation": corr_cr,
        "gain_controles_jspace_residu_correlation": corr_cjr,
        "part_unique_correlation": part_corr,
        "part_unique_pct_papier": (
            (100.0 * part_corr / plafond_papier) if plafond_papier > 0.0 else float("nan")
        ),
        "gain_jspace_propre_pct_papier": (
            (100.0 * gain_j_corr / plafond_papier) if plafond_papier > 0.0 else float("nan")
        ),
        "part_partagee_du_gain_pct_papier": (
            (100.0 * gain_r_corr / gain_j_corr) if gain_j_corr > 0.0 else float("nan")
        ),
    }


def fabrication_avec_k(fabrication: Fabrication, k: int) -> Fabrication:
    """Rejoue la decomposition J-space avec `k` directions, sur les memes activations.

    Tout le reste (controles, latents, cible) est inchange : seule la
    decomposition varie, ce qui rend la **courbe en K** comparable.
    """
    if fabrication.activations is None:
        raise ValueError("la fabrication ne porte pas ses activations")
    decomposition = gradient_pursuit_detaille(fabrication.activations, k)
    composante, residu = decomposition.composante, decomposition.residu
    bandes = dict(fabrication.bandes)
    bandes["jspace"] = BandeFabriquee("jspace", composante, composante)
    bandes["residu"] = BandeFabriquee("residu", residu, residu)
    return Fabrication(
        bandes=bandes,
        latents=fabrication.latents,
        bases=fabrication.bases,
        activations=fabrication.activations,
        directions=decomposition.directions,
        poids=decomposition.poids,
        coefficients=decomposition.coefficients,
    )


def courbe_k(
    fabrication: Fabrication,
    cible: CibleFabriquee,
    ks: tuple[int, ...] = (1, 6, 25),
    n_folds: int = 4,
) -> dict[str, object]:
    """Courbe en K : part unique selon le nombre de directions retenues.

    Le papier mesure la convergence de la carte de gain quand K croit
    (r = 0,91 pour un vecteur, 0,99 a partir de six et au-dela) ; ici la
    meme grandeur est rendue sur le banc synthetique :

    - `part_unique_pct_par_k` : la part unique, en % du plafond, pour
      chaque K ;
    - `convergence` : la correlation (Pearson) entre les similarites des
      bandes J-space de deux K successifs — elle dit si la carte de gain
      se stabilise.
    """
    par_k: dict[int, float] = {}
    similarites: dict[int, np.ndarray] = {}
    for k in ks:
        fab_k = fabrication_avec_k(fabrication, k)
        mesures = unique_part(fab_k, cible, n_folds=n_folds)
        par_k[int(k)] = float(mesures["part_unique_pct"])
        similarites[int(k)] = fab_k.bandes["jspace"].similarite()

    ks_sorted = sorted(similarites)
    convergence: list[dict[str, float]] = []
    for k1, k2 in zip(ks_sorted, ks_sorted[1:]):
        a = similarites[k1][np.triu_indices(len(similarites[k1]), k=1)]
        b = similarites[k2][np.triu_indices(len(similarites[k2]), k=1)]
        r = float(np.corrcoef(a, b)[0, 1]) if a.std() > 0 and b.std() > 0 else float("nan")
        convergence.append({"k1": float(k1), "k2": float(k2), "r": r})
    return {"part_unique_pct_par_k": par_k, "convergence": convergence}


def temoin_appariement(
    fabrication: Fabrication,
    cible: CibleFabriquee,
    n_decalages: int = 23,
    n_folds: int = 4,
) -> dict[str, float]:
    """Temoin d'appariement : la part unique survit-elle a un faux appariement ?

    La bande J-space est decalee **cycliquement** de 1 a `n_decalages`
    fenetres : l'appariement avec la cible est rompu, et la part unique
    doit s'effondrer. La p-value rendue est

        p = (1 + nombre de decalages qui atteignent la valeur observee) / (n_decalages + 1)

    soit, pour 23 decalages et aucun decalage qui atteint la valeur
    observee, **p = 1/24 = 0,0417** — la valeur que le papier publie
    (0,042) pour son propre temoin d'appariement.
    """
    observe = float(unique_part(fabrication, cible, n_folds=n_folds)["part_unique"])
    jspace = fabrication.bandes["jspace"].representation
    decales: list[float] = []
    for decalage in range(1, n_decalages + 1):
        decale = np.roll(jspace, decalage, axis=0)
        part = float(unique_part(fabrication, cible, n_folds=n_folds,
                                 jspace_override=decale)["part_unique"])
        decales.append(part)
    n_atteignent = sum(1 for v in decales if v >= observe)
    p_value = (1.0 + n_atteignent) / (n_decalages + 1.0)
    return {
        "part_unique_observee": observe,
        "part_unique_max_decalee": float(max(decales)) if decales else float("nan"),
        "part_unique_moyenne_decalee": float(np.mean(decales)) if decales else float("nan"),
        "n_decalages": float(n_decalages),
        "n_decalages_atteignant": float(n_atteignent),
        "p_value": p_value,
    }


def temoin_cerveau_simule(
    n_fenetres: int = 120,
    dim: int = 64,
    n_controles: int = 3,
    k: int = 8,
    poids_jspace_inverse: float = 1.5,
    n_folds: int = 4,
    seed: int = 0,
) -> dict[str, dict[str, float]]:
    """Joue les **deux sens** du temoin « cerveau simule ».

    - sens A : cible fabriquee **sans** structure J-space -> la part unique
      doit s'effondrer ;
    - sens B (controle inverse) : meme fabrication, cible **avec** une
      composante J-space -> la part unique doit la retrouver.

    Les deux sens partagent la meme fabrication : seule la cible change.
    """
    fabrication = fabricate_bands(
        n_fenetres=n_fenetres, dim=dim, n_controles=n_controles, k=k, seed=seed
    )
    cible_sans = fabricate_target(fabrication, poids_jspace=0.0, seed=seed + 100)
    cible_avec = fabricate_target(
        fabrication, poids_jspace=poids_jspace_inverse, seed=seed + 100
    )
    return {
        "sans_jspace": unique_part(fabrication, cible_sans, n_folds=n_folds),
        "avec_jspace": unique_part(fabrication, cible_avec, n_folds=n_folds),
        "appariement_avec_jspace": temoin_appariement(
            fabrication, cible_avec, n_folds=n_folds
        ),
        "courbe_k_avec_jspace": courbe_k(fabrication, cible_avec, n_folds=n_folds),
    }


@dataclass
class DecalageTokensGeneriques:
    """Deplacement des tokens generiques : G, J' = J - G, R' = R + G.

    - `generique` : la quantite G deplacee (fenetres x dim) ;
    - `jspace_deplace` (J') et `residu_deplace` (R') : les deux bandes
      apres deplacement ;
    - `fraction_couverte` : la part de la masse de coefficients que le
      deplacement a recouverte ;
    - `n_directions_deplacees` : combien de directions ont ete deplacees.
    """

    generique: np.ndarray
    jspace_deplace: np.ndarray
    residu_deplace: np.ndarray
    fraction_couverte: float
    n_directions_deplacees: int
    directions_deplacees: list[int]
    dispersions: list[float] = field(default_factory=list)


def deplacer_tokens_generiques(
    fabrication: Fabrication,
    fraction_max: float = 0.30,
) -> DecalageTokensGeneriques:
    """Deplace vers le residu la part **quasi stable** des coefficients.

    Le papier deplace les « tokens generiques » — la part des coefficients
    qui reste quasi stable d'une fenetre a l'autre — vers le flux residu,
    jusqu'a recouvrir **30 %** des coefficients (J' = J - G, R' = R + G),
    et constate que le seuil est arbitraire et sans effet qualitatif.

    **Notre operationalisation.** Une direction `k` est dite generique
    quand ses coefficients par fenetre varient peu *relativement* a leur
    moyenne : `dispersion_k = ecart_type / |moyenne|`. Les directions sont
    classees par dispersion croissante, et l'on deplace tant que la **masse
    de coefficients** recouverte reste sous `fraction_max` (30 %).

    **Ce qui est deplace.** La **contribution entiere** de ces directions a
    la bande J-space, c'est-a-dire leurs coefficients, et pas seulement leur
    moyenne : deplier la seule moyenne serait un **no-op** pour la
    similarite, qui centre chaque dimension sur sa moyenne **prise sur les
    fenetres** -- la moyenne seule des coefficients est constante d'une
    fenetre a l'autre, donc deja retiree par ce centrage.
    Ce que l'on deplace est donc exactement une somme de termes de la
    decomposition : `J' + R' = J + R` a l'arithmetique machine pres.
    """
    directions = fabrication.directions
    coefficients = fabrication.coefficients
    poids = fabrication.poids
    if directions is None or coefficients is None or poids is None:
        raise ValueError("la fabrication ne porte pas sa decomposition detaillee")

    jspace = fabrication.bandes["jspace"].representation
    residu = fabrication.bandes["residu"].representation
    if directions.shape[0] == 0:
        return DecalageTokensGeneriques(
            generique=np.zeros_like(jspace),
            jspace_deplace=jspace.copy(),
            residu_deplace=residu.copy(),
            fraction_couverte=0.0,
            n_directions_deplacees=0,
            directions_deplacees=[],
        )

    moyennes = coefficients.mean(axis=1)
    dispersions = coefficients.std(axis=1) / (np.abs(moyennes) + 1e-12)
    masse_direction = poids * np.abs(coefficients).sum(axis=1)
    masse_totale = float(masse_direction.sum())

    ordre = np.argsort(dispersions)
    selection: list[int] = []
    generique = np.zeros_like(jspace)
    cumule = 0.0
    for k in ordre:
        if masse_totale <= 0.0:
            break
        # Tolerance : a `fraction_max = 1`, la derniere direction doit
        # pouvoir entrer (sinon le resultat dependrait des arrondis de la
        # somme accumulee, donc de l'environnement).
        plafond = fraction_max * masse_totale + 1e-9 * masse_totale
        if selection and cumule + float(masse_direction[k]) > plafond:
            break
        selection.append(int(k))
        cumule += float(masse_direction[k])
        generique += poids[k] * np.outer(coefficients[k], directions[k])

    fraction_couverte = (cumule / masse_totale) if masse_totale > 0.0 else 0.0
    return DecalageTokensGeneriques(
        generique=generique,
        jspace_deplace=jspace - generique,
        residu_deplace=residu + generique,
        fraction_couverte=fraction_couverte,
        n_directions_deplacees=len(selection),
        directions_deplacees=selection,
        dispersions=[float(dispersions[k]) for k in selection],
    )


def temoin_tokens_generiques(
    fabrication: Fabrication,
    cible: CibleFabriquee,
    fraction_max: float = 0.30,
    n_folds: int = 4,
) -> dict[str, float]:
    """Mesure l'effet du deplacement des tokens generiques sur la part unique.

    Rend la part unique **avant** et **apres** deplacement (en % du
    plafond), l'ecart entre les deux, la fraction de coefficients recouverte,
    et l'ecart numerique a l'invariant `J' + R' = J + R` — un ecart qui
    devrait rester au niveau de l'arithmetique machine.
    """
    avant = unique_part(fabrication, cible, n_folds=n_folds)
    decalage = deplacer_tokens_generiques(fabrication, fraction_max=fraction_max)
    apres = unique_part(
        fabrication,
        cible,
        n_folds=n_folds,
        jspace_override=decalage.jspace_deplace,
        residu_override=decalage.residu_deplace,
    )
    somme_avant = (
        fabrication.bandes["jspace"].representation
        + fabrication.bandes["residu"].representation
    )
    somme_apres = decalage.jspace_deplace + decalage.residu_deplace
    return {
        "fraction_couverte": decalage.fraction_couverte,
        "n_directions_deplacees": float(decalage.n_directions_deplacees),
        "part_unique_avant_pct": avant["part_unique_pct"],
        "part_unique_apres_pct": apres["part_unique_pct"],
        "ecart_part_unique_pct": apres["part_unique_pct"] - avant["part_unique_pct"],
        "gain_controles_residu_avant": avant["gain_controles_residu"],
        "gain_controles_residu_apres": apres["gain_controles_residu"],
        "ecart_max_invariant_somme": float(np.max(np.abs(somme_apres - somme_avant))),
    }


def temoin_sensibilite_similarite(
    fabrication: Fabrication,
    cible: CibleFabriquee,
    fraction_max: float = 0.30,
    n_folds: int = 4,
) -> dict[str, float]:
    """Temoine de sensibilite : les conclusions tiennent-elles sous les
    **deux** similarites ?

    - `similarity_matrix` : cosinus des lignes centrees par dimension
      (notre banc) ;
    - `similarity_produit_croise` : produit croise des memes lignes, sans
      normalisation par ligne (**le papier**, p. 13 et p. 19).

    Les deux centrent chaque dimension sur sa moyenne prise sur les
    fenetres, comme le papier centre chaque dimension sur ses bins. Ce
    qui change est la normalisation.

    Rend, pour chaque similarite : la part unique en % du plafond, la
    part unique dans l'**unite du papier** (correlation / sqrt(r)), et
    l'ecart de part unique caused par le deplacement des tokens
    generiques au seuil du papier.
    """
    decalage = deplacer_tokens_generiques(fabrication, fraction_max=fraction_max)

    def mesures(similarite) -> dict[str, float]:
        avant = unique_part(fabrication, cible, n_folds=n_folds, similarite=similarite)
        apres = unique_part(
            fabrication,
            cible,
            n_folds=n_folds,
            similarite=similarite,
            jspace_override=decalage.jspace_deplace,
            residu_override=decalage.residu_deplace,
        )
        return {
            "part_unique_pct": avant["part_unique_pct"],
            "part_unique_pct_papier": avant["part_unique_pct_papier"],
            "gain_jspace_propre_pct": avant["gain_jspace_propre_pct"],
            "part_partagee_du_gain_pct": avant["part_partagee_du_gain_pct"],
            "ecart_deplacement_pct": (
                apres["part_unique_pct"] - avant["part_unique_pct"]
            ),
        }

    cos = mesures(similarity_matrix)
    pc = mesures(similarity_produit_croise)
    return {
        "part_unique_pct_cosinus": cos["part_unique_pct"],
        "part_unique_pct_produit_croise": pc["part_unique_pct"],
        "ecart_part_unique_pct": pc["part_unique_pct"] - cos["part_unique_pct"],
        "part_unique_pct_papier_cosinus": cos["part_unique_pct_papier"],
        "part_unique_pct_papier_produit_croise": pc["part_unique_pct_papier"],
        "ecart_part_unique_pct_papier": (
            pc["part_unique_pct_papier"] - cos["part_unique_pct_papier"]
        ),
        "ecart_deplacement_pct_cosinus": cos["ecart_deplacement_pct"],
        "ecart_deplacement_pct_produit_croise": pc["ecart_deplacement_pct"],
        "n_directions_deplacees": float(decalage.n_directions_deplacees),
        "fraction_couverte": decalage.fraction_couverte,
    }
