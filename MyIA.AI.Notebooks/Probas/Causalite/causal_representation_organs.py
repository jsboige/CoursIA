"""Organes de l'apprentissage de la representation causale — palier 11.

Issue #29240 (pli 4 de l'Epic #19309, format Origami) : la decision D6 de
l'Epic demande l'adjonction aux organes existants et n'autorise un fichier
neuf que pour un domaine neuf. L'identifiabilite de variables latentes
n'appartient a aucune des six familles deja presentes (``causal_organs.py``,
``dowhy_organs.py``, ``dowhy_discovery_organs.py``, ``dowhy_iv_organs.py``,
``dowhy_sensitivity_organs.py``, ``fairness_organs.py``) : aucune de ces
familles ne porte le moindre terme latent. Ce module est donc le premier de
sa famille.

Le probleme traite
------------------

Etant donne des observations ``x = A z + bruit`` ou les facteurs causaux
``z`` sont inconnus, ce que les donnees identifient n'est pas la liste des
facteurs mais l'**espace** qu'ils engendrent : toute base de cet espace
reconstruit exactement aussi bien les observations. Sans hypothese
supplementaire, la representation n'est donc pas identifiee.

Les trois hypotheses eprouvees ici sont trois FACONS de fixer la base a
l'interieur de l'espace identifie :

- ``parcimonie_causale`` : chaque observation depend de peu de facteurs
  (penalite de support sur le decodeur). Hypothese **structurelle** : elle
  identifie la base meme quand les facteurs sont gaussiens, parce que
  c'est le SUPPORT du melange qui est estime, non la loi marginale.
- ``modalites_independantes`` : les memes facteurs sont observes a travers
  plusieurs modalites ; le critere d'independance (ici la non-gaussianite,
  mesuree par l'ecart de kurtosis) fixe la base. Hypothese **distributive** :
  elle n'a de prise que si les sources sont non gaussiennes et mutuellement
  independantes — sur des sources gaussiennes, elle est **plate**.
- ``structure_temporelle`` : les facteurs se propagent dans le temps
  (processus AR(1) a coefficients distincts) ; la base qui maximise
  l'autocorrelation propre de chaque latent est la base des facteurs.
  Hypothese **temporelle**.

Comment l'identifiabilite est mesuree
-------------------------------------

Un point de vigilance : ni le recouvrement par correlation de rang, ni la
distance au meilleur appariement signe, n'ont de niveau zero evident —
meme une base de rotation aleatoire du sous-espace appris peut y obtenir
une valeur appreciable. Le module mesure donc la reference plutot que de
la supposer, et le **verdict est relatif a deux references mesurees**,
jamais a un seuil absolu.

Premiere reference — le **null**. On applique au resultat obtenu un nombre
de rotations aleatoires du groupe orthogonal qui laisse l'objectif
**exactement inchange** (le decodeur et son biais suivent la rotation).
Ces bases sont **egalement optimales** : elles engendrent le meme
sous-espace. On lit sur chacune la distance aux facteurs vrais. C'est
l'**echelle du hasard** : une base qui ne depasse pas cette echelle n'a
rien identifie. Deux grandeurs en sont tirees :

- ``z`` : de combien d'ecart-type robustes (IQR/1,349) la distance de la
  base retenue bat la mediane de l'echelle ;
- ``p_chance`` : la proportion de bases aleatoires strictement meilleures
  que la base retenue.

Deuxieme reference — le **plancher**. Le sous-espace appris est incline
par le bruit, si bien que les facteurs vrais n'en sont jamais exactement
membres. On projette les facteurs vrais sur le sous-espace (moindres
carres, en essayant chaque permutation) et on lit la distance : c'est la
meilleure distance atteignable par *n'importe quelle* base de ce
sous-espace, donc ce que l'hypothese ne peut **pas** acheter. La grandeur
``gap_au_plancher`` mesure l'ecart restant, normalise.

Le verdict gradé en decoule (``classer_verdict``) :

- l'objectif **plat** sous rotation (``variation_relative`` nulle)
  n'identifie rien ;
- sinon, la base **identifie** si elle bat l'echelle du hasard (``z``),
  atteint le plancher (``gap_au_plancher``) et domine les bases aleatoires
  (``p_chance``) ;
- sinon elle **n'identifie pas**.

C'est exactement le tableau demande par l'issue : ce que chaque hypothese
**achete** (l'ecart sur l'echelle du hasard, ``z``, ``p_chance``) et ce
qu'elle ne **suffit pas a acheter** (``gap_au_plancher``).

Parametrisation et anti-regression (CLAUDE.md section D)
--------------------------------------------------------

Toutes les fonctions sont parametrables ; les valeurs par defaut sont
celles du carnet. Aucune graine globale n'est posee : chaque generateur
tire son propre ``numpy.random.default_rng(graine)`` et chaque
entrainement pose son ``torch.manual_seed``. Deux executions avec la meme
graine rendent les memes valeurs (verifie par un test de determinisme).

Le module ne depend que de ``numpy`` et ``torch`` (pas de ``scipy`` :
l'appariement optimal se fait par enumeration des ``k!`` permutations, ce
qui suffit pour ``k <= 3`` et evite une dependance de plus). Aucune
occurrence de ``cuda`` : le carnet s'execute sur CPU.

References
----------

- Source canonique : ``MyIA.AI.Notebooks/Probas/Causalite/
  Causalite-04b-Apprentissage-Representation-Causale-Python.ipynb``
  (palier 04b de la serie), branche ``origin/main``.
- Copie archivee de l'article de reference (gisement GDrive partage) :
  ``G:\\Mon Drive\\MyIA\\IA\\Bibliographie IA\\Probabilistic\\2021 -
  Scholkopf Locatello Bauer - Towards Causal Representation Learning
  (arXiv 2102.11107).pdf`` — cite depuis cette copie, jamais depuis un
  resume.
- Scholkopf B., Locatello F., Bauer S., Ke N. R., Kalchbrenner N., Goyal A.,
  Bengio Y., « Towards Causal Representation Learning », arXiv:2102.11107v1
  [cs.LG], 22 fevrier 2021.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass, field
from typing import Any, Callable, Iterable, Sequence

import numpy as np
import torch
from torch import Tensor, nn

__all__ = [
    "GRAINE_DEFAUT",
    "CRITERES",
    "COURTES",
    "MONDE_NATUREL",
    "DonneesCausales",
    "generer_dgp_sparse",
    "generer_dgp_multimodal",
    "generer_dgp_temporel",
    "generer_dgp_anticausal",
    "entrainer_autoencodeur",
    "blanchir",
    "transporter_decodeur",
    "optimiser_base",
    "distance_appariement",
    "plancher_sous_espace",
    "mesurer_recouvrement",
    "classer_verdict",
    "temoigner_non_identifiabilite",
    "tableau_verdicts",
    "tableau_verdicts_multi_graines",
    "resume_tableau",
]

# ---------------------------------------------------------------------------
# Constantes et types
# ---------------------------------------------------------------------------

GRAINE_DEFAUT: int = 20261129
NOMBRE_ECHANTILLONS_DEFAUT: int = 300
NOMBRE_OBSERVATIONS_DEFAUT: int = 8
NOMBRE_LATENTS_DEFAUT: int = 3
NIVEAU_BRUIT_DEFAUT: float = 0.35
EPOQUES_AUTOCODEUR_DEFAUT: int = 600
EPOQUES_BASE_DEFAUT: int = 400
TAUX_APPRENTISSAGE_DEFAUT: float = 0.05
ROTATIONS_TEMOIN_DEFAUT: int = 16
RHO_TEMPOREL_DEFAUT: tuple[float, ...] = (0.90, 0.60, 0.30)

CRITERES: tuple[str, ...] = (
    "aucune",
    "parcimonie_causale",
    "modalites_independantes",
    "structure_temporelle",
)

COURTES: dict[str, str] = {
    "aucune": "Sans hypothese",
    "parcimonie_causale": "Parcimonie causale",
    "modalites_independantes": "Modalites independantes",
    "structure_temporelle": "Structure temporelle",
}

# Le monde ou chaque hypothese a prise. Le tableau de verdicts oppose
# chaque hypothese au monde ou elle echoue, et non seulement au monde ou
# elle reussit.
MONDE_NATUREL: dict[str, str] = {
    "sparse": "parcimonie_causale",
    "multimodal": "modalites_independantes",
    "temporel": "structure_temporelle",
}

# Variation minimale de l'objectif sous rotation : au-dessus, l'objectif
# distingue deux bases ; en dessous, il est plat (il n'identifie rien).
SEUIL_VARIATION_DEFAUT: float = 1e-3
#
# Les trois seuils du verdict gradé sont tous RELATIFS a une reference
# mesuree, jamais absolus. Mesures sur cinq graines (64 rotations nulles) :
# les trois paires (monde, hypothese) justes donnent z >= 2.8, gap <= 0.06,
# p = 0.000 ; les six paires impropres donnent z <= 1.5, gap >= 0.29,
# p >= 0.09. Les trois seuils vivent a mi-chemin de ces deux nuages.
#
# ``z`` : de combien d'ecart-type robustes la distance de la base retenue
# bat la mediane des distances des bases aleatoires du sous-espace.
SEUIL_Z_DEFAUT: float = 2.0
# ``gap_au_plancher`` : (distance - plancher) / (1 - plancher), ou
# ``plancher`` est la meilleure distance atteignable par une base du
# sous-espace appris. 0 = la base retenue est le meilleur choix de base.
SEUIL_GAP_DEFAUT: float = 0.12
# ``p_chance`` : proportion des bases aleatoires du sous-espace dont la
# distance est strictement inferieure a celle de la base retenue.
SEUIL_P_DEFAUT: float = 0.05


@dataclass(frozen=True)
class DonneesCausales:
    """Un monde synthetique et ses facteurs vrais.

    Attributs
    ---------
    X : ``numpy.ndarray`` de forme ``(n, p)``
        Les observations.
    Z_vrais : ``numpy.ndarray`` de forme ``(n, k)``
        Les facteurs causaux reels (connus : c'est la reference mesuree).
    modalites : ``numpy.ndarray`` de forme ``(p,)`` ou ``None``
        L'etiquette de modalite de chaque colonne d'observation.
    metadonnees : dict
        Ce que le monde permet de dire sur lui (type, support, coefficients).
    """

    X: np.ndarray
    Z_vrais: np.ndarray
    modalites: np.ndarray | None = None
    metadonnees: dict[str, Any] = field(default_factory=dict)

    @property
    def nombre_observations(self) -> int:
        return int(self.X.shape[1])

    @property
    def nombre_latents(self) -> int:
        return int(self.Z_vrais.shape[1])


# ---------------------------------------------------------------------------
# Generateurs de mondes
# ---------------------------------------------------------------------------


def _melange_dense(rng: np.random.Generator, k: int, p: int) -> np.ndarray:
    """Melange dense ``(k, p)`` dont les colonnes sont normalisees."""
    A = rng.normal(size=(k, p))
    normes = np.linalg.norm(A, axis=0, keepdims=True)
    return A / np.maximum(normes, 1e-12)


def generer_dgp_sparse(
    n: int = NOMBRE_ECHANTILLONS_DEFAUT,
    p: int = NOMBRE_OBSERVATIONS_DEFAUT,
    k: int = NOMBRE_LATENTS_DEFAUT,
    graine: int = GRAINE_DEFAUT,
    bruit: float = NIVEAU_BRUIT_DEFAUT,
) -> DonneesCausales:
    """Monde ou chaque observation depend d'UN SEUL facteur (melange parcimonieux).

    Les facteurs sont **gaussiens** : aucune hypothese *distributive* ne
    peut les distinguer (toute base de l'espace engendre une loi marginale
    gaussienne). Seule une hypothese *structurelle* — le support du melange
    — identifie la base.

    Retours
    -------
    DonneesCausales
        ``metadonnees["parents"]`` donne, pour chaque observation, l'index du
        facteur qui la genere.
    """
    rng = np.random.default_rng(graine)
    Z = rng.normal(size=(n, k))
    parents = np.array([j % k for j in range(p)], dtype=int)
    A = np.zeros((k, p))
    for j in range(p):
        A[parents[j], j] = 1.0 if rng.random() < 0.5 else -1.0
    X = Z @ A + rng.normal(scale=bruit, size=(n, p))
    return DonneesCausales(
        X=X,
        Z_vrais=Z,
        modalites=None,
        metadonnees={
            "monde": "sparse",
            "parents": parents.tolist(),
            "loi_facteurs": "gaussienne",
            "bruit": float(bruit),
        },
    )


def generer_dgp_multimodal(
    n: int = NOMBRE_ECHANTILLONS_DEFAUT,
    p: int = NOMBRE_OBSERVATIONS_DEFAUT,
    k: int = NOMBRE_LATENTS_DEFAUT,
    graine: int = GRAINE_DEFAUT,
    bruit: float = NIVEAU_BRUIT_DEFAUT,
) -> DonneesCausales:
    """Monde multi-modal : les MEMES facteurs vus par deux melanges denses distincts.

    Les facteurs sont **laplace** (non gaussiens) et mutuellement
    independants : le critere d'independance a prise. Le melange etant
    dense, l'hypothese de parcimonie n'a pas de prise.

    Retours
    -------
    DonneesCausales
        ``metadonnees["modalites"]`` donne l'etiquette de modalite de chaque
        colonne.
    """
    rng = np.random.default_rng(graine)
    Z = rng.laplace(size=(n, k))
    frontiere = p // 2
    A0 = _melange_dense(rng, k, frontiere)
    A1 = _melange_dense(rng, k, p - frontiere)
    X0 = Z @ A0 + rng.normal(scale=bruit, size=(n, frontiere))
    X1 = Z @ A1 + rng.normal(scale=bruit, size=(n, p - frontiere))
    X = np.concatenate([X0, X1], axis=1)
    modalites = np.array([0] * frontiere + [1] * (p - frontiere), dtype=int)
    return DonneesCausales(
        X=X,
        Z_vrais=Z,
        modalites=modalites,
        metadonnees={
            "monde": "multimodal",
            "modalites": modalites.tolist(),
            "loi_facteurs": "laplace",
            "bruit": float(bruit),
        },
    )


def generer_dgp_temporel(
    n: int = NOMBRE_ECHANTILLONS_DEFAUT,
    p: int = NOMBRE_OBSERVATIONS_DEFAUT,
    k: int = NOMBRE_LATENTS_DEFAUT,
    graine: int = GRAINE_DEFAUT,
    bruit: float = NIVEAU_BRUIT_DEFAUT,
    rho: Sequence[float] = RHO_TEMPOREL_DEFAUT,
) -> DonneesCausales:
    """Monde temporel : facteurs AR(1) a coefficients distincts, melange dense.

    Les lignes successives de ``X`` sont des instants successifs. Les
    facteurs sont gaussiens (donc aucune hypothese distributive n'a prise) ;
    ce qui distingue les facteurs, c'est leur propre autocorrelation.

    Retours
    -------
    DonneesCausales
        ``metadonnees["rho"]`` donne le coefficient AR(1) de chaque facteur.
    """
    rng = np.random.default_rng(graine)
    coeffs = [float(rho[i % len(rho)]) for i in range(k)]
    Z = np.zeros((n, k))
    for t in range(1, n):
        Z[t] = np.asarray(coeffs) * Z[t - 1] + rng.normal(size=k)
    Z[0] = rng.normal(size=k)
    A = _melange_dense(rng, k, p)
    X = Z @ A + rng.normal(scale=bruit, size=(n, p))
    return DonneesCausales(
        X=X,
        Z_vrais=Z,
        modalites=None,
        metadonnees={
            "monde": "temporel",
            "rho": coeffs,
            "loi_facteurs": "gaussienne (AR(1))",
            "bruit": float(bruit),
        },
    )


def generer_dgp_anticausal(
    n: int = NOMBRE_ECHANTILLONS_DEFAUT,
    p: int = NOMBRE_OBSERVATIONS_DEFAUT,
    k: int = 2,
    graine: int = GRAINE_DEFAUT,
    bruit: float = NIVEAU_BRUIT_DEFAUT,
) -> DonneesCausales:
    """Monde a deux facteurs dont l'un est la CAUSE de l'autre.

    Le second facteur est genere par le premier (plus un bruit propre) :
    les deux latents ne sont donc plus independants. Aucune hypothese
    d'independance ne peut les separer — c'est le cas que la theorie de la
    representation causale signale comme anti-causal : ce que l'on observe
    est l'effet, et l'effet absorbe la cause.

    Retours
    -------
    DonneesCausales
        ``metadonnees["cause"]`` vaut 0 : le facteur 0 cause le facteur 1.
    """
    rng = np.random.default_rng(graine)
    Z = np.zeros((n, k))
    Z[:, 0] = rng.laplace(size=n)
    if k > 1:
        Z[:, 1] = Z[:, 0] + 0.8 * rng.laplace(size=n)
    for j in range(2, k):
        Z[:, j] = rng.laplace(size=n)
    A = _melange_dense(rng, k, p)
    X = Z @ A + rng.normal(scale=bruit, size=(n, p))
    return DonneesCausales(
        X=X,
        Z_vrais=Z,
        modalites=None,
        metadonnees={
            "monde": "anticausal",
            "cause": 0,
            "loi_facteurs": "laplace (cause -> effet)",
            "bruit": float(bruit),
        },
    )


GENERATEURS: dict[str, Callable[..., DonneesCausales]] = {
    "sparse": generer_dgp_sparse,
    "multimodal": generer_dgp_multimodal,
    "temporel": generer_dgp_temporel,
    "anticausal": generer_dgp_anticausal,
}


# ---------------------------------------------------------------------------
# Autoencodeur lineaire : le sous-espace identifie
# ---------------------------------------------------------------------------


class AutoencodeurLineaire(nn.Module):
    """Encodeur lineaire ``x -> z`` et decodeur lineaire ``z -> x``.

    Le meilleur reconstructeur lineaire de rang ``k`` des observations
    ``x = Z A + bruit`` est, a un facteur pres, l'espace engendre par les
    facteurs vrais : **le sous-espace est identifie**, la base ne l'est pas.
    """

    def __init__(self, p: int, k: int, graine: int) -> None:
        super().__init__()
        torch.manual_seed(graine)
        self.E = nn.Parameter(torch.randn(p, k) * 0.1)
        self.b_e = nn.Parameter(torch.zeros(k))
        self.D = nn.Parameter(torch.randn(k, p) * 0.1)
        self.b_d = nn.Parameter(torch.zeros(p))

    def encoder(self, X: Tensor) -> Tensor:
        return X @ self.E + self.b_e

    def decodeur(self, Z: Tensor) -> Tensor:
        return Z @ self.D + self.b_d


def entrainer_autoencodeur(
    X: np.ndarray,
    k: int | None = None,
    graine: int = GRAINE_DEFAUT,
    epoques: int = EPOQUES_AUTOCODEUR_DEFAUT,
    taux: float = TAUX_APPRENTISSAGE_DEFAUT,
) -> dict[str, Any]:
    """Entraine l'autoencodeur lineaire et rend sa sortie encodee.

    L'entrainement minimise l'erreur quadratique de reconstruction : sa
    solution est unique **a la base pres** dans l'espace des facteurs, ce
    qui est exactement la source de la non-identifiabilite.

    Retours
    -------
    dict
        ``Z0`` (sortie encodee), ``perte`` (erreur finale), ``modele``
        (instance d'AutoencodeurLineaire), ``historique`` (pertes tracees).
    """
    tenseur = torch.as_tensor(np.asarray(X, dtype=np.float64), dtype=torch.float32)
    if k is None:
        k = int(tenseur.shape[1])
    modele = AutoencodeurLineaire(int(tenseur.shape[1]), int(k), graine)
    optimiseur = torch.optim.Adam(modele.parameters(), lr=taux)
    historique: list[float] = []
    for _ in range(max(1, int(epoques))):
        optimiseur.zero_grad()
        perte = torch.mean((modele.decodeur(modele.encoder(tenseur)) - tenseur) ** 2)
        perte.backward()
        optimiseur.step()
        historique.append(float(perte.detach()))
    with torch.no_grad():
        Z0 = modele.encoder(tenseur).detach().clone()
        perte_finale = float(
            torch.mean((modele.decodeur(Z0) - tenseur) ** 2).detach()
        )
    return {
        "Z0": Z0,
        "perte": perte_finale,
        "modele": modele,
        "historique": historique,
    }


def blanchir(Z0: Tensor) -> tuple[Tensor, Tensor]:
    """Centre et whitene les latentes : covariance identite.

    Le blanchiment fixe l'echelle et retire la correlation triviale entre
    latentes ; il ne fixe PAS la base (le groupe orthogonal restant est
    libre). C'est ce residu orthogonal que les hypotheses vont contraindre.

    Retours
    -------
    tuple
        ``(Z_blanche, W)`` avec ``Z_blanche = (Z0 - moyenne) @ W`` et
        ``W = Sigma^(-1/2)``.
    """
    Z = Z0.double()
    centre = Z.mean(dim=0, keepdim=True)
    Zc = Z - centre
    sigma = (Zc.T @ Zc) / max(1, Zc.shape[0] - 1)
    valeurs, vecteurs = torch.linalg.eigh(sigma)
    valeurs = torch.clamp(valeurs, min=1e-10)
    W = (vecteurs @ torch.diag(valeurs.rsqrt()) @ vecteurs.T).float()
    return ((Z0 - centre.float()) @ W), W


def transporter_decodeur(
    D: Tensor, W: Tensor, Z0: Tensor, b_d: Tensor
) -> tuple[Tensor, Tensor]:
    """Transporte le decodeur et son biais dans la base blanchie.

    Le modele d'origine donne ``x_hat = Z0 @ D + b_d``. Avec
    ``Z_blanche = (Z0 - moyenne) @ W`` et ``D_blanche = W^-1 @ D``, on a
    ``x_hat = Z_blanche @ D_blanche + (moyenne(Z0) @ D + b_d)``. Le **biais**
    suit la base : c'est lui qui rend la reconstruction exacte sous
    rotation.

    Retours
    -------
    tuple
        ``(D_blanche, b_blanche)``.
    """
    D_blanche = torch.linalg.solve(W.double(), D.double()).float()
    b_blanche = (Z0.double().mean(dim=0) @ D.double()).float() + b_d.float()
    return D_blanche, b_blanche


# ---------------------------------------------------------------------------
# Les hypotheses : des criteres qui fixent la base
# ---------------------------------------------------------------------------


def _rotation(param: Tensor) -> Tensor:
    """Rotation orthogonale ``(k, k)`` issue d'un parametre libre.

    La QR est corrigee des signes pour que la rotation reste continue en
    cours d'optimisation (sans cela, la QR rebrasse les colonnes a chaque
    pas et le gradient devient discontinu).
    """
    q, r = torch.linalg.qr(param)
    signes = torch.sign(torch.diagonal(r))
    signes = torch.where(signes == 0, torch.ones_like(signes), signes)
    return q * signes.unsqueeze(0)


def _kurtosis(Z: Tensor) -> Tensor:
    """Kurtosis excessif de chaque colonne de ``Z`` (cible : 0 pour gaussien)."""
    Zc = Z - Z.mean(dim=0, keepdim=True)
    variance = Zc.var(dim=0, unbiased=False).clamp(min=1e-12)
    return torch.mean(Zc**4, dim=0) / variance**2 - 3.0


def _autocorrelation_lag1(Z: Tensor) -> Tensor:
    """Matrice ``(k, k)`` de correlation entre ``z(t)`` et ``z(t-1)``."""
    Zc = Z - Z.mean(dim=0, keepdim=True)
    ecart = Zc.std(dim=0, unbiased=False).clamp(min=1e-12)
    Zs = Zc / ecart
    passe = Zs[:-1]
    futur = Zs[1:]
    n = max(1, passe.shape[0])
    return (passe.T @ futur) / n


def _critere_parcimonie(D_rotee: Tensor) -> Tensor:
    """Penalite de support : somme des normes L1 des colonnes du decodeur.

    Une colonne du decodeur qui ne porte qu'un seul coefficient (une
    observation qui ne depend que d'un facteur) coute moins cher. C'est
    l'hypothese de parcimonie causale : peu de parents par observation.
    """
    return torch.sum(torch.linalg.vector_norm(D_rotee, ord=1, dim=0))


def _critere_independance(Z: Tensor) -> Tensor:
    """Ecart a la gaussianite : somme des kurtosis en valeur absolue.

    L'hypothese d'independance (les memes facteurs traversent plusieurs
    modalites) se traduit ici par une recherche de non-gaussianite : des
    sources laplace se detachent des combinaisons lineaires gaussiennes.
    Sur des sources gaussiennes, ce critere est **plat** : toute base de
    l'espace engendre la meme loi marginale.
    """
    return -torch.sum(torch.abs(_kurtosis(Z)))


def _critere_temporel(Z: Tensor) -> Tensor:
    """Propre autocorrelation contre correlation croisee.

    L'hypothese de structure temporelle veut que chaque latent porte sa
    propre dynamique : sa correlation avec son instant passe doit dominer
    ses correlations avec les autres latents.
    """
    C = _autocorrelation_lag1(Z)
    k = C.shape[0]
    if k == 1:
        return -C[0, 0]
    diagonale = torch.diagonal(C)
    hors_diagonale = C - torch.diag(diagonale)
    maxi = torch.max(torch.abs(hors_diagonale), dim=1).values
    return -torch.sum(diagonale - maxi)


CRITERE_IMPL: dict[str, Callable[[Tensor, Tensor], Tensor]] = {
    "parcimonie_causale": lambda Z, D_rotee: _critere_parcimonie(D_rotee),
    "modalites_independantes": lambda Z, D_rotee: _critere_independance(Z),
    "structure_temporelle": lambda Z, D_rotee: _critere_temporel(Z),
}


def _erreur_reconstruction(Z: Tensor, D_rotee: Tensor, b: Tensor, X: Tensor) -> float:
    """Erreur quadratique de reconstruction : l'objectif de la ligne « aucune »."""
    with torch.no_grad():
        return float(torch.mean((Z @ D_rotee + b - X) ** 2).detach())


def _valeur_objectif(
    critere: str,
    Z: Tensor,
    D_rotee: Tensor,
    X: Tensor | None = None,
    b: Tensor | None = None,
) -> float:
    """Valeur de l'objectif d'une configuration donnee."""
    if critere == "aucune":
        if X is None or b is None:
            raise ValueError("l'objectif 'aucune' exige X et b")
        return _erreur_reconstruction(Z, D_rotee, b, X)
    with torch.no_grad():
        return float(CRITERE_IMPL[critere](Z, D_rotee).detach())


def optimiser_base(
    Z_blanche: Tensor,
    D_blanche: Tensor,
    critere: str,
    graine: int = GRAINE_DEFAUT,
    epoques: int = EPOQUES_BASE_DEFAUT,
    taux: float = TAUX_APPRENTISSAGE_DEFAUT,
) -> dict[str, Any]:
    """Optimise la base a l'interieur de l'espace identifie, sous un critere.

    La rotation est le SEUL parametre optimise : la reconstruction reste
    exacte (le decodeur est ajuste par la rotation inverse), si bien que
    toute variation du recouvrement est imputable au critere seul.

    Retours
    -------
    dict
        ``Z`` (latentes finales), ``D_rotee`` (decodeur associe),
        ``perte_critere`` (valeur finale du critere), ``historique``.
    """
    if critere not in CRITERE_IMPL:
        raise ValueError(f"critere inconnu : {critere!r}")
    torch.manual_seed(graine)
    k = int(Z_blanche.shape[1])
    param = nn.Parameter(torch.eye(k).clone() + 0.01 * torch.randn(k, k))
    optimiseur = torch.optim.Adam([param], lr=taux)
    fonction = CRITERE_IMPL[critere]
    historique: list[float] = []
    for _ in range(max(1, int(epoques))):
        optimiseur.zero_grad()
        R = _rotation(param)
        Z = Z_blanche @ R
        D_rotee = R.T @ D_blanche
        perte = fonction(Z, D_rotee)
        perte.backward()
        optimiseur.step()
        historique.append(float(perte.detach()))
    with torch.no_grad():
        R = _rotation(param)
        Z = Z_blanche @ R
        D_rotee = R.T @ D_blanche
        perte_finale = float(fonction(Z, D_rotee).detach())
    return {
        "Z": Z.detach().clone(),
        "D_rotee": D_rotee.detach().clone(),
        "perte_critere": perte_finale,
        "historique": historique,
    }


# ---------------------------------------------------------------------------
# Mesure du recouvrement
# ---------------------------------------------------------------------------


def _rangs(valeurs: np.ndarray) -> np.ndarray:
    """Rangs (1..n) avec gestion des ex aequo par moyenne des rangs."""
    ordre = np.argsort(valeurs, kind="mergesort")
    rangs = np.empty(valeurs.shape[0], dtype=np.float64)
    rangs[ordre] = np.arange(1, valeurs.shape[0] + 1, dtype=np.float64)
    tri = valeurs[ordre]
    debut = 0
    for i in range(1, tri.shape[0] + 1):
        if i == tri.shape[0] or tri[i] != tri[debut]:
            if i - debut > 1:
                rangs[ordre[debut:i]] = (debut + i + 1) / 2.0
            debut = i
    return rangs


def _correlation_rang(a: np.ndarray, b: np.ndarray) -> float:
    """Correlation de rang (Spearman) entre deux colonnes."""
    ra = _rangs(np.asarray(a, dtype=np.float64))
    rb = _rangs(np.asarray(b, dtype=np.float64))
    ra = ra - ra.mean()
    rb = rb - rb.mean()
    denom = float(np.sqrt((ra**2).sum() * (rb**2).sum()))
    if denom < 1e-12:
        return 0.0
    return float((ra * rb).sum() / denom)


def distance_appariement(
    Z_appris: np.ndarray | Tensor, Z_vrais: np.ndarray
) -> dict[str, Any]:
    """Distance normalisee au meilleur appariement signe.

    La correlation de rang **recompense** ce qu'elle ne mesure pas : la
    recherche de la meilleure permutation gonfle les correlations d'une
    base qui n'a rien a voir avec la verite — a trois facteurs, une
    rotation tiree au hasard atteint une correlation moyenne de 0.83, et
    sa meilleure permutation frôle 1. Aucun seuil sur la correlation
    moyenne ne peut donc separer le vrai d'une base aleatoire.

    La distance ne paie pas de ce biais : pour chaque appariement
    (permutation, signe, echelle), elle ajuste **le facteur vrai le plus
    proche** de chaque latente apprise par moindres carres — le modele
    factoriel est lineaire, c'est donc l'ajustement naturel — puis elle
    mesure l'ecart restant, normalise par la norme des latentes
    apprises. La distance vaut 0 quand la latente apprise est, au signe
    pres et a l'echelle pres, le facteur vrai ; elle vaut 1 quand rien ne
    se ressemble. Une base qui melange deux facteurs ne peut pas
    s'approcher d'un facteur : elle reste a distance.

    Retours
    -------
    dict
        ``appariement`` (permutation retenue), ``distance`` (normalisee,
        dans ``[0, 1]``), ``residu`` (somme des ecarts au carre).
    """
    Appris = np.asarray(
        Z_appris.detach().cpu().numpy() if isinstance(Z_appris, Tensor) else Z_appris,
        dtype=np.float64,
    )
    vrais = np.asarray(Z_vrais, dtype=np.float64)
    k = Appris.shape[1]
    norme = float(np.sqrt((Appris**2).sum()))
    meilleur_residu: float | None = None
    meilleure_permutation: tuple[int, ...] = tuple(range(k))
    for permutation in itertools.permutations(range(k)):
        residu = 0.0
        for i in range(k):
            facteur = vrais[:, permutation[i]]
            norme_facteur = float((facteur**2).sum())
            echelle = (
                float((Appris[:, i] * facteur).sum() / norme_facteur)
                if norme_facteur > 1e-12
                else 0.0
            )
            residu += float(((Appris[:, i] - echelle * facteur) ** 2).sum())
        if meilleur_residu is None or residu < meilleur_residu:
            meilleur_residu = residu
            meilleure_permutation = permutation
    return {
        "appariement": meilleure_permutation,
        "distance": (
            float(np.sqrt(max(meilleur_residu or 0.0, 0.0)) / norme)
            if norme > 1e-12
            else 1.0
        ),
        "residu": float(meilleur_residu or 0.0),
    }


def plancher_sous_espace(
    Z_appris: np.ndarray | Tensor, Z_vrais: np.ndarray
) -> dict[str, Any]:
    """Meilleure distance atteignable par une base du sous-espace appris.

    Le sous-espace appris est incline par le bruit : les facteurs vrais ne
    sont jamais exactement dans ``span(Z_appris)``. On projette donc les
    facteurs vrais **sur le sous-espace** par moindres carres (on essaie
    chaque permutation, comme dans :func:`distance_appariement`) et on lit
    la distance. C'est le **plancher** : la meilleure distance qu'atteigne
    n'importe quelle base choisie dans ce sous-espace.

    C'est la seconde reference du verdict. Une hypothese ne peut acheter
    que l'ecart entre la base qu'elle retient et ce plancher : ce qui reste
    au plancher est ce que l'hypothese ne **suffit pas a acheter** (l'inclinaison
    du sous-espace, donc le bruit).

    Retours
    -------
    dict
        ``plancher`` (distance normalisee dans ``[0, 1]``), ``appariement``
        (permutation de projection retenue).
    """
    Appris = np.asarray(
        Z_appris.detach().cpu().numpy() if isinstance(Z_appris, Tensor) else Z_appris,
        dtype=np.float64,
    )
    vrais = np.asarray(Z_vrais, dtype=np.float64)
    k = vrais.shape[1]
    plancher: float | None = None
    meilleure_permutation: tuple[int, ...] = tuple(range(k))
    for permutation in itertools.permutations(range(k)):
        projet = np.linalg.lstsq(Appris, vrais[:, list(permutation)], rcond=None)[0]
        P = Appris @ projet
        distance = distance_appariement(P, vrais[:, list(permutation)])["distance"]
        if plancher is None or distance < plancher:
            plancher = distance
            meilleure_permutation = permutation
    return {
        "plancher": float(plancher if plancher is not None else 1.0),
        "appariement": meilleure_permutation,
    }


def mesurer_recouvrement(
    Z_appris: np.ndarray | Tensor, Z_vrais: np.ndarray
) -> dict[str, Any]:
    """Recouvrement entre latentes apprises et facteurs vrais.

    La mesure est une **matrice de correlation de rang** (Spearman) entre
    chaque latente apprise et chaque facteur vrai ; l'appariement retenu
    est la permutation qui **maximise le plus petit** des correlations
    absolues (enumeration exhaustive des ``k!`` permutations, ``k <= 3`` ;
    tie-break sur la somme). Un signe oppose (inversion d'un facteur) ne
    compte pas comme une erreur, une rotation si.

    Deux grandeurs en sont tirees :

    - ``recouvrement`` : la moyenne des correlations appariees — elle
      indique la qualite moyenne du rappel ;
    - ``recouvrement_minimal`` : la plus petite des correlations appariees
      — c'est la grandeur **discriminante**. Elle dit si *tous* les
      facteurs ont ete retrouves, et non seulement la plupart : une base
      qui n'en retrouve qu'un sur trois a une moyenne honorable et un
      minimum faible. La moyenne, prise seule, est trop generouse (la
      recherche de la meilleure permutation gonfle les correlations
      moyennes d'une base aleatoire) ; le minimum ne l'est pas.

    Ce recouvrement n'a pas de niveau zero evident — meme une base
    aleatoire peut obtenir une correlation appreciable. C'est pourquoi le
    niveau de chance est **mesure** (rotations du groupe orthogonal) et non
    suppose : voir ``temoigner_non_identifiabilite``.

    Retours
    -------
    dict
        ``matrice`` (matrice de correlation de rang ``(k, k)``),
        ``appariement`` (permutation retenue), ``recouvrement`` (moyenne des
        ``|rho|`` appariees), ``recouvrement_minimal`` (la plus petite),
        ``correlations_appariees``.
    """
    Appris = np.asarray(
        Z_appris.detach().cpu().numpy() if isinstance(Z_appris, Tensor) else Z_appris,
        dtype=np.float64,
    )
    vrais = np.asarray(Z_vrais, dtype=np.float64)
    k = Appris.shape[1]
    matrice = np.zeros((k, k), dtype=np.float64)
    for i in range(k):
        for j in range(k):
            matrice[i, j] = _correlation_rang(Appris[:, i], vrais[:, j])
    meilleure_permutation: tuple[int, ...] = tuple(range(k))
    meilleur_minimum = -np.inf
    meilleure_somme = -np.inf
    for permutation in itertools.permutations(range(k)):
        valeurs = [abs(matrice[i, permutation[i]]) for i in range(k)]
        minimum = min(valeurs)
        somme = sum(valeurs)
        if minimum > meilleur_minimum or (
            minimum == meilleur_minimum and somme > meilleure_somme
        ):
            meilleur_minimum = float(minimum)
            meilleure_somme = float(somme)
            meilleure_permutation = permutation
    appariees = [float(matrice[i, meilleure_permutation[i]]) for i in range(k)]
    return {
        "matrice": matrice,
        "appariement": meilleure_permutation,
        "recouvrement": float(np.mean(np.abs(appariees))),
        "recouvrement_minimal": float(min(abs(v) for v in appariees)),
        "correlations_appariees": appariees,
    }


# ---------------------------------------------------------------------------
# Temoin de non-identifiabilite
# ---------------------------------------------------------------------------


def _rotations_aleatoires(k: int, nombre: int, graine: int) -> list[np.ndarray]:
    """Rotations orthogonales aleatoires (groupe O(k))."""
    rng = np.random.default_rng(graine)
    rotations: list[np.ndarray] = []
    for _ in range(max(1, int(nombre))):
        Q, _ = np.linalg.qr(rng.normal(size=(k, k)))
        signes = np.sign(np.diag(Q))
        signes = np.where(signes == 0, 1.0, signes)
        rotations.append(Q * signes)
    return rotations


def temoigner_non_identifiabilite(
    Z: Tensor,
    D_rotee: Tensor,
    critere: str,
    graine: int = GRAINE_DEFAUT,
    X: Tensor | None = None,
    b: Tensor | None = None,
    Z_vrais: np.ndarray | None = None,
    nombre_rotations: int = ROTATIONS_TEMOIN_DEFAUT,
) -> dict[str, Any]:
    """Ce que valent des bases **egalement optimales** de l'objectif.

    Une rotation du groupe orthogonal ne change ni la reconstruction (le
    decodeur et son biais suivent la rotation) ni l'espace identifie. Si la
    valeur de l'objectif ne bouge pas, l'objectif **n'identifie pas** la
    base : le recouvrement, lui, varie sur l'intervalle mesure entre les
    rotations. Cet intervalle est le **niveau de chance** du recouvrement :
    c'est lui, et non un zero suppose, qui sert de reference.

    Retours
    -------
    dict
        ``valeur_initiale``, ``valeurs_rotations``,
        ``variation_relative`` (0 = objectif plat), ``recouvrements``
        (un par rotation), ``niveau_chance`` (moyenne),
        ``recouvrement_min``, ``recouvrement_max`` ; et, quand
        ``Z_vrais`` est fourni, la distribution des distances nulles
        (``distances``, ``distance_min``, ``distance_max``,
        ``distance_nulle_mediane``, ``distance_nulle_iqr``) qui sert a
        calculer ``z`` et ``p_chance`` dans le verdict.
    """
    k = int(Z.shape[1])
    Z_np = Z.detach().cpu().numpy()
    D_np = D_rotee.detach().cpu().numpy()
    initiale = _valeur_objectif(critere, Z, D_rotee, X, b)
    recouvrements: list[float] = []
    recouvrements_minimaux: list[float] = []
    distances: list[float] = []
    valeurs: list[float] = []
    for Q in _rotations_aleatoires(k, nombre_rotations, graine):
        Z_rot = torch.as_tensor(Z_np @ Q, dtype=Z.dtype)
        D_rot = torch.as_tensor(Q.T @ D_np, dtype=D_rotee.dtype)
        valeurs.append(_valeur_objectif(critere, Z_rot, D_rot, X, b))
        if Z_vrais is not None:
            mesure = mesurer_recouvrement(Z_rot, Z_vrais)
            recouvrements.append(mesure["recouvrement"])
            recouvrements_minimaux.append(mesure["recouvrement_minimal"])
            distances.append(distance_appariement(Z_rot, Z_vrais)["distance"])
    ecarts = [abs(v - initiale) for v in valeurs]
    denom = max(abs(initiale), 1e-12)
    return {
        "critere": critere,
        "valeur_initiale": float(initiale),
        "valeurs_rotations": [float(v) for v in valeurs],
        "variation_relative": float(max(ecarts) / denom) if ecarts else 0.0,
        "recouvrements": recouvrements,
        "recouvrements_minimaux": recouvrements_minimaux,
        "niveau_chance": float(np.mean(recouvrements)) if recouvrements else 0.0,
        "recouvrement_min": float(np.min(recouvrements)) if recouvrements else 0.0,
        "recouvrement_max": float(np.max(recouvrements)) if recouvrements else 0.0,
        "niveau_chance_minimal": (
            float(np.mean(recouvrements_minimaux)) if recouvrements_minimaux else 0.0
        ),
        "recouvrement_minimal_max": (
            float(np.max(recouvrements_minimaux)) if recouvrements_minimaux else 0.0
        ),
        "distances": distances,
        "distance_min": float(np.min(distances)) if distances else 0.0,
        "distance_max": float(np.max(distances)) if distances else 0.0,
        "distance_nulle_mediane": float(np.median(distances)) if distances else 0.0,
        "distance_nulle_iqr": (
            float(np.percentile(distances, 75) - np.percentile(distances, 25))
            if distances
            else 0.0
        ),
        "recouvrement_apres_rotation": (
            float(np.mean(recouvrements)) if recouvrements else None
        ),
    }


# ---------------------------------------------------------------------------
# Tableau de verdicts
# ---------------------------------------------------------------------------


def classer_verdict(
    variation_relative: float,
    z: float,
    gap_au_plancher: float,
    p_chance: float,
) -> str:
    """Verdict grade d'une hypothese, relatif a ses deux references.

    - l'objectif **plat** sous rotation (``variation_relative`` nulle)
      n'identifie rien, quel que soit le reste ;
    - sinon, l'hypothese **identifie** si sa base bat l'echelle du hasard
      (``z`` au-dela de ``SEUIL_Z_DEFAUT``), atteint le plancher du
      sous-espace (``gap_au_plancher`` sous ``SEUIL_GAP_DEFAUT``) et domine
      les bases aleatoires (``p_chance`` sous ``SEUIL_P_DEFAUT``) ;
    - sinon elle **n'identifie pas**.
    """
    if variation_relative <= SEUIL_VARIATION_DEFAUT:
        return "n'identifie pas (objectif plat)"
    if (
        z >= SEUIL_Z_DEFAUT
        and gap_au_plancher <= SEUIL_GAP_DEFAUT
        and p_chance <= SEUIL_P_DEFAUT
    ):
        return "identifie"
    return "n'identifie pas"


def _preparer_monde(
    monde: str,
    graine: int,
    n: int,
    p: int,
    k: int,
    epoques_autoencodeur: int,
    bruit: float,
) -> dict[str, Any]:
    """Un monde, une fois : le contexte que les quatre hypotheses partagent.

    Generation, entrainement de l'autoencodeur, blanchiment, transport du
    decodeur, puis un point de depart arbitraire (une rotation tiree au
    sort, fixe par la graine) que les quatre hypotheses partagent : la
    comparaison est controlee, et aucune hypothese ne herite de
    l'alignement heureux du poseur. L'autoencodeur n'est donc entraine
    **qu'une fois par monde** (pas une fois par hypothese).
    """
    donnees = GENERATEURS[monde](n=n, p=p, k=k, graine=graine, bruit=bruit)
    entraine = entrainer_autoencodeur(
        donnees.X, k=k, graine=graine, epoques=epoques_autoencodeur
    )
    Z_blanche, W = blanchir(entraine["Z0"])
    D_blanche, b_blanche = transporter_decodeur(
        entraine["modele"].D.detach(),
        W,
        entraine["Z0"],
        entraine["modele"].b_d.detach(),
    )
    Q0 = _rotations_aleatoires(k, 1, graine + 3)[0]
    Z_blanche = torch.as_tensor(
        Z_blanche.detach().cpu().numpy() @ Q0, dtype=torch.float32
    )
    D_blanche = torch.as_tensor(
        Q0.T @ D_blanche.detach().cpu().numpy(), dtype=torch.float32
    )
    return {
        "monde": monde,
        "donnees": donnees,
        "entraine": entraine,
        "Z_blanche": Z_blanche,
        "D_blanche": D_blanche,
        "b_blanche": b_blanche,
        "recouvrement_initial": mesurer_recouvrement(Z_blanche, donnees.Z_vrais),
    }


def _mesurer_critere(
    prepar: dict[str, Any],
    critere: str,
    graine: int,
    k: int,
    epoques_base: int,
    nombre_rotations: int,
) -> dict[str, Any]:
    """Un critere sur un monde deja prepare : la mesure complete d'une ligne."""
    monde = prepar["monde"]
    donnees = prepar["donnees"]
    entraine = prepar["entraine"]
    Z_blanche = prepar["Z_blanche"]
    D_blanche = prepar["D_blanche"]
    b_blanche = prepar["b_blanche"]

    X = torch.as_tensor(donnees.X, dtype=torch.float32)
    if critere == "aucune":
        resultat = {
            "Z": Z_blanche.detach().clone(),
            "D_rotee": D_blanche.detach().clone(),
            "perte_critere": _erreur_reconstruction(
                Z_blanche, D_blanche, b_blanche, X
            ),
            "historique": [],
        }
    else:
        resultat = optimiser_base(
            Z_blanche,
            D_blanche,
            critere,
            graine=graine + 1,
            epoques=epoques_base,
        )
    recouvrement = mesurer_recouvrement(resultat["Z"], donnees.Z_vrais)
    temoin = temoigner_non_identifiabilite(
        resultat["Z"],
        resultat["D_rotee"],
        critere,
        graine=graine + 2,
        X=X,
        b=b_blanche,
        Z_vrais=donnees.Z_vrais,
        nombre_rotations=nombre_rotations,
    )
    ecart = float(recouvrement["recouvrement"]) - float(temoin["niveau_chance"])
    ecart_minimal = float(recouvrement["recouvrement_minimal"]) - float(
        temoin["niveau_chance_minimal"]
    )
    distance = distance_appariement(resultat["Z"], donnees.Z_vrais)
    plancher = plancher_sous_espace(resultat["Z"], donnees.Z_vrais)

    # Le verdict est RELATIF, a deux references mesurees : l'echelle du
    # hasard (les bases aleatoires du sous-espace -> z, p_chance) et le
    # plancher (le meilleur choix de base du sous-espace -> gap).
    nulles = np.asarray(temoin["distances"], dtype=np.float64)
    distance_ret = float(distance["distance"])
    if nulles.size:
        p_chance = float((nulles < distance_ret).sum()) / float(nulles.size)
        mediane = float(np.median(nulles))
        iqr = float(np.percentile(nulles, 75) - np.percentile(nulles, 25))
        sigma = iqr / 1.349 if iqr > 1e-9 else float(np.std(nulles))
        z = (mediane - distance_ret) / sigma if sigma > 1e-9 else 0.0
    else:
        p_chance, mediane, iqr, z = 1.0, distance_ret, 0.0, 0.0
    variation = float(temoin["variation_relative"])
    if plancher["plancher"] < 1.0:
        gap_au_plancher = max(
            0.0, (distance_ret - plancher["plancher"]) / (1.0 - plancher["plancher"])
        )
    else:
        gap_au_plancher = 1.0
    verdict = classer_verdict(variation, z, gap_au_plancher, p_chance)

    return {
        "monde": monde,
        "critere": critere,
        "recouvrement": float(recouvrement["recouvrement"]),
        "recouvrement_minimal": float(recouvrement["recouvrement_minimal"]),
        "recouvrement_initial": float(prepar["recouvrement_initial"]["recouvrement"]),
        "matrice": recouvrement["matrice"],
        "appariement": recouvrement["appariement"],
        "correlations_appariees": recouvrement["correlations_appariees"],
        "distance": distance_ret,
        "plancher": float(plancher["plancher"]),
        "gap_au_plancher": gap_au_plancher,
        "z": z,
        "p_chance": p_chance,
        "distance_nulle_mediane": mediane,
        "distance_nulle_iqr": iqr,
        "niveau_chance": float(temoin["niveau_chance"]),
        "ecart_au_chance": ecart,
        "niveau_chance_minimal": float(temoin["niveau_chance_minimal"]),
        "ecart_au_chance_minimal": ecart_minimal,
        "recouvrement_min": float(temoin["recouvrement_min"]),
        "recouvrement_max": float(temoin["recouvrement_max"]),
        "recouvrement_minimal_max": float(temoin["recouvrement_minimal_max"]),
        "distance_min": float(temoin["distance_min"]),
        "distance_max": float(temoin["distance_max"]),
        "perte_reconstruction": entraine["perte"],
        "variation_relative": variation,
        "hypothese_naturelle": MONDE_NATUREL.get(monde, ""),
        "verdict": verdict,
        "identifie": verdict == "identifie",
    }


def tableau_verdicts(
    graine: int = GRAINE_DEFAUT,
    n: int = NOMBRE_ECHANTILLONS_DEFAUT,
    p: int = NOMBRE_OBSERVATIONS_DEFAUT,
    k: int = NOMBRE_LATENTS_DEFAUT,
    epoques_autoencodeur: int = EPOQUES_AUTOCODEUR_DEFAUT,
    epoques_base: int = EPOQUES_BASE_DEFAUT,
    nombre_rotations: int = ROTATIONS_TEMOIN_DEFAUT,
    bruit: float = NIVEAU_BRUIT_DEFAUT,
    mondes: Sequence[str] = ("sparse", "multimodal", "temporel"),
) -> list[dict[str, Any]]:
    """Le tableau de verdicts : trois mondes, quatre hypotheses.

    Une ligne par couple (monde, hypothese). Le contexte d'un monde
    (autoencodeur, blanchiment, point de depart) est prepare **une fois**
    par monde, puis chaque hypothese y est mesuree. Colonnes clefs :

    - ``z`` / ``p_chance`` : de combien la base retenue bat l'echelle du
      hasard (les bases aleatoires du sous-espace) ;
    - ``gap_au_plancher`` : l'ecart restant au meilleur choix de base du
      sous-espace — ce que l'hypothese ne **suffit pas a acheter** ;
    - ``variation_relative`` : 0 quand l'objectif est **plat** ;
    - ``verdict`` : ``identifie`` / ``n'identifie pas``.

    Retours
    -------
    list[dict]
        Une ligne par couple (monde, hypothese), dans l'ordre des mondes
        puis des hypotheses.
    """
    lignes: list[dict[str, Any]] = []
    for monde in mondes:
        prepar = _preparer_monde(
            monde,
            graine=graine,
            n=n,
            p=p,
            k=k,
            epoques_autoencodeur=epoques_autoencodeur,
            bruit=bruit,
        )
        for critere in CRITERES:
            lignes.append(
                _mesurer_critere(
                    prepar,
                    critere,
                    graine=graine,
                    k=k,
                    epoques_base=epoques_base,
                    nombre_rotations=nombre_rotations,
                )
            )
    return lignes


def tableau_verdicts_multi_graines(
    graines: Sequence[int] = (GRAINE_DEFAUT, GRAINE_DEFAUT + 1, GRAINE_DEFAUT + 2),
    **parametres: Any,
) -> list[dict[str, Any]]:
    """Le tableau de verdicts agrege sur plusieurs graines.

    Un verdict **binaire** pose sur une seule graine n'est pas robuste : la
    separation est franche sur la plupart des tirages, mais certaines
    paires (monde, hypothese) atterrissent parfois du bon cote par
    hasard. L'agregation par **mediane** sur les graines rend la lecture
    stable, et le verdict d'ensemble applique au meme classifieur que la
    ligne unitaire (:func:`classer_verdict`), sur les valeurs medianes.

    Retours
    -------
    list[dict]
        Une ligne par couple (monde, hypothese), aux **medianes** des
        graines, completees par ``taux_reussite`` (part des graines dont le
        verdict unitaire est ``identifie``) et ``verdicts_par_graine``.
    """
    toutes: list[dict[str, Any]] = []
    for graine in graines:
        toutes.extend(tableau_verdicts(graine=graine, **parametres))
    agregees: list[dict[str, Any]] = []
    for monde in dict.fromkeys(ligne["monde"] for ligne in toutes):
        for critere in CRITERES:
            lignes = [
                ligne
                for ligne in toutes
                if ligne["monde"] == monde and ligne["critere"] == critere
            ]
            if not lignes:
                continue
            medianes = {
                cle: float(np.median([float(ligne[cle]) for ligne in lignes]))
                for cle in (
                    "recouvrement",
                    "recouvrement_minimal",
                    "distance",
                    "plancher",
                    "gap_au_plancher",
                    "z",
                    "p_chance",
                    "distance_nulle_mediane",
                    "distance_max",
                    "niveau_chance",
                    "ecart_au_chance",
                    "ecart_au_chance_minimal",
                    "variation_relative",
                )
            }
            taux = sum(1 for ligne in lignes if ligne["identifie"]) / len(lignes)
            verdict = classer_verdict(
                medianes["variation_relative"],
                medianes["z"],
                medianes["gap_au_plancher"],
                medianes["p_chance"],
            )
            agregees.append(
                {
                    "monde": monde,
                    "critere": critere,
                    **medianes,
                    "taux_reussite": taux,
                    "nombre_graines": len(lignes),
                    "verdicts_par_graine": [ligne["verdict"] for ligne in lignes],
                    "hypothese_naturelle": MONDE_NATUREL.get(monde, ""),
                    "verdict": verdict,
                    "identifie": verdict == "identifie",
                }
            )
    return agregees


def resume_tableau(lignes: Iterable[dict[str, Any]]) -> list[dict[str, Any]]:
    """Version tabulaire compacte du tableau de verdicts."""
    return [
        {
            "monde": ligne["monde"],
            "critere": ligne["critere"],
            "recouvrement": round(float(ligne["recouvrement"]), 4),
            "recouvrement_minimal": round(float(ligne["recouvrement_minimal"]), 4),
            "distance": round(float(ligne["distance"]), 4),
            "plancher": round(float(ligne["plancher"]), 4),
            "gap_au_plancher": round(float(ligne["gap_au_plancher"]), 4),
            "z": round(float(ligne["z"]), 2),
            "p_chance": round(float(ligne["p_chance"]), 3),
            "distance_nulle_mediane": round(float(ligne["distance_nulle_mediane"]), 4),
            "distance_max": round(float(ligne["distance_max"]), 4),
            "niveau_chance": round(float(ligne["niveau_chance"]), 4),
            "ecart_au_chance": round(float(ligne["ecart_au_chance"]), 4),
            "ecart_au_chance_minimal": round(
                float(ligne["ecart_au_chance_minimal"]), 4
            ),
            "variation_relative": round(float(ligne["variation_relative"]), 6),
            "verdict": ligne["verdict"],
            "identifie": bool(ligne["identifie"]),
            "hypothese_naturelle": ligne["hypothese_naturelle"],
        }
        for ligne in lignes
    ]
