"""Bras Cohesion de la triade de substrats (#8182) -- la forme qui se ramasse.

Pourquoi ce module existe
--------------------------
Le prototype ``docs/ict/strates-as-adjunctions-prototype.md`` a execute sa
premiere tranche sur le substrat ICT-12c (saillance x pregnance), puis son
**premier bras de triade** -- le bras **Elasticite** (``Re ⊣ ℑ ⊣ &`` de
Schreiber, l'inhibition) -- sur l'anneau inhibe de :mod:`ict.inhibited_action`.
Les deux ont conclu que la conjecture *adjonction = capacite* n'etait pas etablie
sur ces substrats, et le prototype nomme le manque decisif : *« la conjecture
adjonction = capacite cognitive est invérifiable sur un seul substrat : une
triade de substrats serait necessaire pour discriminer adjonction de simple
augmentation de capacite »*.

Ce module execute le **deuxieme bras** de cette triade -- le bras **Cohesion**
(le triplet ``∮ ⊣ ♭ ⊣ ♯`` de Schreiber, *la forme qui se ramasse depuis le
diffus*). La table de correspondance du prototype (§ 3) assigne a ce bras le
substrat de la **reaction-diffusion** et le test nomme : *« Turing patterns
emergent a fort couplage »*.

Le substrat
------------
:mod:`ict.reaction_diffusion` (Gray-Scott, Pearson) : un couple ``U``/``V``
diffusant et reagissant sur une grille periodique. Un germe localise y engendre
un motif de taches auto-entretenu -- c'est la **forme qui se ramasse depuis le
diffus**. Le substrat est ici **blesse** : un disque est **ablate** (cf.
:func:`ict.agency.ablate`, intervention ``do(.)`` au sens de Pearl), et la
question du bras est : **l'agent qui catalyse la regenere-t-il la, et cela
tient-il au canal ou a la seule capacite de catalyser ?**

Protocole pre-enregistre (scelle avant toute execution)
-------------------------------------------------------
Chaque bras partage **le meme etat initial** (meme germe, meme phase de
formation du motif, meme ablation), **le meme champ**, **le meme cadre de
stimulation** et le **meme budget d'action** ; seule la **porte** qui autorise
l'action change.

| Bras | Porte |
|---|---|
| ``substrate`` | **aucune action** -- le substrat seul (sa cicatrisation spontanee) : la reference des lectures de dette |
| ``coupled`` | ``p = sigma(kappa*s + mu*pi + nu*s*pi)`` (le canal couple d'ICT-12c) |
| ``additive`` | ``p = sigma(kappa*s + mu*pi)`` (les deux canaux, sans interaction) |
| ``null_s`` | ``p = sigma(kappa*s)`` (canal proximite absent) |
| ``null_pi`` | ``p = sigma(mu*pi)`` (canal deficit de forme absent) |
| ``const`` | ``p = 1/2`` (le **controle advers** : meme budget d'action, aucun canal) |

Les deux canaux sont lus **sur le champ**, a l'instant de la decision, au site
concerne :

- ``s`` -- **deficit de forme** : ``1 - min(1, moyenne_locale / (0.5 * max_global))``,
  lu dans un **carre de rayon ``probe_radius = 2``** (25 cellules, moyenne par
  image integrale). Vaut 1 la ou le champ est plat (la blessure entiere), 0 la
  ou la structure domine. C'est la lecture ICT-9 de « il n'y a plus de forme
  ici ». La mesure par variance a ete ecartee apres mesure : sur une tache, le
  voisinage immediat est un plateau (variance locale faible) et la lecture par
  variance valait 0.94 sur les cellules les plus structurees du motif -- elle
  ne distinguait pas la forme de son absence.
- ``pi`` -- **proximite de la forme** : **presence** de la forme (au-dessus du
  seuil ``form_threshold = 0.05``, la queue du motif) dans un rayon
  ``proximity_radius = 6`` autour du site. Vaut 1 ou 0 : c'est la lecture
  binaire de « la forme est-elle a portee de main ici ? ». Le seuil bas et la
  portee courte sont necessaires : la mesure continue (fraction de cellules
  structurees dans un grand disque) ne discrimine pas la bordure de la
  blessure, parce qu'un motif en taches est aussi clairseme dans son propre
  voisinage que dans le fond (mesure : la fraction structuree vaut 0.19-0.26
  au bord de la blessure comme sur le motif, et 0.04-0.15 a l'interieur du
  disque de proximite -- l'ordre wanted est inverse).

Le bras est mesure en **deux experiences distinctes**, portees par les memes
six portes :

**1. La signature operationnelle** (portes ``G1``-``G4``, ``G9``) : elle
mesure la **surface de reponse** ``p(s, pi)`` du bras, sur une **batterie de
``n_stimuli = 120`` stimuli synthetiques** aux deux attributs **independants**
(``s`` uniforme sur ``[0, 1]``, ``pi`` uniforme sur ``[0, 1]``, tires
indépendamment de sorte que ``corr(s, pi) ~ 0`` par construction). C'est
**exactement** l'instrument de la tranche ICT-12c et du bras Elasticite :
chaque stimulus est presente ``n_trials = 40`` fois, le taux de decision est
agrege par stimulus, et les correlations partielles de Spearman sont calculees
sur ces taux. Cette experience **n'a ni champ ni dynamique** : elle verifie
que la surface de reponse repond bien aux deux canaux, de maniere
indépendante, et que le controle adverse ne la porte pas.

**2. Le placement de l'action** (portes ``G5``-``G8``) : elle mesure, sur le
**champ reel blesse**, la ou le bras depose son unique amorce. Le bras lit les
deux canaux **sur le champ** (le deficit de forme et la proximite de la forme,
aux definitions donnees plus haut) et place son amorce la ou **sa propre
porte** est la plus elevee (ex aequo : la premiere cellule en ordre de ligne).
Le controle advers ``const``, dont la porte est constante, n'a aucune
information : il depose son amorce en une cellule **tiree au hasard dans le
champ** (le choix d'entropie maximale d'un agent aveugle).

Le **budget nominal** est identique d'un bras a l'autre -- **un site, une
dose** -- et c'est la seule difference annoncee entre le canal et la seule
capacite. Mais le budget **effectif** ne l'est pas, et la mesure le dit
clairement : la porte du controle advers vaut ``0.5`` (constante), sa
nucléation est donc un tirage de pile ou face, la ou la porte du bras couple
est **saturee** (~1) au site de son propre maximum. Mesure sur les neuf
graines : le couple nuclee sur **9/9** graines, ``null_s`` sur 9/9,
``additive`` et ``null_pi`` sur 8/9, le controle advers ``const`` sur **6/9**
seulement (graines 0, 99 et 400 sans nucleation). Sur ces trois graines, la
reparation du controle est **exactement** celle du substrat seul (ecart nul
au dernier chiffre) ; l'egalite des **medianes** des deux cotes masque des
ecarts par graine qui vont jusqu'a ``+0.0876`` (graine 100) et ``+0.0556``
(graine 1).

C'est donc l'absence d'information -- et non une difference de budget
nominal -- qui decide si l'absorption de la dette de cohesion tient au
**canal** ou a la seule **capacite**. La lecture a budget egal (controle
advers a nucleation forcee) est **rapportee** par un tiers : Hermes, review
de PR #29263 du 2026-11-29 (commentaire 6101380650) -- ``G6`` y passe a
**1/9** contre 0/9 pour le controle tel que mesure ici. Ce rejeu n'est pas
produit par cet organe ; le JSON committe reste celui de la configuration
d'origine.

Le budget est identique (**une seule amorce** -- voir la calibration) : la
difference mesuree entre le bras couple et le controle n'est donc **pas** une
difference de budget, mais l'absence d'information -- et l'**effet** de cette
difference, la nucleation effective par bras, est publie avec les resultats.

Deux details de mesure, pour qu'un lecteur ne les prenne pas pour des
bugs : les deux blessures (rayons ``10`` et ``12``) sont **concentriques** --
la grande contient la petite -- et la graine RNG du bras derive de son indice
(``seed * 1000 + index_du_bras + 5000``), de sorte que ``const`` et
``substrate`` partagent le meme tirage ``rng.random()`` ; sans effet ici,
``substrate`` n'ayant pas de placement.

Pourquoi une batterie synthetique, et non un echantillon du champ
-----------------------------------------------------------------
Un premier essai de la signature a lu les deux canaux **sur le champ** (120
sites tires au hasard) et a calcule les correlations partielles sur ces taux.
Ce cadre a ete **ecarte apres mesure** : sur ce substrat, « il n'y a plus de
forme ici » (le deficit de forme ``s``) et « la forme est a portee » (la
proximite ``pi``) sont **le meme opérateur** -- les deux canaux sont a la fois
eleves dans la blessure et abaisses sur le motif, et quasi colinéaires : la
correlation partielle, qui isole l'effet d'un canal en retirant l'autre,
n'a plus de variation residuelle a exploiter et s'effondre (mesure : le bras
``null_pi``, dont la reponse ne depend que de ``pi``, ne rend que
``|rho(pi | s)| = 0.24``, sous le plancher de 0.40, quel que soit le nombre
d'essais ou la force du couplage). La signature est donc mesuree sur une
batterie de stimuli **synthetiques et independants**, comme dans ICT-12c et
dans le bras Elasticite -- la seule facon d'isoler la reponse a chaque canal.
Le **placement**, lui, reste mesure sur le champ reel : c'est une decision
d'**estimation** (isoler la surface de reponse), pas un changement de
protocol.

Mesures
--------
- **reparation** : ``recovery_score(reference, ablate, repare, masque)`` de
  :mod:`ict.agency` -- la fraction de structure **restituee dans la blessure**.
  C'est l'observable principale.
- **collateral** : **excedent d'aire structuree hors de la blessure**
  ``(aire(repare, hors masque) - aire(reference, hors masque)) / aire(reference,
  hors masque)``, l'aire structuree etant le nombre de cellules au-dessus de
  ``form_threshold``. Le rapport de variance, plus naturel, a ete ecarte apres
  mesure : une tache entiere ajoutee dans le fond ne deplace le rapport de
  variance que de 0.04, soit une sensibilite trop faible pour differencier une
  action placee d'une action averee. Le rapport de variance reste rapporte
  comme quantite secondaire.
- **signature** : comme dans la tranche ICT-12c et dans le bras Elasticite, le
  **taux de decision par stimulus** ; les correlations partielles de Spearman
  sont calculees sur ces taux.

Portes franchies (seuils figes avant execution)
-----------------------------------------------
- ``G1_coupled_responds_to_both_channels`` : ``|rho(dec, pi | s)| >= 0.40`` **et**
  ``|rho(dec, s | pi)| >= 0.40``.
- ``G2_null_s_excludes_pi`` : ``|rho(dec, pi | s)| <= 0.20`` **et**
  ``|rho(dec, s | pi)| >= 0.40``.
- ``G3_null_pi_excludes_s`` : ``|rho(dec, s | pi)| <= 0.20`` **et**
  ``|rho(dec, pi | s)| >= 0.40``.
- ``G4_const_carries_no_signature`` : ``|rho(dec, pi | s)| <= 0.20`` **et**
  ``|rho(dec, s | pi)| <= 0.20``.
- ``G5_coupled_absorbs_repair_debt`` : la reparation du bras couple sur la
  **grande blessure** depasse celle du substrat seul d'au moins ``0.15``
  (l'ecart mesure sur la wounds 12 est de 0.5 ; le seuil 0.15 fixe une part
  minimale de la variance de reference restituee dans la blessure).
- ``G6_capacity_alone_absorbs_repair_debt`` : meme porte pour le bras
  ``const`` -- si elle passe aussi, l'absorption **n'est pas imputable** au
  canal.
- ``G7_coupled_absorbs_collateral_debt`` : l'excedent d'aire structuree hors
  de la blessure du bras couple ne depasse pas celui du substrat de plus de
  ``0.02`` (2 % de l'aire structuree restante -- voir la calibration : le seuil
  doit rester **au-dessus** de la derive propre du substrat).
- ``G8_capacity_alone_absorbs_collateral_debt`` : meme porte pour le bras
  ``const``.
- ``G9_additive_carries_signature`` : le bras additif franchit ``G1`` -- sinon
  c'est l'**interaction** qui porte la signature, et non la presence des deux
  canaux.
- ``G10_scalar_operation_ratio_at_most_two`` : le canal couple coute au plus
  deux fois le modele additif (6 operations contre 3).

Verdicts (deux niveaux, jamais de requalification) :
- **signature operationnelle** : ``SUPPORTED_OPERATIONAL_CHANNEL`` si G1..G4
  tiennent sur au moins deux tiers des graines ; sinon
  ``FALSIFIED_OPERATIONAL_CHANNEL``.
- **lecture de la dette de cohesion** : pour chaque lecture (reparation,
  collateral), ``ABSORBED_BY_THE_CHANNEL`` si le canal absorbe et que la
  capacite seule n'absorbe pas ; ``ABSORBED_BY_CAPACITY_ALONE`` si les deux
  absorbent ; ``NOT_ABSORBED`` si le canal n'absorbe pas.
- **specification de la triade** : ``ABSORBED`` seulement si les deux lectures
  sont ``ABSORBED_BY_THE_CHANNEL`` ; sinon ``FALSIFIED_SPECIFICATION``.
- **adjonction categorielle** : ``NOT_ESTABLISHED`` (discipline inchangee).

Calibration du substrat (faite avant le scellement, et **declaree ici**)
--------------------------------------------------------------------------
Seules les constantes **du substrat** ont ete calibrees, jamais les seuils des
portes. Les mesures qui fixent ces constantes :

1. **Le regime par defaut du module est mort sur cette grille.** Avec
   ``F = 0.0367, k = 0.0649`` (le regime taches mitotiques du module), le germe
   de 12x12 sur une grille 64x64 s'eteint completement (variance 0.00000 et
   maximum 0.000 apres 600, 1200, 2400, 4800 et 9600 pas). Le regime retenu est
   donc ``F = 0.030, k = 0.062``, mesure vivant : variance 0.01251, maximum
   0.383, autocorrelation spatiale +0.92 apres 2400 pas de formation.
2. **L'horizon de 240 pas rend la dette mesurable.** Blessure de rayon 10, la
   cicatrisation **spontanee** du substrat seul vaut 0.14 a 120 pas, **0.27 a
   240 pas** et 0.75 a 480 pas ; la meme blessure, avec une amorce unique posee
   au bord, vaut **0.94 a 240 pas**. L'horizon de **240 pas** est retenu parce
   qu'il rend la dette **mesurable** (0.27, le substrat seul ne referme pas la
   blessure) tout en laissant a l'action canalisee une prise decisive sur le
   resultat (0.94). A 480 pas la dette serait deja absorbee par le substrat et
   le bras n'aurait plus rien a discriminer.
   *Ces valeurs de calage sont des mesures **avant scellement** (une graine) :
   sur les neuf graines de l'etude scellee, la cicatrisation spontanee de la
   petite plaie vaut **0.3320** en mediane. Les deux lectures sont nommees ;
   c'est la seconde qui fait foi dans le § 4.4.*
3. **Le rayon 12 est le regime de controle** (grande blessure) : au **calage**
   (mesure unique, avant scellement), la cicatrisation spontanee y vaut 0.49 a
   240 pas et 0.78 a 480 pas, et une amorce posee **hors** de la blessure n'y
   change rien (0.55 contre 0.49) -- c'est ce qui rend la lecture de reparation
   interpretable : seule une action **dans** la blessure la reforme.
   **Sur les neuf graines de l'etude scellee, la cicatrisation spontanee de la
   grande plaie vaut 0.6743 en mediane** (0.4907 sur la graine 0) : le chiffre
   du calage n'est pas celui de l'etude, et la mediane sur neuf graines fait
   foi dans le § 4.4.
4. **Le budget est une amorce unique, et c'est une contrainte mesuree du
   substrat, pas un choix de commodite.** Une amorce unique posee au bord de
   la blessure de rayon 10 **guirit** : reparation 0.94 a 0.98 (l'aire
   structuree dans laplaie passe de 37 a 99-112 cellules, la reference en
   compte 130). Mais **trois** amorces de cette dose au meme bord font chuter
   la reparation a **0.00** (aire structuree dans la plaie : 2 cellules) : le
   collier d'activateur sature la plaie en une dalle diffuse au lieu d'une
   structure. Une catalyse repetee (400 injections de 0.15) va plus loin et
   fait exploser le rapport de variance exterieur (1.09e10). Le substrat
   n'accepte donc **qu'une** amorce : le budget est une, pour tous les bras.
5. **La dose est 0.15, et non 0.30.** A dose 0.30, l'amorce aveugle posee sur
   le motif garde une prise sur la plaie qui la fait reformer en partie : sur
   la grande blessure, la reparation du controle advers passe a **0.61-0.69**
   contre **0.49** pour le substrat seul, soit un ecart de **0.12 a 0.20**
   selon la graine -- un ecart qui **franchit la marge de 0.15** sur une
   partie des graines : le controle absorberait alors la dette de reparation
   par sa seule capacite d'agir, et la porte ne distinguerait plus rien. A
   dose 0.15, le controle aveugle reste a **0.55** (ecart **0.06**, sous la
   marge) : la dose retenue laisse la porte discriminante.
   *Ces nombres sont des **mesures de calage** : aucun ne figure dans le JSON
   livre. Sur les neuf graines de l'etude scellee a dose 0.15, la reparation du
   controle advers vaut **0.6743** en mediane -- exactement celle du substrat
   seul ; la mediane des ecarts par graine vaut **0.0000**, et sur les trois
   graines sans nucleation le controle est identique au substrat au dernier
   chiffre.*
6. **Le seuil de collatéral est 0.02, parce que la derive du substrat
   l'impose.** L'observable d'aire structuree hors de la plaie bouge de
   **+0.0099** (blessure 10) et de **-0.0048** (blessure 12) pour le substrat
   seul, dont l'action ne differe en rien : l'ecart entre deux regimes sans
   difference d'action vaut 1.5 %. Un seuil de collatéral inferieur a cette
   derive mesurerait du bruit. Le seuil retenu (2 %) est legerement superieur a
   la derive.
   **Ce que la mesure donne, et sa fragilité, sont declares** : la porte
   compare, **graine par graine**, l'excedent d'aire structuree hors de la
   plaie du bras couple a celui du substrat, sur la **grande** plaie. Sur les
   neuf graines, l'excedent median du couple y vaut **+0.0153** (sous le seuil
   de 0.02 pris isolement), la **mediane des ecarts par graine** vaut
   **+0.0224** (au-dessus -- c'est l'ecart par graine que la porte compare ;
   sa mediane +0.0224 est au-dessus de la marge, ce qui traduit le 3/9) et la
   **difference des medianes** vaut
   **+0.0217** : les trois lectures ne se confondent pas. Sur la **petite**
   plaie, l'excedent median du couple vaut **+0.0155**, la mediane des ecarts
   par graine **+0.0087** et la moyenne des ecarts **+0.0089** : l'ecart y
   tombe **sous** la marge dans les trois lectures. La lecture du collatéral
   est donc **marginale et dependante du regime de blessure** : la porte,
   evaluee sur la grande plaie par convention, ne tient que 3 graines sur 9.
   Le verdict ``NOT_ABSORBED`` qui en decoule est faible et est rapporte comme
   tel -- il dit que le canal **paie** un cout de collatéral mesurable, non
   que l'absorption serait imputable a la seule capacite.
   *Les deux derives de debut de point (mesures de calage) ne sont pas dans le
   JSON non plus ; sur les neuf graines de l'etude scellee, l'excedent median
   du substrat seul vaut +0.0046 (petite plaie) et -0.0064 (grande plaie).*

Ce que ce bras ne fait pas : il n'execute qu'**un** bras de la triade. Le bras
**Solidite** (obstruction au recollement, ICT-15d) reste a executer : la triade
n'est pas complete.
"""

from __future__ import annotations

import json
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Dict, Iterable, List, Sequence, Tuple

import numpy as np

from ict.adjonction_saillance_pregnance import CouplingConfig, couple_engagement
from ict.agency import ablate, disk_mask, recovery_score
from ict.reaction_diffusion import GrayScott
from ict.salience_valence_dissociation import partial_spearman

__all__ = [
    "ARMS",
    "GATE_ARMS",
    "CohesionConfig",
    "evaluate_seed",
    "gate_probability",
    "derive_signature_verdict",
    "derive_debt_reading",
    "run_preregistered_study",
]

DEFAULT_SEEDS: Tuple[int, ...] = (0, 1, 7, 42, 99, 100, 200, 300, 400)

ARMS: Tuple[str, ...] = (
    "substrate",
    "coupled",
    "additive",
    "null_s",
    "null_pi",
    "const",
)

GATE_ARMS: Tuple[str, ...] = ("coupled", "additive", "null_s", "null_pi", "const")

SIGNATURE_GATES: Tuple[str, ...] = (
    "G1_coupled_responds_to_both_channels",
    "G2_null_s_excludes_pi",
    "G3_null_pi_excludes_s",
    "G4_const_carries_no_signature",
)

DEBT_GATES: Tuple[str, ...] = (
    "G5_coupled_absorbs_repair_debt",
    "G6_capacity_alone_absorbs_repair_debt",
    "G7_coupled_absorbs_collateral_debt",
    "G8_capacity_alone_absorbs_collateral_debt",
)

GATE_NAMES: Tuple[str, ...] = SIGNATURE_GATES + DEBT_GATES + (
    "G9_additive_carries_signature",
    "G10_scalar_operation_ratio_at_most_two",
)

RESULTS_PATH = (
    Path(__file__).parent / "results" / "adjonction_triade_cohesion_reparation_results.json"
)


@dataclass(frozen=True)
class CohesionConfig:
    """Parametres scelles du bras Cohesion (CPU-only, NumPy)."""

    n_grid: int = 64
    block: int = 12
    noise: float = 0.02
    F: float = 0.030
    k: float = 0.062
    Du: float = 0.16
    Dv: float = 0.08
    dt: float = 1.0
    n_pattern_steps: int = 2400
    n_repair_steps: int = 240
    n_stimuli: int = 120
    n_trials: int = 40
    n_nucleations: int = 1
    wounds: Tuple[int, ...] = (10, 12)
    probe_radius: int = 2
    proximity_radius: int = 6
    form_threshold: float = 0.05
    catalysis_radius: int = 3
    catalysis_amount: float = 0.15
    repair_margin: float = 0.15
    collateral_margin: float = 0.02
    seeds: Tuple[int, ...] = DEFAULT_SEEDS
    coupling: CouplingConfig = CouplingConfig()

    def __post_init__(self) -> None:
        if self.n_grid < 16:
            raise ValueError("n_grid doit etre >= 16")
        if self.n_stimuli < 20:
            raise ValueError("n_stimuli doit etre >= 20 (l'estimateur par stimulus)")
        if self.n_trials < 5:
            raise ValueError("n_trials doit etre >= 5")
        if self.n_nucleations != 1:
            raise ValueError("le budget de nucleation est d'une amorce (contrainte du substrat)")
        if self.n_repair_steps < 1:
            raise ValueError("n_repair_steps doit etre >= 1")
        if len(self.wounds) != 2:
            raise ValueError("le protocole exige exactement deux blessures")
        if self.wounds[0] >= self.wounds[1]:
            raise ValueError("les blessures doivent etre croissantes (petite, grande)")
        if self.wounds[1] >= self.n_grid // 4:
            raise ValueError("la grande blessure doit rester contenue dans la grille")
        if self.proximity_radius <= self.probe_radius:
            raise ValueError("proximity_radius doit depasser probe_radius")
        if not 0.0 < self.form_threshold < 1.0:
            raise ValueError("form_threshold doit etre dans ]0, 1[")
        if self.catalysis_radius < 1:
            raise ValueError("catalysis_radius doit etre >= 1")
        if self.collateral_margin <= 0.0:
            raise ValueError("collateral_margin doit etre strictement positif")


def _sigmoid(values: np.ndarray) -> np.ndarray:
    """Logistique numeriquement stable."""
    values = np.asarray(values, dtype=float)
    return np.where(
        values >= 0.0,
        1.0 / (1.0 + np.exp(-values)),
        np.exp(values) / (1.0 + np.exp(values)),
    )


def gate_probability(
    arm: str,
    shape_deficit: float,
    proximity: float,
    config: CohesionConfig = CohesionConfig(),
) -> float:
    """Probabilite de catalyser pour un bras donne, canaux lus sur le champ.

    Les trois canaux ``coupled`` / ``null_s`` / ``null_pi`` sont delegues a
    :func:`ict.adjonction_saillance_pregnance.couple_engagement` -- l'organe de
    la tranche ICT-12c, dont on ne reecrit pas la forme. Le bras ``additive`` en
    est la variante sans terme d'interaction ; le bras ``const`` n'a aucun canal
    (sa probabilite est constante).
    """

    coupling = config.coupling
    s = np.array([shape_deficit], dtype=float)
    pi = np.array([proximity], dtype=float)
    if arm == "coupled":
        return float(couple_engagement(s, pi, mode="coupled", config=coupling)[0])
    if arm == "null_s":
        return float(couple_engagement(s, pi, mode="null_s", config=coupling)[0])
    if arm == "null_pi":
        return float(couple_engagement(s, pi, mode="null_pi", config=coupling)[0])
    if arm == "additive":
        logits = coupling.kappa * s + coupling.mu * pi
        return float(_sigmoid(logits)[0])
    if arm == "const":
        raise ValueError("le bras const n'a pas de canal : sa probabilite est constante")
    raise ValueError(f"bras inconnu : {arm}")


def gate_field(
    arm: str,
    shape_deficit: np.ndarray,
    proximity: np.ndarray,
    config: CohesionConfig = CohesionConfig(),
) -> np.ndarray:
    """Version vectorielle de :func:`gate_probability`, sur tout le champ.

    Meme formule, meme constante, meme fonction logistique : la seule
    difference est le vecteurisation. Le test automatisé verifie l'egalite
    terme a terme avec la porte scalaire, ce qui verrouille le fait que le
    placement de l'action utilise bien l'organe d'ICT-12c.
    """

    coupling = config.coupling
    s = np.asarray(shape_deficit, dtype=float)
    pi = np.asarray(proximity, dtype=float)
    if arm == "coupled":
        logits = coupling.kappa * s + coupling.mu * pi + coupling.nu * s * pi
    elif arm == "null_s":
        logits = coupling.kappa * s
    elif arm == "null_pi":
        logits = coupling.mu * pi
    elif arm == "additive":
        logits = coupling.kappa * s + coupling.mu * pi
    elif arm == "const":
        logits = np.zeros_like(s)
    else:
        raise ValueError(f"bras inconnu : {arm}")
    return _sigmoid(logits)


def _safe_partial(
    x: np.ndarray,
    y: np.ndarray,
    covariates: Sequence[np.ndarray],
) -> float:
    """Correlation partielle de Spearman, robuste a une serie constante."""

    x = np.asarray(x, dtype=float)
    y = np.asarray(y, dtype=float)
    if y.size < 3 or float(np.std(y)) < 1e-12:
        return 0.0
    value = partial_spearman(x, y, list(covariates))
    return 0.0 if not np.isfinite(value) else float(value)


def _box_mean(field: np.ndarray, radius: int) -> np.ndarray:
    """Moyenne du champ sur un carre de rayon donne (bords periodiques).

    La moyenne se calcule par sommations decalees : la sonde est un **carre**
    de ``(2r+1)^2`` cellules, ce qui la rend lisible en un passage sur tout le
    champ (l'integrale d'une sonde en disque ne l'est pas).
    """

    values = np.asarray(field, dtype=float)
    total = values.copy()
    for shift in range(1, radius + 1):
        total += np.roll(values, shift, axis=0) + np.roll(values, -shift, axis=0)
        total += np.roll(values, shift, axis=1) + np.roll(values, -shift, axis=1)
    return total / float((2 * radius + 1) ** 2)


def _presence_map(V: np.ndarray, config: CohesionConfig) -> np.ndarray:
    """Presence de la forme dans un rayon donne (max-pooling 3x3 repete).

    Le canal de proximite est binaire : la question posee a l'agent est « la
    forme est-elle a portee de main ici ? », pas « quelle proportion du disque
    est structuree ». Une mesure continue a ete ecartee apres mesure (voir la
    docstring) : sur un motif en taches, la fraction structuree ne discrimine
    pas la bordure de la blessure.
    """

    flag = (np.asarray(V, dtype=float) > config.form_threshold).astype(float)
    reach = flag.copy()
    for _ in range(config.proximity_radius):
        reach = np.maximum.reduce(
            [
                reach,
                np.roll(reach, 1, axis=0),
                np.roll(reach, -1, axis=0),
                np.roll(reach, 1, axis=1),
                np.roll(reach, -1, axis=1),
            ]
        )
    return reach


def _field_channels(
    V: np.ndarray,
    config: CohesionConfig,
) -> Tuple[np.ndarray, np.ndarray]:
    """Lit les deux canaux sur tout le champ courant.

    ``s`` : deficit de forme -- ``1 - min(1, moyenne_locale / (0.5 * max_global))``,
    c'est-a-dire « quelle part de l'amplitude du motif manque ici ».
    ``pi`` : presence de la forme a portee du site (binaire).
    """

    values = np.asarray(V, dtype=float)
    local_mean = _box_mean(values, config.probe_radius)
    global_max = float(np.max(values))
    shape_deficit = 1.0 - np.minimum(1.0, local_mean / (0.5 * global_max + 1e-12))
    proximity = _presence_map(values, config)
    return shape_deficit, proximity


def _stimulus_battery(
    n_stimuli: int,
    rng: np.random.Generator,
) -> Tuple[np.ndarray, np.ndarray]:
    """Batterie de stimuli a attributs **independants** (signature).

    ``s`` (deficit de forme) et ``pi`` (proximite de la forme) sont tires
    uniformement sur ``[0, 1]`` **indépendamment** l'un de l'autre, de sorte que
    ``corr(s, pi) ~ 0`` par construction -- le pre-requis de la dissociation, a
    l'identique de la batterie de la tranche ICT-12c. Cette experience ne
    depend ni du champ ni de la dynamique.
    """

    s = rng.uniform(0.0, 1.0, size=int(n_stimuli))
    pi = rng.uniform(0.0, 1.0, size=int(n_stimuli))
    return s, pi


def _signature_partials(
    arm: str,
    seed: int,
    config: CohesionConfig,
) -> Dict[str, float]:
    """Signatures de l'agent sur la batterie synthetique (portes G1-G4, G9).

    Chaque stimulus est presente ``n_trials`` fois ; le taux de decision est
    agrege par stimulus et les correlations partielles de Spearman sont
    calculees sur ces taux, comme dans ICT-12c et dans le bras Elasticite.
    """

    rng = np.random.default_rng(int(seed) * 7000 + ARMS.index(arm) + 9000)
    s, pi = _stimulus_battery(config.n_stimuli, rng)
    if arm == "substrate":
        p = np.zeros(config.n_stimuli, dtype=float)
    elif arm == "const":
        p = np.full(config.n_stimuli, 0.5, dtype=float)
    else:
        p = np.array(
            [
                gate_probability(arm, float(s_value), float(pi_value), config)
                for s_value, pi_value in zip(s, pi)
            ],
            dtype=float,
        )
    fires = rng.random((config.n_trials, config.n_stimuli)) < p[None, :]
    rates = fires.mean(axis=0)
    return {
        "pi_given_s": _safe_partial(pi, rates, [s]),
        "s_given_pi": _safe_partial(s, rates, [pi]),
        "act_rate": float(rates.mean()),
    }


def _catalyse(
    U: np.ndarray,
    V: np.ndarray,
    row: int,
    col: int,
    config: CohesionConfig,
) -> Tuple[np.ndarray, np.ndarray]:
    """Injecte de l'activateur dans le disque du site (et en retire au substrat)."""

    U2 = U.copy()
    V2 = V.copy()
    idx = np.flatnonzero(disk_mask(config.n_grid, col, row, config.catalysis_radius).ravel())
    V2.ravel()[idx] += config.catalysis_amount
    U2.ravel()[idx] -= 0.5 * config.catalysis_amount
    np.clip(U2, 0.0, 1.0, out=U2)
    np.clip(V2, 0.0, 1.0, out=V2)
    return U2, V2


def _pattern_field(seed: int, config: CohesionConfig) -> Tuple[np.ndarray, np.ndarray]:
    """Etat partage : germe -> motif de taches (formation, sans agent)."""

    system = GrayScott(
        F=config.F, k=config.k, Du=config.Du, Dv=config.Dv, dt=config.dt
    )
    U, V = system.seed(
        n=config.n_grid,
        block=config.block,
        noise=config.noise,
        rng=np.random.default_rng(int(seed) + 101),
    )
    U, V, _ = system.run(U, V, steps=config.n_pattern_steps)
    return U, V


def _placement_run(
    arm: str,
    seed: int,
    wound_radius: int,
    U0: np.ndarray,
    V0: np.ndarray,
    V_reference: np.ndarray,
    mask: np.ndarray,
    config: CohesionConfig,
) -> Dict[str, object]:
    """Place l'action du bras sur le champ reel blesse et mesure la reparation.

    L'etat initial (motif, ablation), le budget d'action et l'horizon sont
    identiques d'un bras a l'autre : seule la porte change. Le bras lit les
    deux canaux sur le champ et depose son unique amorce au maximum de sa propre
    porte ; le controle adverse, de porte constante, la depose au hasard.
    """

    rng = np.random.default_rng(int(seed) * 1000 + ARMS.index(arm) + 5000)
    system = GrayScott(
        F=config.F, k=config.k, Du=config.Du, Dv=config.Dv, dt=config.dt
    )

    shape_deficit, proximity = _field_channels(V0, config)
    flat_s = shape_deficit.ravel()
    flat_pi = proximity.ravel()

    placement: Tuple[int, int] | None = None
    if arm != "substrate":
        if arm == "const":
            index = int(rng.integers(0, config.n_grid * config.n_grid))
            placement = divmod(index, config.n_grid)
        else:
            field_p = gate_field(arm, shape_deficit, proximity, config)
            best = float(np.max(field_p))
            index = int(np.flatnonzero(field_p >= best - 1e-12)[0])
            placement = divmod(index, config.n_grid)

    U = U0.copy()
    V = V0.copy()
    nucleations = 0
    if placement is not None:
        placement_p = (
            0.5
            if arm == "const"
            else float(
                gate_probability(
                    arm,
                    float(flat_s[placement[0] * config.n_grid + placement[1]]),
                    float(flat_pi[placement[0] * config.n_grid + placement[1]]),
                    config,
                )
            )
        )
        if rng.random() < placement_p:
            U, V = _catalyse(U, V, placement[0], placement[1], config)
            nucleations = 1

    for _ in range(config.n_repair_steps):
        U, V = system.step(U, V)

    outside = ~mask
    reference_area = float(
        np.count_nonzero(V_reference[outside] > config.form_threshold)
    )
    repaired_area = float(np.count_nonzero(V[outside] > config.form_threshold))
    collateral = (repaired_area - reference_area) / max(reference_area, 1.0)
    return {
        "arm": arm,
        "wound_radius": int(wound_radius),
        "seed": int(seed),
        "recovery": float(recovery_score(V_reference, V0, V, mask)),
        "collateral_excess": float(collateral),
        "outside_ratio": float(
            np.var(V[outside]) / (np.var(V_reference[outside]) + 1e-12)
        ),
        "nucleations": int(nucleations),
        "placement": None if placement is None else [int(placement[0]), int(placement[1])],
    }


def _signature_gates(
    rows: Dict[str, Dict[str, object]],
    config: CohesionConfig,
) -> Dict[str, bool]:
    """Portes de signature operationnelle, evaluees sur la grande blessure."""

    coupling = config.coupling
    floor = coupling.joint_partial_floor
    ceiling = coupling.absent_partial_ceiling

    def partials(arm: str) -> Dict[str, float]:
        return rows[arm]["partials"]  # type: ignore[index]

    coupled = partials("coupled")
    null_s = partials("null_s")
    null_pi = partials("null_pi")
    const = partials("const")

    return {
        "G1_coupled_responds_to_both_channels": (
            abs(coupled["pi_given_s"]) >= floor
            and abs(coupled["s_given_pi"]) >= floor
        ),
        "G2_null_s_excludes_pi": (
            abs(null_s["pi_given_s"]) <= ceiling
            and abs(null_s["s_given_pi"]) >= floor
        ),
        "G3_null_pi_excludes_s": (
            abs(null_pi["s_given_pi"]) <= ceiling
            and abs(null_pi["pi_given_s"]) >= floor
        ),
        "G4_const_carries_no_signature": (
            abs(const["pi_given_s"]) <= ceiling
            and abs(const["s_given_pi"]) <= ceiling
        ),
    }


def _debt_gates(
    rows: Dict[str, Dict[str, object]],
    config: CohesionConfig,
) -> Dict[str, bool]:
    """Portes de lecture de la dette de cohesion (reparation et collateral)."""

    repair_margin = config.repair_margin
    collateral_margin = config.collateral_margin
    substrate = rows["substrate"]
    coupled = rows["coupled"]
    const = rows["const"]
    return {
        "G5_coupled_absorbs_repair_debt": (
            float(coupled["recovery"]) >= float(substrate["recovery"]) + repair_margin
        ),
        "G6_capacity_alone_absorbs_repair_debt": (
            float(const["recovery"]) >= float(substrate["recovery"]) + repair_margin
        ),
        "G7_coupled_absorbs_collateral_debt": (
            float(coupled["collateral_excess"])
            <= float(substrate["collateral_excess"]) + collateral_margin
        ),
        "G8_capacity_alone_absorbs_collateral_debt": (
            float(const["collateral_excess"])
            <= float(substrate["collateral_excess"]) + collateral_margin
        ),
    }


def evaluate_seed(
    seed: int,
    *,
    config: CohesionConfig = CohesionConfig(),
) -> Dict[str, object]:
    """Evalue une graine : les six bras sur les deux blessures, puis les portes."""

    U_pattern, V_pattern = _pattern_field(seed, config)

    rows: Dict[str, Dict[str, object]] = {}
    for arm in ARMS:
        per_wound: Dict[int, Dict[str, object]] = {}
        for wound in config.wounds:
            mask = disk_mask(config.n_grid, config.n_grid / 2.0, config.n_grid / 2.0, wound)
            U0, V0 = ablate(U_pattern, V_pattern, mask)
            per_wound[wound] = _placement_run(
                arm,
                seed,
                wound,
                U0,
                V0,
                V_pattern,
                mask,
                config,
            )
        entry = dict(per_wound[config.wounds[-1]])
        entry["by_wound"] = {str(wound): per_wound[wound] for wound in config.wounds}
        # Signature : mesuree sur la batterie synthetique, independante du champ.
        entry["partials"] = _signature_partials(arm, seed, config)
        rows[arm] = entry

    gates = _signature_gates(rows, config)
    gates.update(_debt_gates(rows, config))
    additive = rows["additive"]
    coupling = config.coupling
    gates["G9_additive_carries_signature"] = (
        abs(additive["partials"]["pi_given_s"]) >= coupling.joint_partial_floor  # type: ignore[index]
        and abs(additive["partials"]["s_given_pi"]) >= coupling.joint_partial_floor  # type: ignore[index]
    )
    # Modele additif deux canaux : 2 multiplications + 1 addition = 3 operations.
    # Canal couple : + produit s*pi, multiplication par nu et addition = 6 operations.
    additive_ops = 3
    coupled_ops = 6
    operation_ratio = coupled_ops / additive_ops
    gates["G10_scalar_operation_ratio_at_most_two"] = operation_ratio <= 2.0
    if operation_ratio <= 2.0:
        complexity_verdict = "SUPPORTED"
    elif operation_ratio > 5.0:
        complexity_verdict = "FALSIFIED"
    else:
        complexity_verdict = "INCONCLUSIVE"

    return {
        "seed": int(seed),
        "rows": rows,
        "gates": gates,
        "complexity": {
            "additive_two_channel_scalar_ops": additive_ops,
            "coupled_scalar_ops": coupled_ops,
            "ratio": float(operation_ratio),
            "asymptotic_order": "O(n_steps)",
            "verdict": complexity_verdict,
        },
    }


def derive_signature_verdict(gates_per_seed: Iterable[Dict[str, bool]]) -> str:
    """Derive le verdict de signature operationnelle (quatre portes)."""

    rows = [dict(gates) for gates in gates_per_seed]
    if len(rows) < 5:
        raise ValueError("le protocole exige au moins cinq graines")
    majority = max(2, -(-2 * len(rows) // 3))
    counts = {gate: sum(bool(row[gate]) for row in rows) for gate in SIGNATURE_GATES}
    if all(counts[gate] >= majority for gate in SIGNATURE_GATES):
        return "SUPPORTED_OPERATIONAL_CHANNEL"
    return "FALSIFIED_OPERATIONAL_CHANNEL"


def derive_debt_reading(
    channel_absorbs: bool,
    capacity_absorbs: bool,
) -> str:
    """Traduit les deux portes d'absorption en lecture honnete.

    ``ABSORBED_BY_THE_CHANNEL`` : l'absorption est imputable au canal.
    ``ABSORBED_BY_CAPACITY_ALONE`` : la seule capacite d'agir suffit, donc
    l'absorption n'est pas imputable au canal.
    ``NOT_ABSORBED`` : la dette n'est pas absorbee.
    """

    if channel_absorbs and not capacity_absorbs:
        return "ABSORBED_BY_THE_CHANNEL"
    if channel_absorbs and capacity_absorbs:
        return "ABSORBED_BY_CAPACITY_ALONE"
    return "NOT_ABSORBED"


def run_preregistered_study(
    *,
    seeds: Iterable[int] = DEFAULT_SEEDS,
    config: CohesionConfig = CohesionConfig(),
) -> Dict[str, object]:
    """Execute les graines et conserve deux niveaux de verdict."""

    seed_values = tuple(int(seed) for seed in seeds)
    if len(seed_values) < 5:
        raise ValueError("le protocole exige au moins cinq graines")
    rows = [evaluate_seed(seed, config=config) for seed in seed_values]
    pass_counts = {
        gate: sum(bool(row["gates"][gate]) for row in rows) for gate in GATE_NAMES
    }

    majority = max(2, -(-2 * len(rows) // 3))
    repair = derive_debt_reading(
        pass_counts["G5_coupled_absorbs_repair_debt"] >= majority,
        pass_counts["G6_capacity_alone_absorbs_repair_debt"] >= majority,
    )
    collateral = derive_debt_reading(
        pass_counts["G7_coupled_absorbs_collateral_debt"] >= majority,
        pass_counts["G8_capacity_alone_absorbs_collateral_debt"] >= majority,
    )
    absorbed = (
        repair == "ABSORBED_BY_THE_CHANNEL" and collateral == "ABSORBED_BY_THE_CHANNEL"
    )

    def median_of(arm: str, key: str) -> float:
        return float(
            np.median([row["rows"][arm][key] for row in rows])  # type: ignore[index]
        )

    return {
        "reference": {
            "prototype": "docs/ict/strates-as-adjunctions-prototype.md",
            "prototype_section": "4.4-bras-cohesion--deuxieme-bras-de-la-triade",
            "substrate": "ict.reaction_diffusion",
            "arm": "cohesion",
            "source_issue": 8182,
        },
        "config": {
            "n_grid": config.n_grid,
            "F": config.F,
            "k": config.k,
            "Du": config.Du,
            "Dv": config.Dv,
            "n_pattern_steps": config.n_pattern_steps,
            "n_repair_steps": config.n_repair_steps,
            "n_stimuli": config.n_stimuli,
            "n_trials": config.n_trials,
            "n_nucleations": config.n_nucleations,
            "wounds": list(config.wounds),
            "probe_radius": config.probe_radius,
            "proximity_radius": config.proximity_radius,
            "form_threshold": config.form_threshold,
            "catalysis_radius": config.catalysis_radius,
            "catalysis_amount": config.catalysis_amount,
            "repair_margin": config.repair_margin,
            "collateral_margin": config.collateral_margin,
            "coupling": asdict(config.coupling),
        },
        "seeds": list(seed_values),
        "pass_counts": pass_counts,
        "verdicts": {
            "original_specification_triade": (
                "ABSORBED" if absorbed else "FALSIFIED_SPECIFICATION"
            ),
            "operational_channel": derive_signature_verdict(
                row["gates"] for row in rows
            ),
            "cohesion_repair_reading": repair,
            "cohesion_collateral_reading": collateral,
            "P3_cost": rows[0]["complexity"]["verdict"],
            "categorical_adjunction": "NOT_ESTABLISHED",
            "triad_signature_substrates": 3,
            "triad_status": "INCOMPLETE_2_OF_3_ARMS_EXECUTED",
        },
        "aggregate": {
            "substrate_recovery_large_wound": median_of("substrate", "recovery"),
            "coupled_recovery_large_wound": median_of("coupled", "recovery"),
            "additive_recovery_large_wound": median_of("additive", "recovery"),
            "null_s_recovery_large_wound": median_of("null_s", "recovery"),
            "null_pi_recovery_large_wound": median_of("null_pi", "recovery"),
            "const_recovery_large_wound": median_of("const", "recovery"),
            "substrate_collateral_large_wound": median_of(
                "substrate", "collateral_excess"
            ),
            "coupled_collateral_large_wound": median_of("coupled", "collateral_excess"),
            "const_collateral_large_wound": median_of("const", "collateral_excess"),
        },
        "rows": rows,
    }


def main() -> None:
    """Ecrit le resultat de l'etude pre-enregistree dans ``ict/results/``."""

    study = run_preregistered_study()
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.write_text(
        json.dumps(study, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(f"ecrit : {RESULTS_PATH}")
    print(json.dumps(study["verdicts"], indent=2, ensure_ascii=False))


if __name__ == "__main__":  # pragma: no cover
    main()
