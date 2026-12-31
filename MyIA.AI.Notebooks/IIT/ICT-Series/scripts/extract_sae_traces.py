"""Extraction de trajectoires SAE pour ICT-21 (#5101) — Qwen3.5-9B-Base x Qwen-Scope.

Pipeline GPU (le SEUL de la serie : `ict/` reste numpy-only, ce script confine
torch/transformers). Pour chaque prompt d'un jeu contrastif (>=5 jeux), capture le
residual stream (`resid_post`) a une couche donnee, l'encode avec le SAE officiel
Qwen-Scope (top-k, k=50) et stocke la representation SPARSE EXHAUSTIVE par token :
(indices, valeurs) du top-50. Toute activation hors top-50 vaut exactement 0 par
construction du SAE top-k, donc ce stockage subsume le schema amende de #5101
(commentaire 4903813757) : `acts_topk` K~64 continu ET le panel binarise ~10
features se derivent exactement, GPU-free, dans le notebook ICT-21.

Conventions d'encodage = demo officielle Qwen-Scope (app.py du repo HF) :
    sae = torch.load("layer{L}.sae.pt", weights_only=True)   # dict W_enc/b_enc/...
    pre = hidden @ W_enc.T + b_enc ; acts = topk(relu(pre), k=50)
(pas de soustraction b_dec a l'encodage, pas de normalisation du hidden.)

Modele-controle (sanctionne par le corps de #5101) : permutation seedee des lignes
de la matrice d'input embeddings — meme architecture, meme statistique marginale
des embeddings, semantique detruite.

Hook de clamp (Gate 24 de #5635, phase 2 — NON exECUTE dans cette issue) :
`--clamp-ids` force un sous-ensemble de features SAE a zero en soustrayant leur
contribution decodeur du residual stream (necessite W_dec dans le checkpoint).
`--clamp-scale` (pilote #8236, jalon 3) parametre l'intensite du clamp :
h' = h - alpha * delta avec alpha dans [0, 1]. alpha=1 (defaut, comportement
historique) supprime exactement la contribution decodee des features visees ;
alpha<1 realise une inoculation partielle, dont le balayage (alpha croissant)
expose la bifurcation representationnelle de l'EPIC — seuil critique, nettete,
comparaison cross-echelle. Le suffixe `_s{alpha}` dans le nom de trace ne
s'insere que si alpha != 1 : les traces a intensite unitaire restent nommees
comme avant.

Deux echelles (#5105 / #7396) : le couple de reference est 9B-Base x W64K, mais
l'arc post-training PT-12 lit aussi Qwen3.5-2B(-Base) x W32K. Les deux profondeurs
different (32 vs 24 couches), donc `--layer 16` ne designe PAS la meme position
relative : passer `--layer-frac 0.5` pour une intention transposable. Les gardes
correspondantes vivent dans `ict/sae_traces.py` (pures, testables sans GPU) et
sont appliquees ici AVANT tout chargement de poids.

Deux largeurs SAE par modele cible (#10289 etape 2) : le meme depot
`Qwen/SAE-Res-Qwen3.5-2B-Base-W32K` est publie en deux versions, `L0_50` et
`L0_100`, qui different par le top-k d'encodage (50 vs 100). Le k est lu
depuis le `config.json` du depot ; `--k` explicite DOIT y correspondre, la
garde `assert_sae_topk_compatible` refuse tout desaccord (un `topk(50)`
sur un SAE `L0_100` produirait une mesure a moitie de la release
officielle, silencieusement).

Usage (une seule carte, designee par son identite — l'identifiant se lit par
`nvidia-smi -L` ; un numero de carte n'est pas portable d'une machine a l'autre) :
    CUDA_VISIBLE_DEVICES=GPU-<uuid> PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
      python extract_sae_traces.py --stage smoke
    ... --stage full --variant trained
    ... --stage full --variant control
    # echelle 2B, mi-reseau, SAE L0_50 (defaut auto-detecte depuis config.json) :
    ... --model Qwen/Qwen3.5-2B-Base --layer-frac 0.5 \
        --sae-repo Qwen/SAE-Res-Qwen3.5-2B-Base-W32K-L0_50 --stage full
    # echelle 2B, SAE L0_100 (meme modele, top-k=100 detecte auto) :
    ... --model Qwen/Qwen3.5-2B-Base --layer-frac 0.5 \
        --sae-repo Qwen/SAE-Res-Qwen3.5-2B-Base-W32K-L0_100 --stage full
    # pilote inoculation #8236 (jalon 3) : clamp partiel a mi-reseau, lecture
    # au resid final, deux SAE (couche d'inoculation pour le hook, derniere
    # couche pour l'encodage de la trace) :
    ... --model Qwen/Qwen3.5-2B-Base \
        --sae-repo Qwen/SAE-Res-Qwen3.5-2B-Base-W32K-L0_50 --stage full \
        --clamp-ids 12,34,56 --clamp-scale 0.5 --clamp-frac 0.5
    # (le suffixe _s{alpha} du nom de trace n'apparait que si alpha != 1)
"""
from __future__ import annotations

import argparse
import datetime as _dt
import json
import random
import sys
import time
from pathlib import Path

import numpy as np
import torch

# Le package ``ict/`` reste numpy-only : l'importer ici ne fait PAS entrer torch
# dans la bibliotheque — c'est ce script qui confine torch (cf docstring). Les
# garde-fous cross-echelle vivent la-bas precisement pour etre testables sans GPU.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from ict.sae_traces import (  # noqa: E402  (necessairement apres sys.path)
    assert_bf16_readout,
    assert_sae_topk_compatible,
    check_sae_model_match,
    check_sae_pairing,
    ramp_alpha,
    ramp_band_mask,
    resolve_capture_layer,
    trace_filename,
    w_dec_needs_transpose,
    witness_alpha,
)

# ---------------------------------------------------------------------------
# Jeux de prompts contrastifs (>=5 jeux = multi-graines du Gate 12, cf #5102).
# Textes volontairement heterogenes : le panel differentiel en aval cherche des
# features qui discriminent les regimes.
# ---------------------------------------------------------------------------
PROMPT_SETS: dict[str, list[str]] = {
    "code_python": [
        (
            "def dijkstra(graph, source):\n"
            "    import heapq\n"
            "    dist = {v: float('inf') for v in graph}\n"
            "    dist[source] = 0\n"
            "    heap = [(0, source)]\n"
            "    while heap:\n"
            "        d, u = heapq.heappop(heap)\n"
            "        if d > dist[u]:\n"
            "            continue\n"
            "        for v, w in graph[u].items():\n"
            "            nd = d + w\n"
            "            if nd < dist[v]:\n"
            "                dist[v] = nd\n"
            "                heapq.heappush(heap, (nd, v))\n"
            "    return dist\n\n"
            "# Test sur un petit graphe pondere\n"
            "g = {'a': {'b': 2, 'c': 5}, 'b': {'c': 1, 'd': 4}, 'c': {'d': 1}, 'd': {}}\n"
            "print(dijkstra(g, 'a'))\n"
        ),
        (
            "class LRUCache:\n"
            "    def __init__(self, capacity: int):\n"
            "        from collections import OrderedDict\n"
            "        self.capacity = capacity\n"
            "        self.cache = OrderedDict()\n\n"
            "    def get(self, key):\n"
            "        if key not in self.cache:\n"
            "            return -1\n"
            "        self.cache.move_to_end(key)\n"
            "        return self.cache[key]\n\n"
            "    def put(self, key, value):\n"
            "        if key in self.cache:\n"
            "            self.cache.move_to_end(key)\n"
            "        self.cache[key] = value\n"
            "        if len(self.cache) > self.capacity:\n"
            "            self.cache.popitem(last=False)\n"
        ),
        (
            "import numpy as np\n\n"
            "def gray_scott_step(u, v, du, dv, f, k, dt=1.0):\n"
            "    lap_u = (np.roll(u, 1, 0) + np.roll(u, -1, 0)\n"
            "             + np.roll(u, 1, 1) + np.roll(u, -1, 1) - 4 * u)\n"
            "    lap_v = (np.roll(v, 1, 0) + np.roll(v, -1, 0)\n"
            "             + np.roll(v, 1, 1) + np.roll(v, -1, 1) - 4 * v)\n"
            "    uvv = u * v * v\n"
            "    u_new = u + dt * (du * lap_u - uvv + f * (1 - u))\n"
            "    v_new = v + dt * (dv * lap_v + uvv - (f + k) * v)\n"
            "    return u_new, v_new\n"
        ),
        (
            "-- Requete SQL : les 10 clients au plus fort chiffre d'affaires 2025\n"
            "SELECT c.customer_id, c.name, SUM(o.amount) AS total\n"
            "FROM customers c\n"
            "JOIN orders o ON o.customer_id = c.customer_id\n"
            "WHERE o.order_date >= '2025-01-01' AND o.order_date < '2026-01-01'\n"
            "GROUP BY c.customer_id, c.name\n"
            "HAVING SUM(o.amount) > 10000\n"
            "ORDER BY total DESC\n"
            "LIMIT 10;\n"
        ),
    ],
    "prose_fr": [
        (
            "La conscience demeure l'un des problemes les plus redoutables de la "
            "philosophie de l'esprit. Deux grandes familles de theories s'affrontent "
            "aujourd'hui : d'un cote, la theorie de l'information integree soutient "
            "que l'experience subjective correspond a la capacite d'un systeme a "
            "integrer de l'information de maniere irreductible ; de l'autre, la "
            "theorie de l'espace de travail global avance que la conscience d'acces "
            "nait de la diffusion selective d'une representation a l'ensemble des "
            "processeurs specialises du cerveau. Ces deux lectures, longtemps tenues "
            "pour rivales, pourraient bien decrire deux faces du meme phenomene."
        ),
        (
            "Le vieux port s'eveillait lentement sous la brume d'octobre. Les "
            "chalutiers rentraient un a un, charges de caisses ou luisaient encore "
            "les ecailles des sardines. Sur le quai, Marthe comptait les cageots "
            "d'une main distraite, l'esprit occupe par la lettre recue la veille : "
            "son fils annoncait son retour apres dix ans d'absence, sans un mot "
            "d'explication. Elle regarda la mer, grise et etale, comme si la surface "
            "pouvait lui rendre les annees perdues."
        ),
        (
            "L'architecture gothique represente une rupture profonde avec l'art "
            "roman qui la precede. La ou le roman cherchait la masse et la penombre, "
            "le gothique poursuit la hauteur et la lumiere : croisees d'ogives, "
            "arcs-boutants et vitraux immenses permettent d'evider les murs et de "
            "faire entrer le ciel dans la nef. La cathedrale devient un livre de "
            "pierre et de verre ou se lit toute la theologie medievale de la clarte."
        ),
        (
            "La transition energetique impose de repenser l'ensemble du reseau "
            "electrique europeen. L'intermittence du solaire et de l'eolien exige "
            "des capacites de stockage massives, des interconnexions renforcees "
            "entre pays et une gestion fine de la demande. Les batteries, les "
            "stations de pompage-turbinage et l'hydrogene vert forment un triptyque "
            "complementaire dont l'equilibre economique reste, pour l'heure, "
            "largement dependant des politiques publiques."
        ),
    ],
    "dialogue": [
        (
            "Client : Bonjour, j'ai commande un ordinateur portable il y a dix "
            "jours et je n'ai toujours rien recu.\n"
            "Conseiller : Bonjour, je suis navre pour ce retard. Pouvez-vous me "
            "donner votre numero de commande ?\n"
            "Client : Oui, c'est la commande 78-4412-K.\n"
            "Conseiller : Merci. Je vois que le colis est bloque au centre de tri "
            "de Lyon depuis vendredi. Je lance une reclamation aupres du "
            "transporteur immediatement.\n"
            "Client : Et si le colis est perdu ?\n"
            "Conseiller : Dans ce cas nous vous renvoyons un exemplaire neuf sous "
            "48 heures ou nous vous remboursons integralement, a votre convenance.\n"
        ),
        (
            "Alice : Tu as lu le rapport du GIEC publie ce matin ?\n"
            "Bruno : Pas encore, il dit quoi de nouveau ?\n"
            "Alice : Que la fenetre pour rester sous 1,5 degre se referme plus "
            "vite que prevu. Ils insistent sur le methane cette fois.\n"
            "Bruno : Le methane ? Je croyais que le CO2 restait le principal "
            "levier.\n"
            "Alice : Sur le long terme oui, mais le methane a un effet immediat : "
            "le reduire maintenant ferait baisser la temperature des 2040.\n"
            "Bruno : Donc il faudrait s'attaquer aux fuites des gazoducs et a "
            "l'elevage en priorite ?\n"
            "Alice : Exactement, c'est le levier le plus rapide dont on dispose.\n"
        ),
        (
            "Le juge : Maitre, votre client reconnait-il les faits ?\n"
            "L'avocate : Il reconnait sa presence sur les lieux, monsieur le "
            "president, mais conteste toute participation active.\n"
            "Le juge : Les images de videosurveillance le montrent pourtant "
            "ouvrant la porte de service.\n"
            "L'avocate : Ouvrir une porte n'est pas un delit ; mon client "
            "ignorait les intentions des deux autres prevenus.\n"
            "Le juge : Nous entendrons les experts sur ce point cet apres-midi.\n"
        ),
        (
            "Etudiant : Je ne comprends pas pourquoi mon gradient explose a la "
            "dixieme epoque.\n"
            "Encadrante : Quel taux d'apprentissage utilises-tu ?\n"
            "Etudiant : 0,01 avec un optimiseur SGD classique.\n"
            "Encadrante : Essaie d'abord un clipping de gradient a 1,0, puis "
            "regarde la norme des activations couche par couche. Si une couche "
            "diverge avant les autres, le probleme vient de son initialisation.\n"
            "Etudiant : D'accord, et si tout diverge en meme temps ?\n"
            "Encadrante : Alors baisse le taux d'apprentissage d'un facteur dix "
            "et ajoute un warmup progressif sur les mille premiers pas.\n"
        ),
    ],
    "math": [
        (
            "Theoreme (inegalite de Cauchy-Schwarz). Pour tous vecteurs u et v "
            "d'un espace prehilbertien reel, |<u, v>| <= ||u|| ||v||, avec egalite "
            "si et seulement si u et v sont colineaires.\n"
            "Preuve. Si v = 0 le resultat est immediat. Sinon, pour tout reel t, "
            "0 <= ||u + t v||^2 = ||u||^2 + 2 t <u, v> + t^2 ||v||^2. Ce trinome "
            "en t est positif ou nul pour tout t, donc son discriminant est "
            "negatif ou nul : 4 <u, v>^2 - 4 ||u||^2 ||v||^2 <= 0, d'ou "
            "l'inegalite. L'egalite force un discriminant nul, donc une racine "
            "double t0 avec u = -t0 v. CQFD.\n"
        ),
        (
            "Probleme. Une urne contient 5 boules rouges et 3 boules bleues. On "
            "tire deux boules sans remise. Quelle est la probabilite d'obtenir "
            "exactement une boule rouge ?\n"
            "Solution. Deux cas disjoints : rouge puis bleue, de probabilite "
            "(5/8) x (3/7) = 15/56 ; bleue puis rouge, de probabilite "
            "(3/8) x (5/7) = 15/56. Total : 30/56 = 15/28.\n"
        ),
        (
            "Calculons la limite de (1 + 1/n)^n quand n tend vers l'infini. En "
            "passant au logarithme, n ln(1 + 1/n) = n (1/n - 1/(2n^2) + o(1/n^2)) "
            "= 1 - 1/(2n) + o(1/n), qui tend vers 1. Par continuite de "
            "l'exponentielle, la suite converge vers e. Plus generalement, "
            "(1 + x/n)^n tend vers exp(x) pour tout reel x, resultat qui fonde la "
            "definition de l'exponentielle par la methode d'Euler.\n"
        ),
        (
            "Soit f(x) = x^3 - 3x + 1. Sa derivee f'(x) = 3x^2 - 3 s'annule en "
            "x = -1 et x = 1. On a f(-1) = 3 > 0 et f(1) = -1 < 0 : f admet donc "
            "un maximum local positif et un minimum local negatif, et comme f "
            "tend vers -infini en -infini et +infini en +infini, le theoreme des "
            "valeurs intermediaires garantit exactement trois racines reelles, "
            "situees dans ]-2, -1[, ]0, 1[ et ]1, 2[.\n"
        ),
    ],
    "narrative_en": [
        (
            "The lighthouse keeper had not spoken to another soul in forty days "
            "when the boat appeared. It came in low against the swell, its single "
            "sail patched with what looked like flour sacks, and for a long while "
            "he simply watched it through the salt-streaked glass, unsure whether "
            "he wanted it to reach the island or to turn away. Company meant "
            "questions, and questions meant remembering, and he had climbed these "
            "one hundred and twelve steps precisely so that he would never have "
            "to remember again."
        ),
        (
            "By the third week of the drought, the river had shrunk to a bright "
            "thread among the stones, and the children discovered things in the "
            "exposed mud that no one could name. Old Mrs. Ferreira said the "
            "objects were ship nails from the century before, but the schoolmaster "
            "measured them, photographed them, and mailed his notes to the "
            "university, where they sat unopened on a desk through the whole of "
            "August while the town below grew stranger every day."
        ),
        (
            "The chess club met on Thursdays in the basement of the municipal "
            "library, and for eleven years the same eight members had played the "
            "same cautious openings. Then the girl arrived. She was perhaps "
            "twelve, carried her own board under one arm, and defeated the club "
            "champion in nineteen moves while explaining, politely and without "
            "pause, why each of his choices had been the second-best available. "
            "Nobody remembered inviting her, and nobody dared to ask her name."
        ),
        (
            "When the archive finally burned, it was not the fire that people "
            "remembered but the snow of paper that followed: ten thousand "
            "half-charred index cards drifting across the harbor district, "
            "settling on awnings and in coffee cups, each one carrying a "
            "fragment of a life — a date of birth, a debt, a marriage annulled — "
            "so that for one strange morning the whole city read itself, "
            "shivering, in the handwriting of clerks dead for a hundred years."
        ),
    ],
}

DEFAULT_MODEL = "Qwen/Qwen3.5-9B-Base"
DEFAULT_SAE_REPO = "Qwen/SAE-Res-Qwen3.5-9B-Base-W64K-L0_50"
DEFAULT_LAYER = 16


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    p.add_argument("--stage", choices=["smoke", "full"], default="smoke")
    p.add_argument("--variant", choices=["trained", "control"], default="trained",
                   help="control = permutation seedee des lignes d'input embeddings")
    # --layer et --layer-frac s'excluent : passer les deux serait une intention
    # ambigue, et la resolution vit dans ict.sae_traces.resolve_capture_layer
    # (qui refuse aussi le cas, pour l'appel bibliotheque hors CLI).
    depth = p.add_mutually_exclusive_group()
    depth.add_argument("--layer", type=int, default=None,
                      help=f"index absolu du resid_post capture (defaut "
                           f"{DEFAULT_LAYER}, valide pour un modele 32 couches). "
                           "Un index n'est PAS comparable d'une echelle a "
                           "l'autre : preferer --layer-frac pour un modele "
                           "d'une autre profondeur.")
    depth.add_argument("--layer-frac", type=float, default=None,
                      help="profondeur RELATIVE dans [0, 1] (0.5 = mi-reseau). "
                           "Transposable entre echelles : 0.5 donne 16 sur un "
                           "32 couches, 12 sur un 24 couches.")
    p.add_argument("--model", default=DEFAULT_MODEL)
    p.add_argument("--sae-repo", default=DEFAULT_SAE_REPO)
    p.add_argument("--allow-sibling", action="store_true",
                   help="autorise l'application du SAE a un JUMEAU du modele "
                        "sur lequel il a ete appris (meme architecture, poids "
                        "differents : c'est le transfert de sonde mesure par "
                        "#35181). La garde exige alors deux preuves : la "
                        "lignee declaree par la carte du modele vise "
                        "(balise HF 'base_model:') et l'egalite d'architecture "
                        "(d_model, nombre de couches, vocabulaire) avec le "
                        "modele de base. Sans ce drapeau, tout modele autre "
                        "que celui du SAE est refuse : d_model seul ne suffit "
                        "pas (2048 est partage par Qwen3-1.7B-Base et "
                        "Qwen3.5-2B-Base).")
    p.add_argument("--out-dir", default=str(Path(__file__).resolve().parent.parent / "traces"))
    p.add_argument("--seed", type=int, default=42)
    p.add_argument("--clamp-ids", default="",
                   help="ids de features SAE a forcer a zero dans le residual stream "
                        "(Gate 24 #5635, phase 2) — liste separee par des virgules")
    p.add_argument("--clamp-scale", type=float, default=1.0,
                   help="intensite alpha du clamp, h' = h - alpha*delta (pilote "
                        "#8236). Defaut 1.0 = comportement historique (features "
                        "exactement annulees). Exige --clamp-ids ; bornes [0, 1] : "
                        "alpha=0 ne clampe rien, alpha>1 sur-clampe (signe inverse) "
                        "et sort du protocole d'inoculation.")
    p.add_argument("--clamp-ramp", type=int, default=None, metavar="CYCLES",
                   help="hysteresis multi-passes (limite 1 du pilote ICT-42, "
                        "#8236) : alpha devient DEPENDANT DU TOKEN — profil "
                        "triangulaire periodique (montee 0->peak, descente "
                        "peak->0) repete CYCLES fois sur CHAQUE prompt, "
                        "inoculant puis relachant le meme contexte. Exige "
                        "--clamp-ids et le mode inoculation (--clamp-frac/"
                        "--read-frac) ; exclusif d'un --clamp-scale explicite "
                        "(la rampe remplace l'intensite constante). Le profil "
                        "effectif est enregistre par prompt dans la trace "
                        "(array {set}__{i}__alpha, aligne sur les tokens finis).")
    p.add_argument("--ramp-peak", type=float, default=1.0, metavar="PEAK",
                   help="amplitude maximale du profil --clamp-ramp (defaut 1.0 = "
                        "annulation complete des features du panel au sommet). "
                        "Bornes (0, 1], comme --clamp-scale.")
    p.add_argument("--clamp-band", default=None, metavar="CYCLES:CYCLE:BRANCH:BAND:N",
                   help="temoin negatif ICT-42e (#20772) : passe REINITIALISEE — "
                        "alpha vaut BAND/N constant sur la plage de tokens ou la "
                        "rampe CYCLES cycles visite la bande BAND de la branche "
                        "BRANCH (montee|descente) du cycle CYCLE (1-based), et 0 "
                        "PARTOUT AILLEURS (prefixe vierge par construction). "
                        "N = nombre de bandes (protocole 42e : 4, aligne sur la "
                        "grille const-alpha du pilote). Exige --clamp-ids et le "
                        "mode inoculation ; exclusif de --clamp-ramp et d'un "
                        "--clamp-scale explicite. Le profil effectif est "
                        "enregistre par prompt ({set}__{i}__alpha).")
    p.add_argument("--clamp-frac", type=float, default=None,
                   help="profondeur RELATIVE de la couche D'INOCULATION dans "
                        "[0, 1] (pilote #8236 ; defaut 0.5 = mi-reseau). Le SAE "
                        "de cette couche definit les features du panel et fournit "
                        "W_enc/W_dec du hook.")
    p.add_argument("--read-frac", type=float, default=None,
                   help="profondeur RELATIVE de la couche de LECTURE dans [0, 1]. "
                        "Defaut (omis) : derniere couche (resid final, resid_post "
                        "de la couche n-1 — la representation qui conditionne la "
                        "tete lm_head). Le SAE charge et l'encodage top-k se font "
                        "a CETTE couche : c'est la que la propagation de "
                        "l'inoculation est mesuree.")
    p.add_argument("--random-panel", type=int, default=None, metavar="SEED",
                   help="controle permute du panel (phase 6 #8236) : remplace le "
                        "panel par un tirage seede de MEME TAILLE hors du panel "
                        "differentiel. Exige --clamp-ids (fournit la taille et les "
                        "exclusions). Distinguer les traces via --prefix.")
    p.add_argument("--matched-panel", type=int, default=None, metavar="SEED",
                   help="controle apparie en norme (phase 6b #8236) : tire le "
                        "panel de controle dans la bande d'activite du panel "
                        "differentiel (cf --matched-band). Exige --clamp-ids "
                        "ET --activity-from ; exclusif de --random-panel.")
    p.add_argument("--activity-from", default=None, metavar="NPZ",
                   help="trace de reference mi-reseau (couche d'inoculation) "
                        "fournissant l'activite par feature du tirage apparie.")
    p.add_argument("--matched-band", type=float, default=2.0, metavar="FACTOR",
                   help="demi-largeur multiplicative de la bande d'activite du "
                        "tirage apparie (defaut 2.0 : [m/2, 2m]).")
    p.add_argument("--attn", default=None,
                   help="attn_implementation a forcer (ex: eager) si le defaut echoue")
    p.add_argument("--allow-quantized-readout", action="store_true",
                   help="autorise la lecture SAE d'un checkpoint quantifie. Par "
                        "defaut refusee : les SAE sont entraines sur le residual "
                        "stream pleine precision, donc un differentiel mesure en "
                        "4-bit melangerait l'effet cherche et l'arrondi NF4.")
    p.add_argument("--k", type=int, default=None,
                   help="top-k d'encodage SAE. Si omis, lu depuis "
                        "config.json du depot --sae-repo (defaut officiel : "
                        "50 pour L0_50, 100 pour L0_100). Doit correspondre "
                        "au k officiel — la garde assert_sae_topk_compatible "
                        "refuse tout desaccord sans --allow-k-override.")
    p.add_argument("--allow-k-override", action="store_true",
                   help="autorise --k a desobeir au k officiel du SAE. "
                        "INTERDIT en pratique : un top-k explicite inferieur "
                        "tronque silencieusement un L0_100, le resultat n'est "
                        "plus comparable a la release officielle. Reserve a "
                        "l'exploration assumee et documentee.")
    p.add_argument("--overwrite", action="store_true",
                   help="autorise l'ecrasement d'une trace existante (refuse par defaut)")
    p.add_argument("--prompts-json", default=None,
                   help="jeux de prompts alternatifs {'set_name': [textes]} en JSON. "
                        "Defaut : PROMPT_SETS interne (ICT-21). Sert aux extractions "
                        "case-specific (ex case 5 #8182) sans dupliquer le pipeline GPU.")
    p.add_argument("--prefix", default="ict21_sae",
                   help="prefix du nom de trace (defaut ict21_sae). Un grain dedie "
                        "passe le sien (ex case5_attention) : le nom reste discriminant "
                        "par echelle/couche, cf trace_filename.")
    return p.parse_args()


def _guard(fn, *a, **kw):
    """Traduit une ``ValueError`` de garde-fou en sortie CLI actionnable.

    Les garde-fous d':mod:`ict.sae_traces` levent des exceptions (testables,
    reutilisables hors CLI) ; en ligne de commande, une trace Python nue est un
    mauvais message d'erreur. Ce wrapper garde les deux usages.
    """
    try:
        return fn(*a, **kw)
    except ValueError as exc:
        sys.exit(f"ERREUR: {exc}")


def guard_single_gpu() -> torch.device:
    """Garde-fou HARD : exactement 1 GPU visible (carte designee par son identite)."""
    if not torch.cuda.is_available():
        sys.exit("ERREUR: CUDA indisponible — ce pipeline exige un GPU.")
    n = torch.cuda.device_count()
    if n != 1:
        sys.exit(f"ERREUR: {n} GPUs visibles — lancer avec UNE seule carte, "
                 "designee par son identite : CUDA_VISIBLE_DEVICES=GPU-<uuid> "
                 "(identifiant lu par `nvidia-smi -L` ; sur ai-01, ecarter les "
                 "cartes qui portent le vLLM de la flotte).")
    name = torch.cuda.get_device_name(0)
    total = torch.cuda.get_device_properties(0).total_memory / 2**30
    print(f"[gpu] 1 GPU visible : {name} ({total:.1f} GiB)")
    return torch.device("cuda:0")


def find_decoder_layers(model: torch.nn.Module, n_layers_hint: int | None) -> torch.nn.ModuleList:
    """Localise la ModuleList des couches decodeur TEXTE, robuste aux wrappers.

    Qwen3_5ForConditionalGeneration peut imbriquer un language_model ET une tour
    vision (image_token_id present dans la config) : on score les candidates au
    lieu de prendre la plus longue aveuglement."""
    candidates = []
    for name, module in model.named_modules():
        if isinstance(module, torch.nn.ModuleList) and len(module) >= 8:
            cls0 = type(module[0]).__name__
            score = 0
            if "DecoderLayer" in cls0:
                score += 4
            if any(t in name for t in ("language_model", "text_model")):
                score += 2
            if "visual" in name or "vision" in name or "Vision" in cls0:
                score -= 4
            if n_layers_hint and len(module) == n_layers_hint:
                score += 2
            candidates.append((score, len(module), name, module))
    if not candidates:
        sys.exit("ERREUR: impossible de localiser les couches decodeur.")
    score, n, name, layers = max(candidates, key=lambda c: (c[0], c[1]))
    print(f"[model] couches decodeur : '{name}' ({n} couches, "
          f"classe={type(layers[0]).__name__}, score={score})")
    return layers


def fetch_sae_config(sae_repo: str) -> dict:
    """Telcharge le ``config.json`` du depot SAE et rend ses champs-cles.

    Le depot Qwen-Scope publie un ``config.json`` a la racine (cf ``app.py``
    officiel) avec au moins ``d_model``, ``d_sae``, ``k``, ``num_layers``,
    ``hook_point``. On isole ces quatre champs-ci : le script d'extraction
    n'en a besoin que pour verifier la compatibilite top-k (ce depot =
    L0_50 ou L0_100 ?) et le d_model (deja couvert par
    :func:`ict.sae_traces.check_sae_model_match`, mais ici on en a besoin
    avant le telechargement du ``layer{L}.sae.pt``).

    Echec reseau : la garde ``assert_sae_topk_compatible`` devient
    inapplicable, donc on le dit a l'appelant plutot que de deriver en
    silence sur un defaut hardcode (k=50) — c'est precisement le defaut
    silencieux que la garde ferme.
    """
    from huggingface_hub import hf_hub_download
    try:
        cfg_path = hf_hub_download(sae_repo, "config.json")
    except Exception as exc:
        raise FileNotFoundError(
            f"impossible de telecharger config.json du depot SAE {sae_repo!r} : "
            f"{exc}. La detection automatique du k officiel necessite ce "
            f"fichier ; sans lui, --k doit etre passe en CLI explicitement "
            f"et --allow-k-override active (cf etape 2 PT-12, #10289)."
        ) from exc
    with open(cfg_path) as f:
        cfg = json.load(f)
    return {
        "d_model": int(cfg["d_model"]),
        "d_sae": int(cfg["d_sae"]),
        "k": int(cfg.get("k", cfg.get("top_k", 50))),
        "num_layers": int(cfg.get("num_layers", cfg.get("n_layers", 0))),
        # Le modele sur lequel le SAE a ete appris. Les depots Qwen-Scope le
        # publient ; sans cette cle, l'appariement ne peut pas etre verifie
        # (cf :func:`ict.sae_traces.check_sae_pairing`).
        "base_model": str(cfg.get("base_model") or ""),
    }


def model_facts_from_config(cfg) -> dict:
    """Faits d'architecture d'un ``AutoConfig`` : d_model, couches, vocabulaire.

    Les modeles Qwen3.5 imbriquent leur configuration sous ``text_config`` ;
    on lit donc ce niveau d'abord, comme le fait deja
    ``scripts/extract_sae_fidelity.py``.
    """
    text_cfg = getattr(cfg, "text_config", cfg)
    vocab = int(getattr(text_cfg, "vocab_size", 0) or 0)
    return {
        "d_model": int(getattr(text_cfg, "hidden_size", 0) or 0),
        "n_layers": int(getattr(text_cfg, "num_hidden_layers", 0) or 0),
        "vocab_size": vocab or None,
    }


def declared_lineage(model_id: str) -> str | None:
    """Modele de base declare par la carte HF du modele vise.

    Les cartes des modeles post-entraines portent une balise
    ``base_model:finetune:<base>`` (par exemple ``Qwen/Qwen3-1.7B`` pour
    ``Qwen/Qwen3-1.7B-Base``). C'est la **seule** preuve disponible que deux
    modeles sont des jumeaux : leur ``config.json`` ne dit rien de la
    descendance (mesure : les deux ``config.json`` de la paire 1,7 B sont
    identiques sur l'architecture et ne portent aucun champ ``base_model``).

    Renvoie ``None`` quand la carte ne declare aucune lignee : c'est une
    information, pas une panne — l'appelant decide alors ce qu'il en fait.
    """
    from huggingface_hub import model_info
    try:
        info = model_info(model_id)
    except Exception as exc:  # noqa: BLE001
        print(f"[lignee] impossible de lire la carte de {model_id} : {exc}")
        return None
    for tag in (info.tags or []):
        if not tag.startswith("base_model:"):
            continue
        value = tag.split(":", 1)[1].strip()
        if value.startswith("finetune:"):
            value = value.split(":", 1)[1].strip()
        if value:
            return value
    return None


def normalize_w_dec(w_dec: torch.Tensor, w_enc: torch.Tensor) -> torch.Tensor:
    """Normalise W_dec vers [d_sae, d_model] (lignes = features), #12940.

    Layout heterogene des releases : les checkpoints W32K (1.7B et 2B,
    verifies firsthand) stockent W_dec [d_model, d_sae] ; les autres
    [d_sae, d_model]. Sans normalisation, l'indexation ``W_dec[clamp_ids]``
    du hook de clamp designe des LIGNES du residual stream (0..d_model-1)
    au lieu des directions decodees des features visees — IndexError si un
    clamp_id depasse d_model, silencieusement faux sinon. Meme correctif que
    ``extract_sae_fidelity.py`` (PR #12938).

    Fusion rebase 2026-08-29 avec #12945 : la decision de layout passe par
    le predicat partage :func:`ict.sae_traces.w_dec_needs_transpose` — le
    cas carre (d_model == d_sae) est REFUSE en ValueError au lieu du pari
    silencieux de la premiere version, et la transposition effective est
    journalisee (confirmation pre-Gate-24 des layouts par release).
    """
    if w_dec_needs_transpose(tuple(w_dec.shape), w_enc.shape[1]):
        print(f"[sae] W_dec {tuple(w_dec.shape)} = [d_model, d_sae] detecte "
              f"-> normalise {tuple(w_dec.t().shape)} = [d_sae, d_model] "
              "(clamp Gate 24 : l'indexation par feature exige ce layout)")
        return w_dec.t().contiguous()
    return w_dec


def load_sae(sae_repo: str, layer: int, device: torch.device):
    """Telecharge et charge le checkpoint SAE de la couche demandee.

    Convention Qwen-Scope (app.py officiel) : dict avec W_enc [d_sae, d_model],
    b_enc [d_sae] (+ W_dec/b_dec pour la reconstruction/le clamp). W_dec est
    rendu en [d_sae, d_model] quelle que soit la release (cf
    :func:`normalize_w_dec`, #12940) — l'indexation par feature est garantie."""
    from huggingface_hub import hf_hub_download
    path = hf_hub_download(sae_repo, f"layer{layer}.sae.pt")
    sae = torch.load(path, map_location="cpu", weights_only=True)
    print(f"[sae] {sae_repo} layer{layer} — cles : "
          f"{ {k: tuple(v.shape) for k, v in sae.items() if hasattr(v, 'shape')} }")
    w_enc = sae["W_enc"].to(torch.float32)          # [d_sae, d_model]
    b_enc = sae["b_enc"].to(torch.float32)          # [d_sae]
    w_dec = sae.get("W_dec")
    if w_dec is not None:
        w_dec = normalize_w_dec(w_dec.to(torch.float32), w_enc)
    b_dec = sae.get("b_dec")
    if b_dec is not None:
        b_dec = b_dec.to(torch.float32)              # [d_model]
    return {"W_enc": w_enc, "b_enc": b_enc, "W_dec": w_dec, "b_dec": b_dec,
            "path": path}


def sae_encode_topk(hidden: torch.Tensor, sae: dict, k: int = 50):
    """Encode top-k fidele a app.py : pre = h @ W_enc.T + b_enc ; relu ; top-k.

    ``k`` est explicite : la valeur par defaut (50) reflete le depot de
    reference ``W64K-L0_50``, mais un appelant qui passe un SAE
    ``W32K-L0_100`` DOIT specifier ``k=100`` — la garde
    :func:`ict.sae_traces.assert_sae_topk_compatible` refuse le
    desaccord avant d'arriver ici.
    """
    pre = hidden @ sae["W_enc"].T + sae["b_enc"]     # [T, d_sae]
    acts = torch.relu(pre)
    vals, ids = torch.topk(acts, k, dim=-1)
    return ids.to(torch.int32), vals


def apply_control_permutation(model: torch.nn.Module, seed: int) -> None:
    """Modele-controle : permute les lignes de l'input embedding (seedee).

    Detruit l'appariement token->sens en preservant l'architecture entrainee et
    la distribution marginale des embeddings (controle sanctionne par #5101)."""
    emb = model.get_input_embeddings()
    g = torch.Generator(device="cpu").manual_seed(seed)
    perm = torch.randperm(emb.weight.shape[0], generator=g)
    with torch.no_grad():
        emb.weight.copy_(emb.weight[perm.to(emb.weight.device)])
    print(f"[control] input embeddings permutes ({emb.weight.shape[0]} lignes, seed={seed})")


def random_panel_control(panel_ids: list[int], d_sae: int, seed: int) -> list[int]:
    """Controle permute du panel (phase 6 #8236) : meme NOMBRE de features,
    tire uniformement hors du panel differentiel, seed reproductible.

    La question : la reponse super-lineaire mesuree au 2B est-elle portee par
    CE panel (features differentielles code/prose) ou par n'importe quel
    ensemble de meme taille ? Permuter la liste elle-meme serait un no-op (la
    somme acts @ W_dec est invariante a l'ordre) — le controle exige un
    TIRAGE, pas une permutation. La norme effective du clamp n'est PAS
    appariee (features inactives contribuent 0) : c'est mesure et rapporte en
    aval, pas masque."""
    if len(panel_ids) >= d_sae:
        raise ValueError(
            f"panel ({len(panel_ids)} features) >= d_sae ({d_sae}) : "
            "aucun candidat pour le tirage de controle.")
    excluded = set(panel_ids)
    pool = [i for i in range(d_sae) if i not in excluded]
    rng = random.Random(seed)
    return sorted(rng.sample(pool, len(panel_ids)))


def ref_activity(path: Path) -> tuple[np.ndarray, dict]:
    """Activite moyenne par feature depuis une trace de reference mi-reseau.

    MEME statistique que la derivation du panel (notebook ICT-42, cellule de
    re-derivation) : moyenne des jeux ``code_python`` et ``prose_fr``, |act|
    accumulee par token sur tous les prompts du jeu. Retourne (activite
    dense [d_sae], meta de la trace) — la meta porte ``layer``, verifiee par
    l'appelant contre la couche d'inoculation."""
    z = np.load(path, allow_pickle=False)
    meta = json.loads(str(z["__meta__"]))
    d_sae = int(meta["d_sae"])
    act = np.zeros(d_sae, dtype=np.float64)
    for set_name in ("code_python", "prose_fr"):
        keys = sorted(k for k in z.files
                      if k.startswith(set_name + "__") and k.endswith("__topk_ids"))
        if not keys:
            raise ValueError(f"{path.name} ne contient aucun prompt du jeu "
                             f"{set_name} : pas d'activite derivable.")
        n_tok, hits = 0, np.zeros(d_sae, dtype=np.float64)
        for k in keys:
            ids = z[k].astype(np.int64).ravel()
            vals = z[k.rsplit("ids", 1)[0] + "vals"].astype(np.float64).ravel()
            np.add.at(hits, ids, vals)
            n_tok += ids.shape[0]
        act += hits / max(n_tok, 1)
    return act / 2.0, meta


def matched_activity_panel(panel_ids: list[int], activity: np.ndarray, seed: int,
                           band: float = 2.0) -> tuple[list[int], dict]:
    """Controle apparie en norme (phase 6b #8236) : tire le panel de controle
    dans la bande d'activite [m/band, m*band] autour de la moyenne m du panel
    differentiel, hors du panel, seed reproductible.

    Repond au confondant MESURE en phase 6 (tirage uniforme 80x-770x moins
    actif que le panel a la couche d'inoculation) : ici la norme effective du
    clamp est appariee PAR CONSTRUCTION, pas seulement mesuree en aval. Le
    facteur de bande garde un pool assez large pour ne pas echantillonner un
    quasi-clone du panel par accident statistique."""
    m = float(np.mean(activity[panel_ids]))
    lo, hi = m / band, m * band
    excluded = set(panel_ids)
    pool = [i for i in range(len(activity))
            if i not in excluded and lo <= float(activity[i]) <= hi]
    if len(pool) < len(panel_ids):
        raise ValueError(
            f"pool apparie insuffisant ({len(pool)} candidats dans la bande "
            f"[{lo:.3g}, {hi:.3g}] pour {len(panel_ids)} features) : elargir "
            "le facteur de bande.")
    rng = random.Random(seed)
    draw = sorted(rng.sample(pool, len(panel_ids)))
    stats = {"band": (lo, hi), "pool": len(pool), "act_panel": m,
             "act_draw": float(np.mean(activity[draw]))}
    return draw, stats


class ResidCapture:
    """Hook forward sur une couche decodeur : capture le resid_post et,
    optionnellement, clampe des features SAE (Gate 24) en soustrayant leur
    contribution decodeur du residual stream, a intensite parametree
    ``clamp_scale`` (pilote #8236)."""

    def __init__(self, sae: dict | None = None, clamp_ids: list[int] | None = None,
                 clamp_scale: float = 1.0):
        self.hidden: torch.Tensor | None = None
        self.clamp_ids = clamp_ids or []
        self.clamp_scale = clamp_scale
        self.sae = sae
        if self.clamp_ids and (sae is None or sae["W_dec"] is None):
            sys.exit("ERREUR: --clamp-ids exige W_dec dans le checkpoint SAE.")

    def __call__(self, module, inputs, output):
        out = output[0] if isinstance(output, tuple) else output   # [B, T, d]
        if not self.clamp_ids:
            self.hidden = out.detach()[0].to(torch.float32).cpu()  # [T, d]
            return output
        # Clamp causal : h' = h - alpha * somme_i acts_i * W_dec[i]. alpha=1
        # annule exactement les features visees (comportement Gate 24
        # historique) ; alpha<1 = inoculation partielle dont le balayage
        # expose la bifurcation (#8236). W_dec est garanti [d_sae, d_model]
        # par load_sae/normalize_w_dec (#12940) : indexer par clamp_ids
        # (features) y designe les directions decodees, pas des lignes du
        # residual stream.
        h32 = out.detach().to(torch.float32).cpu()                 # [B, T, d]
        w_enc = self.sae["W_enc"][self.clamp_ids]                  # [C, d]
        b_enc = self.sae["b_enc"][self.clamp_ids]                  # [C]
        acts = torch.relu(h32 @ w_enc.T + b_enc)                   # [B, T, C]
        delta = acts @ self.sae["W_dec"][self.clamp_ids]           # [B, T, d]
        h_clamped = h32 - self.clamp_scale * delta                 # [B, T, d] fp32
        # Capture APRES le clamp : la trace enregistree est celle du modele
        # ablate. Capturer l'etat anterieur (avant clamp sur la meme couche)
        # rendait le clamp invisible dans la trace -- les traces "clampees"
        # sortaient byte-identiques aux intactes (mesure Gate 24 #5635 :
        # 0/134950 valeurs differentes). La trace d'ablation doit refleter
        # l'intervention, sinon Gates 22-23 mesurent le modele intact.
        self.hidden = h_clamped[0]                                 # [T, d]
        h_new = h_clamped.to(out.dtype).to(out.device)
        if isinstance(output, tuple):
            return (h_new,) + tuple(output[1:])
        return h_new


class ClampHook:
    """Hook d'INOCULATION seule (pilote #8236, jalon 3) : modifie le residual
    stream a la couche d'inoculation sans rien capturer.

    Separe de :class:`ResidCapture` parce que la mesure de bifurcation vit en
    AVAL de l'inoculation : capturer la couche du clamp ne montrerait que la
    perturbation injectee elle-meme (alpha * delta), pas sa propagation
    non-lineaire par les couches suivantes. Le protocole pilote inocule a
    ``--clamp-frac`` (defaut mi-reseau) et lit a ``--read-frac`` (defaut
    resid final) via :class:`CaptureHook`.

    ``alpha_fn`` (hysteresis multi-passes, limite 1 du pilote) : callable
    ``T -> numpy[T]`` produisant l'intensite PAR TOKEN (cf
    :func:`ict.sae_traces.ramp_alpha`). Quand il est fourni, il remplace
    ``clamp_scale`` : h' = h - alpha(t) * delta, la perturbation monte puis
    descend sur le meme contexte. ``last_alpha`` expose le profil effectif du
    dernier prompt — le pipeline le stocke dans la trace pour que le banc
    GPU-free trace divergence(t) contre alpha(t) sans re-deriver la phase."""

    def __init__(self, sae: dict, clamp_ids: list[int], clamp_scale: float,
                 alpha_fn=None):
        if sae["W_dec"] is None:
            sys.exit("ERREUR: --clamp-ids exige W_dec dans le checkpoint SAE.")
        self.clamp_scale = clamp_scale
        self.alpha_fn = alpha_fn
        self.last_alpha = None          # profil [T] du dernier prompt (numpy)
        # Tranche du panel memoisee une fois (le hook tourne par prompt) :
        # W_enc/W_dec du SAE de la couche D'INOCULATION, indexes par feature.
        self.w_enc = sae["W_enc"][clamp_ids]          # [C, d]
        self.b_enc = sae["b_enc"][clamp_ids]          # [C]
        self.w_dec = sae["W_dec"][clamp_ids]          # [C, d]

    def __call__(self, module, inputs, output):
        out = output[0] if isinstance(output, tuple) else output   # [B, T, d]
        if self.alpha_fn is None and self.clamp_scale == 0.0:
            return output                    # controle de plomberie : hook muet
        h32 = out.detach().to(torch.float32).cpu()                 # [B, T, d]
        acts = torch.relu(h32 @ self.w_enc.T + self.b_enc)         # [B, T, C]
        delta = acts @ self.w_dec                                  # [B, T, d]
        if self.alpha_fn is not None:
            alpha_np = self.alpha_fn(int(out.shape[1]))            # [T] numpy
            self.last_alpha = alpha_np
            a = torch.from_numpy(alpha_np).to(h32.dtype)           # [T]
            h_new = (h32 - a[None, :, None] * delta)               # [B, T, d]
        else:
            self.last_alpha = None
            h_new = h32 - self.clamp_scale * delta
        h_new = h_new.to(out.dtype).to(out.device)
        if isinstance(output, tuple):
            return (h_new,) + tuple(output[1:])
        return h_new


class CaptureHook:
    """Hook de LECTURE seule : capture le resid_post sans le modifier.

    Utilise a la couche de lecture du protocole d'inoculation (#8236) — la
    capture et l'inoculation vivent sur des couches distinctes."""

    def __init__(self):
        self.hidden: torch.Tensor | None = None

    def __call__(self, module, inputs, output):
        out = output[0] if isinstance(output, tuple) else output   # [B, T, d]
        self.hidden = out.detach()[0].to(torch.float32).cpu()      # [T, d]
        return output


def main() -> None:
    args = parse_args()
    t0 = time.time()
    torch.manual_seed(args.seed)
    device = guard_single_gpu()
    clamp_ids = [int(x) for x in args.clamp_ids.split(",") if x.strip()]
    if args.clamp_scale != 1.0 and not clamp_ids:
        sys.exit("ERREUR: --clamp-scale exige --clamp-ids : une intensite de "
                 "clamp n'a de sens que pour un clamp.")
    if not 0.0 <= args.clamp_scale <= 1.0:
        sys.exit(f"ERREUR: --clamp-scale={args.clamp_scale} hors bornes [0, 1] "
                 "(protocole d'inoculation #8236 : alpha>1 sur-clampe, signe "
                 "inverse de la contribution decodee).")
    if args.clamp_ramp is not None:
        if not clamp_ids:
            sys.exit("ERREUR: --clamp-ramp exige --clamp-ids : le profil module "
                     "un clamp, il ne cree pas un panel.")
        if args.clamp_scale != 1.0:
            sys.exit("ERREUR: --clamp-ramp et --clamp-scale=<alpha> sont "
                     "exclusifs : la rampe alpha(t) REMPLACE l'intensite "
                     "constante, pas les deux a la fois.")
        if args.clamp_ramp < 1:
            sys.exit(f"ERREUR: --clamp-ramp={args.clamp_ramp} : au moins 1 "
                     "cycle (montee + descente) — pour inoculer puis relacher, "
                     "il faut un passage complet.")
        if not 0.0 < args.ramp_peak <= 1.0:
            sys.exit(f"ERREUR: --ramp-peak={args.ramp_peak} hors bornes (0, 1] "
                     "(meme protocole que --clamp-scale : >1 sur-clampe).")
        if args.clamp_frac is None and args.read_frac is None:
            sys.exit("ERREUR: --clamp-ramp exige le mode inoculation "
                     "(--clamp-frac et/ou --read-frac) : l'hysteresis se "
                     "mesure en AVAL de l'inoculation, comme la bifurcation.")
    clamp_witness = None
    if args.clamp_band is not None:
        # Temoin negatif ICT-42e (#20772) : toutes les validations de
        # geometrie passent par l'organe (ramp_band_mask leve lui-meme) —
        # ici AVANT tout chargement de poids, une spec fausse ne coute rien.
        if not clamp_ids:
            sys.exit("ERREUR: --clamp-band exige --clamp-ids : le temoin "
                     "module un clamp, il ne cree pas un panel.")
        if args.clamp_ramp is not None:
            sys.exit("ERREUR: --clamp-band et --clamp-ramp sont exclusifs : "
                     "le temoin REMPLACE la trajectoire rampante par une "
                     "passe reinitialisee, pas les deux a la fois.")
        if args.clamp_scale != 1.0:
            sys.exit("ERREUR: --clamp-band et --clamp-scale=<alpha> sont "
                     "exclusifs : l'intensite du temoin est celle de la "
                     "bande, pas une constante globale.")
        if args.clamp_frac is None and args.read_frac is None:
            sys.exit("ERREUR: --clamp-band exige le mode inoculation "
                     "(--clamp-frac et/ou --read-frac) : le temoin se mesure "
                     "en AVAL de l'inoculation, comme la rampe.")
        parts = str(args.clamp_band).split(":")
        try:
            if len(parts) != 5:
                raise ValueError("5 champs CYCLES:CYCLE:BRANCH:BAND:N attendus "
                                 f"({len(parts)} recus).")
            w_cycles, w_cycle = int(parts[0]), int(parts[1])
            w_branch, w_band, w_n = parts[2], int(parts[3]), int(parts[4])
            ramp_band_mask(8, w_cycles, w_cycle, w_branch, w_band, w_n)
        except ValueError as e:
            sys.exit(f"ERREUR: --clamp-band={args.clamp_band!r} hors protocole : {e}")
        clamp_witness = (w_cycles, w_cycle, w_branch, w_band, w_n)

    from transformers import AutoConfig, AutoModelForCausalLM, AutoTokenizer

    print(f"[load] config {args.model} ...")
    cfg = AutoConfig.from_pretrained(args.model)
    text_cfg = getattr(cfg, "text_config", cfg)
    n_layers = getattr(text_cfg, "num_hidden_layers", None)
    d_model = getattr(text_cfg, "hidden_size", None)
    print(f"[model] model_type={cfg.model_type} n_layers={n_layers} d_model={d_model}")

    # --- Gardes cross-echelle, AVANT tout chargement de poids -------------- #
    # Toutes echouent sur la seule config (quelques Ko) : un mauvais couple
    # couche/echelle, un checkpoint quantifie ou une trace deja presente sont
    # detectes en secondes, pas apres 20 GiB de poids et une passe complete.
    # Mode INOCULATION (#8236, jalon 3) : deux couches distinctes — celle ou
    # on inocule (clamp) et celle ou on lit (read). Capturer la couche du
    # clamp ne montrerait que la perturbation injectee ; la bifurcation vit
    # dans la propagation non lineaire clamp->read.
    inoculation = bool(clamp_ids) and (args.clamp_frac is not None
                                       or args.read_frac is not None)
    if inoculation and (args.layer is not None or args.layer_frac is not None):
        sys.exit("ERREUR: mode inoculation (--clamp-frac/--read-frac) : la "
                 "couche de capture est la couche de LECTURE (--read-frac), "
                 "pas --layer/--layer-frac.")
    if args.clamp_frac is not None and not clamp_ids:
        sys.exit("ERREUR: --clamp-frac exige --clamp-ids.")
    if args.read_frac is not None and not clamp_ids:
        sys.exit("ERREUR: --read-frac exige --clamp-ids (mode inoculation).")
    if args.random_panel is not None and not clamp_ids:
        sys.exit("ERREUR: --random-panel exige --clamp-ids : le panel fournit la "
                 "taille du tirage et les ids a exclure.")
    if args.matched_panel is not None and not clamp_ids:
        sys.exit("ERREUR: --matched-panel exige --clamp-ids : le panel fournit la "
                 "taille du tirage, les ids exclus et l'activite cible.")
    if args.matched_panel is not None and not args.activity_from:
        sys.exit("ERREUR: --matched-panel exige --activity-from : la bande "
                 "d'activite se construit depuis une trace de reference.")
    if args.activity_from and args.matched_panel is None:
        sys.exit("ERREUR: --activity-from n'a de sens qu'avec --matched-panel.")
    if args.random_panel is not None and args.matched_panel is not None:
        sys.exit("ERREUR: --random-panel et --matched-panel sont deux controles "
                 "distincts : un seul tirage par trace.")
    if inoculation:
        clamp_depth = _guard(resolve_capture_layer, n_layers, None,
                             args.clamp_frac if args.clamp_frac is not None
                             else 0.5)
        if args.read_frac is not None:
            read_depth = _guard(resolve_capture_layer, n_layers, None,
                                args.read_frac)
        else:
            read_depth = _guard(resolve_capture_layer, n_layers,
                                n_layers - 1, None)
        if read_depth["layer"] <= clamp_depth["layer"]:
            sys.exit(f"ERREUR: couche de lecture ({read_depth['layer']}) "
                     f"<= couche d'inoculation ({clamp_depth['layer']}) : la "
                     "mesure de propagation exige read STRICTEMENT apres clamp.")
        depth = read_depth
        print(f"[inoc] inoculation couche {clamp_depth['layer']}/{n_layers - 1} "
              f"(frac {clamp_depth['layer_frac']:.3f}), lecture couche "
              f"{read_depth['layer']}/{n_layers - 1} "
              f"(frac {read_depth['layer_frac']:.3f})")
    else:
        depth = _guard(resolve_capture_layer, n_layers, args.layer, args.layer_frac) \
            if (args.layer is not None or args.layer_frac is not None) \
            else _guard(resolve_capture_layer, n_layers, DEFAULT_LAYER, None)
    layer = depth["layer"]
    if not inoculation:
        print(f"[depth] couche {layer}/{n_layers - 1} "
              f"(profondeur relative {depth['layer_frac']:.3f})")

    _guard(assert_bf16_readout,
           getattr(cfg, "quantization_config", None),
           args.allow_quantized_readout)

    # --- Garde cross-L0 (L0_50 vs L0_100) : le k encode DOIT etre le k ---- #
    # officiel du SAE. Defaut silencieux ferme ici, cf etape 2 PT-12 #10289.
    # On recupere le k officiel via config.json (qq Ko) avant tout chargement
    # de poids — un refus ici ne coute rien.
    sae_cfg = _guard(fetch_sae_config, args.sae_repo)

    # --- Garde d'appariement SAE / modele (#35181) ------------------------- #
    # `check_sae_model_match` ne compare que d_model, et 2048 est partage par
    # Qwen3-1.7B-Base (28 couches) et Qwen3.5-2B-Base (24 couches) : un SAE
    # du 1,7 B passe donc la garde sur le 2 B et lit les features a la
    # mauvaise profondeur, sans lever la moindre erreur. La garde
    # d'appariement exige l'identite du modele de base ; en mode jumeau
    # (--allow-sibling) elle exige la lignee declaree ET l'egalite
    # d'architecture avec le modele de base.
    model_facts = model_facts_from_config(cfg)
    base_facts = None
    lineage = None
    if args.allow_sibling:
        base_id = str(sae_cfg.get("base_model") or "")
        lineage = declared_lineage(args.model)
        if base_id:
            try:
                base_facts = model_facts_from_config(
                    AutoConfig.from_pretrained(base_id))
            except Exception as exc:  # noqa: BLE001
                print(f"[appariement] architecture du modele de base "
                      f"inconnue ({base_id}) : {exc}")
    pairing = _guard(check_sae_pairing, sae_cfg, model_facts, args.model,
                     args.sae_repo, args.allow_sibling, base_facts, lineage)
    print(f"[appariement] mode={pairing['mode']} "
          f"sae_ appris sur {pairing['base_model']} / modele vise "
          f"{pairing['model']} (d_model={pairing['d_model']}, "
          f"couches={pairing['n_layers']})")

    k_official = int(sae_cfg["k"])
    if args.k is None:
        k = k_official
        print(f"[k] auto-detecte depuis {args.sae_repo} : k={k}")
    else:
        k = int(args.k)
        if not args.allow_k_override:
            _guard(assert_sae_topk_compatible, k_official, k)
            print(f"[k] explicite {k} = officiel {args.sae_repo} : OK")
        else:
            print(f"[k] OVERRIDE explicite {k} != officiel {k_official} : "
                  f"sortie non comparable a la release officielle")

    out_path: Path | None = None
    if args.stage == "full":
        out_dir = Path(args.out_dir)
        out_dir.mkdir(parents=True, exist_ok=True)
        out_path = out_dir / trace_filename(
            args.variant, layer, model=args.model, default_model=DEFAULT_MODEL,
            n_layers=n_layers, n_clamp=len(clamp_ids),
            clamp_scale=args.clamp_scale, prefix=args.prefix,
            clamp_ramp=(None if args.clamp_ramp is None
                        else (int(args.clamp_ramp), float(args.ramp_peak))),
            clamp_witness=clamp_witness)
        if out_path.exists() and not args.overwrite:
            sys.exit(f"ERREUR: {out_path} existe deja. Deux runs d'echelles "
                     "differentes ne doivent jamais partager un nom : verifier "
                     "que --model/--layer sont ceux voulus, puis --overwrite "
                     "pour ecraser deliberement.")
        print(f"[out] cible {out_path.name}")

    print(f"[load] {args.model} (bf16, forward-only) ...")
    tokenizer = AutoTokenizer.from_pretrained(args.model)
    kwargs: dict = {"dtype": torch.bfloat16}
    # Placement direct sur la carte : `device_map` ecrit chaque tenseur a sa
    # destination au moment de la lecture du checkpoint. Sans lui,
    # transformers materialise d'abord la copie CPU complete du state dict
    # (puis un `.to(device)` la recopie).
    # Rattachement a l'erreur 1455 (os error, `safe_open`) du siege
    # `myia-po-2024` : SUPPOSE, non mesure -- `safe_open` projette le
    # fichier de poids avant toute copie CPU. La mesure de la charge de
    # commit au pic sur la carte 8 Go de ce siege est demandee a
    # `myia-po-2024:CoursIA-2` (protocole dans le body de la PR).
    kwargs["device_map"] = {"": device}
    if args.attn:
        kwargs["attn_implementation"] = args.attn
    model = AutoModelForCausalLM.from_pretrained(args.model, **kwargs)
    model.eval()
    print(f"[model] classe={type(model).__name__} "
          f"vram={torch.cuda.memory_allocated() / 2**30:.1f} GiB")

    if args.variant == "control":
        apply_control_permutation(model, args.seed)

    sae = load_sae(args.sae_repo, layer, device)
    # Remplace un ``assert`` nu : il disparaissait sous ``python -O`` et son
    # message ne disait pas quoi apparier.
    _guard(check_sae_model_match, int(sae["W_enc"].shape[1]), int(d_model),
           args.sae_repo, args.model)

    if args.random_panel is not None:
        # Controle permute (phase 6 #8236) : remplace le panel AVANT la
        # construction du hook et du nom de trace (n_clamp inchange, la
        # distinction de nom passe par --prefix). Les ids remplaces finissent
        # dans la meta "clamp_ids" ; le seed de controle est trace ci-dessous.
        panel_original = list(clamp_ids)
        clamp_ids = random_panel_control(clamp_ids, int(sae["W_enc"].shape[0]),
                                         args.random_panel)
        print(f"[panel-controle] {len(clamp_ids)} features tirees hors du panel "
              f"differentiel (seed {args.random_panel}) ; panel d'origine "
              f"conserve dans la meta 'random_panel_excluded'.")

    mstats: dict | None = None
    if args.matched_panel is not None:
        # Controle apparie en norme (phase 6b #8236) : la bande d'activite se
        # construit depuis la reference mi-reseau, qui DOIT etre a la couche
        # d'inoculation — sinon l'appariement s'annonce sur une autre echelle.
        ref_path = Path(args.activity_from)
        if not ref_path.exists():
            sys.exit(f"ERREUR: --activity-from introuvable : {ref_path}")
        activity, ref_meta = ref_activity(ref_path)
        clamp_layer_now = clamp_depth["layer"] if inoculation else layer
        if int(ref_meta.get("layer", -1)) != int(clamp_layer_now):
            sys.exit(f"ERREUR: la reference {ref_path.name} est a la couche "
                     f"{ref_meta.get('layer')} != couche d'inoculation "
                     f"{clamp_layer_now} : l'activite doit etre mesuree la ou "
                     "le clamp s'applique.")
        d_sae_now = int(sae["W_enc"].shape[0])
        if int(ref_meta["d_sae"]) != d_sae_now:
            sys.exit(f"ERREUR: d_sae de la reference ({ref_meta['d_sae']}) != "
                     f"d_sae du SAE ({d_sae_now}).")
        panel_original = list(clamp_ids)
        clamp_ids, mstats = matched_activity_panel(
            clamp_ids, activity, args.matched_panel, band=args.matched_band)
        print(f"[panel-apparie] {len(clamp_ids)} features tirees dans la bande "
              f"d'activite [{mstats['band'][0]:.4g}, {mstats['band'][1]:.4g}] "
              f"(pool {mstats['pool']}, seed {args.matched_panel}) ; activite "
              f"moyenne panel {mstats['act_panel']:.4g} -> tirage "
              f"{mstats['act_draw']:.4g}.")

    layers = find_decoder_layers(model, n_layers)
    handles = []
    clamp_hook = None
    if inoculation:
        # Deux SAE (eventuellement le meme checkpoint si clamp == read, ce que
        # la garde read > clamp interdit ici) : les features du panel et le
        # hook vivent a la couche d'inoculation, l'encodage top-k de la trace
        # vit a la couche de lecture.
        clamp_layer = clamp_depth["layer"]
        sae_clamp = load_sae(args.sae_repo, clamp_layer, device)
        _guard(check_sae_model_match, int(sae_clamp["W_enc"].shape[1]),
               int(d_model), args.sae_repo, args.model)
        alpha_fn = None
        if clamp_witness is not None:
            w_cycles, w_cycle, w_branch, w_band, w_n = clamp_witness
            w_level = float(w_band) / float(w_n)
            alpha_fn = (lambda T: witness_alpha(
                T, ramp_band_mask(T, w_cycles, w_cycle, w_branch, w_band, w_n),
                w_level))
        elif args.clamp_ramp is not None:
            alpha_fn = (lambda T: ramp_alpha(T, cycles=int(args.clamp_ramp),
                                             peak=float(args.ramp_peak)))
        clamp_hook = ClampHook(sae_clamp, clamp_ids, args.clamp_scale,
                               alpha_fn=alpha_fn)
        handles.append(layers[clamp_layer].register_forward_hook(clamp_hook))
        capture = CaptureHook()
        handles.append(layers[layer].register_forward_hook(capture))
    else:
        capture = ResidCapture(sae=sae, clamp_ids=clamp_ids,
                               clamp_scale=args.clamp_scale)
        handles.append(layers[layer].register_forward_hook(capture))

    sets = PROMPT_SETS
    if args.prompts_json:
        with open(args.prompts_json, encoding="utf-8") as f:
            custom = json.load(f)
        if (not isinstance(custom, dict) or not custom or not all(
                isinstance(v, list) and v and all(isinstance(t, str) and t for t in v)
                for v in custom.values())):
            sys.exit("ERREUR: --prompts-json doit etre un dict non vide "
                     "{set_name: [textes non vides]}.")
        sets = custom
        print(f"[prompts] {len(sets)} jeux charges depuis {args.prompts_json} "
              f"({sum(len(v) for v in sets.values())} prompts)")
    if args.stage == "smoke":
        if args.prompts_json:
            sets = {k: v[:1] for k, v in list(sets.items())[:2]}
        else:
            sets = {"code_python": PROMPT_SETS["code_python"][:1],
                    "prose_fr": PROMPT_SETS["prose_fr"][:1]}

    arrays: dict[str, np.ndarray] = {}
    l0_all, tok_total = [], 0
    for set_name, prompts in sets.items():
        for i, text in enumerate(prompts):
            enc = tokenizer(text, return_tensors="pt").to(device)
            with torch.no_grad():
                model(**enc)
            hidden = capture.hidden                      # [T, d_model] fp32 CPU
            ids, vals = sae_encode_topk(hidden, sae, k=k)
            toks = tokenizer.convert_ids_to_tokens(enc["input_ids"][0].tolist())
            # Positions non-finies : un token (mesure : le BOS du 8B-Qwen3) peut
            # porter un residu dont TOUT le top-k est inf/nan. Une telle ligne
            # contamine les stats L0 et les panneaux differentiels en aval
            # (#12388 : 46/64 filtre-a-la-main vs 14/64 contamine). On l'exclut
            # a la capture, alignee sur ids/vals/tokens — la trace produite est
            # propre par construction, quelle que soit la machine.
            finite = torch.isfinite(vals).all(dim=-1)    # [T]
            # Profil alpha(t) du prompt courant (hysteresis) : aligne sur les
            # memes positions que ids/vals/tokens — le filtre non-fini
            # s'applique a lui aussi, sinon divergence(t) serait decalee d'un
            # token par position exclue.
            alpha_prof = (clamp_hook.last_alpha
                          if (args.clamp_ramp is not None
                              or clamp_witness is not None) else None)
            n_bad = int((~finite).sum())
            if n_bad:
                bad_pos = (~finite).nonzero().flatten().tolist()
                if n_bad > 0.05 * vals.shape[0]:
                    sys.exit(f"ERREUR: {set_name}__{i} : {n_bad}/{vals.shape[0]} "
                             f"positions top-k non-finies (> 5%) — chargement de "
                             f"poids probablement casse, pas un token isole. "
                             f"Positions : {bad_pos[:10]}")
                bad_toks = [toks[j] for j in bad_pos if j < len(toks)]
                print(f"[warn] {set_name}__{i} : {n_bad} position(s) top-k "
                      f"non-fini(es) EXCLUE(S) de la trace : pos {bad_pos[:5]} "
                      f"tokens {bad_toks[:5]}")
                hidden = hidden[finite]
                ids = ids[finite]
                vals = vals[finite]
                toks = [t for t, f in zip(toks, finite.tolist()) if f]
                if alpha_prof is not None:
                    alpha_prof = alpha_prof[finite.numpy().astype(bool)]
            l0 = (vals > 0).sum(dim=-1).float()
            l0_all.append(l0)
            tok_total += hidden.shape[0]
            key = f"{set_name}__{i}"
            arrays[f"{key}__topk_ids"] = ids.numpy()
            arrays[f"{key}__topk_vals"] = vals.to(torch.float16).numpy()
            # dtype unicode fixe (pas object) : le .npz committe se recharge sans
            # allow_pickle=True cote notebooks GPU-free.
            arrays[f"{key}__tokens"] = np.array(toks, dtype=str)
            # Profil d'inoculation par token (hysteresis #8236) : le banc
            # GPU-free trace divergence(t) contre alpha(t) sans re-deriver la
            # phase — la rampe est relative au prompt, pas au corpus.
            if alpha_prof is not None:
                arrays[f"{key}__alpha"] = alpha_prof.astype(np.float32)
            print(f"[trace] {key}: T={hidden.shape[0]} L0 moy={l0.mean():.1f} "
                  f"act max={vals.max():.2f}")
            if args.stage == "smoke":
                top5 = [(int(a), float(b)) for a, b in zip(ids[-1, :5], vals[-1, :5])]
                print(f"        top-5 features (dernier token) : {top5}")

    if args.stage == "smoke" and args.variant == "trained":
        # Sanity semantique : une generation greedy courte attrape un chargement
        # de poids errone (mapping de classe, shards manquants) que les stats
        # d'activation seules ne detecteraient pas. Sous inoculation, elle
        # documente AUSSI la degradation visible du texte (diagnostic gratuit
        # de catastrophe au niveau de la sortie) — d'ou sa place AVANT le
        # retrait des hooks : le clamp reste actif pendant la generation.
        probe = tokenizer("La capitale de la France est", return_tensors="pt").to(device)
        with torch.no_grad():
            gen = model.generate(**probe, max_new_tokens=12, do_sample=False)
        print(f"[sanity] greedy: {tokenizer.decode(gen[0], skip_special_tokens=True)!r}")

    for h in handles:
        h.remove()

    l0_cat = torch.cat(l0_all)
    print(f"\n[sanity] {tok_total} tokens, L0 moyen={l0_cat.mean():.2f} "
          f"(attendu ~{k}), min={l0_cat.min():.0f}, max={l0_cat.max():.0f}")
    print(f"[sanity] vram pic={torch.cuda.max_memory_allocated() / 2**30:.1f} GiB")

    if args.stage == "full":
        out = out_path                       # resolu et verifie avant le chargement
        meta = {
            "model": args.model, "sae_repo": args.sae_repo, "layer": layer,
            # Profondeur RELATIVE : c'est elle, pas l'index absolu, qui rend deux
            # traces d'echelles differentes comparables (#5105 / #7396).
            "n_layers": int(n_layers), "layer_frac": depth["layer_frac"],
            # d_sae EST la largeur du SAE (65536 pour W64K, 32768 pour W32K) :
            # pas de second champ synonyme, qui divergerait un jour. k EST le
            # top-k d'encodage (50 ou 100) capture ici, PAS recalcule a la lecture.
            "k": int(k), "k_official": int(k_official),
            "d_sae": int(sae["W_enc"].shape[0]), "d_model": int(d_model),
            "quantized_readout": bool(args.allow_quantized_readout),
            "variant": args.variant, "seed": args.seed, "clamp_ids": clamp_ids,
            # Controle permute (phase 6 #8236) : null par defaut ; sinon seed
            # du tirage + panel differentiel remplace (les clamp_ids ci-dessus
            # sont deja le panel de controle).
            "random_panel": (None if args.random_panel is None
                             else int(args.random_panel)),
            "random_panel_excluded": (None if args.random_panel is None
                                      else panel_original),
            # Controle apparie en norme (phase 6b #8236) : null par defaut ;
            # sinon seed du tirage, panel differentiel remplace, bande et
            # taille du pool candidat (les clamp_ids ci-dessus sont deja le
            # panel de controle apparie).
            "matched_panel": (None if args.matched_panel is None
                              else int(args.matched_panel)),
            "matched_panel_excluded": (None if args.matched_panel is None
                                       else panel_original),
            "matched_panel_band": (None if args.matched_panel is None
                                   else float(args.matched_band)),
            "matched_panel_pool": (None if args.matched_panel is None or mstats is None
                                   else int(mstats["pool"])),
            # Intensite du clamp (pilote #8236) : alpha=1.0 = annulation
            # exacte (Gate 24 historique) ; alpha<1 = inoculation partielle.
            # Sous rampe (hysteresis), l'intensite est PAR TOKEN : clamp_scale
            # devient null (une constante unique serait mensongere) et le
            # profil effectif vit dans les arrays {set}__{i}__alpha.
            "clamp_scale": (None if (args.clamp_ramp is not None
                                     or clamp_witness is not None)
                            else float(args.clamp_scale)),
            # Hysteresis multi-passes (limite 1 pilote ICT-42, #8236) : null
            # par defaut ; sinon profil triangulaire alpha(t) de cycles
            # montee+descente d'amplitude peak, repete sur chaque prompt.
            "clamp_ramp": (None if args.clamp_ramp is None
                           else {"cycles": int(args.clamp_ramp),
                                 "peak": float(args.ramp_peak)}),
            # Temoin negatif ICT-42e (#20772) : null par defaut ; sinon la
            # passe reinitialisee — bande BAND de la branche BRANCH (montee/
            # descente) du cycle CYCLE d'une geometrie de rampe CYCLES cycles,
            # intensite constante BAND/N_BANDS sur la bande, nulle ailleurs
            # (prefixe vierge par construction). Le niveau protocolaire vit
            # ici ET dans les arrays {set}__{i}__alpha.
            "clamp_band": (None if clamp_witness is None
                           else {"cycles": clamp_witness[0],
                                 "cycle": clamp_witness[1],
                                 "branch": clamp_witness[2],
                                 "band": clamp_witness[3],
                                 "n_bands": clamp_witness[4],
                                 "level": clamp_witness[3] / clamp_witness[4]}),
            # Mode inoculation : couche d'inoculation (SAE du hook) DISTINCTE
            # de la couche de lecture — "layer"/"layer_frac" ci-dessus
            # designent la lecture (SAE + encodage top-k de la trace). Null
            # hors mode inoculation.
            "clamp_layer": int(clamp_depth["layer"]) if inoculation else None,
            "read_layer": int(layer) if inoculation else None,
            "encode_convention": f"pre = h @ W_enc.T + b_enc ; relu ; topk({k}) "
                                 "(app.py officiel Qwen-Scope, pas de b_dec a l'encode)",
            "control_convention": "permutation seedee des lignes d'input embeddings",
            "prompt_sets": {k: len(v) for k, v in sets.items()},
            "n_tokens_total": tok_total,
            "date": _dt.datetime.now(_dt.timezone.utc).isoformat(timespec="seconds"),
        }
        arrays["__meta__"] = np.array(json.dumps(meta, ensure_ascii=False))
        np.savez_compressed(out, **arrays)
        print(f"[out] {out} ({out.stat().st_size / 2**20:.2f} MiB)")

    print(f"[done] stage={args.stage} variant={args.variant} "
          f"en {time.time() - t0:.0f}s")


if __name__ == "__main__":
    main()
