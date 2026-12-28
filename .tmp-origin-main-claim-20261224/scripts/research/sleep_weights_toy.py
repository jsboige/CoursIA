#!/usr/bin/env python3
"""Sujet jouet du volet A de PT-16 (#27376) : taches, modele et primitives d'entrainement.

Ce module porte le **sujet** du protocole scelle
`docs/genai/pt16-sleep-poids-protocole.md` (v1.3, empreinte portee par
l'executeur) : vocabulaire et gabarits de la section 4, modele a trois
niveaux de memoire de la section 3, et les primitives que l'executeur
enchaine — entrainement de veille, evaluation, Knowledge Seeding et
dreaming de la section 6.2. Il ne decide d'aucun bras, d'aucune porte et
d'aucun seuil : c'est le role de `sleep_weights_pilot.py`.

Il est separe de l'executeur pour une raison mesurable : le cliquet de
taille du depot (`scripts/ci/script_size_ceilings.d/`, plafond de 800
lignes pour un script neuf) voyait le module unique a 867 lignes. La
coupure suit le sujet — le sujet ici, la conduite de l'experience la-bas —
et non la longueur d'un fichier.

Conventions : identifiants et champs en anglais, prose et commentaires en
francais, aucun GPU visible : `CUDA_VISIBLE_DEVICES` est pose avant
l'import de `torch` (le protocole est CPU seulement).
"""

from __future__ import annotations

import hashlib
import math
import os
import random
from dataclasses import dataclass, replace

# `-1` et non une chaine vide : sous Windows, une valeur vide supprime la variable
# du processus, et le GPU redevient visible.
os.environ["CUDA_VISIBLE_DEVICES"] = "-1"

import torch  # noqa: E402
from torch import Tensor, nn  # noqa: E402
from torch.nn import functional as F  # noqa: E402

# --- Vocabulaire et gabarits (section 4) ---------------------------------------

PAD, BOS, EOS, UNK = 0, 1, 2, 3
LETTRES = (4, 5, 6, 7)
LETTRES_T = torch.tensor(LETTRES)
VALEUR0 = 8
ENTITE0 = VALEUR0 + 32
MOT0 = ENTITE0 + 120
TAILLE_VOCAB = MOT0 + 40

# Quarante jetons de mots de gabarit, tous utilises par les six gabarits.
MOTS = (
    "Quelle", "est", "la", "valeur", "de", "?",
    "Pour", "l", "entite", ",", "quelle", "faut-il", "retenir",
    "Indiquez", "bien", "associee", "a", ".", "ci-dessous",
    "correspond", "selon", "liste",
    "Donnez", "attribut", "s", "il", "vous", "plait",
    "L", "porte", "au", "juste", "d", "apres", "petite", "table", "donnee",
    "Reponse", ":", ")",
)
ID_MOT = {mot: MOT0 + i for i, mot in enumerate(MOTS)}

# Six gabarits : les quatre premiers servent a l'apprentissage des taches, les
# deux derniers sont tenus a part et portent la mesure hors distribution.
GABARITS = (
    (("Quelle", "est", "la", "valeur", "de"), ("?",)),
    (("Pour", "l", "entite"), (",", "quelle", "valeur", "faut-il", "retenir", "?")),
    (("Indiquez", "bien", "la", "valeur", "associee", "a"), ("ci-dessous", ".")),
    (("Quelle", "valeur", "correspond", "a"), ("selon", "la", "liste", "?")),
    (("Donnez", "l", "attribut", "de"), ("s", "il", "vous", "plait", ".")),
    (
        ("L", "entite"),
        ("porte", "quelle", "valeur", "au", "juste", "d", "apres", "la", "petite", "table", "donnee", "?"),
    ),
)
GABARITS_VUS = (0, 1, 2, 3)
GABARITS_TENUS = (4, 5)
PAR_COUPLE_TACHE0 = 8  # enonces d'apprentissage par (gabarit, entite) de la v1.2, completes en v1.3

# Enonce puis lettre de reponse : BOS + prefixe + entite + suffixe, 4 x 3, 2, puis 1.
LARGEUR = 1 + max(len(p) + 1 + len(s) for p, s in GABARITS) + 12 + 2 + 1


@dataclass(frozen=True)
class Config:
    """Valeurs scellees (sections 3, 4 et 6) ; les quatre dernieres sont calibrees (6.3)."""

    d_model: int = 64
    n_layers: int = 2
    n_heads: int = 4
    d_ff: int = 128
    max_len: int = 48
    rank_fast: int = 16
    rank_slow: int = 16
    n_experts: int = 3
    n_tasks: int = 3
    entities_pre: int = 48
    entities_task: int = 24
    train_pre: int = 64
    train_wake: int = 96
    identity: int = 8
    lr_pre: float = 1e-3
    lr_wake: float = 3e-3
    batch_pre: int = 128
    batch_wake: int = 64
    batch_sleep: int = 64
    alpha: float = 0.5
    lam: float = 0.5
    dreams: int = 16
    dream_top_k: int = 8
    dream_random: int = 4
    dream_isolated_steps: int = 5
    dream_restem_steps: int = 20
    lr_dream: float = 3e-3
    steps_pre: int = 0
    steps_wake: int = 0
    steps_sleep: int = 0
    lr_sleep: float = 0.0


def graine_de(nom: str) -> int:
    """Entier stable derive d'un nom : sert a `random` et a `torch`."""
    return int.from_bytes(hashlib.sha256(nom.encode("utf-8")).digest()[:8], "big")


def arrondi(x: float | None) -> float | None:
    return None if x is None else round(x, 6)


# --- Donnees (section 4) ---------------------------------------------------------

Decoupe = tuple[tuple[int, int, tuple[int, int, int, int]], ...]


@dataclass(frozen=True)
class Items:
    """Exemples encodes : enonce de `length` jetons, puis la lettre (cibles : lettre, fin)."""

    ids: Tensor
    length: Tensor
    letter: Tensor


@dataclass(frozen=True)
class Tache:
    nom: str
    valeurs: list[int]
    correspondance: dict[int, int]
    train: Decoupe
    val: Decoupe
    test_id: Decoupe
    test_ood: Decoupe


@dataclass(frozen=True)
class Encodees:
    train: Items
    val: Items
    test_id: Items
    test_ood: Items


def derangement(rng: random.Random, n: int) -> list[int]:
    """Permutation sans point fixe (temoin `controle_permute`, section 5)."""
    while True:
        p = list(range(n))
        rng.shuffle(p)
        if all(p[i] != i for i in range(n)):
            return p


def _decoupe(
    rng: random.Random,
    gabarits: tuple[int, ...],
    valeurs: list[int],
    correspondance: dict[int, int],
    par_couple: int,
    vus: set[tuple[int, ...]],
) -> Decoupe:
    """`par_couple` triplets par couple (gabarit, entite), sans triplet commun."""
    autres_de = {v: [w for w in valeurs if w != v] for v in valeurs}
    lignes: list[tuple[int, int, tuple[int, ...]]] = []
    for g in gabarits:
        for e, v in correspondance.items():
            for _ in range(par_couple):
                while True:
                    ordre = [v, *rng.sample(autres_de[v], 3)]
                    rng.shuffle(ordre)
                    if (g, e, *ordre) not in vus:
                        vus.add((g, e, *ordre))
                        break
                lignes.append((g, e, tuple(ordre)))
    return tuple(lignes)  # type: ignore[return-value]


def tache(
    rng: random.Random, nom: str, valeurs: list[int], entites: list[int], par_couple: int
) -> Tache:
    """Correspondance uniforme (autant d'entites par valeur) et quatre decoupes disjointes."""
    tirage = [valeurs[i % len(valeurs)] for i in range(len(entites))]
    rng.shuffle(tirage)
    correspondance = dict(zip(entites, tirage))
    gabarits = GABARITS_VUS + GABARITS_TENUS if nom == "tache0" else GABARITS_VUS
    vus: set[tuple[int, ...]] = set()
    return Tache(
        nom=nom,
        valeurs=valeurs,
        correspondance=correspondance,
        train=_decoupe(rng, gabarits, valeurs, correspondance, par_couple, vus),
        val=_decoupe(rng, gabarits, valeurs, correspondance, 1, vus),
        test_id=_decoupe(rng, gabarits, valeurs, correspondance, 1, vus),
        test_ood=() if nom == "tache0" else _decoupe(rng, GABARITS_TENUS, valeurs, correspondance, 2, vus),
    )


def generer_taches(graine: int, cfg: Config = Config()) -> list[Tache]:
    """Tache 0 de pre-entrainement, puis la sequence ; entites et valeurs disjointes.

    La validation et les tests viennent d'ici, et sont ceux de la v1.2. Le jeu
    d'apprentissage tire ici est celui de la v1.2 ; `etendre` le porte aux tailles de la v1.3.
    """
    rng = random.Random(graine_de(f"taches/{graine}"))
    valeurs = [VALEUR0 + 8 * i + j for i in range(cfg.n_tasks + 1) for j in range(8)]
    entites = [ENTITE0 + i for i in range(cfg.entities_pre + cfg.n_tasks * cfg.entities_task)]
    out = [tache(rng, "tache0", valeurs[:8], entites[: cfg.entities_pre], par_couple=PAR_COUPLE_TACHE0)]
    for i in range(cfg.n_tasks):
        debut = cfg.entities_pre + i * cfg.entities_task
        out.append(
            tache(
                rng,
                f"tache{i + 1}",
                valeurs[8 * (i + 1) : 8 * (i + 2)],
                entites[debut : debut + cfg.entities_task],
                par_couple=2,
            )
        )
    return out


def _triplets(*decoupes: Decoupe) -> set[tuple[int, ...]]:
    return {(g, e, *o) for decoupe in decoupes for g, e, o in decoupe}


def etendre(taches: list[Tache], graine: int, cfg: Config, suffixe: str = "") -> list[Tache]:
    """Jeux d'apprentissage aux tailles de la v1.3 (section 4) ; validation et tests inchanges.

    La tache 0 garde ses enonces de la v1.2, completes a `train_pre` par couple (gabarit,
    entite). Les taches de la sequence sont tirees a `train_wake` par couple. Aucun enonce
    d'apprentissage ne reprend un triplet de validation ou de test. `suffixe` separe le flux
    du temoin permute, dont les enonces se tirent sous une autre cle.
    """
    if cfg.train_pre < PAR_COUPLE_TACHE0:
        raise ValueError(f"train_pre doit valoir au moins {PAR_COUPLE_TACHE0}")
    t0 = taches[0]
    rng = random.Random(graine_de(f"taches/{graine}/extension"))
    ajout = _decoupe(
        rng,
        GABARITS_VUS + GABARITS_TENUS,
        t0.valeurs,
        t0.correspondance,
        cfg.train_pre - PAR_COUPLE_TACHE0,
        _triplets(t0.train, t0.val, t0.test_id),
    )
    out = [replace(t0, train=t0.train + ajout)]
    for i, t in enumerate(taches[1:], start=1):
        rng = random.Random(graine_de(f"taches/{graine}/veille/{i}{suffixe}"))
        vus = _triplets(t.val, t.test_id, t.test_ood)
        out.append(
            replace(t, train=_decoupe(rng, GABARITS_VUS, t.valeurs, t.correspondance, cfg.train_wake, vus))
        )
    return out


def exercice_identite(graine: int, cfg: Config) -> tuple[Items, Items, Items]:
    """Exercice d'identite du pre-entrainement (section 4) : retrouver un jeton parmi quatre.

    L'enonce porte un jeton au rang de l'entite, et ce meme jeton figure parmi les quatre
    options. Entites et valeurs s'exercent chacune entre elles : l'exercice montre tous les
    jetons des taches 1 a 3 et n'associe jamais une entite a une valeur. Rend
    l'apprentissage, puis la validation des entites et celle des valeurs.
    """
    rng = random.Random(graine_de(f"taches/{graine}/identite"))
    familles = (
        [ENTITE0 + i for i in range(cfg.entities_pre + cfg.n_tasks * cfg.entities_task)],
        [VALEUR0 + i for i in range(8 * (cfg.n_tasks + 1))],
    )
    vus: list[set[tuple[int, ...]]] = [set(), set()]

    def tirer(k: int, par_couple: int) -> Items:
        cle = {jeton: jeton for jeton in familles[k]}
        return encoder(_decoupe(rng, GABARITS_VUS + GABARITS_TENUS, familles[k], cle, par_couple, vus[k]), cle)

    apprentissage = fusionner([tirer(0, cfg.identity), tirer(1, cfg.identity)])
    return apprentissage, tirer(0, 1), tirer(1, 1)


def encoder(decoupe: Decoupe, correspondance: dict[int, int]) -> Items:
    """Enonce + quatre options (lettre, parenthese, valeur) + « Reponse : », puis la lettre."""
    ids = torch.full((len(decoupe), LARGEUR), PAD, dtype=torch.long)
    length = torch.zeros(len(decoupe), dtype=torch.long)
    letter = torch.zeros(len(decoupe), dtype=torch.long)
    for i, (g, e, opts) in enumerate(decoupe):
        prefixe, suffixe = GABARITS[g]
        seq = [BOS, *(ID_MOT[m] for m in prefixe), e, *(ID_MOT[m] for m in suffixe)]
        for j, v in enumerate(opts):
            seq += [LETTRES[j], ID_MOT[")"], v]
        seq += [ID_MOT["Reponse"], ID_MOT[":"]]
        length[i] = len(seq)
        letter[i] = opts.index(correspondance[e])
        ids[i, : len(seq)] = torch.tensor(seq)
        ids[i, len(seq)] = LETTRES[letter[i]]
    return Items(ids, length, letter)


def cle_permutee(t: Tache, rng: random.Random) -> dict[int, int]:
    perm = derangement(rng, len(t.valeurs))
    return {e: t.valeurs[perm[t.valeurs.index(v)]] for e, v in t.correspondance.items()}


def taches_permutees(taches: list[Tache], graine: int) -> list[Tache]:
    """Temoins `controle_permute` : chaque tache apprise sous une permutation sans point fixe.

    Les exemples sont **retires sous la cle apprise**, pas relabellises : une ligne
    d'options tiree contre la vraie correspondance n'offre pas toujours la valeur
    permutee, et le protocole demande que la tache soit apprise sous la permutation
    (section 5). La tache 0 garde sa cle, elle ne porte aucune mesure de la porte G2.
    """
    rng = random.Random(graine_de(f"{graine}/controle_permute/permutation"))
    out = [taches[0]]
    for t in taches[1:]:
        cle = cle_permutee(t, rng)
        vus: set[tuple[int, ...]] = set()
        out.append(
            Tache(
                nom=t.nom,
                valeurs=t.valeurs,
                correspondance=cle,
                train=_decoupe(rng, GABARITS_VUS, t.valeurs, cle, 2, vus),
                val=_decoupe(rng, GABARITS_VUS, t.valeurs, cle, 1, vus),
                test_id=_decoupe(rng, GABARITS_VUS, t.valeurs, cle, 1, vus),
                test_ood=_decoupe(rng, GABARITS_TENUS, t.valeurs, cle, 2, vus),
            )
        )
    return out


def preparer(taches: list[Tache]) -> list[Encodees]:
    """Encode chaque tache avec sa propre correspondance (celle sous laquelle elle s'apprend)."""
    return [
        Encodees(
            train=encoder(t.train, t.correspondance),
            val=encoder(t.val, t.correspondance),
            test_id=encoder(t.test_id, t.correspondance),
            test_ood=encoder(t.test_ood, t.correspondance),
        )
        for t in taches
    ]


def fusionner(items: list[Items]) -> Items:
    return Items(*(torch.cat([getattr(it, c) for it in items]) for c in ("ids", "length", "letter")))


@dataclass(frozen=True)
class Donnees:
    """Tout ce qu'une graine donne a jouer (section 4) : taches, temoin permute, pre-entrainement."""

    encodees: list[Encodees]
    permutees: list[Encodees]
    pre: Items
    identite: dict[str, Items]


def donnees_de(graine: int, cfg: Config) -> Donnees:
    """Taches aux tailles de la v1.3 ; pre-entrainement = tache 0 et exercice d'identite reunis."""
    taches = generer_taches(graine, cfg)
    encodees = preparer(etendre(taches, graine, cfg))
    permutees = preparer(etendre(taches_permutees(taches, graine), graine, cfg, "/permute"))
    exercice, entites, valeurs = exercice_identite(graine, cfg)
    return Donnees(
        encodees, permutees, fusionner([encodees[0].train, exercice]), {"entites": entites, "valeurs": valeurs}
    )


# --- Modele a trois niveaux (section 3) ---------------------------------------------


class Bloc(nn.Module):
    """Bloc pre-norme ; les branches de rang faible s'ajoutent a l'entree, avant l'attention."""

    def __init__(self, d: int, tetes: int, d_ff: int) -> None:
        super().__init__()
        self.tetes = tetes
        self.ln0, self.ln1, self.ln2 = (nn.LayerNorm(d) for _ in range(3))
        self.wq, self.wk, self.wv, self.wo = (nn.Linear(d, d) for _ in range(4))
        self.w1 = nn.Linear(d, d_ff)
        self.w2 = nn.Linear(d_ff, d)

    def forward(self, x: Tensor, masque: Tensor, branches: list[tuple[Tensor, Tensor]]) -> Tensor:
        n, taille, d = x.shape
        h = self.ln0(x)
        for a, b in branches:
            x = x + (h @ a.transpose(0, 1)) @ b.transpose(0, 1)
        h = self.ln1(x)
        q, k, v = (w(h).view(n, taille, self.tetes, -1).transpose(1, 2) for w in (self.wq, self.wk, self.wv))
        att = torch.softmax(q @ k.transpose(-2, -1) / math.sqrt(q.shape[-1]) + masque, dim=-1)
        x = x + self.wo((att @ v).transpose(1, 2).reshape(n, taille, d))
        return x + self.w2(F.relu(self.w1(self.ln2(x))))


class ModeleTroisNiveaux(nn.Module):
    """Base gelee apres pre-entrainement, adaptateurs rapides, experts lents masques."""

    def __init__(self, cfg: Config) -> None:
        super().__init__()
        self.cfg = cfg
        d = cfg.d_model
        self.emb = nn.Embedding(TAILLE_VOCAB, d)
        self.pos = nn.Parameter(torch.zeros(cfg.max_len, d))
        self.blocs = nn.ModuleList([Bloc(d, cfg.n_heads, cfg.d_ff) for _ in range(cfg.n_layers)])
        self.ln_f = nn.LayerNorm(d)
        nn.init.normal_(self.emb.weight, std=0.02)
        nn.init.normal_(self.pos, std=0.02)
        self.rapide_a = nn.ParameterList([nn.Parameter(torch.zeros(cfg.rank_fast, d)) for _ in range(cfg.n_layers)])
        self.rapide_b = nn.ParameterList([nn.Parameter(torch.zeros(d, cfg.rank_fast)) for _ in range(cfg.n_layers)])
        self.lent_a = nn.ParameterList(
            [nn.Parameter(torch.zeros(cfg.rank_slow, d)) for _ in range(cfg.n_experts * cfg.n_layers)]
        )
        self.lent_b = nn.ParameterList(
            [nn.Parameter(torch.zeros(d, cfg.rank_slow)) for _ in range(cfg.n_experts * cfg.n_layers)]
        )
        self.remettre_a_zero(None)

    def params_base(self) -> list[Tensor]:
        return [self.emb.weight, self.pos, *self.blocs.parameters(), *self.ln_f.parameters()]

    def params_rapide(self) -> list[Tensor]:
        return [p for l in range(self.cfg.n_layers) for p in (self.rapide_a[l], self.rapide_b[l])]

    def params_expert(self, k: int) -> list[Tensor]:
        n = self.cfg.n_layers
        return [p for l in range(n) for p in (self.lent_a[k * n + l], self.lent_b[k * n + l])]

    @staticmethod
    def _init(a: Tensor, b: Tensor) -> None:
        nn.init.normal_(a, std=a.shape[1] ** -0.5)
        b.zero_()

    def remettre_a_zero(self, etat_base: list[Tensor] | None, rapide: bool = True, experts: bool = True) -> None:
        """Restaure la base et remet adaptateurs et experts a leur etat d'initialisation."""
        with torch.no_grad():
            if etat_base is not None:
                for p, s in zip(self.params_base(), etat_base):
                    p.copy_(s)
            for l in range(self.cfg.n_layers):
                if rapide:
                    self._init(self.rapide_a[l], self.rapide_b[l])
            for k in range(self.cfg.n_experts * self.cfg.n_layers):
                if experts:
                    self._init(self.lent_a[k], self.lent_b[k])

    def forward(self, ids: Tensor, length: Tensor, rapide: bool, experts: tuple[int, ...]) -> Tensor:
        """Logits sur tout le vocabulaire ; `rapide` active les adaptateurs, `experts` les experts actifs."""
        n, taille = ids.shape
        causal = torch.triu(torch.full((taille, taille), -1e9), diagonal=1)
        valide = torch.where(torch.arange(taille)[None, :] < length[:, None], 0.0, -1e9)
        masque = causal[None, None] + valide[:, None, None, :]
        x = self.emb(ids) + self.pos[:taille]
        for l, bloc in enumerate(self.blocs):
            branches = [(self.rapide_a[l], self.rapide_b[l])] if rapide else []
            branches += [
                (self.lent_a[k * self.cfg.n_layers + l], self.lent_b[k * self.cfg.n_layers + l]) for k in experts
            ]
            x = bloc(x, masque, branches)
        return self.ln_f(x) @ self.emb.weight.T


# --- Entrainement et mesures (sections 6.1 et 6.2) -----------------------------------


def logits_lettre(logits: Tensor, length: Tensor) -> Tensor:
    """Logits du dernier jeton de l'enonce : ils predisent la lettre de reponse."""
    return logits[torch.arange(logits.shape[0]), length - 1]


def logits_fin(logits: Tensor, length: Tensor) -> Tensor:
    """Logits du rang de la lettre : ils predisent la fin de sequence."""
    return logits[torch.arange(logits.shape[0]), length]


def perte(logits: Tensor, length: Tensor, letter: Tensor) -> Tensor:
    """Entropie croisee sur la lettre et sur la fin de sequence."""
    return F.cross_entropy(logits_lettre(logits, length), LETTRES_T[letter]) + F.cross_entropy(
        logits_fin(logits, length), torch.full_like(letter, EOS)
    )


def fixer_trainable(modele: ModeleTroisNiveaux, params: list[Tensor]) -> None:
    """Seuls les parametres nommes restent entrenables (les autres sont geles)."""
    choisi = {id(p) for p in params}
    for p in modele.parameters():
        p.requires_grad_(id(p) in choisi)


def entrainer(
    modele: ModeleTroisNiveaux, items: Items, steps: int, lr: float, lot: int, experts: tuple[int, ...]
) -> None:
    """Veille (section 6.1) : entropie croisee sur la lettre et la fin, seuls les trainables bougent."""
    opt = torch.optim.Adam([p for p in modele.parameters() if p.requires_grad], lr)
    n = items.ids.shape[0]
    for _ in range(steps):
        idx = torch.randint(n, (min(lot, n),))
        ids, lg, lettre = items.ids[idx], items.length[idx], items.letter[idx]
        opt.zero_grad()
        perte(modele(ids, lg, True, experts), lg, lettre).backward()
        opt.step()


@torch.no_grad()
def evaluer(
    modele: ModeleTroisNiveaux, items: Items, experts: tuple[int, ...], lot: int = 256
) -> float | None:
    """Precision parmi les quatre lettres ; None pour une decoupe vide."""
    n = items.ids.shape[0]
    if n == 0:
        return None
    justes = 0
    for debut in range(0, n, lot):
        ids, lg, lettre = (t[debut : debut + lot] for t in (items.ids, items.length, items.letter))
        pred = logits_lettre(modele(ids, lg, True, experts), lg)[:, LETTRES].argmax(1)
        justes += int((pred == lettre).sum())
    return justes / n


def sommeil_ks(
    modele: ModeleTroisNiveaux,
    items: Items,
    expert: int,
    actifs: tuple[int, ...],
    cfg: Config,
    alpha: float,
    lam: float,
    imite: bool,
) -> None:
    """Knowledge Seeding (section 6.2) : enseignant gele, expert neuf, esperances en forme fermee."""
    params = modele.params_expert(expert)
    fixer_trainable(modele, params)
    opt = torch.optim.Adam(params, cfg.lr_sleep)
    etudiant = actifs if expert in actifs else (*actifs, expert)
    n = items.ids.shape[0]
    for _ in range(cfg.steps_sleep):
        idx = torch.randint(n, (min(cfg.batch_sleep, n),))
        ids, lg = items.ids[idx], items.length[idx]
        with torch.no_grad():
            logp_t = F.log_softmax(logits_lettre(modele(ids, lg, True, actifs), lg)[:, LETTRES], dim=1)
            echantillon = torch.multinomial(logp_t.exp(), 1).squeeze(1)
        logp_s = F.log_softmax(logits_lettre(modele(ids, lg, False, etudiant), lg)[:, LETTRES], dim=1)
        divergence = (1 - lam) * (logp_t.exp() * (logp_t - logp_s)).sum(1) + lam * (
            logp_s.exp() * (logp_s - logp_t)
        ).sum(1)
        perte_ = alpha * divergence.mean()
        if imite:
            perte_ = perte_ - (1 - alpha) * logp_s.gather(1, echantillon[:, None]).exp().mean()
        opt.zero_grad()
        perte_.backward()
        opt.step()


def rever(
    modele: ModeleTroisNiveaux, val: Items, train: Items, expert: int, actifs: tuple[int, ...], cfg: Config
) -> dict:
    """Dreaming (section 6.2) : reves, importance, selection, SFT isole, sonde, ReSTEM."""
    params = modele.params_expert(expert)
    fixer_trainable(modele, params)
    avant = evaluer(modele, val, actifs)
    idx = torch.randint(train.ids.shape[0], (cfg.dreams,))
    reves = Items(train.ids[idx].clone(), train.length[idx], torch.zeros(cfg.dreams, dtype=torch.long))
    with torch.no_grad():
        p = F.softmax(logits_lettre(modele(reves.ids, reves.length, True, actifs), reves.length)[:, LETTRES], dim=1)
        reves.letter.copy_(torch.multinomial(p, 1).squeeze(1))
    reves.ids[torch.arange(cfg.dreams), reves.length] = LETTRES_T[reves.letter]

    def un(j: int) -> Items:
        return Items(reves.ids[j : j + 1], reves.length[j : j + 1], reves.letter[j : j + 1])

    importance = []
    for j in range(cfg.dreams):
        exemple = un(j)
        gradients = torch.autograd.grad(
            perte(modele(exemple.ids, exemple.length, True, actifs), exemple.length, exemple.letter), params
        )
        importance.append(math.sqrt(sum((g.double() ** 2).sum().item() for g in gradients)))
    top = torch.topk(torch.tensor(importance), cfg.dream_top_k).indices.tolist()
    autres = [j for j in range(cfg.dreams) if j not in top]
    alea = torch.randperm(len(autres))[: cfg.dream_random].tolist()
    retenus = top + [autres[j] for j in alea]

    souche = [p.detach().clone() for p in params]

    def restaurer() -> None:
        with torch.no_grad():
            for p, s in zip(params, souche):
                p.copy_(s)

    recompense = []
    for j in retenus:
        restaurer()
        exemple = un(j)
        opt = torch.optim.Adam(params, cfg.lr_dream)
        for _ in range(cfg.dream_isolated_steps):
            opt.zero_grad()
            perte(modele(exemple.ids, exemple.length, True, actifs), exemple.length, exemple.letter).backward()
            opt.step()
        recompense.append(float(evaluer(modele, val, actifs) > avant))
    restaurer()
    gardes = [j for j, r in zip(retenus, recompense) if r]
    pas = len(retenus) * cfg.dream_isolated_steps
    if gardes:
        ids, lg, lettre = (t[gardes] for t in (reves.ids, reves.length, reves.letter))
        opt = torch.optim.Adam(params, cfg.lr_dream)
        for _ in range(cfg.dream_restem_steps):
            opt.zero_grad()
            perte(modele(ids, lg, True, actifs), lg, lettre).backward()
            opt.step()
        pas += cfg.dream_restem_steps
    return {
        "reves": cfg.dreams,
        "retenus": len(retenus),
        "recompenses": int(sum(recompense)),
        "pas": pas,
        "importance_max": round(max(importance), 8),
        "importance_min": round(min(importance), 8),
    }
