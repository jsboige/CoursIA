"""Socle de code de la serie RL-04 (copie declaree, #29408).

Ce module est une copie **a l'octet** des classes et fonctions definies dans
`RL-04-Bandits-Manchots-Python.ipynb` (cellules 6, 14, 16, 19, 27 et 31). Il
existe pour que l'accretion `RL-04b-Bandits-Terrain-Collectif-Python.ipynb`
se tienne seule : l'accretion reprend les sections que RL-04 lui delegue et les
mesure avec les memes agents, a l'identique.

Ce qui n'est PAS repris : les blocs de demonstration qui suivent certaines
definitions dans le carnet (`bandit_test = ...`, tirages, `print`). Les copies
telles quelles tireraient des bras des l'import et rendraient la graine de
l'accretion dependante de l'ordre des imports.

L'implementation racontee -- comment chaque agent est construit, pourquoi, et
ce que ses sorties disent -- reste dans RL-04. Ce fichier ne la remplace pas.

Regenerer : le module suit la source ; toute modification de ces six cellules
dans le carnet doit etre repercutee ici, et la parite est verifiee par
`scripts/notebook_tools/check_rl04_socle_parity.py` quand il existe, a defaut
par relecture du diff.
"""

from __future__ import annotations

import numpy as np

__all__ = [
    "BernoulliBandit",
    "SwitchingBernoulliBandit",
    "ValueRegimeBandit",
    "run_agent",
    "random_agent",
    "greedy_agent",
    "epsilon_greedy_agent",
    "ucb_agent",
]

# --- cellule 6 -- BernoulliBandit, SwitchingBernoulliBandit, ValueRegimeBandit 
class BernoulliBandit:
    """
    Bandit manchot a K bras avec distribution de Bernoulli.

    Chaque bras k retourne 1 avec probabilite mu[k], 0 sinon.
    Les probabilites mu[k] sont tirees uniformement au depart (ou fixees manuellement).

    Le bandit enregistre dans `optimal_trace` la probabilite du meilleur bras
    **au moment de chaque tirage**. Sur un terrain stationnaire ce trace est
    constant, et le regret usuel `t * mu*` s'en deduit exactement.

    Ce trace devient indispensable quand la **valeur** du meilleur bras change en
    cours de partie (distribution qui derive, sous-ensemble d'armes renouvele).
    Une simple permutation des memes probabilites ne suffit PAS a le rendre utile :
    elle deplace la *position* du meilleur bras, pas sa *valeur*, donc `max(probs)`
    reste inchange et le trace reste constant.
    """

    def __init__(self, n_arms: int, probs: np.ndarray | None = None, seed: int | None = None):
        self.n_arms = n_arms
        self.rng = np.random.default_rng(seed)
        if probs is not None:
            assert len(probs) == n_arms, "Taille de probs incompatible avec n_arms"
            self.probs = np.array(probs, dtype=float)
        else:
            self.probs = self.rng.uniform(0.1, 0.9, size=n_arms)
        self.best_arm = int(np.argmax(self.probs))
        self.best_prob = float(np.max(self.probs))
        self.optimal_trace = []

    def pull(self, arm: int) -> int:
        """Tire le bras `arm` et retourne 1 (succes) ou 0 (echec)."""
        self.optimal_trace.append(self.best_prob)
        return int(self.rng.random() < self.probs[arm])

    def __repr__(self) -> str:
        arms_str = ", ".join(f"{p:.3f}" for p in self.probs)
        return f"BernoulliBandit({self.n_arms} arms: [{arms_str}])"


class SwitchingBernoulliBandit(BernoulliBandit):
    """
    Bandit de Bernoulli dont le terrain change de regime.

    Toutes les `switch_every` tirages, le vecteur de probabilites est permute :
    le meme multiensemble de bras est redistribue sur d'autres positions, donc le
    bras optimal se deplace sans que le probleme devienne plus difficile en
    moyenne. C'est le seul parametre qui distingue ce terrain du precedent --
    les agents, leurs hyperparametres et les graines restent identiques.

    Consequence a garder en tete : la permutation conserve le multiensemble, donc
    `max(probs)` reste constant (0.8 sur les experiences de la section 6) et
    `optimal_trace` enregistre la meme valeur a chaque pas. Le regret par pas se
    reduit alors a `t * mu*`, exactement comme sur le terrain stationnaire : ce
    qui a change, c'est *quel* bras atteint ce maximum, et c'est cela qui coute.

    `switch_every=None` redonne exactement le bandit stationnaire.
    """

    def __init__(self, n_arms: int, probs=None, seed=None, switch_every: int | None = None):
        super().__init__(n_arms, probs, seed)
        self.switch_every = switch_every
        # RNG separe : la permutation ne consomme pas les tirages des bras.
        self.perm_rng = np.random.default_rng(None if seed is None else seed + 10_000)
        self.t = 0

    def pull(self, arm: int) -> int:
        if self.switch_every is not None and self.t > 0 and self.t % self.switch_every == 0:
            self.probs = self.probs[self.perm_rng.permutation(self.n_arms)]
            self.best_arm = int(np.argmax(self.probs))
            self.best_prob = float(np.max(self.probs))
        self.t += 1
        return super().pull(arm)

class ValueRegimeBandit(BernoulliBandit):
    """Bandit dont la VALEUR des bras change, pas seulement leur position.

    `SwitchingBernoulliBandit` permute le vecteur : le meilleur bras se deplace,
    mais `max(probs)` reste constant (0.8 sur nos experiences), donc le regret
    par pas est lui aussi constant et `optimal_trace` est plat. Ce terrain-la
    discrimine les agents qui suivent une POSITION, pas ceux qui suivent une
    VALEUR.

    Ici, toutes les `switch_every` tirages, les probabilites sont redessinees :
    le multiensemble est permute, puis chaque bras est decale d'un bruit
    gaussien d'ecart-type `spread`. Consequence mesuree : `max(probs)` prend des
    dizaines de valeurs sur un run, et le regret par pas change en cours de
    partie. C'est le seul terrain du carnet qui exerce reellement le mecanisme
    `optimal_trace` de `run_agent`.

    L'horloge avance par ECHANTILLON consomme (`advance`), pas par appel : les
    dynamiques collectives (`weighted_voter_swarm`, `mcl_batch_agent`) lisent
    `probs` sans passer par `pull`, elles doivent donc appeler
    `advance(n_echantillons_du_tour)` explicitement pour voir le regime bouger.
    """

    def __init__(self, n_arms: int, probs=None, seed=None, switch_every: int = 1000,
                 spread: float = 0.4):
        super().__init__(n_arms, probs=probs, seed=seed)
        self.base_probs = np.array(self.probs, dtype=float)
        self.switch_every = switch_every
        self.spread = spread
        self.t = 0
        self.switch_rng = np.random.default_rng(None if seed is None else seed + 77)

    def _new_regime(self) -> None:
        vals = self.base_probs.copy()
        self.switch_rng.shuffle(vals)
        vals = np.clip(vals + self.switch_rng.normal(0, self.spread, size=self.n_arms), 0.02, 0.98)
        self.probs = vals
        self.best_arm = int(np.argmax(self.probs))
        self.best_prob = float(np.max(self.probs))

    def advance(self, k: int = 1) -> None:
        for _ in range(k):
            if self.switch_every and self.t > 0 and self.t % self.switch_every == 0:
                self._new_regime()
            self.t += 1

    def pull(self, arm: int) -> int:
        self.advance(1)
        return BernoulliBandit.pull(self, arm)

# --- cellule 14 -- run_agent -------------------------------------------
def run_agent(bandit, agent_fn, n_steps: int, seed: int = 42) -> dict:
    """
    Execute un agent sur un bandit pendant n_steps pas de temps.

    Parametres :
        bandit : instance de BernoulliBandit (ou SwitchingBernoulliBandit)
        agent_fn : fonction (bandit, n_steps, seed) -> (actions, rewards)
        n_steps : nombre de pas de temps
        seed : graine pour la reproductibilite

    Retourne :
        dict avec 'actions', 'rewards', 'cumulative_rewards', 'regret'

    Le regret est calcule contre **le meilleur bras de chaque instant**, lu dans
    `bandit.optimal_trace`, et non contre un `mu*` fige.

    Les deux formules coincident tant que la VALEUR du meilleur bras ne change
    pas : c'est le cas du terrain stationnaire, et c'est aussi le cas du terrain
    permute de la section 6, ou la permutation conserve le multiensemble. Elles
    ne divergent que si cette valeur varie en cours de partie -- cas non couvert
    par ce carnet, et seule raison d'etre du mecanisme. Le controle ci-dessous
    refuse de rendre un regret faux en silence.
    """
    if hasattr(bandit, 'optimal_trace'):
        bandit.optimal_trace = []

    actions, rewards = agent_fn(bandit, n_steps, seed)
    cumulative_rewards = np.cumsum(rewards)

    trace = getattr(bandit, 'optimal_trace', None)
    if trace is not None:
        if len(trace) != n_steps:
            raise ValueError(
                f"optimal_trace compte {len(trace)} tirages pour {n_steps} pas : "
                "l'agent n'effectue pas exactement un tirage par pas de temps."
            )
        optimal_reward = np.cumsum(trace)
    else:
        optimal_reward = np.arange(1, n_steps + 1) * bandit.best_prob

    regret = optimal_reward - cumulative_rewards

    return {
        'actions': np.array(actions),
        'rewards': np.array(rewards),
        'cumulative_rewards': cumulative_rewards,
        'regret': regret
    }

# --- cellule 16 -- random_agent ----------------------------------------
def random_agent(bandit, n_steps: int, seed: int = 42) -> tuple:
    """Agent aleatoire : choisit un bras uniformement au hasard."""
    rng = np.random.default_rng(seed)
    actions = rng.integers(0, bandit.n_arms, size=n_steps)
    rewards = np.array([bandit.pull(a) for a in actions])
    return actions, rewards

# --- cellule 19 -- greedy_agent ----------------------------------------
def greedy_agent(bandit, n_steps: int, seed: int = 42, n_warmup: int = 10) -> tuple:
    """
    Agent glouton : estime la valeur de chaque bras et choisit toujours le meilleur.
    
    n_warmup : nombre de tirages initiaux par bras pour avoir une premiere estimation.
    """
    rng = np.random.default_rng(seed)
    counts = np.zeros(bandit.n_arms)
    values = np.zeros(bandit.n_arms)
    actions = []
    rewards = []
    
    # Phase d'initialisation : tirer chaque bras n_warmup fois
    for arm in range(bandit.n_arms):
        for _ in range(n_warmup):
            reward = bandit.pull(arm)
            counts[arm] += 1
            values[arm] += (reward - values[arm]) / counts[arm]
            actions.append(arm)
            rewards.append(reward)
    
    # Phase gloutonne
    for t in range(n_steps - len(actions)):
        arm = int(np.argmax(values))
        reward = bandit.pull(arm)
        counts[arm] += 1
        values[arm] += (reward - values[arm]) / counts[arm]
        actions.append(arm)
        rewards.append(reward)
    
    return np.array(actions), np.array(rewards)

# --- cellule 27 -- epsilon_greedy_agent --------------------------------
def epsilon_greedy_agent(bandit, n_steps: int, seed: int = 42, epsilon: float = 0.1) -> tuple:
    """
    Agent epsilon-greedy avec epsilon fixe.
    
    Parametres :
        bandit : instance de BernoulliBandit
        n_steps : nombre de pas de temps
        seed : graine aleatoire
        epsilon : probabilite d'exploration (0 = greedy, 1 = random)
    """
    rng = np.random.default_rng(seed)
    counts = np.zeros(bandit.n_arms)
    values = np.zeros(bandit.n_arms)
    actions = []
    rewards = []
    
    for t in range(n_steps):
        if rng.random() < epsilon:
            arm = rng.integers(0, bandit.n_arms)
        else:
            arm = int(np.argmax(values))
        
        reward = bandit.pull(arm)
        counts[arm] += 1
        values[arm] += (reward - values[arm]) / counts[arm]
        actions.append(arm)
        rewards.append(reward)
    
    return np.array(actions), np.array(rewards)

# --- cellule 31 -- ucb_agent -------------------------------------------
def ucb_agent(bandit, n_steps: int, seed: int = 42, c: float = 2.0) -> tuple:
    """
    Agent UCB1 (Upper Confidence Bound).
    
    Parametres :
        bandit : instance de BernoulliBandit
        n_steps : nombre de pas de temps
        seed : graine aleatoire
        c : parametre d'exploration (typiquement sqrt(2) ou 2.0)
    """
    rng = np.random.default_rng(seed)
    counts = np.zeros(bandit.n_arms)
    values = np.zeros(bandit.n_arms)
    actions = []
    rewards = []
    
    # Phase d'initialisation : tirer chaque bras une fois
    for arm in range(bandit.n_arms):
        reward = bandit.pull(arm)
        counts[arm] = 1
        values[arm] = reward
        actions.append(arm)
        rewards.append(reward)
    
    for t in range(bandit.n_arms + 1, n_steps + 1):
        # Calcul du score UCB pour chaque bras
        ucb_values = values + c * np.sqrt(np.log(t) / counts)
        arm = int(np.argmax(ucb_values))
        
        reward = bandit.pull(arm)
        counts[arm] += 1
        values[arm] += (reward - values[arm]) / counts[arm]
        actions.append(arm)
        rewards.append(reward)
    
    return np.array(actions), np.array(rewards)
