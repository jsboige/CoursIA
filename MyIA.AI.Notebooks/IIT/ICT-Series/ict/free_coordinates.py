"""Free coordinates / freebits de second ordre — banc executable strate 7 (#18052, D1 #7745).

Contexte
--------
Aaronson (*The Ghost in the Quantum Turing Machine*, 2013) definit le **freebit** :
une incertitude *de Knight* sur la **valeur** d'une variable dans un espace **fixe** —
un point ``x in L`` que l'agent ne peut pas connaitre avant la mesure, et que la
physique (no-cloning, retrocausalite bornee) empeche de réduire a une distribution.
Le cadrage D1 de la strate 7 (#7745, ``strate7-cadres-libres.md``) pose l'objet
strictement plus fort : le **freebit de second ordre**, ou l'incertitude porte sur
**l'espace ``L`` lui-meme** — le choix, non canonique, d'une extension
``xi_t dans AdmExt(L_t)``.

Ce module est le banc qui rend ce contraste **executable** :

1. un **jeu evolutif** ``G_t = (N, L_t, A_t, U_t)`` en dataclasses gelees ;
2. des **coups internes** ``a in A_t`` (le jeu ne bouge pas) et des **coups
   ontologiques** ``eta : G_t -> G_{t+1}`` (le jeu change d'espace) ;
3. un **mecanisme M** a quorum qui decide quelles extensions deviennent publiques ;
4. les **six proxys mesurables** du cadrage : ``O_t`` (expansion ontologique),
   ``Delta A_t`` (ouverture politique), ``C_t = |AdmExt|`` (non-canonicite),
   ``P(R)`` (pouvoir performatif, KL interventionnelle sur trajectoires simulees),
   l'**institutionnalisation** (persistance apres retrait de l'instigateur) et
   ``I(R)`` (dette d'irreversibilite) ;
5. le **pont Aaronson executable** : un predicteur bayesien d'espace fixe, dont la
   log-perte sur un support connu est bornee par l'entropie, subit une surprise
   **structurelle** (pas probabiliste) la premiere fois qu'une action hors de son
   espace apparait — la difference exacte entre ignorer une valeur dans ``L`` et
   ignorer ``L``.

Le module est deterministe : toute stochasticite passe par un ``numpy.random.Generator``
fourni par l'appelant. Aucune dependance hors numpy.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, field, replace

import numpy as np

__all__ = [
    "EvolutiveGame",
    "OntologicalMove",
    "internal_move",
    "apply_ontology",
    "candidate_key",
    "quorum_mechanism",
    "authority_mechanism",
    "competing_mechanisms",
    "compose_ontology",
    "composition_report",
    "expansion_ontology",
    "political_opening",
    "non_canonicity",
    "simulate_trajectory",
    "ordered_trajectory_distribution",
    "trajectory_divergences",
    "performative_power",
    "institutionalization",
    "irreversibility_debt",
    "FixedSpacePredictor",
    "BenchVerdict",
    "classer_proxys",
    "temoin_decoratif",
    "verifier_equivalence",
    "jumeaux_comportementaux",
    "bancher_mecanisme",
]


@dataclass(frozen=True)
class EvolutiveGame:
    """Etat ``G_t`` de la strate 7 : agents, langage, actions, utilites.

    ``lexicon`` est l'espace des representations partagees ``L_t`` ; ``actions``
    est ``A_t``, genere par le langage ; ``payoffs`` mappe ``(agent, action)``
    vers l'utilite immediate. La prediction ``P_t`` du cadrage vit dans le
    predicteur (cf. ``FixedSpacePredictor``), pas dans l'etat.
    """

    agents: tuple[str, ...]
    lexicon: frozenset[str]
    actions: frozenset[str]
    payoffs: dict[tuple[str, str], float] = field(default_factory=dict)

    def payoff(self, agent: str, action: str) -> float:
        return self.payoffs.get((agent, action), 0.0)


@dataclass(frozen=True)
class OntologicalMove:
    """Un coup ontologique ``eta : G_t -> G_{t+1}``.

    ``new_concepts`` etendent ``L_t`` ; ``opened_actions`` mappe chaque concept
    nouveau vers les actions qu'il rend jouables (c'est le lien ``O_t`` ->
    ``Delta A_t`` : un concept ornemental n'ouvre rien). ``pose_cost`` et
    ``undo_cost`` portent la dette d'irreversibilite ``I(R)``.
    """

    proposer: str
    new_concepts: tuple[str, ...]
    opened_actions: dict[str, tuple[str, ...]]
    pose_cost: float = 1.0
    undo_cost: float = 10.0


def internal_move(game: EvolutiveGame, agent: str, action: str) -> float:
    """Coup interne ``a in A_t`` : retourne le paiement, le jeu est inchange."""
    if action not in game.actions:
        raise ValueError(f"action {action!r} hors de A_t — coup interne seulement")
    return game.payoff(agent, action)


def apply_ontology(game: EvolutiveGame, eta: OntologicalMove) -> EvolutiveGame:
    """Applique ``eta`` : ``L_{t+1} = L_t + concepts``, ``A_{t+1} = A_t + ouvertes``.

    Les utilites des nouvelles actions derivent du concept qui les ouvre :
    un concept ``c`` confere ``opened_payoff`` (defaut 1.0) a chaque action
    qu'il ouvre — surchargeable en pre-etendant ``payoffs`` avant l'appel.
    """
    opened = tuple(a for acts in eta.opened_actions.values() for a in acts)
    payoffs = dict(game.payoffs)
    for concept, acts in eta.opened_actions.items():
        for a in acts:
            payoffs.setdefault((eta.proposer, a), 1.0)
            for agent in game.agents:
                payoffs.setdefault((agent, a), 0.5 if agent != eta.proposer else 1.0)
    return replace(
        game,
        lexicon=game.lexicon | frozenset(eta.new_concepts),
        actions=game.actions | frozenset(opened),
        payoffs=payoffs,
    )


def quorum_mechanism(
    game: EvolutiveGame,
    proposals: tuple[OntologicalMove, ...],
    votes: dict[str, set[str]],
    quorum: int,
) -> tuple[EvolutiveGame, tuple[OntologicalMove, ...]]:
    """Le mecanisme ``M`` : ne rend publics que les ``eta`` atteignant le quorum.

    ``votes[candidate]`` est l'ensemble des agents soutenant la candidature ``c``
    (identifiee par ses concepts). Retourne ``(G_{t+1}, etas_acceptes)`` — les
    candidats rejetes sont silencieux : rien n'entre dans le jeu public.
    """
    accepted: list[OntologicalMove] = []
    for eta in proposals:
        if len(votes.get(candidate_key(eta), ())) >= quorum:
            accepted.append(eta)
    result = game
    for eta in accepted:
        result = apply_ontology(result, eta)
    return result, tuple(accepted)


def candidate_key(eta: OntologicalMove) -> str:
    """Cle canonique d'une candidature : ses concepts tries (identite des candidats)."""
    return ",".join(sorted(eta.new_concepts))


def authority_mechanism(
    game: EvolutiveGame,
    proposals: tuple[OntologicalMove, ...],
    votes: dict[str, set[str]],
    authority: str,
) -> tuple[OntologicalMove, ...]:
    """Regle d'anciennete : seul le soutien de ``authority`` decide.

    Deuxieme regle d'admission du banc, volontairement disjointe du quorum :
    elle lit les **memes** votes mais n'en retient qu'un electeur. Avec le
    quorum seul, le choix entre extensions concurrentes est tranche par
    construction (une seule regle) ; avec les deux, il devient observable.
    """
    accepted = [
        eta for eta in proposals if authority in votes.get(candidate_key(eta), ())
    ]
    return tuple(accepted)


def competing_mechanisms(
    game: EvolutiveGame,
    proposals: tuple[OntologicalMove, ...],
    votes: dict[str, set[str]],
    mechanisms: dict[str, "object"],
    policy: str = "and",
) -> tuple[EvolutiveGame, tuple[OntologicalMove, ...], tuple[str, ...]]:
    """Deux regles d'admission se disputent les memes candidatures (#20773).

    ``mechanisms`` mappe un nom vers un appelable
    ``(game, proposals, votes) -> tuple[OntologicalMove, ...]`` (le profil de
    ``quorum_mechanism`` partiellement applique et d'``authority_mechanism``).
    ``policy`` compose les verdicts : ``"and"`` (conjonction — les deux regles
    doivent admettre) ou ``"or"`` (disjonction — une suffit).

    Retourne ``(G_{t+1}, etas_acceptes, litiges)`` ou ``litiges`` sont les
    cles des candidatures sur lesquelles les regles **divergent** (l'une
    admet, l'autre refuse) : c'est la que le choix de politique change le jeu
    public, donc l'observable propre de la concurrence.
    """
    if policy not in ("and", "or"):
        raise ValueError("policy doit valoir 'and' ou 'or'")
    if not mechanisms:
        raise ValueError("au moins une regle d'admission")
    decisions = {
        name: frozenset(
            candidate_key(eta) for eta in mech(game, proposals, votes)
        )
        for name, mech in mechanisms.items()
    }
    litiges: list[str] = []
    accepted: list[OntologicalMove] = []
    for eta in proposals:
        key = candidate_key(eta)
        admits = [key in decided for decided in decisions.values()]
        if len(set(admits)) > 1:
            litiges.append(key)
        admit = all(admits) if policy == "and" else any(admits)
        if admit:
            accepted.append(eta)
    result = game
    for eta in accepted:
        result = apply_ontology(result, eta)
    return result, tuple(accepted), tuple(litiges)


def expansion_ontology(g0: EvolutiveGame, g1: EvolutiveGame) -> int:
    """Proxy ``O_t = |L_{t+1} \\ L_t|`` — ouverture linguistique."""
    return len(g1.lexicon - g0.lexicon)


def political_opening(g0: EvolutiveGame, g1: EvolutiveGame) -> int:
    """Proxy ``Delta A_t = |A_{t+1} \\ A_t|`` — garde-fou contre le verbiage."""
    return len(g1.actions - g0.actions)


def non_canonicity(
    game: EvolutiveGame,
    candidate_extensions: tuple[OntologicalMove, ...],
    equivalence: dict[str, str] | None = None,
) -> int:
    """Proxy ``C_t = |AdmExt(G_t)|`` — nombre d'extensions non equivalentes.

    Deux extensions sont equivalentes si elles ouvrent les **memes actions**
    (a renommage pres) : c'est la forme observable de l'equivalence pour ce
    banc. ``equivalence`` (meme mapping que la lecture marginalisee de
    ``performative_power``) quotiente les ensembles d'actions par classe
    AVANT comparaison : deux schemas de renommage differents qui ouvrent le
    meme jeu quotient sont une seule et meme extension — une famille de
    renommages est canonique, ``C_t = 1``. Sans ``equivalence``, la
    comparaison porte sur les action sets bruts (identite des descripteurs).
    """
    equiv = equivalence or {}

    def _cls(a: str) -> str:
        return equiv.get(a, a)

    action_sets = set()
    for eta in candidate_extensions:
        extended = apply_ontology(game, eta)
        action_sets.add(frozenset(_cls(a) for a in extended.actions))
    return len(action_sets)


def compose_ontology(game: EvolutiveGame, etas: tuple[OntologicalMove, ...]) -> EvolutiveGame:
    """Compose des coups ontologiques **dans l'ordre donne** (fold d'``apply_ontology``).

    L'ordre est le parametre experimental : ``compose(G, (e1, e2))`` vs
    ``compose(G, (e2, e1))`` alimente ``composition_report``.
    """
    for eta in etas:
        game = apply_ontology(game, eta)
    return game


def composition_report(
    game: EvolutiveGame,
    eta1: OntologicalMove,
    eta2: OntologicalMove,
) -> dict:
    """Communativite de la composition de deux coups ontologiques (#20773).

    Deux ordres d'application, quatre observables :

    - ``same_lexicon`` / ``same_actions`` : le langage et l'espace de coups
      sont des unions — ils commutent *structurellement* par construction de
      l'organe ;
    - ``structural_commutativity`` : les deux precedents conjoints ;
    - ``payoff_commutativity`` :
      les paiements des actions ouvertes sont poses par ``setdefault`` au
      nom du **proposeur** — quand deux coups ouvrent la **meme action**,
      le premier poseur capture la coordonnee (paiement de proposeur 1.0)
      et le second devient simple tiers (0.5). ``payoff_conflicts`` liste
      les cles ``(agent, action)`` dont le paiement depend de l'ordre.

    Le temoin negatif du banc : deux coups ouvrant des actions **disjointes**
    doivent commuter sur les QUATRE axes — une non-commutativite mesuree sur
    ce cas serait un defaut de l'organe, pas un resultat.
    """
    g12 = compose_ontology(game, (eta1, eta2))
    g21 = compose_ontology(game, (eta2, eta1))
    conflicts = {
        k
        for k in set(g12.payoffs) | set(g21.payoffs)
        if g12.payoffs.get(k) != g21.payoffs.get(k)
    }
    return {
        "same_lexicon": g12.lexicon == g21.lexicon,
        "same_actions": g12.actions == g21.actions,
        "structural_commutativity": g12.lexicon == g21.lexicon
        and g12.actions == g21.actions,
        "payoff_commutativity": not conflicts,
        "payoff_conflicts": frozenset(conflicts),
    }


def _classes_de_jeu(
    game: EvolutiveGame, equivalence: dict[str, str] | None
) -> dict[str, tuple[str, ...]]:
    """Regroupe les actions du jeu en classes d'equivalence.

    L'ordre des classes est celui d'APPARITION des actions triees : tant que
    la carte est une bijection, cet ordre est celui des actions, donc le
    tirage par classe reproduit exactement le tirage par action (meme
    distribution, meme suite de nombres pseudo-aleatoires). C'est ce qui
    laisse le cas du REMPLACEMENT (une classe a un seul representant)
    strictement inchange.
    """
    equiv = equivalence or {}
    classes: dict[str, list[str]] = {}
    for a in sorted(game.actions):
        classes.setdefault(equiv.get(a, a), []).append(a)
    return {c: tuple(m) for c, m in classes.items()}


def _utilite_de_classe(
    game: EvolutiveGame, agent: str, membres: tuple[str, ...]
) -> float:
    """Utilite COMMUNE des representants d'une classe, pour un agent.

    Une classe COHERENTE — celle que ``verifier_equivalence`` atteste, ou les
    representants paient exactement la meme chose — a une utilite unique :
    c'est elle qui porte le tirage par classe. Une classe INCOHERente
    (representants qui paient differemment) n'a pas d'utilite commune : on
    prend la moyenne, et l'appelant est invite a la refuser par
    ``verifier_equivalence`` plutot que de la laisser passer en silence.
    """
    valeurs = [game.payoff(agent, a) for a in membres]
    if len({round(v, 9) for v in valeurs}) == 1:
        return float(valeurs[0])
    return float(sum(valeurs) / len(valeurs))


def simulate_trajectory(
    game: EvolutiveGame,
    horizon: int,
    rng: np.random.Generator,
    temperature: float = 0.5,
    equivalence: dict[str, str] | None = None,
) -> dict[str, int]:
    """Simule ``horizon`` coups internes : agents myopes en softmax sur ``U_t``.

    Retourne l'histogramme des actions jouees — l'observable sur lequel les
    proxys interventionnels se mesurent.

    Quand ``equivalence`` est fournie, le choix se fait SUR LES CLASSES :
    on tire la classe (utilite commune des representants, cf.
    ``_utilite_de_classe``), puis un representant dans la classe, uniforme.
    C'est la simulation du JEU QUOTIENT : la loi de jeu ne depend plus du
    nombre de representants d'une classe, donc un renommage transcrit par
    copie ne peut plus changer la dynamique de fond.

    Sans ``equivalence``, le tirage se fait sur les actions comme avant : la
    lecture BRUTE reste brute, et le cas du remplacement (une classe a un
    seul representant de part et d'autre) est bit-identique au tirage par
    actions.
    """
    actions = sorted(game.actions)
    if not actions:
        return {}
    counts = {a: 0 for a in actions}
    agents = list(game.agents)
    classes = _classes_de_jeu(game, equivalence) if equivalence else None
    if classes is not None:
        noms = list(classes)
        utils_par_agent = {
            agent: [_utilite_de_classe(game, agent, classes[c]) for c in noms]
            for agent in agents
        }
    for _ in range(horizon):
        for agent in agents:
            if classes is None:
                logits = np.array(
                    [game.payoff(agent, a) / max(temperature, 1e-9) for a in actions]
                )
                probs = np.exp(logits - logits.max())
                probs /= probs.sum()
                chosen = actions[int(rng.choice(len(actions), p=probs))]
            else:
                utils = utils_par_agent[agent]
                logits = np.array(
                    [u / max(temperature, 1e-9) for u in utils]
                )
                probs = np.exp(logits - logits.max())
                probs /= probs.sum()
                idx = int(rng.choice(len(noms), p=probs))
                membres = classes[noms[idx]]
                # Une classe a un seul representant : pas de tirage
                # supplementaire, la suite pseudo-aleatoire reste celle du
                # tirage par actions.
                chosen = (
                    membres[0]
                    if len(membres) == 1
                    else membres[int(rng.integers(len(membres)))]
                )
            counts[chosen] += 1
    return counts


def ordered_trajectory_distribution(
    game: EvolutiveGame,
    horizon: int,
    memory_bonus: float = 0.0,
    temperature: float = 0.5,
) -> dict[tuple[str, ...], float]:
    """Loi exacte des sequences, pour un petit jeu a memoire individuelle.

    A chaque tour, les agents jouent dans l'ordre de ``game.agents``. Le
    dernier choix de chaque agent ajoute ``memory_bonus`` a son utilite si
    cet agent le repete. Au premier choix, il n'y a pas de bonus. A bonus nul,
    la loi est celle du softmax brut de ``simulate_trajectory``, sans quotient.
    L'enumeration est exponentielle : elle vise des temoins finis, pas les
    longues simulations ; les probabilites sont en arithmetique flottante.
    """
    if not isinstance(horizon, int) or isinstance(horizon, bool) or horizon < 0:
        raise ValueError("horizon doit etre un entier non negatif")
    if not np.isfinite(temperature) or temperature <= 0:
        raise ValueError("temperature doit etre finie et strictement positive")
    if not np.isfinite(memory_bonus):
        raise ValueError("memory_bonus doit etre fini")
    actions = sorted(game.actions)
    if len(set(game.agents)) != len(game.agents):
        raise ValueError("les identifiants des agents doivent etre distincts")
    steps = horizon * len(game.agents)
    if steps and not actions:
        raise ValueError("un jeu actif doit avoir au moins une action")
    if len(actions) ** steps > 1_000_000:
        raise ValueError("espace de trajectoires trop grand pour enumeration")
    if any(not np.isfinite(game.payoff(agent, action))
           for agent in game.agents for action in actions):
        raise ValueError("les utilites doivent etre finies")

    branches: dict[tuple[str, ...], float] = {(): 1.0}
    for step in range(steps):
        agent_index = step % len(game.agents)
        agent = game.agents[agent_index]
        updated: dict[tuple[str, ...], float] = {}
        for trajectory, probability in branches.items():
            previous = trajectory[step - len(game.agents)] if step >= len(game.agents) else None
            utilities = np.array([
                game.payoff(agent, action) + (memory_bonus if action == previous else 0.0)
                for action in actions
            ])
            logits = (utilities - utilities.max()) / temperature
            weights = np.exp(logits)
            probabilities = weights / weights.sum()
            for action, conditional in zip(actions, probabilities):
                updated[trajectory + (action,)] = probability * float(conditional)
        branches = updated
    return branches


def trajectory_divergences(
    first: dict[tuple[str, ...], float],
    second: dict[tuple[str, ...], float],
) -> tuple[float, float]:
    """KL en bits sur sequences puis sur leurs histogrammes complets.

    Aucun lissage : une masse positive face a une masse nulle donne l'infini.
    Les deux lois doivent porter sur des sequences de meme longueur. La seconde
    lecture conserve la distribution des histogrammes, contrairement au proxy
    existant qui agrege tous les coups ; ce sont deux observables distincts.
    """
    distributions = (first, second)
    lengths = {len(sequence) for distribution in distributions for sequence in distribution}
    if len(lengths) != 1:
        raise ValueError("les sequences doivent avoir une meme longueur")
    for distribution in distributions:
        if (not distribution or any(not np.isfinite(p) or p < 0 for p in distribution.values())
                or not np.isclose(sum(distribution.values()), 1.0, rtol=0, atol=1e-10)):
            raise ValueError("chaque loi doit etre une distribution de probabilite")

    def kl(p: dict, q: dict) -> float:
        result = 0.0
        for key, value in p.items():
            if value > 0:
                reference = q.get(key, 0.0)
                if reference == 0:
                    return float("inf")
                result += value * np.log2(value / reference)
        return float(result)

    def histogram_distribution(distribution: dict) -> dict:
        result: dict = {}
        for trajectory, probability in distribution.items():
            histogram = tuple(sorted((action, trajectory.count(action)) for action in set(trajectory)))
            result[histogram] = result.get(histogram, 0.0) + probability
        return result

    return kl(first, second), kl(histogram_distribution(first), histogram_distribution(second))


def performative_power(
    game_do: EvolutiveGame,
    game_skip: EvolutiveGame,
    horizon: int,
    n_sim: int,
    rng: np.random.Generator,
    equivalence: dict[str, str] | None = None,
) -> float:
    """Proxy ``P(R)`` — KL empirique (en bits) entre trajectoires ``do(eta)`` / ``do(-eta)``.

    ``D(Pr(traj | do(R)) || Pr(traj | do(not R)))`` est estimee par divergence KL
    sur les histogrammes d'actions des deux bras, a lissage de Laplace
    SYMETRIQUE sur l'union des supports (une action absente d'un bras pese
    ``log2(n_total)``, pas un plancher arbitraire : les deux bras recoivent le
    meme +1 sur le meme support).

    ``equivalence`` mappe chaque action vers sa classe d'equivalence (par
    defaut, l'identite) ; les histograms sont fusionnes par classe AVANT la KL.

    Semantique du contraste decoratif — deux lectures, pas une :

    - BRUT : une copie d'action (meme profil de paiements) reste une option
      DISTINGUEE — le softmax lui consacre du temps de jeu, et ``P(R) > 0`` ;
    - MARGINALISEE : passee sous ``equivalence`` (copie -> original), la
      simulation se fait SUR LES CLASSES (le jeu quotient : on tire la
      classe, puis un representant), donc la loi de jeu ne depend plus du
      nombre de representants et ``P(R) ~ 0`` — la copie ne change pas la
      dynamique de fond, seulement son habillage. C'est la meme equivalence
      action/classe que le quotient d'extensions du ``C_t``
      (``non_canonicity``).

    La lecture marginalisee n'est donc PAS la fusion a posteriori des
    trajectoires de la lecture brute : c'est une AUTRE simulation, celle du
    quotient. Une fusion posteriorie donnerait ``m · e^{u/τ}`` sur la classe
    (la classe recoit la masse de chacun de ses representants) et
    classerait un renommage transcrit par copie COEXISTANTE comme
    ``latent`` au lieu de ``decoratif`` — c'est le defaut corrige ici
    (#32078).

    Un coup ouvrant de vraies nouvelles actions garde un ``P(R)`` eleve dans
    les deux lectures : ses classes n'existent pas dans le bras de reference.
    """
    equiv = equivalence or {}

    def _cls(a: str) -> str:
        return equiv.get(a, a)

    def _counts(game: EvolutiveGame) -> dict[str, int]:
        agg: dict[str, int] = {}
        for _ in range(n_sim):
            for a, c in simulate_trajectory(
                game, horizon, rng, equivalence=equiv
            ).items():
                k = _cls(a)
                agg[k] = agg.get(k, 0) + c
        return agg

    cd, cs = _counts(game_do), _counts(game_skip)
    support = set(cd) | set(cs) | {_cls(a) for a in game_do.actions} | {_cls(a) for a in game_skip.actions}

    def _dist(counts: dict[str, int]) -> dict[str, float]:
        total = sum(counts.values()) + len(support)
        return {k: (counts.get(k, 0) + 1) / total for k in support}

    p, q = _dist(cd), _dist(cs)
    return float(sum(p[k] * np.log2(p[k] / q[k]) for k in support))


def institutionalization(
    extended_game: EvolutiveGame,
    eta: OntologicalMove,
    horizon: int,
    rng: np.random.Generator,
) -> float:
    """Persistance du coup ``eta`` apres retrait de son instigateur.

    ``extended_game`` est le jeu APRES application de ``eta`` (l'appelant
    controle donc les paiements des actions ouvertes — c'est eux, pas le coup,
    qui decident de la survie). Retourne la **fraction des coups** (sur
    ``horizon`` pas, joueurs reduits aux agents non-instigateurs) qui
    utilisent encore les actions ouvertes par ``eta`` : proche de 0.0 = le
    concept meurt avec son inventeur, > 0 = institutionnalise.
    """
    survivors = tuple(a for a in extended_game.agents if a != eta.proposer)
    if not survivors:
        return 0.0
    reduced = replace(extended_game, agents=survivors)
    opened = {a for acts in eta.opened_actions.values() for a in acts}
    counts = simulate_trajectory(reduced, horizon, rng)
    played = sum(counts.values())
    if played == 0:
        return 0.0
    return float(sum(c for a, c in counts.items() if a in opened) / played)


def irreversibility_debt(eta: OntologicalMove) -> float:
    """Proxy ``I(R) = cout(defaire) / cout(poser)`` — asymetrie creation/dissolution."""
    if eta.pose_cost <= 0:
        raise ValueError("pose_cost doit etre positif")
    return eta.undo_cost / eta.pose_cost


class FixedSpacePredictor:
    """Le predicteur d'espace fixe — la jambe Aaronson du banc.

    Apprend ``p(a)`` par comptage sur ``A`` fixe. Sa log-perte sur un support
    connu est bornee par l'entropie empirique : c'est le regime du freebit
    d'Aaronson (ignorer une **valeur** dans un espace donne). La premiere action
    hors de ``A`` ne lui coute pas une grande perte : elle lui revele que son
    espace etait le mauvais objet — ``surprise_structurelle`` la quantifie en
    bits de coordination manquante (``log2(|A| + 1)``, le +1 etant la porte
    que l'espace n'avait pas).
    """

    def __init__(self, actions: tuple[str, ...]) -> None:
        if not actions:
            raise ValueError("espace d'actions vide")
        if len(set(actions)) != len(actions):
            raise ValueError("les actions doivent etre distinctes")
        self.actions = tuple(actions)
        self._counts: dict[str, int] = {a: 0 for a in self.actions}

    def update(self, action: str) -> None:
        if action not in self._counts:
            raise KeyError(
                f"action {action!r} hors de l'espace fixe — le predicteur ne peut "
                "pas la representez (c'est le fait experimental, pas un bug)"
            )
        self._counts[action] += 1

    def log_loss(self, action: str, epsilon: float = 0.0) -> float:
        """Log-perte naturelle en bits ; ``epsilon`` lisse le zero-count."""
        if not np.isfinite(epsilon) or epsilon < 0:
            raise ValueError("epsilon doit etre fini et >= 0")
        if action not in self._counts:
            return self.surprise_structurelle()
        total = sum(self._counts.values()) + epsilon * len(self.actions)
        if total == 0:
            raise ValueError("aucune observation : utiliser epsilon > 0")
        p = (self._counts[action] + epsilon) / total
        return float(-np.log2(max(p, 1e-12)))

    def surprise_structurelle(self) -> float:
        """Perte d'un point hors support, en bits : ``log2(|A| + 1)``."""
        return float(np.log2(len(self.actions) + 1))


# ---------------------------------------------------------------------------
# Banc unique (tete de la strate 7) — unification transversale du depot
# ---------------------------------------------------------------------------
#
# ICT-46 (premier barreau) tourne les six proxys sur ses propres mecanismes
# jouets. Le banc unique (tete du palier, #23778) emploie les MEMES six proxys
# comme lentille sur des mecanismes qui changent l'espace des actions PARTOUT
# dans le depot, chacun transcrit depuis son organe natif de serie (volet A) ou
# sa copie pedagogique declaree (volet B). Le banc ne reimplimente rien : il
# mesure les proxys sur la transcription et CLASSE le coup (latent / nouveau /
# decoratif). Les trois controles et le temoin negatif vivent ici, dans l'organe.

@dataclass(frozen=True)
class BenchVerdict:
    """Resultat du banc unique pour un mecanisme : les six proxys + la classe.

    ``P_R`` est la lecture BRUTE de ``performative_power`` ; ``P_R_marg`` la
    lecture MARGINALISEE (copie -> original, via ``equivalence``). ``dA_t`` est
    l'ouverture politique BRUTE (descripteurs nouveaux) ; ``dA_t_marg`` la
    meme ouverture SOUS QUOTIENT par ``equivalence`` (classes nouvelles) :
    un renommage pur a ``dA_t > 0`` et ``dA_t_marg = 0``. ``temoin`` liste
    les violations du temoin negatif du 'decoratif' : vide = le verdict
    'decoratif' est tenu, non vide = le temoin a ROUGI (ce n'est pas decoratif).
    """

    mecanisme: str
    O_t: int
    dA_t: int
    C_t: int
    P_R: float
    P_R_marg: float
    institutionnalisation: float
    I_R: float
    classe: str
    temoin: tuple[str, ...] = ()
    dA_t_marg: int = 0


def classer_proxys(
    o_t: int,
    d_a_t: int,
    c_t: int,
    p_r_marg: float,
    institutionalisation: float,
    eps: float = 1e-2,
    d_a_t_marg: int | None = None,
) -> str:
    """Les controles du banc, decides par les proxys MESURES (brut et quotient).

    ``d_a_t_marg`` est l'ouverture politique SOUS QUOTIENT d'equivalence
    (nombre de classes d'actions nouvelles) ; ``None`` la pose egale a
    ``d_a_t`` (lecture brute, comportement historique).

    - ``nouveau``   : l'espace change reellement (``O_t > 0`` et ``dA_t_marg > 0``)
      ET le coup survit au retrait de son instigateur (``institutionnalisation > 0``) ;
    - ``nouveau (renommage actif)`` : des descripteurs nouveaux dont les
      CLASSES sont nouvelles sous quotient (``dA_t > 0``, ``dA_t_marg > 0``,
      ``O_t = 0``) — la copie change la dynamique de fond, ce n'est pas du
      vernis ;
    - ``ornamental`` : un concept nouveau qui n'ouvre RIEN (``O_t > 0``,
      ``dA_t_marg = 0``) — du verbiage, detecte par le garde-fou ``Delta A_t`` ;
    - ``latent``    : l'espace ne change pas sous quotient (``O_t = 0``,
      ``dA_t_marg = 0``) mais la coordonnee preexistante est activee
      (``P(R) marginalisee > eps``). La lecture marginalisee se fait sur le
      JEU QUOTIENT (le choix par classes, #32078) : une copie qui paie
      comme son original est donc invariante et lit ``decoratif``, pas
      ``latent``. ``latent`` designe desormais une copie dont la CLASSE a
      une utilite differente de l'original — une copie PORTEUSE, que
      ``verifier_equivalence`` nomme ;
    - ``decoratif`` : l'espace ne change pas sous quotient ET, sous
      marginalisation par equivalence, ``P(R) -> 0`` (<= ``eps``) et la
      famille d'extensions est canonique (``C_t = 1``). Un renommage pur
      (``dA_t > 0``, ``dA_t_marg = 0``) atterrit ICI : l'effet s'evapore
      sous le quotient — c'est le cas central de la strate. C'est aussi le
      cas d'une copie COEXISTANTE avec son original, des que le moteur
      simule le jeu quotient (#32078).
    """
    d_marg = d_a_t if d_a_t_marg is None else d_a_t_marg
    if o_t > 0 and d_marg > 0:
        return "nouveau" if institutionalisation > 0 else "nouveau (non institutionnalise)"
    if o_t > 0:
        return "ornamental (concept sans action ouverte)"
    if d_marg > 0:
        if institutionalisation > 0:
            return "nouveau (renommage actif)"
        return "nouveau (renommage actif, non institutionnalise)"
    if p_r_marg > eps:
        return "latent"
    if c_t == 1:
        return "decoratif"
    return "decoratif? (C_t > 1)"


def temoin_decoratif(
    o_t: int,
    d_a_t: int,
    c_t: int,
    p_r_marg: float,
    eps: float = 1e-2,
    d_a_t_marg: int | None = None,
) -> tuple[str, ...]:
    """Le temoin negatif du 'decoratif' — le DUAL NOMME du classifieur.

    Le verdict 'decoratif' tient si et seulement si les QUATRE conjoncts sont
    vrais : ``P(R) marginalisee < eps``, ``C_t == 1``, ``O_t == 0``,
    ``dA_t_marg == 0`` (ouverture nulle SOUS QUOTIENT ; ``None`` retombe sur
    l'ouverture brute). Chaque violation est nommee — le temoin ne contredit
    pas le classifieur, il NOMME les conjoints qui tombent : c'est une
    checklist du verdict lue sur les memes observables, pas un contradicteur
    independant (la falsifiabilite vit dans la mesure sous quotient, pas
    dans un second organe).

    - ``P(R)`` ne tombe pas a 0 sous l'equivalence -> l'habillage change en
      realite la trajectoire (un coup qui agit, pas du vernis) ;
    - ``C_t > 1`` -> le 'renommage' n'est pas un vrai renommage (les
      extensions ne sont pas equivalentes) ;
    - ``O_t > 0`` -> il y a un ajout reel de concepts (pas un habillage) ;
    - ``dA_t_marg > 0`` -> des classes d'actions nouvelles existent sous
      quotient (un renommage actif, pas decoratif) ; l'ouverture BRUTE
      ``d_a_t`` seule ne compte pas — un renommage pur a ``d_a_t > 0`` et
      reste decoratif.

    Retourne le n-uplet des violations (vide = le 'decoratif' est tenu).
    """
    d_marg = d_a_t if d_a_t_marg is None else d_a_t_marg
    violations: list[str] = []
    if p_r_marg > eps:
        violations.append("P(R) marginalisee > eps : l'habillage change la trajectoire")
    if c_t != 1:
        violations.append(f"C_t = {c_t} != 1 : les extensions ne sont pas equivalentes")
    if o_t > 0:
        violations.append(f"O_t = {o_t} > 0 : ajout reel de concepts")
    if d_marg > 0:
        violations.append(
            f"Delta A_t (marginalisee) = {d_marg} > 0 : classes d'actions nouvelles"
        )
    return tuple(violations)


def verifier_equivalence(
    g0: EvolutiveGame,
    g1: EvolutiveGame,
    equivalence: dict[str, str] | None,
) -> tuple[str, ...]:
    """Coherence des paiements d'une carte d'equivalence (revue contradictoire, #23778).

    Le quotient qui fait tenir les verdicts 'decoratif' et 'latent' est fourni
    par l'APPELANT : l'organe ne peut pas, seul, reconnaitre un renommage. Une
    carte qui fusionne deux actions aux **profils de paiements divergents** ne
    quotiente pas un habillage — elle efface une difference comportementale
    reelle, et le verdict 'decoratif' qu'elle produit est un faux. Cette garde
    nomme chaque paire fusionnee dont les paiements divergent : la copie est
    lue dans ``g1`` et l'original dans ``g0`` (avant le changement) **et**,
    quand l'original existe encore dans ``g1``, dans ``g1`` aussi (apres le
    changement). Comparer la copie a l'original d'avant seul laissait passer
    une copie qui suit l'ancien paiement alors que l'original a change
    (#35129 lot 3). Une carte coherente rend ``()``.

    La comparaison porte sur le vecteur des paiements sur l'union des agents
    (paiement absent = 0.0, la convention de ``EvolutiveGame.payoff``) : deux
    actions fusionnees doivent etre indiscernables pour CHAQUE agent pour que
    la fusion soit admissible.
    """
    if not equivalence:
        return ()
    agents = tuple(sorted(set(g0.agents) | set(g1.agents)))

    def _profil(game: EvolutiveGame, action: str) -> tuple[float, ...]:
        return tuple(round(game.payoff(ag, action), 9) for ag in agents)

    def _divergence(copie: str, original: str, p_copie: tuple[float, ...],
                    p_original: tuple[float, ...], quand: str) -> str | None:
        if p_copie == p_original:
            return None
        divergents = [ag for ag, x, y in zip(agents, p_copie, p_original) if x != y]
        return (
            f"classe {original!r} : {copie!r} paie {p_copie} "
            f"tandis que {original!r} paie {p_original} {quand} — la fusion "
            f"efface une difference comportementale pour {divergents}"
        )

    violations: list[str] = []
    for copie, original in sorted(equivalence.items()):
        if copie == original:
            continue
        p_copie = _profil(g1, copie)
        avant = _divergence(copie, original, p_copie, _profil(g0, original),
                            "avant le changement")
        if avant is not None:
            violations.append(avant)
        if original in g1.actions:
            apres = _divergence(copie, original, p_copie, _profil(g1, original),
                                "apres le changement")
            if apres is not None:
                violations.append(apres)
    return tuple(violations)


def jumeaux_comportementaux(
    g0: EvolutiveGame,
    g1: EvolutiveGame,
) -> tuple[tuple[str, str], ...]:
    """Paires d'actions indiscernables par leurs paiements, lue AVANT/APRES.

    Une carte d'equivalence OUBLIEE fait compter un renommage pur comme des
    classes nouvelles (faux 'nouveau'). Cette detection ne depend d'aucune
    carte : elle lit les faits bruts — pour chaque action de ``g1``, son
    vecteur de paiements sur l'union des agents, compare a ceux de ``g0``.
    Deux actions de meme nom ne forment pas une paire (meme descripteur, la
    comparaison n'apprend rien) ; une action de ``g1`` dont le profil ne se
    retrouve chez AUCUNE action de ``g0`` est behavioralement nouvelle — c'est
    elle que le verdict 'nouveau' doit designer.

    Limite nominale : un renommage et une vraie action nouvelle de profil de
    paiements identique sont indiscernables par la seule mesure comportementale
    — la grille ne les separe pas, et c'est un fait du banc, pas un defaut de
    cette fonction.
    """
    agents = tuple(sorted(set(g0.agents) | set(g1.agents)))

    def _profil(game: EvolutiveGame, action: str) -> tuple[float, ...]:
        return tuple(round(game.payoff(ag, action), 9) for ag in agents)

    profils_g0: dict[tuple[float, ...], list[str]] = {}
    for a in sorted(g0.actions):
        profils_g0.setdefault(_profil(g0, a), []).append(a)
    paires: list[tuple[str, str]] = []
    for a1 in sorted(g1.actions):
        if a1 in g0.actions:
            continue
        homonymes = profils_g0.get(_profil(g1, a1))
        if homonymes:
            paires.append((a1, homonymes[0]))
    return tuple(paires)


def bancher_mecanisme(
    mecanisme: str,
    g0: EvolutiveGame,
    g1: EvolutiveGame,
    eta: OntologicalMove,
    candidate_extensions: tuple[OntologicalMove, ...],
    equivalence: dict[str, str] | None = None,
    horizon: int = 40,
    n_sim: int = 60,
    rng: np.random.Generator | None = None,
    eps: float = 1e-2,
) -> BenchVerdict:
    """Point d'entree du banc unique : passe un mecanisme a la grille d'ICT-46.

    L'appelant transcrit l'effet du mecanisme — mesure par son **organe natif**
    de serie (volet A) ou par sa **copie pedagogique declaree** (volet B) — en
    une paire de jeux ``g0`` (avant) / ``g1`` (apres) + le coup ``eta`` qui le
    capture. Le banc mesure alors les six proxys sur cette transcription et
    **classe** le coup (``classer_proxys``), en exposant le temoin negatif
    (``temoin``). Il ne reimplimente aucun mecanisme d'une autre serie.

    ``candidate_extensions`` alimente ``C_t`` (``non_canonicity``, quotiente
    par ``equivalence``) ; ``equivalence`` alimente la lecture marginalisee de
    ``P(R)`` (copie -> original) ET l'ouverture politique sous quotient
    ``dA_t_marg`` (classes d'actions nouvelles) : la marginalisation est un
    QUOTIENT coherent sur les trois observables, pas un second tirage.
    ``g1`` joue le bras ``do(R)`` et ``g0`` le bras ``do(-R)``.
    """
    if rng is None:
        rng = np.random.default_rng(0)
    equiv = equivalence or {}
    cls0 = {equiv.get(a, a) for a in g0.actions}
    cls1 = {equiv.get(a, a) for a in g1.actions}
    d_a_t_marg = len(cls1 - cls0)
    o_t = expansion_ontology(g0, g1)
    d_a_t = political_opening(g0, g1)
    c_t = non_canonicity(g0, candidate_extensions, equivalence)
    # Les deux lectures partent du MEME etat du RNG : la lecture brute simule
    # le jeu des actions, la lecture quotient simule le jeu des CLASSES (le
    # choix par classes, #32078). Ce ne sont donc plus les memes
    # trajectoires : c'est le quotient, et non une fusion a posteriori, qui
    # porte l'invariance au changement de representation.
    paired_rng = deepcopy(rng)
    p_r = performative_power(g1, g0, horizon, n_sim, rng)
    p_r_marg = performative_power(g1, g0, horizon, n_sim, paired_rng, equivalence)
    inst = institutionalization(g1, eta, horizon, rng)
    i_r = irreversibility_debt(eta)
    return BenchVerdict(
        mecanisme=mecanisme,
        O_t=o_t,
        dA_t=d_a_t,
        C_t=c_t,
        P_R=p_r,
        P_R_marg=p_r_marg,
        institutionnalisation=inst,
        I_R=i_r,
        classe=classer_proxys(o_t, d_a_t, c_t, p_r_marg, inst, eps, d_a_t_marg),
        temoin=temoin_decoratif(o_t, d_a_t, c_t, p_r_marg, eps, d_a_t_marg),
        dA_t_marg=d_a_t_marg,
    )
