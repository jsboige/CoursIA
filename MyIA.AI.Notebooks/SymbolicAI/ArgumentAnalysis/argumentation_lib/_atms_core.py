# =============================================================================
# Verbatim copy from EPITA-IS (2025-Epita-Intelligence-Symbolique)
# Source file : argumentation_analysis/services/jtms/atms_core.py
# Source SHA1 : 70651a707a7ff37e6cd7502796300907a90d9783 (242L @ 713927e1)
# Source LICENSE: MIT (Copyright (c) 2025 jsboigeEpita)
# CoursIA copy: MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/argumentation_lib/_atms_core.py
# Copy LICENSE : MIT (inherited from upstream)
# Issue de pilotage #23163 (serie ArgumentAnalysis complete) -- See EPIC #23163
#
# ADAPTATION LOCALE (#32067) : ATMSNode conserve les environnements minimaux
# et propage les nouveaux supports minimaux aux justifications dependantes.
# L'implementation diverge donc volontairement de la copie upstream identifiee
# par le SHA ci-dessus. Le module amont n'importe que la bibliotheque standard;
# aucun prefixe `argumentation_analysis.*` n'a a etre reecrit.
# Role porte : ATMS -- etiquetage par environnements d'hypotheses
# Fins de ligne : l'amont livre ce fichier en CRLF, le depot l'impose en LF
# (`.gitattributes` : `*.py text eol=lf`) ; voir NOTICE-EPITA, section
# "Fins de ligne".
# =============================================================================
"""
ATMS (Assumption-based Truth Maintenance System) core module.

Integrated from student project 1.4.1-JTMS (Zebic, Leguere, Shan, Breant).
Provides assumption-based reasoning via environment tracking.

Unlike JTMS which tracks a single truth value per belief, ATMS tracks
the set of minimal assumption environments under which each node can be derived.

Label contract (#2094, decision documented after re-measurement):
    Labels grow from a new justification or a newly derived minimal
    environment propagated through dependent justifications. They are stripped
    only by an explicit `invalidate_environment`; there is no hypothesis-
    withdrawal API or global recomputation. An invalidated environment stays
    removed until a new justification re-derives it, and unrelated insertions
    do not restore labels. `invalidate_environment` clears the contradiction
    node (⊥) too, so a nogood is NOT durably recorded — consumers needing
    durable contradiction memory keep their own registry
    (see `hypothesis_tracker._contradicted_by`).

Classes:
    ATMSNode — A node with a label (set of valid environments)
    ATMSJustification — A rule relating in-nodes and out-nodes to a conclusion
    ATMS — The assumption-based truth maintenance system
"""

import logging
from itertools import product
from typing import Dict, FrozenSet, List, Optional, Set

logger = logging.getLogger("ATMS")

CONTRADICTION_SYMBOL = "\u22a5"  # ⊥


class ATMSNode:
    """A node in the ATMS, representing a proposition.

    Each node has a label: a set of minimal environments (frozensets of
    assumption names) under which this node can be derived.
    """

    def __init__(self, name: str, is_assumption: bool = False) -> None:
        self.name = name
        self.label: Set[FrozenSet[str]] = set()
        self.justifications: List["ATMSJustification"] = []
        self.is_assumption = is_assumption
        if is_assumption:
            self.label.add(frozenset({name}))

    def add_env(self, env: FrozenSet[str]) -> bool:
        """Add ``env`` if minimal, pruning its supersets from this label."""
        if any(existing.issubset(env) for existing in self.label):
            return False

        self.label = {
            existing for existing in self.label if not env.issubset(existing)
        }
        self.label.add(env)
        return True

    def __repr__(self) -> str:
        return self.name


class ATMSJustification:
    """A justification rule in the ATMS.

    A justification states: if all in_nodes are derivable AND none of the
    out_nodes are derivable (under the same environment), then the conclusion
    is derivable.
    """

    def __init__(
        self,
        in_nodes: List[ATMSNode],
        out_nodes: List[ATMSNode],
        conclusion: ATMSNode,
    ) -> None:
        self.in_nodes = in_nodes
        self.out_nodes = out_nodes
        self.conclusion = conclusion


class ATMS:
    """Assumption-based Truth Maintenance System.

    Tracks which combinations of assumptions (environments) support each node.
    Unlike JTMS, ATMS maintains all possible derivation paths simultaneously.

    Usage:
        atms = ATMS()
        atms.add_assumption("a")
        atms.add_assumption("b")
        atms.add_node("c")
        atms.add_justification(["a", "b"], [], "c")
        envs = atms.get_environments("c")  # {frozenset({"a", "b"})}
    """

    def __init__(self) -> None:
        self.nodes: Dict[str, ATMSNode] = {}
        self.contradiction_node = self.add_node(CONTRADICTION_SYMBOL)

    def add_node(self, name: str, is_assumption: bool = False) -> ATMSNode:
        """Add a node to the ATMS. Returns existing node if name already exists."""
        if name not in self.nodes:
            self.nodes[name] = ATMSNode(name, is_assumption)
            logger.debug(
                "Added %s node '%s'",
                "assumption" if is_assumption else "regular",
                name,
            )
        return self.nodes[name]

    def add_assumption(self, name: str) -> ATMSNode:
        """Add an assumption node (shorthand for add_node with is_assumption=True)."""
        return self.add_node(name, is_assumption=True)

    def add_justification(
        self,
        in_names: List[str],
        out_names: List[str],
        conclusion_name: str,
    ) -> None:
        """Add a rule and propagate its newly derived minimal environments.

        A new rule is evaluated against the current labels. When it adds a
        smaller environment, that environment is propagated incrementally
        through dependent justifications so their supersets are pruned too.
        Invalidation remains explicit and never triggers a global recompute
        (#2094 label contract).
        """
        for name in in_names + out_names + [conclusion_name]:
            if name not in self.nodes:
                raise KeyError(
                    f"Node '{name}' not found in ATMS. "
                    "Add it with add_node() or add_assumption() first."
                )

        in_nodes = [self.nodes[name] for name in in_names]
        out_nodes = [self.nodes[name] for name in out_names]
        conclusion = self.nodes[conclusion_name]

        justification = ATMSJustification(in_nodes, out_nodes, conclusion)
        conclusion.justifications.append(justification)

        # Empty in-list: conclusion derivable under the empty environment.
        if not in_nodes:
            self._add_env_and_propagate(conclusion, frozenset(), out_nodes)
            return

        in_env_lists = [list(node.label) for node in in_nodes]
        if any(not environments for environments in in_env_lists):
            return  # Some in-node has no valid environments

        for combination in product(*in_env_lists):
            merged_env = frozenset().union(*combination)
            self._add_env_and_propagate(conclusion, merged_env, out_nodes)

    @staticmethod
    def _is_blocked(env: frozenset[str], out_nodes: list[ATMSNode]) -> bool:
        """Return whether an out-node blocks this environment."""
        return any(
            any(blocking_env.issubset(env) for blocking_env in out_node.label)
            for out_node in out_nodes
        )

    def _add_env_and_propagate(
        self,
        node: ATMSNode,
        env: frozenset[str],
        out_nodes: list[ATMSNode],
    ) -> None:
        """Insert a minimal environment and propagate only that new support."""
        if (
            self._is_blocked(env, out_nodes)
            or not self.is_consistent(env)
            or not node.add_env(env)
        ):
            return

        if node.name == CONTRADICTION_SYMBOL:
            self.invalidate_environment(env)
            return

        pending: list[tuple[ATMSNode, frozenset[str]]] = [(node, env)]
        while pending:
            source, source_env = pending.pop()
            if source_env not in source.label or not self.is_consistent(source_env):
                continue

            # Justifications are stored on their conclusions. Find the rules
            # that consume this node, then evaluate only combinations that
            # include the newly inserted environment. This avoids re-running
            # old derivations after invalidate_environment (#2094).
            for candidate in self.nodes.values():
                for dependent in candidate.justifications:
                    for source_index, premise in enumerate(dependent.in_nodes):
                        if premise is not source:
                            continue

                        env_lists = [
                            [source_env]
                            if index == source_index
                            else list(input_node.label)
                            for index, input_node in enumerate(dependent.in_nodes)
                        ]
                        if any(not environments for environments in env_lists):
                            continue

                        for combination in product(*env_lists):
                            merged_env = frozenset().union(*combination)
                            if (
                                self._is_blocked(merged_env, dependent.out_nodes)
                                or not self.is_consistent(merged_env)
                            ):
                                continue

                            conclusion = dependent.conclusion
                            if not conclusion.add_env(merged_env):
                                continue
                            if conclusion.name == CONTRADICTION_SYMBOL:
                                self.invalidate_environment(merged_env)
                                continue
                            pending.append((conclusion, merged_env))

    def invalidate_environment(self, env: FrozenSet[str]) -> None:
        """Remove an inconsistent environment and all its supersets from all nodes.

        This includes ⊥ itself: the nogood is not durably recorded, and
        `is_consistent(env)` reads True again afterwards (#2094). Durability
        here is structural, not memorial — nothing re-propagates, so the
        stripped environments stay gone until a new justification re-derives
        them.
        """
        for node in self.nodes.values():
            node.label = {
                node_env for node_env in node.label if not env.issubset(node_env)
            }
        logger.debug("Invalidated environment %s and its supersets", set(env))

    def get_environments(self, node_name: str) -> Set[FrozenSet[str]]:
        """Get all valid environments for a node."""
        if node_name not in self.nodes:
            raise KeyError(f"Node '{node_name}' not found in ATMS.")
        return self.nodes[node_name].label

    def is_consistent(self, env: FrozenSet[str]) -> bool:
        """Check whether an environment is consistent (not contradictory)."""
        return frozenset(env) not in self.nodes[CONTRADICTION_SYMBOL].label

    def get_node(self, name: str) -> Optional[ATMSNode]:
        """Get a node by name, or None if not found."""
        return self.nodes.get(name)

    def get_assumptions(self) -> List[str]:
        """Get all assumption names."""
        return [
            name
            for name, node in self.nodes.items()
            if node.is_assumption and name != CONTRADICTION_SYMBOL
        ]

    def explain_node(self, node_name: str) -> Dict:
        """Explain why a node has its current environments.

        Returns a dict with the node's environments and the justifications
        that contribute to them.
        """
        if node_name not in self.nodes:
            raise KeyError(f"Node '{node_name}' not found in ATMS.")
        node = self.nodes[node_name]
        justification_info = []
        for j in node.justifications:
            justification_info.append(
                {
                    "in_nodes": [n.name for n in j.in_nodes],
                    "out_nodes": [n.name for n in j.out_nodes],
                }
            )
        return {
            "name": node_name,
            "is_assumption": node.is_assumption,
            "environments": [sorted(e) for e in node.label],
            "justifications": justification_info,
        }

    def show(self) -> str:
        """Return a string representation of all node labels."""
        lines = []
        for name, node in self.nodes.items():
            if name == CONTRADICTION_SYMBOL:
                continue
            envs = sorted([sorted(e) for e in node.label])
            lines.append(f"{name}: {envs}")
        return "\n".join(lines)
