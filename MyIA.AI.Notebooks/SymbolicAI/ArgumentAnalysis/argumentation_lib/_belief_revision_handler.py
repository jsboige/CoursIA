# =============================================================================
# Verbatim copy from EPITA-IS (2025-Epita-Intelligence-Symbolique)
# Source file : argumentation_analysis/agents/core/logic/belief_revision_handler.py
# Source SHA1 : 2b02bd64800e9b8c47489cba94ba03cd42b8948d (158L @ a8025f60)
# Source LICENSE: MIT (Copyright (c) 2025 jsboigeEpita)
# CoursIA copy: MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/argumentation_lib/_belief_revision_handler.py
# Copy LICENSE : MIT (inherited from upstream)
# Volet B etape 4 sub-tranche C186e -- See EPIC #4960
#
# DEPENDENCY NOTICE (G.9 honest caveat):
# This verbatim port has NO upstream `argumentation_analysis.*` imports AND
# NO sibling upstream imports -- only stdlib (`jpype`, `logging`, `typing`).
# The class symbol is therefore import-safe today; ONLY JPype-Tweety
# singletons are referenced (`jpype.JClass`, plus several
# `org.tweetyproject.logics.pl.syntax.*` and
# `org.tweetyproject.beliefdynamics.*` FQNs at construction time).
#
# G.9 surface test verified: top-level
# `from argumentation_lib._belief_revision_handler import BeliefRevisionHandler`
# succeeds (no upstream sibling imports). Failing import would mean the
# verbatim block was modified.
#
# Instantiation WILL FAIL at runtime until the JPype bridge singleton from
# C184 (`argumentation_lib.initialize_jvm`) is initialized and the target
# classes (`org.tweetyproject.logics.pl.syntax.PlBeliefSet`,
# `org.tweetyproject.beliefdynamics.operators.RandomKernelContractionOperator`,
# `org.tweetyproject.beliefdynamics.DefaultMultipleBaseExpansionOperator`,
# `org.tweetyproject.beliefdynamics.LeviMultipleBaseRevisionOperator`, ...)
# are exposed by the JVM. Until the JPype-Tweety bridge is properly
# initialized (sub-tranche C186g runtime bridge shim), the lazy accessor
# `argumentation_lib.get_belief_revision_handler_symbol()` returns the
# BeliefRevisionHandler class symbol without triggering instantiation.
#
# Chain anchor: a8025f60 (consistent with C186a #5237 MERGED, C186b #5234
# MERGED, C186c #5242 MERGED, C186d #5251 OPEN MERGEABLE). No upstream
# commits on belief_revision_handler.py between a8025f60 and HEAD (verified
# via `git log a8025f60..HEAD -- belief_revision_handler.py` = 0 commits).
#
# DECLARED LOCAL DEVIATION (NOT-VERBATIM, 2026-11-11, issue #23163 -- signal
# c.6784603097): the upstream verbatim copy declares
# ``REVISION_METHODS = {"dalal", "levi"}`` but NEVER consults it in
# ``revise()`` -- an unknown method string was silently routed through the
# Levi pattern and echoed verbatim in the ``method`` key of the result dict
# (committed notebook output, ``Argumentation-06c`` cell [7]). This copy adds
# a validation of ``method`` against ``REVISION_METHODS`` at the very top of
# ``revise()``, BEFORE the try block: an out-of-set value raises
# ``ValueError`` naming the accepted methods, without touching the JVM.
#
# SECOND DECLARED DEVIATION (2026-12-30, #16457 -- upstream #4303, commit
# f1e926061): the name ``dalal`` is withdrawn. Tweety ships the metric
# (``logics.pl.analysis.DalalDistance``) but no revision operator that uses it
# (class census of the 1.30 and 1.31 jars), and the two names ran the same Levi
# pattern: a result carried ``method=dalal`` for an operator that did not run.
# ``REVISION_METHODS`` is now ``{"levi"}``, the default is ``"levi"``, and
# ``dalal`` is refused with that reason. The upstream cast that lifts the JPype
# ambiguity on ``p&&q`` / ``p||q`` in ``revise()`` (commit 22d483715) is NOT
# taken here: ``Argumentation-06c`` section 7 measures that ambiguity.
#
# Everything else is byte-identical to the upstream source (SHA1 above).
# Declared in ``argumentation_lib/NOTICE-EPITA`` (Adaptations locales
# declarees), same mechanism as ``_adf_handler.py`` (2026-10-29).
# Contract test: ``tests/test_belief_revision_handler.py`` (JVM-free).
"""Handler for Belief Revision via TweetyProject.

Implements AGM-style belief revision operators:
- Levi revision (contraction + expansion)
- Kernel contraction
- Credibility-based multi-agent revision (CrMas)

All operators work on propositional logic belief sets.

The distance-based revision is NOT among them: Tweety ships the metric
(``logics.pl.analysis.DalalDistance``) but no operator that uses it, so the
name ``dalal`` is refused rather than answered by the Levi pattern.
"""

import jpype
import logging
from typing import List, Dict, Any, Optional

logger = logging.getLogger(__name__)


class BeliefRevisionHandler:
    """AGM belief revision using Tweety's beliefdynamics module."""

    #: One name, one operator: only the names of operators that really run.
    REVISION_METHODS = {"levi"}

    def __init__(self, initializer_instance=None):
        if initializer_instance and not initializer_instance.is_jvm_ready():
            raise RuntimeError(
                "BeliefRevisionHandler instantiated before JVM is ready."
            )
        # PL classes
        self.PlBeliefSet = jpype.JClass(
            "org.tweetyproject.logics.pl.syntax.PlBeliefSet"
        )
        self.PlParser = jpype.JClass("org.tweetyproject.logics.pl.parser.PlParser")
        self.PlFormula = jpype.JClass("org.tweetyproject.logics.pl.syntax.PlFormula")
        self.Proposition = jpype.JClass(
            "org.tweetyproject.logics.pl.syntax.Proposition"
        )
        self.PlNegation = jpype.JClass("org.tweetyproject.logics.pl.syntax.Negation")
        # Revision operators. NB: a prior revision referenced a fabricated
        # ``org.tweetyproject.beliefdynamics.revops.DalalRevision`` class here
        # — that class does NOT exist in Tweety 1.28 (there is no ``revops``
        # package at all). The lookup crashed __init__ on every real run → the
        # ``belief_revision`` phase FAILED, and because it is the FIRST
        # revision operator loaded, the 4 valid operators below were never
        # reached. A second, deeper bug was hidden behind it: the prior code
        # constructed ``KernelContractionOperator(RandomIncision())`` but that
        # ctor requires (IncisionFunction, KernelProvider) — 2 args, not 1.
        # The self-contained ctor is
        # ``org.tweetyproject.beliefdynamics.operators.RandomKernelContractionOperator``
        # (no-arg: wires its own incision + kernel provider), so we use that.
        # Tweety exposes no distance-based revision operator class, so there
        # is nothing to load under the name ``dalal``: ``revise()`` refuses it.
        self.KernelContraction = jpype.JClass(
            "org.tweetyproject.beliefdynamics.operators.RandomKernelContractionOperator"
        )
        self.DefaultExpansion = jpype.JClass(
            "org.tweetyproject.beliefdynamics.DefaultMultipleBaseExpansionOperator"
        )
        self.LeviRevision = jpype.JClass(
            "org.tweetyproject.beliefdynamics.LeviMultipleBaseRevisionOperator"
        )

    def _parse_belief_set(self, formulas: List[str]) -> Any:
        """Parse a list of PL formula strings into a PlBeliefSet."""
        parser = self.PlParser()
        bs = self.PlBeliefSet()
        for formula_str in formulas:
            formula = parser.parseFormula(formula_str)
            bs.add(formula)
        return bs

    def revise(
        self,
        belief_set: List[str],
        new_belief: str,
        method: str = "levi",
    ) -> Dict[str, Any]:
        """Revise a belief set with new information.

        Args:
            belief_set: List of PL formula strings (current beliefs).
            new_belief: Formula to incorporate.
            method: Revision method -- must be one of ``REVISION_METHODS``
                (``"levi"``); anything else raises ``ValueError``, and
                ``"dalal"`` is refused with its reason (declared local
                deviations, see module header).

        Returns:
            Dict with revised belief set and statistics.
        """
        # Declared local deviation (NOT-VERBATIM, 2026-11-11, issue #23163):
        # upstream never consulted REVISION_METHODS here -- an unknown method
        # was silently routed through the Levi pattern and echoed verbatim in
        # the result. Validate BEFORE the try block: the refusal raises
        # without touching the JVM (JVM-free contract test pins this).
        if method == "dalal":
            raise ValueError(
                "revision method 'dalal' is not offered: Tweety ships the "
                "metric (DalalDistance) but no revision operator that uses "
                f"it. Expected one of {sorted(self.REVISION_METHODS)}"
            )
        if method not in self.REVISION_METHODS:
            raise ValueError(
                f"Unknown revision method {method!r}: expected one of "
                f"{sorted(self.REVISION_METHODS)} (BeliefRevisionHandler."
                f"REVISION_METHODS)"
            )
        try:
            bs = self._parse_belief_set(belief_set)
            parser = self.PlParser()
            new_formula = parser.parseFormula(new_belief)

            # The one offered method runs the Levi pattern (contraction +
            # expansion). RandomKernelContractionOperator is no-arg
            # (self-contained incision + kernel provider).
            contraction = self.KernelContraction()
            expansion = self.DefaultExpansion()
            operator = self.LeviRevision(contraction, expansion)

            revised = operator.revise(bs, new_formula)

            revised_formulas = [str(f) for f in revised]

            return {
                "method": method,
                "original": belief_set,
                "new_belief": new_belief,
                "revised": sorted(revised_formulas),
                "statistics": {
                    "original_size": len(belief_set),
                    "revised_size": len(revised_formulas),
                },
            }
        except jpype.JException as e:
            logger.error(f"Java exception in belief revision: {e}")
            raise RuntimeError(f"Belief revision failed: {e}") from e

    def contract(
        self,
        belief_set: List[str],
        formula_to_remove: str,
    ) -> Dict[str, Any]:
        """Contract a belief set by removing a formula.

        Args:
            belief_set: List of PL formula strings.
            formula_to_remove: Formula to contract.

        Returns:
            Dict with contracted belief set.
        """
        try:
            bs = self._parse_belief_set(belief_set)
            parser = self.PlParser()
            formula = parser.parseFormula(formula_to_remove)

            contraction = self.KernelContraction()
            contracted = contraction.contract(bs, formula)

            contracted_formulas = [str(f) for f in contracted]

            return {
                "operation": "contraction",
                "original": belief_set,
                "removed": formula_to_remove,
                "contracted": sorted(contracted_formulas),
                "statistics": {
                    "original_size": len(belief_set),
                    "contracted_size": len(contracted_formulas),
                },
            }
        except jpype.JException as e:
            logger.error(f"Java exception in belief contraction: {e}")
            raise RuntimeError(f"Belief contraction failed: {e}") from e
