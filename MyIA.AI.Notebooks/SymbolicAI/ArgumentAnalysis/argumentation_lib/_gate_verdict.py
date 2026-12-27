# ==============================================================================
# Excerpt from EPITA-IS (2025-Epita-Intelligence-Symbolique)
# Source file : argumentation_analysis/reporting/restitution/readability_gate.py
# Source commit: 303aa6cd
# Source LICENSE: MIT (Copyright (c) 2025 jsboigeEpita)
# CoursIA copy: MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/argumentation_lib/_gate_verdict.py
# Copy LICENSE : MIT (inherited from upstream)
# Issue de pilotage #16457 (tronc EPITA, lot 3) -- See #16457 ; decision sur #29732
#
# EXTRAIT DECLARE (lignes 192-224 amont) : la classe ``GateVerdict`` telle
# quelle, avec son decorateur. Le module amont fait 849 lignes et depend de
# ``.acts`` ; il n'est pas vende (pas de re-vendor du tronc). Le carnet 08d porte
# sa propre distillation du gate de lisibilite.
# Extrait SHA1 : 00c12465460b9b6b4a1a67fb576f29e8da9c369d
# ==============================================================================
from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class GateVerdict:
    """Honest verdict of the readability gate.

    ``band`` is one of ``PASS`` / ``WARN`` / ``FAIL``:

    * **PASS** — every act is present and non-trivial, no enumeration smell.
    * **WARN** — present and readable, but a small number of bare framework
      references remain (residual enumeration). Reported, not blocked.
    * **FAIL** — a structural problem: a missing act, a manifest enumeration
      (many bare refs or repeated dump headings), or (if injected) a failed
      reader-check. The report is not considered readable.

    ``reasons`` are specific and human-readable (which act, how many bare refs,
    which questions the reader failed) so the verdict is auditable, not a black
    box.
    """

    band: str
    reasons: List[str] = field(default_factory=list)

    @property
    def passed(self) -> bool:
        """True for PASS/WARN (report is readable); False for FAIL."""
        return self.band in ("PASS", "WARN")

    def merge(self, other: "GateVerdict") -> "GateVerdict":
        """Combine two verdicts — the worse band wins, reasons accumulate."""
        order = {"PASS": 0, "WARN": 1, "FAIL": 2}
        worst = self if order[self.band] >= order[other.band] else other
        return GateVerdict(band=worst.band, reasons=[*self.reasons, *other.reasons])
