"""Etat partage des agents (cellule 5 du carnet Lean-09)."""

import asyncio
import json
import os
import sys
import warnings
import time
import uuid
from datetime import datetime
from enum import Enum
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


# --- cellule 5 ---
# =============================================================================
# Section 1 - ProofState: État Partage pour Multi-Agents
# =============================================================================
# Pattern inspire de RhetoricalAnalysisState dans ArgumentAnalysis
# Permet la synchronisation entre agents avec designation explicite

import os
import sys
import json
import time
import uuid
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Any, Tuple
from datetime import datetime
from enum import Enum
from pathlib import Path

# --- Detection robuste du repertoire du notebook ---
# Fonctionne sous Windows, Linux, macOS et WSL (Epic #2314, Issue #2315)
notebook_dir = None

# Strategie 1: Variable environnement LEAN_NOTEBOOK_DIR
if os.getenv("LEAN_NOTEBOOK_DIR"):
    notebook_dir = Path(os.getenv("LEAN_NOTEBOOK_DIR"))
    if not (notebook_dir / "lean_runner.py").exists():
        notebook_dir = None

# Strategie 2: Chercher dans cwd et parents (cross-platform)
if not notebook_dir:
    cwd = Path.cwd().resolve()
    current = cwd
    for _ in range(10):
        candidate = current / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean"
        if candidate.exists() and (candidate / "lean_runner.py").exists():
            notebook_dir = candidate
            break
        current = current.parent
        if current == current.parent:
            break

# Strategie 3: Chemins hardcodes (fallback dynamique, Epic #2314)
if not notebook_dir:
    _drive = Path.cwd().resolve().drive
    for _drive_letter in ([_drive[0]] if _drive else ['c', 'd']):
        for _root in [f"{_drive_letter}:/dev/CoursIA", f"{_drive_letter.upper()}/dev/CoursIA"]:
            _candidate = Path(_root) / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean"
            if _candidate.exists() and (_candidate / "lean_runner.py").exists():
                notebook_dir = _candidate
                break
        if notebook_dir:
            break

if not notebook_dir:
    notebook_dir = Path.cwd()
    warnings.warn("lean_runner.py non trouve, fallback sur le repertoire courant",
                  stacklevel=2)

# --- Importer lean_runner.py ---
if notebook_dir and str(notebook_dir) not in sys.path:
    sys.path.insert(0, str(notebook_dir))

# --- Enumerations ---

class ProofStrategy(Enum):
    """Strategie de preuve en cours."""
    EXPLORATION = "exploration"      # Recherche initiale de lemmes
    REFINEMENT = "refinement"        # Affinage des tactiques
    VALIDATION = "validation"        # Vérification finale
    RECOVERY = "recovery"            # Recuperation apres echecs

class TacticDifficulty(Enum):
    """Niveau de difficulte des tactiques."""
    SIMPLE = "simple"      # rfl, exact, omega
    INTERMEDIATE = "intermediate"  # simp, ring, linarith
    ADVANCED = "advanced"  # induction, cases

class ProofPhase(Enum):
    """Phase de la boucle de preuve."""
    INIT = "init"
    SEARCH = "search"
    GENERATE = "generate"
    VERIFY = "verify"
    ANALYZE = "analyze"
    COMPLETE = "complete"
    FAILED = "failed"

# --- ProofState: État partage entre agents ---

@dataclass
class TacticAttempt:
    """Une tentative de tactique."""
    tactic: str
    success: bool
    error: Optional[str] = None
    timestamp: datetime = field(default_factory=datetime.now)
    state_before: Optional[str] = None
    confidence: Optional[float] = None
    explanation: Optional[str] = None

@dataclass
class ProofState:
    """
    État partage entre les agents pour la preuve d'un théorème.
    Permet la coordination sans couplage fort.
    """
    # Identifiants
    session_id: str = field(default_factory=lambda: str(uuid.uuid4())[:8])
    theorem_name: str = ""
    theorem_statement: str = ""

    # État de la preuve
    current_goal: str = ""
    current_proof: List[str] = field(default_factory=list)
    phase: ProofPhase = ProofPhase.INIT
    strategy: ProofStrategy = ProofStrategy.EXPLORATION

    # Résultats des agents
    discovered_lemmas: List[str] = field(default_factory=list)
    generated_tactics: List[str] = field(default_factory=list)
    tactic_history: List[TacticAttempt] = field(default_factory=list)

    # Metriques
    iteration: int = 0
    max_iterations: int = 10
    start_time: datetime = field(default_factory=datetime.now)

    # Erreurs et diagnostics
    last_error: Optional[str] = None
    final_proof: Optional[str] = None
    error_count: int = 0

    # Vérification tracking
    verification_results: List[Dict[str, Any]] = field(default_factory=list)
    total_lean_time_ms: float = 0.0

    # Agent designation for orchestration
    _next_agent: Optional[str] = field(default=None, repr=False)

    def add_tactic_attempt(self, tactic: str, state_before: Optional[str] = None,
                           confidence: Optional[float] = None, explanation: Optional[str] = None,
                           success: bool = False, error: Optional[str] = None) -> str:
        """Enregistre une tentative de tactique."""
        attempt_id = f"attempt_{len(self.tactic_history) + 1}"
        self.tactic_history.append(TacticAttempt(
            tactic=tactic,
            success=success,
            error=error,
            state_before=state_before,
            confidence=confidence,
            explanation=explanation
        ))
        if success:
            self.current_proof.append(tactic)
        else:
            self.error_count += 1
            self.last_error = error
        return attempt_id

    def add_lemma(self, name: str, statement: str, namespace: str = "", relevance: float = 0.5) -> str:
        """Ajoute un lemme decouvert a la liste.

        ``name`` arrive deja qualifie dans tous les appels des agents et du
        carnet (``"Nat.add_zero"``, ``"Eq.refl"``) ; le troisieme argument ne
        nomme pas un espace de noms Lean mais la famille du lemme (``"Nat"``,
        ``"Logic"``). Le concatener fabriquait ``"Nat.Nat.add_zero"`` et
        ``"Logic.Eq.refl"`` : deux noms qui n'existent pas dans Lean, qu'un
        etudiant recopie en vain dans son but. Un nom qui porte deja un point
        est donc conserve tel quel ; le prefixe ne s'applique qu'aux noms nus
        (``"add_zero"`` avec ``"Nat"``).
        """
        lemma_id = name if not namespace or "." in name else f"{namespace}.{name}"
        lemma_info = f"{lemma_id}: {statement} (relevance: {relevance})"
        if lemma_info not in self.discovered_lemmas:
            self.discovered_lemmas.append(lemma_info)
        return lemma_id

    def get_context_summary(self) -> str:
        """Resume le contexte pour les agents."""
        return f"""
Théorème: {self.theorem_name}
Enonce: {self.theorem_statement}
But actuel: {self.current_goal}
Phase: {self.phase.value}
Strategie: {self.strategy.value}
Iteration: {self.iteration}/{self.max_iterations}
Tactiques reussies: {len(self.current_proof)}
Erreurs: {self.error_count}
Derniere erreur: {self.last_error or 'Aucune'}
""".strip()


    

    # --- Properties for compatibility ---
    @property
    def tactics_history(self) -> List[TacticAttempt]:
        """Alias pour tactic_history (compatibilite)."""
        return self.tactic_history

    @property
    def proof_complete(self) -> bool:
        """True si la preuve est complète."""
        return self.phase == ProofPhase.COMPLETE
    
    @proof_complete.setter
    def proof_complete(self, value: bool):
        """Définit la completion de la preuve."""
        if value:
            self.phase = ProofPhase.COMPLETE
        elif self.phase == ProofPhase.COMPLETE:
            self.phase = ProofPhase.VERIFY
    
    @property
    def iteration_count(self) -> int:
        """Alias pour iteration (compatibilite)."""
        return self.iteration
    
    @iteration_count.setter
    def iteration_count(self, value: int):
        """Définit le compteur d'iterations."""
        self.iteration = value

    def increment_iteration(self):
        """Incremente le compteur d'iterations."""
        self.iteration += 1
    
    def designate_next_agent(self, agent_name: str):
        """Designe l'agent qui doit intervenir ensuite."""
        self._next_agent = agent_name
    
    def consume_next_agent_designation(self) -> Optional[str]:
        """Retourne et efface la designation d'agent."""
        agent = self._next_agent
        self._next_agent = None
        return agent
    
    def get_state_snapshot(self, summarize: bool = True) -> Dict[str, Any]:
        """Retourne un snapshot de l'état pour les plugins."""
        if summarize:
            return {
                "session_id": self.session_id,
                "theorem": self.theorem_statement,
                "goal": self.current_goal,
                "phase": self.phase.value,
                "strategy": self.strategy.value,
                "iteration": f"{self.iteration}/{self.max_iterations}",
                "proof_steps": len(self.current_proof),
                "discovered_lemmas": len(self.discovered_lemmas),
                "errors": self.error_count,
                "last_error": self.last_error
            }
        else:
            return self.to_dict()


    def add_verification(self, attempt_id: str, success: bool, output: str, errors: str,
                         remaining_goals: Optional[str] = None, exec_time_ms: float = 0.0,
                         mode: str = "lean_interact") -> str:
        """Enregistre un résultat de vérification Lean."""
        verif_id = f"verif_{len(self.verification_results) + 1}"
        self.verification_results.append({
            "id": verif_id,
            "attempt_id": attempt_id,
            "success": success,
            "output": output,
            "errors": errors,
            "remaining_goals": remaining_goals,
            "exec_time_ms": exec_time_ms,
            "mode": mode,
            "timestamp": datetime.now().isoformat()
        })
        return verif_id


    def set_proof_complete(self, proof: str):
        """Marque la preuve comme terminée et change la phase."""
        self.final_proof = proof
        self.phase = ProofPhase.COMPLETE


    def set_strategy(self, strategy: 'ProofStrategy'):
        """Change la stratégie de preuve."""
        self.strategy = strategy

    def to_dict(self) -> Dict[str, Any]:
        """Serialise l'état."""
        return {
            "session_id": self.session_id,
            "theorem_name": self.theorem_name,
            "theorem_statement": self.theorem_statement,
            "current_goal": self.current_goal,
            "current_proof": self.current_proof,
            "phase": self.phase.value,
            "strategy": self.strategy.value,
            "discovered_lemmas": self.discovered_lemmas,
            "generated_tactics": self.generated_tactics,
            "iteration": self.iteration,
            "max_iterations": self.max_iterations,
            "error_count": self.error_count,
            "last_error": self.last_error
        }
