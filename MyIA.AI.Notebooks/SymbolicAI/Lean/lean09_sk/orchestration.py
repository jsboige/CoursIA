"""Orchestration GroupChat (cellule 35 du carnet Lean-09)."""

import asyncio
import json
import os
import re
import sys
import time
import traceback
import uuid
from datetime import datetime
from pathlib import Path
from typing import Any, Dict, List, Optional

from .agents import SK_AVAILABLE, SimpleAgent, create_agents
from .state import ProofPhase, ProofState


# --- cellule 35 ---
class ProofAgentGroupChat:
    """
    Orchestre les agents pour la preuve de théorèmes.
    Supporte mode simulation (SimpleAgent) et mode SK (ChatCompletionAgent).
    """

    def __init__(self, agents: Dict[str, Any], state: ProofState, use_sk: bool = True):
        self.agents = agents
        self.state = state
        self.use_sk = use_sk and SK_AVAILABLE
        self.history = []
        self._proof_tactics_found = []  # Track tactics found across iterations

    def run(self, initial_message: str, verbose: bool = True) -> str:
        """Exécute la conversation multi-agents."""
        if self.use_sk:
            # Mode Semantic Kernel - utilise async
            import asyncio
            import nest_asyncio
            nest_asyncio.apply()
            try:
                loop = asyncio.get_event_loop()
                return loop.run_until_complete(self._run_sk(initial_message, verbose))
            except RuntimeError:
                return asyncio.run(self._run_sk(initial_message, verbose))
        else:
            # Mode simulation - sync
            return self._run_fallback(initial_message, verbose)

    async def _run_sk(self, initial_message: str, verbose: bool = True) -> str:
        """Exécution avec Semantic Kernel ChatCompletionAgent - LOGGING AMELIORE."""
        from semantic_kernel.contents.chat_history import ChatHistory
        from semantic_kernel.contents.chat_message_content import ChatMessageContent
        from semantic_kernel.contents.utils.author_role import AuthorRole
        from datetime import datetime
        import re

        def clean_response(text: str) -> str:
            """Nettoie les reponses LLM (supprime newlines excessifs)."""
            # Remplacer sequences de 3+ newlines par 2
            text = re.sub(r'\n{3,}', '\n\n', text)
            # Supprimer espaces en debut/fin
            text = text.strip()
            return text

        def format_timestamp() -> str:
            """Retourne timestamp lisible."""
            return datetime.now().strftime("%H:%M:%S.%f")[:-3]

        if verbose:
            session_start = datetime.now()
            print("=" * 70)
            print(f"SESSION MULTI-AGENTS (SK)")
            print(f"Theoreme: {initial_message[:100]}...")
            print("=" * 70)

        # Creer l'historique de chat partage entre les agents
        chat_history = ChatHistory()
        chat_history.add_user_message(initial_message)
        failed_turns = 0

        current_message = initial_message
        agent_order = ["SearchAgent", "TacticAgent", "VerifierAgent", "CriticAgent", "CoordinatorAgent"]

        for i in range(self.state.max_iterations):
            self.state.iteration = i + 1
            self.state.increment_iteration()
            iter_start = datetime.now()

            # Determiner l'agent a utiliser
            designated = self.state.consume_next_agent_designation()
            if designated and designated in self.agents:
                agent_name = designated
            else:
                agent_name = agent_order[i % len(agent_order)]

            agent = self.agents.get(agent_name)
            if not agent:
                continue

            if verbose:
                print(f"\n{'─' * 70}")
                elapsed = (datetime.now() - session_start).total_seconds()
                print(f"[+{elapsed:.2f}s] TOUR {self.state.iteration_count} | Agent: {agent_name}")
                print(f"{'─' * 70}")

            # Invoquer l'agent SK de maniere asynchrone
            try:
                response_text = ""

                # ChatCompletionAgent.invoke() prend un ChatHistory et retourne un AsyncIterable
                async for response in agent.invoke(chat_history):
                    if hasattr(response, 'content') and response.content:
                        response_text += str(response.content)
                    elif hasattr(response, 'items'):
                        # Si c'est un ChatMessageContent avec items
                        for item in response.items:
                            if hasattr(item, 'text'):
                                response_text += item.text

                if not response_text:
                    response_text = f"[{agent_name}] Pas de reponse"

                # Nettoyer la reponse
                response_text = clean_response(response_text)

                # Ajouter la reponse a l'historique
                chat_history.add_assistant_message(response_text)

                # Ajouter le prochain message utilisateur (contexte pour le prochain agent)
                if i < self.state.max_iterations - 1:
                    next_context = f"Continue la preuve. Reponse precedente de {agent_name}: {response_text[:200]}"
                    chat_history.add_user_message(next_context)

                # Mettre a jour l'état selon la reponse
                self._update_state_from_response(agent_name, response_text)

            except Exception as e:
                import traceback
                response_text = f"Erreur agent {agent_name}: {str(e)}"
                failed_turns += 1
                if verbose:
                    print(f"  [ERROR] {e}")
                    traceback.print_exc()

            iter_duration = (datetime.now() - iter_start).total_seconds()

            self.history.append({
                "iteration": self.state.iteration_count,
                "agent": agent_name,
                "response": response_text,
                "duration_s": iter_duration
            })

            if verbose:
                # Afficher reponse complète (pas tronquee)
                print(f"  Reponse ({len(response_text)} chars, {iter_duration:.2f}s):")
                # Indenter chaque ligne pour lisibilite
                for line in response_text.split('\n')[:30]:  # Max 30 lignes
                    if line.strip():
                        print(f"    {line}")
                if response_text.count('\n') > 30:
                    print(f"    ... ({response_text.count(chr(10)) - 30} lignes supprimees)")

            if self.state.proof_complete:
                if verbose:
                    elapsed = (datetime.now() - session_start).total_seconds(); print(f"\n[+{elapsed:.2f}s] PREUVE TROUVEE!")
                    print(f"  Tactique finale: {self.state.final_proof}")
                break

            current_message = response_text

        # Un fournisseur qui refuse chaque tour (cle desactivee, quota epuise) ne
        # doit pas se lire comme une session terminee : la cellule echoue.
        if failed_turns == self.state.iteration_count:
            raise RuntimeError(
                f"aucun tour n'a repondu : le fournisseur LLM a refuse les {failed_turns} appels "
                "(voir la premiere trace ci-dessus)"
            )
        if verbose:
            print("\n" + "=" * 70)
            total_time = (datetime.now() - session_start).total_seconds()
            print(f"SESSION TERMINEE (duree totale: {total_time:.2f}s)")
            print(f"  Iterations: {self.state.iteration_count}")
            print(f"  Lemmes decouverts: {len(self.state.discovered_lemmas)}")
            print(f"  Tactiques essayees: {len(self.state.tactics_history)}")
            print("=" * 70)

        return self.state.final_proof or "Preuve non trouvee"


    def _update_state_from_response(self, agent_name: str, response: str):
        """Met a jour l'état partage en fonction de la reponse de l'agent."""
        import re
        response_lower = response.lower()

        # Detection des lemmes decouverts
        if "lemma:" in response_lower or "found:" in response_lower or "nat." in response_lower:
            lemma_matches = re.findall(r'(Nat\.\w+|Eq\.\w+|List\.\w+)', response)
            for lemma in lemma_matches:
                if lemma not in self.state.discovered_lemmas:
                    self.state.discovered_lemmas.append(lemma)

        # Detection des tactiques - track across iterations
        proof_patterns = [
            (r'simp\s*\[[^\]]*\]', 'simp'),
            (r'\brfl\b', 'rfl'),
            (r'exact\s+\w+', 'exact'),
            (r'\bring\b', 'ring'),
            (r'\bomega\b', 'omega'),
            (r'\blinarith\b', 'linarith'),
            (r'\bdecide\b', 'decide'),
        ]

        for pattern, tactic_name in proof_patterns:
            if re.search(pattern, response, re.IGNORECASE):
                if tactic_name not in self._proof_tactics_found:
                    self._proof_tactics_found.append(tactic_name)
                    self.state.tactics_history.append(response[:100])

        # Detection de preuve complète (audit #17357, constats 1-3) :
        # ANTI-ARTEFACT -- une preuve n'est déclarée complète que si
        # l'extraction retient un énoncé COMPLET : "theorem ... := by
        # <tactique>" avec au moins un token après by, ou une forme terminale
        # ":= <tactique>" (ex. rfl). Les signaux verbaux ("verified", "preuve
        # réussie"...), un bloc tronqué à ":= by" ou un nom de tactique isolé
        # ("rfl", "exact") ne suffisent plus : jamais de faux "Success: True"
        # sur un artefact de parsing.

        # Extraction validée : parcourir TOUS les blocs de code de la réponse
        # (le modèle énonce souvent le théorème dans un premier bloc et la
        # preuve complète dans un second) et retenir le premier énoncé complet.
        validated_proof = None
        for block_match in re.finditer(r'```(?:lean)?\s*\n(.*?)```', response, re.DOTALL):
            code_content = block_match.group(1).strip()
            is_complete = re.search(r':=\s*by\s+\S+', code_content) or re.search(r':=\s*rfl\b', code_content)
            if is_complete:
                if len(code_content) > 400:
                    cut = code_content[:400]
                    nl = cut.rfind('\n')
                    code_content = cut[:nl] if nl > 0 else cut
                validated_proof = code_content
                break

        # Repli hors bloc de code : un énoncé complet sur une seule ligne.
        # Scan ligne par ligne -- jamais au-dela de la fin de ligne : un
        # énoncé tronqué à ":= by" ne peut pas être complété par la suite.
        if validated_proof is None:
            for line in response.split('\n'):
                m = re.search(r'theorem\s+\w+[^\n]*', line)
                if m and ':=' in m.group(0):
                    stmt = m.group(0).strip()
                    if re.search(r':=\s*by\s+\S+', stmt) or re.search(r':=\s*rfl\b', stmt):
                        validated_proof = stmt[:400]
                        break

        if validated_proof is not None:
            self.state.phase = ProofPhase.COMPLETE
            self.state.final_proof = validated_proof
        # Sinon : signaux insuffisants -- la boucle multi-agents continue,
        # l'echec d'extraction n'est jamais maquille en succes.

        # Detection de delegation
        delegate_patterns = [
            (r'@TacticAgent|delegate.*TacticAgent', 'TacticAgent'),
            (r'@VerifierAgent|delegate.*VerifierAgent', 'VerifierAgent'),
            (r'@CriticAgent|delegate.*CriticAgent', 'CriticAgent'),
            (r'@CoordinatorAgent|delegate.*CoordinatorAgent', 'CoordinatorAgent'),
            (r'@SearchAgent|delegate.*SearchAgent', 'SearchAgent'),
        ]
        for pattern, target in delegate_patterns:
            if re.search(pattern, response, re.IGNORECASE):
                self.state.designate_next_agent(target)
                break

    def _run_fallback(self, initial_message: str, verbose: bool = True) -> str:
        """Exécution sans Semantic Kernel (mode simulation) - LOGGING AMELIORE."""
        from datetime import datetime

        def format_timestamp() -> str:
            return datetime.now().strftime("%H:%M:%S.%f")[:-3]

        session_start = datetime.now()
        if verbose:
            print("=" * 70)
            print(f"SESSION MULTI-AGENTS (Simulation)")
            print(f"Theoreme: {initial_message[:100]}...")
            print("=" * 70)

        current_message = initial_message
        agent_order = ["SearchAgent", "TacticAgent", "VerifierAgent", "CriticAgent", "CoordinatorAgent"]

        for i in range(self.state.max_iterations):
            self.state.iteration = i + 1
            iter_start = datetime.now()

            designated = self.state.consume_next_agent_designation()
            if designated and designated in self.agents:
                agent_name = designated
            else:
                agent_name = agent_order[i % len(agent_order)]

            agent = self.agents.get(agent_name)
            if not agent:
                continue

            if verbose:
                print(f"\n{'─' * 70}")
                elapsed = (datetime.now() - session_start).total_seconds()
                print(f"[+{elapsed:.2f}s] TOUR {self.state.iteration_count} | Agent: {agent_name}")
                print(f"{'─' * 70}")

            response = agent.invoke(current_message, self.state)
            iter_duration = (datetime.now() - iter_start).total_seconds()

            self.history.append({
                "iteration": self.state.iteration_count,
                "agent": agent_name,
                "response": response,
                "duration_s": iter_duration
            })

            if verbose:
                print(f"  Reponse ({len(response)} chars, {iter_duration:.3f}s):")
                for line in response.split('\n')[:20]:
                    if line.strip():
                        print(f"    {line}")
                if response.count('\n') > 20:
                    print(f"    ... ({response.count(chr(10)) - 20} lignes supprimees)")

            if self.state.proof_complete:
                if verbose:
                    elapsed = (datetime.now() - session_start).total_seconds(); print(f"\n[+{elapsed:.2f}s] PREUVE TROUVEE!")
                    print(f"  Tactique finale: {self.state.final_proof}")
                break

            current_message = response

        if verbose:
            print("\n" + "=" * 70)
            total_time = (datetime.now() - session_start).total_seconds()
            print(f"SESSION TERMINEE (duree totale: {total_time:.2f}s)")
            print(f"  Iterations: {self.state.iteration_count}")
            print(f"  Lemmes decouverts: {len(self.state.discovered_lemmas)}")
            print(f"  Tactiques essayees: {len(self.state.tactics_history)}")
            print("=" * 70)

        return self.state.final_proof or "Preuve non trouvee"
