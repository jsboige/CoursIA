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
from typing import Any, Dict, List

from .agents import SK_AVAILABLE, SimpleAgent, create_agents
from .state import ProofPhase, ProofState


# Balisage d'appel d'outil que certains modeles serialisent dans le CONTENU du
# message en plus de l'appel structure (observe avec GLM via la facade
# Claudish) : le texte porte alors un bloc `<|DSML| calls> ... </|DSML| calls>`
# avec les parametres de la delegation. Ce bloc n'est pas du texte d'agent :
# l'appel a deja ete execute par le canal structure, le laisser dans la reponse
# afficherait des jetons de controle au lecteur du carnet et fausserait
# l'extraction de preuve faite sur le texte.
_DSML_OPEN = re.compile(r"<\s*(?!/)\s*[\|｜]{0,2}\s*DSML\b[^>]*>")
_DSML_ANY = re.compile(r"<\s*/?\s*[\|｜]{0,2}\s*DSML\b[^>]*>")

# Marqueur affiche quand une reponse ne contenait QUE ce balisage : l'agent a
# bien agi (par appel d'outil), il n'a simplement ecrit aucun texte.
_TOOL_CALL_ONLY = "[appel d'outil, sans texte]"


def _is_closing_tag(tag: str) -> bool:
    """Vrai pour une balise de fermeture (``</...``), faux pour une ouverture."""
    return tag.lstrip("<").lstrip().startswith("/")


def _strip_markup_line(line: str, depth: int) -> tuple[str, int, bool]:
    """Retire d'une ligne les balises et le contenu qu'elles encadrent.

    ``depth`` est le nombre de balises ouvertes non refermees a l'entree de la
    ligne. Le texte libre n'est garde que hors des blocs ; la profondeur est
    rendue pour la ligne suivante, avec un drapeau disant si la ligne portait
    au moins une balise.
    """
    kept = []
    pos = 0
    had_tag = False
    for tag in _DSML_ANY.finditer(line):
        if depth == 0:
            segment = line[pos:tag.start()]
            # apres un retrait, l'espace qui suivait la balise n'indente plus rien
            kept.append(segment.lstrip() if had_tag else segment)
        had_tag = True
        depth = max(0, depth - 1) if _is_closing_tag(tag.group(0)) else depth + 1
        pos = tag.end()
    if depth == 0:
        tail = line[pos:]
        kept.append(tail.lstrip() if had_tag else tail)
    return "".join(kept).rstrip(), depth, had_tag


def clean_response(text: str) -> str:
    """Nettoie une reponse LLM destinee a l'affichage et a l'historique.

    Le bloc d'appel d'outil est retire ; la prose qui le precede ou le suit
    est conservee. Le bloc est un balisage imbrique (``calls`` contient des
    ``invoke``, qui contiennent des ``parameter``) et le modele observe ne le
    referme pas toujours : on suit donc la profondeur des balises plutot que
    de chercher une fermeture, et son contenu -- qui peut s'etaler sur
    plusieurs lignes, lignes vides comprises -- est retire avec elles. Un bloc
    laisse ouvert en fin de reponse emporte tout ce qui suit, car ce qui suit
    est encore du contenu de parametre, pas de la prose.

    Une ligne ne devient vide que si elle portait des balises ou si elle
    tombait dans un bloc : elle disparait alors au lieu de laisser un blanc.
    Une ligne vide d'origine separe deux paragraphes et reste.
    """
    had_markup = _DSML_OPEN.search(text) is not None
    depth = 0
    out = []
    for line in text.split("\n"):
        depth_in = depth
        kept, depth, had_tag = _strip_markup_line(line, depth)
        if not kept.strip() and (had_tag or depth_in > 0):
            continue
        out.append(kept)
    cleaned = re.sub(r"\n{3,}", "\n\n", "\n".join(out)).strip()
    if not cleaned and had_markup:
        return _TOOL_CALL_ONLY
    return cleaned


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
            except RuntimeError:
                return asyncio.run(self._run_sk(initial_message, verbose))
            return loop.run_until_complete(self._run_sk(initial_message, verbose))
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
        attempted_turns = 0

        current_message = initial_message
        agent_order = ["SearchAgent", "TacticAgent", "VerifierAgent", "CriticAgent", "CoordinatorAgent"]

        for i in range(self.state.max_iterations):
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
            attempted_turns += 1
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

                # La facade peut transmettre cette erreur sous forme de texte,
                # plutot que lever une exception. Ne pas l'ajouter au dialogue.
                if response_text.strip().startswith(
                    "[Error: The model returned an empty response"
                ):
                    raise RuntimeError(response_text.strip())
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

        # Une session dont tous les appels ont echoue ne doit pas se lire
        # comme une conversation achevee, meme si aucun diagnostic n'a ete affiche.
        if attempted_turns and failed_turns == attempted_turns:
            raise RuntimeError(
                f"aucun tour n'a repondu : les {failed_turns} appels de l'agent ont echoue"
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
