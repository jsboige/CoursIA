#!/usr/bin/env python
# -*- coding: utf-8 -*-


# Copy of `argumentation_analysis/plugins/exploration_plugin.py` from
# the 2025-Epita-Intelligence-Symbolique project
# (https://github.com/jsboigeEpita/2025-Epita-Intelligence-Symbolique),
# Copyright (c) 2025 jsboigeEpita, MIT License.
# Source commit: 9a7cb6b2d (2026-12-22, #16457 lot 5; supersedes ecfd9b9c (2026-09-29)).
# Upstream git blob: 9bda341983a3285e27f3a2a0bfe7b5e9c0380d38.
# Import rationale: the literal `argumentation_analysis.*` imports resolve
# through `_epita_vendor_shim.py` -- see NOTICE-EPITA in this directory.
#
# NOT-VERBATIM, one declared adaptation (#33678): one docstring line of
# `confirm_fallacy` names an EPITA script by a path this repository does not
# have; the copy names the file and the repository that carries it. No code
# line changes. Everything else is the upstream source (LF line ends).
"""ExplorationPlugin — constrained kernel functions for taxonomy navigation.

This plugin provides the ONLY tools available to the 'slave' LLM during
hierarchical fallacy detection. The LLM must navigate the taxonomy tree
by calling these functions — it cannot respond freely.

Recovered from commit d2fdd930 and enhanced with structured output.
"""

import json
import logging
from typing import Annotated, Optional, Tuple

from semantic_kernel.functions.kernel_function_decorator import kernel_function

from argumentation_analysis.agents.utils.taxonomy_navigator import TaxonomyNavigator
from argumentation_analysis.core.fallacy_attribution import MOVE_AUTHORS  # #3390
from argumentation_analysis.core.fallacy_attribution import (  # #3391
    move_author_definitions_fr,  # #3747
    normalize_register_test as _register_test_of,
    normalize_document_statement as _document_statement_of,  # #3416
)
from argumentation_analysis.plugins.identification_models import (  # #3776
    read_confidence,
)

logger = logging.getLogger(__name__)

#: La note de la descente pour l'argument absent — l'une des deux formes que
#: ``confidence_note_reason`` lit (#3054).
_ABSENT_NOTE = "confidence absente (argument omis par le modèle)"


def _confidence_score(raw: object) -> Tuple[Optional[float], str]:
    """Le contrat unique de ``confirm_fallacy`` : un nombre dans ``[0, 1]``
    (ce que le prompt feuille demande) ou un nom de niveau.

    Rend ``(score, note)``. La note est vide quand l'entrée a été lue
    fidèlement ; sinon elle nomme la raison — l'entrée rejetée, ou l'argument
    absent. Jamais d'exception — un appel de confirmation valide ne doit pas
    se perdre sur la forme de sa confiance (#2746).

    #3029 (R1089) : une confiance illisible ou absente est **None**, pas un
    nombre dégradé. Le 0.7 « nommé » d'avant n'avait AUCUN lecteur — la note
    était produite et jamais consommée (mesure : ``git grep confidence_note``
    ne rend que le producteur), donc le 0.7 atteignait les comparateurs comme
    un nombre ordinaire et y battait un 0.6 mesuré. La note voyage maintenant
    avec la détection ; voir ``IdentifiedFallacy.confidence_note``.
    """
    value, reason = read_confidence(raw, omitted="")
    if reason == "omise":
        return None, _ABSENT_NOTE
    if reason:
        return None, f"unreadable confidence {raw!r}, not measured"
    return value, ""


class ExplorationPlugin:
    """Plugin for constrained taxonomy navigation during fallacy detection.

    Provides 3 kernel functions:
    - explore_branch: Navigate to a taxonomy node and see its children
    - confirm_fallacy: Confirm a specific node as the identified fallacy
    - conclude_no_fallacy: Abandon exploration — no fallacy found in this branch
    """

    def __init__(self, taxonomy_navigator: TaxonomyNavigator, language: str = "fr"):
        self.taxonomy_navigator = taxonomy_navigator
        self.language = language
        self._alt_lang = "en" if language == "fr" else "fr"

    @kernel_function(
        name="explore_branch",
        description=(
            "Navigate to a taxonomy node to see its details and children. "
            "Use this to explore deeper into a branch that might contain "
            "the relevant fallacy. Returns the node info and its children."
        ),
    )
    def explore_branch(
        self,
        node_pk: Annotated[str, "The PK (ID) of the taxonomy node to explore"],
    ) -> Annotated[str, "JSON with node details and children"]:
        """Navigate to a taxonomy node and return its details + children."""
        node = self.taxonomy_navigator.get_node(node_pk)
        if not node:
            return json.dumps({"error": f"Node {node_pk} not found"})

        children = self.taxonomy_navigator.get_children(node_pk)
        lang = self.language
        branch_info = {
            "node": {
                "pk": node.get("PK", ""),
                "path": node.get("path", ""),
                "name": (
                    node.get(f"text_{lang}", "")
                    or node.get("nom_vulgarisé", "")
                    or node.get(f"text_{self._alt_lang}", "")
                ),
                "description": node.get(f"desc_{lang}", "")
                or node.get(f"desc_{self._alt_lang}", ""),
                "example": node.get(f"example_{lang}", "")
                or node.get(f"example_{self._alt_lang}", ""),
                "depth": node.get("depth", ""),
                "is_leaf": len(children) == 0,
            },
            "children": [
                {
                    "pk": c.get("PK", ""),
                    "name": (
                        c.get(f"text_{lang}", "")
                        or c.get("nom_vulgarisé", "")
                        or c.get(f"text_{self._alt_lang}", "")
                    ),
                    "description": c.get(f"desc_{lang}", "")
                    or c.get(f"desc_{self._alt_lang}", ""),
                    "example": (
                        c.get(f"example_{lang}", "")
                        or c.get(f"example_{self._alt_lang}", "")
                    )[:200],
                }
                for c in children
            ],
            "children_count": len(children),
        }
        return json.dumps(branch_info, ensure_ascii=False)

    @kernel_function(
        name="confirm_fallacy",
        description=(
            "Record your verdict on a specific taxonomy node. Pass "
            "matches=true when the analyzed text genuinely exhibits THIS "
            "node's fallacy. Pass matches=false when you are stopping here "
            "only because no child of this node fits better: the branch is "
            "then recorded as UNconfirmed with your justification as its "
            "reason, exactly as conclude_no_fallacy would. The verdict is a "
            "field, so it is never inferred from the wording of your "
            "justification."
        ),
    )
    def confirm_fallacy(
        self,
        node_pk: Annotated[str, "The PK of the fallacy node you are judging"],
        confidence: Annotated[
            str,
            "Confidence: a number between 0.0 and 1.0 (as the leaf prompt "
            "specifies), or a level 'high'/'medium'/'low'. Omitted or "
            "unreadable ⇒ not measured (None), never a default number (#3029)",
        ] = "",
        matches: Annotated[
            bool,
            "true ONLY if the text genuinely exhibits this node's fallacy. "
            "false if you stop here for lack of a better-fitting child — the "
            "branch is then abandoned, not confirmed",
        ] = True,
        justification: Annotated[str, "Why this verdict holds for the text"] = "",
        # #3747 — the table's clause (#3429), never a hand copy: the copy here
        # still described the ascription-to-attack as reported speech.
        move_author: Annotated[
            str,
            "#3180 — whose move it is. "
            + move_author_definitions_fr()
            + " Empty or unknown ⇒ not stated",
        ] = "",
        move_author_label: Annotated[
            str,
            "The reported party's label, as the text names it, when "
            "move_author is 'reported'",
        ] = "",
        register_test: Annotated[
            str,
            "#3391 — for an appeal to emotion, loyalty, the flag, pride, "
            "pity or fear: the proportionality test you applied. "
            "'proportionate' when the emotion and the call it drives stay "
            "proportionate to what the text itself states — its facts and "
            "its stakes; 'disproportionate' when they drive past them. The "
            "taxonomy node's own conditions ARE the test. Empty when the "
            "node is not in that register family",
        ] = "",
        document_statement: Annotated[
            str,
            "#3416 — for circular reasoning and hasty generalisation: the "
            "document's OWN words, verbatim, that refute this attribution — "
            "the concession it makes about the claim, read from what the "
            "document itself says around it. Empty when the document says "
            "nothing about the claim (no evidence either way)",
        ] = "",
    ) -> Annotated[str, "Verdict result"]:
        """Record the verdict on a node, with the justification that supports it.

        #2972 — le verdict est un CHAMP (``matches``), pas la prose. La
        descente payante du 06/10 a stocké 5 sophismes « confirmés » à
        ``confidence 0.90`` dont la justification disait le contraire (« ne
        correspond pas », « pas réellement instancié ») : le modèle écrivait
        « non » en prose tout en appelant ``confirm``, parce que le prompt
        feuille lui demandait de confirmer faute de mieux. Aucun garde ne
        comparait les deux, et une regex sur la prose n'est pas un détecteur
        acceptable (mesuré : 4 des 5, plus 1 faux positif).

        ``matches=False`` rend ``confirmed: False`` — la descente lit alors
        ce champ et abandonne la branche comme si ``conclude_no_fallacy``
        avait été appelé. Le verdict est TOUJOURS renvoyé dans le résultat,
        pour qu'aucun lecteur n'ait à interpréter la prose.

        Défaut ``True`` : les appels ``confirm_fallacy`` déjà enregistrés ne
        portent pas tous les champs de ce verbe, et un champ requis ferait
        échouer leur rejeu (argument manquant) — la bande rougirait pour une
        raison étrangère au fix. Ce que ces appels portent ne se recopie pas
        ici : un compte dans une docstring dérive comme un numéro de ligne
        (#3778). L'absence de verdict vaut donc la sémantique d'avant
        #2972, et c'est le prompt qui rend la réponse obligatoire.

        #3029 (R1089) : le défaut de ``confidence`` est l'ABSENCE (``""``) —
        un appel sans confiance est non mesuré (``None`` + note), jamais un
        0.7 « medium » fabriqué. Ce que les cassettes commitées portent
        comme lectures de confiance, et combien, se mesure avec
        ``census_confidence_readings_3776.py``, dans le dépôt EPITA (#3776,
        #3790) : cet instrument relève les appels ``confirm_fallacy``
        enregistrés sans rien recopier d'un texte de réponse.
        """
        node = self.taxonomy_navigator.get_node(node_pk)
        if not node:
            return json.dumps({"error": f"Node {node_pk} not found"})

        confidence_score, confidence_note = _confidence_score(confidence)
        # #3391 — the register test is a FIELD too: only the closed
        # vocabulary travels, and it rides BOTH verdicts (a proportionate
        # appeal is the family's own negative answer, and its test must
        # still be readable on the refusal).
        _register_test = _register_test_of(register_test)
        # #3416 — the citation rides the REFUSAL only: a refuted attribution
        # names the document's own words, a confirmed one has nothing to
        # cite (carrying it there would contradict the verdict).
        _document_statement = _document_statement_of(document_statement)

        if not matches:
            refusal = {
                "confirmed": False,
                "matches": False,
                "reason": justification,
                "pk": node.get("PK", ""),
                "path": node.get("path", ""),
                "confidence": confidence_score,
                "justification": justification,
            }
            if confidence_note:
                refusal["confidence_note"] = confidence_note
            if _register_test:
                refusal["register_test"] = _register_test
            if _document_statement:
                refusal["document_statement"] = _document_statement
            return json.dumps(refusal, ensure_ascii=False)

        lang = self.language
        result = {
            "confirmed": True,
            "matches": True,
            "pk": node.get("PK", ""),
            "path": node.get("path", ""),
            "name": (
                node.get(f"text_{lang}", "")
                or node.get("nom_vulgarisé", "")
                or node.get(f"text_{self._alt_lang}", "")
            ),
            "name_fr": node.get("text_fr", ""),
            "confidence": confidence_score,
            "justification": justification,
        }
        # #3180 — the author pair is echoed as a field, validated like every
        # reader of it: only the two known values travel, silence stays
        # silence (the descent stores what the verdict says, and no transport
        # has to carry it beside the tool call).
        _author = str(move_author or "").strip()
        if _author in MOVE_AUTHORS:
            result["move_author"] = _author
            _label = str(move_author_label or "").strip()
            if _label:
                result["move_author_label"] = _label
        if confidence_note:
            result["confidence_note"] = confidence_note
        if _register_test:
            result["register_test"] = _register_test
        return json.dumps(result, ensure_ascii=False)

    @kernel_function(
        name="conclude_no_fallacy",
        description=(
            "Conclude that no relevant fallacy was found in the current branch. "
            "Call this when you have explored the branch sufficiently and determined "
            "that none of the nodes match the analyzed text."
        ),
    )
    def conclude_no_fallacy(
        self,
        reason: Annotated[str, "Why no fallacy was found in this branch"],
    ) -> Annotated[str, "Conclusion recorded"]:
        """Conclude that no fallacy was found in this branch."""
        return json.dumps({"confirmed": False, "reason": reason}, ensure_ascii=False)
