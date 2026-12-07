"""Capacités négociées Claudish — **côté agent** (#11556).

Le proxy Claudish lit, dans le texte sortant d'un assistant, un bloc de code
fence taggé ``claudish-needs`` : c'est la **déclaration de besoin** de la
session, que le hub pèse au routage (le canal existe côté fork, dans
``packages/cli/src/fork/capability-vocabulary.ts``, ticket claudish#83).

Ce module est le **portage côté agent** de ce canal :

* :func:`build_declaration` écrit un bloc que le proxy **lève** ;
* :func:`parse_declaration` relit un texte comme le proxy le fait — c'est le
  **témoin** : le port et l'implémentation du fork doivent rendre le même
  verdict sur les mêmes vecteurs ;
* :func:`is_vocab_enabled` lit la porte d'activation
  (``CLAUDISH_CAPABILITY_VOCAB``), **off par défaut** : un agent qui déclare
  dans une machine où la porte est fermée doit le savoir, sinon il croit
  avoir négocié ;
* :func:`channel_contract` décrit le canal en français, pour les carnets.

**Ce module ne négocie rien.** La déclaration est un **avis** : le hub reste
arbitre, la politique de routage reste côté proxy, et la déclaration n'agit
**qu'à la condensation suivante** (jamais en cours de conversation).

Vecteurs de référence : les tests du fork
(``packages/cli/src/fork/capability-vocabulary.test.ts``), rejoués un à un
dans ``test_claudish_needs.py``.

Source du contrat : ``jsboige/claudish`` @ ``49423dda5``
(``packages/cli/src/fork/capability-vocabulary.ts``).

Stdlib uniquement — aucun réseau, aucune dépendance.
"""

from __future__ import annotations

import json
import math
import re
from typing import Any, Dict, Mapping, Optional

#: Balise du bloc de déclaration (le « info string » de la fence).
FENCE = "claudish-needs"

#: Valeurs admises pour ``reasoning_depth`` et ``tool_call_density``.
DEPTHS = ("low", "medium", "high")

#: Valeurs admises pour ``cost_class``.
COST_CLASSES = ("budget", "any")

#: Champs reconnus par le proxy, dans l'ordre du vocabulaire officiel.
FIELDS = (
    "vision",
    "context_tokens_min",
    "reasoning_depth",
    "tool_call_density",
    "cost_class",
)

#: La meme regex que le fork : `````claudish-needs`` suivi d'un eventuel
#: suffixe sur la meme ligne, puis le contenu jusqu'a la fence fermante.
_FENCE_RE = re.compile(r"```" + FENCE + r"[^\n]*\n(.*?)```", re.DOTALL)

#: Variable d'environnement qui ouvre le canal cote proxy.
GATE_ENV_VAR = "CLAUDISH_CAPABILITY_VOCAB"


def _reject_constant(name: str) -> Any:
    """Refuser ``Infinity`` / ``NaN`` comme le fait ``JSON.parse`` de JS."""
    raise ValueError(f"constante JSON non permise : {name}")


def build_declaration(
    *,
    vision: Optional[bool] = None,
    context_tokens_min: Optional[int] = None,
    reasoning_depth: Optional[str] = None,
    tool_call_density: Optional[str] = None,
    cost_class: Optional[str] = None,
) -> str:
    """Ecrit le bloc de declaration que le proxy lera au tour suivant.

    Les valeurs sont **validees ici** : le proxy, lui, jette silencieusement
    un champ mal type. Un agent qui emet un bloc invalide croirait avoir
    declare ; mieux vaut une exception qu'une declaration fantome.

    :raises ValueError: si une valeur est hors vocabulaire.
    """
    declaration: Dict[str, Any] = {"v": 1}
    if vision is not None:
        if not isinstance(vision, bool):
            raise ValueError(f"vision doit etre un booleen, pas {type(vision).__name__}")
        declaration["vision"] = vision
    if context_tokens_min is not None:
        if isinstance(context_tokens_min, bool) or not isinstance(context_tokens_min, int):
            raise ValueError("context_tokens_min doit etre un entier")
        if context_tokens_min < 0:
            raise ValueError("context_tokens_min doit etre positif ou nul")
        declaration["context_tokens_min"] = context_tokens_min
    if reasoning_depth is not None:
        if reasoning_depth not in DEPTHS:
            raise ValueError(f"reasoning_depth doit etre dans {DEPTHS}")
        declaration["reasoning_depth"] = reasoning_depth
    if tool_call_density is not None:
        if tool_call_density not in DEPTHS:
            raise ValueError(f"tool_call_density doit etre dans {DEPTHS}")
        declaration["tool_call_density"] = tool_call_density
    if cost_class is not None:
        if cost_class not in COST_CLASSES:
            raise ValueError(f"cost_class doit etre dans {COST_CLASSES}")
        declaration["cost_class"] = cost_class

    if len(declaration) == 1:
        raise ValueError("une declaration vide ne porte aucun besoin")
    corps = json.dumps(declaration, sort_keys=True, separators=(",", ":"))
    return f"```{FENCE}\n{corps}\n```"


def parse_declaration(text: Any) -> Optional[Dict[str, Any]]:
    """Relit un texte comme le proxy le fait, et rend la declaration levee.

    Semantique **identique** au fork (strict, jamais d'exception) :

    * c'est le **dernier** bloc complet qui gagne (une declaration re-emise
      dans un resume est l'etat le plus recent de la session) ;
    * un champ inconnu, mal type ou hors enumere est **jete**, pas fatal ;
    * ``v`` peut etre absent ; ``v`` different de 1 rejette le bloc entier ;
    * un bloc dont il ne reste **aucun** champ reconnu est du bruit : le
      retour est ``None`` (la session est simplement non declaree) ;
    * une entree non-chaine rend ``None``, jamais d'exception.

    :return: la declaration levee, ou ``None``.
    """
    if not isinstance(text, str):
        return None
    matches = _FENCE_RE.findall(text)
    if not matches:
        return None
    try:
        raw = json.loads(matches[-1], parse_constant=_reject_constant)
    except (ValueError, TypeError):
        return None
    if raw is None or not isinstance(raw, dict):
        return None
    # `v` absent : accepte. `v` present : il doit valoir 1 — un `v` null ou
    # booleen rejette le bloc entier (c'est ce que fait le fork, ou `null`
    # n'est pas `undefined`). Ne pas confondre « absent » et « null ».
    if "v" in raw:
        version = raw["v"]
        if (
            isinstance(version, bool)
            or not isinstance(version, (int, float))
            or version != 1
        ):
            return None

    declaration: Dict[str, Any] = {"v": 1}
    vision = raw.get("vision")
    if isinstance(vision, bool):
        declaration["vision"] = vision
    floor = raw.get("context_tokens_min")
    if (
        isinstance(floor, (int, float))
        and not isinstance(floor, bool)
        and math.isfinite(floor)
        and floor >= 0
    ):
        declaration["context_tokens_min"] = math.floor(floor)
    depth = raw.get("reasoning_depth")
    if isinstance(depth, str) and depth in DEPTHS:
        declaration["reasoning_depth"] = depth
    density = raw.get("tool_call_density")
    if isinstance(density, str) and density in DEPTHS:
        declaration["tool_call_density"] = density
    cost = raw.get("cost_class")
    if isinstance(cost, str) and cost in COST_CLASSES:
        declaration["cost_class"] = cost

    if len(declaration) == 1:
        return None
    return declaration


def is_vocab_enabled(env: Optional[Mapping[str, str]] = None) -> bool:
    """La porte du canal est-elle ouverte sur cette machine ?

    ``CLAUDISH_CAPABILITY_VOCAB`` vaut ``1``/``true``/``yes``/``on``
    (casse et espaces ignores). **Off par defaut** : sans elle, le proxy ne
    pose pas la question a la condensation et ne leve aucune declaration.

    :param env: environ a lire ; par defaut : :data:`os.environ`.
    """
    if env is None:
        import os

        env = os.environ
    raw = str(env.get(GATE_ENV_VAR, "") or "").strip()
    return raw.lower() in ("1", "true", "yes", "on")


def channel_contract() -> str:
    """Descripteur du canal, en francais, pour les carnets et les docs."""
    return (
        "Canal de negociation de capacites Claudish (cote agent).\n"
        "\n"
        "Un bloc de code fence taggue ``claudish-needs`` dans le message de "
        "l'assistant declare les besoins de la session ; le hub les pese au "
        "routage, a la condensation suivante.\n"
        "\n"
        "Champs reconnus :\n"
        "- ``vision`` (booleen) : la session lit ou emet des images ;\n"
        "- ``context_tokens_min`` (entier) : plancher de fenetre de contexte "
        "utile ;\n"
        "- ``reasoning_depth`` (``low``/``medium``/``high``) ;\n"
        "- ``tool_call_density`` (``low``/``medium``/``high``) ;\n"
        "- ``cost_class`` (``budget``/``any``).\n"
        "\n"
        "La declaration est un **avis** : elle ne contourne ni la politique du "
        "proxy, ni un quota, ni un mur ; le hub peut refuser. Elle agit a la "
        "**condensation suivante**, jamais en cours de conversation.\n"
        "\n"
        f"Porte d'activation cote proxy : ``{GATE_ENV_VAR}`` — **fermée par "
        "defaut**. Sans elle, la declaration n'est ni demandee ni levee."
    )
