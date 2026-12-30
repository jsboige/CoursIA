"""Chargement de modèle : le chemin le plus sobre en RAM hôte.

`low_cpu_mem_usage=True` fait initialiser le modèle sur le device *meta*, puis
copier chaque tenseur directement à sa destination. Sans lui, transformers
materialise d'abord une copie CPU complète du *state dict* : sur un siège dont
la **limite de commit** (RAM + pagefile) est juste, l'échec vient du système
de fichiers et non de la carte — `OSError: le fichier de pagination est
insuffisant (os error 1455)`, levé dans `safe_open`, avant le moindre calcul.
C'est ce qui rendait un 1,7 B **non lançable** sur une carte 8 Go de siège
dont le pagefile est court.

Le drapeau a disparu de l'API de `from_pretrained` en transformers 5.x — le
comportement est devenu le défaut — et le passer sur ces versions lève une
erreur. D'où l'enveloppement *version-aware* : le chemin de chargement est le
même partout, seule la présence du paramètre change.

Ce module reste **numpy-only** : ni torch, ni transformers (règle
d'architecture de la série — `ict/` ne porte pas le GPU). Il ne fait qu'une
inspection de signature.

Usage::

    from ict.model_loading import low_cpu_mem_kwargs

    model = AutoModelForCausalLM.from_pretrained(
        model_id, **low_cpu_mem_kwargs(AutoModelForCausalLM.from_pretrained))
"""

from __future__ import annotations

import inspect
from typing import Any

__all__ = ["low_cpu_mem_kwargs"]


def low_cpu_mem_kwargs(loader: Any) -> dict:
    """Les kwargs `low_cpu_mem_usage` selon la version de transformers installée.

    Renvoie `{"low_cpu_mem_usage": True}` quand le chargeur expose le
    paramètre (transformers 4.x, où il vaut `False` par défaut), et un
    dictionnaire vide sinon (transformers 5.x, où le comportement est le
    défaut et où le paramètre n'existe plus : le passer lèverait une erreur).

    Le chargeur estinspecté, jamais appelé : un double de test suffit.
    """
    try:
        parameters = inspect.signature(loader).parameters
    except (TypeError, ValueError):
        # Un objet non introspectable (mock, C callable) : on ne peut pas
        # savoir, on ne passe rien -- le defaut de la bibliotheque s'applique.
        return {}
    if "low_cpu_mem_usage" in parameters:
        return {"low_cpu_mem_usage": True}
    return {}
