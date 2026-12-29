"""Contrôle causal à trois bits : trace identique, interventions distinctes.

Prédictions fixées avant mesure : les deux mécanismes produisent chacun les
quatre triplets de parité paire une fois ; inverser B change D uniquement dans
le monde 2, et inverser D change B uniquement dans le monde 1. Les quatre
entrées équiprobables sont énumérées plutôt qu'échantillonnées.
Ce contrôle est construit pour réussir et ne démontre rien sur des agents.
"""

from itertools import product
from typing import Literal

World = Literal[1, 2]
Intervention = Literal["B", "D"]


def monde(world: World, a: int, exogene: int,
          intervention: Intervention | None = None) -> tuple[int, int, int]:
    """Retourne (A, B, D), après inversion du bit dans son mécanisme."""
    if world not in (1, 2) or a not in (0, 1) or exogene not in (0, 1):
        raise ValueError("Monde ou entrée binaire invalide")
    if intervention not in (None, "B", "D"):
        raise ValueError("Intervention invalide")
    if world == 1:
        d = exogene ^ (intervention == "D")
        b = a ^ d ^ (intervention == "B")
    else:
        b = exogene ^ (intervention == "B")
        d = a ^ b ^ (intervention == "D")
    return a, int(b), int(d)


def releve() -> dict:
    """Énumère les traces et les changements avec les mêmes entrées appariées."""
    inputs = list(product((0, 1), repeat=2))
    result = {}
    for world in (1, 2):
        baseline = [monde(world, *pair) for pair in inputs]
        flips = {}
        for bit, observed in (("B", 2), ("D", 1)):
            treated = [monde(world, *pair, intervention=bit) for pair in inputs]
            flips[bit] = sum(x[observed] != y[observed]
                             for x, y in zip(baseline, treated))
        result[world] = {"traces": sorted(baseline), "changements": flips}
    return result


if __name__ == "__main__":
    import json

    print(json.dumps(releve(), ensure_ascii=False, indent=2))
