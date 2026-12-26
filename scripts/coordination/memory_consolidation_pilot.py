#!/usr/bin/env python3
"""Point d'entrée compatible ; implémentation dans scripts/coordination/memory_consolidation/.

Le pré-enregistrement scellé de PT-16 et l'artefact de la passe de référence
citent ce chemin, et ni l'un ni l'autre ne se réécrit : il reste exécutable
(#30186, tranche T3).
"""
from pathlib import Path
import sys

_impl = Path(__file__).resolve().parent / "memory_consolidation" / "memory_consolidation_pilot.py"
sys.path.insert(0, str(_impl.parent))
__file__ = str(_impl)
exec(compile(_impl.read_bytes(), __file__, "exec"))
