#!/usr/bin/env python3
"""Point d'entrée compatible ; implémentation dans scripts/docs/."""
from pathlib import Path
import sys

_impl = Path(__file__).resolve().parent / "docs" / "check_docs_transients_lane.py"
sys.path.insert(0, str(_impl.parent))
sys.path.insert(0, str(_impl.parent.parent))
__file__ = str(_impl)
exec(compile(_impl.read_bytes(), __file__, "exec"))
