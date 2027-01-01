#!/usr/bin/env python3
"""Point d'entree compatible ; implementation dans scripts/ci/."""
from pathlib import Path
import sys

_impl = Path(__file__).resolve().parent / "ci" / "check_universal_claims_output.py"
sys.path.insert(0, str(_impl.parent))
__file__ = str(_impl)
exec(compile(_impl.read_bytes(), __file__, "exec"))
