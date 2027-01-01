#!/usr/bin/env python3
"""Point d'entrée compatible ; implémentation dans scripts/docs/."""
from pathlib import Path
import sys

_impl = Path(__file__).resolve().parent / "docs" / "check_docs_links.py"
# Le dossier de l'implémentation d'abord : l'import de son module frère
# (docs_links_analyse) se fait en mode script, sans point d'ancrage de paquet.
sys.path.insert(0, str(_impl.parent))
sys.path.insert(0, str(_impl.parent.parent))
__file__ = str(_impl)
exec(compile(_impl.read_bytes(), __file__, "exec"))
