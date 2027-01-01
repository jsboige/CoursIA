"""Messages d'erreur Lean portés par les sorties d'un carnet exécuté.

Le noyau ``lean4_jupyter`` rend une erreur Lean en ``display_data``, pas en
sortie ``error`` : Papermill ne la voit pas. Son ``text/plain`` se termine par
``Raw output:`` suivi du JSON du REPL, lu ici. Seule la sévérité ``error``
compte (et la clé ``message``, erreur du REPL lui-même). Le verdict
d'exécution n'en dépend pas : une erreur peut être voulue par le carnet.
"""

import json
from typing import Any, Dict, List

_MARKER = "\nRaw output:\n"


def lean_error_messages(notebook: Dict[str, Any]) -> List[str]:
    """Rend une ligne ``Cell <i>: <texte>`` par message d'erreur Lean."""
    found = []
    for index, cell in enumerate(notebook.get("cells", [])):
        for output in cell.get("outputs", []):
            text = "".join(output.get("data", {}).get("text/plain", ""))
            start = text.rfind(_MARKER)
            if start < 0:
                continue
            try:
                raw, _ = json.JSONDecoder(strict=False).raw_decode(
                    text[start + len(_MARKER):].lstrip())
                errors = [m.get("data", "") for m in raw.get("messages", [])
                          if m.get("severity") == "error"]
                if "message" in raw:
                    errors.append(raw["message"])
            except (ValueError, AttributeError):
                continue
            found.extend(f"Cell {index}: {' '.join(str(e).split())[:100]}"
                         for e in errors)
    return found


def lean_errors_suffix(lines: List[str]) -> str:
    """Suffixe du message d'exécution : le nombre et les trois premiers."""
    if not lines:
        return ""
    noun = "message d'erreur" if len(lines) == 1 else "messages d'erreur"
    return f" ; {len(lines)} {noun} Lean : {' | '.join(lines[:3])}"
