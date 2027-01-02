"""Le DSL neuro-symbolique du carnet 05b, charge depuis le carnet lui-meme.

Le carnet [`Compression-05b-NeuroSymbolic-Recipe-Python.ipynb`](Compression-05b-NeuroSymbolic-Recipe-Python.ipynb)
pose le pli jouet de la compression agentique : un **decouvreur** propose une
recette -- un programme d'une machine a pile de douze opcodes -- et un
**verificateur** local tranche par round-trip et empreinte SHA-256.

Ce module rend ce pli reutilisable sans le recopier : il lit le carnet
frere, en extrait les definitions (voir [`extraction_carnet.py`](extraction_carnet.py)),
et les expose par leur nom. Le carnet 05b reste la seule source de verite ;
si une de ces definitions disparait du carnet, le chargement leve au lieu de
servir un substitut.

Ce que le pont expose :

- l'interpreteur : `deplier`, `decode`, `RecetteRefusee` ;
- le verificateur : `verifier`, `executer_recette`, `recette_literal` ;
- la comptabilisation : `taille_bits`, `serialiser`, `CODES` ;
- le découvreur : `proposer_lineaire`, `proposer_constante`, `decouvrir` ;
- les bornes du modele : `FUEL_DEFAUT`, `SORTIE_MAX_DEFAUT`, `INSTR_MAX` ;
- le generateur de reference : `suite_lineaire`, `N`.

Ce que le pont ne fait pas : il n'execute aucune mesure du carnet 05b, il
ne touche ni au carnet ni a ses sorties, et il n'importe pas `ict` (voir
`IMPORTS_EXCLUS`).
"""

from __future__ import annotations

import hashlib
import importlib.util
import sys
from pathlib import Path
from typing import Any, Callable

NOTEBOOK = Path(__file__).with_name("Compression-05b-NeuroSymbolic-Recipe-Python.ipynb")

# Le carnet 05b importe `ict.mdl` (`kt_codelength`) dans une cellule ou il a
# commence par cabler `sys.path` vers le dossier de la serie ICT. Ce cablage
# n'est pas une definition : le chargeur ne l'execute pas. Aucune des
# definitions exposees ci-dessous ne sert de `kt_codelength` -- l'import est
# donc ecarte lui aussi, et le pont s'importe partout, y compris la ou le
# paquet `ict` n'est pas installable (la jambe CI qui joue ces tests).
IMPORTS_EXCLUS = ("ict",)

# Les definitions chargees, nommees une par une : une liste fermee, pour que
# l'absence d'une definition soit une erreur explicite et non un silence.
NOMS = {
    "N",
    "FUEL_DEFAUT",
    "SORTIE_MAX_DEFAUT",
    "INSTR_MAX",
    "RecetteRefusee",
    "deplier",
    "decode",
    "CODES",
    "serialiser",
    "executer_recette",
    "verifier",
    "recette_literal",
    "taille_bits",
    "suite_lineaire",
    "proposer_lineaire",
    "proposer_constante",
    "decouvrir",
}


def _charger_extraction() -> Any:
    """Charge le module d'extraction par son chemin, sans dependre du sys.path."""
    spec = importlib.util.spec_from_file_location(
        "extraction_carnet", Path(__file__).with_name("extraction_carnet.py")
    )
    if spec is None or spec.loader is None:
        raise ImportError("extraction_carnet.py introuvable a cote du pont")
    module = importlib.util.module_from_spec(spec)
    sys.modules.setdefault("extraction_carnet", module)
    spec.loader.exec_module(module)
    return module


_extraction = _charger_extraction()
_DEFINITIONS = _extraction.charger_namespace(NOTEBOOK, NOMS, IMPORTS_EXCLUS)

N: int = _DEFINITIONS["N"]
FUEL_DEFAUT: int = _DEFINITIONS["FUEL_DEFAUT"]
SORTIE_MAX_DEFAUT: int = _DEFINITIONS["SORTIE_MAX_DEFAUT"]
INSTR_MAX: int = _DEFINITIONS["INSTR_MAX"]
RecetteRefusee = _DEFINITIONS["RecetteRefusee"]
deplier: Callable[..., Any] = _DEFINITIONS["deplier"]
decode: Callable[..., bytes] = _DEFINITIONS["decode"]
CODES: dict[str, int] = _DEFINITIONS["CODES"]
serialiser: Callable[..., bytes] = _DEFINITIONS["serialiser"]
executer_recette: Callable[..., bytes] = _DEFINITIONS["executer_recette"]
verifier: Callable[..., tuple[bool, str]] = _DEFINITIONS["verifier"]
recette_literal: Callable[..., dict] = _DEFINITIONS["recette_literal"]
taille_bits: Callable[..., int] = _DEFINITIONS["taille_bits"]
suite_lineaire: Callable[..., bytes] = _DEFINITIONS["suite_lineaire"]
proposer_lineaire: Callable[..., Any] = _DEFINITIONS["proposer_lineaire"]
proposer_constante: Callable[..., Any] = _DEFINITIONS["proposer_constante"]
decouvrir: Callable[..., tuple[dict, dict]] = _DEFINITIONS["decouvrir"]


def empreinte_source() -> str:
    """L'empreinte SHA-256 du carnet 05b d'ou viennent ces definitions.

    Elle identifie la version precise du carnet importee : deux executions
    qui affichent la meme empreinte ont charge la meme source.
    """
    return hashlib.sha256(NOTEBOOK.read_bytes()).hexdigest()


__all__ = [
    "CODES",
    "FUEL_DEFAUT",
    "IMPORTS_EXCLUS",
    "INSTR_MAX",
    "N",
    "NOTEBOOK",
    "NOMS",
    "RecetteRefusee",
    "SORTIE_MAX_DEFAUT",
    "decode",
    "decouvrir",
    "deplier",
    "empreinte_source",
    "executer_recette",
    "proposer_constante",
    "proposer_lineaire",
    "recette_literal",
    "serialiser",
    "suite_lineaire",
    "taille_bits",
    "verifier",
]
