"""Les operations reelles du carnet 07, chargees depuis le carnet lui-meme.

Le carnet [`Compression-07-Triage-LLM-Operations-Reelles-Python.ipynb`](Compression-07-Triage-LLM-Operations-Reelles-Python.ipynb)
pose le passage a l'echelle du pli 05b : les operations deviennent **reelles**
et inversables -- quatre codecs de la bibliotheque standard, quatre decoupages
de fichiers (lignes, blocs, colonnes de CSV, cles de JSON) -- et le tri est
confie a un modele local en *function calling*.

Ce module rend ce plural operationnel sans le recopier : il lit le carnet
frere, en extrait les definitions (voir [`extraction_carnet.py`](extraction_carnet.py)),
et les expose par leur nom. Le carnet 07 reste la seule source de verite.

Ce que le pont expose :

- les codecs : `CODECS`, `DECODEURS` (zlib, bz2, lzma, store) ;
- les decoupages : `STRATEGIES`, `MAX_ENFANTS`, `decouper`, `reconstruire_enfants` ;
- les segments : `Segment`, `entropie`, `apercu`, `vue` ;
- la recette et sa certification : `CLE_RECETTE`, `recette_compacte`, `certifier`,
  `archiver`, `rejouer` ;
- le banc : `corpus_test` ;
- le contrat d'endpoint : `charger_env` (qui **leve** quand le `.env` GenAI est
  absent -- c'est le mecanisme de saut propre du carnet 07, pas un defaut).

Ce que le pont ne fait pas : il n'execute aucune mesure du carnet 07, et il
ne touche ni au carnet ni a ses sorties. La cellule de configuration du carnet
07 -- celle qui lit l'endpoint et interroge la pile vLLM -- n'est **pas** une
definition : elle est donc ecartee, et avec elle tout appel reseau.
"""

from __future__ import annotations

import hashlib
import importlib.util
import sys
from pathlib import Path
from typing import Any, Callable

NOTEBOOK = Path(__file__).with_name("Compression-07-Triage-LLM-Operations-Reelles-Python.ipynb")

# Le carnet 07 n'importe que la bibliotheque standard : aucune exclusion
# supplementaire n'est necessaire. La constante existe pour que le contrat du
# pont soit le meme que celui de `neuro_symbolic_bridge`.
IMPORTS_EXCLUS: tuple[str, ...] = ()

# Les definitions chargees, nommees une par une : une liste fermee, pour que
# l'absence d'une definition soit une erreur explicite et non un silence.
NOMS = {
    "Segment",
    "entropie",
    "apercu",
    "vue",
    "CODECS",
    "DECODEURS",
    "STRATEGIES",
    "MAX_ENFANTS",
    "decouper",
    "reconstruire_enfants",
    "CLE_RECETTE",
    "recette_compacte",
    "certifier",
    "archiver",
    "rejouer",
    "corpus_test",
    "charger_env",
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

Segment = _DEFINITIONS["Segment"]
entropie: Callable[..., float] = _DEFINITIONS["entropie"]
apercu: Callable[..., str] = _DEFINITIONS["apercu"]
vue: Callable[..., dict] = _DEFINITIONS["vue"]
CODECS: dict[str, Callable[[bytes], bytes]] = _DEFINITIONS["CODECS"]
DECODEURS: dict[str, Callable[[bytes], bytes]] = _DEFINITIONS["DECODEURS"]
STRATEGIES: tuple[str, ...] = _DEFINITIONS["STRATEGIES"]
MAX_ENFANTS: int = _DEFINITIONS["MAX_ENFANTS"]
decouper: Callable[..., list] = _DEFINITIONS["decouper"]
reconstruire_enfants: Callable[..., bytes] = _DEFINITIONS["reconstruire_enfants"]
CLE_RECETTE: bytes = _DEFINITIONS["CLE_RECETTE"]
recette_compacte: Callable[..., bytes] = _DEFINITIONS["recette_compacte"]
certifier: Callable[..., dict] = _DEFINITIONS["certifier"]
archiver: Callable[..., dict] = _DEFINITIONS["archiver"]
rejouer: Callable[..., dict] = _DEFINITIONS["rejouer"]
corpus_test: Callable[[], dict[str, bytes]] = _DEFINITIONS["corpus_test"]
charger_env: Callable[[], dict[str, str]] = _DEFINITIONS["charger_env"]


def empreinte_source() -> str:
    """L'empreinte SHA-256 du carnet 07 d'ou viennent ces definitions."""
    return hashlib.sha256(NOTEBOOK.read_bytes()).hexdigest()


__all__ = [
    "CLE_RECETTE",
    "CODECS",
    "DECODEURS",
    "IMPORTS_EXCLUS",
    "MAX_ENFANTS",
    "NOMS",
    "NOTEBOOK",
    "STRATEGIES",
    "Segment",
    "apercu",
    "archiver",
    "certifier",
    "charger_env",
    "corpus_test",
    "decouper",
    "empreinte_source",
    "entropie",
    "recette_compacte",
    "rejouer",
    "reconstruire_enfants",
    "vue",
]
