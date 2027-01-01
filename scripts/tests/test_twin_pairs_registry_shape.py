"""Forme du registre des jumeaux : un carnet « from scratch » C# ne s'y reinscrit pas sans revue.

Le registre `scripts/notebook_tools/twin_pairs.d/` decrit des paires : deux
carnets qui enseignent le meme contenu dans deux langages, adosses aux
bibliotheques qualifiees (#34769, ICT-35g). Un carnet C# reecrit sans
bibliotheque est une **accretion**, pas le second cote d'une paire : ICT-35g
y avait ete inscrit avant d'en etre retire, et rien n'empechait de le
reinscrire. Un jumeau C# legitime peut pourtant porter le nom
`*-From-Scratch-CSharp.ipynb` (KNOTS-01, paires from-scratch des deux cotes) :
le nom seul ne tranche pas.

Garde donc : l'ensemble des entrees dont le cote C# porte ce nom est
**epingle** ci-dessous. Toute nouvelle inscription — ou tout retrait — y
fait echouer le test, jusqu'a ce qu'une revue humaine l'y ajoute avec sa
justification dans la fiche (ou la retire). La liste n'est pas un permis :
elle est la trace des cas deja arbitres.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
REGISTRY_DIR = REPO_ROOT / "scripts" / "notebook_tools" / "twin_pairs.d"
sys.path.insert(0, str(REPO_ROOT / "scripts" / "notebook_tools" / "jumeaux"))

from twin_pairs_layout import discover_fiches  # noqa: E402

#: Entrees dont le cote C# est un carnet `*-From-Scratch-CSharp.ipynb`,
#: arbitrees une a une (nom de fichier de la fiche).
FROM_SCRATCH_CSHARP_ALLOWLIST = frozenset(
    {
        "knots-01-conway-proofs-lean-c.yaml",
        "ml-datascience-2-11b-proximal.yaml",
        "ml-datascience-2-11d-admm.yaml",
        "ml-datascience-2-4b-adaboost-from-scratch.yaml",
        "ml-datascience-2-7b-smo.yaml",
        "rag-04-tokenisation-from-scratch.yaml",
    }
)

# Cotes au premier niveau d'une entree (deux espaces) ; les blocs imbriques
# sont indentes a six espaces et hors de portee.
_SIDE_RE = re.compile(r"^  (python|rust|csharp):\s*(\S+)\s*$", re.MULTILINE)


def load_registry_entries(registry_dir: Path = REGISTRY_DIR) -> list[tuple[str, dict[str, str]]]:
    """Chaque fiche du registre : (nom de fichier, cotes python/rust/csharp)."""
    entries = []
    for path in discover_fiches(registry_dir):
        sides: dict[str, str] = {}
        for name, value in _SIDE_RE.findall(path.read_text(encoding="utf-8")):
            sides.setdefault(name, value)
        entries.append((path.name, sides))
    return entries


def from_scratch_csharp_entries(
    entries: list[tuple[str, dict[str, str]]],
) -> set[str]:
    """Noms des fiches dont le cote C# est un carnet `*-From-Scratch-CSharp.ipynb`."""
    return {
        name
        for name, sides in entries
        if sides.get("csharp", "").endswith("-From-Scratch-CSharp.ipynb")
    }


def test_registry_from_scratch_csharp_set_is_the_pinned_allowlist():
    """Sur le registre reel : l'ensemble from-scratch C# est exactement celui epingle."""
    entries = load_registry_entries()
    assert entries, "registre des jumeaux introuvable ou vide"
    assert from_scratch_csharp_entries(entries) == FROM_SCRATCH_CSHARP_ALLOWLIST


def test_detector_flags_a_new_from_scratch_csharp_registration():
    """Controle negatif : une inscription neuve hors liste est signalee."""
    entries = [
        (
            "ict-35d-humortypologybreakdown-sae.yaml",
            {
                "python": "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-35d-HumorTypologyBreakdown-SAE-Python.ipynb",
                "csharp": "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-35g-HumorTypologyBreakdown-SAE-From-Scratch-CSharp.ipynb",
            },
        )
    ]
    assert from_scratch_csharp_entries(entries) - FROM_SCRATCH_CSHARP_ALLOWLIST == {
        "ict-35d-humortypologybreakdown-sae.yaml"
    }


def test_detector_ignores_a_plain_csharp_twin():
    """Un jumeau C# ordinaire n'entre pas dans l'ensemble from-scratch."""
    entries = [
        (
            "ict-35b-humorcausalpairs-sae-c.yaml",
            {
                "python": "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-35b-HumorCausalPairs-SAE-Python.ipynb",
                "csharp": "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-35b-HumorCausalPairs-SAE-CSharp.ipynb",
            },
        )
    ]
    assert from_scratch_csharp_entries(entries) == set()
