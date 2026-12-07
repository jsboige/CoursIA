"""Remet les repertoires de bibliotheques du Python courant sur `sys.path`.

Mesure (2026-12-03, pytest lance a la racine du depot) : quand la meme
invocation collecte d'abord `MyIA.AI.Notebooks/QuantConnect/scripts/tests`,
l'entree `site-packages` du Python courant disparait de `sys.path` pendant la
collecte de `test_algorithms.py` (les entrees `win32` et `Pythonwin` restent ;
le meme module importe directement dans l'interpreteur ne le fait pas -- cause
exacte non etablie). Tout ce qui est importe ensuite dans ce processus perd
ses bibliotheques tierces : `tests/conftest.py` echoue sur `dotenv`, les tests
sur `pandas`, alors que les deux sont installes.

Ce fichier n'importe que la bibliotheque standard, donc se charge quelle que
soit l'etat de `sys.path`. Il remet `purelib` et `platlib` (calcules par
`sysconfig`, justes sur Windows comme sur le runner Linux) a son import et au
debut de chaque collecte de ce dossier : les conftests et modules en dessous
importent donc apres la remise en etat, quel que soit l'ordre des suites.
"""

import sys
import sysconfig


def restore_library_paths() -> int:
    """Remet `purelib` et `platlib` sur `sys.path` ; renvoie le nombre d'entrees ajoutees."""
    added = 0
    for key in ("purelib", "platlib"):
        lib = sysconfig.get_paths().get(key)
        if lib and lib not in sys.path:
            sys.path.append(lib)
            added += 1
    return added


restore_library_paths()


def pytest_collectstart(collector) -> None:
    restore_library_paths()
