"""Make ``paper_harness`` importable when pytest runs with ``--import-mode importlib``."""
import asyncio
import sys
from pathlib import Path

import pytest

PROJECT_ROOT = Path(__file__).resolve().parents[2]
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))


@pytest.fixture(autouse=True)
def _boucle_courante_pour_ib_insync():
    """Garantit une boucle asyncio courante avant un import paresseux d'``ib_insync``.

    ``eventkit``, dependance d'``ib_insync``, appelle ``get_event_loop()`` des son
    import. Sous Python 3.10-3.11, un ``asyncio.run()`` execute plus tot dans le
    meme processus pytest (par un test d'une autre serie, selon le decoupage des
    shards) laisse le thread principal sans boucle courante : l'import leve alors
    ``RuntimeError``, que ``pytest.importorskip`` ne rattrape pas (il ne saute que
    sur ``ImportError``). Rouge de ``main`` du 2026-12-21, #33360.
    """
    try:
        boucle = asyncio.get_event_loop_policy().get_event_loop()
        if boucle.is_closed():
            raise RuntimeError("boucle courante fermee")
    except RuntimeError:
        asyncio.set_event_loop(asyncio.new_event_loop())
    yield
