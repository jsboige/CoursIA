"""Scripts CoursIA (boite a outils admin, tests, pipelines).

Ce paquet rend les modules sous ``scripts/`` importables via
``scripts.<module>``. Le CI lance pytest avec ``--import-mode importlib``
(cf workflow ``windows-self-hosted-tests.yml``) ; sans cette racine, l'import
d'un module depuis un sous-dossier (depuis T3-c #25366 :
``scripts.slides.livecoding_video_pipeline``, historiquement
``scripts.livecoding_video_pipeline`` a la racine) echoue avec
``ModuleNotFoundError``.

Les modules sous ``scripts/`` sont des outils admin / pipelines ;
ils ne sont **pas** distribues comme bibliotheque Python : le present
paquet sert de **namespace d'import** pour les tests pytest
uniquement, pas de surface d'API publique.

#33475 : le paquet place **son propre repertoire** sur ``sys.path``.
Plusieurs modules de ``scripts/`` importent leurs voisins **a plat**
(``from grain_tag import ...``) ; un import plat ne se resout que si le
repertoire du module est sur ``sys.path``. C'est vrai en execution directe
(``python scripts/<organe>.py``, ou ``sys.path[0]`` vaut ``scripts/``), faux
des qu'on importe le module **comme module** (``python -m scripts.<organe>``,
ou depuis la racine du depot) : l'echec tombe alors sur l'import plat, avant
le chemin de repli que chaque organe prevoit.

L'insertion se fait en **FIN** de liste (convention de
``scripts/grain_tag.py:75``) : un module de meme nom installe ailleurs reste
prioritaire.
"""
import sys
from pathlib import Path

_SCRIPTS_DIR = Path(__file__).resolve().parent
for _repertoire in (_SCRIPTS_DIR, _SCRIPTS_DIR / "coordination"):
    _chemin = str(_repertoire)
    if _chemin not in sys.path:
        sys.path.append(_chemin)
