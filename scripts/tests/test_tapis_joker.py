"""Le JOKER : un glob qui ne designe qu'UN SEUL fichier suivi vaut ce fichier.

Arbitrage du coordinateur (30/12/2026, DM `c0471-ai01-coursia2`, point 1) sur
#35016 : « Un joker qui ne designe qu'un seul fichier suivi vaut ce fichier.
Au-dela d'un fichier, on garde le comportement actuel, qui bloque par
prudence. »

Le symptome (#35016) : le claim porte un joker qui ne designe qu'UN fichier
suivi, la livraison porte le chemin exact de ce fichier -- et l'issue livree
restait dans la rotation, pour toujours.

Ce que ces tests verrouillent, **un cas par cas** :

1. un joker a **un** fichier suivi vaut ce fichier (couvert, comme une entree
   explicite) ;
2. un joker a **plusieurs** fichiers suivis reste un glob : la completude n'est
   pas certifiee (le garde-fou du 19/11) ;
3. un joker a **aucun** fichier suivi reste un glob : rien n'est resolu ;
4. **sans mesure** (aucune liste de fichiers suivis), le joker reste un glob :
    fail-CLOSED ;
5. le meme joker, **cote attribution**, vaut son fichier unique -- c'est le
   cas #35016 ;
6. le joker **cote attribution** large ne couvre jamais (fail-CLOSED) ;
7. la preuve **cumulee** (`tapis_cumul`) reste **pure** : elle resout un joker
   seulement si la mesure lui est **injectee**.

Aucun test ne touche le reseau, et aucun ne depend de l'etat du clone : la
liste des fichiers suivis est **injectee**. Le seul test qui lit le depot est
explicitement date (c'est la mesure du cas reel).
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import tapis_cumul as tc
from coordination import tapis_diff as td
from coordination import tapis_joker as tj
from coordination import tapis_perimetre as tp
from coordination.tapis_preuve import Preuve

#: Le repertoire du cas mesure (#35016) et le fichier que le joker designe.
RACINE = "MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML"
FICHIER = f"{RACINE}/PhysiqueML-02-POD-DMD-Python.ipynb"

#: La mesure : la liste des fichiers suivis. INJECTEE -- les tests ne lisent
#: donc pas le depot et ne dependent pas de son etat.
SUIVIS = [
    FICHIER,
    f"{RACINE}/PhysiqueML-02-Autre-Python.ipynb",
    "scripts/coordination/tapis_perimetre.py",
    "scripts/tests/test_tapis_diff.py",
]

#: Les trois jokers du cas : UN fichier suivi, DEUX fichiers suivis, AUCUN.
JOKER_UN = f"{RACINE}/PhysiqueML-02-POD-DMD*.ipynb"
JOKER_DEUX = f"{RACINE}/PhysiqueML-02-*.ipynb"
JOKER_ZERO = f"{RACINE}/PhysiqueML-07-*.ipynb"


def _preuve(fichiers: list[str]) -> Preuve:
    """Une preuve complete : les fichiers modifies et l'etat de la PR."""
    return Preuve(tuple(fichiers), "MERGED", True)


# --- 1 : le joker a un seul fichier suivi ------------------------------------


def test_un_joker_a_un_seul_fichier_suivi_vaut_ce_fichier():
    """Un joker qui ne designe qu'UN fichier suivi EST ce fichier."""
    assert tj.resoudre(JOKER_UN, SUIVIS) == FICHIER


def test_un_joker_a_un_seul_fichier_suivi_est_couvert():
    """Comme une entree explicite : le diff qui contient ce fichier le couvre."""
    couverts, partiels, manquants = tp.couverture([FICHIER], [JOKER_UN], SUIVIS)
    assert couverts == [FICHIER]
    assert partiels == [], "un joker a un seul fichier n'est plus partiel"
    assert manquants == []


# --- 2 : le joker large reste un glob ----------------------------------------


def test_un_joker_a_plusieurs_fichiers_suivis_ne_vaut_aucun_fichier():
    """Au-dela d'un fichier, rien n'est resolu (l'arbitrage du 30/12)."""
    assert tj.resoudre(JOKER_DEUX, SUIVIS) is None


def test_un_joker_a_plusieurs_fichiers_suivis_reste_partiel():
    """Le garde-fou du 19/11 : un glob large ne certifie pas la completude."""
    couverts, partiels, manquants = tp.couverture([FICHIER], [JOKER_DEUX], SUIVIS)
    assert couverts == []
    assert partiels == [JOKER_DEUX]
    assert manquants == []


# --- 3 : le joker sans fichier suivi -----------------------------------------


def test_un_joker_sans_fichier_suivi_ne_vaut_aucun_fichier():
    """Un joker qui ne designe rien ne resout rien."""
    assert tj.resoudre(JOKER_ZERO, SUIVIS) is None


def test_un_joker_sans_fichier_suivi_reste_manquant():
    """Il reste un glob : le diff ne l'atteint pas, l'entree manque."""
    couverts, partiels, manquants = tp.couverture([FICHIER], [JOKER_ZERO], SUIVIS)
    assert couverts == []
    assert partiels == []
    assert manquants == [JOKER_ZERO]


# --- 4 : sans mesure, le joker reste un glob ---------------------------------


def test_sans_mesure_le_joker_reste_un_glob():
    """Pas de liste de fichiers suivis = pas de mesure : fail-CLOSED."""
    assert tj.resoudre(JOKER_UN, None) is None
    couverts, partiels, manquants = tp.couverture([FICHIER], [JOKER_UN], None)
    assert couverts == []
    assert partiels == [JOKER_UN], "sans mesure, le joker n'est pas resolu"


# --- 5 : le joker cote attribution (le cas #35016) ---------------------------


def test_un_joker_d_attribution_vaut_son_fichier_unique():
    """Le claim qui porte le joker est couvert par la tranche qui le nomme."""
    assert tp.couvert_par(JOKER_UN, [FICHIER], SUIVIS) is True


def test_le_joker_du_claim_couvre_la_livraison_nominee():
    """Le cas #35016 de bout en bout : le claim porte le joker, la livraison
    porte le fichier ; l'issue est couverte."""
    marqueur = (f"[DELIVERED] lane myia-po-2024:CoursIA-2 -- PR #35022 -- "
                f"paths: {FICHIER}")
    code, detail = td.verdict(marqueur, _preuve([FICHIER]), [JOKER_UN], SUIVIS)
    assert code == td.COUVRE, detail


# --- 6 : le joker large cote attribution -------------------------------------


def test_un_joker_large_d_attribution_ne_couvre_jamais():
    """Le garde-fou du 19/11, cote attribution : fail-CLOSED."""
    assert tp.couvert_par(JOKER_DEUX, [FICHIER], SUIVIS) is False


def test_le_joker_large_du_claim_laisse_la_livraison_etroite():
    """Contre-temoin du cas #35016 : un joker large ne livre pas l'issue."""
    marqueur = (f"[DELIVERED] lane myia-po-2024:CoursIA-2 -- PR #35022 -- "
                f"paths: {FICHIER}")
    code, detail = td.verdict(marqueur, _preuve([FICHIER]), [JOKER_DEUX], SUIVIS)
    assert code == td.TRANCHE, detail
    assert "plus etroit que l'issue" in detail


def test_un_joker_sans_fichier_d_attribution_ne_couvre_jamais():
    """Un joker qui ne designe rien ne couvre rien."""
    assert tp.couvert_par(JOKER_ZERO, [FICHIER], SUIVIS) is False


# --- 7 : la preuve cumulee reste pure ----------------------------------------


def test_la_preuve_cumulee_resout_un_joker_seulement_avec_la_mesure():
    """`tapis_cumul` est **pur** : sans mesure injectee, il ne resout rien."""
    marqueur = (f"[DELIVERED] lane myia-po-2024:CoursIA-2 -- PR #35022 -- "
                f"paths: {FICHIER}")
    preuves = {35022: _preuve([FICHIER])}
    code, detail = tc.verdict_cumule([marqueur], preuves.get, [JOKER_UN])
    assert code == tc.TRANCHE, detail
    code, detail = tc.verdict_cumule([marqueur], preuves.get, [JOKER_UN], SUIVIS)
    assert code == tc.COUVRE, detail


def test_le_module_cumule_ne_va_pas_chercher_la_mesure_lui_meme():
    """La purete est **structurelle** : le module ne nomme pas l'organe qui
    lit le depot (la mesure vient de l'appelant)."""
    source = (Path(tc.__file__).read_text(encoding="utf-8"))
    assert "tapis_joker" not in source, "le cumul ne doit pas mesurer"


# --- la mesure du cas reel (#35016) ------------------------------------------


def test_le_joker_du_cas_reel_designe_un_seul_fichier_suivi():
    """Mesure datee (30/12/2026) : le joker du cas #35016 designe UN fichier
    suivi -- c'est pourquoi l'arbitrage s'y applique. Si un second fichier
    `PhysiqueML-02-*.ipynb` apparait, ce joker redevient large : le test le
    dit, l'arbitrage ne s'y applique plus."""
    suivis = tj.suivis()
    assert suivis is not None, "la liste des fichiers suivis doit etre lue"
    designes = tj.designe(f"{RACINE}/PhysiqueML-02-*.ipynb", suivis)
    assert len(designes) == 1, (
        f"le joker du cas #35016 designe {len(designes)} fichiers suivis "
        f"({designes}) : l'arbitrage du 30/12 ne s'y applique plus")
    assert tj.resoudre(f"{RACINE}/PhysiqueML-02-*.ipynb", suivis) == designes[0]
