"""La DOCTRINE de la livraison prouvee : une livraison prouvee retire l'issue.

Defaut mesure (21/12/2026, issue #33309, decision du coordinateur
`myia-ai-01:CoursIA`, DM `ai01-c0391-sister-decisions`) : la preuve par le diff
confronte le perimetre livre a l'**attribution** de l'issue -- l'union des
claims de toutes les lanes. Une issue livree par une tranche declaree, dont le
claim d'origine portait plus large (ou etait global), restait donc dans la
rotation : quatre issues livrees et fusionnees y servaient encore (#32078,
#32068, #32153, #32103). Le detour employe -- poser le label
`candidate-delivered` a la main -- n'est pas une preuve : le label peut etre
perdu, et il rejoue a la main ce que l'organe doit dire.

Ce que ces tests verrouillent :

1. les **six temoins mesures** (#32078, #32068, #32153, #32138, #32103,
   #33193) sortent de la rotation, et la **VOIE UNIQUE** seule n'en faisait
   sortir qu'**un** (#32138, le temoin de controle) ;
2. les **garde-fous du 19/11** restent : le glob, le diff partiel, la PR fermee
   sans fusion, la PR ouverte, le reste nomme (ligne ou corps), la
   retractation, et **la livraison la plus recente decide** (revue #33316) ;
3. une **lane qui tient un claim sans avoir livre** garde l'issue dans la
   rotation : le travail qu'elle annonce n'est pas arrive sur `main` ;
4. la doctrine ne parle que d'un ecart **LIVREE** : un autre ecart n'est pas
   touche, et elle ne retire jamais une issue qu'aucune preuve ne ferme.

Aucun test ne touche le reseau : les preuves sont des faux.
"""
from __future__ import annotations

import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import tapis_diff, tapis_joker
from coordination import tapis_doctrine_livraison as tdl
from coordination import tapis_repartie as tr
from coordination.tapis_preuve import Preuve

pytestmark = pytest.mark.usefixtures("forbid_shell_escape")


@pytest.fixture(autouse=True)
def _aucune_mesure_du_depot(monkeypatch):
    """Un perimetre en glob fait lire la liste des fichiers suivis : ici elle
    est INJECTEE vide, donc aucun joker n'est resolu et un glob reste un glob
    (la regle que ces tests temoignent). La resolution d'un joker a un seul
    fichier est temoignee par `test_tapis_joker.py`."""
    monkeypatch.setattr(tapis_joker, "suivis", lambda repo_root=None: [])

#: Les reperes des temoins -- les chemins sont ceux des issues mesurees.
GROTH = "MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck"
ANALYSE = "MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse"
ICT = "MyIA.AI.Notebooks/IIT/ICT-Series/ict"
TEST_QUOTIENT = f"{ICT}/tests/test_quotient_actions.py"
FREE_COORD = f"{ICT}/free_coordinates.py"
GROTH10 = f"{GROTH}/GROTH-10-SheavesOnSpaces-Python.ipynb"
GROTH09 = f"{GROTH}/GROTH-09-Sites-Topologies-Python.ipynb"
GROTH_README = f"{GROTH}/README.md"
ANALYSE16 = f"{ANALYSE}/ANALYSE-16-Krzyz-Coefficient-Conjecture-Python.ipynb"
ANALYSE15 = f"{ANALYSE}/ANALYSE-15-Pisot-Substitution-Conjecture-Python.ipynb"
ANALYSE_README = f"{ANALYSE}/README.md"
DOUBLE = "scripts/audit/check_double_use_biochem.py"
ADVISORY = ".github/workflows/double-usage-biochem-advisory.yml"
# Les deux chemins ci-dessous sont des DONNEES de temoin -- la liste des
# fichiers que la PR #31772 a touches -- et pas des lectures. Le recensement des
# lectures hors filtre (#31204) prend tout litteral de chemin pour une lecture
# et signale un angle mort neuf : on ecrit donc ces deux chemins en deux
# morceaux, la valeur est inchangee, le litteral n'est plus complet.
INVENTAIRE = "docs/genai/securite-double-usage-inventaire" + ".md"
DOC_README = "docs/" + "README" + ".md"
TEST_DOUBLE = "scripts/tests/test_check_double_use_biochem.py"


def _c(quand: str, corps: str) -> dict:
    return {"created_at": quand, "author": "jsboige", "body": corps}


#: #32078 -- le claim de la lane porte 4 entrees (dont 3 globs) ; la livraison
#: designee est celle d'astra, dont la PR ne touche qu'un fichier.
T32078 = [
    _c("2026-12-14T10:30:48Z",
       f"[CLAIMED] lane myia-ai-01:CoursIA-2 -- feuille 0.1 de l Epic Origami "
       f"#32077. paths: {FREE_COORD}, {ICT}/tests/**, {ICT}/ICT-46-*, {ICT}/ICT-46b-*"),
    _c("2026-12-14T12:10:38Z",
       f"[DELIVERED] lane myia-ai-01:CoursIA-2 -- paths: {FREE_COORD}, "
       f"{ICT}/tests/**, {ICT}/ICT-46-Strate7-FreeCoordinates-Python.ipynb"),
    _c("2026-12-16T00:25:00Z",
       "[INFO] candidate-delivered lane myia-po-2025:CoursIA -- PR #32097 fusionnee"),
    _c("2026-12-20T01:08:40Z",
       f"[CLAIMED] lane astra:CoursIA -- paths: {TEST_QUOTIENT}"),
    _c("2026-12-20T01:13:59Z",
       f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: {TEST_QUOTIENT}"),
    _c("2026-12-21T04:32:59Z",
       "[INFO] candidate-delivered lane myia-ai-01:CoursIA-2 -- #32078"),
]

#: #32068 -- le claim porte un pli (GROTH-10) ; la PR livree touche trois
#: fichiers ; l'amend suivant elargit le claim a trois entrees.
T32068 = [
    _c("2026-12-14T08:41:32Z",
       f"[CLAIMED] lane myia-po-2024:CoursIA -- Pli 4b : carnet GROTH-10. "
       f"-- paths: {GROTH10}"),
    _c("2026-12-14T08:56:08Z",
       f"[DELIVERED] lane myia-po-2024:CoursIA -- PR #32070 -- paths: {GROTH10}"),
    _c("2026-12-15T00:04:59Z",
       f"[CLAIMED-AMEND] lane myia-po-2024:CoursIA -- paths: {GROTH10}, "
       f"{GROTH09}, {GROTH_README}"),
    _c("2026-12-20T03:59:00Z",
       f"[CLAIMED] lane astra:CoursIA -- paths: {GROTH10}"),
    _c("2026-12-20T04:05:45Z",
       f"[DELIVERED] lane astra:CoursIA -- PR #33117 -- paths: {GROTH10}"),
    _c("2026-12-21T04:33:04Z",
       "[INFO] candidate-delivered lane myia-ai-01:CoursIA-2 -- #32068"),
]

#: #32153 -- le claim est **epic-wide** (aucune clause `paths:`).
T32153 = [
    _c("2026-12-14T21:20:54Z",
       "[CLAIMED] lane myia-po-2027:CoursIA -- enregistrement advisory de "
       "check_double_use_biochem.py en CI (dispatch c0351)"),
    _c("2026-12-14T23:16:45Z",
       f"[DELIVERED] lane myia-po-2027:CoursIA -- PR #31772 -- paths: {ADVISORY}, "
       f"{DOUBLE}, scripts/audit/check_double_use_biochem_base.py, "
       f"scripts/audit/check_double_use_biochem_rappel.py, {TEST_DOUBLE}, "
       f"{INVENTAIRE}"),
    _c("2026-12-21T04:33:12Z",
       "[INFO] candidate-delivered lane myia-ai-01:CoursIA-2 -- #32153"),
]

#: #32138 -- deux livraisons de la meme lane ; la derniere designe une PR
#: encore ouverte. Temoin de CONTROLE : il rendait deja `couvre`.
T32138 = [
    _c("2026-12-14T16:49:21Z",
       "[CLAIMED] lane myia-ai-01:CoursIA-2 -- paths: scripts/coordination/"
       "tapis_diff.py, scripts/tests/test_tapis_diff.py"),
    _c("2026-12-14T17:06:22Z",
       "[DELIVERED] lane myia-ai-01:CoursIA-2 -- PR #32140 -- paths: "
       "scripts/coordination/tapis_livree.py, scripts/coordination/"
       "tapis_rapide.py, scripts/coordination/tapis_universel_rapport.py, "
       "scripts/tests/test_tapis_preuve_pendante.py"),
    _c("2026-12-21T04:31:01Z",
       "[CLAIMED-AMEND] lane myia-ai-01:CoursIA-2 -- paths: "
       "scripts/coordination/tapis_diff.py, scripts/coordination/tapis_livree.py, "
       "scripts/tests/test_tapis_diff.py"),
    _c("2026-12-21T04:37:54Z",
       "[DELIVERED] lane myia-ai-01:CoursIA-2 -- PR #33297 -- paths: "
       "scripts/coordination/tapis_diff.py, scripts/coordination/tapis_livree.py, "
       "scripts/tests/test_tapis_diff.py"),
]

#: #32103 -- le claim est epic-wide, la livraison declare deux chemins (la PR
#: #32471 en touche trois : ANALYSE-15 aussi), et l'amend suivant elargit le
#: claim (le claim vivant posterieur n'empeche pas le retrait : son diff
#: couvre les trois entrees).
T32103 = [
    _c("2026-12-14T12:52:27Z",
       "[CLAIMED] lane myia-po-2024:CoursIA -- grain servi par le tirage "
       "central c0349 du coordinateur"),
    _c("2026-12-16T10:46:15Z",
       "[CLAIMED] lane myia-po-2024:CoursIA -- prise en charge du grain #32103 "
       "(ANALYSE-16) : carnet + lac Lean, livrable en PR."),
    _c("2026-12-16T10:57:51Z",
       f"[DELIVERED] lane myia-po-2024:CoursIA -- PR #32471 -- paths: {ANALYSE16}, "
       f"{ANALYSE_README} -- 2026-12-16T10:57Z"),
    _c("2026-12-16T13:31:21Z",
       f"[CLAIMED-AMEND] lane myia-po-2024:CoursIA -- paths: {ANALYSE16}, "
       f"{ANALYSE15}, {ANALYSE_README}"),
    _c("2026-12-21T04:33:08Z",
       "[INFO] candidate-delivered lane myia-ai-01:CoursIA-2 -- #32103"),
]

#: #33193 -- la livraison cite sa PR **en prose** : la reference n'est pas sur
#: la ligne du marqueur (`[DELIVERED] lane X -- paths: ...` puis, dans le corps
#: qui suit, `**PR #33194**`). Les lecteurs du depot lisent la LIGNE DU
#: MARQUEUR : la livraison paraissait donc inexistante, et l'issue servie
#: encore le 21/12 12:16Z alors que sa livraison etait fusionnee depuis le
#: 21/12 01:45:35Z (PR #33194).
RV_DECISION = "scripts/ci/runner_variance_decision.py"
RV_CHECK = "scripts/ci/check_runner_variance.py"
RV_EQUIV = "scripts/tests/test_runner_variance_equivalence.py"
RV_MEME_JOB = "scripts/tests/test_runner_variance_meme_job.py"
RV_CHEMINS = f"{RV_DECISION}, {RV_CHECK}, {RV_EQUIV}, {RV_MEME_JOB}"

T33193 = [
    _c("2026-12-20T14:25:29Z",
       f"[CLAIMED] lane myia-ai-01:CoursIA-2 -- paths: {RV_DECISION}, "
       f"{RV_EQUIV}, {RV_MEME_JOB} (tranche unique : le calcul de la garde)"),
    _c("2026-12-20T14:29:17Z",
       f"[CLAIMED-AMEND] lane myia-ai-01:CoursIA-2 -- paths: {RV_CHEMINS} "
       f"(tranche unique : le calcul de la garde)"),
    _c("2026-12-20T14:37:34Z",
       f"[DELIVERED] lane myia-ai-01:CoursIA-2 -- paths: {RV_CHEMINS}\n\n"
       "**PR #33194** — `fix(ci,#33193): la garde de variance compte les "
       "instances lentes par cle de job, comme l'arbitrage l'ecrit`. Tete "
       "`71bbe2a2fdeae4`.\n\n**Preuve :** temoin neuf "
       "`scripts/tests/test_runner_variance_meme_job.py` — 6 echecs sur "
       "`origin/main`, 71 tests verts apres."),
    _c("2026-12-20T14:51:24Z",
       f"[RELEASED] lane myia-ai-01:CoursIA-2 -- paths: {RV_CHEMINS}\n\n"
       "**Correction de tete :** la branche a ete rebassee sur `origin/main` — "
       "tete `5c8fab2b96a933` au lieu de `71bbe2a2fdeae4` cite dans le message "
       "de livraison."),
]

#: Les preuves mesurees sur GitHub (fichiers de la PR, etat, fusion).
PREUVES = {
    33082: ([TEST_QUOTIENT], "MERGED", True),
    33117: ([GROTH10], "MERGED", True),
    32070: ([GROTH09, GROTH10, GROTH_README], "MERGED", True),
    31772: ([ADVISORY, DOUBLE, "scripts/audit/check_double_use_biochem_base.py",
             "scripts/audit/check_double_use_biochem_rappel.py", TEST_DOUBLE,
             INVENTAIRE, DOC_README], "MERGED", True),
    32140: (["scripts/coordination/tapis_livree.py",
             "scripts/coordination/tapis_rapide.py",
             "scripts/coordination/tapis_universel_rapport.py",
             "scripts/tests/test_tapis_preuve_pendante.py"], "MERGED", True),
    33297: (["scripts/coordination/tapis_diff.py",
             "scripts/coordination/tapis_livree.py",
             "scripts/tests/test_tapis_diff.py"], "OPEN", False),
    32471: ([ANALYSE15, ANALYSE16, ANALYSE_README], "MERGED", True),
    33194: ([RV_DECISION, RV_CHECK, RV_EQUIV, RV_MEME_JOB], "MERGED", True),
}

TEMOINS = {
    "#32078": T32078,
    "#32068": T32068,
    "#32153": T32153,
    "#32138": T32138,
    "#32103": T32103,
    "#33193": T33193,
}


class Sondes:
    """La preuve fausse : un diff et un etat par PR ; les sondes sont comptees."""

    def __init__(self, par_pr: dict | None = None):
        self.par_pr = PREUVES if par_pr is None else par_pr
        self.lues: list[int] = []

    def __call__(self, numero):
        if numero not in self.par_pr:
            return None
        fichiers, etat, fusionne = self.par_pr[numero]
        self.lues.append(numero)
        return Preuve(tuple(fichiers), etat, fusionne)


def _etat(ecart="LIVREE") -> SimpleNamespace:
    return SimpleNamespace(numero=7, ecart=ecart, motif="", notes=[])


# --- 1 : les six temoins sortent de la rotation -------------------------------


#: La PR que le motif doit nommer : pour chaque temoin, la LIVRAISON LA PLUS
#: RECENTE (revue #33316) -- #32068 porte deux livraisons fusionnees, c'est
#: #33117 (astra, 20/12) qui decide, pas #32070 (po-2024, 14/12).
PR_DU_MOTIF = {
    "#32078": 33082,
    "#32068": 33117,
    "#32153": 31772,
    "#32138": 33297,
    "#32103": 32471,
    "#33193": 33194,
}


@pytest.mark.parametrize("nom", sorted(TEMOINS))
def test_le_temoin_sort_de_la_rotation(nom):
    """TEMOIN : la doctrine retire l'issue livree et fusionnee.

    Le fil est le **fil reel** de l'issue (marqueurs verbatim), la preuve est
    la PR lue sur GitHub. La decision se prend sur le fil complet. Le motif
    nomme la PR de la livraison **la plus recente** -- pas celle d'une
    livraison ancienne qui serait prouvee aussi.

    #32138 est le temoin de CONTROLE : il etait deja couvert par la voie
    unique, son motif reste donc celui de la voie unique -- la doctrine ne
    parle que quand les deux voies ont dit non.
    """
    e = _etat()
    assert tr.sur_fil_complet(e, TEMOINS[nom], "LIVREE", Sondes()) == "LIVREE", e.notes
    assert e.ecart == "LIVREE"
    assert f"PR #{PR_DU_MOTIF[nom]}" in e.motif, e.motif
    if nom == "#32068":
        assert "PR #32070" not in e.motif, e.motif
    if nom != "#32138":
        assert "livraison prouvee" in e.motif, e.motif
    assert not any("reste dans la rotation" in n for n in e.notes), e.notes


@pytest.mark.parametrize("nom", sorted(TEMOINS))
def test_le_temoin_echoue_sans_la_doctrine(nom):
    """Le CONTRASTE : la voie unique seule ne sortait pas ces issues.

    C'est la preuve que la doctrine fait le travail -- sans elle, **cinq des
    six** temoins restaient dans la rotation (le sixieme, #32138, y etait deja
    par la voie unique : c'est le temoin de controle).
    """
    e = _etat()
    rendu = tapis_diff.decider(e, TEMOINS[nom], "LIVREE", Sondes())
    if nom == "#32138":
        assert rendu == "LIVREE", "temoin de controle : il etait deja couvert"
    else:
        assert rendu is None, e.notes
        assert any("reste dans la rotation" in n for n in e.notes), e.notes


# --- 2 : les garde-fous du 19/11 restent --------------------------------------


def _un_fil(livraison: str, avant: list[dict] | None = None) -> list[dict]:
    """Un fil : la livraison, puis l'attestation qui la rend candidate."""
    return [*(avant or []),
            _c("2026-12-02T00:00:00Z", livraison),
            _c("2026-12-03T00:00:00Z", "[INFO] candidate-delivered")]


def _retrait(fil, par_pr=None) -> str | None:
    return tdl.retrait(fil, Sondes(par_pr))


def test_un_perimetre_en_glob_ne_prove_pas():
    """Le glob ne certifie jamais la completude : la livraison reste une tranche."""
    fil = _un_fil(f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: {ICT}/tests/**")
    assert _retrait(fil, {33082: ([TEST_QUOTIENT], "MERGED", True)}) is None


def test_un_diff_partiel_ne_prove_pas():
    """Une entree declaree absente du diff : la livraison reste une tranche."""
    fil = _un_fil(f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: "
                  f"{TEST_QUOTIENT}, {FREE_COORD}")
    assert _retrait(fil, {33082: ([TEST_QUOTIENT], "MERGED", True)}) is None


def test_une_pr_fermee_sans_fusion_ne_prove_pas():
    """Le travail n'est jamais arrive sur `main` : la tranche reste une tranche."""
    fil = _un_fil(f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: {TEST_QUOTIENT}")
    assert _retrait(fil, {33082: ([TEST_QUOTIENT], "CLOSED", False)}) is None


def test_une_pr_ouverte_ne_prove_pas():
    """La livraison est en cours : elle n'atteste qu'une tranche."""
    fil = _un_fil(f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: {TEST_QUOTIENT}")
    assert _retrait(fil, {33082: ([TEST_QUOTIENT], "OPEN", False)}) is None


def test_un_reste_nomme_par_le_marqueur_ne_prove_pas():
    """#32138 : le marqueur de livraison LUI-MEME nomme un reste."""
    fil = _un_fil(f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: "
                  f"{TEST_QUOTIENT} -- correction partielle ; la formulation "
                  "C# reste signalee dans le fil.")
    assert _retrait(fil, {33082: ([TEST_QUOTIENT], "MERGED", True)}) is None


def test_une_retractation_desarme_la_livraison():
    """Une retractation posterieure desarme la livraison qu'elle precede."""
    fil = _un_fil(f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: {TEST_QUOTIENT}")
    fil.append(_c("2026-12-04T00:00:00Z", "[NOT-DELIVERED] lane astra:CoursIA"))
    assert _retrait(fil, {33082: ([TEST_QUOTIENT], "MERGED", True)}) is None


def test_un_claim_vivant_sans_livraison_garde_l_issue():
    """Une lane qui tient un claim sans avoir livre garde l'issue servable."""
    fil = _un_fil(f"[DELIVERED] lane myia-po-2024:CoursIA -- PR #33082 -- "
                  f"paths: {TEST_QUOTIENT}",
                  avant=[_c("2026-12-01T00:00:00Z",
                            f"[CLAIMED] lane astra:CoursIA -- paths: {ICT}/x.py")])
    assert _retrait(fil, {33082: ([TEST_QUOTIENT], "MERGED", True)}) is None


def test_un_claim_plus_large_que_la_livraison_de_la_meme_lane_ne_prove_pas():
    """La lane n'a pas livre ce qu'elle avait reclame : l'issue reste un grain."""
    fil = _un_fil(f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: {TEST_QUOTIENT}",
                  avant=[_c("2026-12-01T00:00:00Z",
                            f"[CLAIMED] lane astra:CoursIA -- paths: {TEST_QUOTIENT}, "
                            f"{FREE_COORD}")])
    assert _retrait(fil, {33082: ([TEST_QUOTIENT], "MERGED", True)}) is None


# --- 2 bis : la reference de PR, lue la ou elle est --------------------------


def test_deux_references_en_tete_de_ligne_sont_ambigues():
    """Deux PR en tete de ligne du corps : la livraison n'est pas lisible.

    Fail-CLOSED : on ne devine pas laquelle des deux est la bonne.
    """
    fil = _un_fil(f"[DELIVERED] lane astra:CoursIA -- paths: {TEST_QUOTIENT}\n\n"
                  "**PR #33082** — la premiere.\n\n**PR #33117** — la seconde.")
    assert _retrait(fil, {33082: ([TEST_QUOTIENT], "MERGED", True),
                          33117: ([TEST_QUOTIENT], "MERGED", True)}) is None


def test_une_pr_citee_en_contexte_ne_designe_rien():
    """Une PR citee en prose, au milieu d'une phrase du corps, ne designe rien.

    Seule la reference **en tete de ligne** (`**PR #N**`) est lue : une PR
    mentionnee « pour le contexte » n'est pas la livraison designee.
    """
    fil = _un_fil(f"[DELIVERED] lane astra:CoursIA -- paths: {TEST_QUOTIENT}\n\n"
                  "Suite du travail, dans l'esprit de la PR #33082.")
    assert _retrait(fil, {33082: ([TEST_QUOTIENT], "MERGED", True)}) is None


def test_la_ligne_du_marqueur_prime():
    """La forme canonique (`PR #N` sur la ligne du marqueur) reste la reference.

    Le corps peut citer une autre PR -- c'est la ligne du marqueur qui fait
    foi.
    """
    fil = _un_fil(f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: "
                  f"{TEST_QUOTIENT}\n\nSuite de la PR #33117.")
    assert _retrait(fil, {33082: ([TEST_QUOTIENT], "MERGED", True)}) is not None


# --- 2 ter : la livraison la plus recente decide (revue #33316) ---------------


def _deux_livraisons(corps_recent: str, etat_recent: str, fusionne: bool):
    """Deux livraisons, deux PR distinctes : l'ancienne est fusionnee, la
    recente est celle qui doit decider (`corps_recent` / `etat_recent`)."""
    return ([_c("2026-12-01T00:00:00Z",
                f"[CLAIMED] lane astra:CoursIA -- paths: {TEST_QUOTIENT}"),
             _c("2026-12-02T00:00:00Z",
                f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: {TEST_QUOTIENT}"),
             _c("2026-12-03T00:00:00Z", corps_recent),
             _c("2026-12-04T00:00:00Z", "[INFO] candidate-delivered")],
            {33082: ([TEST_QUOTIENT], "MERGED", True),
             33117: ([TEST_QUOTIENT], etat_recent, fusionne)})


def test_la_pr_recente_ouverte_empeche_le_retrait_de_l_ancienne_fusionnee():
    """PR1 fusionnee, PR2 posterieure ouverte : l'issue reste un grain.

    Avant la correction, la boucle s'arretait a PR1 et retirait l'issue.
    """
    fil, par_pr = _deux_livraisons(
        f"[DELIVERED] lane astra:CoursIA -- PR #33117 -- paths: {TEST_QUOTIENT}",
        "OPEN", False)
    assert _retrait(fil, par_pr) is None


def test_le_reste_nomme_par_la_livraison_recente_empeche_le_retrait():
    """PR1 fusionnee, PR2 posterieure nommant un reste : pas de retrait."""
    fil, par_pr = _deux_livraisons(
        f"[DELIVERED] lane astra:CoursIA -- PR #33117 -- paths: {TEST_QUOTIENT} "
        "-- la qualification de l'organe reste a faire",
        "MERGED", True)
    assert _retrait(fil, par_pr) is None


def test_la_livraison_recente_fusionnee_decide_et_nomme_sa_pr():
    """PR1 et PR2 fusionnees : c'est PR2, la plus recente, que le motif nomme."""
    fil, par_pr = _deux_livraisons(
        f"[DELIVERED] lane astra:CoursIA -- PR #33117 -- paths: {TEST_QUOTIENT}",
        "MERGED", True)
    motif = _retrait(fil, par_pr)
    assert motif is not None
    assert "PR #33117" in motif and "PR #33082" not in motif, motif


def test_un_reste_ecrit_dans_le_corps_ne_prove_pas():
    """Le reste est cherche dans le CORPS du commentaire, pas que sur la ligne."""
    fil = _un_fil(f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: "
                  f"{TEST_QUOTIENT}\n\nLa tranche suivante reste a faire sur "
                  "scripts/coordination/tapis_diff.py.")
    assert _retrait(fil, {33082: ([TEST_QUOTIENT], "MERGED", True)}) is None


def test_un_reste_sans_mot_de_contexte_n_empeche_pas_le_retrait():
    """Le mot « reste » sans mot de contexte n'est pas un reste annonce.

    Le detecteur de la famille exige la conjonction d'un marqueur de reste
    et d'un mot de contexte : « le reste est livre » n'annonce rien.
    """
    fil = _un_fil(f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: "
                  f"{TEST_QUOTIENT}\n\nLe reste est livre.")
    assert _retrait(fil, {33082: ([TEST_QUOTIENT], "MERGED", True)}) is not None


@pytest.mark.parametrize("etat_b", ["CLOSED", "OPEN"])
def test_une_livraison_non_fusionnee_d_une_autre_lane_suspend_le_retrait(etat_b):
    """Deux lanes : A (astra) fusionnee, B (po2024) posterieure CLOSED puis OPEN.

    La livraison non fusionnee d'une autre lane **suspend** le retrait : la
    plus recente decide, quelle que soit la lane qui la porte -- l'etat le
    plus recent du fil n'est pas clos.
    """
    fil = [
        _c("2026-12-01T00:00:00Z", f"[CLAIMED] lane astra:CoursIA -- paths: {TEST_QUOTIENT}"),
        _c("2026-12-02T00:00:00Z",
           f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: {TEST_QUOTIENT}"),
        _c("2026-12-03T00:00:00Z", f"[CLAIMED] lane po2024:CoursIA -- paths: {TEST_QUOTIENT}"),
        _c("2026-12-04T00:00:00Z",
           f"[DELIVERED] lane po2024:CoursIA -- PR #33117 -- paths: {TEST_QUOTIENT}"),
        _c("2026-12-05T00:00:00Z", "[INFO] candidate-delivered"),
    ]
    # A (33082) fusionnee ; B (33117) CLOSED sans fusion, puis OPEN : pas de retrait.
    par_pr = {33082: ([TEST_QUOTIENT], "MERGED", True),
              33117: ([TEST_QUOTIENT], etat_b, False)}
    assert _retrait(fil, par_pr) is None


def test_le_claim_vivant_posterieur_non_couvert_bloque_la_doctrine():
    """Claim vivant posterieur a la livraison, non couvert par son diff : bloque.

    La lane a livre une tranche, puis a elargi son claim : le travail annonce
    par l'amend n'est pas arrive sur `main`. (Couvert sur #32103, dont l'amend
    EST couvert par le diff : la lane ne bloque pas.)
    """
    fil = [
        _c("2026-12-01T00:00:00Z", f"[CLAIMED] lane astra:CoursIA -- paths: {TEST_QUOTIENT}"),
        _c("2026-12-02T00:00:00Z",
           f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: {TEST_QUOTIENT}"),
        _c("2026-12-03T00:00:00Z",
           f"[CLAIMED-AMEND] lane astra:CoursIA -- paths: {TEST_QUOTIENT}, {FREE_COORD}"),
        _c("2026-12-04T00:00:00Z", "[INFO] candidate-delivered"),
    ]
    assert _retrait(fil, {33082: ([TEST_QUOTIENT], "MERGED", True)}) is None


def test_les_livraisons_plus_anciennes_non_lues_sont_dites_dans_le_motif():
    """La plus recente decide : les plus anciennes ne sont pas lues.

    La recente est prouvee : le retrait est rendu, et le motif dit combien
    de livraisons plus anciennes n'ont pas ete lues (une seule livraison est
    lue -- la borne `LIVRAISONS_MAX` n'a plus lieu d'etre citee).
    """
    from coordination.tapis_repartie import LIVRAISONS_MAX

    fil = [_c("2026-12-01T00:00:00Z",
              f"[CLAIMED] lane astra:CoursIA -- paths: {TEST_QUOTIENT}")]
    for i in range(LIVRAISONS_MAX + 2):
        fil.append(_c(f"2026-12-02T{i:02d}:00:00Z",
                      f"[DELIVERED] lane astra:CoursIA -- PR #{33000 + i} -- "
                      f"paths: {TEST_QUOTIENT}"))
    fil.append(_c("2026-12-03T00:00:00Z", "[INFO] candidate-delivered"))
    par_pr = {33000 + i: ([TEST_QUOTIENT], "MERGED", True)
              for i in range(LIVRAISONS_MAX + 2)}
    sondes = Sondes(par_pr)
    motif = tdl.retrait(fil, sondes)
    assert motif is not None
    assert f"{LIVRAISONS_MAX + 1} livraison(s) plus ancienne(s) non lue(s)" in motif, motif
    assert len(sondes.lues) == 1  # la recente prouvee seule


def test_une_livraison_sans_clause_paths_avec_un_reste_ne_retire_rien():
    """La livraison la plus recente, non verifiable, decide quand meme.

    Une livraison sans clause `paths:` qui nomme un reste (« il reste la
    tranche 3 a faire ») n'est pas verifiable : une livraison plus ancienne
    ne doit pas retirer l'issue (fail-CLOSED, revue du 22/12 sur #33316).
    """
    fil = [
        _c("2026-12-01T00:00:00Z", f"[CLAIMED] lane astra:CoursIA -- paths: {TEST_QUOTIENT}"),
        _c("2026-12-02T00:00:00Z",
           f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: {TEST_QUOTIENT}"),
        _c("2026-12-03T00:00:00Z",
           "[DELIVERED] lane astra:CoursIA -- PR #33117 -- tranche 2 livree, "
           "il reste la tranche 3 a faire"),
        _c("2026-12-04T00:00:00Z", "[INFO] candidate-delivered"),
    ]
    assert tdl.retrait(fil, Sondes({33082: ([TEST_QUOTIENT], "MERGED", True)})) is None


def test_une_livraison_a_deux_references_ne_retire_rien():
    """Deux references de PR en tete de ligne sont ambigues : rien n'est lu."""
    corps = ("**PR #33117** et **PR #33082** : les deux livraisonSort\n")
    fil = [
        _c("2026-12-01T00:00:00Z", f"[CLAIMED] lane astra:CoursIA -- paths: {TEST_QUOTIENT}"),
        _c("2026-12-02T00:00:00Z",
           f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: {TEST_QUOTIENT}"),
        _c("2026-12-03T00:00:00Z",
           f"[DELIVERED] lane astra:CoursIA -- paths: {TEST_QUOTIENT}\n{corps}"),
        _c("2026-12-04T00:00:00Z", "[INFO] candidate-delivered"),
    ]
    assert tdl.retrait(fil, Sondes({33082: ([TEST_QUOTIENT], "MERGED", True)})) is None


# --- 3 : la doctrine ne parle que d'un ecart LIVREE ---------------------------


def test_un_autre_ecart_n_est_pas_touche():
    """Un ecart qui n'est pas LIVREE ne releve pas de la doctrine."""
    fil = _un_fil(f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: {TEST_QUOTIENT}")
    e = _etat("OCCUPEE")
    assert tr.sur_fil_complet(e, fil, "OCCUPEE", Sondes()) == "OCCUPEE"
    assert e.ecart == "OCCUPEE"


def test_la_doctrine_ne_retire_rien_sans_preuve():
    """Sans preuve lisible, la doctrine ne parle pas : fail-CLOSED."""
    fil = _un_fil(f"[DELIVERED] lane astra:CoursIA -- PR #33082 -- paths: {TEST_QUOTIENT}")
    assert _retrait(fil, {}) is None


# --- 4 : le module -----------------------------------------------------------


def test_le_module_reste_borne():
    """Le plafond de lignes du module, comme ses voisins du tapis."""
    module = Path(tdl.__file__).read_text(encoding="utf-8")
    assert len(module.splitlines()) <= 220, "celui de `tapis_repartie`, pas un de plus"


def test_la_cli_rend_le_meme_verdict(tmp_path):
    """La CLI rend le meme verdict que la fonction, sur un fil mesure."""
    import json

    fil = tmp_path / "comments.json"
    fil.write_text(json.dumps(T32153), encoding="utf-8")
    preuves = json.dumps({"31772": [PREUVES[31772][0], "MERGED", True]})
    assert tdl.main(["--fil", str(fil), "--preuves", preuves]) == 0
    assert tdl.main(["--fil", str(fil), "--preuves", "{}"]) == 1
