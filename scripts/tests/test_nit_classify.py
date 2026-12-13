"""Tests du module NEUF `scripts/ci/nit_classify.py` (#26364, T7).

Ce que ce module est : la COUCHE DE CLASSIFICATION des nits, sortie de
l'organe `scripts/check_unaddressed_nits.py`. L'organe garde ce qui
parle au monde ; le module ne decide que.

Trois contrats sont verifies ici.

1. **La PURETE, sur l'arbre syntaxique.** Le module ne doit lire aucun
   fichier, aucun reseau, aucune horloge, aucun journal, et n'importre
   jamais l'organe. La preuve est faite sur l'AST du fichier du module.

2. **La decision.** Sur des FIXTURES (des corps REELS, repris de
   l'historique cite par l'organe lui-meme : PR #27153, #16381, #10761,
   #30594, #13938, #13083, #16700), le module rend le meme classement et
   le meme scope que rendait l'organe AVANT l'extraction.

3. **Le couplage.** L'organe construit le contexte a chaque appel : les
   collaborateurs sont relus dans ses globales AU MOMENT de la
   construction, donc un monkeypatch (`mod.classify`) passe jusqu'a la
   decision, et deux instances de l'organe ne se croisent pas.
"""
from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
MODULE_PATH = HERE.parent / "ci" / "nit_classify.py"
ORGAN_PATH = HERE.parent / "check_unaddressed_nits.py"

#: Le module est charge par chemin (comme les modules de `scripts/ci/`).
spec = importlib.util.spec_from_file_location(
    "nit_classify_test", MODULE_PATH)
nit_classify = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = nit_classify
spec.loader.exec_module(nit_classify)

spec_organe = importlib.util.spec_from_file_location(
    "check_unaddressed_nits_t7_81", ORGAN_PATH)
organe = importlib.util.module_from_spec(spec_organe)
sys.modules[spec_organe.name] = organe
spec_organe.loader.exec_module(organe)

ARBRE = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))

#: Les seules bibliotheques que le module a le droit d'importer : la
#: bibliotheque standard, et pure.
BIBLIOTHEQUES_PURES = {"__future__", "re", "dataclasses", "collections",
                       "collections.abc", "typing", "datetime"}

#: Les appels qui touchent au monde.
APPELS_INTERDITS = {"open", "print", "input", "exec", "eval", "compile",
                     "__import__", "breakpoint", "globals", "locals", "vars",
                     "help", "exit", "quit"}

#: Les racines d'attribut qui donnent acces au monde.
RACINES_INTERDITES = {"os", "sys", "subprocess", "socket", "time",
                       "random", "logging", "urllib", "requests",
                       "httpx", "pathlib", "shutil", "tempfile", "io",
                       "asyncio", "threading", "multiprocessing", "pickle",
                       "sqlite3", "platform", "getpass", "webbrowser", "ssl",
                       "secrets", "uuid", "importlib"}

#: Les lectures d'horloge, par leur nom d'attribut ou de fonction.
HORLOGE = {"now", "today", "utcnow", "fromtimestamp", "time", "monotonic",
           "perf_counter", "gmtime", "localtime", "strftime"}


# ---------------------------------------------------------------------------
# Les fixtures : des corps REELS, repris de l'historique de l'organe
# ---------------------------------------------------------------------------

#: Le nit user en voix nue (CRLF : redige dans l'UI web) -- #10761.
NIT_VOIX_NUE = ("Attention 2 nits:\r\n"
                "- il va falloir splitter\r\n"
                "- l'attribution est fausse")
#: Un corps CRLF sans PROSE : un artefact de transport, pas un nit (#19810).
CRLF_SANS_PROSE = "ok\r\n"
#: La reserve Hermes (#10761) : le verdict en prefixe de corps.
HERMES_RESERVE = ("[Hermes] — COMMENT_WITH_CONCERNS\n"
                  "CI catalog-drift FAIL sur cette base.")
#: Le verdict Hermes suivi d'une approbation souple : la reserve l'emporte.
HERMES_MIXTE = ("[Hermes] **[COMMENT_WITH_CONCERNS]** — notebook solide, "
                "2 concerns FYI (seed, convergence).\nContenu verifie "
                "firsthand, code correct. **[Safe to merge]**")
#: Un gate conditionnel dans la meme review : la reserve reste vivante.
HERMES_AVANT_MERGE = ("QA vision a confirmer par une lane vision "
                       "(MiniMax M3 / ai-01) [avant merge]. "
                       "**[Safe to merge]**")
#: Le verdict de reviewer sous le login du self-bot : reste une reserve.
VERDICT_REVIEWER = ("VERDICT: CONCERNS **[NanoClaw]** review structurelle "
                     "(PR +15/-1, 1 fichier) — ancrage non verifie.")
#: Le glyphe de severite (#12143) : une emission, pas une levee.
GLYPHE_SEVERITE = "🟡 SPY 6/8 contredit"
#: L'annonce de levee : une resolution, pas une reserve.
LEVEE_EXPLICITE = "Je leve ma reserve."
#: Le blocage coordinateur, forme stricte (#13083).
BLOCAGE_LANE = ("[BLOCAGE] lane myia-ai-01:CoursIA — il doit etre leve par "
                "une reprise du chemin, pas de merge en l'etat.")
#: Le blocage coordinateur, forme du verdict en tete de corps.
BLOCAGE_VERDICT = ("**BLOCAGE MERGE (ai-01)** — defaut de chemin, pas de "
                   "substance. Le merge est bloque jusqu'a reprise.")
#: L'OUVERTURE de levee (#16700) : le mot RESERVE fait partie du
#: discriminant.
OUVERTURE_LEVEE = "## Levée de la réserve NanoClaw"
#: L'ouverture de levee avec un glyphe VIF : l'etage lift complet ne
#: l'absorbe pas, c'est l'OUVERTURE qui le fait (cas fondateur #16381).
OUVERTURE_LEVEE_GLYPHE = (
    "## Levée de la réserve NanoClaw — vérifiée au head\n\n"
    "### 🔴 Le concern bloquant est traité\n\n"
    "> moyennes **1 434 s** et **4,4 km**\n\n"
    "Un mot suffit.")
#: La reserve RETENUE par son auteur (#16619) : le residu reste vivant.
RESERVE_RETENUE = (
    "## Je leve ma propre reserve 🟡, et je retiens celle d'Hermes\n\n"
    "### 1. Mon nit — LEVE\nMa remarque du 2026 reste valable pour Hermes.")
#: L'HOLD informel du coordinateur (#13598) : une emission, pas une levee.
COORDONATEUR_INFORMEL = ("ne pas merger sur les verts, j'attends le run "
                          "GPU avant de conclure.")
#: La reserve ENUMEREE par une revue de persona (#30594).
PERSONA_ENUMERE = ("## Reserves\n"
                   "- R1 : le calcul ne converge pas (bloquant)\n"
                   "- R2 : traitée\n")
#: La revue « comment-only » qui declare ne rien bloquer (#13938).
HERMES_COMMENT_ONLY = ("[Hermes] COMMENT_WITH_CONCERNS — rien de bloquant "
                        "dans ce point, c'est une simple question de forme.")
#: Le tag de protocole agent : un signal, pas une reserve (#27881).
TAG_AGENT = "[ACTION] je reprends le point A et je le livre demain."
TAG_DIAG = "[DIAG] le job lean-matrix n'a pas de statut, je regarde."
#: La reserve USER du mainteneur, PR #27153 (verbatim).
CONCERN_USER_27153 = (
    "Concern: Attention, je rappelle qu'on est passé par "
    "https://github.com/jsboige/CoursIA/issues/26786 donc il ne faudrait "
    "pas continuer à mouliner dans le vide alors que la portée de notre "
    "travail reste très superficielle par rapport au travail titanesque "
    "qui a été effectué sur le dépôt stacks.\n"
    "Si on veut continuer l'issue groth, alors elle doit largement "
    "s'appuyer sur le travail déjà accompli par d'autres et le présenter.")
#: L'override coordinateur de la PR #27153 (verbatim) : il ne leve QUE la
#: reserve de persona, et dit que le Concern attend son arbitrage.
OVERRIDE_27153 = (
    "[OVERRIDE] lane myia-ai-01:CoursIA\n"
    "\n"
    "Je lève la réserve de clusterManager-Myia (review NanoClaw du "
    "17/11, point B.2 lake build) : `lean-matrix / Lean CI "
    "(grothendieck_lean)` est en succès à la tête e1479d594a.\n"
    "\n"
    "Le Concern du mainteneur du 17/11 sur la portée face au dépôt Stacks "
    "attend son arbitrage : cette tranche livre l'engagement 1 (section "
    "« État de l'art » dans les deux README) et la suite de P99 reste "
    "gelée.")
#: La reserve de PERSONA de la PR #27153 (verbatim).
RESERVE_PERSONA_27153 = (
    "**[NanoClaw]** structural review — slot 1 récence\n"
    "Défaut constaté : le job `lean-matrix` n'a pas de statut "
    "d'attestation dans the body de la PR.")


def _contexte():
    """Le contexte REEL de l'organe (les collaborateurs y sont relus)."""
    return organe._contexte_classify()


# ---------------------------------------------------------------------------
# 1. La purete, prouvee sur l'arbre syntaxique du module
# ---------------------------------------------------------------------------


def _imports(arbre: ast.AST) -> list[tuple[str, int]]:
    """Les imports du module : (nom racine, niveau relatif)."""
    trouve = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                trouve.append((alias.name.split(".")[0], 0))
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            trouve.append((racine, noeud.level or 0))
    return trouve


def _noms_appeles(arbre: ast.AST) -> set[str]:
    return {noeud.func.id for noeud in ast.walk(arbre)
            if isinstance(noeud, ast.Call) and isinstance(noeud.func, ast.Name)}


def _racines_attributs(arbre: ast.AST) -> set[str]:
    racines = set()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Attribute) and isinstance(noeud.value, ast.Name):
            racines.add(noeud.value.id)
    return racines


def _affectations_de_module(arbre: ast.AST) -> list[str]:
    """Les noms assigns au niveau du module (l'etat global du module)."""
    noms = []
    for noeud in arbre.body:
        if isinstance(noeud, ast.Assign):
            for cible in noeud.targets:
                if isinstance(cible, ast.Name):
                    noms.append(cible.id)
        elif isinstance(noeud, ast.AnnAssign) and isinstance(noeud.target, ast.Name):
            noms.append(noeud.target.id)
    return noms


def test_le_module_n_importe_que_des_bibliotheques_pures():
    """Aucun import hors de la bibliotheque standard pure : ni `os`, ni
    `subprocess`, ni `requests`, ni `pathlib`.

    C'est la preuve la plus large : un module qui n'importe rien d'autre ne
    peut ni lire un fichier, ni ouvrir un socket, ni consulter une horloge.
    """
    intrus = [(nom, niveau) for nom, niveau in _imports(ARBRE)
              if nom not in BIBLIOTHEQUES_PURES or niveau != 0]
    assert not intrus, (
        f"le module importe hors bibliotheque standard pure : {intrus}")


def test_le_module_n_importe_jamais_l_organe():
    """Le module NE doit JAMAIS importer l'organe : le cycle serait oriente
    vers l'organe, et le module ne serait plus testable seul."""
    for noeud in ast.walk(ARBRE):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_unaddressed_nits" not in alias.name, (
                    f"le module importe l'organe : {alias.name}")
        if isinstance(noeud, ast.ImportFrom):
            assert "check_unaddressed_nits" not in (noeud.module or ""), (
                f"le module importe l'organe : {noeud.module}")
    assert all(niveau == 0 for _, niveau in _imports(ARBRE)), (
        "le module utilise un import relatif")


def test_le_module_ne_touche_a_aucune_ressource_externe():
    """Ni appel d'E/S, ni racine d'attribut qui touche au monde."""
    appels = _noms_appeles(ARBRE)
    assert not (appels & APPELS_INTERDITS), (
        f"le module appelle une entree-sortie : {sorted(appels & APPELS_INTERDITS)}")
    racines = _racines_attributs(ARBRE)
    assert not (racines & RACINES_INTERDITES), (
        f"le module touche une racine interdite : {sorted(racines & RACINES_INTERDITES)}")


def test_le_module_ne_consulte_aucune_horloge():
    """Ni horloge, ni hasard : la classification d'un commentaire ne peut
    pas dependre du moment ou du tirage."""
    for noeud in ast.walk(ARBRE):
        if not isinstance(noeud, ast.Call):
            continue
        nom = None
        if isinstance(noeud.func, ast.Name):
            nom = noeud.func.id
        elif isinstance(noeud.func, ast.Attribute):
            nom = noeud.func.attr
        assert nom not in HORLOGE, (
            f"le module consulte l'horloge : {nom}")
    texte = MODULE_PATH.read_text(encoding="utf-8")
    for interdit in ("datetime.now", "datetime.today", "datetime.utcnow",
                      "random.", "time.monotonic", "perf_counter",
                      "time.time"):
        assert interdit not in texte, f"le module utilise {interdit}"


def test_le_module_ne_demontre_pas_d_etat_global_mutable():
    """Le module n'a AUCUN etat global : tout ce qu'il decide lui est
    passe dans le `Contexte`.

    Un etat global mutable (cache, compteur, tampon) rendrait la decision
    dependante de l'ordre des appels -- et le module ne serait plus PUR.
    """
    affectations = _affectations_de_module(ARBRE)
    assert affectations == [], (
        f"le module a un etat global inattendu : {affectations}")
    assert not [n for n in ast.walk(ARBRE)
                if isinstance(n, ast.Global)], (
        "le module declare un nom global")


def test_le_module_ne_demontre_pas_de_defaut_mutable():
    """Aucun defaut mutable dans une signature (la classic Python du cache
    partage entre deux appels)."""
    for noeud in ast.walk(ARBRE):
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef)):
            defauts = list(noeud.args.defaults) + [
                d for d in noeud.args.kw_defaults if d is not None]
            for defaut in defauts:
                vide = (isinstance(defaut, (ast.List, ast.Dict, ast.Set))
                        or (isinstance(defaut, ast.Call)
                            and isinstance(defaut.func, ast.Name)
                            and defaut.func.id in ("list", "dict", "set")))
                assert not vide, (
                    f"{noeud.name} a un defaut mutable")


def test_le_module_ne_depend_d_aucun_module_de_scripts_ci():
    """Le module NE depend d'aucun autre module de `scripts/ci/` : sa seule
    dependance est la bibliotheque standard. Il est donc testable seul,
    sans charger l'organe."""
    interdits = ("nit_markers", "nit_why_alive", "nit_rapport",
                 "nit_reserve_rubric", "nit_lift_eligible", "gh_identity",
                 "gh_app_failover", "b0_funnel")
    for noeud in ast.walk(ARBRE):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name not in interdits, (
                    f"le module depend de {alias.name}")
        if isinstance(noeud, ast.ImportFrom):
            assert (noeud.module or "").split(".")[0] not in interdits, (
                f"le module depend de {noeud.module}")


def test_le_module_est_sans_effet_de_bord():
    """Deux appels identiques rendent le meme resultat, et le contexte n'est
    pas modifie (le module ne lit que ce qu'on lui donne)."""
    ctx = _contexte()
    avant = dict(ctx.__dict__)
    premier = nit_classify.classify(ctx, "jsboige", NIT_VOIX_NUE)
    second = nit_classify.classify(ctx, "jsboige", NIT_VOIX_NUE)
    assert premier == second
    assert dict(ctx.__dict__) == avant, "le module a modifie son contexte"


# ---------------------------------------------------------------------------
# 2. La decision : la NATURE d'un commentaire
# ---------------------------------------------------------------------------

#: Le classement attendu, mesure sur l'organe AVANT l'extraction.
CLASSEMENTS = [
    # (auteur, corps, attendu)
    ("jsboige", NIT_VOIX_NUE, "HUMAN"),
    ("jsboige", CRLF_SANS_PROSE, None),
    ("jsboige", HERMES_RESERVE, "BOT-CONCERN"),
    ("jsboige", HERMES_MIXTE, "BOT-CONCERN"),
    ("jsboige", HERMES_AVANT_MERGE, "BOT-CONCERN"),
    ("jsboige", VERDICT_REVIEWER, "BOT-CONCERN"),
    ("clusterManager-Myia", GLYPHE_SEVERITE, "BOT-CONCERN"),
    ("jsboige", "LGTM", None),
    ("jsboige", LEVEE_EXPLICITE, None),
    ("myia-ai-01", BLOCAGE_LANE, "BLOCK"),
    ("myia-ai-01", BLOCAGE_VERDICT, "BLOCK"),
    ("myia-ai-01", OUVERTURE_LEVEE, None),
    ("myia-ai-01", OUVERTURE_LEVEE_GLYPHE, None),
    ("myia-ai-01", RESERVE_RETENUE, "BOT-CONCERN"),
    ("myia-ai-01", COORDONATEUR_INFORMEL, "BOT-CONCERN"),
    ("clusterManager-Myia", PERSONA_ENUMERE, "BOT-CONCERN"),
    ("clusterManager-Myia", HERMES_COMMENT_ONLY, None),
    ("myia-po-2024:CoursIA-2", TAG_AGENT, None),
    ("myia-po-2024:CoursIA-2", TAG_DIAG, None),
    ("github-actions[bot]", "CHANGES_REQUESTED", None),
    ("jsboige", "", None),
]


@pytest.mark.parametrize("auteur,corps,attendu", CLASSEMENTS)
def test_le_classement_est_celui_de_l_organe_avant(auteur, corps, attendu):
    """Le module classe un commentaire comme l'organe le faisait AVANT
    l'extraction."""
    ctx = _contexte()
    assert nit_classify.classify(ctx, auteur, corps) == attendu
    assert organe.classify(auteur, corps) == attendu


def test_le_blocage_prime_sur_l_ouverture_de_levee():
    """Fail-closed : un blocage coordinateur emis dans le corps reste BLOCK
    meme si le corps ouvre sur une levee."""
    ctx = _contexte()
    corps = ("Réserve levée sur le volet densité, verdict vérifié au head. "
             "🟡\n[BLOCAGE] lane myia-ai-01:CoursIA — path defect, must be "
             "fixed before any merge.")
    assert nit_classify.classify(ctx, "myia-ai-01", corps) == "BLOCK"


def test_l_ouverture_de_levee_est_bien_la_branche_decidente():
    """Le cas fondateur #16381 : l'etage lift complet n'absorbe PAS le
    corps (le glyphe est VIF), c'est l'OUVERTURE de levee qui le fait.

    Sans cette preuve, le test du classement pourrait passer par une autre
    branche : le defaut qu'il couvre ne serait pas couvert.
    """
    ctx = _contexte()
    assert ctx.has_live_lift(ctx.strip_quoted(OUVERTURE_LEVEE_GLYPHE)) is True
    assert ctx.has_live_marker(ctx.strip_quoted(OUVERTURE_LEVEE_GLYPHE),
                               ctx.severity_glyphs) is True
    assert ctx.opens_on_lift(OUVERTURE_LEVEE_GLYPHE) is True
    assert nit_classify.classify(ctx, "jsboige", OUVERTURE_LEVEE_GLYPHE) is None


# ---------------------------------------------------------------------------
# 3. La decision : le SCOPE d'une levee coordinatrice
# ---------------------------------------------------------------------------

#: Le scope attendu, mesure sur l'organe AVANT l'extraction.
SCOPES = [
    # (levee, auteur de la reserve, corps de la reserve, attendu)
    ("Je lève aussi la réserve de jsboige.", "jsboige",
     CONCERN_USER_27153, True),
    ("Je leve la reserve de clusterManager-Myia.", "clusterManager-Myia",
     None, True),
    ("Je leve la reserve de jsboige.", "jsboige", None, True),
    ("Levée de la réserve Hermes.", "clusterManager-Myia", None, True),
    ("Levée de la réserve Hermes.", "jsboige",
     "**[NanoClaw]** structural review.", True),
    ("Levée de la réserve Hermes.", "jsboige", None, True),
    ("La reserve de clusterManager-Myia n'est pas concernee par cette "
     "levee.", "clusterManager-Myia", None, False),
    ("Je leve ma reserve.", "clusterManager-Myia", None, False),
    ("Je leve ma reserve.", "myia-po-2024:CoursIA-2", None, False),
    ("Je leve la reserve de myia-po-2024:CoursIA-2.",
     "myia-po-2024:CoursIA-2", None, True),
    ("Je leve ma reserve.", "", None, True),
    ("Je leve la reserve de jsboige2.", "jsboige", None, False),
    ("", "clusterManager-Myia", None, False),
]


@pytest.mark.parametrize("levee,auteur,corps,attendu", SCOPES)
def test_le_scope_est_celui_de_l_organe_avant(levee, auteur, corps, attendu):
    """Le scope est celui de l'organe AVANT l'extraction."""
    ctx = _contexte()
    assert nit_classify.override_scopes_reserve(
        ctx, levee, auteur, corps) is attendu
    assert organe._override_scopes_reserve(levee, auteur, corps) is attendu


def test_le_scope_27153_ne_leve_pas_la_reserve_user():
    """#27873 -- le cas fondateur : l'override nomme la reserve de PERSONA,
    et dit que le Concern du mainteneur attend son arbitrage. La reserve
    USER ne doit pas etre scopee par la mention de persona."""
    ctx = _contexte()
    assert nit_classify.override_scopes_reserve(
        ctx, OVERRIDE_27153, "jsboige", CONCERN_USER_27153) is False
    # La reserve de persona, elle, reste levee.
    assert nit_classify.override_scopes_reserve(
        ctx, OVERRIDE_27153, "clusterManager-Myia",
        RESERVE_PERSONA_27153) is True


# ---------------------------------------------------------------------------
# 4. Le couplage avec l'organe
# ---------------------------------------------------------------------------


def test_l_organe_delegue_au_module_neuf(monkeypatch):
    """L'organe appelle BIEN la decision du module (le module n'est pas un
    code mort) : la fonction du module est interceptee, et l'appel est
    visible."""
    appels: list = []
    original = nit_classify.classify

    def spy(ctx, auteur, corps):
        appels.append((auteur, corps))
        return original(ctx, auteur, corps)

    monkeypatch.setattr(organe.nit_classify, "classify", spy)
    assert organe.classify("jsboige", NIT_VOIX_NUE) == "HUMAN"
    assert appels, "l'organe n'a pas appele la decision du module"


def test_le_contexte_est_relu_a_chaque_appel(monkeypatch):
    """Le contexte est CONSTRUIT a chaque appel : les collaborateurs sont
    relus dans les globales de l'organe au moment de la construction. Un
    monkeypatch du collaborateur passe donc jusqu'a la decision."""
    vues: list = []

    def faux_has_live_marker(corps, marqueurs):
        vues.append(marqueurs)
        return False

    # Sans le patch, la review Hermes porte une reserve VIVANTE.
    assert organe.classify("jsboige", HERMES_RESERVE) == "BOT-CONCERN"
    monkeypatch.setattr(organe, "has_live_marker", faux_has_live_marker)
    # Avec le patch, le collaborateur monkeypatche est VU par la decision :
    # plus aucune reserve n'est vivante, et le classement change.
    assert organe.classify("jsboige", HERMES_RESERVE) is None
    assert vues, "le collaborateur monkeypatche n'a pas ete appele"
    # Les familles de marqueurs sont LUES DANS LES GLOBALES de l'organe :
    # le module ne possesses pas sa propre copie du vocabulaire.
    assert organe.CONCERN_MARKERS in vues, (
        "le vocabulaire des concerns n'a pas ete relu dans l'organe")
    assert organe.POSITIVE_MARKERS in vues, (
        "le vocabulaire des approbations n'a pas ete relu dans l'organe")


def test_le_patch_de_classify_atteint_l_analyse(monkeypatch):
    """Un monkeypatch de `mod.classify` (le canal de l'organe) atteint la
    decision d'analyse : la couche de decision lit l'organe, pas le
    module."""
    def faux_classify(auteur, corps):
        return "BOT-CONCERN" if "BLOCK" in corps else None

    monkeypatch.setattr(organe, "classify", faux_classify)
    pr = {
        "number": 4242,
        "title": "PR de test",
        "body": "",
        "author": {"login": "jsboige"},
        "comments": [{"author": {"login": "clusterManager-Myia"},
                      "createdAt": "2026-09-05T09:00:00Z",
                      "body": "BLOCK : un blocage emit"}],
        "reviews": [],
        "commits": [{"committedDate": "2026-09-05T19:00:00Z"}],
    }
    resultat = organe.analyse(pr, [], organe.ts("2026-09-05T20:00:00Z"))
    assert resultat["blocked"] is True
    assert resultat["blocking"][0]["kind"] == "BOT-CONCERN"


def test_deux_organes_ne_se_croisent_pas():
    """Deux instances de l'organe chargees dans un meme processus ne se
    croisent pas : chacune lit SES globales."""
    spec2 = importlib.util.spec_from_file_location(
        "check_unaddressed_nits_t7_81_bis", ORGAN_PATH)
    autre = importlib.util.module_from_spec(spec2)
    sys.modules[spec2.name] = autre
    spec2.loader.exec_module(autre)

    ctx1 = organe._contexte_classify()
    ctx2 = autre._contexte_classify()
    assert ctx1 is not ctx2
    assert ctx1.strip_quoted is not ctx2.strip_quoted
    assert ctx1.bot_logins == ctx2.bot_logins
