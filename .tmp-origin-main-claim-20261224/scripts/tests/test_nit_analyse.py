"""Tests du module NEUF `scripts/ci/nit_analyse.py` (#26364, T7).

Ce que ce module est : la DECISION d'analyse des reserves de B.0, sortie
de l'organe `scripts/check_unaddressed_nits.py`. L'organe garde ce qui
parle au monde ; le module ne decide que.

Trois contrats sont verifies ici.

1. **La PURETE, sur l'arbre syntaxique.** Le module ne doit lire aucun
   fichier, aucun reseau, aucune horloge, aucun journal, et n'importre
   jamais l'organe. La preuve est faite sur l'AST du fichier du module.

2. **La decision.** Sur des FIXTURES (payloads de PR figes, aucun reseau),
   le module rend les memes signaux, levees, formes de verdict, overrides
   ignores et non-evalues que rendait l'organe avant l'extraction.

3. **Le couplage.** L'organe construit le contexte a chaque analyse : les
   collaborateurs sont relus dans ses globales AU MOMENT de la construction,
   donc un monkeypatch (`mod.classify`) passe jusqu'a la decision.
"""
from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
MODULE_PATH = HERE.parent / "ci" / "nit_analyse.py"
ORGAN_PATH = HERE.parent / "check_unaddressed_nits.py"

#: Le module est charge par chemin (comme les modules de `scripts/ci/`).
spec = importlib.util.spec_from_file_location(
    "nit_analyse_test", MODULE_PATH)
nit_analyse = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = nit_analyse
spec.loader.exec_module(nit_analyse)

spec_organe = importlib.util.spec_from_file_location(
    "check_unaddressed_nits_t7_61", ORGAN_PATH)
organe = importlib.util.module_from_spec(spec_organe)
sys.modules[spec_organe.name] = organe
spec_organe.loader.exec_module(organe)

ARBRE = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))

#: Les seules bibliotheques que le module a le droit d'importer : la
#: bibliotheque standard, et pure (`datetime` n'est lu que comme type :
#: l'horloge est prouvee absente par un test dedie).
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
# Les fixtures
# ---------------------------------------------------------------------------

JOUR = "2026-09-05"


def at(heure: int, jour: str = JOUR) -> str:
    return f"{jour}T{heure:02d}:00:00Z"


def commentaire(login: str, heure: int, corps: str,
                jour: str = JOUR) -> dict:
    return {"author": {"login": login}, "createdAt": at(heure, jour),
            "body": corps}


def review(login: str, heure: int, corps: str, etat: str = "COMMENTED",
           jour: str = JOUR) -> dict:
    return {"author": {"login": login}, "submittedAt": at(heure, jour),
            "body": corps, "state": etat}


def pr(comments=(), reviews=(), author: str = "jsboige", body: str = "",
       numero: int = 4242) -> dict:
    """Une PR comme `gh pr view --json` la rend."""
    return {
        "number": numero,
        "title": "PR de test",
        "body": body,
        "author": {"login": author},
        "comments": list(comments),
        "reviews": list(reviews),
        "commits": [{"committedDate": at(19), "sha": "a" * 40}],
    }


#: La reserve user en voix nue (CRLF : redigee dans l'UI web).
NIT_VOIX_NUE = ("Attention 2 nits:\r\n"
                "- il va falloir splitter\r\n"
                "- l'attribution est fausse")
#: La reserve d'un tiers, elle aussi en CRLF.
NIT_TIERS = "Reserve de revue externe\r\n- le calcul ne converge pas"
#: La levee explicite, portee par une phrase.
LEVEE = "Je leve ma reserve."


class FausseIssue:
    """Une issue de suivi, pour les tests de la voie 3 (#13495)."""

    def __init__(self, title: str = "", body: str = "",
                 created_at=None, is_open: bool = True):
        self.title = title
        self.body = body
        self.created_at = created_at
        self.is_open = is_open


def _jamais_leve(*_args, **_kwargs) -> bool:
    """Un `lift_eligible` qui refuse tout (la reserve survit)."""
    return False


def _toujours_leve(*_args, **_kwargs) -> bool:
    """Un `lift_eligible` qui accepte tout."""
    return True


def _contexte(pr_data=None, explicit_lifts=(), followup_lifts=(),
              cutoff=None, dismissed_improperly=None,
              lift_eligible=None) -> nit_analyse.Contexte:
    """Le contexte reel de l'organe, pour une PR de fixture."""
    pr_data = pr_data if pr_data is not None else pr()
    return organe._contexte_analyse(
        organe._author_login(pr_data),
        pr_data.get("number"),
        cutoff if cutoff is not None else organe.ts(at(20)),
        organe.ts(at(19)),
        pr_data,
        list(explicit_lifts),
        list(followup_lifts),
        dismissed_improperly,
        lift_eligible if lift_eligible is not None else _jamais_leve)


def _signaux(pr_data, **kwargs):
    return nit_analyse.collect_signals(_contexte(pr_data, **kwargs))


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
    """Ni horloge, ni hasard : une decision de levee ne peut pas dependre
    du moment ou du tirage.

    `datetime` n'est importe que comme TYPE (`cutoff`, `last_commit`) :
    le module ne doit jamais APPELER une lecture d'heure. La preuve est
    faite sur l'AST -- chaque appel est regarde par son attribut final.
    """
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


def test_le_module_ne_demontre_pas_etat_global_mutable():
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
    dependance est la bibliotheque standard. Il est donc testable seul, sans
    charger l'organe."""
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
    ctx = _contexte(pr(comments=[commentaire("jsboige", 9, NIT_VOIX_NUE)]))
    avant = dict(ctx.__dict__)
    premier = nit_analyse.collect_signals(ctx)
    second = nit_analyse.collect_signals(ctx)
    assert premier == second
    assert dict(ctx.__dict__) == avant, "le module a modifie son contexte"


# ---------------------------------------------------------------------------
# 2. La decision : les SIGNaux
# ---------------------------------------------------------------------------


def test_un_commentaire_avec_prose_crlf_est_un_signal():
    """La reserve user en voix nue (CRLF) est un signal HUMAN."""
    signaux = _signaux(pr(comments=[commentaire("jsboige", 9, NIT_VOIX_NUE)]))
    assert len(signaux) == 1
    quand, nature, auteur, corps, source = signaux[0]
    assert nature == "HUMAN"
    assert auteur == "jsboige"
    assert source == "comment"
    assert corps == NIT_VOIX_NUE
    assert quand == organe.ts(at(9))


def test_un_commentaire_sans_prose_ne_produit_pas_de_signal():
    """Un commentaire muet (ni reserve, ni levee) ne produit aucun signal."""
    signaux = _signaux(pr(comments=[commentaire("jsboige", 9, "Merci !")]))
    assert signaux == []


def test_une_review_changes_requested_produit_un_signal_bot_concern():
    """Un `CHANGES_REQUESTED` sans marqueur de verdict est un signal
    `BOT-CONCERN` (#11677)."""
    signaux = _signaux(pr(reviews=[review("alice", 9, "Reserve de revue externe",
                                         etat="CHANGES_REQUESTED")]))
    assert len(signaux) == 1
    assert signaux[0][1] == "BOT-CONCERN"
    assert signaux[0][4] == "review:CHANGES_REQUESTED"


def test_une_dismissal_legitime_est_ignoree():
    """#13685 -- une dismissal LEGITIME (l'emetteur retire lui-meme sa
    review) retire la reserve : aucun signal."""
    signaux = _signaux(pr(reviews=[review("alice", 9, "Reserve de revue externe",
                                         etat="DISMISSED")]))
    assert signaux == []


def test_une_dismissal_illegale_est_reprise_comme_changes_requested():
    """#13685 -- une review dismissee par un tiers SURVIT : le signal
    existe, et reprend son etat d'origine (`CHANGES_REQUESTED`)."""
    signaux = _signaux(pr(reviews=[review("alice", 9, "Reserve de revue externe",
                                         etat="DISMISSED")]),
                       dismissed_improperly=("alice",))
    assert len(signaux) == 1
    assert signaux[0][4] == "review:CHANGES_REQUESTED"


def test_une_review_approved_ne_produit_pas_de_signal():
    """#11677 -- l'etat natif `APPROVED` confirme l'extinction : aucun
    signal."""
    signaux = _signaux(pr(reviews=[review("alice", 9, "RAS, c'est traite.",
                                         etat="APPROVED")]))
    assert signaux == []


def test_une_review_approved_sans_reserve_n_est_pas_un_signal():
    """#11677 -- l'etat natif `APPROVED` temoigne qu'aucune reserve n'est
    posee : le corps se contente de mentionner une reserve, il ne l'emet
    pas."""
    signaux = _signaux(pr(reviews=[review("alice", 9, NIT_TIERS, etat="APPROVED")]))
    assert signaux == []


def test_une_review_approved_qui_reserve_garde_sa_nature():
    """#24141 -- l'etat natif ne decide pas de tout : une review
    `APPROVED` qui porte une trace EXPLICITE de reserve garde sa
    nature."""
    corps = ("Attention 2 nits:\r\n"
             "- il va faut splitter\r\n"
             "- avec 1 reserve restante")
    signaux = _signaux(pr(reviews=[review("alice", 9, corps,
                                         etat="APPROVED")]))
    assert len(signaux) == 1
    assert signaux[0][1] == "HUMAN"


def test_une_review_de_persona_en_prose_est_promue_en_bot_concern():
    """#14503 -- une reserve de persona enoncee en prose, posterieure au
    dernier commit, sans levee vivante, est promue en `BOT-CONCERN`."""
    corps = "[Hermes] 3 defauts constates en execution reelle."
    signaux = _signaux(pr(reviews=[review("clusterManager-Myia", 20, corps)]))
    assert len(signaux) == 1
    assert signaux[0][1] == "BOT-CONCERN"


# ---------------------------------------------------------------------------
# 3. La decision : les re-reviews APPROVED
# ---------------------------------------------------------------------------


def test_les_re_reviews_approved_des_humains_sont_retenues():
    """Une re-review APPROVED d'un humain est retenue, avec son heure et son
    corps."""
    ctx = _contexte(pr(reviews=[review("alice", 11, "RAS, c'est traite.",
                                       etat="APPROVED")]))
    retenues = nit_analyse.collect_approved_rereviews(ctx)
    assert len(retenues) == 1
    assert retenues[0][1] == "alice"
    assert retenues[0][2] == "RAS, c'est traite."


def test_une_re_review_approved_de_bot_est_ecartee():
    """#1958 -- l'agent d'exclusion `can_lift` ne s'applique pas a un state
    APPROVED, mais un bot n'est pas un relecteur."""
    ctx = _contexte(pr(reviews=[review("github-actions", 11, "OK",
                                       etat="APPROVED")]))
    assert nit_analyse.collect_approved_rereviews(ctx) == []


def test_une_re_review_approved_sans_horodatage_est_ecartee():
    """Une review APPROVED sans horodatage n'est pas une re-review."""
    ctx = _contexte(pr(reviews=[{"author": {"login": "alice"},
                                 "body": "RAS", "state": "APPROVED"}]))
    assert nit_analyse.collect_approved_rereviews(ctx) == []


def test_une_re_review_approved_commented_est_ecartee():
    """Seul `APPROVED` compte : une re-review COMMENTED qui re-emet une
    reserve ne doit rien eteindre (#2298)."""
    ctx = _contexte(pr(reviews=[review("alice", 11, "NOT FIXED")]))
    assert nit_analyse.collect_approved_rereviews(ctx) == []


# ---------------------------------------------------------------------------
# 4. La decision : la levee par re-review APPROVED
# ---------------------------------------------------------------------------


def _approuvee(login: str, heure: int, corps: str = "RAS") -> tuple:
    return (organe.ts(at(heure)), login, corps)


def test_une_approbation_d_un_tiers_qui_nomme_la_reserve_leve():
    """#13399 -- un tiers qui approuve en nommant la reserve la leve."""
    ctx = _contexte()
    leve = nit_analyse.approved_lifts_reserve(
        ctx, [_approuvee("bob", 11, "RAS, la reserve de alice est traitee")],
        "alice", organe.ts(at(9)))
    assert leve is True


def test_une_approbation_generique_ne_leve_rien():
    """Une APPROVED completement generique ne leve rien -- sinon toute
    approbation eteindrait toutes les reserves de la PR."""
    ctx = _contexte()
    leve = nit_analyse.approved_lifts_reserve(
        ctx, [_approuvee("bob", 11, "RAS")], "alice", organe.ts(at(9)))
    assert leve is False


def test_une_re_review_de_l_auteur_de_la_reserve_leve():
    """La re-review APPROVED de l'auteur de la reserve la leve (l'auteur de
    la reserve n'est pas l'auteur de la PR)."""
    ctx = _contexte()
    leve = nit_analyse.approved_lifts_reserve(
        ctx, [_approuvee("alice", 11)], "alice", organe.ts(at(9)))
    assert leve is True


def test_une_auto_approbation_ne_leve_rien():
    """#12319 -- l'auteur de la reserve est aussi l'auteur de la PR : son
    approbation est une auto-approbation, elle ne leve rien."""
    ctx = _contexte()
    leve = nit_analyse.approved_lifts_reserve(
        ctx, [_approuvee("jsboige", 11)], "jsboige", organe.ts(at(9)))
    assert leve is False


def test_une_approbation_anterieure_a_la_reserve_ne_leve_rien():
    """La re-review doit etre POSTERIEURE a la reserve."""
    ctx = _contexte()
    leve = nit_analyse.approved_lifts_reserve(
        ctx, [_approuvee("bob", 8, "la reserve de alice est traitee")],
        "alice", organe.ts(at(9)))
    assert leve is False


# ---------------------------------------------------------------------------
# 5. La decision : la levee par phrase, et les bornes
# ---------------------------------------------------------------------------


def test_une_reserve_sans_levee_survit():
    """Aucune levee : la reserve SURVIT."""
    ctx = _contexte()
    levee = nit_analyse.reserve_levee(ctx, [], organe.ts(at(9)), "HUMAN", "alice", NIT_TIERS, "comment")
    assert levee is False


def test_une_levee_posterieure_au_cutoff_ne_leve_rien():
    """Une levee posterieure au cutoff ne leve pas la reserve."""
    ctx = _contexte(explicit_lifts=[(organe.ts(at(23)), "jsboige", LEVEE)])
    levee = nit_analyse.reserve_levee(ctx, [], organe.ts(at(9)), "HUMAN", "alice", NIT_TIERS, "comment")
    assert levee is False


def test_une_levee_avant_la_reserve_ne_leve_rien():
    """Une levee anterieure a la reserve ne la leve pas."""
    ctx = _contexte(explicit_lifts=[(organe.ts(at(8)), "jsboige", LEVEE)])
    levee = nit_analyse.reserve_levee(ctx, [], organe.ts(at(9)), "HUMAN", "alice", NIT_TIERS, "comment")
    assert levee is False


def test_un_blocage_ne_se_leve_pas_par_l_auteur_de_la_pr():
    """#13083 -- un blocage ne se leve ni par l'auteur de la PR, ni par un
    compte qui est a la fois auteur de la PR et emetteur du blocage."""
    ctx = _contexte(explicit_lifts=[(organe.ts(at(11)), "jsboige", LEVEE)],
                    lift_eligible=_toujours_leve)
    levee = nit_analyse.reserve_levee(ctx, [], organe.ts(at(9)), "BLOCK", "alice", NIT_TIERS, "comment")
    assert levee is False


def test_un_override_leve_un_blocage_pose_par_l_auteur_de_la_pr():
    """L'arbitrage ecrit `[OVERRIDE] lane` est le seul echappement de la
    borne d'auteur du blocage (#11639)."""
    ctx = _contexte(explicit_lifts=[
        (organe.ts(at(11)), "jsboige",
         "[OVERRIDE] lane myia-po-2024:CoursIA\n" + LEVEE)],
        lift_eligible=_toujours_leve)
    levee = nit_analyse.reserve_levee(ctx, [], organe.ts(at(9)), "BLOCK", "alice", NIT_TIERS, "comment")
    assert levee is True


def test_une_reserve_postee_apres_le_cutoff_ne_survit_pas():
    """Le cutoff borne la lecture : une reserve posee apres le merge n'est
    pas une reserve de ce merge."""
    ctx = _contexte()
    signaux = nit_analyse.collect_signals(
        _contexte(pr(comments=[commentaire("jsboige", 23, NIT_VOIX_NUE)])))
    assert signaux, "la fixture doit produire un signal"
    survivants, _corps = nit_analyse.decide_reserves(ctx, signaux, [])
    assert survivants == []


def test_le_decide_reserves_rend_les_reserves_survives_et_leurs_corps():
    """#27873 -- le second rendu est le CORPS des reserves survivantes, par
    auteur : c'est lui que lit la discrimination du scope d'override."""
    ctx = _contexte()
    signaux = nit_analyse.collect_signals(_contexte(
        pr(comments=[commentaire("alice", 9, NIT_TIERS),
                     commentaire("bob", 10, NIT_VOIX_NUE)])))
    survivants, corps = nit_analyse.decide_reserves(ctx, signaux, [])
    assert [s[2] for s in survivants] == ["alice", "bob"]
    assert corps["alice"] == NIT_TIERS
    assert corps["bob"] == NIT_VOIX_NUE


# ---------------------------------------------------------------------------
# 6. La decision : la FORME du verdict
# ---------------------------------------------------------------------------


def test_la_forme_d_une_entree_de_blocking():
    """La forme du verdict : les cles, leur contenu, et le push posterieur
    reports comme contexte (jamais comme levee)."""
    ctx = _contexte(cutoff=organe.ts(at(23)))
    entree = nit_analyse.entree_reserve(
        ctx, organe.ts(at(21)), "HUMAN", "alice", NIT_TIERS, "comment")
    assert set(entree) == {"kind", "author", "src", "channel", "at", "gap_hours", "code_pushed_after", "excerpt"}
    assert entree["kind"] == "HUMAN"
    assert entree["author"] == "alice"
    assert entree["src"] == "comment"
    assert entree["channel"] == "comment"
    assert entree["at"] == "2026-09-05T21:00:00+00:00"
    assert entree["gap_hours"] == 2.0
    assert entree["code_pushed_after"] is False
    assert entree["excerpt"] == " ".join(NIT_TIERS.split())


def test_le_push_posterieur_est_reporte_comme_contexte():
    """Un commit pousse apres la reserve ne la leve pas : il est REPORTE
    comme contexte."""
    ctx = _contexte()
    entree = nit_analyse.entree_reserve(
        ctx, organe.ts(at(10)), "HUMAN", "alice", NIT_TIERS, "comment")
    assert entree["code_pushed_after"] is True


def test_le_canal_d_une_review_est_dit_review():
    """La source dit la surface : `review:*` donne le canal `review`."""
    ctx = _contexte()
    entree = nit_analyse.entree_reserve(
        ctx, organe.ts(at(9)), "BOT-CONCERN", "alice", NIT_TIERS,
        "review:CHANGES_REQUESTED")
    assert entree["channel"] == "review"


# ---------------------------------------------------------------------------
# 7. La decision : les overrides ignores
# ---------------------------------------------------------------------------


def test_un_override_par_un_compte_non_autorise_est_nomme():
    """#13316 -- un override ecarte pour cause d'auteur doit etre NOMME."""
    ctx = _contexte()
    levs = [(organe.ts(at(11)), "alice",
             "[OVERRIDE] lane myia-po-2024:CoursIA\n" + LEVEE)]
    notes = nit_analyse.ignored_overrides(ctx, [], levs, [], {})
    assert len(notes) == 1
    assert notes[0]["author"] == "alice"
    assert "#13316" in notes[0]["why"]


def test_un_override_par_l_auteur_de_la_pr_est_nomme():
    """#13495 -- la trappe coordinateur ne s'ouvre pas pour l'auteur de la
    PR : l'ignore est nomme."""
    ctx = _contexte(pr(author="myia-ai-01"))
    levs = [(organe.ts(at(11)), "myia-ai-01",
             "[OVERRIDE] lane myia-po-2024:CoursIA\n" + LEVEE)]
    notes = nit_analyse.ignored_overrides(ctx, [], levs, [], {})
    assert len(notes) == 1
    assert "#13495" in notes[0]["why"]


def test_un_override_qui_nomme_la_reserve_ne_produit_pas_de_note():
    """#14216 -- un override qui nomme la reserve ne laisse rien survivre :
    aucune note."""
    ctx = _contexte()
    levs = [(organe.ts(at(11)), "myia-ai-01",
             "[OVERRIDE] lane myia-po-2024:CoursIA\n"
             "Je leve aussi la reserve de alice.")]
    bloquant = [{"author": "alice"}]
    signaux = [(organe.ts(at(9)), "HUMAN", "alice", NIT_TIERS, "comment")]
    notes = nit_analyse.ignored_overrides(
        ctx, signaux, levs, bloquant, {"alice": NIT_TIERS})
    assert notes == []


def test_un_override_adjoint_qui_laisse_survivre_une_reserve_est_nomme():
    """Q185 -- la voix adjointe qui laisse survivre une reserve est nommee
    avec sa cause."""
    ctx = _contexte()
    levs = [(organe.ts(at(11)), "coursia-lane-po-2025[bot]",
             "[OVERRIDE] lane myia-po-2025:CoursIA-2\n" + LEVEE)]
    bloquant = [{"author": "alice"}]
    notes = nit_analyse.ignored_overrides(ctx, [], levs, bloquant, {})
    assert len(notes) == 1
    assert "Q185" in notes[0]["why"]


# ---------------------------------------------------------------------------
# 8. La decision : ce que l'organe n'a pas evalue
# ---------------------------------------------------------------------------


def test_un_commentaire_one_liner_est_non_evalue():
    """#13512 -- un commentaire d'UNE SEULE LIGNE ne porte pas le CRLF de
    l'UI web : il tombe en `None` et doit etre montre."""
    ctx = _contexte(pr(comments=[commentaire("jsboige", 9, "il faut splitter")]))
    a_lire, total, _avertissements = nit_analyse.non_evalues(ctx, [])
    assert total == 1
    assert len(a_lire) == 1
    assert a_lire[0]["author"] == "jsboige"
    assert a_lire[0]["body"] == "il faut splitter"


def test_un_commentaire_de_bot_n_est_pas_non_evalue():
    """Un bot n'est pas un auteur a relire."""
    ctx = _contexte(pr(comments=[commentaire("github-actions", 9,
                                             "Golden set: 0 diff.")]))
    _a_lire, total, _avertissements = nit_analyse.non_evalues(ctx, [])
    assert total == 0


def test_un_commentaire_classe_n_est_pas_non_evalue():
    """Un commentaire deja lu comme reserve n'est pas un non-evalue."""
    ctx = _contexte(pr(comments=[commentaire("jsboige", 9, NIT_VOIX_NUE)]))
    _a_lire, total, _avertissements = nit_analyse.non_evalues(ctx, [])
    assert total == 0


def test_un_diff_colle_donne_un_avertissement():
    """#30341/#30346 -- un diff colle n'est pas une phrase de levee :
    avertissement SEUL, ni `blocked`, ni le rc."""
    corps = ("il faut splitter\n\n"
             "```diff\n"
             "diff --git a/x.py b/x.py\n"
             "--- a/x.py\n"
             "+++ b/x.py\n"
             "```\n")
    ctx = _contexte(pr(comments=[commentaire("jsboige", 9, corps)]))
    _a_lire, total, avertissements = nit_analyse.non_evalues(ctx, [])
    assert total == 1
    assert len(avertissements) == 1
    assert avertissements[0]["files"] == ["x.py"]


def test_ce_qui_suit_le_dernier_commit_est_montre_avec_la_queue():
    """#13779 -- les deux mecanismes COMPOSENT : tout ce qui suit le dernier
    commit, PLUS la queue des anterieurs (les trois derniers). L'ordre
    reste chronologique."""
    ctx = _contexte(pr(comments=[
        commentaire("jsboige", 9, "ancien un"),
        commentaire("jsboige", 10, "ancien deux"),
        commentaire("jsboige", 11, "ancien trois"),
        commentaire("jsboige", 12, "ancien quatre"),
        commentaire("jsboige", 21, "recent un"),
        commentaire("jsboige", 22, "recent deux"),
    ]), cutoff=organe.ts(at(23)))
    a_lire, total, _avertissements = nit_analyse.non_evalues(ctx, [])
    assert total == 6
    assert [u["body"] for u in a_lire] == ["ancien deux", "ancien trois",
                                           "ancien quatre", "recent un",
                                           "recent deux"]


# ---------------------------------------------------------------------------
# 9. Le couplage avec l'organe
# ---------------------------------------------------------------------------


def test_l_organe_delegue_au_module_neuf(monkeypatch):
    """L'organe appelle BIEN la decision du module (le module n'est pas un
    code mort) : la fonction du module est interceptee, et l'appel est
    visible."""
    appels: list = []
    original = nit_analyse.decide_reserves

    def spy(ctx, signals, approved_rereviews):
        appels.append(len(signals))
        return original(ctx, signals, approved_rereviews)

    monkeypatch.setattr(organe.nit_analyse, "decide_reserves", spy)
    donnees = pr(comments=[commentaire("jsboige", 9, NIT_VOIX_NUE)])
    resultat = organe.analyse(donnees, [], organe.ts(at(20)))
    assert appels, "l'organe n'a pas appele la decision du module"
    assert resultat["blocked"] is True
    assert resultat["blocking"][0]["author"] == "jsboige"


def test_le_contexte_est_relu_a_chaque_analyse(monkeypatch):
    """Le contexte est CONSTRUIT a chaque analyse : les collaborateurs sont
    relus dans les globales de l'organe au moment de la construction. Un
    monkeypatch du collaborateur passe donc jusqu'a la decision."""
    vues: list = []

    def faux_classify(login, body):
        vues.append(body)
        return None

    monkeypatch.setattr(organe, "classify", faux_classify)
    donnees = pr(comments=[commentaire("jsboige", 9, NIT_VOIX_NUE)])
    resultat = organe.analyse(donnees, [], organe.ts(at(20)))
    assert vues, "le collaborateur monkeypatche n'a pas ete appele"
    assert resultat["blocking"] == []


def test_l_organe_rend_le_meme_verdict_que_le_module():
    """Le contrat observable : l'organe rend ce que le module decide.

    Le module est appele sur les memes signaux, et l'entree de `blocking`
    de l'organe est celle que le module rend.
    """
    donnees = pr(comments=[commentaire("alice", 9, NIT_TIERS),
                           commentaire("jsboige", 11, LEVEE)])
    resultat = organe.analyse(donnees, [], organe.ts(at(20)))
    ctx = _contexte(donnees)
    signaux = nit_analyse.collect_signals(ctx)
    survivants, _corps = nit_analyse.decide_reserves(ctx, signaux, [])
    for (quand, nature, auteur, corps, source), entree in zip(
            survivants, resultat["blocking"]):
        attendu = nit_analyse.entree_reserve(
            ctx, quand, nature, auteur, corps, source)
        for cle, valeur in attendu.items():
            assert entree[cle] == valeur, cle
