#!/usr/bin/env python3
"""Tests du module NEUF `scripts/ci/issue_concerns_analyse.py` (#26364, T7).

Ce que ce module est : la COUCHE D'ANALYSE des commentaires de l'organe
`scripts/ci/check_issue_concerns.py`. L'organe garde ce qui parle au monde
(les lectures `gh`, le cache local, le rendu, le journal, les codes de
sortie) ; le module ne DECIDE que.

Quatre contrats sont verifies ici.

1. **La PURETE, sur l'arbre syntaxique** : ni fichier, ni reseau, ni
   horloge, ni journal, et JAMAIS d'import de l'organe ; un **temoin
   negatif** (des copies SABOTEES) verifie que le controle mord.
2. **La DECISION** : sur des FIXTURES (des fils figes, aucun reseau), le
   module rend les memes statuts, preuves, ecarts publies et rapport que
   rendait l'organe avant l'extraction.
3. **Le COUPLAGE** : l'organe RELIT chaque symbole depuis le module (une
   seule definition, deux consommateurs) et garde son nom d'espace.
4. **La LECTURE de la recherche** : la forme de la requete GraphQL et la
   lecture des noeuds sont pures, donc testees ici, sans reseau.
"""
from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CI = HERE.parent / "ci"
MODULE_PATH = CI / "issue_concerns_analyse.py"
ORGAN_PATH = CI / "check_issue_concerns.py"

#: Le module est charge depuis son dossier (`scripts/ci/` n'est pas un paquet
#: importable) : l'organe et les tests partagent le MEME objet, donc les
#: memes classes -- une copie aurait deux `Comment` distincts.
if str(CI) not in sys.path:
    sys.path.insert(0, str(CI))

import issue_concerns_analyse as module  # noqa: E402

_spec = importlib.util.spec_from_file_location(
    "check_issue_concerns_t7_92", ORGAN_PATH)
organe = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = organe
_spec.loader.exec_module(organe)

SOURCE = MODULE_PATH.read_text(encoding="utf-8")
ARBRE = ast.parse(SOURCE)

#: Les seules bibliotheques que le module a le droit d'importer : la
#: bibliotheque standard, et pure (`datetime` n'est lu que comme TYPE et
#: comme parseur de date -- l'horloge est prouvee absente par un test dedie).
BIBLIOTHEQUES_PURES = {"__future__", "re", "dataclasses", "datetime"}
#: Les appels qui touchent au monde.
APPELS_INTERDITS = {
    "open", "print", "input", "exec", "eval", "compile", "__import__",
    "breakpoint", "globals", "locals", "vars", "help", "exit", "quit"}
#: Les racines d'attribut qui donnent acces au monde.
RACINES_INTERDITES = {
    "os", "sys", "subprocess", "socket", "time", "random", "logging", "urllib",
    "requests", "httpx", "pathlib", "shutil", "tempfile", "io", "asyncio",
    "threading", "multiprocessing", "pickle", "sqlite3", "platform", "getpass",
    "webbrowser", "ssl", "secrets", "uuid", "importlib"}
#: Les lectures d'horloge, par leur nom d'attribut ou de fonction.
HORLOGE = {
    "now", "today", "utcnow", "fromtimestamp", "time", "monotonic",
    "perf_counter", "gmtime", "localtime", "strftime"}
#: Les modules de `scripts/ci/` dont le module NEUF ne doit dependre d'aucun.
MODULES_CI = {
    "check_issue_concerns", "gh_app_failover", "gh_etag", "nit_analyse",
    "nit_markers", "gh_identity", "gh_payload_cache", "b0_funnel"}
#: Les methodes qui MUTENT un conteneur.
MUTANTES = {
    "append", "extend", "insert", "pop", "remove", "clear", "sort", "reverse",
    "update", "setdefault"}


# --- 1. La PURETE, prouvee sur l'arbre syntaxique du module ---


def _imports(arbre: ast.AST) -> list[tuple[str, int]]:
    """Les imports du module : (nom racine, niveau relatif)."""
    trouve = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                trouve.append((alias.name.split(".")[0], 0))
        elif isinstance(noeud, ast.ImportFrom):
            trouve.append(((noeud.module or "").split(".")[0], noeud.level or 0))
    return trouve


def _noms_appeles(arbre: ast.AST) -> set[str]:
    return {
        noeud.func.id
        for noeud in ast.walk(arbre)
        if isinstance(noeud, ast.Call) and isinstance(noeud.func, ast.Name)}


def _attributs_sur_racines_importees(arbre: ast.AST) -> set[str]:
    """Les racines NOMMEEES par un import ET utilisees comme attribut : c'est
    le seul acces possible a une racine interdite (une variable locale n'est
    pas une racine)."""
    racines = set()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racines.add(alias.name.split(".")[0])
        elif isinstance(noeud, ast.ImportFrom):
            racines.add((noeud.module or "").split(".")[0])
    return {
        noeud.value.id
        for noeud in ast.walk(arbre)
        if isinstance(noeud, ast.Attribute)
        and isinstance(noeud.value, ast.Name)
        and noeud.value.id in racines}


def _mutations_de_globaux(arbre: ast.AST) -> list[str]:
    """Les conteneurs globaux que le module MODIFIE.

    Un etat global qui evolue rendrait la decision dependante de l'ordre
    des appels : le module ne definit donc que des constantes (motifs
    compiles, chaines, tuples, tables de correspondance figees).
    """
    conteneurs = set()
    for noeud in arbre.body:
        if isinstance(noeud, ast.Assign):
            valeurs = [noeud.value]
        elif isinstance(noeud, ast.AnnAssign) and noeud.value is not None:
            valeurs = [noeud.value]
        else:
            continue
        if any(isinstance(v, (ast.List, ast.Dict, ast.Set)) for v in valeurs):
            conteneurs.update(
                c.id for c in noeud.targets if isinstance(c, ast.Name))
    mutations = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.AugAssign) and isinstance(noeud.target, ast.Name):
            if noeud.target.id in conteneurs:
                mutations.append(f"{noeud.target.id} (augmentation)")
        elif isinstance(noeud, ast.Assign):
            for cible in noeud.targets:
                if (isinstance(cible, ast.Subscript)
                        and isinstance(cible.value, ast.Name)
                        and cible.value.id in conteneurs):
                    mutations.append(f"{cible.value.id} (element)")
        elif isinstance(noeud, ast.Call) and isinstance(noeud.func, ast.Attribute):
            if (isinstance(noeud.func.value, ast.Name)
                    and noeud.func.value.id in conteneurs
                    and noeud.func.attr in MUTANTES):
                mutations.append(f"{noeud.func.value.id} ({noeud.func.attr})")
    return sorted(set(mutations))


def _defauts_mutables(arbre: ast.AST) -> list[str]:
    trouves = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef)):
            defauts = list(noeud.args.defaults) + [
                d for d in noeud.args.kw_defaults if d is not None]
            for defaut in defauts:
                vide = isinstance(defaut, (ast.List, ast.Dict, ast.Set)) or (
                    isinstance(defaut, ast.Call)
                    and isinstance(defaut.func, ast.Name)
                    and defaut.func.id in ("list", "dict", "set"))
                if vide:
                    trouves.append(noeud.name)
    return trouves


def _controle_purete(arbre: ast.AST) -> list[str]:
    """Les violations de purete d'un arbre syntaxique.

    Le controle est UN SEUL : les tests et le temoin negatif l'interrogent
    tous les deux, donc un temoin qui ne mord pas ne peut pas etre lu comme
    une preuve.
    """
    violations: list[str] = []
    for nom, niveau in _imports(arbre):
        if niveau != 0:
            violations.append(f"import relatif : {nom}")
        elif nom not in BIBLIOTHEQUES_PURES:
            violations.append(f"import hors bibliotheque pure : {nom}")
        if nom == "check_issue_concerns":
            violations.append(f"import de l'organe : {nom}")
        if nom in MODULES_CI:
            violations.append(f"dependance a un module de scripts/ci : {nom}")
    for nom in sorted(_noms_appeles(arbre) & APPELS_INTERDITS):
        violations.append(f"appel interdit : {nom}")
    for nom in sorted(_attributs_sur_racines_importees(arbre) & RACINES_INTERDITES):
        violations.append(f"racine interdite utilisee : {nom}")
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            nom = noeud.func.id if isinstance(noeud.func, ast.Name) else (
                noeud.func.attr if isinstance(noeud.func, ast.Attribute) else None)
            if nom in HORLOGE:
                violations.append(f"lecture d'horloge : {nom}")
    for nom in _mutations_de_globaux(arbre):
        violations.append(f"etat global mutable : {nom}")
    for nom in _defauts_mutables(arbre):
        violations.append(f"defaut mutable : {nom}")
    return violations


def _sabotage(insertion: str) -> ast.AST:
    """L'arbre d'une copie SABOTEE du module (l'insertion remplace le premier
    `from __future__ import annotations`)."""
    source = SOURCE.replace(
        "from __future__ import annotations",
        "from __future__ import annotations" + chr(10) + insertion, 1)
    return ast.parse(source)


def test_le_module_est_pur():
    """Aucune violation de purete sur l'arbre syntaxique du module."""
    violations = _controle_purete(ARBRE)
    assert not violations, (
        "le module n'est pas pur : " + ", ".join(violations))


def test_le_temoin_negatif_de_purete_mord():
    """Le CONTROLE mord : chaque sabotage est refuse.

    Un controle de purete qui n'a jamais rien refuse ne prouve rien : chaque
    vecteur d'impurete est donc essaie sur une copie sabotee du module, et
    le controle doit la refuser (au moins une violation, qui nomme le
    vecteur).
    """
    saut = chr(10)
    vecteurs = [
        ("import os", "os"), ("import subprocess", "subprocess"),
        ("import pathlib", "pathlib"),
        ("import check_issue_concerns", "check_issue_concerns"),
        ("import nit_analyse", "nit_analyse"),
        ("def _faux_open():" + saut + "    return open('/tmp/x')", "open"),
        ("def _faux_horloge():" + saut + "    return datetime.now()", "now"),
        ("def _faux_defaut(valeur=[]):" + saut + "    return valeur", "defaut mutable"),
        ("ETAT = []" + saut + "ETAT.append(1)", "etat global mutable"),
    ]
    for insertion, attendu in vecteurs:
        violations = _controle_purete(_sabotage(insertion))
        assert violations, (
            f"le controle de purete ne mord pas sur : {insertion}")
        assert any(attendu in v for v in violations), (
            f"le sabotage {insertion} n'est pas nomme comme attendu : {violations}")


def test_le_module_n_importe_jamais_l_organe():
    """Le module NE doit JAMAIS importer l'organe : le cycle serait oriente
    vers l'organe, et le module ne serait plus testable seul."""
    for noeud in ast.walk(ARBRE):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_issue_concerns" not in alias.name, (
                    f"le module importe l'organe : {alias.name}")
        if isinstance(noeud, ast.ImportFrom):
            assert "check_issue_concerns" not in (noeud.module or ""), (
                f"le module importe l'organe : {noeud.module}")


def test_le_module_ne_depend_d_aucun_module_de_scripts_ci():
    """Le module NE depend d'aucun autre module de `scripts/ci/` : sa seule
    dependance est la bibliotheque standard. Il est donc testable seul."""
    for nom, _niveau in _imports(ARBRE):
        assert nom not in MODULES_CI, f"le module depend de {nom}"


def test_le_module_ne_touche_a_aucune_ressource_externe():
    """Ni appel d'E/S, ni racine d'attribut qui touche au monde."""
    appels = _noms_appeles(ARBRE)
    assert not (appels & APPELS_INTERDITS), (
        f"le module appelle une entree-sortie : {sorted(appels & APPELS_INTERDITS)}")
    racines = _attributs_sur_racines_importees(ARBRE)
    assert not (racines & RACINES_INTERDITES), (
        f"le module touche une racine interdite : {sorted(racines & RACINES_INTERDITES)}")


def test_le_module_ne_consulte_aucune_horloge():
    """Ni horloge, ni hasard : une decision de classement ne peut pas
    dependre du moment ou elle est prise.

    `datetime` n'est importe que comme TYPE et comme parseur de date : le
    module ne doit jamais APPELER une lecture d'heure. La preuve est faite
    sur l'AST -- chaque appel est regarde par son attribut final.
    """
    for noeud in ast.walk(ARBRE):
        if not isinstance(noeud, ast.Call):
            continue
        nom = noeud.func.id if isinstance(noeud.func, ast.Name) else (
            noeud.func.attr if isinstance(noeud.func, ast.Attribute) else None)
        assert nom not in HORLOGE, f"le module consulte l'horloge : {nom}"
    for interdit in ("datetime.now", "datetime.utcnow", "random.",
                      "time.monotonic", "perf_counter", "time.time"):
        assert interdit not in SOURCE, f"le module utilise {interdit}"


def test_le_module_ne_mute_pas_d_etat_global():
    """Le module ne MODIFIE aucun conteneur global : ses constantes sont des
    motifs compiles, des chaines, des tuples et des tables de correspondance
    figees -- un etat qui evolue rendrait la decision dependante de l'ordre
    des appels."""
    mutations = _mutations_de_globaux(ARBRE)
    assert not mutations, f"le module mute un etat global : {mutations}"
    assert not [n for n in ast.walk(ARBRE) if isinstance(n, ast.Global)], (
        "le module declare un nom global")


def test_le_module_ne_demontre_pas_de_defaut_mutable():
    """Aucun defaut mutable dans une signature (la classic Python du cache
    partage entre deux appels)."""
    defauts = _defauts_mutables(ARBRE)
    assert not defauts, f"le module a un defaut mutable : {defauts}"


def test_le_module_est_sans_effet_de_bord():
    """Deux appels identiques rendent le meme resultat, et les commentaires
    recus ne sont pas modifies (le module ne lit que ce qu'on lui donne)."""
    commentaires = [c(1, "2026-10-01T10:00:00Z", CONCERN)]
    avant = [(x.id, x.author, x.created_at, x.body) for x in commentaires]
    premier = rapport(42, commentaires)
    second = rapport(42, commentaires)
    assert premier.as_dict() == second.as_dict()
    assert [(x.id, x.author, x.created_at, x.body) for x in commentaires] == avant


# --- 2. La DECISION ---

#: L'instant du Concern cite : la reponse qui cite « 15:30Z » est la forme
#: FORTE de citation (#18601).
CONCERN_AT = "2026-10-07T15:30:59Z"
CONCERN = ("Concern: la livraison en double merite une mesure propre du cout, "
           "mesuree sur la serie entiere et pas sur un echantillon.")
CONCERN_2 = "Concern: la compilation des notebooks du pli 2 echoue sur la serie."
ACK_NU = "Concern pris en compte."
ACK_FOND = (
    "Concern pris en compte — oui, les transcripts portent plus que la premiere "
    "vague, et le grain a ete reverifie sur les trois notebooks de la serie.")
CLAIM = "[CLAIMED] lane myia-po-2024:CoursIA-2 -- pli 1 (c.125)"
REPLY_HHMM = "Elements de mesure sur la livraison en double (question du 15:30Z)."
REPLY_QUOTE = ("Sur le point remonte : la livraison en double merite une mesure "
               "propre du cout, mesuree sur la serie entiere et pas sur un echantillon.")
REMARK = "Il faut reprendre la mesure du cout sur la serie entiere, sans echantillon."
REPLY_REMARK = "Il faut reprendre la mesure du cout sur la serie entiere. C'est fait."
POST_LANE = "Grain: DEEP/research-code — la mesure du cout est faite et publiee."
RESERVE = "[Hermes] COMMENT_WITH_CONCERNS le grain n'est pas mesure."
REPLY_RESERVE = "[Hermes] COMMENT_WITH_CONCERNS le grain n'est pas mesure — leve."
EXTERNE = "Le cours ne marche pas chez moi depuis la mise a jour de mardi."
REPLY_EXTERNE = "Le cours ne marche pas chez moi depuis la mise a jour de mardi. Je regarde."
ASK = "[ASK] Quelle est la mesure du cout retenue pour ce pli ?"


def c(cid: int, created_at: str, body, author: str = "jsboige"):
    """Un commentaire, dans le modele du module."""
    return module.Comment(
        id=cid, author=author, created_at=created_at, body=body)


def rapport(numero: int, commentaires, classes=None, state: str = "open",
            closed_at=None):
    """Le rapport d'un fil, dans le modele du module."""
    return module.analyse_comments(
        numero, commentaires,
        classes if classes is not None else module.CLASSES,
        state=state, closed_at=closed_at)


def test_un_fil_vide_ne_recense_rien():
    vide = rapport(1, [])
    assert vide.concerns == [] and vide.remarks == [] and vide.reserves == []
    assert vide.externals == [] and vide.asks == [] and vide.closures == []
    assert vide.excluded == {} and vide.unresolved == []


def test_un_concern_sans_reponse_reste_non_repondu():
    constats = rapport(19898, [c(1, CONCERN_AT, CONCERN)]).concerns
    assert len(constats) == 1
    constat = constats[0]
    assert constat.status == "NON REPONDU"
    assert constat.proof is None
    assert constat.gesture_after is False


def test_un_acquittement_nu_ne_repond_pas():
    """Le plancher de substance : un accuse de reception nu n'est meme pas un
    candidat -- le Concern reste sans reponse."""
    constat = rapport(19898, [
        c(1, CONCERN_AT, CONCERN),
        c(2, "2026-10-07T16:36:24Z", ACK_NU, author="myia-ai-01")]).concerns[0]
    assert constat.status == "NON REPONDU"
    assert constat.proof is None


def test_un_acquittement_avec_fond_repond():
    """« une lane qui prend le Concern ET pose du fond y repond » (#17889)."""
    constat = rapport(19898, [
        c(1, CONCERN_AT, CONCERN),
        c(2, "2026-10-07T16:36:24Z", ACK_FOND, author="myia-ai-01")]).concerns[0]
    assert constat.status == "REPONDU"
    assert constat.proof == 2


def test_une_citation_forte_par_horodatage_ferme_le_concern():
    """#18601 : la reponse ne dit jamais « Concern » — elle cite l'heure."""
    constat = rapport(18601, [
        c(1, CONCERN_AT, CONCERN),
        c(2, "2026-10-07T16:36:24Z", REPLY_HHMM, author="myia-ai-01")]).concerns[0]
    assert constat.status == "REPONDU"
    assert constat.proof == 2


def test_une_citation_par_extrait_long_ferme_le_concern():
    constat = rapport(18602, [
        c(1, "2026-10-01T10:00:00Z", CONCERN),
        c(2, "2026-10-02T10:00:00Z", REPLY_QUOTE, author="myia-ai-01")]).concerns[0]
    assert constat.status == "REPONDU"


def test_une_citation_courte_ne_produit_pas_de_preuve():
    """La fenetre courte est un filet, pas une preuve : le candidat existe,
    la preuve n'est pas la."""
    constat = rapport(18603, [
        c(1, "2026-10-01T10:00:00Z", CONCERN),
        c(2, "2026-10-02T10:00:00Z", "c'est traite, merci.", author="myia-ai-01")
    ]).concerns[0]
    assert constat.status == "MANUAL_REVIEW"
    assert constat.proof is None


def test_un_geste_poste_apres_le_concern_le_signale():
    """Un geste ne repond pas : il laisse le Concern ouvert et leve le
    drapeau aggravant."""
    constat = rapport(19898, [
        c(1, CONCERN_AT, CONCERN),
        c(2, "2026-10-07T16:00:00Z", CLAIM, author="myia-po-2024")]).concerns[0]
    assert constat.status == "NON REPONDU"
    assert constat.gesture_after is True


def test_un_geste_entre_le_concern_et_sa_reponse_le_signale():
    """Le geste qui ne referme PAS le Concern l'aggrave : le drapeau vise
    les gestes poses apres le Concern et qui n'y repondent pas."""
    constat = rapport(19899, [
        c(1, CONCERN_AT, CONCERN),
        c(2, "2026-10-07T16:00:00Z", CLAIM, author="myia-po-2024"),
        c(3, "2026-10-07T16:36:24Z", REPLY_HHMM, author="myia-ai-01")]).concerns[0]
    assert constat.status == "REPONDU"
    assert constat.proof == 3
    assert constat.gesture_after is True  # le geste n'est pas la preuve


def test_deux_concerns_sont_independants():
    constats = rapport(19898, [
        c(1, CONCERN_AT, CONCERN),
        c(2, "2026-10-08T21:00:00Z", CONCERN_2),
        c(3, "2026-10-07T16:36:24Z", REPLY_HHMM, author="myia-ai-01")]).concerns
    assert [x.status for x in constats] == ["REPONDU", "MANUAL_REVIEW"]
    assert constats[0].proof == 3
    assert constats[1].proof is None


def test_une_remarque_du_mainteneur_est_recensee():
    constat = rapport(21092, [c(1, "2026-10-05T10:00:00Z", REMARK)]).remarks[0]
    assert constat.status == "NON REPONDU"
    assert constat.act == "directive"


def test_un_post_de_lane_est_ecarte_et_compte():
    """L'ecart est PUBLIE : un total de candidats ne doit jamais passer pour
    un recensement exhaustif du fil."""
    rendu = rapport(21093, [c(1, "2026-10-05T10:00:00Z", POST_LANE)])
    assert rendu.remarks == []
    assert rendu.excluded == {"grain-tag": 1}


def test_un_tag_de_tete_ambigu_reste_en_revue_manuelle():
    """« [NanoClaw] a raison de… » est une vraie remarque : faute de trancher,
    elle est ROUTEE en revue manuelle, jamais ecartee."""
    rendu = rapport(21094, [
        c(1, "2026-10-05T10:00:00Z", "[NanoClaw] a raison de reprendre la mesure.")])
    assert len(rendu.remarks) == 1
    assert rendu.remarks[0].status == "MANUAL_REVIEW"
    assert rendu.excluded == {}


def test_le_mot_concern_ne_ferme_pas_une_remarque():
    """Une remarque n'est pas un Concern : seule une citation FORTE la
    referme."""
    constat = rapport(21095, [
        c(1, "2026-10-05T10:00:00Z", REMARK),
        c(2, "2026-10-06T10:00:00Z", "Je note ce Concern pour la prochaine passe.")
    ]).remarks[0]
    assert constat.status == "MANUAL_REVIEW"


def test_une_remarque_repondue_par_citation_forte():
    constat = rapport(21096, [
        c(1, "2026-10-05T10:00:00Z", REMARK),
        c(2, "2026-10-06T10:00:00Z", REPLY_REMARK, author="myia-ai-01")]).remarks[0]
    assert constat.status == "REPONDU"
    assert constat.proof == 2


def test_une_reserve_de_relecteur_est_recensee():
    constat = rapport(21400, [
        c(1, "2026-10-05T10:00:00Z", RESERVE, author="Hermes")]).reserves[0]
    assert constat.marker == "COMMENT_WITH_CONCERNS"
    assert constat.status == "NON REPONDU"


def test_une_reserve_levee_par_citation_forte():
    constat = rapport(21401, [
        c(1, "2026-10-05T10:00:00Z", RESERVE, author="Hermes"),
        c(2, "2026-10-06T10:00:00Z", REPLY_RESERVE, author="myia-ai-01")]).reserves[0]
    assert constat.status == "REPONDU"
    assert constat.proof == 2


def test_un_commentaire_externe_est_recense():
    constat = rapport(21500, [
        c(1, "2026-10-05T10:00:00Z", EXTERNE, author="un-etudiant")]).externals[0]
    assert constat.author == "un-etudiant"
    assert constat.status == "NON REPONDU"


def test_seule_la_flotte_repond_a_un_externe():
    """Un second auteur externe n'est pas un candidat de reponse."""
    constat = rapport(21501, [
        c(1, "2026-10-05T10:00:00Z", EXTERNE, author="un-etudiant"),
        c(2, "2026-10-06T10:00:00Z", "Chez moi non plus.", author="un-autre")
    ]).externals[0]
    assert constat.status == "NON REPONDU"
    constat = rapport(21502, [
        c(1, "2026-10-05T10:00:00Z", EXTERNE, author="un-etudiant"),
        c(2, "2026-10-06T10:00:00Z", REPLY_EXTERNE, author="myia-ai-01")
    ]).externals[0]
    assert constat.status == "REPONDU"


def test_un_bot_ne_repond_a_personne():
    constat = rapport(21503, [
        c(1, "2026-10-05T10:00:00Z", EXTERNE, author="un-etudiant"),
        c(2, "2026-10-06T10:00:00Z", "Chez moi non plus.", author="github-actions[bot]")
    ]).externals[0]
    assert constat.status == "NON REPONDU"


def test_un_ask_pose_par_une_lane_est_recense():
    constat = rapport(21600, [
        c(1, "2026-10-05T10:00:00Z", ASK, author="myia-ai-01")]).asks[0]
    assert constat.tag == "ASK"
    assert constat.status == "NON REPONDU"


def test_un_ask_user_est_ecarte_et_compte():
    """Les [ASK USER] vivent dans le registre des questions user : les
    compter ici dupliquerait l'etat."""
    rendu = rapport(21601, [
        c(1, "2026-10-05T10:00:00Z", "[ASK USER] La session est-elle terminee ?",
          author="myia-ai-01")])
    assert rendu.asks == []
    assert rendu.excluded == {"ask-user-registry": 1}


def test_un_ask_pose_hors_flotte_est_ecarte_et_compte():
    rendu = rapport(21602, [
        c(1, "2026-10-05T10:00:00Z", ASK, author="un-etudiant")])
    assert rendu.asks == []
    assert rendu.excluded == {"ask-non-lane": 1}


def test_une_issue_fermee_porte_un_evenement_de_fermeture():
    rendu = rapport(21700, [c(1, CONCERN_AT, CONCERN)],
                     state="closed", closed_at="2026-10-08T10:00:00Z")
    assert len(rendu.closures) == 1
    evenement = rendu.closures[0]
    assert evenement.source == "user-concern"
    assert evenement.status == "NON REPONDU"
    assert evenement.closed_at == "2026-10-08T10:00:00Z"


def test_une_reponse_avant_la_fermeture_ne_porte_pas_d_evenement():
    rendu = rapport(21701, [
        c(1, CONCERN_AT, CONCERN),
        c(2, "2026-10-07T16:36:24Z", REPLY_HHMM, author="myia-ai-01")],
        state="closed", closed_at="2026-10-08T10:00:00Z")
    assert rendu.closures == []


def test_une_reponse_apres_la_fermeture_est_signalee():
    """La reponse forte arrivee APRES la fermeture reste un evenement de
    fermeture, pas un « sans reponse »."""
    rendu = rapport(21702, [
        c(1, CONCERN_AT, CONCERN),
        c(2, "2026-10-09T12:00:00Z", REPLY_HHMM, author="myia-ai-01")],
        state="closed", closed_at="2026-10-08T10:00:00Z")
    assert len(rendu.closures) == 1
    assert rendu.closures[0].status == "REPONDU APRES CLOTURE"
    assert rendu.closures[0].proof == 2
    assert rendu.closures[0] not in rendu.unresolved


def test_une_issue_ouverte_ne_porte_aucun_evenement():
    rendu = rapport(21703, [c(1, CONCERN_AT, CONCERN)], state="open")
    assert rendu.closures == []


def test_la_vue_de_fermeture_force_les_cinq_detections():
    """`closed-over-remark` n'est pas une detection : la demander FORCE les
    cinq detections."""
    rendu = rapport(21704, [
        c(1, CONCERN_AT, CONCERN),
        c(2, "2026-10-05T11:00:00Z", REMARK),
        c(3, "2026-10-05T12:00:00Z", RESERVE, author="Hermes"),
        c(4, "2026-10-05T13:00:00Z", EXTERNE, author="un-etudiant"),
        c(5, "2026-10-05T14:00:00Z", ASK, author="myia-ai-01")],
        classes=("closed-over-remark",),
        state="closed", closed_at="2026-10-08T10:00:00Z")
    assert len(rendu.concerns) == 1
    assert len(rendu.remarks) == 1
    assert len(rendu.reserves) == 1
    # La reserve est portee par « Hermes », hors flotte : elle est aussi un
    # commentaire externe (deux constats, une seule lecture du fil).
    assert len(rendu.externals) == 2
    assert len(rendu.asks) == 1
    assert len(rendu.closures) == 6


def test_un_scope_de_classe_ne_recense_que_cette_classe():
    rendu = rapport(21800, [
        c(1, CONCERN_AT, CONCERN),
        c(2, "2026-10-05T11:00:00Z", REMARK)], classes=("user-concern",))
    assert len(rendu.concerns) == 1
    assert rendu.remarks == []


def test_un_corps_vide_ne_leve_ni_exception():
    rendu = rapport(21801, [
        c(1, "2026-10-05T10:00:00Z", ""),
        c(2, "2026-10-05T11:00:00Z", None)])
    assert rendu.concerns == []
    # Les deux corps vides sont des remarques du mainteneur : le premier a
    # un candidat sans preuve (revue manuelle), le second n'a rien apres lui
    # (sans reponse).
    assert [x.status for x in rendu.remarks] == ["MANUAL_REVIEW", "NON REPONDU"]


def test_un_horodatage_etranger_ne_forge_pas_de_citation():
    """Un jeton vide ne doit pas matcher toute reponse : la chaine vide est
    dans tout le texte."""
    constat = rapport(21802, [
        c(1, "pas-une-date", CONCERN),
        c(2, "2026-10-02T10:00:00Z", "J'ai pousse la branche et lance les tests.")
    ]).concerns[0]
    assert constat.status == "MANUAL_REVIEW"
    assert constat.proof is None


def test_le_rapport_serialise_publie_les_ecarts():
    payload = rapport(21803, [
        c(1, "2026-10-05T10:00:00Z", POST_LANE)]).as_dict()
    assert payload["number"] == 21803
    assert payload["excluded_by_signature"] == {"grain-tag": 1}
    assert payload["unknown"] is None
    assert payload["concerns"] == []


# --- 3. is_response_candidate : le predicat de reponse ---


def test_un_concern_ne_repond_jamais():
    assert module.is_response_candidate("concern", c(1, CONCERN_AT, CONCERN)) is False


def test_un_acquittement_sans_fond_ne_repond_pas():
    assert module.is_response_candidate("ack", c(1, CONCERN_AT, ACK_NU)) is False


def test_un_acquittement_avec_fond_repond():
    assert module.is_response_candidate("ack", c(1, CONCERN_AT, ACK_FOND)) is True


def test_un_geste_sans_concern_ne_repond_pas():
    """Sans le Concern, un geste n'est jamais candidat — le comportement
    historique, conserve."""
    assert module.is_response_candidate("gesture", c(1, CONCERN_AT, CLAIM)) is False


def test_un_geste_qui_cite_le_concern_repond():
    """#2159 : sous le login partage, toute reponse de lane porte un tag de
    protocole — sans cette exception, la reponse restait invisible."""
    concern = c(1, CONCERN_AT, CONCERN)
    reply = c(2, "2026-10-02T10:00:00Z", REPLY_QUOTE, author="myia-ai-01")
    assert module.is_response_candidate("gesture", reply, concern) is True


def test_un_geste_qui_ne_cite_pas_le_concern_ne_repond_pas():
    concern = c(1, CONCERN_AT, CONCERN)
    reply = c(2, "2026-10-02T10:00:00Z", CLAIM, author="myia-po-2024")
    assert module.is_response_candidate("gesture", reply, concern) is False


def test_un_commentaire_ordinaire_repond():
    assert module.is_response_candidate("other", c(1, CONCERN_AT, REMARK)) is True


# --- 4. La lecture pure de la recherche ---


def test_la_requete_ouvre_la_fenetre():
    assert module.search_query("jsboige/CoursIA", "issue", "2026-09-25", "open") == (
        "repo:jsboige/CoursIA is:issue updated:>=2026-09-25 is:open")


def test_la_requete_ferme_la_fenetre():
    assert module.search_query("jsboige/CoursIA", "pr", "2026-09-25", "closed") == (
        "repo:jsboige/CoursIA is:pr updated:>=2026-09-25 is:closed")


def test_la_requete_etat_all_ne_restreint_pas():
    assert module.search_query("jsboige/CoursIA", "issue", "2026-09-25", "all") == (
        "repo:jsboige/CoursIA is:issue updated:>=2026-09-25")


def test_les_arguments_gh_ported_ont_le_curseur():
    args = module.search_args("repo:x is:issue", "CURSOR")
    assert args[:2] == ["api", "graphql"]
    assert args[2] == "-f" and args[3].startswith("query=")
    assert args[4] == "-f" and args[5] == "q=repo:x is:issue"
    assert args[6] == "-f" and args[7] == "after=CURSOR"


def test_les_arguments_gh_sans_curseur():
    args = module.search_args("repo:x is:issue")
    assert not any(a.startswith("after=") for a in args)


def test_un_noeud_sans_numero_est_ignore():
    """`search` rend une union : un type que les fragments ne couvrent pas
    revient sans `number` — il est ignore, jamais fatal."""
    paires = module.fingerprints_from_nodes(
        [{"number": 42, "state": "OPEN"}, {"state": "OPEN"}])
    assert [n for n, _ in paires] == [42]


def test_l_empreinte_rend_l_etat_rest():
    assert module.fingerprint_of({"state": "OPEN"}).state == "open"
    assert module.fingerprint_of({"state": "CLOSED"}).state == "closed"
    assert module.fingerprint_of({"state": "MERGED"}).state == "closed"
    assert module.fingerprint_of({"state": "UNKNOWN"}).state is None
    assert module.fingerprint_of({}).state is None


def test_un_compteur_de_commentaires_non_entier_vaut_absent():
    assert module.fingerprint_of({"comments": {"totalCount": 3}}).total_comments == 3
    assert module.fingerprint_of({"comments": {"totalCount": "x"}}).total_comments is None
    assert module.fingerprint_of({}).total_comments is None


# --- 5. Le couplage avec l'organe ---


def test_l_organe_expose_le_meme_module():
    assert organe.issue_concerns_analyse is module


def test_l_organe_expose_les_memes_fonctions():
    """Une seule definition, deux consommateurs : l'organe RELIT chaque
    symbole depuis le module, il ne le recopie pas."""
    assert organe.analyse_comments is module.analyse_comments
    assert organe.is_response_candidate is module.is_response_candidate
    assert organe.Comment is module.Comment
    assert organe.IssueReport is module.IssueReport
    assert organe.ClosureFinding is module.ClosureFinding


def test_l_organe_delegue_la_recherche_au_module():
    assert organe.search_query is module.search_query
    assert organe.search_args is module.search_args
    assert organe.fingerprints_from_nodes is module.fingerprints_from_nodes
    assert organe._search_nodes.__doc__.startswith("(numero, empreinte)")


def test_l_organe_rend_le_meme_rapport_que_le_module():
    """Le contrat de l'organe est inchange : le meme fil rend le meme
    rapport, passe par l'organe ou par le module."""
    par_organe = organe.analyse_comments(19898, [
        organe.Comment(id=1, author="jsboige", created_at=CONCERN_AT, body=CONCERN),
        organe.Comment(id=2, author="myia-po-2024", created_at="2026-10-07T16:00:00Z",
                       body=CLAIM)])
    par_module = rapport(19898, [
        c(1, CONCERN_AT, CONCERN),
        c(2, "2026-10-07T16:00:00Z", CLAIM, author="myia-po-2024")])
    assert par_organe.as_dict() == par_module.as_dict()
