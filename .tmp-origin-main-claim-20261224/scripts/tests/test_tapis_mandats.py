"""Un test par mandat date du tapis (#29540, T1) et les negatifs de S1.

Chaque verbatim du mainteneur cite dans ``docs/reference/tapis-historique.md``
devient une regle que le canon ``service_effectif`` doit tenir. Les tests sont
dates comme les mandats : quand une regle change, le test qui la portait se
reconnait a sa date, et le nouveau mandat ecrit le sien.

Les mandats du 16/11 et du 22/11 portent sur l'ordre du tirage : ils passent
par ``tapis_simple.ordonner``. Les autres portent sur la definition meme d'une
avancee : ils passent par le canon seul.
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import service_effectif as se
import tapis_simple as ts

MAINTENANT = "2026-11-30T08:00:00Z"


def issue(numero: int, cree: str, labels=()) -> dict:
    return {"number": numero, "title": f"issue {numero}", "createdAt": cree,
            "updatedAt": cree, "labels_noms": list(labels)}


def pr(numero: int, titre: str = "", corps: str = "", fusion: str | None = None,
       liens=()) -> dict:
    return {"number": numero, "title": titre, "body": corps, "mergedAt": fusion,
            "closingIssuesReferences": {"nodes": [{"number": k} for k in liens]}}


def cache(*prs: dict) -> dict[int, list]:
    par_issue: dict[int, list] = {}
    for une in prs:
        se.noter(par_issue, une)
    return par_issue


def ordre(issues: list[dict], par_issue: dict[int, list]) -> list[int]:
    servis, _conteneurs, _retenues = ts.ordonner(issues, par_issue, len(issues),
                                                 maintenant=MAINTENANT)
    return [g["numero"] for g in servis]


# --- 16/11 : « Toute issue doit etre visitee au moins une fois avant qu'une
# autre le soit deux fois... Les issues recentes ne devraient pas recevoir plus
# de visites que les anciennes » (08:09Z, 13:22Z) -----------------------------

def test_mandat_16_11_une_issue_recente_ne_passe_pas_devant_une_ancienne():
    # Deux issues sans PR effective : l'attente part de la creation pour les
    # deux, donc la plus ancienne attend depuis plus longtemps et passe en tete.
    ancienne = issue(100, "2026-06-01T00:00:00Z")
    recente = issue(200, "2026-11-25T00:00:00Z")
    assert se.attente(ancienne, {}) == ("2026-06-01T00:00:00Z", None)
    assert se.attente(recente, {}) == ("2026-11-25T00:00:00Z", None)
    assert ordre([recente, ancienne], {}) == [100, 200]


def test_mandat_16_11_une_issue_neuve_sans_pr_attend_derriere_toutes():
    # Aucune bande « jamais servie » : une issue creee hier n'est pas prioritaire
    # du seul fait d'etre neuve, elle attend depuis sa creation comme les autres.
    neuve = issue(201, "2026-11-29T00:00:00Z")
    vieilles = [issue(202, "2026-06-01T00:00:00Z"), issue(203, "2026-09-01T00:00:00Z")]
    assert ordre([neuve, *vieilles], {}) == [202, 203, 201]


# --- 18/11 : « le seul vrai marqueur, c'est la PR » (22:58Z) ------------------

def test_mandat_18_11_seule_une_pr_fusionnee_fixe_l_attente():
    cible = issue(300, "2026-10-01T00:00:00Z")
    # Sans PR effective : l'attente part de la creation, quel que soit le bruit.
    assert se.attente(cible, cache()) == ("2026-10-01T00:00:00Z", None)
    # Une PR effective fusionnee : l'attente repart de sa fusion.
    une_pr = cache(pr(9000, "Fix(x,#300): la bonne", fusion="2026-11-18T10:00:00Z"))
    assert se.attente(cible, une_pr) == ("2026-11-18T10:00:00Z", 9000)


def test_mandat_18_11_une_issue_sans_pr_n_est_jamais_orpheline():
    # « On ne veut plus d'issues orphelines » (22:59Z) : une issue sans PR
    # reste dans le tirage, en attente depuis sa creation -- elle n'est ni
    # sortie du pool ni rajeunie.
    orpheline = issue(301, "2026-05-01T00:00:00Z")
    servis = ordre([orpheline], cache())
    assert servis == [301]


# --- 19/11 : « Si une issue hub recoit dans une issue enfant une PR, ca compte
# egalement » (14:57Z-15:57Z) ---------------------------------------------------

FILLES = {401: 400, 402: 400, 404: None}


def test_mandat_19_11_une_pr_sur_une_fille_avance_le_parent():
    par_issue = cache(pr(9001, "Fix(x,#401): la fille", fusion="2026-11-19T15:00:00Z"))
    hub = issue(400, "2026-09-01T00:00:00Z")
    assert se.attente(hub, par_issue, FILLES) == ("2026-11-19T15:00:00Z", 9001)
    # Sans la table des parents, le hub n'a rien recu.
    assert se.attente(hub, par_issue) == ("2026-09-01T00:00:00Z", None)


def test_mandat_19_11_et_seulement_lui():
    # La PR d'une fille avance SON parent : ni une soeur, ni une issue voisine.
    par_issue = cache(pr(9001, "Fix(x,#401): la fille", fusion="2026-11-19T15:00:00Z"))
    soeur = issue(402, "2026-09-01T00:00:00Z")
    assert se.attente(soeur, par_issue, FILLES) == ("2026-09-01T00:00:00Z", None)
    # Une petite-fille n'avance pas son grand-parent : la propagation monte d'un
    # niveau, le passe plus ancien se lit sur la chaine des filles ouvertes.
    petite_fille = {4011: 401}
    par_issue_2 = cache(pr(9100, "Fix(x,#4011): la petite-fille",
                           fusion="2026-11-19T15:00:00Z"))
    assert se.attente(issue(401, "2026-09-01T00:00:00Z"), par_issue_2, petite_fille) \
        == ("2026-11-19T15:00:00Z", 9100)
    table = {**FILLES, 4011: 401}
    assert se.attente(issue(400, "2026-09-01T00:00:00Z"), par_issue_2, table) \
        == ("2026-09-01T00:00:00Z", None)


# --- 22/11 : « piocher les issues anciennes prioritairement » ------------------

def test_mandat_22_11_les_anciennes_attentes_passent_en_tete():
    a = issue(500, "2026-07-01T00:00:00Z")          # jamais servie depuis juillet
    b = issue(501, "2026-09-01T00:00:00Z")          # jamais servie depuis septembre
    c = issue(502, "2026-10-01T00:00:00Z")          # servie le 20/11
    par_issue = cache(pr(9002, "Fix(x,#502): servie", fusion="2026-11-20T10:00:00Z"))
    assert ordre([c, b, a], par_issue) == [500, 501, 502]


def test_mandat_22_11_une_issue_servie_recemment_repasse_derriere():
    # Servie deux fois en deux jours, elle attend moins qu'une issue servie
    # il y a trois semaines : l'attente est la distance a la DERNIERE PR.
    servie_deux_fois = issue(600, "2026-08-01T00:00:00Z")
    servie_une_fois = issue(601, "2026-08-01T00:00:00Z")
    par_issue = cache(
        pr(9100, "Fix(x,#600): premiere", fusion="2026-11-26T10:00:00Z"),
        pr(9101, "Fix(x,#600): seconde", fusion="2026-11-28T10:00:00Z"),
        pr(9102, "Fix(x,#601): une seule", fusion="2026-11-09T10:00:00Z"))
    assert ordre([servie_deux_fois, servie_une_fois], par_issue) == [601, 600]


def test_mandat_22_11_a_egalite_d_attente_la_consolidation_puis_le_numero():
    # Meme jour d'attente : la consolidation d'abord, puis le plus petit numero.
    a = issue(700, "2026-08-01T00:00:00Z")
    b = issue(699, "2026-08-01T00:00:00Z")
    c = issue(701, "2026-08-01T00:00:00Z", ["consolidation"])
    assert ordre([a, b, c], {}) == [701, 699, 700]


# --- 30/11 : « la plus vieille issue qui n'a pas recu de PR, ca fait au moins
# 30 fois » (07:52Z) -----------------------------------------------------------

def test_mandat_30_11_la_plus_vieille_sans_pr_passe_en_tete():
    vieille = issue(1000, "2026-10-20T00:00:00Z")   # jamais servie
    neuve = issue(1001, "2026-11-27T00:00:00Z")     # servie le 29/11
    par_issue = cache(pr(9200, "Fix(x,#1001): servie", fusion="2026-11-29T10:00:00Z"))
    assert ordre([neuve, vieille], par_issue) == [1000, 1001]


def test_mandat_30_11_une_reference_n_est_pas_une_pr_recue():
    # La v1 du 30/11 comptait la derniere PR qui REFERENCAIT l'issue (timeline
    # CROSS_REFERENCED) : 53 des 943 PR fusionnees portaient un `See #N` vers une
    # issue qu'elles ne ciblaient pas autrement, et les 54 issues « sans PR »
    # de tete dataient toutes de moins de 3 jours. Une reference ne rajeunit pas.
    jamais_servie = issue(1002, "2026-06-01T00:00:00Z")
    par_issue = cache(
        pr(9201, "chore: ailleurs", "See #1002 -- livraison partielle d'un autre sujet",
           fusion="2026-11-29T10:00:00Z"),
        pr(9202, "docs: note", "Voir #1002 pour le contexte.", fusion="2026-11-29T11:00:00Z"))
    assert par_issue == {}
    assert se.attente(jamais_servie, par_issue) == ("2026-06-01T00:00:00Z", None)


def test_mandat_30_11_la_plus_vieille_dont_la_derniere_pr_est_ancienne():
    # Le verbatim complet : « Les issues servies en premier sont celles dont la
    # derniere PR effective est la plus ancienne [...] » -- une issue servie
    # il y a longtemps passe devant une issue servie recemment, et une issue
    # jamais servie vieillit depuis sa creation.
    servie_vieux = issue(1100, "2026-05-01T00:00:00Z")
    servie_jeune = issue(1101, "2026-05-01T00:00:00Z")
    jamais = issue(1102, "2026-10-01T00:00:00Z")
    par_issue = cache(
        pr(9300, "Fix(x,#1100): vieille PR", fusion="2026-06-01T10:00:00Z"),
        pr(9301, "Fix(x,#1101): PR recente", fusion="2026-11-28T10:00:00Z"))
    assert ordre([jamais, servie_jeune, servie_vieux], par_issue) == [1100, 1102, 1101]


# --- S1 : ce qui n'est PAS une avancee ----------------------------------------

@pytest.mark.parametrize("corps", [
    "[CLAIMED] lane x -- je prends",
    "[CLAIMED-AMEND] lane x -- paths: a/**",
    "[DELIVERED] lane x -- PR #9000 -- paths: a/**",
    "[RELEASED] lane x -- barriere",
    "[TAMPON] prochain: 2026-12-10",
    "Tiree par le tapis, en file profonde.",
    "Apres le commit abc1234 sur la branche.",
])
def test_s1_marqueurs_et_commit_cite_ne_sont_pas_des_avancees(corps: str):
    par_issue = cache(pr(9000, "chore: sans objet", corps, fusion="2026-11-28T10:00:00Z"))
    assert par_issue == {}


def test_s1_une_pr_ouverte_n_est_pas_une_avancee():
    # Une PR ouverte qui vise bien l'issue : pas de fusion, pas d'avancee.
    par_issue = cache(pr(9000, "Fix(x,#1200): ouverte", fusion=None))
    assert se.attente(issue(1200, "2026-10-01T00:00:00Z"), par_issue) \
        == ("2026-10-01T00:00:00Z", None)


def test_s1_une_reference_de_timeline_n_est_pas_une_avancee():
    # Un evenement CROSS_REFERENCED porte le numero d'une PR sans fusion.
    assert se.cibles_de_pr({"number": 9302}) == set()


def test_s1_une_fermeture_sans_fusion_n_est_pas_une_avancee():
    # Fermee sans fusion, en visant juste l'issue par ses trois formes.
    par_issue = cache(pr(9000, "Fix(x,#1200,#1201): fermee sans fusion",
                         "Closes #1202", fusion=None, liens=[1203]))
    assert par_issue == {}
    assert se.attente(issue(1200, "2026-10-01T00:00:00Z"), par_issue) \
        == ("2026-10-01T00:00:00Z", None)


def test_s1_un_tampon_n_est_pas_une_avancee():
    # « Le tampon deplace l'echeance ; il ne compte jamais comme avancee. »
    cible = issue(1300, "2026-10-01T00:00:00Z")
    decisions = {1300: {"prochain": "2026-12-10"}}
    _servis, _c, retenues = ts.ordonner([cible], cache(), 5, decisions=decisions,
                                        maintenant=MAINTENANT)
    # Retenue par le tampon a la date du 30/11...
    assert retenues == [1300]
    # ...mais son attente n'a pas bouge : echue, elle reprend sa place.
    assert se.attente(cible, cache()) == ("2026-10-01T00:00:00Z", None)
    servis_echue, _c2, retenues_echue = ts.ordonner(
        [cible], cache(), 5, decisions=decisions, maintenant="2026-12-11T08:00:00Z")
    assert retenues_echue == [] and [g["numero"] for g in servis_echue] == [1300]


def test_s1_la_forme_see_n_est_pas_une_avancee():
    # Le cas limite mesure le 30/11 (question G7 encore ouverte).
    par_issue = cache(pr(9303, "docs: note", "See #1400 pour le contexte.",
                         fusion="2026-11-28T10:00:00Z"))
    assert par_issue == {}


# --- limite assumee du canon, epinglee pour qu'un changement se voie ---------

def test_limite_assumee_tout_diese_du_titre_compte():
    # Le plan dit « `#N` dans le titre (forme `Type(portee,#N)`) » ; le canon de
    # #29509 lit tout `#N` du titre, sans verifier la forme. Une PR dont le
    # titre CITE une issue sans la viser est donc comptee. Ce test ne defend
    # pas la limite : il l'empeche de changer en silence.
    par_issue = cache(pr(9304, "note sur #1500 dans la doc", fusion="2026-11-28T10:00:00Z"))
    assert par_issue == {1500: ["2026-11-28T10:00:00Z", 9304]}
