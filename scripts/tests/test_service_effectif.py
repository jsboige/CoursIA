"""Tests du canon du service effectif (#29540, T1).

Le canon dit ce qui fait d'une PR une avancee pour une issue, et il tient le
cache des PR effectives. Chaque test epingle une regle du plan
(``docs/reference/tapis-historique.md`` D.1) sur une PR isolee -- les mandats
dates du mainteneur sont verifies par ``test_tapis_mandats.py``.
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import service_effectif as se

FUSION = "2026-11-28T10:00:00Z"


def pr(numero: int, titre: str = "", corps: str = "", liens=(),
       fusion: str | None = FUSION) -> dict:
    """Une PR fusionnee ; ``liens`` en liste plate ou en forme GraphQL."""
    if isinstance(liens, dict):
        references = liens
    else:
        references = [k if isinstance(k, dict) else {"number": k} for k in liens]
    return {"number": numero, "title": titre, "body": corps, "mergedAt": fusion,
            "closingIssuesReferences": references}


# --- cibles_de_pr : les trois formes qui font une PR effective ----------------

def test_titre_de_la_convention_des_lanes():
    assert se.cibles_de_pr(pr(90, "Fix(ci,#22937): le scope avale le mot-cle")) == {22937}


def test_titre_porte_plusieurs_numeros_et_jamais_le_sien():
    # Le numero de la PR elle-meme n'est jamais une cible : une PR ne s'avance pas.
    cibles = se.cibles_de_pr(pr(1234, "Fix(x,#1234): apres #77 et #88"))
    assert cibles == {77, 88}


@pytest.mark.parametrize("ligne", [
    "Closes #12", "closes: #12", "Closed #12", "close #12",
    "Fixes #12", "fixed #12", "Fix #12",
    "Resolves #12", "RESOLVED: #12", "resolve #12",
    "Part of #12", "part   of #12", "PART OF: #12",
])
def test_corps_reference_fermante(ligne: str):
    assert se.cibles_de_pr(pr(90, corps=f"Body de la PR\n\n{ligne}\n")) == {12}


def test_corps_plusieurs_references_et_doublon():
    corps = "Part of #500\n\nCloses #501, closes #502 et aussi #501."
    assert se.cibles_de_pr(pr(90, corps=corps)) == {500, 501, 502}


def test_mention_simple_et_forme_sure_ne_sont_pas_des_cibles():
    # `See #N` est la forme SURE d'une livraison partielle (git-workflow.md) :
    # elle nomme l'issue sans la servir.
    for corps in ("Voir #12345 pour le contexte.", "See #12345", "Refs #12345",
                  "cf #12345", "La PR #9887 fait la meme chose sur une autre serie.",
                  "Discute dans #12345, a reprendre apres #999."):
        assert se.cibles_de_pr(pr(90, corps=corps)) == set(), corps


def test_prefixe_d_un_mot_plus_long_ne_compte_pas():
    # `unfixed` ou `prefix` ne portent pas le mot-cle de fermeture.
    assert se.cibles_de_pr(pr(90, corps="unfixed #12, prefix #34, part #56")) == set()


def test_mot_cle_colle_a_un_tiret_n_est_pas_une_fermeture():
    # Temoin du faux positif mesure le 04/12 (R2) : « fail-CLOSED #10958 » dans
    # les corps des PR #22457, #23722 et #21465 se lisait comme une fermeture de
    # #10958, une issue que ces PR ne servent pas (le cache la portait deja :
    # `10958 -> [... 23722]`). Un mot-cle precede d'un tiret appartient a un mot
    # compose ; la forme fermante suit une espace ou une ponctuation.
    for corps in ("par le fail-CLOSED #10958",
                  "le garde fail-closed #10958",
                  "un test non-closing #12",
                  "auto-fixes #12",
                  "le label fail-RESOLVED: #12"):
        assert se.cibles_de_pr(pr(90, corps=corps)) == set(), corps
    # Un tiret separe par une espace ne colle pas le mot-cle : la forme reste lue.
    assert se.cibles_de_pr(pr(90, corps="-- closes #12")) == {12}


def test_liens_de_fermeture_github_en_liste_plate():
    assert se.cibles_de_pr(pr(90, liens=[12, 34])) == {12, 34}


def test_liens_de_fermeture_github_en_forme_graphql():
    liens = {"nodes": [{"number": 12}, {"number": 34}]}
    assert se.cibles_de_pr(pr(90, liens=liens)) == {12, 34}


def test_liens_sans_numero_ignores():
    # Un noeud illisible n'est pas une cible, et il ne fait pas lever le canon.
    liens = [{"number": 12}, {"number": None}, "pas un noeud", {"number": "abc"},
             {"number": True}, {"sans": "numero"}, {"number": "34"}]
    assert se.cibles_de_pr(pr(90, liens=liens)) == {12, 34}


def test_liens_mal_formes_ne_font_pas_lever_le_canon():
    assert se.cibles_de_pr({"number": 90, "closingIssuesReferences": "pas une liste"}) == set()
    assert se.cibles_de_pr({"number": 90, "closingIssuesReferences": [None, 12]}) == set()


def test_les_trois_formes_s_additionnent():
    cibles = se.cibles_de_pr(pr(90, "Fix(x,#10): suite", "Part of #20", liens=[30]))
    assert cibles == {10, 20, 30}


def test_reference_dans_un_bloc_de_code_compte():
    # Limite assumee du canon : il ne parse pas le Markdown. Une ligne de
    # fermeture dans un bloc de code ferme reellement l'issue sur GitHub
    # (le detecteur de fermeture lit le texte brut), le canon la lit aussi.
    corps = "```\nFixes #12\n```"
    assert se.cibles_de_pr(pr(90, corps=corps)) == {12}


def test_champs_absents_rendent_rien():
    assert se.cibles_de_pr({"number": 90}) == set()
    assert se.cibles_de_pr({}) == set()


# --- noter : la tenue du cache ----------------------------------------------

def test_noter_ecrit_une_entree_par_cible():
    cache: dict[int, list] = {}
    assert se.noter(cache, pr(9000, "Fix(x,#500,#501): deux cibles")) == {500, 501}
    assert cache == {500: [FUSION, 9000], 501: [FUSION, 9000]}


def test_pr_non_fusionnee_n_ecrit_rien():
    # Une PR ouverte, fermee sans fusion : pas une avancee, meme bien visee.
    for fusion in (None, ""):
        cache: dict[int, list] = {}
        assert se.noter(cache, pr(9000, "Fix(x,#500): ouverte", fusion=fusion)) == set()
        assert cache == {}


def test_claim_marqueur_et_commit_cite_n_ecrivent_rien():
    # S1 : un claim, un `[DELIVERED]`, un `[CLAIMED-AMEND]`, un commit cite,
    # un `[TAMPON]` -- fusions ou non -- ne rangent rien.
    cache: dict[int, list] = {}
    for corps in ("[CLAIMED] lane x -- #500", "[DELIVERED] lane x -- PR #9000 -- #500",
                  "[CLAIMED-AMEND] lane x -- paths: a/** -- #500",
                  "Apres le commit abc1234 (voir #500)", "[TAMPON] #500 prochain: 2026-12-10"):
        assert se.noter(cache, pr(9000, "chore: suite", corps)) == set(), corps
    assert cache == {}


def test_noter_garde_la_fusion_la_plus_recente():
    cache: dict[int, list] = {}
    vieille = pr(9000, "Fix(x,#500): premiere", fusion="2026-11-20T10:00:00Z")
    recente = pr(9001, "Fix(x,#500): seconde", fusion="2026-11-28T10:00:00Z")
    se.noter(cache, vieille)
    se.noter(cache, recente)
    assert cache == {500: ["2026-11-28T10:00:00Z", 9001]}
    # Ordre de lecture inverse (la remontee lit du recent au vieux) : meme resultat.
    inverse: dict[int, list] = {}
    se.noter(inverse, recente)
    se.noter(inverse, vieille)
    assert inverse == cache


def test_noter_relit_le_cache_charge_du_disque():
    # `historique.json` rend des listes : le canon ne presuppose pas un type propre.
    cache: dict[int, list] = {500: ["2026-11-28T10:00:00Z", 9001]}
    assert se.noter(cache, pr(9000, "Fix(x,#500): vieille", fusion="2026-11-20T10:00:00Z")) == {500}
    assert cache == {500: ["2026-11-28T10:00:00Z", 9001]}


# --- derniere_fusion : lecture du cache, propagation fille -> parent --------

FILLES = {501: 500, 502: 500, 600: None, 601: 600}


def test_derniere_fusion_sans_table_ne_lit_que_l_issue():
    cache = {501: [FUSION, 9000]}
    assert se.derniere_fusion(500, cache) is None
    assert se.derniere_fusion(500, cache, None) is None


def test_derniere_fusion_propage_la_fille_la_plus_recente():
    cache = {501: ["2026-11-28T10:00:00Z", 9001], 502: ["2026-11-26T10:00:00Z", 9002]}
    assert se.derniere_fusion(500, cache, FILLES) == ["2026-11-28T10:00:00Z", 9001]


def test_derniere_fusion_sa_propre_pr_plus_recente_que_celle_de_sa_fille_gagne():
    cache = {500: ["2026-11-29T10:00:00Z", 9000],
             501: ["2026-11-28T10:00:00Z", 9001]}
    assert se.derniere_fusion(500, cache, FILLES) == ["2026-11-29T10:00:00Z", 9000]


def test_derniere_fusion_une_fille_plus_recente_rajeunit_le_parent():
    cache = {500: ["2026-11-20T10:00:00Z", 9000],
             501: ["2026-11-28T10:00:00Z", 9001]}
    assert se.derniere_fusion(500, cache, FILLES) == ["2026-11-28T10:00:00Z", 9001]


def test_une_petite_fille_n_avance_pas_son_grand_parent():
    # Mandat du 19/11 : une PR sur une fille avance son parent, et SEULEMENT lui.
    cache = {601: ["2026-11-28T10:00:00Z", 9601]}
    assert se.derniere_fusion(600, cache, FILLES) == ["2026-11-28T10:00:00Z", 9601]
    assert se.derniere_fusion(500, cache, FILLES) is None


def test_une_fille_sans_parent_dans_la_table_ne_propage_rien():
    cache = {600: ["2026-11-28T10:00:00Z", 9600]}
    # 600 n'a pas de parent connu : son entree ne remonte a personne.
    assert se.derniere_fusion(600, cache, FILLES) == ["2026-11-28T10:00:00Z", 9600]
    assert se.derniere_fusion(500, cache, FILLES) is None


def test_une_fille_qui_n_a_pas_serve_n_efface_pas_la_pr_du_parent():
    cache = {500: ["2026-11-20T10:00:00Z", 9000]}
    assert se.derniere_fusion(500, cache, FILLES) == ["2026-11-20T10:00:00Z", 9000]


def test_la_propagation_est_une_lecture_pas_une_ecriture():
    # Le cache ne contient que les cibles directes : le parent n'y est jamais ecrit.
    cache: dict[int, list] = {}
    se.noter(cache, pr(9001, "Fix(x,#501): la fille"))
    assert se.derniere_fusion(500, cache, FILLES) == [FUSION, 9001]
    assert cache == {501: [FUSION, 9001]}


# --- attente : depuis quand l'issue attend -----------------------------------

def issue(numero: int, cree: str = "2026-10-01T00:00:00Z") -> dict:
    return {"number": numero, "createdAt": cree}


def test_attente_sans_pr_part_de_la_creation():
    assert se.attente(issue(500), {}) == ("2026-10-01T00:00:00Z", None)


def test_attente_apres_une_pr_rend_sa_date_et_son_numero():
    cache: dict[int, list] = {}
    se.noter(cache, pr(9000, "Fix(x,#500): la sienne"))
    assert se.attente(issue(500), cache) == (FUSION, 9000)


def test_une_fusion_anterieure_a_la_creation_n_est_pas_une_attente():
    # Une PR fusionnee avant que l'issue existe ne l'a pas servie (numero recycle).
    cache = {500: ["2026-09-01T00:00:00Z", 9000]}
    assert se.attente(issue(500), cache) == ("2026-10-01T00:00:00Z", None)


def test_attente_d_un_parent_porte_sur_la_fille():
    cache: dict[int, list] = {}
    se.noter(cache, pr(9001, "Fix(x,#501): la fille"))
    assert se.attente(issue(500), cache, FILLES) == (FUSION, 9001)
    # Sans la table des parents, le parent n'a rien recu.
    assert se.attente(issue(500), cache) == ("2026-10-01T00:00:00Z", None)


# --- la forme du cache : une entree illisible se lit comme absente (R4) ------

@pytest.mark.parametrize("valeur", [
    {"date": FUSION, "pr": 9000},   # un dict a la place d'une liste
    [FUSION],                      # liste tronquee
    [FUSION, "pas-un-numero"],     # numero illisible
    ["", 9000],                    # date vide
    "2026-11-28T10:00:00Z",        # une chaine n'est pas une entree
])
def test_une_entree_mal_formee_est_lue_comme_absente(valeur):
    assert se.entree_lue(valeur) is None


def test_une_entree_bien_formee_est_rendue_telle_quelle():
    assert se.entree_lue([FUSION, 9000]) == [FUSION, 9000]
    assert se.entree_lue([FUSION, "9000"]) == [FUSION, "9000"]


def test_noter_ecrit_sur_une_entree_mal_formee_sans_lever():
    # Avant le correctif : `KeyError: 0` -- le cache n'etait pas relu par le
    # canon qui l'ecrit (mesure de la revue #29540, R4).
    cache: dict[int, list] = {500: {"date": "2020-01-01T00:00:00Z"}}
    se.noter(cache, pr(9000, "Fix(x,#500): la sienne"))
    assert cache[500] == [FUSION, 9000]


def test_derniere_fusion_ignore_une_entree_mal_formee():
    cache = {500: {"date": FUSION}, 501: [FUSION, 9001]}
    assert se.derniere_fusion(500, cache) is None
    assert se.attente(issue(500), cache) == ("2026-10-01T00:00:00Z", None)
    # une fille illisible ne masque pas une entree lisible du parent
    cache = {500: ["2026-11-01T10:00:00Z", 8000], 501: {"date": FUSION}}
    assert se.derniere_fusion(500, cache, {501: 500}) == ["2026-11-01T10:00:00Z", 8000]
