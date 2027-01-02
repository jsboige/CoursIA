"""Tests de `coordination/tapis_rapide.py`, la voie legere du tirage (#22983).

Chaque ecart est teste avec son cas voisin qui n'ecarte pas ; puis la variete,
la priorite legere, la graine, la CLI et la structure (plafonds de lignes).
Aucun test ne touche le reseau : les lectures sont construites en memoire.
"""
import ast
import json
import subprocess
import sys
from datetime import UTC, datetime, timedelta
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import gh_bulk
from coordination import tapis_rapide as tr
from coordination import tapis_hors_flotte as thf

pytestmark = pytest.mark.usefixtures("forbid_shell_escape")

NOW = datetime(2026, 11, 13, 12, 0, tzinfo=UTC)
LANE = "myia-po-2024:CoursIA-2"
AUTRE = "myia-po-2027:CoursIA"
COORD = Path(__file__).resolve().parents[1] / "coordination"


def _h(heures: float) -> str:
    return tr._iso(NOW - timedelta(hours=heures))


def issue(n: int, titre: str = "", body: str = "", labels=(), comments=(),
          cree: str = "2026-10-01T00:00:00Z", total: int | None = None) -> dict:
    return {"number": n, "title": titre or f"Grain {n}", "body": body, "labels": list(labels),
            "created_at": cree, "comments": list(comments),
            "comments_total": len(comments) if total is None else total}


def com(heures: float, body: str) -> dict:
    return {"created_at": _h(heures), "author": "jsboige", "body": body}


def lecture(issues, prs=(), citations=None) -> gh_bulk.Lecture:
    return gh_bulk.Lecture(issues=list(issues), prs=list(prs), citations=citations or {})


def etat(lec: gh_bulk.Lecture, n: int, lane: str = LANE) -> tr.Etat:
    return next(e for e in tr.etats(lec, lane, NOW) if e.numero == n)


def commit(sha: str, heures: float) -> dict:
    return {"sha": sha, "date": _h(heures), "sujet": "Fix: x"}


# --- ecarts -----------------------------------------------------------------

def test_label_candidate_delivered():
    lec = lecture([issue(1, labels=["candidate-delivered"]), issue(2, labels=["bug"])])
    assert etat(lec, 1).ecart == "LABEL" and etat(lec, 2).ecart is None


def test_label_pause_exclut_le_grain_quelle_que_soit_la_casse():
    """I5 (#28114) : la pause est une DONNEE (un label), pas une memoire.

    Le nom GitHub est libre : `Pause` et `pause` sont le meme label. Un grain
    qui ne porte pas le label reste servable -- la regle ne vise que lui.
    """
    lec = lecture([issue(1, labels=["pause"]), issue(2, labels=["Pause"]),
                   issue(3, labels=["bug"])])
    assert etat(lec, 1).ecart == "LABEL" and etat(lec, 2).ecart == "LABEL"
    assert "pause" in etat(lec, 1).motif
    assert etat(lec, 3).ecart is None


@pytest.mark.parametrize(
    ("ancien", "recent", "titre_ancien", "titre_recent", "cible"),
    [
        (27525, 28049, "Chaines-11 Lorentz", "Chaines-11 Lorentz",
         "MyIA.AI.Notebooks/Physique/Chaines/Chaines-11-Groupe-Lorentz-Signature-Un-Contre-Trois-CSharp.ipynb"),
        (27523, 28048, "Chaines-09 Coordonnee", "Chaines-09 Coordonnee",
         "MyIA.AI.Notebooks/Physique/Chaines/Chaines-09-Coordonnee-Ordre-Chaine-Serie-CSharp.ipynb"),
        (27353, 28064, "Constructeur-01 depuis le jumeau Python",
         "Constructeur-01-Lois-Comme-Taches",
         "MyIA.AI.Notebooks/Physique/Constructeur/Constructeur-01-Lois-Comme-Taches-CSharp.ipynb"),
    ],
)
def test_dedoublonne_par_cible_csharp_et_garde_l_issue_la_plus_ancienne(
    ancien, recent, titre_ancien, titre_recent, cible
):
    """I5 (#28114) : la cible exacte, pas le titre, porte le doublon."""
    metas = [
        issue(recent, titre_recent, body=f"- Cible C# : `{cible}`",
              cree="2026-10-02T00:00:00Z"),
        issue(ancien, titre_ancien, body=f"- Cible C# : `{cible}`",
              cree="2026-10-01T00:00:00Z"),
    ]
    lec = lecture(metas)
    assert etat(lec, ancien).ecart is None
    recent_etat = etat(lec, recent)
    assert recent_etat.ecart == "DOUBLON"
    assert f"#{ancien}" in recent_etat.motif and cible in recent_etat.motif


def test_cibles_csharp_distinctes_ne_sont_pas_dedoublonnees():
    cible_a = "MyIA.AI.Notebooks/Physique/Chaines/Chaines-09-A-CSharp.ipynb"
    cible_b = "MyIA.AI.Notebooks/Physique/Chaines/Chaines-09-B-CSharp.ipynb"
    lec = lecture([
        issue(1, "Meme titre", body=f"- Cible C# : `{cible_a}`"),
        issue(2, "Meme titre", body=f"- Cible C# : `{cible_b}`"),
    ])
    assert etat(lec, 1).ecart is None and etat(lec, 2).ecart is None


def test_le_role_d_un_grain_en_pause_est_attente():
    """La pause est une ATTENTE ; l'urne de cloture reste l'urne."""
    from coordination import visit_coverage
    lec = lecture([issue(1, labels=["pause"]), issue(2, labels=["candidate-delivered"])])
    assert visit_coverage.role(etat(lec, 1)) == "attente"
    assert visit_coverage.role(etat(lec, 2)) == "urne"


def test_gel_par_le_body_et_non_par_une_mention():
    lec = lecture([issue(1, body="[FROZEN] attente du user\n\nContexte"),
                   issue(2, body="Contexte : on parle ici du marqueur [FROZEN] en passant.")])
    assert etat(lec, 1).ecart == "GEL" and etat(lec, 2).ecart is None


def test_gel_du_fil_et_degel_par_une_lane_habilitee():
    gel = com(30, "[FROZEN] gel de la campagne -- lane myia-po-2023:CoursIA")
    degel_ok = com(5, "[UNFROZEN] lane myia-ai-01:CoursIA -- reprise")
    degel_ko = com(5, "[UNFROZEN] lane myia-po-2023:CoursIA -- reprise")
    lec = lecture([issue(1, comments=[gel]), issue(2, comments=[gel, degel_ok]),
                   issue(3, comments=[gel, degel_ko])])
    assert etat(lec, 1).ecart == "GEL"
    assert etat(lec, 2).ecart is None
    assert etat(lec, 3).ecart == "GEL"


def test_parapluie_gele_en_dur_et_ses_enfants(monkeypatch):
    # Parapluie FICTIF injecte dans le module que le tapis lit : plus aucun
    # parapluie n'est gele en production depuis le degel de #11601 (decision
    # user relevee le 2026-12-11).
    monkeypatch.setattr(tr.frozen_campaigns, "FROZEN_UMBRELLAS", {"90001": "17040"})
    lec = lecture([issue(90001, titre="[EPIC] gele"), issue(2, body="Part of #90001"),
                   issue(3)])
    assert etat(lec, 90001).ecart == "GEL" and etat(lec, 2).ecart == "GEL"
    assert etat(lec, 3).ecart is None


def test_11601_degele_et_ses_enfants_reviennent_au_tirage():
    # Degel de #11601 : sans ligne [FROZEN] dans son body, le parapluie et ses
    # enfants ne sont plus ecartes par la definition partagee.
    lec = lecture([issue(11601, titre="[umbrella] densite QC"),
                   issue(2, body="Part of #11601")])
    assert etat(lec, 11601).ecart != "GEL" and etat(lec, 2).ecart != "GEL"


def test_livree_par_le_dernier_evenement_de_livraison():
    """#30742 : la grammaire retient le DERNIER EVENEMENT, pas le dernier
    commentaire.

    L'invariant remplace -- le parseur etroit ne lisait l'attestation que dans
    le DERNIER commentaire -- produisait le faux `servable` mesure sur #29987
    et #11556 : une issue livree, suivie d'une remarque ordinaire, etait
    servie comme un grain neuf. Un commentaire ordinaire n'est pas un
    evenement de livraison : il n'efface donc pas l'attestation. Ce qui
    l'efface, c'est une REPRISE posterieure (`tapis_livree.motif`) ou une
    retractation.
    """
    info = com(10, "Grain: x\n[INFO] candidate-delivered -- lane myia-po-2028:CoursIA")
    lec = lecture([issue(1, comments=[info]),
                   issue(2, comments=[info, com(2, "Une remarque sans marqueur.")])])
    assert etat(lec, 1).ecart == "LIVREE"
    assert etat(lec, 2).ecart == "LIVREE"


def test_delivered_sans_paths_contre_avec_paths_sur_consolidation():
    sans = com(10, f"[DELIVERED] lane {AUTRE} -- PR #900")
    avec = com(10, f"[DELIVERED] lane {AUTRE} -- PR #901 -- paths: a/b.ipynb")
    lec = lecture([issue(1, comments=[sans]),
                   issue(2, labels=["consolidation"], comments=[avec]),
                   issue(3, labels=["consolidation"], comments=[sans]),
                   issue(4, comments=[sans, com(2, f"[NOT-DELIVERED] lane {LANE} -- manque B")])])
    assert etat(lec, 1).ecart == "LIVREE"
    assert etat(lec, 2).ecart is None and etat(lec, 3).ecart is None
    assert etat(lec, 4).ecart is None


def test_commit_citant_contre_closure_review_keep():
    keep = com(1, "[CLOSURE REVIEW] verdict: KEEP \u2014 #2 (critere 3 non livre)")
    citations = {1: [commit("abc1234def", 5)], 2: [commit("abc1234def", 5)],
                 3: [commit("abc1234def", 24 * 50)], 4: [commit("abc1234def", 5)]}
    lec = lecture([issue(1), issue(2, comments=[keep]), issue(3),
                   issue(4, titre="[EPIC] conteneur")], citations=citations)
    e1 = etat(lec, 1)
    assert e1.ecart == "MERGEE" and e1.motif == "livraison probable, commit abc1234"
    assert etat(lec, 2).ecart is None  # rouverte par la revue
    assert etat(lec, 3).ecart is None  # hors de la fenetre de 45 jours
    assert etat(lec, 4).ecart is None  # un conteneur ne s'ecarte pas par un commit


def test_mergee_epargne_la_consolidation_et_les_simples_citations():
    vue = {**commit("abc1234def", 5), "ferme": False}
    citations = {1: [commit("abc1234def", 5)], 2: [vue], 3: [vue, commit("def5678abc", 3)]}
    lec = lecture([issue(1, labels=["consolidation"]), issue(2), issue(3)], citations=citations)
    assert etat(lec, 1).ecart is None  # une tranche de consolidation ne la livre pas
    e2 = etat(lec, 2)
    # Raccord du classement (c3274) : une citation Git est un PASSAGE, pas
    # une visite -- elle ne rajeunit plus le dernier grain. L'ecart reste
    # nul : une citation n'a toujours ete ni une livraison ni une exclusion.
    assert e2.ecart is None
    assert e2.derniere_visite is None
    assert e2.etat_grain == "passage_seul"
    assert etat(lec, 3).motif == "livraison probable, commit def5678"


def test_pr_ouverte_cite_un_grain_contre_un_conteneur():
    prs = [{"number": 900, "title": "Fix(x,#1): y", "body": "Grain: x -- lane myia-po-2023:CoursIA"},
           {"number": 901, "title": "Docs", "body": f"Grain: x -- lane {LANE}\n\nSee #3"},
           {"number": 902, "title": "Add", "body": "Part of #2 ; voir #1234"}]
    lec = lecture([issue(1), issue(2, labels=["EPIC"]), issue(3), issue(123)], prs=prs)
    assert etat(lec, 1).ecart == "COUVERTE" and "#900" in etat(lec, 1).motif
    assert etat(lec, 2).ecart is None
    assert etat(lec, 3).ecart == "COUVERTE" and "votre PR #901" in etat(lec, 3).motif
    assert etat(lec, 123).ecart is None  # #1234 ne couvre pas #123


def test_claims_vivant_perime_mien_et_borne():
    """Depuis PLAFOND, un [CLAIMED] d'une autre lane sur un CONTENEUR est
    une visite recente : il ecarte via PLAFOND (borne ou pas), avant RECLAMEE.
    La note « claim borne » ne survit que pour un [OVERRIDE] paths: (une
    remise de main n'est pas une visite au sens du plafond)."""
    lec = lecture([
        issue(1, comments=[com(2, f"[CLAIMED] lane {AUTRE} -- je prends")]),
        issue(2, comments=[com(60, f"[CLAIMED] lane {AUTRE} -- je prends")]),
        issue(3, comments=[com(3, f"[CLAIMED] lane {LANE} -- je prends")]),
        issue(4, labels=["EPIC"], comments=[com(2, f"[CLAIMED] lane {AUTRE} -- paths: a/b/**")]),
        issue(5, labels=["EPIC"], comments=[com(2, f"[CLAIMED] lane {AUTRE} -- tout l'EPIC")]),
        issue(7, labels=["EPIC"], comments=[com(2, f"[OVERRIDE] lane {AUTRE} -- paths: a/b/**")]),
        issue(6, comments=[com(4, f"[CLAIMED] lane {AUTRE}"), com(1, f"[RELEASED] lane {AUTRE}")]),
    ])
    assert etat(lec, 1).ecart == "RECLAMEE" and AUTRE in etat(lec, 1).motif
    assert etat(lec, 2).ecart is None
    mien = etat(lec, 3)
    assert mien.ecart is None and mien.mon_claim and mien.notes[0] == "votre claim"
    assert etat(lec, 4).ecart == "PLAFOND"  # un claim borne reste une visite
    assert etat(lec, 5).ecart == "PLAFOND"
    borne = etat(lec, 7)
    assert borne.ecart is None and borne.notes == [f"claim borne de {AUTRE}"]
    assert borne.occupes == [(AUTRE, "a/b/**")]  # le chemin entier, jamais tronque
    # Le claim est ferme ; le [RELEASED] d'il y a 1 h ne tient plus l'issue a
    # l'ecart : une remise de main sans condition rend la main (#27726).
    assert etat(lec, 6).ecart is None


def test_une_remise_de_main_sans_condition_ne_gele_plus():
    """#27726 (30/11) : un [RELEASED] SANS condition ne gele plus le grain.

    La regle RELACHEE (fenetre de 3 jours) est RETIREE : « je rends la main »
    veut dire « le grain est prunable tout de suite ». Seule une remise qui
    porte `attend:` (une PAUSE) ecarte encore le grain.

    Mesure du 30/11, sur cinq issues REELLES relachees depuis moins de 3 jours
    (#26707, #28082, #28707, #28647, #28951) : les cinq etaient `RELACHEE`
    avant, aucune n'est ecartee apres.
    """
    rendue = f"[RELEASED] lane {AUTRE} -- barriere reelle, mesuree"
    lec = lecture([
        issue(1, comments=[com(24, rendue)]),
        issue(2, comments=[com(24 * 4, rendue)]),
        issue(3, comments=[com(24, rendue), com(2, f"[CLAIMED] lane {AUTRE} -- je reprends")]),
        issue(4, comments=[com(24, f"[RELEASED] lane {LANE} -- siege trop petit")]),
        issue(5, comments=[com(24, rendue), com(2, f"[NOT-DELIVERED] lane {LANE} -- reste B")]),
        issue(6, labels=["EPIC"], comments=[com(24, rendue)]),
    ])
    assert etat(lec, 1).ecart is None          # une remise de main rend la main
    assert etat(lec, 2).ecart is None          # au-dela de 3 jours : comme avant
    assert etat(lec, 3).ecart == "RECLAMEE"    # un claim posterieur reprend
    assert etat(lec, 4).ecart is None          # ma propre lane : comme les autres
    assert etat(lec, 5).ecart is None          # un [NOT-DELIVERED] la rouvre
    # Un CONTENEUR reste sous le plafond hebdomadaire (#22500) : une remise de
    # main l'arme, comme le lit le controle de claim (« rendu de main sur
    # l'EPIC il y a X j ») -- #30488. Un GRAIN rendu redevient servable ; un
    # conteneur rendu est un conteneur chaud, la semaine durant.
    assert etat(lec, 6).ecart == "PLAFOND"


def test_pause_explicite_ecarte_sans_delai():
    """#27726 : un [RELEASED] qui porte `attend: #N` ecarte le grain SANS
    delai : la condition tient tant que la cible citee (#27553) est ouverte --
    c'est elle qui decide, pas le temps.

    #29540 : l'ecart est pose par la lane qui attend (`LANE`) -- une pause
    numerotee d'une AUTRE lane est une retenue, plus un gel (voir
    `test_pause_numerotee_ne_gele_pas_une_autre_lane`)."""
    pause = com(24 * 5, f"[RELEASED] lane {LANE} -- en attente du GO\nattend: #27553")
    lec = lecture([issue(1, comments=[pause]), issue(27553),
                   issue(2, comments=[com(24 * 5,
                                          f"[RELEASED] lane {AUTRE} -- attente\nattend: Q-c.2344a")])])
    e1 = etat(lec, 1)
    assert e1.ecart == "PAUSE"
    assert "attend #27553" in e1.motif      # le motif nomme la condition
    assert etat(lec, 2).ecart == "PAUSE"    # une question user : meme code


def test_pause_numerotee_ne_gele_pas_une_autre_lane():
    """#29540 (T4) : une pause dont la condition est NUMEROTEE (`attend: #N`,
    issue ou PR visee) ne gele que la lane qui l'a posee. Une autre lane peut
    avancer le grain pendant la levee : c'est le critere « une pause ne gele
    pas une autre lane » du doc de consolidation. Une question user
    (`attend: Q-...`) reste un gel general, de meme que le mot `flotte`."""
    rendue = com(24 * 5, f"[RELEASED] lane {AUTRE} -- attente\nattend: #27553")
    mienne = com(24 * 5, f"[RELEASED] lane {LANE} -- attente\nattend: #27553")
    lec = lecture([
        issue(1, comments=[rendue]),
        issue(2, comments=[mienne]),
        issue(3, comments=[com(24 * 5,
                               f"[RELEASED] lane {AUTRE} -- attente\nattend: flotte #27553")]),
        issue(4, comments=[com(24 * 5, "[RELEASED] -- sans lane\nattend: #27553")]),
        issue(5, comments=[com(24 * 5,
                               f"[RELEASED] lane {AUTRE} -- attente\nattend: Q-c.2344a")]),
        issue(27553),
    ])
    assert etat(lec, 1).ecart is None       # retenue d'une autre lane : servable
    assert etat(lec, 2).ecart == "PAUSE"    # ma propre retenue : ecartee
    assert etat(lec, 3).ecart == "PAUSE"    # opt-in flotte explicite : gele
    assert etat(lec, 4).ecart == "PAUSE"    # lane illisible : fail-closed
    assert etat(lec, 5).ecart == "PAUSE"    # arbitrage user : gele pour tous


def test_pause_levee_et_reprise_par_un_marqueur_posterieur():
    """La condition se leve quand la cible citee est fermee ; un marqueur
    posterieur rend le grain de nouveau servable. L'ecart mesure ici est celui
    de la lane qui attend (`LANE`), la seule que la pause numerotee gele."""
    pause = com(24 * 5, f"[RELEASED] lane {LANE} -- attente\nattend: #27553")
    # la cible (#27553) n'est plus dans la lecture : elle est fermee -> levee
    assert etat(lecture([issue(1, comments=[pause])]), 1).ecart is None
    # la cible est ouverte -> la pause tient
    lec = lecture([issue(1, comments=[pause]), issue(27553)])
    assert etat(lec, 1).ecart == "PAUSE"
    # un marqueur posterieur : l'issue redevient servable
    lec = lecture([issue(1, comments=[pause, com(2, f"[CLAIMED] lane {AUTRE} -- je reprends")]),
                   issue(27553)])
    assert etat(lec, 1).ecart == "RECLAMEE"
    # une AUTRE lane que celle qui attend n'est pas gelee par la retenue
    assert etat(lecture([issue(1, comments=[pause]), issue(27553)]), 1, lane=AUTRE).ecart is None


def test_pause_une_pr_ciblee_et_le_role_d_attente():
    """La cible peut etre une PR ouverte ; le role du code PAUSE est
    l'attente (visit_coverage), pas un role de service. La lecture se fait
    ici pour la lane qui a pose la retenue (#29540)."""
    from coordination import visit_coverage as vc
    pause = com(24 * 5, f"[RELEASED] lane {LANE} -- attente du merge\nattend: #27900")
    prs = [{"number": 27900, "title": "Fix(x,#1): y", "body": f"Grain: x -- lane {AUTRE}"}]
    lec = lecture([issue(1, comments=[pause])], prs=prs)
    assert etat(lec, 1).ecart == "PAUSE"     # la PR citee est encore ouverte
    assert etat(lecture([issue(1, comments=[pause])]), 1).ecart is None  # fermee -> levee
    # la meme retenue, lue par une autre lane : le grain lui est servable,
    # MAIS la PR ouverte qui cite l'issue l'ecarte par COUVERTE (#27059).
    assert etat(lec, 1, lane=AUTRE).ecart == "COUVERTE"
    # une autre lane n'est pas gelee par la retenue : sans PR qui cite
    # l'issue, le grain lui est servable (la retenue n'est plus un gel).
    assert etat(lecture([issue(1, comments=[pause])]), 1, lane=AUTRE).ecart is None
    e = tr.Etat(numero=1, titre="Grain", labels=[], cree_le="2026-10-01T00:00:00Z",
                 parent=None, famille=1, conteneur=False, consolidation=False,
                 ecart="PAUSE", motif="pause de x il y a 5.0 j : attend #27900")
    assert vc.role(e) == "attente"


def test_livree_info_avec_lane_avant_le_mot():
    """Forme de #20603 (13/11) : le mot vient apres `lane X --` sur la ligne du tag."""
    lec = lecture([
        issue(1, comments=[com(3, f"[INFO] lane {AUTRE} — candidate-delivered (cloture G.9)")]),
        issue(2, comments=[com(3, f"[INFO] lane {AUTRE} — pas candidate-delivered : reste B")]),
        issue(3, comments=[com(3, f"[INFO] lane {AUTRE} -- etat\n\ncandidate-delivered plus tard")]),
    ])
    assert etat(lec, 1).ecart == "LIVREE"
    assert etat(lec, 2).ecart is None  # nie juste avant le mot
    assert etat(lec, 3).ecart is None  # le mot n'est pas sur la ligne du tag


def _dossier_ferme(verdict: str) -> str:
    """Un dossier `[CLOSURE PREFLIGHT]` minimal, avec son verdict."""
    return "\n".join([
        "[CLOSURE PREFLIGHT]",
        "schema: 1",
        "lane: myia-po-2025:CoursIA-2",
        "issue: 17900",
        f"verdict: {verdict}",
        "acceptance:",
        "  - critere A -> PR #17901",
        "residue: none",
        "open-prs: 0",
        "comments-reviewed: 0",
        "[/CLOSURE PREFLIGHT]",
    ])


def test_le_mot_du_dossier_suit_le_verdict_lu():
    """Un dossier de verdict KEEP ne doit pas dire « la livraison est acquise » :
    le mot affiche suit le verdict lu dans le corps du dossier.

    Les deux verdicts ecarte l'issue du tapis, mais ils ne disent pas la meme
    chose : CLOSE = la cloture est acquise, KEEP = elle est EN COURS. Le mot
    affiche a la lane portait le mot CLOSE sur les deux -- le dossier KEEP
    etait lu par le tapis rapide comme une livraison acquise.
    """
    lec = lecture([issue(1, comments=[com(10, _dossier_ferme("CLOSE"))]),
                   issue(2, comments=[com(10, _dossier_ferme("KEEP"))])])
    e_close, e_keep = etat(lec, 1), etat(lec, 2)
    assert e_close.ecart == "LIVREE" and e_keep.ecart == "LIVREE"
    assert "verdict CLOSE" in e_close.motif
    assert "KEEP" in e_keep.motif
    assert "verdict CLOSE" not in e_keep.motif
    assert "VIVANT" in e_keep.motif


def test_une_attestation_neglee_arme_ni_le_tapis_ni_le_label():
    """Le lookbehind anti-negation porte par `DELIVERED_MARKER_RE` et
    `ATTESTATION_MARKER_RE` touche aussi `delivery_state`, que le POSEUR DE
    LABEL lit (`lane_marker=False`, `dossier=False`). Seule la voie du tapis
    etait testee : le chemin du label a son temoin, sur la MEME grammaire.
    """
    from coordination import delivery_grammar
    nie = "[INFO] signal x:y -- not candidate-delivered"
    assert delivery_grammar.delivery_state([nie], lane_marker=False,
                                           dossier=False) == "none"
    assert delivery_grammar.delivery_state([nie]) == "none"
    assert delivery_grammar.delivery_state(["[INFO] candidate-delivered"]) == "attested"


def test_un_corps_coupe_ne_se_lit_pas_comme_une_absence_etablie():
    """La troncature d'un corps rend le fil INCOMPLET. L'absence d'un `Grain:`
    dans la fenetre est alors NON MESURABLE, pas etablie. C'est la fenetre
    qui le sait (`tapis_fenetre.suffit` : elle tient compte de la troncature),
    pas le seul compte de commentaires.
    """
    from coordination import tapis_dernier_grain as tdg
    coupe = {"created_at": _h(10), "author": "jsboige",
             "body": "[INFO] visite", "tronque": True}
    lec = lecture([issue(1, comments=[coupe]),
                   issue(2, comments=[com(10, "[INFO] visite")])])
    assert etat(lec, 1).etat_grain == tdg.NON_MESURABLE
    assert etat(lec, 2).etat_grain == tdg.JAMAIS


def test_plafond_epic_visite_par_une_autre_lane():
    """Le tapis ne sert pas un EPIC que le gate L898 refuserait (#22500) :
    visite d'une AUTRE lane de moins de 7 jours -- ici perimee pour RECLAMEE
    (plus de 48 h), seule PLAFOND peut l'ecarter."""
    visite = com(72, f"[CLAIMED] lane {AUTRE} -- tranche")
    livre = com(24 * 5, f"[DELIVERED] lane {AUTRE} -- PR #900")
    vieux = com(24 * 8, f"[CLAIMED] lane {AUTRE} -- ancienne visite")
    lec = lecture([issue(10, labels=["EPIC"], comments=[visite]),
                   issue(11, labels=["EPIC"], comments=[livre]),
                   issue(12, labels=["EPIC"], comments=[vieux])])
    e10 = etat(lec, 10)
    assert e10.ecart == "PLAFOND"
    # Le rapport nomme la REPRISE : l'instant ou le plafond se leve (#30488).
    assert e10.motif == (f"plafond EPIC (#22500) : visite de {AUTRE} il y a 3.0 j "
                         f"(< 7 j) -- reprise le 2026-11-17T12:00Z")
    assert etat(lec, 11).ecart == "PLAFOND"  # un [DELIVERED] est une visite
    assert etat(lec, 11).motif == (f"plafond EPIC (#22500) : visite de {AUTRE} "
                                   f"il y a 5.0 j (< 7 j) -- reprise le 2026-11-15T12:00Z")
    assert etat(lec, 12).ecart is None  # la visite a plus de PLAFOND_EPIC_J jours


def test_plafond_epic_filles_et_exemptions():
    """Une fille creee visite son parent ; sa propre lane, la consolidation
    et les non-conteneurs n'arment rien (#25443 pour la lane)."""
    mienne = com(72, f"[CLAIMED] lane {LANE} -- ma visite d'avant")
    lec = lecture([
        issue(20, labels=["EPIC"]),                       # parent d'une fille neuve
        issue(21, body="Part of #20", cree=_h(24 * 2)),   # fille creee il y a 2 j
        issue(22, labels=["EPIC"], comments=[mienne]),    # visite de MA lane
        issue(23, labels=["EPIC", "consolidation"],
              comments=[com(72, f"[CLAIMED] lane {AUTRE} -- retour")]),
        issue(24, comments=[com(72, f"[CLAIMED] lane {AUTRE}")]),  # pas un conteneur
    ])
    e20 = etat(lec, 20)
    assert e20.ecart == "PLAFOND"
    assert e20.motif == ("plafond EPIC (#22500) : sous-issue #21 creee il y a 2.0 j "
                         "(< 7 j) -- reprise le 2026-11-18T12:00Z")
    assert etat(lec, 22).ecart is None   # ma visite EN COURS n'arme pas (#25443)
    assert etat(lec, 23).ecart is None   # consolidation exempte
    assert etat(lec, 24).ecart is None   # PLAFOND ne vise que les conteneurs


def test_mon_claim_remonte_en_tete():
    issues = [issue(n, cree=f"2026-0{1 + n % 9}-01T00:00:00Z") for n in range(1, 30)]
    issues.append(issue(99, cree="2026-11-01T00:00:00Z",
                        comments=[com(3, f"[CLAIMED] lane {LANE} -- reprise")]))
    file = tr.ordonner(tr.etats(lecture(issues), LANE, NOW), LANE, NOW, 8)
    assert file[0].numero == 99 and len(file) == 8


def test_marqueur_en_deuxieme_ligne_apres_grain():
    body = f"Grain: DEEP/notebook-python -- lane {AUTRE}\n[CLAIMED] lane {AUTRE} -- tranche 2"
    decor = f"Grain: x\n> **[CLAIMED]** lane {AUTRE} -- cite en bloc"
    code = f"Exemple :\n```\n[CLAIMED] lane {AUTRE}\n```"
    lec = lecture([issue(1, comments=[com(2, body)]), issue(2, comments=[com(2, decor)]),
                   issue(3, comments=[com(2, code)])])
    assert etat(lec, 1).ecart == "RECLAMEE" and etat(lec, 2).ecart == "RECLAMEE"
    assert etat(lec, 3).ecart is None  # un marqueur dans du code ne se pose pas


def test_l_ordre_des_ecarts_le_premier_gagne():
    lec = lecture([issue(1, labels=["candidate-delivered"], body="[FROZEN] x")],
                  citations={1: [commit("f" * 12, 2)]})
    assert etat(lec, 1).ecart == "LABEL"


# --- hors flotte (#17713, #26893) -------------------------------------------

def test_hors_flotte_les_quatre_formes_declarees():
    for corps in (
        "Hors flotte — Marathon II. Part of #26078 ; See #26070.",
        "**Hors flotte** — Marathon II.",
        "- Hors flotte — Epic #26070, parent #26081.",
        "**Travail hors flotte déjà en cours par root dans la session Marathon II.**",
        "**État du 16 novembre 2026 — livré hors flotte sous #26070 / #26078.**",
        "Contexte.\n\nSuivi Marathon II hors flotte #17713. Livraison groupée.",
    ):
        assert thf.hors_flotte_declaration(corps), corps[:40]


def test_hors_flotte_prose_citation_et_code_ne_declarent_pas():
    for corps in (
        "Deux PRs ont fermé la même issue : #26598, une session hors flotte ouverte le 14/11.",
        "1. **`--claim` saute la jambe.** Le chemin parle d'une session hors flotte.",
        "> Hors flotte — Marathon II. Part of #26078.",
        # faux positifs mesures (#10643, #25509) : une puce ou un bloc qui
        # decrit une livraison cloud cite la regle, l'EPIC reste de flotte.
        "> - **Parcours visiteur POSIX (clone vierge)** : #25469 — session "
        "hors flotte #17713, clone vierge rejoue.",
        "- **Une PR par README.** Une livraison hors flotte #17713 couvre "
        "la vague batch20.",
        "Exemple :\n```\nHors flotte — Marathon II.\n```",
        "",
    ):
        assert thf.hors_flotte_declaration(corps) is None, corps[:40]


def test_ecart_hors_flotte_domine_le_label():
    lec = lecture([issue(1, labels=["candidate-delivered"],
                         body="Hors flotte — Marathon II."),
                   issue(2, body="Texte ordinaire de flotte.")])
    e1, e2 = etat(lec, 1), etat(lec, 2)
    assert e1.ecart == "HORSFLOTTE" and "#17713" in e1.motif
    assert e2.ecart is None


def test_parent_famille_conteneur_et_derniere_visite():
    lec = lecture([issue(10, titre="Racine"), issue(11, body="Part of #10"),
                   issue(12, titre="[EPIC #11] Phase 2 : tranche"),
                   issue(13, titre="Fix(ci,#12): titre de tranche",
                         comments=[com(30, f"[DELIVERED] lane {AUTRE} -- paths: x")]),
                   issue(14, titre="[EPIC] sans parent")],
                  citations={13: [commit("a" * 12, 10)]})
    e12, e13 = etat(lec, 12), etat(lec, 13)
    assert (e12.parent, e12.famille, e12.conteneur) == (11, 10, True)
    assert (e13.parent, e13.famille) == (12, 10)
    assert etat(lec, 10).conteneur and etat(lec, 14).conteneur
    assert not etat(lec, 13).conteneur
    # Raccord du classement (c3274) : la derniere visite est le dernier
    # GRAIN -- ici le marqueur de livraison. Le commit, plus recent, n'est
    # qu'un passage : il ne rajeunit pas le grain.
    assert e13.derniere_visite == _h(30)
    assert e13.etat_grain == "grain"
    assert etat(lec, 14).derniere_visite is None


# --- ordre ------------------------------------------------------------------

def _familles(nb: int, par_famille: int = 2, consolidation: int | None = None) -> list[dict]:
    issues = []
    for f in range(nb):
        racine = 1000 + 10 * f
        labels = ["consolidation"] if f == consolidation else []
        issues.append(issue(racine, labels=labels, cree="2026-11-01T00:00:00Z"))
        issues += [issue(racine + k, body=f"Part of #{racine}") for k in range(1, par_famille)]
    return issues


def test_variete_trente_familles_huit_grains():
    file = tr.ordonner(tr.etats(lecture(_familles(30)), LANE, NOW), LANE, NOW, 8)
    assert len(file) == 8 and len({e.famille for e in file}) == 8


def test_une_seule_famille_garde_ses_invariants():
    lec = lecture([
        issue(1, titre="[EPIC] Racine", cree="2026-01-01T00:00:00Z"),
        issue(2, body="Part of #1", cree="2026-01-01T00:00:00Z"),
        issue(3, body="Part of #1", cree="2026-03-01T00:00:00Z"),
        issue(4, body="Part of #1", comments=[com(100, f"[CLAIMED] lane {AUTRE} -- paths: a")]),
        issue(5, body="Part of #1", comments=[com(300, f"[CLAIMED] lane {AUTRE} -- paths: b")]),
    ])
    file = tr.ordonner(tr.etats(lec, LANE, NOW), LANE, NOW, 8)
    ordre = [e.numero for e in file]
    # les jamais visitees d'abord (#5 visitee il y a 300 h, hors fenetre de 7 j,
    # donc jamais visitee comme #1, #2, #3) ; seul #4 l'a ete
    assert set(ordre[:4]) == {1, 2, 3, 5} and set(ordre[4:]) == {4}
    # le conteneur passe apres les grains jamais visites (#26926) mais avant un
    # grain deja visite : l'invariant de couverture (#27590) prime (mesure 25/11)
    assert ordre.index(1) < ordre.index(4)


def test_deux_lanes_ne_prennent_pas_la_meme_tete_de_famille():
    """Mesure du 14/11 : deux sieges ont recu les memes grains, parce que
    l'ordre des membres d'une famille ne dependait pas de la lane.

    La tete d'un niveau tourne d'une lane a l'autre (le decalage depend de la
    graine, donc de la lane). Deux lanes particularieres peuvent colliding par
    hasard -- la tete est une FONCTION de la graine, pas un tirage sans
    rappel : l'assertion porte donc sur l'ensemble des lanes, ou la
    diversification est une consequence et non une chance."""
    lec = lecture([issue(1, titre="[EPIC] Racine", cree="2026-01-01T00:00:00Z")]
                  + [issue(k, body="Part of #1", cree=f"2026-02-0{k - 1}T00:00:00Z")
                     for k in (2, 3, 4, 5)])
    etats_ = tr.etats(lec, LANE, NOW)
    lanes = (LANE, AUTRE, "myia-po-2025:CoursIA-2", "myia-po-2026:CoursIA",
             "myia-po-2028:CoursIA", "myia-po-2023:CoursIA", "myia-po-2024:CoursIA")
    tetes = {lane: tr.ordonner(etats_, lane, NOW, 8)[0].numero for lane in lanes}
    assert len(set(tetes.values())) > 1, tetes


def test_le_decalage_est_deterministe_pour_une_lane_et_une_tranche():
    lec = lecture([issue(1, titre="[EPIC] Racine", cree="2026-01-01T00:00:00Z")]
                  + [issue(k, body="Part of #1", cree=f"2026-02-0{k - 1}T00:00:00Z")
                     for k in (2, 3, 4, 5)])
    etats_ = tr.etats(lec, LANE, NOW)
    debut = NOW.replace(hour=12, minute=0)
    premier = [e.numero for e in tr.ordonner(etats_, LANE, debut, 8)]
    # la meme lane, la meme tranche de quatre heures : la meme tete
    assert premier == [e.numero for e in tr.ordonner(etats_, LANE,
                                                     debut.replace(hour=15, minute=59), 8)]
    # la tranche suivante change le tirage, jamais les invariants
    autre = [e.numero for e in tr.ordonner(etats_, LANE, debut.replace(hour=16), 8)]
    assert set(autre[:4]) == {2, 3, 4, 5}
    assert autre.index(1) > max(autre.index(k) for k in (2, 3, 4, 5))


def test_quota_de_conteneurs_puis_complement():
    epics = [issue(100 + k, titre=f"[EPIC] racine {k}") for k in range(10)]
    grains = [issue(200 + k) for k in range(10)]
    file = tr.ordonner(tr.etats(lecture(epics + grains), LANE, NOW), LANE, NOW, 8)
    assert len(file) == 8 and sum(e.conteneur for e in file) == 2  # quota 8 x 0,25
    peu = tr.ordonner(tr.etats(lecture(epics + grains[:3]), LANE, NOW), LANE, NOW, 8)
    assert len(peu) == 8 and sum(not e.conteneur for e in peu) == 3  # les Epics completent


def test_graine_par_lane_et_par_tranche_de_quatre_heures():
    etats_ = tr.etats(lecture(_familles(30)), LANE, NOW)

    def liste(lane: str, quand: datetime) -> list[int]:
        return [e.numero for e in tr.ordonner(etats_, lane, quand, 8)]

    debut = NOW.replace(hour=12, minute=0)
    assert liste(LANE, debut) != liste(AUTRE, debut)
    assert liste(LANE, debut) == liste(LANE, debut.replace(hour=15, minute=59))


# --- CLI --------------------------------------------------------------------

def _panne(argv, timeout):
    raise subprocess.CalledProcessError(1, argv, output="", stderr="HTTP 401")


def test_cli_lecture_en_panne_code_3_sans_tapis_lourd(capsys):
    """Sans secours, rien n'est servi -- et rien ne renvoie au tapis lourd (#26926)."""
    assert tr.main(["--lane", LANE, "--cache-s", "0", "--voie", "lourd"], run=_panne, maintenant=NOW) == 3
    err = capsys.readouterr().err
    assert "Lecture incomplete (issues" in err
    assert "pick_idle_grain" not in err and "Ne tirez pas le tapis lourd" in err


def _cache(dossier: Path, age_s: float, lec: gh_bulk.Lecture) -> None:
    import dataclasses
    import time
    dossier.mkdir(parents=True, exist_ok=True)
    brut = {**dataclasses.asdict(lec), "_epoch": time.time() - age_s}
    (dossier / "lecture-45j.json").write_text(json.dumps(brut), encoding="utf-8")


def test_cli_lecture_en_panne_tire_sur_le_cache_de_secours(tmp_path, monkeypatch, capsysbinary):
    """Une panne reseau tire sur la derniere lecture COMPLETE de moins de 12 h,
    et le dit dans la ligne de lecture ; au-dela de 12 h, sortie 3 (#26926)."""
    lec = lecture([issue(7, titre="Grain du cache")])
    lec.lu_a = tr._iso(NOW - timedelta(hours=2))
    monkeypatch.setattr(tr.gh_bulk, "dossier_cache_defaut", lambda: tmp_path)
    monkeypatch.setattr(tr.tapis_origami, "mesurer", lambda *a, **k: (
        {}, {"active": False, "measured": False, "parked": [], "reason": "test"}))
    _cache(tmp_path, 3 * 3600, lec)
    monkeypatch.setattr(tr.gh_bulk, "lire_tout", lambda *a, **k: (_ for _ in ()).throw(
        gh_bulk.LectureIncomplete("issues", 1, "HTTP 502")))
    assert tr.main(["--lane", LANE, "--voie", "lourd"], run=_panne, maintenant=NOW) == 0
    capture = capsysbinary.readouterr()
    out, err = capture.out.decode("utf-8"), capture.err.decode("utf-8")
    assert "#7 Grain du cache" in out and "lecture reseau en echec (issues" in out
    assert "lecture de secours" in err and "pick_idle_grain" not in out + err
    _cache(tmp_path, 13 * 3600, lec)
    assert tr.main(["--lane", LANE, "--voie", "lourd"], run=_panne, maintenant=NOW) == 3


def test_conteneur_servi_apres_les_grains_avec_sa_procedure_paths():
    """Un conteneur ne passe jamais devant un grain, et sa commande porte
    `--paths` : sans elle, check_lane_claim refuse le conteneur entier des
    qu'une autre lane y tient un claim borne (6 sur #19297, 16/11).

    ARBITRAGE I7 (coordinateur, 10/12, #28831) : l'EPIC de cet test porte le
    label `consolidation` -- c'est donc un **conteneur de consolidation**, et
    lui passe en TETE (le mandat du 18/11 et G-VAR-1 placent la consolidation
    en premier). La regle du conteneur (#26926) reste entiere pour un
    conteneur ORDINAIRE : la procedure `--paths` est portee par le
    conteneur, ou qu'il soit servi.
    """
    borne = com(2, f"[OVERRIDE] lane {AUTRE} -- paths: MyIA.AI.Notebooks/Search/**, "
                   "MyIA.AI.Notebooks/Sudoku/Sudoku-12-Long-Chemin-De-Fichier.ipynb")
    lec = lecture([issue(1, titre="[EPIC] racine", labels=["consolidation"], comments=[borne]),
                   issue(2), issue(3)],
                  prs=[{"number": 900, "title": "Fix(x,#1): y", "body": ""}])
    etats_ = tr.etats(lec, LANE, NOW)
    file = tr.ordonner(etats_, LANE, NOW, 8)
    assert [e.conteneur for e in file] == [True, False, False], (
        "un conteneur de CONSOLIDATION passe en tete (arbitrage I7, #28831)")
    r = tr.rapport(lec, etats_, file, LANE, NOW, "g")
    g = next(g for g in r["grains"] if g["numero"] == 1)
    assert g["avant_d_editer"] == f"python scripts/check_lane_claim.py 1 --lane {LANE} " \
                                  "--paths <vos chemins>"
    assert "gh issue view 1 --comments" in g["procedure"]
    assert g["chemins_occupes"][0]["paths"].endswith("Sudoku-12-Long-Chemin-De-Fichier.ipynb")
    assert g["prs_ouvertes"] == [900]
    assert "--paths" not in r["grains"][1]["avant_d_editer"]  # un grain : la commande nue
    sortie = tr.texte(r, "test")
    assert "[CONTENEUR]" in sortie and "Sudoku-12-Long-Chemin-De-Fichier.ipynb" in sortie


def test_cli_mesure_origami_en_panne_sort_0_et_la_cause(monkeypatch, capsysbinary):
    """Une protection auxiliaire en panne n'eteint pas le tirage (#26528).

    Le parcage Origami est une protection **auxiliaire** ; le tapis rapide est
    le tirage de reference de toute la flotte. Une mesure impossible laisse la
    sortie a `0`, la cause nommee, un avertissement sur stderr -- et l'EPIC
    Origami **sert**, parce que rien n'a ete mesure.
    """
    lec = lecture([issue(19309, titre="[EPIC Origami] Le chantier long"),
                   issue(7, titre="Grain ordinaire")])
    monkeypatch.setattr(tr.gh_bulk, "lire_tout", lambda *a, **k: lec)
    monkeypatch.setattr(tr.tapis_origami, "mesurer", lambda *a, **k: (
        {}, {"active": True, "measured": False, "parked": [],
            "reason": "mesure en echec (RuntimeError: reseau indisponible)"}))

    code = tr.main(["--lane", LANE, "--cache-s", "0", "--voie", "lourd"],
                    run=lambda argv, timeout: "",
                    maintenant=NOW)
    capture = capsysbinary.readouterr()
    out, err = capture.out.decode("utf-8"), capture.err.decode("utf-8")
    assert code == 0
    assert "Parcage Origami : NON MESURE" in out and "mesure en echec" in out
    assert "Mesure Origami impossible" in err and "mesure en echec" in err
    assert "#19309" in out  # l'EPIC Origami est servi : rien n'a ete ecarte


def test_cli_json_porte_la_mesure_non_faite(monkeypatch, capsysbinary):
    """Le `--json` nomme la cause : jamais un etat vide qui se lit « rien »."""
    lec = lecture([issue(19309, titre="[EPIC Origami] Le chantier long")])
    monkeypatch.setattr(tr.gh_bulk, "lire_tout", lambda *a, **k: lec)
    monkeypatch.setattr(tr.tapis_origami, "mesurer", lambda *a, **k: (
        {}, {"active": True, "measured": False, "parked": [],
            "reason": "mesure en echec (RuntimeError: reseau indisponible)"}))

    code = tr.main(["--lane", LANE, "--cache-s", "0", "--json", "--voie", "lourd"],
                    run=lambda argv, timeout: "", maintenant=NOW)
    sortie = json.loads(capsysbinary.readouterr().out.decode("utf-8"))
    assert code == 0
    assert sortie["origami_parking"]["measured"] is False
    assert "mesure en echec" in sortie["origami_parking"]["reason"]


def _dossier(tmp_path: Path, issues: list[dict], prs: list[dict]) -> Path:
    (tmp_path / "issues.json").write_text(json.dumps(issues), encoding="utf-8")
    (tmp_path / "prs_ouvertes.json").write_text(json.dumps(prs), encoding="utf-8")
    (tmp_path / "meta.json").write_text(json.dumps({"fetched_at": tr._iso(NOW)}),
                                        encoding="utf-8")
    return tmp_path


def test_cli_json_sur_un_dossier(tmp_path, capsysbinary):
    prs = [{"number": 900, "title": "Ma PR", "body": f"Grain: x -- lane {LANE}\nSee #1",
            "created_at": _h(30)}]
    dossier = _dossier(tmp_path, _familles(3) + [issue(1)], prs)
    code = tr.main(["--lane", LANE, "--lecture", str(dossier), "--json"],
                   run=lambda argv, timeout: "")
    sortie = json.loads(capsysbinary.readouterr().out.decode("utf-8"))
    assert code == 0 and len(sortie["grains"]) == 6
    assert sortie["vos_prs"] == [{"numero": 900, "titre": "Ma PR", "age_j": 1.2}]
    assert sortie["ecartees"]["COUVERTE"] == [{"numero": 1, "motif":
                                               "votre PR #900 la cite : portez-la au merge",
                                               "feuille": True}]
    assert sortie["lecture"]["issues"] == 7 and sortie["maintenant"] == tr._iso(NOW)
    # L'assiette (#25082) : le tirage dit combien de feuilles il sert.
    assert (sortie["lecture"]["servables_feuilles"] + sortie["lecture"]["servables_conteneurs"]
            == sortie["lecture"]["servables"])
    assert sortie["lecture"]["servables_conteneurs"] == 3  # les 3 familles de l'EPIC
    assert set(sortie) >= {"grains", "vos_prs", "ecartees", "lecture"}


def test_cli_pool_vide_dit_en_clair(tmp_path, capsysbinary):
    dossier = _dossier(tmp_path, [issue(1, labels=["candidate-delivered"])], [])
    assert tr.main(["--lane", LANE, "--lecture", str(dossier)],
                   run=lambda argv, timeout: "") == 0
    sortie = capsysbinary.readouterr().out.decode("utf-8")
    assert "Pool vide" in sortie and "LABEL 1" in sortie
    assert "traitez d'abord leurs nits" in sortie


def test_rapport_et_texte_portent_la_note_de_fetch():
    """Un fetch d'origin/main echoue se voit dans le rapport JSON et la sortie
    texte (ligne lecture) ; sans note, la ligne n'en parle pas."""
    lec = lecture([issue(1)])
    lec.fetch_note = "fetch origin/main impossible (x), pointe locale gardee"
    r = tr.rapport(lec, tr.etats(lec, LANE, NOW), [], LANE, NOW, "g")
    assert r["lecture"]["fetch_note"] == lec.fetch_note
    assert "; fetch origin/main impossible" in tr.texte(r, "test")
    lec.fetch_note = None
    r = tr.rapport(lec, tr.etats(lec, LANE, NOW), [], LANE, NOW, "g")
    assert r["lecture"]["fetch_note"] is None
    assert "fetch" not in tr.texte(r, "test")


# --- structure --------------------------------------------------------------

def _nom(noeud: ast.AST) -> str:
    return getattr(noeud, "id", "") or getattr(noeud, "attr", "")


def _violations(source: str) -> list[str]:
    """Ce qui lancerait un processus ; `run_defaut` passe en valeur injectee est permis."""
    vus = []
    for noeud in ast.walk(ast.parse(source)):
        if isinstance(noeud, ast.Import):
            vus += [a.name for a in noeud.names if a.name.split(".")[0] == "subprocess"]
        if isinstance(noeud, ast.ImportFrom) and (noeud.module or "").startswith("subprocess"):
            vus.append(noeud.module)
        if isinstance(noeud, ast.Name | ast.Attribute) and _nom(noeud) in {
                "subprocess", "Popen", "system", "popen"}:
            vus.append(_nom(noeud))
        if isinstance(noeud, ast.Call) and _nom(noeud.func) in {
                "run", "run_defaut", "lire_issues_ouvertes", "lire_prs_ouvertes",
                "lire_citations_mergees"}:
            vus.append(_nom(noeud.func) + "()")
        if isinstance(noeud, ast.Constant) and isinstance(noeud.value, str) \
                and noeud.value.strip() == "gh":
            vus.append("'gh'")
    return vus


def test_tapis_rapide_ne_lance_aucun_processus():
    for nom in ("tapis_rapide.py", "tapis_marqueurs.py", "tapis_hors_flotte.py",
                "gh_cache.py", "gh_cache_fichier.py", "tapis_service.py",
                "tapis_reverif.py"):
        assert _violations((COORD / nom).read_text(encoding="utf-8")) == [], nom
    temoin = "import subprocess\nfrom x import y as gh_bulk\ngh_bulk.run_defaut(['gh'], 9)\n"
    assert set(_violations(temoin)) == {"subprocess", "run_defaut()", "'gh'"}


# Plafonds releves une fois a la livraison (ecart MERGEE corrige, quota de conteneurs) ;
# un depassement se paie en extrayant un module, pas en relevant le plafond.
# tapis_marqueurs.py est la premiere extraction (lecture des marqueurs, 14/11) ;
# gh_cache.py la seconde (cache et verrou de la lecture, #22630, 14/11) ;
# gh_cache_fichier.py la troisieme (le fichier de cache : lire si frais, ecrire
# atomiquement -- extraction demandee par les replis de la review Hermes,
# #22630, 14/11 : le protocole a grandi de 41 lignes) ; tapis_service.py la
# quatrieme (ce que le tapis sert : procedure des conteneurs, secours, sortie
# texte, #26926, 16/11) ; gh_selection.py la cinquieme (le chemin de selection
# leger : metadonnees seules, budget global, #27223, 18/11) ; tapis_avantages.py
# la sixieme (les deux priorites legeres du mandat du 18/11) ; tapis_universel.py
# la septieme (la rotation universelle, #27223) ; tapis_reverif.py la huitieme
# (re-decision des grains servis au fil tronque sur leur fil complet, #27179,
# 18/11) ; gh_issues.py la neuvieme (la lecture ciblee des issues nommees,
# une porte pour tous les lecteurs cibles, #27225, 18/11) ; tapis_leger.py la
# dixieme (la voie LEGERE du tirage : classement sur metadonnees, qualification
# sur fil complet, #27225, 18/11) ; tapis_qualification.py la onzieme (la
# qualification d'un grain servi : corps, fil complet, vagues -- extraite de
# tapis_leger.py pour tenir le plafond, #27225, 18/11) ; tapis_fil_complet.py
# la douzieme (le fil COMPLET des seuls candidats retenus : lever le doute de
# la fenetre, #27225, 18/11) ; tapis_prise_en_charge.py la treizieme (le CLI
# de la prise en charge, extrait pour tenir le plafond, #27225, 18/11) ;
# tapis_fenetre.py la quatorzieme (la FENETRE du pool classe et celle du
# fil : le bloc qui avance et le cas de la fenetre de 12, #27225, 18/11) ;
# tapis_vagues.py la quinzieme (les VAGUES de la prise en charge : la file
# se remplit, 4 vagues au plus, #27225, 18/11) ; tapis_lot.py la seizeieme
# (la lecture d'un LOT de candidats : un VERDICT par numero demande, 19/11) ;
# tapis_rotation.py la dix-septieme (la ROTATION par numero d'issue : le bloc
# servi et le tour qui se ferme, 19/11) ; tapis_diff.py la dix-huitieme (la
# PREUVE par le diff : un marqueur DESIGNE une PR a verifier, 19/11) ;
# tapis_perimetre.py la dix-neuvieme (le PERIMETRE : ce qu'un glob certifie,
# l'attribution de l'issue et la livraison complete -- extrait de tapis_diff.py
# pour tenir le plafond, 19/11) ; tapis_preuve.py la vingtieme (la PREUVE
# elle-meme : le diff ET l'etat de la PR -- extrait de tapis_diff.py pour
# tenir le plafond, 19/11) ; gh_lecture.py la vingt-et-unieme (la LECTURE :
# son conteneur, son echec et la mise a plat d'une issue -- extrait de
# gh_bulk.py pour tenir le plafond, 19/11) ; tapis_non_tente.py la
# vingt-deuxieme (le grain NON TENTE : propose, jamais qualifie -- ni verdict
# terminal, ni refus de lecture ; il ne fige pas le curseur, 19/11) ;
# tapis_etat_schema.py la vingt-troisieme (le SCHEMA de l'etat : les classes,
# l'etat neuf, les accesseurs, extrait de tapis_etat.py pour tenir le
# plafond, 19/11) ; tapis_etat_commit.py la vingt-quatrieme (le COMMIT qui a
# ecrit l'etat : l'etat est lie au code qui l'a produit, 19/11) ;
# tapis_entrelace.py la vingt-cinquieme (le LOT entrelace : primaire et
# reprise alternes, la reprise passe devant un tour sur deux, 19/11).
# gh_bulk.py pour tenir le plafond, 19/11).
# 18/11) ; tapis_dernier_grain.py la vingt-sixieme (le DERNIER GRAIN d'une issue --
# grain, passage, absence etablie ou non mesurable -- et la regle des SEANCES,
# extraite de tapis_equilibre.py pour que le module du classement tienne son
# plafond, #27242, 19/11) ; tapis_citations.py la vingt-septieme (les citations des
# PRs OUVERTES : le travail en cours compte comme une visite, #27338) ;
# belt_equite.py la vingt-quatrieme (l'equite du dispatch : un grain deja servi ne
# passe pas devant les premieres visites, #27338) ; tapis_acceptance.py la
# vingt-cinquieme (les criteres d'acceptation de #25082 mesures sur le service
# effectif, 20/11) ; tapis_assiette.py la vingt-sixieme (la composition du pool :
# feuilles contre conteneurs, #25082, 21/11) ; tapis_attente.py la vingt-septieme
# (les ecarts d'ATTENTE : la remise de main et la pause explicite -- extrait de
# tapis_rapide.py pour tenir le plafond quand la fusion avec main y ajoute les
# ecarts de fond, #27726, 22/11) ; tapis_leger_texte.py la vingt-huitieme (la
# SORTIE TEXTE de la voie leger -- extraite de tapis_leger.py pour que la greffe
# du cap de livraisons tienne le plafond, #21067, 22/11) ;
# tapis_cap_livraisons.py la vingt-neuvieme (le CAP DE LIVRAISONS EPIC rebranche
# sur la voie de tirage reelle, #21067, 22/11) ; tapis_labels.py la
# trentieme (les EXCLUSIONS EN DONNEES : la table des labels qui ecartent un
# grain -- l'urne de cloture et la pause, #28114, 23/11) ;
# tapis_occupation.py la trente-et-unieme (l'OCCUPATION d'un grain : l'urne de
# cloture et la PR qui le tient, #28090, 22/11) ; tapis_leger_rapport.py la
# trente-deuxieme (le RAPPORT du tirage leger -- extrait pour que le cumul des deux
# organes du tapis tienne le plafond, #28090 + #27223, 22/11) ;
# tapis_leger_texte_occupation.py la trente-troisieme (la SECTION OCCUPATION
# de la sortie texte -- meme raison, la fonction `texte` passait 60 lignes,
# 22/11) ;
# tapis_citations_merges.py la trente-quatrieme (la LECTURE des citations des
# commits MERGES -- extraite de gh_bulk.py pour que la CLE DE SERVICE tienne
# le plafond, #27393, 25/11);
#
# 27/11 : tapis_rapide.py passe de 521 a 523 lignes et tapis_attente.py de 78
# a 88, par la FUSION de #28440 (#28899) -- les deux portees du meme ecart
# vivent desormais dans un seul appel a quatre arguments : la LANE
# (`tapis_relache.motif`, extrait le 27/11) et les CHEMINS (`_vise`). Rien a
# extraire sans deplacer le probleme, mesure : `_vise` (13 lignes) vers
# `tapis_relache.py` le porterait a 103 pour un plafond de 100, et vers
# `claim_grammar.py` a 2346 pour son entree de `script_size_ceilings.d/`.
#
# 22/11) ; tapis_blocs.py la trente-quatrieme (les TAILLES du bloc : le quota
# des conteneurs, la part des grains, le nombre de blocs -- extraites de
# tapis_rotation.py pour que le repli chronologique et la rotation lisent la
# MEME arithmetique, 26/11 : le repli comptait 60 blocs pour 80 reels, et
# 115 issues sur 558 n'etaient jamais servies).
# 28/11, fusion de main dans #28768 (c0177) : tapis_repli.py passe de 157
# a 165 lignes (+8 : l'echeance de main, la cause de la branche, les deux
# phrases de docstring rendues, la lecture du cache extraite en `_cache` pour
# tenir la fonction sous 60 lignes) et tapis_rapide.py de 523 a 524 (+1 : la ligne
# d'import de `tapis_nature`, qui vient de la branche).
# 28/11, fusion de main dans #28768 (c0177) : tapis_repli.py reste a 166 lignes
# apres union de `tapis_borne` (echeance de main) et `tapis_blocs` (tailles
# partagees de la branche). Le releve a ete mesure sur l'arbre fusionne.
# 30/11, NOUVELLE fusion de main dans #28768 (arbre fusionne mesure ce jour) :
# tapis_repli.py passe de 166 a 169 lignes (+3 : l'union des deux camps -- le
# `_publier` et le `_cache` de main, le `_servir_bloc` de la branche -- et les
# trois lignes de commentaire qui documentent les deux releves). Le releve a
# ete mesure sur l'arbre fusionne, pas sur `origin/main` nu.
#
# 30/11 (#27726) : la regle RELACHEE est RETIREE -- un [RELEASED] sans
# condition ne gele plus rien (mesure du 30/11 : cinq issues REELLES
# relachees depuis moins de 3 jours, toutes `RELACHEE` avant, aucune apres).
# `tapis_attente.py` ne porte plus que la PAUSE (`attend:`) ;
# `tapis_relache.py`, `tapis_relache_motif.py` et `tapis_relache_forme.py`
# sont supprimes, et leurs tests avec eux. Le vocabulaire des motifs
# d'echec d'outil est conserve dans docs/reference/tapis-rapide.md.

# 10/12 (#28831) : tapis_tri_service.py la trente-cinquieme (la CLEF DE TRI
# DU SERVICE : claims, jamais visitees, conteneurs -- et l'ARBITRAGE I7, qui
# exempte les conteneurs de CONSOLIDATION de la composante `conteneur`).
# Extraite de tapis_rapide.py pour tenir le plafond : le module du tirage
# passe de 500 a 478 lignes (le service entier -- quota des conteneurs,
# second temps, tri final -- y passe avec la clef).
# `PART_CONTENEURS` est reexportee par tapis_rapide.py : `tapis_blocs.py`
# la lit toujours de la, son adresse ne change pas.
#
# 07/12 (#30978) : tapis_dernier_grain.py passe de 260 a 278 lignes (+18 : la
# lecture SANS LANE compte desormais comme une visite -- la constante
# `LANE_SANS_LANE`, la boucle de `compter_grains` qui range ces lectures sous
# cette pseudo-lane, et la phrase de docstring qui le dit ; la doctrine des
# grains est INCHANGEE, un marqueur de grain sans lane reste ecarte, et
# `tapis_compte.compter` comptait deja ces lectures). Rien a extraire : le
# comportement tient dans le compteur, et l'extraire le disperserait entre
# deux modules pour gagner huit lignes.
#
# 07/12 (#30742) : tapis_rapide.py passe de 494 a 497 lignes (+3 : le fil
# complet se lit desormais par la FENETRE, `tapis_fenetre.suffit`, qui tient
# compte de la TRONCATURE d'un corps -- l'absence d'un `Grain:` dans une
# fenetre coupee se lisait comme une absence ETABLIE (JAMAIS) au lieu de NON
# MESURABLE ; le correctif tient en une ligne de code, le reste est le
# commentaire qui le dit). Releve mesure sur l'arbre de la PR.
#
# 07/12 (#31094) : tapis_rapide.py passe de 497 a 500 lignes (+3 : l'INSTANT
# de la decision descend jusqu'a la regle LIVREE -- le dossier de cloture
# VIVANT (verdict KEEP) expire apres 48 h, comme dans le PICKER ; le
# parametre `maintenant` de `_livree` et la phrase de docstring qui le dit).
# Rien a extraire : la regle tient dans l'appel a la couture `tapis_livree`,
# qui est deja le SEAM de la grammaire des livraisons ; la mesurer ici
# disperserait la couture en deux modules pour gagner trois lignes.
# Releve mesure sur l'arbre de la PR.
#
# 30/12 (#35798, arbitrage du coordinateur) : la QUALIFICATION a sa propre
# enveloppe de temps, separee des 55 s du tirage. `tapis_borne.py` passe de
# 139 a 149 lignes (+10 : la constante `BUDGET_QUALIFICATION_S` et le renvoi
# a la borne propre) ; `tapis_fil_complet.py` passe de 100 a 107 lignes (+7 :
# le code de refus `NON_MESURE`, son motif et la constante qui le publie) ;
# `tapis_qualification.py` passe de 139 a 141 lignes (+2 : la phrase de
# docstring qui dit ce qu'est un refus faute de temps -- rien n'a ete
# mesure, le grain reste candidat).
# Rien a extraire : les trois ajouts sont des **coutures** de leur module --
# la borne, le refus fail-CLOSED, la qualification d'un grain. Les
# disperser dans un module voisin disperserait le contrat qu'ils portent
# (la separation des deux enveloppes, le vocabulaire des refus).
# 31/12 (#35889, revue du 31/12) : deux plafonds releves sur l'arbre de la
# PR, avec la raison de la croissance.
# - `tapis_joker.py` passe de 74 a 91 lignes (+17 : la MESURE paresseuse
#   `tapis_joker.mesure`, qui ne lit la liste des fichiers suivis que si un
#   perimetre porte un joker) ; le plafond passe de 80 a 95.
# - `tapis_diff.py` passe de 200 a 204 lignes (+4 : la meme mesure, prise
#   dans `decider` sur les perimetres de TOUS les marqueurs et sur
#   l'attribution) ; le plafond passe de 200 a 205.
# Rien a extraire : la mesure est la frontiere entre le module pur
# (`tapis_cumul`, qui ne doit mesurer que ce que l'appelant lui donne) et
# l'organe qui lit le depot ; l'extraire de `tapis_diff` la disperserait
# dans un module de plus pour gagner quatre lignes.
# Releve mesure sur l'arbre de la PR.
#
# 31/12 (#29540, tranche MED/guard) : le MOTIF de la preuve nomme l'etat
# MESURE des entrees non couvertes sur l'ARTEFACT suivi du depot -- avant,
# il se lisait comme une absence de fichier qui n'existait pas (mesure sur
# `origin/main` 549b6f37f46 : #29540, 8 entrees presentes ; #17437, 3 ;
# #16638, 4, presentees sous leur nom courant).
# - `tapis_diff.py` passe de 205 a 213 lignes (+8 : le parametre `artefact`
#   et sa propagation -- la couture de la mesure) ; le plafond passe de
#   205 a 213.
# - `tapis_qualification.py` passe de 141 a 140 lignes (-1 : la couture
#   de la mesure se paie sur le corps de la fonction, qui etait deja au
#   plafond de 60 lignes) ; le plafond passe de 141 a 140.
# - `tapis_fil_complet.py` passe de 107 a 108 lignes (+1 : le passage de
#   l'artefact a la confirmation sur le fil complet) ; le plafond passe
#   de 107 a 108.
# Ce qui est extrait : la LECTURE de l'artefact (la liste des fichiers
# suivis, la resolution des renommages, la phrase de l'etat) passe dans
# `scripts/coordination/tapis_artefact.py` (110 lignes, epingle dans
# `scripts/ci/script_size_ceilings.d/`). C'est la meme frontiere que celle
# que le releve du 31/12 (#35889) pose pour la mesure paresseuse : le
# module qui LIT le depot est separe du module qui DECIDE.
# Releve mesure sur l'arbre de la PR.
@pytest.mark.parametrize(("nom", "plafond"), [("gh_bulk.py", 260), ("tapis_rapide.py", 502),
                                              ("tapis_tri_service.py", 100),
                                              ("tapis_marqueurs.py", 130),
                                              ("tapis_hors_flotte.py", 60),
                                              ("gh_cache.py", 130),
                                              ("gh_cache_fichier.py", 60),
                                              ("tapis_service.py", 140),
                                              ("gh_selection.py", 140),
                                              ("tapis_avantages.py", 80),
                                              ("tapis_universel.py", 160),
                                              ("tapis_reverif.py", 120),
                                              ("gh_issues.py", 80),
                                              ("tapis_leger.py", 220),
                                              ("tapis_repli.py", 169),
                                              ("tapis_qualification.py", 140),
                                              ("tapis_fil_complet.py", 108),
                                              ("tapis_prise_en_charge.py", 90),
                                              ("tapis_fenetre.py", 70),
                                              ("tapis_vagues.py", 140),
                                              ("tapis_lot.py", 80),
                                              ("tapis_preuves.py", 80),
                                              ("tapis_rotation.py", 80),
                                              ("tapis_ancre.py", 140),
                                              ("tapis_avance.py", 60),
                                              ("tapis_non_tente.py", 60),
                                              ("tapis_etat.py", 95),
                                              ("tapis_etat_schema.py", 80),
                                              ("tapis_etat_commit.py", 100),
                                              ("tapis_entrelace.py", 40),
                                              ("tapis_retry.py", 50),
                                              ("tapis_tranche.py", 70),
                                              ("tapis_verdict.py", 50),
                                              ("tapis_composition.py", 60),
                                              ("tapis_position.py", 40),
                                              ("gh_lecture.py", 70),
                                              ("tapis_diff.py", 213),
                                              # 31/12 (#35889) : le perimetre porte les DEUX
                                              # regles -- le joker a un seul fichier suivi
                                              # et le registre des renommages -- apres la
                                              # fusion de `main` : 110 -> 132 lignes.
                                              ("tapis_perimetre.py", 132),
                                              ("tapis_preuve.py", 110),
                                              ("tapis_public.py", 40),
                                              ("tapis_dernier_grain.py", 278),
                                              ("tapis_citations.py", 40),
                                              ("belt_equite.py", 110),
                                              ("tapis_tete.py", 30),
                                              ("tapis_ecarts_fond.py", 50),
                                              ("tapis_voie_leger.py", 40),
                                              ("tapis_acceptance.py", 300),
                                              ("tapis_assiette.py", 200),
                                              ("tapis_attente.py", 40),
                                              ("tapis_leger_texte.py", 80),
                                              ("tapis_cap_livraisons.py", 160),
                                              ("tapis_borne.py", 149),
                                              ("tapis_labels.py", 120),
                                              ("tapis_occupation.py", 298),
                                              ("tapis_leger_rapport.py", 50),
                                              ("tapis_leger_texte_occupation.py", 33),
                                              ("tapis_blocs.py", 60),
                                              ("tapis_citations_merges.py", 60),
                                              ("tapis_lisibles.py", 100),
                                              ("tapis_joker.py", 95),
                                              # 31/12 (#29540) : la LECTURE de l'artefact
                                              # (liste des fichiers suivis, resolution des
                                              # renommages, phrase de l'etat) sort de
                                              # `tapis_diff.py` -- le module qui LIT le
                                              # depot est separe du module qui DECIDE.
                                              ("tapis_artefact.py", 110)])

def test_plafonds_de_lignes(nom, plafond):
    texte = (COORD / nom).read_text(encoding="utf-8")
    assert len(texte.splitlines()) <= plafond
    for noeud in ast.walk(ast.parse(texte)):
        if isinstance(noeud, ast.FunctionDef | ast.AsyncFunctionDef):
            assert noeud.end_lineno - noeud.lineno + 1 <= 60, noeud.name
