"""La grammaire canonique des livraisons, lue par le tapis (#30742).

Le tapis decidait qu'une issue etait « servable » alors que son fil portait
une livraison : deux parseurs de marqueurs vivaient en parallele, le parseur
etroit de `tapis_marqueurs` et la grammaire canonique
`coordination/delivery_grammar.py`. Trois instances mesurees, lues sur le fil
complet :

- **#29938** -- le fil porte un dossier `[CLOSURE PREFLIGHT]` de verdict
  `CLOSE` et un `[RELEASED]` ; le parseur etroit n'y voyait aucun marqueur de
  livraison, l'issue etait servie ;
- **#29987** -- le fil porte un `[DELIVERED]` de TRANCHE puis un
  `[INFO] candidate-delivered` ; l'attestation de l'issue entiere n'etait lue
  que dans le DERNIER commentaire, et le marqueur de tranche ne livre pas
  l'issue ;
- **#11556** -- meme forme, plus loin dans le fil.

Ces tests verrouillent la lecture : la grammaire est l'unique source, elle
NOMME la forme de l'evenement, et le tapis en tire l'ecart LIVREE. Aucun test
ne touche le reseau.

La decision #30742 ne change pas la grammaire elle-meme (les formes et leurs
sens sont ceux de #24461) : elle change QUI LA LIT. `delivery_grammar` expose
desormais l'evenement et sa FORME, et le tapis n'a plus de parseur parallele.
"""
from __future__ import annotations

import sys
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import delivery_grammar as dg
from coordination import fil_tronque, gh_lecture, tapis_diff, tapis_fenetre
from coordination import tapis_marqueurs, tapis_rapide


LANE = "myia-po-2024:CoursIA"
AUTRE = "myia-ai-01:CoursIA-2"

DOSSIER = "\n".join([
    "[CLOSURE PREFLIGHT]",
    "schema: 1",
    "lane: myia-po-2025:CoursIA-2",
    "issue: 29938",
    "verdict: CLOSE",
    "acceptance:",
    "  - La commande verifiee est `git fetch origin main --quiet`.",
    "residue: none",
    "open-prs: 0",
    "comments-reviewed: 0",
    "[/CLOSURE PREFLIGHT]",
])

ATTESTATION = ("[INFO] candidate-delivered -- lane myia-po-2024:CoursIA\n\n"
               "L'issue est livree sur `main` par la PR #29989.")

#: Le meme dossier, de verdict KEEP : la cloture est EN COURS (#31094).
DOSSIER_KEEP = DOSSIER.replace("verdict: CLOSE", "verdict: KEEP")

TRANCHE = (f"[DELIVERED] lane {AUTRE} -- paths: scripts/coordination/merge_ready.py, "
           "scripts/tests/test_merge_ready_open_claims_cache.py")

EPIC = f"[DELIVERED] lane {AUTRE} -- PR #99"


def _commentaire(body: str, quand: str) -> dict:
    return {"created_at": quand, "author": "jsboige", "body": body}


def _fil(corps: list[str]) -> list[dict]:
    return [_commentaire(body, f"2026-12-{10 + i:02d}T00:00:00Z")
            for i, body in enumerate(corps)]


def _etat(numero: int = 7):
    return tapis_rapide.Etat(numero=numero, titre="Grain", labels=[],
                              cree_le="2026-12-01T00:00:00Z", parent=None,
                              famille=0, conteneur=False, consolidation=False)


def _livree(fil: list[dict]):
    """L'ecart LIVREE que le tapis tire du fil, ou None."""
    e = _etat()
    evts = tapis_marqueurs.evenements(fil)
    return tapis_rapide._livree({"comments": fil}, e, evts)


# --- la grammaire NOMME la forme de l'evenement ------------------------------


def test_une_attestation_est_nommee_attestation():
    index, forme = dg.delivery_event([ATTESTATION])
    assert (index, forme) == (0, dg.FORME_ATTESTATION)


def test_un_dossier_de_cloture_est_nomme_dossier():
    index, forme = dg.delivery_event([DOSSIER])
    assert (index, forme) == (0, dg.FORME_DOSSIER)


def test_une_livraison_epic_est_nommee_epic():
    index, forme = dg.delivery_event([EPIC])
    assert (index, forme) == (0, dg.FORME_EPIC)


def test_une_tranche_ne_porte_aucun_evenement():
    """Une livraison bornee ne livre qu'une tranche : elle n'arme rien."""
    assert dg.delivery_event([TRANCHE]) == (None, dg.FORME_AUCUNE)


def test_une_retractation_est_nommee_revoked():
    assert dg.delivery_event(["[NOT-DELIVERED] lane x"])[1] == dg.FORME_REVOKED


def test_le_dernier_evenement_prime_et_son_index_est_donne():
    """L'index dit QUEL commentaire porte l'evenement : c'est lui qui date."""
    index, forme = dg.delivery_event([ATTESTATION, TRANCHE, DOSSIER])
    assert (index, forme) == (2, dg.FORME_DOSSIER)


# --- le tapis lit la grammaire, plus un parseur parallele --------------------


def test_le_dossier_de_cloture_ecarte_le_grain():
    """#29938 : le dossier `[CLOSURE PREFLIGHT]` CLOSE sort le grain du tapis."""
    motif = _livree(_fil([DOSSIER]))
    assert motif, "un dossier de cloture CLOSE ecarte le grain"
    assert "CLOSURE PREFLIGHT" in motif


def test_une_attestation_anterieure_ecarte_le_grain():
    """#29987 : l'attestation ne doit pas etre le DERNIER commentaire."""
    motif = _livree(_fil([TRANCHE, ATTESTATION, "un commentaire de suivi"]))
    assert motif, "l'attestation de l'issue entiere ecarte le grain"
    assert "candidate-delivered" in motif


def test_une_attestation_non_derniere_ecarte_le_grain():
    """L'attestation vaut meme entouree d'autres commentaires."""
    assert _livree(_fil([ATTESTATION, "un commentaire de suivi"]))


def test_une_reprise_ulterieure_rouvre_le_fil():
    """Une reprise apres l'evenement de livraison rend le grain servable."""
    assert _livree(_fil([ATTESTATION, f"[CLAIMED] lane {AUTRE} -- reprise"])) is None


def test_une_retractation_desarme_l_attestation():
    assert _livree(_fil([ATTESTATION, "[NOT-DELIVERED] lane x"])) is None


def test_un_fil_sans_livraison_n_ecarte_rien():
    assert _livree(_fil(["une simple visite"])) is None


def test_un_conteneur_n_est_pas_ecarte_par_une_tranche():
    """Un conteneur livre une tranche : l'ecart LIVREE ne le prend pas."""
    e = _etat()
    e.conteneur = True
    evts = tapis_marqueurs.evenements(_fil([TRANCHE]))
    assert tapis_rapide._livree({"comments": _fil([TRANCHE])}, e, evts) is None


# --- le dossier VIVANT (KEEP) expire, comme dans le picker (#31094) ---------


def _livree_a(fil: list[dict], maintenant):
    """L'ecart LIVREE a un instant donne, ou None."""
    e = _etat()
    evts = tapis_marqueurs.evenements(fil)
    return tapis_rapide._livree({"comments": fil}, e, evts, maintenant)


def test_le_dossier_keep_expire_apres_48h():
    """#31094 : un dossier de cloture VIVANT oublie ne bloque plus l'urne.

    Le PICKER expire le dossier KEEP apres 48 h (`CONSOLIDATION_LAG_H`,
    `pick_idle_grain.py:9579`) : le tapis rapide applique la meme regle, pour
    que les deux organes decrivent le meme etat du monde.
    """
    fil = [_commentaire(DOSSIER_KEEP, "2026-12-04T00:00:00Z")]
    maintenant = datetime(2026, 12, 7, 0, 0, tzinfo=timezone.utc)  # 72 h
    assert _livree_a(fil, maintenant) is None, "le dossier KEEP a expire"


def test_le_dossier_keep_expire_a_la_borne_exacte_de_48h():
    """La borne EXACTE : 48 h pile expire, 47 h 59 min retient.

    Le PICKER compare `age_h >= CONSOLIDATION_LAG_H` (`pick_idle_grain.py`,
    borne `>=`). Sans ce cas, une implementation stricte (`>`) passerait la
    suite : les deux autres cas sont a 72 h et a 1 h, jamais a la borne. La
    parite des deux organes se joue sur CETTE valeur-la -- c'est le seul point
    ou ils peuvent diverger.
    """
    pile = [_commentaire(DOSSIER_KEEP, "2026-12-07T00:00:00Z")]
    assert _livree_a(pile, datetime(2026, 12, 9, 0, 0, tzinfo=timezone.utc)) is None, (
        "48 h pile : le dossier KEEP a expire, comme dans le picker")
    juste_avant = [_commentaire(DOSSIER_KEEP, "2026-12-07T00:01:00Z")]
    assert _livree_a(juste_avant, datetime(2026, 12, 8, 23, 59, tzinfo=timezone.utc)), (
        "47 h 59 min : le dossier KEEP retient encore l'issue")


def test_le_dossier_keep_retenu_avant_48h():
    """Avant 48 h, le dossier KEEP retient l'issue : il n'est pas expire."""
    fil = [_commentaire(DOSSIER_KEEP, "2026-12-07T00:00:00Z")]
    maintenant = datetime(2026, 12, 7, 1, 0, tzinfo=timezone.utc)  # 1 h
    motif = _livree_a(fil, maintenant)
    assert motif, "le dossier KEEP retient encore l'issue"
    assert "KEEP" in motif


def test_le_dossier_close_n_expire_pas():
    """Un dossier CLOSE est TERMINAL : il ne retient l'issue que pour toujours.

    Le picker rend `stamp=None` sur un dossier CLOSE (mesure #19253) : la regle
    des 48 h ne peut pas l'atteindre. Le tapis dit la meme chose.
    """
    fil = [_commentaire(DOSSIER, "2026-11-27T00:00:00Z")]
    maintenant = datetime(2026, 12, 7, 0, 0, tzinfo=timezone.utc)  # 10 jours
    assert _livree_a(fil, maintenant), "un dossier CLOSE ne expire pas"


def test_une_date_inconnue_ne_expire_pas():
    """Fail-CLOSED : un dossier dont on ne sait pas QUAND il a ete pose retient
    encore l'issue. Une date illisible ne vaut pas « expire »."""
    fil = [{"body": DOSSIER_KEEP, "created_at": None, "author": "jsboige"}]
    maintenant = datetime(2026, 12, 7, 0, 0, tzinfo=timezone.utc)
    assert _livree_a(fil, maintenant), "sans date, rien n'expire"


def test_sans_horloge_le_dossier_keep_retenu():
    """Sans instant de decision, aucune expiration n'est presumee."""
    fil = [_commentaire(DOSSIER_KEEP, "2026-12-04T00:00:00Z")]
    assert _livree_a(fil, None), "le module ne presume pas d'heure"


# --- la preuve par le diff ne retire plus une attestation --------------------


def test_le_diff_ne_retire_pas_une_attestation():
    """Une attestation ne designe aucune PR : le diff n'a rien a contredire.

    L'affirmation est la meme que celle du LABEL `candidate-delivered`, qui
    ecarte deja l'issue du service : le commentaire et le label ne peuvent pas
    dire deux choses contraires (#30742).
    """
    e = _etat()
    fil = _fil([ATTESTATION])
    code = tapis_diff.decider(e, fil, "LIVREE", None)
    assert code == "LIVREE", "l'attestation du fil tient"
    assert e.motif, "l'ecart nomme ce qui atteste"


def test_le_diff_retire_toujours_un_marqueur_sans_preuve():
    """Le marqueur qui DESIGNE une PR reste sous la decision du diff.

    Une livraison epic-wide sans PR verifiable ne prouve rien : l'issue
    reste dans la rotation (invariant de la reprise, #28114).
    """
    e = _etat()
    fil = _fil([EPIC])
    code = tapis_diff.decider(e, fil, "LIVREE", None)
    assert code is None, "sans preuve, le marqueur ne retire rien"
    assert any("aucune livraison verifiable" in n for n in e.notes), e.notes


# --- l'etat de la grammaire est INCHANGE -------------------------------------


def test_l_etat_de_la_grammaire_est_inchange():
    assert dg.delivery_state([ATTESTATION]) == dg.ATTESTED
    assert dg.delivery_state([DOSSIER]) == dg.ATTESTED
    assert dg.delivery_state([EPIC]) == dg.ATTESTED
    assert dg.delivery_state([TRANCHE]) == dg.NONE
    assert dg.delivery_state([ATTESTATION, "[NOT-DELIVERED] lane x"]) == dg.REVOKED
    assert dg.delivery_state([]) == dg.NONE


def test_une_tranche_ne_desarme_pas_une_livraison_anterieure():
    """#24461 (c) point 3 : une tranche ne desarme rien."""
    assert dg.delivery_state([ATTESTATION, TRANCHE]) == dg.ATTESTED


# --- la TRONCATURE : la fenetre est complete en nombre, pas en contenu --------


def _node(body: str) -> dict:
    return {"body": body, "createdAt": "2026-12-03T21:14:00Z",
            "author": {"login": "jsboige"}}


def test_la_lecture_groupee_marque_un_corps_tronque():
    """Le corps coupe est MARQUE : la fenetre saura qu'elle ne l'a pas tout lu."""
    long = "x" * (fil_tronque.TRONCATURE_COMMENTAIRE + 1)
    issue = gh_lecture.issue({"number": 1, "title": "G", "body": "",
                               "comments": {"totalCount": 1,
                                            "nodes": [_node(long), _node("court")]}})
    tronques = [c for c in issue["comments"] if c["tronque"]]
    assert len(tronques) == 1, "un seul corps est coupe"
    assert len(tronques[0]["body"]) == fil_tronque.TRONCATURE_COMMENTAIRE
    assert not issue["comments"][1]["tronque"]


def test_une_fenetre_avec_un_corps_tronque_n_est_pas_le_fil_complet():
    """La fenetre compte tous les commentaires mais n'en a pas lu le contenu.

    Instance #29938 mesuree : le dossier de cloture (`[CLOSURE PREFLIGHT]`,
    verdict CLOSE) disparait du corps coupe, et l'issue livree revenait dans
    la rotation. La fenetre doit donc etre relue -- complete.
    """
    long = "y" * (fil_tronque.TRONCATURE_COMMENTAIRE + 1)
    it = {"comments_total": 2,
          "comments": [fil_tronque.commentaire(_node(long)),
                       fil_tronque.commentaire(_node("court"))]}
    assert tapis_fenetre.suffit(it) is False, "la fenetre tronquee n'est pas le fil"
    entiers = {"comments_total": 2,
               "comments": [fil_tronque.commentaire(_node("court")),
                            fil_tronque.commentaire(_node("court"))]}
    assert tapis_fenetre.suffit(entiers) is True, "controle : sans troncature, rien ne change"


def test_le_dossier_de_cloture_est_lu_sur_le_fil_complet():
    """#29938 : le dossier n'est visible que sur le fil complet (non coupe).

    Le corps reel du dossier est coupe par la lecture groupee AVANT son tag de
    fin : le parseur canonique (`check_closure_dossier`) le refuse alors, et
    l'issue livree redevient « servable ». Sur le fil complet, il est lu.
    """
    dossier_long = DOSSIER.replace(
        "  - La commande verifiee est `git fetch origin main --quiet`.",
        "  - La commande verifiee est `git fetch origin main --quiet`.\n  - "
        + "z" * fil_tronque.TRONCATURE_COMMENTAIRE)
    coupe = fil_tronque.commentaire(_node(dossier_long))
    complet = dossier_long
    assert len(coupe["body"]) == fil_tronque.TRONCATURE_COMMENTAIRE
    assert coupe["tronque"] is True
    assert dg.delivery_event([coupe["body"]], dossier=True)[1] == dg.FORME_AUCUNE, \
        "le corps coupe ne porte pas de dossier"
    assert dg.delivery_event([complet], dossier=True)[1] == dg.FORME_DOSSIER
