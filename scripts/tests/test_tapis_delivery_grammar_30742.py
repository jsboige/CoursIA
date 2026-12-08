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
