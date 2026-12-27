#!/usr/bin/env python3
"""Temoins de la forme « dossier de cloture » de l'organe #20183 (#20185).

**Ce qui est mesure.** Sous le login partage (`jsboige`), l'auteur ne distingue
plus un post de lane d'une remarque du mainteneur : c'est la FORME du corps qui
tranche. Les signatures de lane de `issue_concerns_analyse` ne voient le tag de
protocole que s'il **ouvre** le corps. Un post de flotte qui **cite** un tag
dans un chapeau (« Fermeture sur dossier [CLOSURE PREFLIGHT] CLOSE (c.X) :
… ») ne porte donc aucune signature : il tombe dans le seau des remarques user
et sort en `NON REPONDU` — un faux positif **affirme**, que la campagne
routerait vers une lane comme une question sans reponse.

**La mesure qui fonde le correctif** (corpus hors ligne de la cache de
l'organe, 2 976 fils lus le 2026-12-16) : **13 commentaires de cette forme dans
le corpus de cache**, dont **5 affirmaient `NON REPONDU`** — #11601 (deux fois),
#11703, #27130, #28880. Les cinq sont des posts de flotte (compte rendu de
cloture, correction d'une livraison, rapport d'instrument). Ce fichier en
reprend **6** en verbatim comme temoins (les 5 faux `NON REPONDU` plus
#18601, l'exemple de la recherche live) : deux mesures distinctes, jamais
confondues. Le seuil d'escalade de la campagne (« toute classe atteignant 3
occurrences d'une meme cause ») est donc atteint : la cause a produit un
organe, pas un refus ecrit.

**Ce que le correctif fait.** La forme est reconnue comme une signature de
lane **ambigue** : elle est ROUTEE vers `MANUAL_REVIEW`, jamais ecartee. Le
commentaire reste dans la liste (plancher fail-closed), mais il cesse d'etre
affirme comme « sans reponse ».

**Ce que le correctif ne fait pas.** Un tag de protocole cite dans une ligne
ulterieure ne change rien : la borne est la premiere ligne. Un tag en tete
reste `head-tag`. Une remarque du mainteneur sans tag reste `NON REPONDU`.
"""
from __future__ import annotations

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CI = HERE.parent / "ci"
if str(CI) not in sys.path:
    sys.path.insert(0, str(CI))

import issue_concerns_analyse as module  # noqa: E402

#: Les **six** formes verbatim temoins (premiere ligne du corps). Elles sont
#: recopiees du corpus, pas reecrites : la forme est le temoin. Cinq
#: affirmaient `NON REPONDU` a tort ; la sixieme (#18601) est l'exemple de la
#: recherche live.
FERMETURE_PREFLIGHT = (
    "Fermeture sur dossier [CLOSURE PREFLIGHT] CLOSE (c.6611703896) : "
    "4 tranches livrees et mesurees (c.6596147566), 0 sorry reel mesure ce "
    "jour sur geometry_lean, lake build vert 04/10 sans changement de chemins "
    "depuis, Concern 07/10 repondu (c.6042352101). Livraison citee : "
    "c.6603643690.")
RETRAIT_LABEL = (
    "Retrait du label `candidate-delivered` — umbrella NON delivree : le pool "
    "restant compte encore 189 notebooks 1200-2000 (propre acceptance), et "
    "les tranches sont actives (le [RELEASED] de 15:59:51Z a relache le "
    "chemin).")
CORRECTION_LIVRAISON = (
    "Correction du commentaire precedent : le numero de PR est **#13860** "
    "(pas 13859 — erreur de frappe dans le [DELIVERED] ci-dessus, le lien "
    "canonique : https://github.com/jsboige/CoursIA/pull/13860).")
FINDING_INSTRUMENT = (
    "**Finding instrument — la regle « module noir » fabrique des faux noirs "
    "sur les petits noms** (mesure firsthand ce cycle, scan au HEAD courant) "
    "— le detail est dans le [DONE] de la tranche.")
DOUBLON_RETIRE = (
    "Doublon retire : le dossier `[CLOSURE PREFLIGHT]` poste ici a 07:04Z "
    "etait mal forme (une ligne d'acceptance sans `->`), et l'organe l'avait "
    "refuse tout en le publiant. Le dossier refait est poste a la suite.")
COMPTE_RENDU_CLOTURE = (
    "**Compte rendu de cloture — po-2028:claudish (27/11 16:05Z). Deux "
    "echecs de contenu, chemin relache par le `[RELEASED]` de 15:59:51Z.** "
    "Ce qui s'est passe est lu dans le fil.")

#: Les six formes verbatim, et l'issue sur laquelle elles ont ete relevees.
FORMES_MESUREES = (
    (18601, FERMETURE_PREFLIGHT),
    (11601, RETRAIT_LABEL),
    (11601, CORRECTION_LIVRAISON),
    (11703, FINDING_INSTRUMENT),
    (27130, DOUBLON_RETIRE),
    (28880, COMPTE_RENDU_CLOTURE),
)


def c(cid: int, body: str, created_at: str = "2026-11-03T18:06:21Z",
      author: str = "jsboige"):
    """Un commentaire, dans le modele du module."""
    return module.Comment(
        id=cid, author=author, created_at=created_at, body=body)


def rapport(numero: int, commentaires):
    """Le rapport d'un fil, dans le modele du module."""
    return module.analyse_comments(
        numero, commentaires, module.CLASSES, state="open", closed_at=None)


def test_les_six_formes_verbatim_ne_sont_plus_affirmees_sans_reponse():
    """Chaque forme temoin cesse d'etre `NON REPONDU`."""
    for numero, corps in FORMES_MESUREES:
        constats = rapport(numero, [c(1, corps)]).remarks
        assert len(constats) == 1, (numero, corps[:60])
        assert constats[0].status == "MANUAL_REVIEW", (
            numero, corps[:60], constats[0].status)


def test_les_six_formes_verbatim_sont_vues_comme_une_signature_ambigue():
    """La forme est une SIGNATURE de lane, ambigue : elle est routee, pas ecartee."""
    for numero, corps in FORMES_MESUREES:
        signature = module.lane_signature(corps)
        assert signature == "protocol-tag-in-lead-in", (numero, signature)


def test_un_point_d_interrogation_dans_le_chapeau_retire_la_signature():
    """Le `?` du chapeau est le signe du mainteneur : il elimine la signature.

    P3 de la revue NanoClaw : la sous-detection induite (un `?` dans une
    citation ou une URL) n'est pas mesuree, mais le retour est `NON REPONDU`
    (aucune exclusion) — le choix est nomme ici pour qu'il ne soit pas lu
    comme un oubli.
    """
    corps = ("Reprise du dossier [CLOSURE PREFLIGHT] : la mesure est-elle "
             "repetee ? (c.6611703896)")
    assert module.lane_signature(corps) != "protocol-tag-in-lead-in"
    constat = rapport(19898, [c(1, corps)]).remarks[0]
    assert constat.status == "NON REPONDU"


def test_une_signature_ambiguente_ne_dit_pas_que_c_est_un_ecartement():
    """Le plancher fail-closed : le constat reste dans la liste."""
    constat = rapport(18601, [c(1, FERMETURE_PREFLIGHT)]).remarks[0]
    assert constat.proof is None
    assert constat.status in {"MANUAL_REVIEW", "REPONDU"}


def test_une_remarque_du_mainteneur_sans_tag_reste_non_repondue():
    """Controle negatif : le correctif ne touche pas les vraies remarques."""
    remarque = ("Il faut reprendre la mesure du cout sur la serie entiere, "
                "sans echantillon.")
    constat = rapport(19898, [c(1, remarque)]).remarks[0]
    assert constat.status == "NON REPONDU"


def test_un_tag_cite_dans_une_ligne_ulterieure_ne_change_rien():
    """La borne est la premiere ligne : un tag cite plus bas n'est pas vu."""
    corps = ("Il faut reprendre la mesure du cout sur la serie entiere.\n"
             "Le [DELIVERED] de la tranche cite plus haut fait foi.")
    constat = rapport(19898, [c(1, corps)]).remarks[0]
    assert constat.status == "NON REPONDU"


def test_un_tag_en_tete_reste_head_tag():
    """Le tag en tete garde sa signature et son statut (pas de regression)."""
    corps = "**[INFO] Pli 1, sub-grain 1 — journal livre** — PR #20456."
    assert module.lane_signature(corps) == "head-tag"
    constat = rapport(18205, [c(1, corps)]).remarks[0]
    assert constat.status == "MANUAL_REVIEW"


def test_un_post_de_lane_avec_sa_signature_reste_ecarte():
    """Controle negatif : une signature certaine ecarte toujours le post."""
    corps = ("Rapport de `myia-po-2024:CoursIA-2`, la cartographie est "
             "verifiee sur main (c.125).")
    rapport_ = rapport(19898, [c(1, corps)])
    assert rapport_.remarks == []
    assert rapport_.excluded.get("seat-token") == 1


def test_une_question_du_mainteneur_qui_cite_un_dossier_reste_une_remarque():
    """Controle negatif (doctrine du depot) : une question qui cite un tag
    reste une remarque a traiter — elle n'est ni ecartee, ni adoucie."""
    corps = "Pourquoi ce dossier [CLOSURE PREFLIGHT] est-il clos ?"
    assert module.lane_signature(corps) == ""
    constat = rapport(1, [c(1, corps)]).remarks[0]
    assert constat.status == "NON REPONDU"


def test_le_dossier_hors_flotte_garde_sa_signature():
    """Le dossier structure de la session hors flotte garde son nom de signature."""
    corps = ("Hors flotte — dossier de cloture du 2026-12-01\n"
             "[CLOSURE PREFLIGHT]\n"
             "schema: 1\n"
             "lane: astra:CoursIA\n"
             "les 4 tranches sont livrees.")
    assert module.lane_signature(corps) == "astra-closure-preflight"


def test_un_acquittement_de_lane_ne_repond_pas_toujours():
    """Le plancher de substance ne bouge pas : un accuse nu ne referme rien."""
    constat = rapport(19898, [
        c(1, "Concern: la compilation des notebooks du pli 2 echoue."),
        c(2, "Concern pris en compte.", author="myia-ai-01"),
    ]).concerns[0]
    assert constat.status == "NON REPONDU"
    assert constat.proof is None
