#!/usr/bin/env python3
"""L'ecart LIVREE, decide par la GRAMMAIRE canonique des livraisons (#30742).

Le tapis decidait qu'une issue etait « servable » alors que son fil portait
une livraison : deux parseurs de marqueurs vivaient en parallele, le parseur
etroit de `tapis_marqueurs` et la grammaire canonique
`coordination/delivery_grammar.py`. Trois instances mesurees, lues sur le fil
complet : #29938 (dossier `[CLOSURE PREFLIGHT]` de verdict `CLOSE`), #29987 et
#11556 (`[INFO] candidate-delivered`).

Ce module est la couture entre les deux : il lit la grammar unique et rend
ce que le tapis en fait -- un ecart, ou rien. Il ne reimplemente aucune
forme : la grammaire les nomme, et ce module ne fait que les choisir.

Quatre lectures, et le sens de chacune est dit :

- `motif` : l'ecart LIVREE du fil, ou None ;
- `atteste_sans_pr` : le fil atteste-t-il une livraison **sans designer de
  PR** ? alors le diff n'a rien a verifier, et rien a contredire ;
- `forme` : la FORME du dernier evenement de livraison du fil ;
- `reste_annonce` : le marqueur de livraison **lui-meme** nomme-t-il un reste
  ? alors la livraison est une **tranche** (#32138).

Le module est un SEAM : `tapis_rapide.py` et `tapis_diff.py` l'importent, il
ne les importe pas (pas de cycle).
"""
from __future__ import annotations

import re
from datetime import datetime, timedelta

from coordination import delivery_grammar
from coordination import requalify_merged_exclusions
from coordination import tapis_lisibles
from coordination.tapis_marqueurs import _JAMAIS, Evt, _dt, _rouverte


#: Les formes qui attestent l'issue ENTIERE, sans designer de PR.
FORMES_SANS_PR = (delivery_grammar.FORME_ATTESTATION, delivery_grammar.FORME_DOSSIER)

#: Le MOT de chaque forme : ce que l'ecart dit a la lane qui le lit.
MOTS = {
    delivery_grammar.FORME_DOSSIER:
        "dossier [CLOSURE PREFLIGHT] (verdict CLOSE) : la livraison est acquise",
    delivery_grammar.FORME_ATTESTATION:
        "attestation [INFO] candidate-delivered : l'issue entiere est livree",
    delivery_grammar.FORME_EPIC:
        "livraison epic-wide ([DELIVERED] sans paths:) : l'issue est livree",
}

#: Les deux mots d'un DOSSIER de cloture : le VERDICT decide du sens.
#: Un dossier de verdict KEEP ne dit PAS « la livraison est acquise » -- la
#: cloture est EN COURS : le mot affiche suit le verdict lu dans le corps du
#: dossier. La formule KEEP est celle de
#: `delivery_grammar.delivery_motif`, qui en est la source unique.
MOTS_DOSSIER = {
    "CLOSE": MOTS[delivery_grammar.FORME_DOSSIER],
    "KEEP": ("dossier `[CLOSURE PREFLIGHT]` VIVANT (verdict KEEP) : la cloture "
             "est en cours, l'issue n'est pas un grain de production"),
}


def mot_forme(forme: str, verdict: str | None = None) -> str:
    """Le mot d'une forme de livraison -- le meme, partout ou il est dit.

    `verdict` est le verdict du dossier de cloture (`CLOSE` ou `KEEP`) : il
    n'a de sens que pour la forme `dossier`, et c'est lui qui choisit le mot.
    Un evenement de dossier n'existe que lorsque le verdict a PARSE (les
    deux seuls sont `CLOSE` et `KEEP`, cf `delivery_grammar._events`) : le
    repli sur le mot CLOSE n'est donc pas un cas vivant.
    """
    if forme == delivery_grammar.FORME_DOSSIER:
        return MOTS_DOSSIER.get(verdict or "", MOTS_DOSSIER["CLOSE"])
    return MOTS.get(forme, "livraison attestee par le fil : l'issue est livree")


def forme(comments: list[dict]) -> str:
    """La FORME du dernier evenement de livraison du fil."""
    return delivery_grammar.delivery_event(
        [c.get("body") or "" for c in comments], dossier=True)[1]


def mot_evenement(comments: list[dict]) -> str:
    """Le MOT du DERNIER evenement de livraison du fil.

    La FORME ne suffit pas : un DOSSIER de cloture porte deux verdicts de sens
    opposes -- `CLOSE` (la livraison est acquise) et `KEEP` (la cloture est en
    cours). Le mot dit le verdict lu dans le corps du dossier, jamais un mot
    unique applique aux deux.
    """
    bodies = [c.get("body") or "" for c in comments]
    index, forme_evenement = delivery_grammar.delivery_event(bodies, dossier=True)
    verdict = None
    if forme_evenement == delivery_grammar.FORME_DOSSIER and index is not None:
        verdict = delivery_grammar.closure_dossier_verdict(bodies[index])
    return mot_forme(forme_evenement, verdict)


def atteste_sans_pr(comments: list[dict]) -> bool:
    """Le fil atteste-t-il une livraison qui ne designe aucune PR ?

    Une ATTESTATION (`[INFO] candidate-delivered`) et un DOSSIER de cloture
    (`[CLOSURE PREFLIGHT]`) affirment l'issue ENTIERE : ils ne designent pas
    de PR a verifier, et le diff n'a donc rien a dire sur eux. C'est la meme
    affirmation que le LABEL `candidate-delivered`, qui ecarte deja l'issue
    du service : le commentaire et le label ne peuvent pas dire deux choses
    contraires.
    """
    return forme(comments) in FORMES_SANS_PR


def dossier_vivant_expire(quand: datetime | None,
                          maintenant: datetime | None) -> bool:
    """Le dossier de cloture VIVANT a-t-il expire ?

    Un dossier de verdict KEEP (la cloture EN COURS) retient l'issue
    pendant 48 h, puis n'expire plus : la regle du PICKER (#22500), portee
    ici pour que les deux organes disent la meme chose (#31094). Un
    dossier CLOSE est TERMINAL et n'expire jamais -- seule la regle du
    KEEP est portee.

    Fail-CLOSED : une date INCONNUE ne vaut pas « expire » -- un dossier
    dont on ne sait pas quand il a ete pose retient encore l'issue.
    """
    if quand is None or maintenant is None:
        return False
    age = maintenant - quand
    return age >= timedelta(hours=delivery_grammar.EXPIRATION_DOSSIER_VIVANT_H)


def motif(comments: list[dict], evts: list[Evt],
          maintenant: datetime | None = None) -> str | None:
    """L'ecart LIVREE du fil, ou None si le fil n'atteste aucune livraison.

    Une reprise posterieure rouvre l'issue : l'evenement de livraison est
    date, et `_rouverte` dit si le fil a ete repris apres lui.

    `maintenant` est l'instant de la decision : il sert a la regle
    d'expiration du dossier VIVANT (KEEP), qui expire apres 48 h comme
    dans le PICKER (#31094). Sans `maintenant`, aucune expiration n'est
    appliquee : le module ne presume pas d'heure.
    """
    bodies = [c.get("body") or "" for c in comments]
    index, forme_evenement = delivery_grammar.delivery_event(bodies, dossier=True)
    if forme_evenement in (delivery_grammar.FORME_AUCUNE,
                           delivery_grammar.FORME_REVOKED):
        return None
    date_evenement = _dt(comments[index].get("created_at"))
    quand = date_evenement or _JAMAIS
    if _rouverte(evts, quand):
        return None
    # Le mot dit le VERDICT du dossier lu dans le corps (CLOSE ou KEEP) :
    # un dossier KEEP ne dit pas « la livraison est acquise ».
    verdict = None
    if forme_evenement == delivery_grammar.FORME_DOSSIER:
        verdict = delivery_grammar.closure_dossier_verdict(bodies[index])
        # Un dossier VIVANT expire : au-dela de 48 h, il ne retient plus
        # l'issue, exactement comme dans le PICKER (#31094).
        if verdict == "KEEP" and dossier_vivant_expire(date_evenement, maintenant):
            return None
    return mot_forme(forme_evenement, verdict)


def note_preuve_pendante(comments: list[dict]) -> str | None:
    """Le marqueur **designe** une PR : la preuve de la livraison est son diff.

    Un `[DELIVERED] ... PR #N -- paths: ...` n'est **pas** une preuve de
    livraison : il **designe** la PR a verifier -- c'est la doctrine ecrite
    dans le bandeau de `coordination.tapis_diff`.

    La voie leger n'a pas le diff : elle ne peut donc pas dire « qualifie »,
    ni promettre « le claimer (paths:) puis le servir » quand la porte de
    claim **refuse** ce claim (le claim livre reste verrouille sur les chemins
    livres). Elle **nomme la preuve qui manque**, pour que la lane verifie
    avant de servir.

    Une livraison qui ne designe aucune PR (attestation, dossier de cloture)
    n'a rien a verifier : la note est alors absente.
    """
    ev = tapis_lisibles.derniere(comments)
    if ev is None:
        return None
    pr = tapis_lisibles.pr_designee(tapis_lisibles.ligne(ev))
    if not pr:
        return None
    return (f"livraison designee a la PR #{pr} : la preuve de la livraison est "
            "le diff de la PR, pas le fil -- la verifier "
            "(scripts/coordination/tapis_prise_en_charge.py) avant de servir ; "
            "la tranche livree ne se re-sert pas")


#: La NEGATION qui neutralise un reste annonce (#32138) : « il ne reste
#: rien », « aucun reste », « plus rien a faire », « pas de tranche
#: suivante ». Elle ne lit que la PROPOSITION qui porte le mot du reste :
#: une negation voisine d'un autre constat ne le nie pas.
NEGATION = re.compile(
    r"(aucun(?:e)?\s+(?:reste|travail|tranche|t[âa]che|point|mesure)\b"
    r"|\bpas\s+de\s+(?:reste|travail|tranche|t[âa]che)\b"
    r"|\bplus\s+(?:rien|de\s+(?:reste|travail|tranche|t[âa]che))\b"
    r"|\bne\s+rest(?:e|ent)\s+(?:rien|aucun|pas)\b"
    r"|\brien\s+a\s+\w+\b"
    r"|\bsans\s+(?:reste|travail|tranche|t[âa]che)\b)",
    re.IGNORECASE)


def _propositions(phrase: str) -> list[str]:
    """Les propositions d'une phrase, decoupees aussi sur « , » et « -- ».

    La famille decoupe deja le texte en phrases (points, retours a la ligne,
    points-virgules) ; la negation, elle, se lit au niveau de la **proposition** :
    une negation posee dans un membre de phrase ne nie pas le reste nomme dans
    un autre membre.
    """
    parties = re.split(r"\s*(?:,|--)\s*", phrase or "")
    return [p.strip() for p in parties if p and p.strip()]


def _reste_non_nie(phrase: str) -> bool:
    """La phrase porte-t-elle une occurrence de REQUI **hors negation** ?

    Seules les propositions qui portent un mot de REQUI sont examinees : une
    negation voisine (membre sans REQUI, ou membre dont le reste est nie) ne
    doit pas masquer le reste reel d'un autre membre. Si aucune proposition
    ne porte REQUI -- cas qui ne sort pas du detecteur de la famille -- la
    phrase entiere reste l'oracle, fail-CLOSED.
    """
    porteurs = [p for p in _propositions(phrase)
                if requalify_merged_exclusions.REQUI.search(p)]
    if not porteurs:
        porteurs = [phrase]
    return any(not NEGATION.search(p) for p in porteurs)


def reste_annonce(marqueur: str) -> str | None:
    """La phrase du marqueur de livraison qui annonce un reste, ou None (#32138).

    Le detecteur est celui de la **famille**, appele et non reecrit :
    `coordination.requalify_merged_exclusions.preuves_reste_fenetre` -- la
    conjonction `REQUI` (le mot du reste) + `CONTEXTE` (le reste **de
    quoi**). Seul le **garde-fou de negation** est local : une proposition
    de negation (« aucun reste », « il ne reste rien », « plus rien a
    faire », « pas de tranche suivante ») ne degrade pas une livraison
    complete, et elle ne masque jamais un reste annonce par un membre voisin.

    Le texte lu est le **marqueur de livraison lui-meme** -- la declaration
    de la lane, ecrite au moment de la livraison. Les garde-fous de la
    famille sur les phrases *posterieures au merge* ne sont pas concernes :
    ils gardent la surface « PR MERGEE cite l'issue », pas la preuve par le
    diff.
    """
    for phrase, _fenetre in requalify_merged_exclusions.preuves_reste_fenetre(
            marqueur or ""):
        if _reste_non_nie(phrase):
            return phrase
    return None
