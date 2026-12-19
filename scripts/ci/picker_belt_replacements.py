#!/usr/bin/env python3
"""La couche de DECISION de la boucle de service du tapis (#26364, T7).

scripts/pick_idle_grain.py (l'organe) parle a GitHub, a l'horloge, au
disque et au journal. Sa fonction belt_pick_with_replacements melangeait
deux choses : ce qui MESURE (les sondes de livraison, de couverture, de
claim, de gel, de marqueur et d'evenement, la lecture de l'instantane, le
mur de temps, le budget de sondes) et ce qui DECIDE (ce qu'un candidat
devient -- servi, remplace dans la meme urne, ou signale comme lecture non
aboutie --, les predicats qui le disent, et la FORME des entrees de rapport
que ces decisions produisent).

Ce module est la moitie qui DECIDE. Il ne parle a PERSONNE : ni reseau, ni
disque, ni horloge, ni journal -- un test le verifie sur son ARBRE
SYNTAXTIQUE (scripts/tests/test_picker_belt_replacements.py). Il recoit les
OBSERVATIONS -- ce que l'organe a mesure -- et rend la DECISION : ce que le
candidat devient, le motif dit a la lane, et le fait qu'une lecture n'ait
pas abouti.

Ce qui est decide ici
---------------------
* le CLAIM : un claim TENU ecarte le candidat (le motif rendu est la
  phrase humaine du claim) ; un claim ILLISIBLE est servi en fail-OPEN,
  mais l'echec de lecture est DIT a la lane ;
* le GEL : un veto transversal, valable pour toutes les classes ; une
  lecture de gel en echec est un fail-OPEN assume et DIT ;
* le PLAFOND EPIC : le candidat est ecarte, et les sous-grains ouverts
  sont NOMMES (au plus deux) ;
* la LIVRAISON : le marqueur RECENT, le signal de livraison, la PR
  couvrante et le marqueur de CONTENEUR donnent chacun leur forme
  d'ecartement, avec le MOTIF de l'ecartement quand il existe ;
* le GATE GPU : le motif du refus ;
* les SONDES non emises : le mur de temps et le plafond de sondes
  ecartent le candidat avec leur motif nomme ;
* le PLAFOND de sondes : ce qu'une sonde peut encore etre emise ;
* la FENETRE de service : son prolongement, et les numeros frais que la
  tranche apporte ;
* la CONSOLIDATION : l'expiration d'un marqueur de livraison, et la
  cloture terminale qui ne s'expire pas ;
* le COMPTE des livraisons en attente.

Le VOCABULAIRE que ce module possede -- les formes d'ecartement, le
prefixe LIVRAISON, les issues possibles -- y vit : une seule definition,
jamais deux. En revanche, les codes de claim et le separateur de motif
restent chez leur proprietaire (l'organe et
scripts/coordination/delivery_grammar.py) : ils sont passes en parametre.

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie a la ligne de commande et ne parle a PERSONNE.
belt_pick_with_replacements reste le seul point d'entree, et le seul a
parler au reseau, a l'horloge, au disque et au journal.

Le contrat est inchange : memes arguments, memes codes de sortie, memes
sorties sur les memes entrees.
"""
from __future__ import annotations

from dataclasses import dataclass

# --- le vocabulaire des issues d'un candidat --------------------------------
#
# Un candidat a deux issues possibles devant la boucle de service : il est
# SERVI (il part dans la file rendue a la lane) ou il est ECARTE (il est
# remplace dans la meme urne, avec un motif qui dit pourquoi). Le silence
# n'est jamais une issue : un ecartement sans motif est un trou.

#: Le candidat est SERVI : il part dans la file rendue a la lane.
VERDIKT_SERVI = "servi"

#: Le candidat est ECARTE : il est remplace dans la meme urne.
VERDIKT_ECARTE = "ecarte"

#: Le prefixe des causes de LIVRAISON. C'est ce prefixe qui fait compter
#: une livraison en attente (count_pending_deliveries) : une cause qui ne
#: commence pas par la n'en est pas une.
LIVRAISON = "LIVRAISON"


@dataclass(frozen=True)
class Decision:
    """Ce que la boucle de service DECIDE pour UN candidat.

    verdict : VERDIKT_SERVI ou VERDIKT_ECARTE -- ce que le candidat
        devient.
    motif : la FORME de l'entree de rapport -- le texte dit a la lane
        quand le candidat est ecarte (vide quand il est servi).
    illisible : une LECTURE n'a pas ABOUTI : le fail-OPEN est assume, mais
        l'echec doit etre DIT (le numero du candidat est alors note dans
        l'etat du tapis).
    """

    verdict: str = VERDIKT_SERVI
    motif: str = ""
    illisible: bool = False


# --- le vocabulaire de l'admission d'une sonde ------------------------------
#
# Une sonde qui ne peut pas etre emise ne rend pas « pas de signal » :
# elle rend UNPROBED, et le candidat est ecarte. Les deux refus sont
# nommes differemment parce qu'ils ne se relancent pas de la meme facon.

#: La sonde est EMISE : le budget la paie.
SONDE_EMISE = "emise"

#: La sonde est refusee : le MUR DE TEMPS est atteint (fail-CLOSED).
SONDE_MUR_ATTEINT = "mur_atteint"

#: La sonde est refusee : le PLAFOND de sondes est atteint (fail-CLOSED).
SONDE_PLAFOND_EPUISE = "plafond_epuise"


# --- 1. le CLAIM ------------------------------------------------------------


def claim_decision(code: str, human: str, *, code_tenu: str) -> Decision:
    """Le CLAIM TIENT-il ? Et que dit-on alors du candidat ?

    Un claim TENU (bloque) ecarte le candidat : il est remplace dans la
    meme urne, et le motif rendu est la PHRASE HUMAINE du claim -- elle
    dit QUI bloque et POURQUOI. Tout autre code laisse le candidat servir
    (fail-OPEN assume : on ne refuse pas un grain faute d'avoir pu le
    verifier -- ce serait introduire un faux BLOQUE).
    """
    if code == code_tenu:
        return Decision(VERDIKT_ECARTE, motif=human)
    return Decision(VERDIKT_SERVI)


def claim_illisible(code: str, *, code_illisible: str,
                    lane: str | None) -> bool:
    """Un claim ILLISIBLE, servi en fail-OPEN, doit-il etre signale ?

    Le fail-OPEN est assume, le SILENCE ne l'est pas (#20265) : un
    candidat servi sur une lecture en echec part avec un statut de claim
    INCONNU, et rien ne le distinguait d'un claim verifie libre. Le signal
    n'a de sens que si une lane est nommee : c'est elle qui doit savoir
    que son grain n'a pas ete verifie.
    """
    return bool(lane) and code == code_illisible


def claim_timeout_entry() -> str:
    """La FORME de l'entree de rapport d'un claim lu par le MUR DE TEMPS.

    Le mur de temps ne sert plus un grain dont le claim n'a jamais ete lu
    (fail-OPEN par mur de temps) : le candidat est ECARTE, raison nommee.
    Le mur reste une BORNE de duree ; il ne decide plus du verdict.
    """
    return ("budget de temps epuise : claim non verifie -- candidat "
            "ecarte, pas servi")


# --- 2. le GEL --------------------------------------------------------------


def gel_decision(source: str | None) -> Decision:
    """Le GEL : un veto transversal, valable pour TOUTES les classes.

    source est la SOURCE du gel (body / comment), None signifiant que la
    LECTURE n'a pas abouti. Dans ce cas le candidat n'est pas ecarte -- le
    fail-OPEN est assume, mais il est DIT : un gel qu'on n'a pas mesure ne
    se devine pas.

    Un gel connu, lui, ecarte le candidat, et le motif dit les DEUX
    regles qui le posent et la seule voie qui le leve.

    Le gel passe AVANT le plafond EPIC et avant les filtres de livraison :
    le gel est une decision explicite du coordinateur, donc un candidat
    gele doit dire « GEL », jamais « PLAFOND EPIC » ni « LIVRAISON », et
    ne doit surtout pas revenir au tirage suivant.
    """
    if source is None:
        return Decision(VERDIKT_SERVI, illisible=True)
    if source:
        return Decision(VERDIKT_ECARTE, motif=gel_entry(source))
    return Decision(VERDIKT_SERVI)


def gel_entry(source: str) -> str:
    """La FORME de l'entree de rapport d'un candidat GEL.

    Elle dit les DEUX regles qui posent un gel (regle A : ligne
    [FROZEN] dans le corps ; regle B : en-tete [FROZEN] dans le fil) et
    la seule voie qui le leve.
    """
    return (f"GEL ({source}) : l'item est gele. Regle A = ligne "
            f"`[FROZEN] ...` dans le corps ; regle B = en-tete "
            f"`[FROZEN]` dans le fil. Le degel consiste a retirer la "
            f"ligne du corps, ou a poster `[UNFROZEN]` depuis une lane "
            f"habilitee. Un `[RELEASED]` ne leve pas un gel. "
            f"Candidat remplace dans la meme urne.")


# --- 3. le PLAFOND EPIC -----------------------------------------------------


def epic_decision(cause: str | None, sibling_numbers: list) -> Decision:
    """Le PLAFOND EPIC : le candidat est ecarte, et les sous-grains
    ouverts sont NOMMES.

    Le tapis ne peut pas empecher une lane de CREER un sous-grain ; il
    peut refuser de lui reproposer le meme EPIC tant qu'un sous-grain y a
    ete cree ou claim dans la semaine. Nommer les sous-grains ouverts dit
    « passe au candidat suivant » ET lequel : sans ce nom, la lane
    re-decouvre ce que l'organe savait.

    Au plus DEUX sous-grains sont nommes : la forme du motif ne doit pas
    devenir un inventaire.
    """
    if cause is None:
        return Decision(VERDIKT_SERVI)
    return Decision(VERDIKT_ECARTE, motif=epic_entry(cause, sibling_numbers))


def epic_entry(cause: str, sibling_numbers: list) -> str:
    """La FORME de l'entree de rapport d'un plafond EPIC.

    Les sous-grains ouverts sont nommes apres la cause : c'est la liste
    qui rend le refus actionnable.
    """
    if not sibling_numbers:
        return cause
    names = ", ".join(f"#{n}" for n in sibling_numbers[:2])
    return f"{cause} Sous-grains ouverts : {names}."


# --- 4. la LIVRAISON --------------------------------------------------------


def delivery_marker_decision(*, recent: bool, expired: bool, terminal: bool,
                              motif: str | None, motif_suffix: str) -> Decision:
    """Le marqueur de LIVRAISON : le candidat est-il ecarte ?

    Le marqueur RECENT (un [DELIVERED], un [FROZEN], un [INFO]
    candidate-delivered) dit que le travail est deja fait : le candidat
    est ecarte et REMPLACE dans la meme urne.

    Deux formes, parce que deux situations :

    * une CLOTURE TERMINALE (le dossier [CLOSURE PREFLIGHT] porte un
      verdict CLOSE) est un signal SANS HEURE : la regle des 48 h ne peut
      pas l'expirer, et le candidat reste ecarte sans que le motif puisse
      etre lu comme un marqueur perime (#19253) ;
    * un marqueur RECENT porte son MOTIF quand il y en a un : le motif
      d'ecartement est nomme (#24461), et il se lit dans l'instantane
      local -- ZERO requete.

    Un marqueur expire (plus de 48 h) n'ecarte plus : le candidat
    repasse dans le jeu.
    """
    if recent is not True or expired:
        return Decision(VERDIKT_SERVI)
    if terminal:
        return Decision(VERDIKT_ECARTE, motif=delivery_marker_close_entry())
    return Decision(VERDIKT_ECARTE,
                    motif=delivery_marker_recent_entry(motif, motif_suffix))


def delivery_marker_close_entry() -> str:
    """La FORME de l'entree de rapport d'une CLOTURE TERMINALE.

    La surface est NOMMEE dans la sortie, sinon le retrait du candidat
    serait lu comme un simple marqueur perime.
    """
    return ("LIVRAISON (dossier de cloture CLOSE) : le dossier "
            "`[CLOSURE PREFLIGHT]` de cette issue porte un "
            "verdict CLOSE -- elle est resolue, aucun grain a "
            "servir. Signal terminal : la regle des 48 h ne "
            "l'expire pas. Candidat remplace hors budget de "
            "sonde.")


def delivery_marker_recent_entry(motif: str | None, motif_suffix: str) -> str:
    """La FORME de l'entree de rapport d'un marqueur RECENT.

    Le MOTIF de l'ecartement est nomme quand il existe : la cause rendue
    dit POURQUOI l'issue a ete ecartee, pour que l'urne de l'adjoint
    l'instruise sans re-deriver la grammaire.
    """
    return ("LIVRAISON (recent) : marqueur de cloture sur le "
            "dernier commentaire ([DELIVERED] / "
            "[FROZEN] / [INFO] candidate-delivered)."
            + _motif_clause(motif, motif_suffix)
            + " Candidat remplace hors budget de sonde.")


def delivery_signal_decision(reason: str | None, motif: str | None,
                              motif_suffix: str) -> Decision:
    """Le SIGNAL de livraison (label, commentaire, PR mergee) : le
    candidat est-il ecarte ?

    Un travail deja livre prime sur un travail en cours : le candidat est
    ecarte, remplace dans la meme urne, et le MOTIF de l'ecartement est
    nomme quand il existe.
    """
    if reason is None:
        return Decision(VERDIKT_SERVI)
    return Decision(VERDIKT_ECARTE,
                    motif=delivery_signal_entry(reason, motif, motif_suffix))


def delivery_signal_entry(reason: str, motif: str | None,
                           motif_suffix: str) -> str:
    """La FORME de l'entree de rapport d'un signal de livraison."""
    return (LIVRAISON + " : " + reason
            + _motif_clause(motif, motif_suffix)
            + " Candidat remplace dans la meme urne.")


def cover_decision(cover: str | None) -> Decision:
    """Une PR OUVERTE couvre deja le travail : le candidat est ecarte.

    Le tapis ne dit pas « ne fais jamais ce travail » : il dit que le
    CLAIM serait VOID au moment ou la lane le poserait. La forme nomme
    donc la PR couvrante.
    """
    if cover is None:
        return Decision(VERDIKT_SERVI)
    return Decision(VERDIKT_ECARTE, motif=cover_entry(cover))


def cover_entry(cover: str) -> str:
    """La FORME de l'entree de rapport d'un travail en cours."""
    return "EN COURS : " + cover + " Candidat remplace dans la meme urne."


def container_decision(recent: bool | None) -> Decision:
    """Le MARQUEUR DE CONTENEUR : l'umbrella est-elle livree ?

    Le marqueur [INFO] candidate-delivered pose dans le DERNIER
    commentaire d'une umbrella dit « plus rien a faire DEDANS » : il
    differe du LABEL du meme nom, pose mecaniquement par le workflow
    advisory, qui n'est PAS un verdict de fermeture (une umbrella
    accumule des PRs).

    Une lecture en echec ne prouve rien : le fail-OPEN est assume, mais
    l'echec est DIT -- un conteneur livre et relu comme un conteneur
    libre, sans que rien ne le distingue, est exactement le trou que la
    lecture signalee (#17528).
    """
    if recent is None:
        return Decision(VERDIKT_SERVI, illisible=True)
    if recent is True:
        return Decision(VERDIKT_ECARTE, motif=container_entry())
    return Decision(VERDIKT_SERVI)


def container_entry() -> str:
    """La FORME de l'entree de rapport d'un conteneur livre."""
    return ("LIVRAISON (conteneur) : le dernier commentaire "
            "porte le marqueur `[INFO] candidate-delivered` -- "
            "l'umbrella est livree, plus rien a faire dedans. "
            "Reservee au coordinateur/adjoint (urne `delivered`, "
            "#15069). Candidat remplace hors budget de sonde.")


def _motif_clause(motif: str | None, motif_suffix: str) -> str:
    """La clause de motif d'une cause rendue -- vide quand il n'y a pas de
    motif.

    Un motif fabrique serait pire qu'un motif absent : fail-OPEN, on ne
    l'invente pas.
    """
    return (" " + motif_suffix + motif) if motif else ""


# --- 5. le GATE GPU ---------------------------------------------------------


def gpu_decision(cause: str | None) -> Decision:
    """Le GATE GPU : le device est-il tenu ? Le candidat est alors ecarte.

    Meme verdict, meme fail-CLOSED sur cible resolue, meme motif nomme
    que sur la voie ponderee : le tapis est le chemin que le /continue
    emprunte (--belt), c'etait donc la ou le defaut aurait ete le plus
    visible.
    """
    if cause is None:
        return Decision(VERDIKT_SERVI)
    return Decision(VERDIKT_ECARTE, motif=gpu_entry(cause))


def gpu_entry(cause: str) -> str:
    """La FORME de l'entree de rapport d'un refus du gate GPU."""
    return "GPU : " + cause


# --- 6. les SONDES non emises ----------------------------------------------


def deadline_entry() -> str:
    """La FORME de l'entree de rapport d'une sonde non emise par le mur de
    temps."""
    return ("mur de temps atteint : sonde non "
            "emise -- candidat ecarte, pas servi")


def probe_budget_entry() -> str:
    """La FORME de l'entree de rapport d'un candidat non verifie faute de
    budget de sondes."""
    return ("a sonder : plafond de sondes de "
            "livraison atteint -- livraison NON "
            "verifiee, candidat ecarte, pas servi")


# --- 7. le PLAFOND de sondes ------------------------------------------------


def sonde_illisible(verdict) -> bool:
    """La lecture a-t-elle ABOUTI ?

    Une sonde qui rend `None` n'a pas repondu : le fail-OPEN est assume,
    mais l'echec est DIT. Une sonde qui rend un booleen a repondu, meme
    par un NON : c'est une MESURE, pas une panne.
    """
    return verdict is None


def probe_admission(*, expired: bool, budget_left: int) -> str:
    """Une sonde peut-elle encore etre EMISE ?

    L'echeance passe AVANT le plafond de sondes : les deux sont
    fail-CLOSED (#22983 pour l'echeance, c2817 pour le plafond) -- un
    candidat non lu n'est jamais servi. Le plafond reste dit a la lane
    (« a sonder »).
    """
    if expired:
        return SONDE_MUR_ATTEINT
    if budget_left <= 0:
        return SONDE_PLAFOND_EPUISE
    return SONDE_EMISE


# --- 8. la FENETRE de service ----------------------------------------------


def service_tranche(max_iters: int) -> int:
    """La TRANCHE d'extension de la fenetre de service.

    Une tranche vaut la fenetre entiere, sauf quand la fenetre est vide :
    alors une seule position, pour que la boucle avance malgre tout.
    """
    return max_iters if max_iters > 0 else 1


def service_window_extension(*, grains_atteints: bool, expire: bool,
                              window: int, tranche: int, pool_size: int,
                              pool: list, claims: dict
                              ) -> tuple[int, list[int]] | None:
    """La fenetre de service doit-elle s'ETENDRE, et jusqu'ou ?

    Rend None quand la boucle doit s'ARRETER -- quota de grains atteint,
    mur de temps atteint, ou fenetre deja au bout du pool. Sinon le couple
    (prochaine fenetre, numeros frais) : les numeros de la tranche qui ne
    sont pas deja claims, et qu'il faut donc PRIMER avant de les servir
    (#22983).

    L'extension est bornee par le MUR (au-dela, plus aucune sonde n'est
    emise) et par la TAILLE du pool -- elle ne sert jamais un candidat
    que la lane n'aurait pas pu voir sans elle.
    """
    if grains_atteints or expire or window >= pool_size:
        return None
    next_window = min(window + tranche, pool_size)
    if next_window <= window:
        return None
    fresh = [int(x["number"]) for x in pool[window:next_window]
             if x.get("number")
             and int(x["number"]) not in claims]
    return next_window, fresh


# --- 9. la CONSOLIDATION : expiration et cloture terminale -----------------


def consolidation_expiry(*, delivered: bool, recent: bool, has_stamp: bool,
                          age_hours: float | None,
                          lag_hours: float) -> bool:
    """Le marqueur de livraison d'une CONSOLIDATION est-il EXPIRE ?

    Regle des 48 h (#22500) : un evenement de livraison RECENT mais vieux
    de plus de 48 h n'ecarte plus la consolidation -- une tranche peut
    etre livree depuis plus de 48 h sans que la consolidation soit
    finie.

    Une CLOTURE TERMINALE (pas d'heure) n'est PAS expirable : elle reste
    inexpirable, c'est le contrat #19253.
    """
    return bool((delivered or recent) and has_stamp
                and age_hours is not None and age_hours >= lag_hours)


def consolidation_terminal_closure(*, delivered: bool,
                                     has_stamp: bool) -> bool:
    """Le dossier de cloture est-il TERMINAL ?

    Un dossier CLOSE porte un signal SANS HEURE : la regle des 48 h ne
    peut pas l'expirer.
    """
    return bool(delivered and not has_stamp)


def merged_pr_expiry(*, age_hours: float | None, lag_hours: float) -> bool:
    """La derniere livraison par PR est-elle plus VIEILLE que la fenetre ?

    Pour une consolidation, la surface « PR MERGEE » cesse d'ecarter au
    dela de 48 h : la consolidation accumule les PRs, et une tranche
    mergee depuis plus de 48 h ne dit plus « la consolidation est
    finie ».
    """
    return bool(age_hours is not None and age_hours >= lag_hours)


# --- 10. le COMPTE des livraisons en attente --------------------------------


def count_pending_deliveries(withheld: list) -> int:
    """Combien de livraisons sont EN ATTENTE ?

    La sortie doit dire ce que la boucle a couvert, pas seulement ce
    qu'elle a rendu : sans ce compte, « 0 retenu » est muet -- la lane ne
    peut pas distinguer « le pool est vide » de « les positions vues
    etaient toutes livrees ».
    """
    return sum(1 for entry in withheld if entry[1].startswith(LIVRAISON))
