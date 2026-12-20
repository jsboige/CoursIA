"""La DECISION d'analyse des reserves de B.0 -- module NEUF et PUR.

#26364, tranche T7 (troisieme passage) -- la DECISION sort de l'organe
`scripts/check_unaddressed_nits.py`. L'organe lit les surfaces (GitHub,
fichiers, horloge), les filtre, et demandait a `analyse` de repondre a
UNE question : « quelles reserves de review restent non traitees ? ».

Ce module porte cette question et sa reponse :

* les SIGNaux -- ce qui est une reserve, et de quelle nature (la promotion
  d'une review en prose, la demotion d'une review APPROVED qui reserve, la
  reprise d'une dismissal illegale) ;
* la LEVEE d'une reserve -- re-review APPROVED, phrase de levee recevable,
  renvoi a une issue de suivi (les trois surfaces de B.0), avec les bornes
  d'auteur, le cutoff et la trappe `[OVERRIDE]` ;
* la FORME du verdict -- l'entree de `blocking`, la liste des overrides
  ignores, et ce que l'organe n'a pas evalue.

Purete
-------
Le module est PUR, et sa purete est verifiee sur son ARBRE SYNTAXTIQUE
(`scripts/tests/test_nit_analyse.py`) : aucun import hors de la
bibliotheque standard pure, aucun appel de fichier, de reseau, d'horloge
ni de journal, et surtout AUCUN import de l'organe (le cycle serait oriente
vers l'organe, et le module ne serait plus testable seul).

Il ne lit aucune variable globale : tout ce qu'il decide lui est passe dans
un `Contexte` explicite, dont les champs sont des PRIMITIVES pures (patrons
compiles, bornes d'auteur) ou des PREDICATS purs de l'organe (`classify`,
`has_live_lift`, `_excerpt`, ...). L'organe construit ce contexte pour
chaque PR analysee : les collaborateurs sont donc relus dans les globales de
l'organe AU MOMENT de la construction -- les monkeypatchs des tests sont
honores, et deux instances de l'organe chargees dans un meme processus ne se
croisent pas.

Ce qui RESTE a l'organe
-----------------------
Les EFFETS : la lecture des surfaces (reseau, fichiers), le crible SHA
(#13639), la collecte des issues de suivi (`collect_followup_lifts`), le
diagnostic `nit_why_alive.explain` (un proxy LIVE des globales de
l'organe), le journal et les codes de sortie.

Comportement
------------
Aucun comportement ne change : les memes entrees rendent le meme verdict,
la meme liste de `blocking`, les memes overrides ignores, les memes
non-evalues. Le corps des decisions a ete deplace tel quel ; seules les
references aux collaborateurs de l'organe ont ete rebaptees sur le contexte.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass
from datetime import datetime


@dataclass(frozen=True)
class Contexte:
    """Les faits de la PR analysee et les predicats purs dont la decision a
    besoin.

    Les patrons sont ceux de l'organe (`_PERSONA_MARKERS_RE`,
    `_PROSE_CONCERN_RE`, `_APPROVE_RESERVATION_RE`, `OVERRIDE_LANE`) ;
    les bornes d'auteur sont `BOT_LOGINS`, `LIFT_OVERRIDE_LOGINS` et
    `ADJOINT_LIFT_LOGINS` ; les predicats sont `_author_login`, `ts`,
    `classify`, `_strip_quoted`, `has_live_lift`, `_names_author`,
    `_issue_references_pr`, `_lift_eligible`, `_excerpt`,
    `nit_rapport.diff_payload_files` et `_override_scopes_reserve`. Aucun
    n'est copie : l'organe les lit dans ses globales au moment de la
    construction.

    `explicit_lifts` (les phrases de levee, deja passees par le crible SHA
    de l'organe) et `followup_lifts` (les renvois a une issue de suivi,
    deja collectes par l'organe) sont des SURFACES DEJA MESUREES : ce sont
    des donnees, pas des decisions -- le module ne les recalcule pas, il
    decide sur elles.
    """

    # Les faits de la PR analysee.
    pr_author: str
    pr_number: int | None
    cutoff: datetime
    last_commit: datetime | None

    # Les surfaces brutes, telles que l'organe les a lues.
    comments: list[dict]
    reviews: list[dict]

    # Les surfaces deja mesurees par l'organe.
    explicit_lifts: list[tuple]
    followup_lifts: list[tuple]
    dismissed_improperly: tuple[str, ...]

    # Les bornes d'auteur.
    bot_logins: set[str]
    lift_override_logins: set[str]
    adjoint_lift_logins: set[str]

    # Les patrons de l'organe.
    persona_markers: re.Pattern[str]
    prose_concern: re.Pattern[str]
    approve_reservation: re.Pattern[str]
    override_lane: re.Pattern[str]

    # Les predicats purs de l'organe.
    author_login: Callable[..., str]
    ts: Callable[[str | None], datetime | None]
    classify: Callable[[str, str], str | None]
    strip_quoted: Callable[[str], str]
    has_live_lift: Callable[[str], bool]
    names_author: Callable[[str, str], bool]
    issue_references_pr: Callable[..., bool]
    lift_eligible: Callable[..., bool]
    excerpt: Callable[[str], str]
    diff_payload_files: Callable[[str], list]
    override_scopes_reserve: Callable[..., bool]


# ---------------------------------------------------------------------------
# Les SIGNaux : ce qui est une reserve, et de quelle nature.
# ---------------------------------------------------------------------------


def collect_signals(ctx: Contexte) -> list[tuple]:
    """Les SIGNaux de la PR : `(quand, nature, auteur, corps, source)`.

    Un signal est une reserve -- ou une annonce de levee, ou un bruit que le
    classifieur reconnait. Les trois decisions que la surface de reviews
    porte sont ici :

    * la DISMISSION illegale (#13685) : une review dismissee par un tiers
      reste une reserve, et reprend son etat d'origine (`CHANGES_REQUESTED`)
      -- hors de cette branche, le signal n'existerait pas et la reserve
      disparaitrait du verdict ;
    * la PROSE d'une persona (#14503) : une reserve enoncee en prose
      ordinaire, posterieure au dernier commit, sans levee vivante, est
      promue en `BOT-CONCERN` ;
    * la RESERVATION d'une approbation (#11677) : une review `APPROVED`
      qui reserve vraiment garde sa nature ; une review qui ne fait que
      CITER une formule de reserve rend `None`.
    """
    signals: list[tuple] = []
    for c in ctx.comments:
        login = ctx.author_login(c)
        kind = ctx.classify(login, c.get("body", ""))
        if kind:
            signals.append((ctx.ts(c["createdAt"]), kind, login,
                            c.get("body", ""), "comment"))
    for r in ctx.reviews:
        login = ctx.author_login(r)
        body = r.get("body", "")
        state = r.get("state")
        if state == "DISMISSED":
            # #13685 -- une dismissal n'eteint la reserve que si elle vient
            # de son EMETTEUR (retrait volontaire) ou d'un login d'override
            # nomme : dismissee par quiconque d'autre, elle SURVIT. La
            # reserve survivante reprend son etat D'ORIGINE : la timeline
            # rend `dismissed_review.state == "changes_requested"`.
            if login not in ctx.dismissed_improperly:
                continue
            state = "CHANGES_REQUESTED"
        kind = ctx.classify(login, body)
        if state == "CHANGES_REQUESTED":
            kind = "BOT-CONCERN" if kind is None else kind
        # #14503 -- reserve de persona enoncee en PROSE : le test porte sur
        # le corps DEPOUILLE (une citation n'est pas une emission), la
        # reserve doit etre POSTERIEURE au dernier commit (une review
        # d'avant le push est presumee adressee par lui), et le corps ne
        # doit porter AUCUNE levee vivante (une annonce de levee est une
        # resolution, pas une reserve).
        elif (state == "COMMENTED" and kind is None
              and ctx.persona_markers.search(ctx.strip_quoted(body))
              and ctx.prose_concern.search(ctx.strip_quoted(body))
              and not ctx.has_live_lift(ctx.strip_quoted(body))
              and ctx.last_commit is not None
              and ctx.ts(r.get("submittedAt")) > ctx.last_commit):
            kind = "BOT-CONCERN"
        # #11677 -- l'etat natif `APPROVED` temoigne qu'aucune reserve n'est
        # posee : si `classify` a rendu une nature, c'est qu'une reserve
        # VIVANTE survit dans la prose, et on respecte. Sinon `kind` reste
        # `None`. Le test porte sur le corps DEPOUILLE : une review qui
        # CITE une formule de reserve la MENTIONNE au lieu de l'EMETTRE
        # (mesure du 30/08 : 6 matches sur le corps brut de la review
        # Hermes, dont 5 sont ses propres fixtures).
        elif state == "APPROVED":
            if kind is None:
                pass  # kind reste None (l'etat natif confirme l'extinction)
            # #13559 -- marqueur residuel SANS langage de reserve : la
            # review NOMME une reserve (le plus souvent celle qu'elle
            # leve) au lieu d'en emettre une. L'etat natif decide.
            elif not ctx.approve_reservation.search(ctx.strip_quoted(body)):
                kind = None
        if kind:
            signals.append((ctx.ts(r.get("submittedAt")), kind, login, body,
                            f"review:{state}"))
    return signals


def collect_approved_rereviews(ctx: Contexte) -> list[tuple]:
    """Les re-reviews APPROVED : `(quand, auteur, corps)`.

    Fenetre 05-29..06-04 (#1958) : le reviewer qui revient approuver apres
    sa demande de changements A dit que la reserve est levee -- le state
    GitHub natif porte plus de sens que le body. Seul `APPROVED` compte :
    une re-review COMMENTED qui re-emet une reserve ne doit rien eteindre,
    et l'agent d'exclusion `can_lift` ne s'applique pas -- un state
    APPROVED n'est pas du bruit de protocole, meme depuis un reviewer bot.
    Les bots sont donc exclus, et une re-review sans horodatage n'est pas
    une re-review.
    """
    approved_rereviews = [
        (ctx.ts(r.get("submittedAt")), ctx.author_login(r),
         r.get("body", ""))
        for r in ctx.reviews
        if r.get("state") == "APPROVED"
        and ctx.author_login(r) not in ctx.bot_logins
    ]
    return [x for x in approved_rereviews if x[0] is not None]


# ---------------------------------------------------------------------------
# La LEVEE d'une reserve : les trois surfaces de B.0.
# ---------------------------------------------------------------------------


def approved_lifts_reserve(ctx: Contexte, approved_rereviews: list[tuple],
                            reserve_author: str,
                            reserve_when: datetime) -> bool:
    """Une re-review APPROVED leve-t-elle la reserve de `reserve_author` ?

    #13399 -- le defaut constate sur #13299 n'etait pas l'absence de
    re-review, mais le fait que `approved_rereviews` ne levait que la
    reserve dont l'auteur de l'APPROVED etait l'auteur (auto-approbation).
    Un reviewer TIERS (ai-01) qui approuve en nommant la reserve d'une lane
    la leve aussi. Le garde-fou #12798 reste : seule l'identite de l'auteur
    tranche, jamais un commit ni un SAR. Deux voies, toutes posterieures a
    la reserve :

    1. **Re-review de l'auteur** (`auteur_approved == reserve_author`) :
       legitime uniquement si l'auteur de la reserve n'est pas l'auteur de
       la PR. Sous le self-review cap (#12319) l'auteur de la reserve ==
       l'auteur de la PR == jsboige, et une APPROVED de ce compte est une
       auto-approbation qui demontre rien -- refusee.
    2. **Approbation d'un tiers nommant la reserve** (auteur different de la
       reserve ET de l'auteur de la PR, corps mentionnant le login de la
       reserve) : le coordinateur confirme par ecrit que le point de la lane
       est traite. Un APPROVED completement generique (qui n'identifie pas
       la reserve) ne leve rien -- sinon tout approval d'un coordinateur
       eteindrait toutes les reserves de la PR.
    """
    for (t, app_author, app_body) in approved_rereviews:
        if t is None or t <= reserve_when:
            continue
        if app_author == reserve_author:
            if reserve_author != ctx.pr_author:
                return True
            continue  # auto-approbation self-review : refusee
        if app_author != ctx.pr_author and ctx.names_author(
                app_body, reserve_author):
            return True
    return False


def _followup_leve(ctx: Contexte, when: datetime, login: str) -> bool:
    """La voie 3 de B.0 : un renvoi a une issue de suivi nommee et ouverte.

    #13495 + #14218 : le report par issue est une levee a part entiere.
    Conditions verifiees LA-BAS (les conditions 1 a 4 sont verifiees par la
    collecte de l'organe) :

    * l'issue est posterieure a la reserve qu'elle reporte ;
    * elle reference la PR dans son titre ou son corps ;
    * son nommereur est l'auteur de la reserve, l'auteur de la PR ou le
      coordinateur (#14705 : B.0 est son gate, et un report se falsifie en
      n'ouvrant pas l'issue).
    """
    return any(when < t < ctx.cutoff
               and (namer in (login, ctx.pr_author)
                    or namer in ctx.lift_override_logins)
               and when < info.created_at
               and ctx.issue_references_pr(info, ctx.pr_number)
               for (t, namer, info) in ctx.followup_lifts)


def reserve_levee(ctx: Contexte, approved_rereviews: list[tuple],
                   when: datetime, kind: str, login: str, body: str,
                   src: str) -> bool:
    """Cette reserve est-elle LEVEE ?

    Les trois surfaces de B.0, avec les bornes qui distinguent les
    reserves des blocages :

    * la re-review APPROVED (l'etat natif) ;
    * la PHRASE de levee recevable (`explicit_lifts`), qui ne vaut que si
      elle est POSTERIEURE a la reserve et ANTERIEURE au cutoff ;
    * le renvoi a une issue de suivi (`followup_lifts`).

    Un `CHANGES_REQUESTED` est un ETAT GitHub natif : la levee par phrase
    y est plus stricte (#11222). Un `BLOCK` ne se leve ni par l'auteur de
    la PR, ni par un compte qui est a la fois auteur de la PR et emetteur
    du blocage (#13083) -- sauf arbitrage ecrit `[OVERRIDE] lane`.
    """
    if src == "review:CHANGES_REQUESTED":
        # #11222 -- l'etat ne se retire que par son AUTEUR (re-review
        # APPROVED), ou par une PHRASE explicite de levee.
        return (approved_lifts_reserve(ctx, approved_rereviews, login, when)
                or any(when < t < ctx.cutoff
                       and ctx.lift_eligible(lifter, login, lift_body, body)
                       for (t, lifter, lift_body) in ctx.explicit_lifts)
                or _followup_leve(ctx, when, login))
    if kind == "BLOCK":
        # #13083 -- la borne d'auteur du blocage : l'auteur de la PR ne
        # leve pas son propre blocage, sauf `[OVERRIDE] lane` (#11639).
        return (any(when < t < ctx.cutoff
                    and ctx.lift_eligible(lift_author, login, lift_body, body)
                    and (lift_author != ctx.pr_author
                         or bool(ctx.override_lane.search(lift_body)))
                    for (t, lift_author, lift_body) in ctx.explicit_lifts)
                or approved_lifts_reserve(ctx, approved_rereviews, login, when)
                or _followup_leve(ctx, when, login))
    # #12319 -- meme regime pour un nit porte par un commentaire ou une
    # review COMMENTED : une PHRASE de levee recevable, OU une re-review
    # APPROVED de l'auteur de la reserve.
    return (any(when < t < ctx.cutoff
                and ctx.lift_eligible(lift_author, login, lift_body, body)
                for (t, lift_author, lift_body) in ctx.explicit_lifts)
            or approved_lifts_reserve(ctx, approved_rereviews, login, when)
            or _followup_leve(ctx, when, login))


def decide_reserves(ctx: Contexte, signals: list[tuple],
                     approved_rereviews: list[tuple]
                     ) -> tuple[list[tuple], dict[str, str]]:
    """Les reserves qui SURVIVENT, et le corps de chacune par auteur.

    Le CUTOFF borne la lecture : une reserve posee apres le cutoff (ou au
    moment exact) n'est pas une reserve de ce merge. Un commit pousse
    apres la reserve ne la leve PAS a lui seul (#10761) : il est reporte
    comme contexte par `entree_reserve`, jamais comme levee.

    Le second rendu est le CORPS des reserves survivantes, par auteur : il
    sert a la discrimination persona/user du scope d'override (#27873), qui
    se lit dans le corps de la reserve, pas dans son seul login.
    """
    survivors: list[tuple] = []
    surviving_bodies: dict[str, str] = {}
    for (when, kind, login, body, src) in signals:
        if when is None or when >= ctx.cutoff:
            continue
        if reserve_levee(ctx, approved_rereviews, when, kind, login, body,
                         src):
            continue
        survivors.append((when, kind, login, body, src))
        surviving_bodies.setdefault(login, body)
    return survivors, surviving_bodies


# ---------------------------------------------------------------------------
# La FORME du verdict.
# ---------------------------------------------------------------------------


def entree_reserve(ctx: Contexte, when: datetime, kind: str, login: str,
                    body: str, src: str) -> dict:
    """La FORME d'une entree de `blocking`.

    Les cles sont ADDITIVES et ne changent aucun verdict : le canal, le
    decalage au cutoff (`gap_hours`), le push posterieur (`code_pushed_after`)
    et l'extrait (`excerpt`) sont ce que le rapport lit.
    """
    pushed_after = ctx.last_commit is not None and ctx.last_commit > when
    return {
        "kind": kind, "author": login, "src": src,
        "channel": "review" if src.startswith("review") else "comment",
        "at": when.isoformat(),
        "gap_hours": round((ctx.cutoff - when).total_seconds() / 3600.0, 1),
        "code_pushed_after": pushed_after,
        "excerpt": ctx.excerpt(body),
    }


def ignored_overrides(ctx: Contexte, signals: list[tuple],
                      explicit_lifts: list[tuple], blocking: list[dict],
                      surviving_bodies: dict[str, str]) -> list[dict]:
    """Les overrides IGNORES, et la raison de chaque ignore.

    #13316 -- un override ECARTE pour cause d'auteur doit etre NOMME : sans
    cette ligne, un gate rouge « malgre notre override » etait
    indistinguable d'un bug du detecteur. Ce n'est PAS bloquant (la reserve
    qui survit reste le signal) -- c'est l'explication visible du rouge. Un
    override de l'auteur de la reserve (self-lift legitime) n'est pas liste.

    Trois motifs, cumules :

    * l'auteur n'est pas un compte de levee (#13316 : identite de poussee
      partagee des lanes) ;
    * l'auteur est l'auteur de la PR (#13495 : la trappe coordinateur ne
      s'ouvre pas pour lui) ;
    * l'override est legitime mais ne NOMME pas la reserve qu'il laisse
      survivre (#14216 : une levee coordinatrice est scopee par reserve).

    Plus la VOIX ADJOINTE (Q185) : un override adjoint qui laisse survivre
    une reserve est nomme avec sa cause.
    """
    nit_authors = {login for (_, _, login, _, _) in signals}
    return [
        {"author": author, "at": t.isoformat(),
         "why": (f"override ignoré — auteur « {author} » n'est pas un compte "
                 "de levée (#13316 : identité de poussée partagée des lanes)")}
        for (t, author, body) in explicit_lifts
        if t is not None
        and ctx.override_lane.search(body or "") is not None
        and author not in ctx.lift_override_logins
        and author not in ctx.adjoint_lift_logins
        and author not in nit_authors
    ] + [
        # #13495 -- meme exigence de nomination pour la trappe fermee a
        # l'auteur de la PR : un override coordinateur pose PAR l'auteur ne
        # doit pas disparaitre en silence.
        {"author": author, "at": t.isoformat(),
         "why": (f"override ignoré — auteur « {author} » est l'auteur de la "
                 "PR : la trappe coordinateur ne s'ouvre pas pour lui "
                 "#13495")}
        for (t, author, body) in explicit_lifts
        if t is not None
        and ctx.override_lane.search(body or "") is not None
        and author in ctx.lift_override_logins
        and author == ctx.pr_author
    ] + [
        # #14216 -- un override legitime qui ne NOMME pas affirmativement la
        # reserve qu'il laisse survivre doit etre explique : sans cette ligne,
        # un gate rouge « malgre notre override » redeviendrait
        # indistinguable d'un bug du detecteur. La levee n'etait pas refusee,
        # elle etait trop large -- le rouge le dit maintenant.
        {"author": author, "at": t.isoformat(),
         "why": (f"override ignoré pour la réserve de « {login} » — il ne la "
                 "lève pas nommément (#14216 : une levée coordinatrice est "
                 "scopée par réserve ; la nommer dans une phrase de levée "
                 "affirmative — « je lève aussi la réserve de <login> » — une "
                 "mention d'exclusion ne compte pas)")}
        for (t, author, body) in explicit_lifts
        if t is not None
        and ctx.override_lane.search(body or "") is not None
        and author in ctx.lift_override_logins
        and author != ctx.pr_author
        for login in sorted({b.get("author") for b in blocking
                             if b.get("author") not in ("", author)
                             and not ctx.override_scopes_reserve(
                                 body or "", b.get("author") or "",
                                 surviving_bodies.get(
                                     b.get("author") or ""))})
    ] + [
        # Q185 -- meme exigence de nomination pour la voix adjointe : un
        # override adjoint qui laisse survivre une reserve est nomme avec sa
        # cause (reserve hors perimetre bot, reserve non nommee nommement,
        # ou PR portee par l'App elle-meme, #13495). Sans cette ligne, un
        # gate rouge « malgre notre override adjoint » serait indistinguable
        # d'un bug du detecteur (meme contrat que #13316/#14216 ci-dessus) ;
        # et une levee adjointe REUSSIE ne produit aucune note.
        {"author": author, "at": t.isoformat(),
         "why": (f"override ignoré pour la réserve de « {b.get('author')} » — "
                 f"la voix adjointe de « {author} » ne lève par phrase que "
                 "les réserves de bot (Q185, sign-off 2026-11-13 : persona "
                 "Hermes, clusterManager-Myia, bots automatisés), hors PR "
                 "portée par l'App elle-même (#13495), et nommées "
                 "nommément (#14216)")}
        for (t, author, body) in explicit_lifts
        if t is not None
        and author in ctx.adjoint_lift_logins
        and ctx.override_lane.search(body or "") is not None
        for b in blocking
        if b.get("author") not in ("", author)
    ]


def non_evalues(ctx: Contexte,
                explicit_lifts: list[tuple]
                ) -> tuple[list[dict], int, list[dict]]:
    """Ce que l'organe n'a pas EVALUE, et ce qu'il en MONTRE.

    #13512 -- `classify` reconnait un commentaire humain a ses retours CRLF
    de l'UI web : un commentaire d'UNE SEULE LIGNE n'en porte aucun, il
    tombe en `None` et devient invisible. Aucun detecteur ne repare ca, et
    un classifieur candidat attrapait 3/3 des remarques user mais accusait
    3/5 des commentaires de lane -- trop bruyant pour bloquer.

    D'ou le parti : ne pas classer, mais CESSER DE CERTIFIER LE SILENCE. Ce
    que l'organe n'a pas evalue, il l'imprime. Lancer le gate devient l'acte
    de relire la queue -- la regle user HARD cesse de dependre de la
    vigilance et devient mecanique.

    Rendue : `(a_lire, total, avertissements_diff)`.

    * `a_lire` -- ce qui est montre : tout ce qui suit le dernier commit,
      PLUS la queue des anterieurs (les trois derniers). Strict
      sur-ensemble de l'ancien affichage : cette borne ne peut que montrer
      davantage, jamais moins, et elle ne touche aucun verdict.
    * `total` -- le nombre TOTAL de non-evalues (l'en-tete compte le
      sous-ensemble affiche, pas le total).
    * `avertissements_diff` -- les non-evalues qui collent un diff
      (#30341/#30346) : avertissement SEUL, ni `blocked`, ni le rc.
    """
    lift_keys = {(t_, a) for (t_, a, _b) in explicit_lifts if t_}
    unevaluated: list[dict] = []
    for c in ctx.comments:
        login = ctx.author_login(c)
        if login in ctx.bot_logins:
            continue
        body = (c.get("body") or "").strip()
        when = ctx.ts(c.get("createdAt"))
        if not body or when is None or when > ctx.cutoff:
            continue
        if ctx.classify(login, body) is not None:
            continue  # deja porte par `blocking`, ou explicitement neutralise
        if (when, login) in lift_keys:
            continue  # compte comme levee : deja lu par l'etage lift
        unevaluated.append({
            "author": login,
            "at": c.get("createdAt"),
            "after_last_commit": bool(ctx.last_commit
                                      and when > ctx.last_commit),
            "body": body,
            "diff_files": ctx.diff_payload_files(body),
        })
    after_lc = [u for u in unevaluated if u["after_last_commit"]]
    before_lc = [u for u in unevaluated if not u["after_last_commit"]]
    to_read = sorted(after_lc + before_lc[-3:], key=lambda u: u["at"] or "")
    diff_payload_warnings = [
        {"author": u["author"], "at": u["at"],
         "after_last_commit": u["after_last_commit"], "files": u["diff_files"]}
        for u in unevaluated if u["diff_files"]
    ]
    return to_read, len(unevaluated), diff_payload_warnings
