"""Decision de recevaillite d'une levee de reserve -- module NEUF et PUR.

#26364, tranche T7 (second passage) -- la DECISION sort de l'organe
`scripts/check_unaddressed_nits.py`. « Cette levee leve-t-elle cette reserve ? »
etait decidee par `_lift_eligible` : une couche de decision qui discriminait
l'auteur, le role et la portee d'une levee, et qui remplissait une liste de
motifs de refus. Ce module porte cette decision ; l'organe garde ce qui parle
au monde (reseau/API, lecture de fichiers, horloge, journal) et n'en garde
plus que l'appel.

Purete
------
Le module est PUR, et sa purete est verifiee sur son ARBRE SYNTAXTIQUE
(`scripts/tests/test_nit_lift_eligible.py`) : aucun import hors de la
bibliotheque standard pure, aucun appel de fichier, de reseau, d'horloge ni de
journal, et surtout AUCUN import de l'organe (le cycle serait oriente vers
l'organe, et le module ne serait plus testable seul).

Il ne lit aucune variable globale : tout ce qu'il decide lui est passe dans
un `Contexte` explicite, dont les champs sont des PRIMITIVES pures (patrons
compiles, bornes d'auteur, predicats de portee). L'organe construit ce
contexte pour chaque PR analysee : les collaborateurs sont donc relus dans les
globales de l'organe AU MOMENT de la construction -- les monkeypatchs des
tests (`mod._override_scopes_reserve`) sont honores, et deux instances de
l'organe chargees dans un meme processus ne se croisent pas.

Les PRIMITIVES restent a l'organe : `_strip_quoted`,
`_neutralize_blockquotes`, `_bracket_token`, `has_live_lift`,
`_lift_signed_by_pr_lane`, `_adjoint_liftable_reserve`,
`_override_scopes_reserve` et les patrons qui les gouvernent. Les
REIMPLEMENTER ici ouvrirait une deuxieme source de verite pour une grammaire
qui ne doit pas deriver : ce module porte la DECISION, pas la grammaire.

Comportement
------------
Aucun comportement ne change : les memes entrees rendent le meme booleen, le
meme ORDRE d'evaluation des conditions (donc le meme motif de refus quand
plusieurs conditions echouent : la premiere compte) et le meme canal `_why`.
Le corps de la fonction a ete deplace tel quel ; seules les references aux
collaborateurs de l'organe ont ete rebaptees sur le contexte.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Set
from dataclasses import dataclass

#: Le close-the-loop d'un self-bot : une levee en voix nue qui NOMME sa
#: propre reserve (#17507). Motif identique a celui que l'organe portait
#: inline ; compile ici pour que le module n'ait besoin d'aucun collaborateur
#: de plus.
_CLOSE_THE_LOOP_RE = re.compile(
    r"(?i)\b(?:mon concern|ma reserve|ma review|mon review)\b")


@dataclass(frozen=True)
class Contexte:
    """Les faits de la PR et les primitives pures dont la decision a besoin.

    Les patrons sont ceux de l'organe (`OVERRIDE_LANE`,
    `_PERSONA_MARKERS_RE`, `_ROLE_PREFIX_RE`, `_CROSS_LANE_LIFT_RE`,
    `_QUALIFYING_SEAT_BODY_RE`, `_QUALIFYING_SEAT_HEAD_RE`) ; les bornes
    d'auteur sont `_ROLE_LANE_ALIASES`, `PERSONA_ALIAS_LOGINS`,
    `LIFT_OVERRIDE_LOGINS` et `ADJOINT_LIFT_LOGINS` ; les predicats de
    portee sont `_strip_quoted`, `_neutralize_blockquotes`,
    `_bracket_token`, `has_live_lift`, `_lift_signed_by_pr_lane`,
    `_adjoint_liftable_reserve` et `_override_scopes_reserve`. Aucun n'est
    copie : l'organe les lit dans ses globales au moment de la construction.

    `refusal` et `shown_prefix` sont les fonctions de
    `scripts/ci/nit_why_alive.py` (le libelle de chaque refus, #28924) :
    le module NE CONNAIT pas ce module, il recoit ses fonctions.
    """

    # Les faits de la PR analysee.
    pr_author: str
    pr_body: str

    # La grammaire des marqueurs (les patrons de l'organe).
    override_lane: re.Pattern[str]
    persona_markers: re.Pattern[str]
    role_prefix: re.Pattern[str]
    cross_lane_lift: re.Pattern[str]
    qualifying_seat_body: re.Pattern[str]
    qualifying_seat_head: re.Pattern[str]

    # Les bornes d'auteur.
    role_lane_aliases: dict[str, str]
    persona_alias_logins: Set[str]
    lift_override_logins: Set[str]
    adjoint_lift_logins: Set[str]

    # Les predicats de portee.
    strip_quoted: Callable[[str], str]
    neutralize_blockquotes: Callable[[str], str]
    bracket_token: Callable[[re.Match[str]], str]
    has_live_lift: Callable[[str], bool]
    lift_signed_by_pr_lane: Callable[[str, str], bool]
    adjoint_liftable_reserve: Callable[[str, str], bool]
    override_scopes_reserve: Callable[[str, str, str | None], bool]

    # Le canal de diagnostic (#28924) : le libelle de chaque refus.
    refusal: Callable[..., tuple[str, str]]
    shown_prefix: Callable[[re.Match[str]], str]


# #28924 -- `_why` : canal de DIAGNOSTIC, jamais de verdict. Les sorties
# negociees de cette fonction etaient muettes (« BLOCKED -- 1 nit non
# leve » sans dire quelle condition avait echoue : mesure sur #28876,
# ou la lane a du lire le code pour comprendre que le prefixe `[ACTION]`
# de sa reponse etait lu comme un prefixe de role). Quand l'appelant
# fournit une liste, chaque refus y ajoute le couple `(tag, detail)` que
# `ctx.refusal` construit, et rend `False` comme avant ; sans
# liste, `_refuse` rend `False` et rien d'autre -- le libelle n'est meme
# pas evalue. Aucun booleen de cette fonction ne lit `_why`.


def lift_eligible(ctx: Contexte,
                  lift_author: str, nit_author: str,
                  lift_body: str = "", nit_body: str = "",
                  _why: list | None = None) -> bool:
    def _refuse(key: str, *args) -> bool:
        if _why is not None:
            _why.append(ctx.refusal(key, *args))
        return False

    if lift_author == nit_author:
        # #14947 ET #14850 -- meme login n'est pas meme voix. `jsboige`
        # est A LA FOIS le compte du user, l'identite de poussee partagee
        # des personas (#13316), ET le login sous lequel les lanes
        # cross-poussent. Le discriminateur de B.0 -- « une levee
        # emise sous un prefixe de role ne doit pas eteindre une reserve
        # user » (acceptance 1 de #14850) -- impose que la levee soit
        # SCOPEE A L'EMETTEUR (acceptance 2) : un LGTM `[Hermes]` leve
        # les reserves `[Hermes]`, pas les reserves user voix nue ;
        # un commentaire `[myia-po-2024:CoursIA-2]` leve les reserves de
        # CETTE lane, pas les reserves user voix nue.
        #
        # Le discriminant par ROLE du lift determine a quelles reserves
        # il peut s'appliquer. Sans discriminant de role, la levee est
        # voix nue -- elle ne leve que les reserves VOIX NUE de meme
        # auteur (le self-lift nominatif de B.0).
        #
        # Incident fondateur #14937 (persona leve sa propre voix) :
        # nit user 19:20:05Z (« Concern: ... »), review `[Hermes]` a
        # 19:26:40Z terminee par un « RAS » -- le RAS eteignait le nit
        # user voix nue. Defaut fondateur de la voie PERSONA levee en
        # voix nue.
        #
        # Incident fondateur #14850 (voie nue par meme login eteint
        # reserve user, mesure sur #14795 head `2510e3a4`) : la review
        # Hermes de 18:29:00Z terminee par « Verdict : LGTM » eteignait
        # la reserve user voix nue posee a 18:09:49Z. PR #14949 a cru
        # fermer ce cas en verifiant que le lift porte `[Hermes]` mais
        # que le nit ne le porte pas -- mais le filet ne discriminait
        # pas le SCOPE complet : un LGTM `[Hermes]` etait compte
        # comme lift PR-wide. Le present fix ferme la discrimination
        # par ROLE du lift :
        #
        #   * Lift voix nue par `jsboige` ne leve que les reserves
        #     voix nue du MEME auteur. Sur le cas fondateur #14850,
        #     le LGTM `[Hermes]` 18:29:00Z de `jsboige` ne leve PAS
        #     la reserve `Concern:` voix nue 18:09:49Z de `jsboige` :
        #     les roles sont distincts (Hermes vs user).
        #
        #   * Lift `[Hermes]` / `[NanoClaw]` par `jsboige` ne leve que
        #     les reserves `[Hermes]` / `[NanoClaw]` (par SCOPE EMETTEUR).
        #     Si la reserve est voix nue (`Concern:`), elle est HORS
        #     scope persona -- le LGTM persona ne l'eteint pas.
        #
        #   * Lift `[machine:workspace]` (cross-lane) par `jsboige`
        #     ne leve que les reserves `[machine:workspace]` (meme
        #     lane). Si la reserve est voix nue user, elle est HORS
        #     scope de la lane tierce -- cf. mesure #14850 sur le
        #     commentaire 18:28:07Z `[myia-po-2024:CoursIA-2]` qui
        #     etait compte comme levee alors qu'il eteignait la
        #     reserve user voix nue.
        #
        #   * Lift `[OVERRIDE] lane <machine>` par coordinateur leve
        #     tout (autorite coordinateur). La voie
        #     override reste ouverte comme echappatoire nommee.
        # #29890 — la SURFACE DE PORTEE du lift ignore les lignes de
        # citation Markdown : un prefixe de role cite (`> [ACTION] ...`)
        # ne porte plus la portee. La phrase de levee citee ne leve plus
        # rien non plus (`_live_lift_positions` neutralise les memes
        # lignes). La regle est unique : le texte cite n'est pas la voix
        # de celui qui cite.
        #
        # UNE exception, et une seule : un bloc cite qui porte un
        # ARBITRAGE NOMME (`[OVERRIDE] lane <machine>`) est un DECOR —
        # l'acte est pose par celui qui ecrit (#10906, non-regression
        # `test_override_pose_apres_decor_leve`). Ce qui distingue les
        # deux cas n'est pas le `>` : c'est le TEXTE CITE.
        stripped_lift = ctx.strip_quoted(ctx.neutralize_blockquotes(lift_body or ""))
        lift_role_surface = stripped_lift
        stripped_nit = ctx.strip_quoted(nit_body or "")
        # Voie 0 -- override coordinateur. Meme login
        # ou pas, l'arbitre tiers nomme par `[OVERRIDE] lane <machine>`
        # leve. Fail-CLOSED sur la pose en tete (#13030). Premier
        # discriminant verifie pour ne pas etre bloque par les voies
        # 1-3 : un override par coordinateur sur sa propre reserve
        # voix nue doit lever (autorite coordinateur).
        if ctx.override_lane.search(stripped_lift):
            return True
        # Voie 1 -- lift PERSONA scope aux reserves PERSONA.
        # Si la reserve est voix nue (pas de marqueur persona), elle
        # est HORS scope persona -- bloque. Si elle porte persona,
        # elle est dans le scope persona -- leve. Discriminant
        # symetrique de #14947 (persona leve sa propre voix) ETENDU
        # au scope par role de #14850 : la persona peut lever SA
        # reserve posee en persona, mais pas la reserve user voix nue
        # posee sous meme login partage.
        lift_has_persona = bool(ctx.persona_markers.search(stripped_lift))
        nit_has_persona = bool(ctx.persona_markers.search(stripped_nit))
        if lift_has_persona and nit_has_persona:
            return True
        if lift_has_persona and not nit_has_persona:
            # #14850 scope : lift persona ne leve pas user
            return _refuse("PERSONA-SCOPE", ctx.shown_prefix(
                ctx.persona_markers.search(stripped_lift)))
        # Voie 1b -- lift ROLE leve la reserve du MEME role ; la
        # lane d'attache du role leve la reserve de ce role
        # (#18937). Cas fondateur PR #18849 : l'adjoint (lane
        # myia-po-2025:CoursIA-2, coordinator-discipline R6) pose une
        # reserve `[ADJOINT] CONCERNS` puis la leve lui-meme -- ses
        # deux formes SIGNEES (`[ADJOINT] ...` et
        # `[myia-po-2025:CoursIA-2] ...`) restaient bloquees (voie 2 :
        # un prefixe de lane ne leve qu'une reserve de lane ; voie 3 :
        # exclut tout lift a prefixe de role) tandis que la forme NON
        # signee passait -- organe inverse. Un role se leve par sa
        # signature de role ou par sa lane d'attache ; role tiers,
        # lane tierce et reserve user voix nue restent hors scope
        # (pas de return False ici : la chute vers les voies 2/3
        # garde leur fail-closed).
        lift_role_m = ctx.role_prefix.search(lift_role_surface)
        nit_role_m = ctx.role_prefix.search(stripped_nit)
        if lift_role_m and nit_role_m:
            if (ctx.bracket_token(lift_role_m)
                    == ctx.bracket_token(nit_role_m)):
                return True  # piste 1 : role <-> role
        if nit_role_m:
            nit_role = ctx.bracket_token(nit_role_m)
            for lane_m in ctx.cross_lane_lift.finditer(stripped_lift):
                if (ctx.role_lane_aliases.get(nit_role, "").upper()
                        == ctx.bracket_token(lane_m)):
                    return True  # piste 2 : lane d'attache du role

        # Voie 2 -- lift CROSS-LANE scope aux reserves CROSS-LANE.
        # Un commentaire preface d'une lane tierce `[owner:workspace]`
        # ne leve que les reserves de CETTE lane. Si la reserve est
        # voix nue user ou persona, elle est HORS scope de la lane
        # tierce -- bloque. Accepte le prefixe en debut de ligne
        # (body PR HORS worktree), refuse la citation
        # ulterieure (` > [lane]`) par l'ancre `^`.
        lift_has_lane = bool(ctx.cross_lane_lift.search(stripped_lift))
        nit_has_lane = bool(ctx.cross_lane_lift.search(stripped_nit))
        if lift_has_lane and nit_has_lane:
            return True
        if lift_has_lane and not nit_has_lane:
            # #14850 scope : lift lane tierce ne leve pas user
            return _refuse("LANE-SCOPE", ctx.shown_prefix(
                ctx.cross_lane_lift.search(stripped_lift)))
        # Voie 3 -- self-lift voix nue par l'auteur de SA reserve voix nue.
        # L'auteur leve SA PROPRE reserve voix nue par une phrase de
        # levee NOMINATIVE (`EXPLICIT_LIFT_MARKERS` : « Je leve »,
        # « Levee de », « Lève la »). C'est la voie legitime que B.0
        # preserve (« ce qui leve une remarque est une phrase ») et
        # que la borne d'auteur #11145 preservait. Sans phrase
        # nominative, c'est une declaration de verdict globale qui
        # n'eteint pas la reserve voix nue specifique -- le cas
        # fondateur #14850 LGTM voix nue de Hermes vs user.
        #
        # Anti-regression couverte : la self-levee explicite
        # (« Levée de ma reserve : cellule 12 corrigee »,
        # test_13316_self_lift_jsboige_sur_sa_propre_reserve_leve) et
        # le self-lift par meme persona (`clusterManager-Myia` levant
        # SA reserve `[Hermes]` par un « RAS sur le fond »,
        # test_ras_francais_leve_dans_une_reponse) doivent rester
        # valides. Les deux sont portes par `EXPLICIT_LIFT_MARKERS`
        # ou un LIFT_MARKER faible DANS LE CONTEXTE d'une reserve
        # deja persona-membre (couvert par voie 1 ci-dessus).
        #
        # #14850 -- defense en profondeur : un prefixe de ROLE generique
        # (`[ai-01]`, `[po-2026]`, etc.) dans le lift, meme accompagne
        # d'un LIFT_MARKER, ne leve PAS une reserve voix nue du meme
        # login partage. Le lift `[ai-01] Je leve ma propre reserve`
        # par `jsboige` n'a pas voix sur la reserve user voix nue de
        # `jsboige` (incident fondateur #14795 21:11:29Z). Le reserve
        # voix nue exige une levee voix nue -- la discrimination de voie
        # par ROLE tient par symetrie : persona, lane, override ET
        # role-prefix sont HORS scope de la voie nue.
        #
        # Note -- un LIFT_MARKER (broad, pas seulement EXPLICIT) suffit
        # ici : le test de discrimination est sur le PREFIXE du lift,
        # pas sur la force du marqueur. Une levee voie nue par l'auteur
        # de la reserve voie nue peut employer « sont adresses »,
        # « RAS », « LGTM » -- c'est l'ancien comportement preserve
        # (#12319). La discrimination #14850 ajoute : un lift avec
        # PREFIXE de role ne leve PAS une reserve voie nue du meme
        # login partage, meme avec un LIFT_MARKER fort.
        #
        # Anti-regression couverte : `test_auteur_du_nit_leve_son_nit`
        # (clusterManager-Myia leve SA reserve `[Hermes]` par un
        # « reserve levee » voix nue). Le discriminant est sur le
        # PREFIXE du LIFT, pas sur celui de la reserve -- une reserve
        # `[Hermes]` n'est pas une reserve « user voix nue » au sens
        # strict, mais elle est levee par la voie nue de l'auteur de
        # la persona (clusterManager-Myia, voie nue, LIFT_MARKER).
        # Voie 3 leve donc si le lift est voie nue (pas de prefixe
        # distinct), independamment du scope du nit (la garde
        # persona-vs-user est deja portee par voie 1).
        #
        # #17507 -- exception : sous `jsboige` (login partage), une
        # levee voix nue NE leve PAS une reserve portant un marqueur
        # persona. Voie 1 suppose lift_has_persona=True pour traiter
        # le scope persona, mais un lift voie nue par une lane cross-
        # poussee sous `jsboige` n'a pas voix sur la reserve `[Hermes]`
        # d'une autre lane. La levee d'une reserve persona sous
        # `jsboige` exige alors voie 1 (lift persona), override
        # coordinateur nomme, ou re-review. Le discriminant reste sur
        # le LOGIN : sous `clusterManager-Myia` (persona authentique),
        # la voie 3 preserve son ancien comportement -- cf.
        # `test_auteur_du_nit_leve_son_nit` (clusterManager-Myia leve
        # SA reserve `[Hermes]` en voix nue, voie nue OK).
        #
        # Exception preservee : si le lift voie nue sous `jsboige`
        # MENTIONNE explicitement sa propre reserve par un objet de
        # close-the-loop (`mon concern`, `ma reserve`, `ma review`,
        # `mon review`), c'est le self-close-the-loop legitime de
        # l'auteur de la reserve persona sur sa propre review (cf.
        # `test_12944_close_the_loop_leve_la_review_precedente` :
        # Hermes self-bot `jsboige` ferme sa review REQUEST_CHANGES
        # `[Hermes]` en voix nue "Mon concern est traite et ferme").
        # Sans cette exception, voie 3 deviendrait incapable de
        # fermer une review persona posee par le self-bot lui-meme.
        stripped_lift_role = lift_role_surface
        lift_has_role = bool(ctx.role_prefix.search(stripped_lift_role))
        lift_self_closes_persona = bool(
            _CLOSE_THE_LOOP_RE.search(stripped_lift_role))
        if (lift_has_persona is False
                and lift_has_lane is False
                and lift_has_role is False
                and (lift_author != "jsboige"
                     or nit_has_persona is False
                     or lift_self_closes_persona)
                and ctx.has_live_lift(lift_body or "")):
            return True
        # Voie nue par meme login, sans discriminant de ROLE ni
        # phrase de levee EXPLICITE : voie NUE par l'auteur de la
        # reserve, sans signature distincte. C'est l'auto-reponse
        # de l'auteur de la reserve sur sa propre remarque -- le cas
        # fondateur #14850 LGTM voix nue de Hermes sur reserve user.
        # #28924 -- la chute nomme la premiere condition qui a echoue,
        # dans l'ordre ou le `if` ci-dessus les evalue : prefixe de role,
        # puis voix nue sous `jsboige` sur une reserve de persona, puis
        # l'absence de phrase de levee. C'est le cas mesure sur #28876 :
        # une reponse `[ACTION] …` est refusee par la premiere.
        if lift_has_role:
            if nit_role_m:
                return _refuse(
                    "ROLE-DIFFERENT",
                    ctx.shown_prefix(lift_role_m),
                    ctx.shown_prefix(nit_role_m))
            return _refuse("ROLE-SCOPE",
                           ctx.shown_prefix(lift_role_m),
                           nit_has_persona, nit_has_lane)
        if lift_author == "jsboige" and nit_has_persona:
            return _refuse("NU-SUR-PERSONA")
        return _refuse("AUCUNE-LEVEE")
    # #13609 -- alias de persona Hermes/NanoClaw cross-login. La persona
    # parle sous clusterManager-Myia ET jsboige. Quand elle leve SA
    # propre reserve sous l'autre login, c'est sa levee. Le marqueur
    # `[Hermes]` / `[NanoClaw]` / `[Hermes self-bot]` dans le corps
    # identifie la source ; l'autre cote de l'alias est dans
    # `ctx.persona_alias_logins` (clusterManager-Myia) pour eviter qu'une
    # lane (qui pousse sous jsboige) s'auto-promeuve en collant le
    # marqueur dans un commentaire ordinaire. Les deux conditions sont
    # obligatoires : sans marqueur, jsboige reste l'identite de poussee
    # partagee des lanes (#13316), rien n'est leve.
    if (lift_author == "jsboige"
            and nit_author in ctx.persona_alias_logins
            and ctx.persona_markers.search(lift_body or "")):
        # #18149 -- garde anti-usurpation : le marqueur persona sur un
        # lift EMIS PAR LA LANE de la PR ne leve rien. La voie persona
        # est reservee au dialogue `clusterManager-Myia` <-> self-bot
        # `jsboige` ; une lane qui pousse sous `jsboige` et signe son
        # commentaire (`[machine:workspace]`, ou `-- lane
        # <machine:workspace>` en bas de corps) n'a pas voix sur la
        # reserve persona posee sur SA PROPRE PR. Instance mesuree
        # 2026-09-27 : PR #18072, lift `jsboige` prefixe `[NanoClaw]`
        # et signe `lane myia-po-2024:CoursIA` -- l'organe rendait
        # `rc=0` avant levee tierce, le pre-lecteur l'avait classee
        # « auto-reponse de l'auteur ». Meme regle qu'en #13609 :
        # « sans marqueur, jsboige reste l'identite de poussee
        # partagee des lanes » -- etendue au cas OU le marqueur EST
        # pose mais sur un lift identifie par sa signature de lane
        # comme emis par la lane. Refuser le lift n'eteint PAS la
        # levee par voie nue de l'auteur de la reserve (clusterManager-
        # Myia sur elle-meme, voie nue voie 3) ni l'override
        # coordinateur (#11639).
        if ctx.lift_signed_by_pr_lane(lift_body or "", ctx.pr_body or ""):
            return _refuse("PERSONA-LANE")
        return True
    # #13495 — la trappe coordinateur ci-dessous ne s'ouvre pas pour
    # l'auteur de la PR : sinon la voie 3 (report par issue nommee) serait
    # contournable par la porte de service qu'elle vient d'ouvrir — la
    # forme d'auto-levee pour laquelle #13316 a deja retire jsboige des
    # comptes de levee.
    if lift_author == ctx.pr_author:
        return _refuse("AUTEUR-PR")
    # #11639 : l'override NOMME du coordinateur — l'arbitre tiers de B.0.
    # La restriction d'auteur reste la regle pour tout le monde (elle
    # bloque l'auto-levee d'un bystander, #11145) ; seule la trappe ecrite
    # s'ajoute. Un OVERRIDE sans phrase de levee n'entre meme pas ici :
    # can_lift l'a ecarte (tag de protocole nu), et explicit_lifts exige
    # un LIFT_MARKER.
    # #13030 -- search sur le corps ENTIER retire : une citation du
    # marqueur (documentation, dispatch, post-mortem, DM recopie)
    # posait l'override. Seule la forme POSEE en tete de ligne compte.
    # #13316 -- jsboige n'entre plus : identite de poussee partagee des
    # lanes (self-review cap #12319), un override jsboige est
    # indiscernable d'une auto-levee de lane (replay #12737).
    m = ctx.override_lane.search(lift_body or "")
    # #16764 classe 2 -- siege qualifiant (contrat #15511) : le NIT
    # declare le relais, la LEVEE revendique le siege en tete de ligne.
    siege = (ctx.qualifying_seat_body.search(ctx.strip_quoted(nit_body or ""))
             and ctx.qualifying_seat_head.search(ctx.strip_quoted(lift_body or "")))
    if lift_author in ctx.adjoint_lift_logins:
        # Q185 (sign-off user 2026-11-13) : la voix adjointe. Meme
        # grammaire que le coordinateur -- ``[OVERRIDE] lane`` pose en
        # tete (#13030), scope par reserve juge ci-dessous par
        # ``ctx.override_scopes_reserve`` (#14216) -- mais NI la voie siege
        # qualifiant (#16764 : le siege est l'arbitre tiers, role
        # coordinateur) NI un perimetre autre que BOT
        # (``ctx.adjoint_liftable_reserve``) : reserve du coordinateur,
        # nit user, reserve d'une autre lane ou d'un humain ->
        # fail-closed, pas levee.
        if m is None:
            return _refuse("OVERRIDE-ADJOINT-TETE")
        if not ctx.adjoint_liftable_reserve(nit_author, nit_body):
            return _refuse("OVERRIDE-ADJOINT-PERIMETRE", nit_author)
    elif (lift_author in ctx.lift_override_logins
          and m is None and not siege):
        # #32549 (19/12, mesure du coordinateur) -- le compte EST un
        # compte de levee nomme (le coordinateur), ce qui manque n'est pas
        # l'AUTORITE mais la FORME. L'ancien message fusionnait les deux
        # cas : « ni l'auteur de la reserve, ni un compte de levee nomme
        # (coordinateur, adjoint, persona) » se lisait « je ne peux rien
        # faire » alors que la forme `[OVERRIDE] lane <machine:workspace>`
        # en tete leve (scenario D mesure : blocked=False). Nommer la
        # distinction rend le diagnostic actionnable sans toucher au
        # VERDICT : les deux refus restent `False`.
        #
        # La forme etant presente (`m` ou `siege`), la levee passe plus
        # bas : ce refus ne concerne QUE l'absence de forme.
        return _refuse("AUTEUR-TIERS-FORME", lift_author, nit_author)
    elif not (lift_author in ctx.lift_override_logins
              and (m is not None or siege)):
        return _refuse("AUTEUR-TIERS", lift_author, nit_author)
    if siege and m is None:
        # Le scope #14216 est porte par la DECLARATION du nit
        # lui-meme : le reviewer designe son siege, le siege designe
        # la review qu'il siege (« la review Hermes du ... », « les
        # deux reserves »). La co-phrase nom+levee n'est pas exigee
        # -- l'instance fondatrice wrappe « la review Hermes » et
        # « Je leve » sur des lignes distinctes.
        return True
    # #14216 — l'override est scope PAR RESERVE, plus par PR : sans
    # nomination de la reserve d'autrui (login ou persona Hermes), il ne
    # leve que les siennes. La trappe reste fermee a l'auteur de la PR
    # (garde ci-dessus) : le scope n'ouvre pas la porte d'auto-levee.
    # #27873 — le corps de la reserve est transmis : la discrimination
    # persona/user se fait sur sa NATURE, pas sur le seul login.
    if ctx.override_scopes_reserve(lift_body or "", nit_author, nit_body):
        return True
    return _refuse("OVERRIDE-SANS-NOM")
