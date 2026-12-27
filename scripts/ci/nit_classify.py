"""La CLASSIFICATION des nits — module NEUF et PUR.

#26364, tranche T7 (quatrième passage) — la COUCHE DE CLASSIFICATION sort
de l'organe `scripts/check_unaddressed_nits.py`. L'organe lit les surfaces
(GitHub, fichiers, horloge), puis demandait à deux questions leur réponse :

* « quelle est la NATURE de ce commentaire ? » — un nit user (la voix nue
  de l'UI web), une réserve de reviewer (`BOT-CONCERN`), un blocage
  coordinateur (`BLOCK`), ou rien du tout (`None`) ;
* « cette levée coordinatrice scope-t-elle LA réserve qu'elle lève ? » —
  la trappe `[OVERRIDE]` ne parle plus par PR, mais par réserve nommée.

Ce module porte ces deux décisions :

* le CLASSEMENT d'un commentaire (`classify`) : l'étage de levée, le
  blocage, l'ouverture de levée, l'exemption « comment-only », le verdict
  humain positif, le proxy CRLF, et la réserve énumérée par une revue de
  persona ;
* le SCOPE d'une levée (`override_scopes_reserve`) : la phrase de levée
  affirmative qui porte le NOM de la réserve, et la discrimination
  persona/user de la mention de persona.

Pureté
-------
Le module est PUR, et sa pureté est vérifiée sur son ARBRE SYNTAXTIQUE
(`scripts/tests/test_nit_classify.py`) : aucun import hors de la
bibliothèque standard pure, aucun appel de fichier, de réseau, d'horloge
ni de journal, et surtout AUCUN import de l'organe (le cycle serait orienté
vers l'organe, et le module ne serait plus testable seul).

Il ne lit aucune variable globale : tout ce qu'il décide lui est passé
dans un `Contexte` explicite, dont les champs sont des PRIMITIVES pures
(patrons compilés, bornes d'auteur, vocabulaire des marqueurs) ou des
PRÉDICATS purs de l'organe (`has_live_marker`, `_strip_quoted`, ...).
L'organe construit ce contexte à chaque appel : les collaborateurs sont donc
relus dans les globales de l'organe AU MOMENT de la construction — les
monkeypatchs des tests (`mod.classify`, `mod._override_scopes_reserve`)
sont honorés, et deux instances de l'organe chargées dans un même processus
ne se croisent pas.

Les PRIMITIVES restent à l'organe : la grammaire des marqueurs, la
neutralisation des citations et des verdicts mentionnés, la détection
structurelle du blocage et de l'ouverture de levée, et les patrons de scope.
Les RÉIMPLÉMENTER ici ouvrirait une deuxième source de vérité pour une
grammaire qui ne doit pas dériver : ce module porte la DÉCISION, pas la
grammaire.

Ce qui RESTE à l'organe
-----------------------
Les EFFETS : la lecture des surfaces (réseau, fichiers), l'horloge, le
journal et les codes de sortie. L'organe garde les appels et les
collaborateurs purs, il ne décide plus du classement d'un commentaire.

Comportement
------------
Aucun comportement ne change : les mêmes entrées rendent le même classement,
le même booléen de scope, et le même ORDRE d'évaluation des conditions
(donc le même motif de refus quand plusieurs conditions échouent : la
première compte). Le corps des décisions a été déplacé tel quel ; seules
les références aux collaborateurs de l'organe ont été rebaptisées sur le
contexte.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass


@dataclass(frozen=True)
class Contexte:
    """Les bornes, la grammaire et les primitives dont la décision a besoin.

    Les bornes d'auteur sont `BOT_LOGINS`, `PERSONA_ALIAS_LOGINS` et
    `LIFT_OVERRIDE_LOGINS` ; les patrons sont `_PERSONA_MARKERS_RE`,
    `_HUMAN_VERDICT_RE`, `_SCOPE_LIFT_RE` et `_SCOPE_NEGATION_RE` ; le
    vocabulaire des marqueurs est `SEVERITY_GLYPHS`, `VERDICT_POSITIVE`,
    `CONCERN_MARKERS`, `FORMAL_CONCERN_MARKERS`, `POSITIVE_MARKERS` et
    `CLASSIFY_AGENT_PREFIXES`. Les PRIMITIVES sont les fonctions pures de
    l'organe : `_strip_adjoint_dossier`, `_strip_quoted`,
    `_strip_mentioned_verdicts`, `_lift_cancelled`, `has_live_lift`,
    `has_live_marker`, `_formal_concern_precedes_lift`, `_block_emitted`,
    `_opens_on_lift`, `_coordinator_emission_informal`,
    `_comment_only_prefix`, `_review_explicit_non_blocking`,
    `_sole_live_concern_is_comment_prefix`, `_looks_like_ui_web_nit` et
    `_unaccent`. Les deux derniers predicats sont ceux des modules purs
    voisins : `nit_reserve_rubric.enumerates_reserves` et
    `nit_markers.signal_live_concern`.

    Aucun n'est copié : l'organe les lit dans ses globales au moment de la
    construction du contexte.
    """

    # Les bornes d'auteur.
    bot_logins: set[str]
    persona_alias_logins: set[str]
    lift_override_logins: set[str]

    # Les patrons de l'organe.
    persona_markers: re.Pattern[str]
    human_verdict: re.Pattern[str]
    scope_lift: re.Pattern[str]
    scope_negation: re.Pattern[str]

    # Le vocabulaire des marqueurs.
    severity_glyphs: tuple[str, ...]
    verdict_positive: str
    concern_markers: tuple[str, ...]
    formal_concern_markers: tuple[str, ...]
    positive_markers: tuple[str, ...]
    classify_agent_prefixes: tuple[str, ...]

    # Les primitives pures de l'organe.
    strip_adjoint_dossier: Callable[[str], str]
    strip_quoted: Callable[[str], str]
    strip_mentioned_verdicts: Callable[[str], str]
    lift_cancelled: Callable[[str], bool]
    has_live_lift: Callable[[str], bool]
    has_live_marker: Callable[[str, tuple[str, ...]], bool]
    formal_concern_precedes_lift: Callable[[str], bool]
    block_emitted: Callable[[str], bool]
    opens_on_lift: Callable[[str], bool]
    coordinator_emission_informal: Callable[[str], bool]
    comment_only_prefix: Callable[[str], bool]
    review_explicit_non_blocking: Callable[[str], bool]
    sole_live_concern_is_comment_prefix: Callable[[str, bool], bool]
    looks_like_ui_web_nit: Callable[[str], bool]
    unaccent: Callable[[str], str]

    # Les predicats des modules purs voisins.
    enumerates_reserves: Callable[[str], bool]
    signal_live_concern: Callable[..., bool]


def classify(ctx: Contexte, author: str, body: str) -> str | None:
    """'HUMAN' (nit user, UI web) | 'BOT-CONCERN' (reviewer avec reserves) | None."""
    if author in ctx.bot_logins or not body:
        return None
    body = ctx.strip_adjoint_dossier(body)
    if not body.strip():
        return None  # attestation pure : le gate en lit le verdict, pas l'organe
    stripped = body.lstrip()
    # #30594 -- la detection des rubriques de reserves ne vise que les REVUES
    # de persona (Hermes / NanoClaw) : une enumeration dans le commentaire
    # d'une lane reste un compte-rendu de travail, pas une reserve (une lane
    # ne doit pas pouvoir se bloquer elle-meme par ses propres constats), et
    # la revue du COORDINATEUR qui leve les reserves R1..R4 en les nommant
    # (mesure : PR #30350, `[OVERRIDE] lane myia-ai-01:CoursIA`) n'est pas
    # une enumeration de reserves.
    persona = (author in ctx.persona_alias_logins
               or (author == "jsboige"
                   and bool(ctx.persona_markers.search(ctx.strip_quoted(body)))))
    # #12143 — Hermes severity glyphes (subordonne LIFT_MARKERS, fix concomitant
    # du PR #12148 fondateur) : un glyphe est une EMISSION, et une emission
    # ne se laisse pas eteindre par un mot de levee (LGTM, Merged, etc.) pose
    # ailleurs dans la meme prose. Sans cette subordination, 3 des 4 cas reels
    # mesures par ai-01 sur PR #12148 — #12083 (🟡 SPY 6/8 contredit),
    # #12059 (🟡 hyperparametres GRPO contredits), #12077 (🟡 claim img_020
    # contredite) — etaient absorbes par le LGTM en tete avant evaluation de
    # CONCERN_MARKERS. Mesure corpus 80 PRs (2026-08-20T16:27Z →
    # 2026-08-21T12:46Z) : avant = 0 flagged, apres = 3 flagged.
    # Principe borne : un LGTM *scopé* sur une partie du diff (« LGTM
    # structural / 🟡 ... ») ne leve pas la partie non-LGTM. `has_live_marker`
    # preserve l'hygiene `_is_cited`, donc un glyphe cite (« Re 🟡 : leve »)
    # reste muet — la sous-accusation coute un merge, la sur-accusation coute
    # une relecture. Aucun body sans glyphe ne change de classement : la
    # table de distribution d'ai-01 reste exacte.
    # #13083 (2e instance) — SYMETRIE de l'etage lift : le concern est evalue
    # mention-aware (`_strip_mentioned_verdicts`), le lift etait un substring
    # brut sur le body ENTIER. Consequence mesuree (#12896) : « une formule de
    # levee conditionnelle », « une levee reelle », « ses conditions de levee »
    # (mentions nominales — la prose NOMME le concept, elle ne l'emets pas)
    # eteignaient une reserve vivante — nommer une resolution valait la
    # prononcer, alors que nommer une reserve ne vaut pas l'emettre (#11636
    # symetrique). Fusion au rebase 2026-08-29 : le miroir LIFT #12908 deja
    # sur main (cb95b65020, `_lift_is_narrated` + `LIFT_NARRATION_CITERS`)
    # couvre les mentions nominales par sa fenetre de determinants (de/une,
    # la/son, apres/avant/sans, obtenir/exige...) — il est utilise TEL QUEL ;
    # la presente instance y ajoute (a) la SURFACE : l'etage concern lit
    # `_strip_mentioned_verdicts(_strip_quoted(body))` (L. ci-dessous), le
    # lift lit la meme surface stripee — un marqueur de levee DANS une quote
    # ou un verdict mentionne ne peut pas lever ; (b) la regle FLECHE : « ->
    # je merge » est une derivation conditionnelle (si sign-off alors merge,
    # #12896 c.5422307622), syntaxiquement prouvee par la fleche, pliee dans
    # `_live_lift_positions`. Importer `_is_cited` ENTIER casserait des
    # annonces reelles trans-sentence (« n'est pas une levee. **Mergée.** » —
    # le « pas » de la phrase precedente tuerait le Mergé de la suivante,
    # 4 tests du corpus) : seule la fleche est reprise.
    if (ctx.has_live_lift(ctx.strip_mentioned_verdicts(ctx.strip_quoted(body)))
            and not ctx.lift_cancelled(ctx.strip_quoted(body))
            and not ctx.has_live_marker(ctx.strip_quoted(body), ctx.severity_glyphs)
            # #30594 -- une revue qui ENUMERE une reserve vivante ne se leve
            # pas elle-meme : l'etage lift est deja refuse par
            # `_formal_concern_precedes_lift` quand un verdict formel precede
            # la levee ; l'enumeration est l'equivalent structurel (mesure :
            # #30478, dont la levee narrative absorbait R1 « a nommer »).
            and not (persona and ctx.enumerates_reserves(body))
            # #12836 / #12798 : une revalidation COMMENT_WITH_CONCERNS peut
            # narrer la levee anterieure qu'elle REFUTE. Seul un verdict Hermes
            # formel place AVANT le mot de levee garde la reserve vivante ; les
            # #12908 : le verdict B.0 (« **BLOCKED** ») est un verdict de
            # concern a part entiere pour cette comparaison positionnelle.
            # levees explicites historiques (« je leve ma CHANGES_REQUESTED »)
            # restent admissibles parce que leur ordre est inverse.
            and not ctx.formal_concern_precedes_lift(body)):
        return None  # annonce de levee / de merge : resolution, pas reserve
    # (construction conditionnelle « et je merge » : voir _lift_cancelled —
    # l'annonce conditionnee n'est pas une levee, SAUF levee explicite d'auteur
    # en amont (#12074) ; le commentaire continue sinon)
    # #13083 — un BLOCAGE coordinateur, le symetrique non traite de #11639 :
    # l'organe modelisait un coordinateur qui LEVE (trappe [OVERRIDE] lane),
    # pas un coordinateur qui BLOQUE. Traite a part de CONCERN_MARKERS : le
    # blocage ne se leve PAS par les regles des nits ordinaires (cf `analyse`,
    # lieu de la borne stricte) — le mettre dans la liste le downgraderait en
    # reserve levable trop facilement. La detection est structurelle, pas une
    # sous-chaine (cf `_block_emitted`).
    if ctx.block_emitted(body):
        return "BLOCK"
    # #16700 — LEVÉE EN OUVERTURE, par contenu et quel que soit l'auteur.
    # Défaut fondateur (#16381, 2026-09-18T13:47:46Z sous `jsboige`) : la
    # levée ouvrait sur un heading (« ## Levée de la réserve NanoClaw »)
    # mais portait un glyphe cité (🔴) et un résidu mineur — l'étage lift
    # complet du dessus ne l'absorbait pas, la prose sans CRLF tombait dans
    # BOT-CONCERN : le geste qui DÉBLOQUAIT la PR créait un nit de plus à
    # son propre nom, régime absorbant. `LIFT_OVERRIDE_LOGINS` ne rattrapait
    # rien — l'identité est le mauvais discriminant quand le trousseau gh
    # bascule sans geste délibéré (le coordinateur poste sous `jsboige`
    # aussi). Placé APRÈS `_block_emitted` (fail-closed) : un blocage
    # coordinateur émis dans le corps reste BLOCK même sous une ouverture
    # de levée. Risque assumé et mesuré (audit 25 PRs mergées, avant/après) :
    # le commentaire mixte qui lève X et soulève Y en corps — Y sort du
    # recensement ; le coût du double comptage absorbant dépassait celui du
    # résidu mineur perdu.
    if ctx.opens_on_lift(body):
        return None
    # #13598 — EMISSION informelle d'un LIFT_OVERRIDE_LOGINS : le
    # coordinateur tient un hold en francais courant (« ne pas merger sur
    # les verts », « j'attends le run GPU », etc.). Avant : None. Apres :
    # BOT-CONCERN. Bornee a 1 auteur (cout whack-a-mole minimal) et a un
    # predicat structurel (verbe d'injonction + pas de levee ni d'override).
    # Les commentaires anodins (« merci », « vu », « ok ») ne portent aucun
    # verbe d'injonction et restent muets (acceptance #13598 point 2).
    if author in ctx.lift_override_logins and ctx.coordinator_emission_informal(body):
        return "BOT-CONCERN"
    if ctx.has_live_marker(body, (ctx.verdict_positive,)):
        return None  # verdict structurel positif rendu : il decide, la prose ne compte plus
    # #11636 : la recherche porte le body nettoye de ses verdicts MENTIONNES —
    # un rapport de correction qui nomme le verdict qu'il corrige n'emet pas
    # de reserve. Uniquement pour CONCERN_MARKERS et l'etage lift (symetrie
    # #13083 ci-dessus) : VERDICT_POSITIVE garde le body brut.
    live_concern = ctx.has_live_marker(ctx.strip_mentioned_verdicts(ctx.strip_quoted(body)), ctx.concern_markers)
    # #30594 -- une revue qui ENUMERE ses reserves (rubrique `## Reserves`,
    # items `R1`/`Reserve n`) est une reserve, quelle que soit sa
    # formulation : le filet de marqueurs ne voit pas une enumeration.
    live_concern = live_concern or (
        persona and ctx.enumerates_reserves(body))
    # #13938 — exemption de « comment-only Hermes » : quand un reviewer pose
    # `[Hermes] COMMENT_WITH_CONCERNS` (verdict de pure emission, force a
    # state:COMMENTED par #12311) ET que le corps declare explicitement
    # que rien n'est bloquant, la review n'est PAS une reserve. Convention
    # assimile un tel commentaire a une APPROVED
    # pour le merge-gate. Garde stricte : l'exemption ne s'applique PAS
    # aux verdiicts de blocage strict (CHANGES_REQUESTED, REQUEST_CHANGES,
    # NEEDS_CHANGES, BLOCKED, SUSPECT_*, STRUCTURAL_ONLY) — verifie par
    # `_comment_only_prefix`. Fuite classee ★★★ sustained.
    if (
        live_concern
        and ctx.comment_only_prefix(body)
        and ctx.review_explicit_non_blocking(body)
        # #13951 Concern 1 : la phrase de non-blocage ne peut pas effacer un
        # marqueur de prose (« avant merge ») ni un glyphe (🟡) emis dans la
        # MEME review. L'exemption ne tient que si le prefixe CWC est le SEUL
        # concern vivant du corps.
        and ctx.sole_live_concern_is_comment_prefix(body, persona)
    ):
        return None
    if not live_concern and ctx.human_verdict.search(body):
        return None  # verdict humain positif (APPROVE / APPROVED / LGTM) SANS reserve vivante : equivalent state:APPROVED
    if not live_concern and ctx.has_live_marker(body, ctx.positive_markers):
        return None  # approbation sans reserve vivante : la review conclut, ne reserve pas
    if stripped.startswith(ctx.classify_agent_prefixes):
        # Tag de protocole agent : informatif, pas un nit — sauf s'il porte une reserve.
        # #27881 — dans un commentaire de SIGNALEMENT, la PROSE seule ne fait
        # pas une reserve : seule la famille FORMELLE reste un nit. Un VERDICT
        # formel (CHANGES_REQUESTED, glyphe, refus d approbation) l emporte.
        live_concern = ctx.signal_live_concern(
            live_concern, stripped, ctx.strip_mentioned_verdicts(ctx.strip_quoted(body)),
            ctx.formal_concern_markers, ctx.has_live_marker)
        return "BOT-CONCERN" if live_concern else None
    # #19810 — proxy CRLF serre : un corps CRLF ne tient HUMAN que s'il porte
    # une reserve claire (live_concern) OU une structure de plainte UI web
    # (bullet list, phrase-repere plainte). Sans ca, c'est un artefact de
    # transport (post CLI Windows via Path.write_text, Out-File, redirection
    # PowerShell) et le commentaire reste muet. Cas fondateur #19704 :
    # po-2026 s'auto-bloquait au merge-gate sur son propre commentaire, 0.1 h
    # apres l'avoir poste, gap = CRLF seul. USER_NIT (l.50, attention+bullets)
    # et test_controle_positif_vrai_nit_user_crlf (#16700 l.150, "souci")
    # restent preserves (live_concern False mais _looks_like_ui_web_nit True).
    if "\r\n" in body and (live_concern or ctx.looks_like_ui_web_nit(body)):
        return "HUMAN"
    if live_concern:
        return "BOT-CONCERN"
    return None


def _scope_lifted_sentence(ctx: Contexte, body: str,
                         needle_re) -> bool:
    """Une PHRASE porte-t-elle le nom ET une levee affirmative de la reserve ?

    Phrase = segment entre [.!?\\n]. Pour chaque occurrence du nom (login ou
    persona), la phrase qui la contient doit porter un mot de levee SANS
    negation d'exclusion — « je leve aussi la reserve de <login> » scope,
    « la reserve de <login> n'est pas concernee par cette levee » non.
    """
    for m in needle_re.finditer(body):
        s0 = max(body.rfind(c, 0, m.start()) for c in ".!?\n") + 1
        ends = [j for j in (body.find(c, m.end()) for c in ".!?\n")
                if j != -1]
        s1 = min(ends) if ends else len(body)
        sent = ctx.unaccent(body[s0:s1]).lower()
        if ctx.scope_lift.search(sent) and not ctx.scope_negation.search(sent):
            return True
    return False


def override_scopes_reserve(ctx: Contexte, lift_body: str,
                             nit_author: str,
                             nit_body: str | None = None) -> bool:
    """#14216 — un OVERRIDE coordinateur nomme-t-il LA reserve qu'il leve ?

    La trappe #11639 agissait par PR, jamais par reserve : un seul
    commentaire portant le marqueur eteignait TOUTES les reserves ouvertes,
    y compris celle d'un tiers que le coordinateur n'a ni legitimite ni
    intention de lever (#14166 : la levee legitime de sa reserve de
    collision a emporte la reserve structurelle Hermes, et la PR serait
    apparue mergeable si l'organe n'avait pas ete relance APRES le post).
    Un override ne leve desormais une reserve d'AUTRUI que s'il la nomme
    dans une phrase de levee AFFIRMATIVE — le corps fondateur portait le
    login dans une phrase d'exclusion (« n'est pas concernee par cette
    levee ») : le nom seul n'est pas un scope.

    Deux formes reconnues, toutes deux presentes dans l'historique reel :

    1. le login de l'auteur de la reserve — frontiere d'identite de
       ``_names_author`` (« Levee des reserves : la mienne et celle de
       clusterManager-Myia aussi ») ;
    2. le nom de persona — « Levée de la réserve Hermes » (#11639, forme
       canonique historique) quand l'auteur de la reserve est la persona
       Hermes/NanoClaw ou le self-bot jsboige qui la porte.

    Les reserves de l'auteur de la levee restent couvertes sans nomination
    (branche self de ``_lift_eligible``). Un nit d'auteur inconnu (compte
    supprime) reste levable : un scope ne peut pas nommer ce qui n'a pas
    de nom.

    #27873 — la forme 2 discriminait sur le SEUL LOGIN : toute reserve
    postee sous `jsboige` (login de poussee partage, cf #13316) etait
    traitee comme une reserve de persona. C'est faux pour une reserve USER
    (voix nue du mainteneur, meme login) : un override qui ne nomme qu'une
    reserve de persona éteignait aussi le Concern du mainteneur. Mesure
    sur PR #27153 : l'override `myia-ai-01` du 21/11 20:54Z (« Je leve la
    reserve de clusterManager-Myia (review NanoClaw ...) … ; Le Concern du
    mainteneur … attend son arbitrage ») rendait `rc=0` en eteignant le
    `Concern:` du 17/11 18:53Z — contre l'intention explicite de l'override.
    La discrimination passe donc par la NATURE de la reserve : la mention
    de persona ne la scope que si la reserve ELLE-MEME porte le marqueur
    de persona (le self-bot qui la porte). Une reserve user sans marqueur
    n'est plus scopee par une mention « Hermes/NanoClaw » qui qualifie une
    AUTRE reserve nommee dans la meme phrase.
    """
    if not nit_author:
        return True
    body = lift_body or ""
    # #15193: le `.` est exclu des frontieres (lookbehind ET lookahead) --
    # un login suivi d'un point (fin de phrase) est une frontiere d'identite
    # legitime : "la reserve de <login>." doit MATCHER. Seul un caractere de
    # MOT (alnum/_) continue le token (anti "jsboige2" / "jsboige_x") ; `-`
    # reste en classe pour proteger la sous-chaine ("Myia" dans
    # "clusterManager-Myia").
    author_re = re.compile(r"(?<![A-Za-z0-9_-])" + re.escape(nit_author)
                           + r"(?![A-Za-z0-9_-])")
    if _scope_lifted_sentence(ctx, body, author_re):
        return True
    if nit_author in ctx.persona_alias_logins:
        return _scope_lifted_sentence(ctx,
            body, re.compile(r"(?i)\b(?:hermes|nanoclaw)\b"))
    if nit_author == "jsboige":
        # #27873 — la mention de persona ne vaut QUE pour une reserve de
        # persona (self-bot qui la porte : marqueur dans le corps). Une
        # reserve user (voix nue) sous le meme login n'est pas scopee par
        # elle. `nit_body is None` = appelant historique sans le corps :
        # comportement d'avant preserve (fail-open sur l'absence d'info).
        if nit_body is not None and not ctx.persona_markers.search(
                ctx.strip_quoted(nit_body)):
            return False
        return _scope_lifted_sentence(ctx,
            body, re.compile(r"(?i)\b(?:hermes|nanoclaw)\b"))
    return False
