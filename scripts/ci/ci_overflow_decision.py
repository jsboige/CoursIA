#!/usr/bin/env python3
"""Décision pure du débordement CI (#26364, tranche T7).

Ce module porte la DÉCISION du contrôleur `ci_overflow_controller.py` : les
états mesurés (offre hébergée, parc local, charge rendue de la cohorte), la
marge hébergée, les seuils et l'ordre des règles qui mènent au verdict
(`SWITCH_TRUE`, `SWITCH_FALSE`, `HOLD`, `UNREADABLE`).

Un organe propose, il ne fait pas autorité : ce module ne parle à PERSONNE.
Ni réseau, ni disque, ni horloge, ni journal, ni code de sortie. Il reçoit des
structures DÉJÀ COLLECTÉES et rend une décision ; l'organe mesure, puis
applique.

OU EST LA DÉCISION
------------------
La règle de décision, les états qu'elle consomme et la marge qu'elle calcule
vivent ici. L'organe garde les EFFETS : mesurer (l'API des runs, l'inventaire
des runners), lire la variable de dépôt, écrire la variable, poser le marqueur
local, rendre les codes de sortie.

L'HORLOGE EST INJECTÉE
----------------------
`evaluate()` ne lit pas l'heure : `now` est un paramètre OBLIGATOIRE. C'est
l'organe qui lit l'horloge -- c'est sa charge -- et qui la rend au module.
`last_run_age_minutes_from_payload()` fait de même : l'âge du dernier passage
se calcule sur un payload DÉJÀ REÇU et sur un `now` injecté.

CE QUE LE MODULE NE FAIT PAS
-----------------------------
* Il n'ouvre aucun fichier, ne lance aucun processus, ne contacte aucun
  service : il reçoit des mesures, il ne va pas les chercher.
* Il n'écrit rien : la variable de dépôt et le marqueur local restent à
  l'organe.
* Il ne rend aucun code de sortie : l'organe rend `EXIT_OK`,
  `EXIT_UNREADABLE` ou `EXIT_REFUSED`.
* Il ne lit ni l'horloge ni l'environnement.

CE QUE L'ORGANE GARDE
----------------------
`last_run_age_minutes()` RESTE dans l'organe : elle appelle l'API des runs du
contrôleur, donc elle n'est pas pure et n'a pas été déplacée. Seule sa partie
pure -- la lecture du payload et le calcul de l'âge -- est venue ici, dans
`last_run_age_minutes_from_payload()`.

Les deux noms restent accessibles depuis l'espace de noms de l'organe
(`evaluate`, `last_run_age_minutes`) : le contrat public du contrôleur ne
change pas.
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from datetime import datetime

# Seuil de saturation : au-dela de ce nombre de jobs hebergees en file
# depuis plus de `--saturation-minutes`, l'offre hebergee est saturee.
DEFAULT_SATURATION_JOBS = 3

DEFAULT_SATURATION_MINUTES = 15.0

# Nombre de slots locaux libres minimum pour accepter le debordement.
DEFAULT_MIN_FREE_SLOTS = 2

# Dwell : minimum entre deux bascules (anti-oscillation).
# COHERENCE AVEC LA CADENCE (point Hermes du 2026-10-27, 12:53Z) : le dwell
# n'est opposable que s'il depasse l'ecart entre deux passages. Le cron est
# horaire ('31 * * * *') : deux passages consecutifs sont a 60 min. Un dwell de
# 30 min ne peut donc JAMAIS bloquer une bascule -- l'anti-oscillation etait
# inerte, un decor et non une protection. Regle appliquee : le dwell depasse
# la cadence (90 > 60).
DEFAULT_DWELL_MINUTES = 90.0

# Plafond de concurrence de l'offre hebergee, en jobs. Mesure du 2026-10-16 :
# 19 jobs heberges en concurrence au pic observe ; on retient 20 (arrondi
# superieur de la mesure). La MARGE hebergee est ce plafond moins les jobs
# heberges en file et en cours : c'est elle, et non un seuil absolu sur le
# parc local, qui borne la charge que la liberation peut rendre.
HOSTED_CONCURRENCY_CAP = 20

# Backlog DUR : au-dela de cet age, le plus ancien job heberge n'attend plus
# « un peu » -- il etouffe la file. La RE-ABSORPTION (offre -> local) n'est
# alors plus bloquee par le dwell : c'est la starvation qu'on a vecue, et
# attendre 90 min la prolonge. La LIBERATION n'echappe jamais au dwell.
DEFAULT_PANIC_MINUTES = 30.0


@dataclass
class HostedSample:
    """Etat de l'offre GitHub-hosted, mesure."""

    queued: int = 0
    old: int = 0
    oldest_age_min: float = 0.0
    complete: bool = True
    # True = la lecture a ete TRONQUEE (budget de lecture atteint) : les
    # comptes de file sont des bornes INFERIEURES.
    truncated: bool = False
    # True = la lecture a ECHOUE (listing ou appel en echec) MAIS des jobs
    # ont ete lus : les compteurs lus restent des BORNES INFERIEURES. Une
    # affirmation POSITIVE (« au moins N jobs affames ») reste etablie, une
    # NEGATIVE (« l'offre hebergee n'attend pas ») ne l'est pas.
    #
    # C'est ce qui permet a l'ABSORPTION -- dont les premises sont TOUTES
    # positives -- de se rendre pendant une inondation, au lieu d'un
    # `UNREADABLE` muet : le 18/12 22:58Z, le controleur a rendu
    # `UNREADABLE` pendant que la file debordait, et la variable est restee a
    # `false` de 21:29Z a 00:32Z.
    partial: bool = False
    # Jobs heberges EN COURS (lus). Avec `queued`, ils occupent la capacite
    # de l'offre : la marge hebergee est le plafond moins ces deux termes.
    in_progress: int = 0
    # Nombre de runs en cours non lus : sous troncature, `in_progress` est une
    # borne INFERIEURE, donc la marge calculee est une borne SUPERIEURE -- la
    # liberation ne peut pas s'appuyer dessus (fail-CLOSED).
    in_progress_unread: int = 0
    reason: str = ""


@dataclass
class LocalSample:
    """Etat du parc local, mesure."""

    online: int = 0
    free: int = 0
    starved: int = 0
    complete: bool = True
    # True = la lecture d'affamescence a ete TRONQUEE : « le parc n'est pas
    # affame » n'est alors PAS etablie (borne inferieure).
    truncated: bool = False
    in_progress_unread: int = 0
    reason: str = ""
    # Occupation du parc : slots en ligne et OCCUPES. Rapporte pour
    # l'operateur, mais ce n'est PLUS une premise de decision : le parc porte
    # les jobs de la cohorte ET des jobs statiques, et seule la charge de la
    # cohorte revient a l'offre hebergee (`CohortSample`).
    busy: int = 0
    # Slots en ligne dont l'occupation est INCONNUE (champ `busy` absent de
    # la reponse) : ils sont comptes comme occupes (fail-CLOSED), jamais
    # comme libres.
    unknown: int = 0
    # Inventaire des runners LU (et non deduit) : c'est la condition qui
    # autorise `cohort_free` a porter la premisse « le parc local n'est pas
    # affame » quand la lecture des runs tronque. Defaut False : un
    # `LocalSample` construit sans inventaire ne peut PAS lever la
    # troncature (fail-CLOSED, y compris pour les appelants de test).
    inventory_read: bool = False
    # Slots en ligne ET inoccupes portant TOUS les labels de la cohorte
    # (`coursia-ephemeral` ET `coursia-linux`) : affirmation POSITIVE,
    # insensible a la troncature de la lecture des runs.
    cohort_free: int = 0
    # Le jeton d'inventaire DEDIE (`RUNNERS_READ_PAT`) a ete REJETE par
    # l'API et la mesure a ete portee par le jeton de mesure : la mesure
    # reste etablie, mais elle est PORTEE par un autre jeton, et le rapport
    # doit le dire (vide = aucun repli).
    inventory_fallback: str = ""

    @property
    def charge(self) -> int:
        """Occupation du parc, toutes cohortes confondues (information)."""
        return self.busy + self.unknown


@dataclass
class CohortSample:
    """Charge rendue par la COHORTE, mesuree sur le parc local.

    La liberation rend la cohorte a l'offre hebergee : la charge qui revient
    est le nombre de jobs du label local dont le RUN appartient a un workflow
    de la cohorte, en file (`queued`) comme en cours (`in_progress`). Les
    jobs STATIQUES du meme label n'en font pas partie -- ils ne reviendront
    jamais sur l'heberge.

    `complete=False` : la mesure n'a pas pu etre faite (cohorte illisible,
    listing en echec). `truncated=True` ou `in_progress_unread>0` : la mesure
    est une borne INFERIEURE. Dans les trois cas, la liberation est
    impossible (fail-CLOSED) : elle exige une affirmation NEGATIVE (« la
    charge rendue tient dans la marge »).
    """

    queued: int = 0
    in_progress: int = 0
    complete: bool = True
    truncated: bool = False
    in_progress_unread: int = 0
    reason: str = ""

    @property
    def charge(self) -> int:
        """Charge rendue : jobs de la cohorte en file et en cours."""
        return self.queued + self.in_progress


@dataclass
class Decision:
    """Verdict du controleur."""

    action: str  # SWITCH_TRUE | SWITCH_FALSE | HOLD | UNREADABLE
    reason: str
    current: str | None = None
    target: str | None = None
    details: dict = field(default_factory=dict)


def hosted_margin(hosted: HostedSample, cap: int = HOSTED_CONCURRENCY_CAP) -> int:
    """Marge de l'offre hebergee : plafond moins les jobs en file et en cours.

    Negative quand l'offre est au-dela de son plafond : la liberation est
    alors impossible, il n'y a pas de place ou rendre la cohorte.
    """
    return cap - (hosted.queued + hosted.in_progress)


def evaluate(
    hosted: HostedSample,
    local: LocalSample,
    current: str | None,
    *,
    saturation_jobs: int = DEFAULT_SATURATION_JOBS,
    saturation_minutes: float = DEFAULT_SATURATION_MINUTES,
    min_free_slots: int = DEFAULT_MIN_FREE_SLOTS,
    dwell_minutes: float = DEFAULT_DWELL_MINUTES,
    hosted_cap: int = HOSTED_CONCURRENCY_CAP,
    panic_minutes: float = DEFAULT_PANIC_MINUTES,
    cohort: CohortSample | None = None,
    cohort_confirm: CohortSample | None = None,
    last_change_at: datetime | None = None,
    now: datetime,
) -> Decision:
    """Decide de l'etat voulu de la variable. Fonction PURE (aucun appel).

    L'ordre des regles est significatif : la garde de securite (parc local
    affame) passe avant la saturation, sinon on enverrait du debordement vers
    un parc qui n'absorbe rien.

    `cohort` / `cohort_confirm` portent la charge rendue de la COHORTE, sur
    deux lectures ; `cohort=None` signifie « non mesuree » (l'appelant ne la
    mesure que lorsque la liberation est autrement candidate), et bloque la
    liberation sans faire tomber le verdict.
    """
    margin = hosted_margin(hosted, hosted_cap)

    def details() -> dict:
        return {
            "hosted": hosted,
            "local": local,
            "cohort": cohort,
            "cohort_confirm": cohort_confirm,
            "hosted_margin": margin,
        }

    # L'offre hebergee peut etre lue PARTIELLEMENT : la lecture a echoue
    # (listing ou appel), mais des jobs ont ete lus. Les compteurs lus sont
    # alors des BORNES INFERIEURES : une affirmation POSITIVE (« au moins N
    # jobs affames ») reste etablie, une NEGATIVE (« l'offre hebergee
    # n'attend pas ») ne l'est pas.
    #
    # C'est la distinction qui manquait le 18/12 : pendant l'inondation, le
    # controleur rendait `UNREADABLE` -- donc il ne basculait JAMAIS vers
    # `true`, alors que c'est exactement le moment ou le parc local doit
    # absorber le debordement. L'ABSORPTION a des premises toutes
    # POSITIVES (au moins N jobs affames de plus de X min, des slots libres
    # mesures par l'API runners) : elle peut se rendre sur une lecture
    # partielle. La LIBERATION, elle, exige une affirmation NEGATIVE : elle
    # reste bloquee (fail-CLOSED).
    hosted_measured = hosted.complete or hosted.partial
    if not hosted_measured or not local.complete:
        parts = []
        if not hosted_measured:
            parts.append(f"offre hebergee non mesuree ({hosted.reason})")
        if not local.complete:
            parts.append(f"parc local non mesure ({local.reason})")
        return Decision(
            action="UNREADABLE",
            reason=" ; ".join(parts) or "mesure incomplete",
            current=current,
            details=details(),
        )

    def hold(reason: str, target: str | None = None) -> Decision:
        return Decision(
            action="HOLD",
            reason=reason,
            current=current,
            target=target,
            details=details(),
        )

    def hard_backlog() -> bool:
        """Le backlog heberge est-il DUR (starvation etablie) ?

        PREMISSE POSITIVE : « le plus ancien job attend depuis plus de
        `panic_minutes` » est etablie par une lecture meme partielle.
        """
        return (
            hosted.old >= saturation_jobs
            and hosted.oldest_age_min >= panic_minutes
            and local.free >= min_free_slots
        )

    def switch(target: str, reason: str) -> Decision:
        if target == current:
            return hold(f"deja a {target} -- {reason}", target)
        if (
            dwell_minutes > 0
            and last_change_at is not None
            and (now - last_change_at).total_seconds() < dwell_minutes * 60
        ):
            minutes = (now - last_change_at).total_seconds() / 60.0
            # ECHAPPEMENT DU DWELL -- uniquement pour la RE-ABSORPTION
            # (offre hebergee -> parc local) et uniquement quand le backlog
            # heberge est DUR. La nuit du 27/10, la liberation a rendu la
            # cohorte a une offre qui s'etait ensuite etouffeee, et le
            # dwell de 90 min a interdit de revenir a `true` : la file a
            # starve pendant toute la fenetre. Attendre 90 min devant une
            # starvation etablie prolonge la panne.
            #
            # La LIBERATION n'echappe jamais : c'est elle qui fait revenir
            # la cohorte, donc c'est elle qui doit rester freinee.
            #
            # L'echappement ne peut pas creer d'oscillation : il exige un
            # backlog DUR (le plus ancien job attend depuis plus de
            # `panic_minutes`), ce qui est incompatible avec la premise de
            # liberation (« l'offre hebergee n'attend pas ») -- les deux ne
            # peuvent pas etre vraies a la meme lecture.
            if target == "true" and hard_backlog():
                return Decision(
                    action="SWITCH_TRUE",
                    reason=(
                        f"{reason} -- dwell de {dwell_minutes:.0f} min "
                        f"ignore : le plus ancien job heberge attend depuis "
                        f"{hosted.oldest_age_min:.0f} min (backlog dur, "
                        f"seuil {panic_minutes:.0f} min)"
                    ),
                    current=current,
                    target=target,
                    details=details(),
                )
            return hold(
                f"bascule vers {target} differee par le dwell "
                f"({minutes:.1f} min < {dwell_minutes:.0f} min depuis la "
                f"derniere ecriture) -- {reason}",
                target,
            )
        return Decision(
            action="SWITCH_TRUE" if target == "true" else "SWITCH_FALSE",
            reason=reason,
            current=current,
            target=target,
            details=details(),
        )

    # 1. Garde de securite : le parc local est lui-meme affame.
    #    PREMISSE POSITIVE (« au moins un job affame ») : une lecture
    #    partielle la CONFIRME, la troncature ne l'annule pas.
    if local.starved > 0:
        return switch(
            "false",
            f"le parc local est lui-meme affame ({local.starved} job(s) "
            f"coursia-linux en file) -- on rend la main a l'offre hebergee",
        )

    # 2. LIBERATION : la charge rendue par la COHORTE doit tenir dans la
    #    MARGE hebergee.
    #
    #    Ce que la liberation fait : elle rend la COHORTE a l'offre
    #    hebergee -- les jobs dont le workflow lit `vars.CI_OVERFLOW_LOCAL`,
    #    et eux seuls. Le parc `coursia-linux` porte en permanence des jobs
    #    STATIQUES (meme jeu de labels, workflow hors cohorte) qui ne
    #    reviendront JAMAIS sur l'heberge : les compter comme charge rendue
    #    verrouille la liberation des que trois jobs statiques tournent, soit
    #    le regime normal d'une journee de PRs (review du coordinateur,
    #    28/10 -- le defaut avait change de signe, pas de nature).
    #
    #    Le cote heberge n'est pas un seuil absolu mais la MARGE de l'offre :
    #    plafond heberge (`HOSTED_CONCURRENCY_CAP`) moins les jobs heberges
    #    en file et en cours. Rendre la cohorte a une offre qui n'a pas la
    #    place, c'est la nuit du 27/10.
    #
    #    Pourquoi la seule lecture « l'offre hebergee n'attend pas » ne
    #    suffit pas (reserve du coordinateur, 28/10) : pendant que la
    #    cohorte tourne en local, l'offre hebergee ne porte QUE les jobs
    #    hors debordement -- elle parait donc allegee, meme quand la charge
    #    de la cohorte est enorme. Liberer sur cette seule lecture rend
    #    la cohorte entiere a une offre qui s'etouffe derriere, et le dwell
    #    de 90 min interdit ensuite de revenir a `true` : on rejoue la
    #    nuit du 27/10.
    #
    #    Les conditions sont donc CUMULEES :
    #      a) l'offre hebergee n'attend pas (premise NEGATIVE : elle
    #         n'est etablie que par une lecture COMPLETE) ;
    #      b) la marge hebergee est strictement positive, et son terme
    #         « en cours » est entierement lu (sinon la marge est une borne
    #         superieure) ;
    #      c) la charge rendue de la COHORTE (en file + en cours) tient dans
    #         cette marge, sur une lecture complete et non tronquee ;
    #      d) la mesure est CONFIRMEE par une SECONDE lecture de la charge
    #         rendue, espacee de `--confirm-seconds` : une seule lecture peut
    #         tomber sur un instant vide (le parc vient de finir un lot).
    #         Les DEUX lectures doivent tenir dans la marge : c'est la lecture
    #         la plus haute qui decide, jamais la plus basse.
    #
    #    Toute condition non remplie est un HOLD qui NOMME celle qui
    #    manque : un operateur doit pouvoir lire pourquoi la liberation n'a
    #    pas eu lieu.
    release_blockers: list[str] = []
    if hosted.partial:
        # La lecture hebergee a ECHOUE : « l'offre hebergee n'attend pas » est
        # une affirmation NEGATIVE, elle n'est PAS etablie par une lecture
        # partielle. La liberation reste donc bloquee -- fail-CLOSED.
        release_blockers.append(
            f"lecture hebergee PARTIELLE ({hosted.reason}) : « l'offre "
            f"hebergee n'attend pas » n'est pas etablie"
        )
    if hosted.truncated:
        release_blockers.append(
            f"lecture hebergee TRONQUEE ({hosted.reason}) : « l'offre "
            f"hebergee n'attend pas » n'est pas etablie"
        )
    elif hosted.old != 0:
        release_blockers.append(
            f"l'offre hebergee attend encore ({hosted.old} job(s) de plus de "
            f"{saturation_minutes:.0f} min, plus ancien "
            f"{hosted.oldest_age_min:.0f} min)"
        )
    def unreadable(reason: str) -> Decision:
        return Decision(
            action="UNREADABLE",
            reason=reason,
            current=current,
            details=details(),
        )

    if not release_blockers:
        # Les premises « l'offre hebergee n'attend pas » tiennent : c'est ICI
        # que la charge rendue doit etre etablie. Son absence,
        # son illisibilite et sa troncature ne sont pas des reports -- ce
        # sont des mesures ILLISIBLES (fail-CLOSED, jamais une liberation).
        if cohort is None:
            release_blockers.append(
                "la charge rendue de la cohorte n'a pas ete mesuree : « la "
                "charge rendue tient dans la marge hebergee » n'est pas "
                "etablie"
            )
        elif not cohort.complete:
            return unreadable(
                f"la charge rendue de la cohorte n'est pas mesurable "
                f"({cohort.reason}) : ni la liberation ni son refus ne sont "
                f"etablis -- aucune bascule"
            )
        else:
            if hosted.in_progress_unread > 0:
                release_blockers.append(
                    f"{hosted.in_progress_unread} run(s) heberge(s) en cours "
                    f"non lu(s) (budget de lecture) : le nombre de jobs "
                    f"heberges en cours est une borne INFERIEURE, donc la "
                    f"marge hebergee ({margin}) est une borne SUPERIEURE"
                )
            elif margin <= 0:
                release_blockers.append(
                    f"marge hebergee nulle ou negative : plafond "
                    f"{hosted_cap}, {hosted.queued} job(s) heberge(s) en file "
                    f"+ {hosted.in_progress} en cours -> marge {margin}"
                )
            if cohort.truncated:
                release_blockers.append(
                    f"lecture de la charge rendue TRONQUEE "
                    f"({cohort.reason}) : le compte de la cohorte est une "
                    f"borne INFERIEURE"
                )
            if cohort.in_progress_unread > 0:
                release_blockers.append(
                    f"{cohort.in_progress_unread} run(s) local(aux) en cours "
                    f"non lu(s) : la charge rendue de la cohorte est une "
                    f"borne INFERIEURE"
                )
            if margin > 0 and cohort.charge > margin:
                release_blockers.append(
                    f"la charge rendue de la cohorte ({cohort.charge} job(s) : "
                    f"{cohort.queued} en file + {cohort.in_progress} en cours) "
                    f"depasse la marge hebergee ({margin} = plafond "
                    f"{hosted_cap} - {hosted.queued} en file - "
                    f"{hosted.in_progress} en cours)"
                )
            if cohort_confirm is None:
                release_blockers.append(
                    "la confirmation manque (seconde lecture de la charge "
                    "rendue non faite) : la charge rendue n'est pas etablie"
                )
            elif not cohort_confirm.complete:
                return unreadable(
                    f"la seconde lecture de la charge rendue n'est pas "
                    f"mesurable ({cohort_confirm.reason}) : la charge rendue "
                    f"n'est pas confirmee -- aucune bascule"
                )
            else:
                if cohort_confirm.truncated:
                    release_blockers.append(
                        f"seconde lecture TRONQUEE "
                        f"({cohort_confirm.reason}) : la charge rendue "
                        f"confirmee est une borne INFERIEURE"
                    )
                if cohort_confirm.in_progress_unread > 0:
                    release_blockers.append(
                        f"{cohort_confirm.in_progress_unread} run(s) "
                        f"local(aux) en cours non lu(s) sur la seconde "
                        f"lecture : la charge rendue confirmee est une borne "
                        f"INFERIEURE"
                    )
                if margin > 0 and cohort_confirm.charge > margin:
                    release_blockers.append(
                        f"la confirmation contredit la premiere lecture : "
                        f"{cohort_confirm.charge} job(s) de cohorte au lieu "
                        f"de {margin} ou moins (marge hebergee) -- la charge "
                        f"rendue n'est pas confirmee"
                    )
    if not release_blockers:
        return switch(
            "false",
            f"la charge rendue de la cohorte tient dans la marge hebergee : "
            f"{cohort.charge if cohort else '?'} job(s) confirme(s) a "
            f"{cohort_confirm.charge if cohort_confirm else '?'} sur la "
            f"seconde lecture, marge {margin} (plafond {hosted_cap} - "
            f"{hosted.queued} job(s) en file - {hosted.in_progress} en cours) "
            f"et l'offre hebergee n'attend pas -- la cohorte revient a "
            f"l'offre hebergee",
        )

    # 3. Offre hebergee saturee ET parc local libre : le local absorbe.
    #    « saturee » est une premisse POSITIVE (« au moins N jobs ages ») :
    #    la troncature de l'offre hebergee ne l'annule pas, elle ne fait que
    #    sous-compter. « Le parc local n'est PAS affame » est une premisse
    #    NEGATIVE : sous troncature locale elle n'est pas etablie par la
    #    lecture des runs -- mais l'INVENTAIRE des runners l'etablit alors
    #    par une affirmation positive (« au moins K slots en ligne et
    #    inoccupes »), insensible a la troncature (tranche du 31/10). Sans
    #    inventaire lisible, la regle fail-CLOSED revient.
    inventory_establishes = (
        local.inventory_read and local.cohort_free >= min_free_slots
    )
    if (
        hosted.old >= saturation_jobs
        and local.free >= min_free_slots
        and (not local.truncated or inventory_establishes)
    ):
        if local.truncated:
            evidence = (
                f"lecture locale tronquee ({local.reason}) mais l'inventaire "
                f"etablit le parc : {local.cohort_free} runner(s) de cohorte "
                f"en ligne et inoccupes (seuil {min_free_slots})"
            )
        else:
            evidence = f"parc local libre ({local.free} slot(s))"
        return switch(
            "true",
            f"offre hebergee saturee ({hosted.old} job(s) en file depuis plus "
            f"de {saturation_minutes:.0f} min, plus ancien {hosted.oldest_age_min:.0f} min) "
            f"et {evidence} -- le local absorbe",
        )

    notes = []
    if local.truncated and not inventory_establishes:
        # Deux causes distinctes, nommees separement : l'inventaire n'a pas
        # ete lu, ou il ne montre pas assez de slots libres de cohorte. Une
        # cause silencieuse ferait lire « troncature » la ou l'inventaire a
        # en fait parle.
        if not local.inventory_read:
            pourquoi = "inventaire des runners illisible"
        else:
            pourquoi = (
                f"{local.cohort_free} runner(s) de cohorte en ligne et "
                f"inoccupes (seuil {min_free_slots})"
            )
        notes.append(
            f"lecture locale TRONQUEE ({local.reason}) et {pourquoi} : "
            f"« le parc local n'est pas affame » n'est pas etablie -> pas de "
            f"debordement vers le local"
        )
    # Un operateur doit pouvoir lire l'etat des deux cotes du calcul de
    # liberation, meme quand la liberation n'a meme pas ete tentee.
    if hosted.partial:
        notes.append(
            f"lecture hebergee PARTIELLE ({hosted.reason}) : les compteurs "
            f"lus ({hosted.old} job(s) de plus de {saturation_minutes:.0f} min) "
            f"sont des BORNES INFERIEURES -- la saturation est etablie si ce "
            f"compte atteint le seuil {saturation_jobs}"
        )
    notes.append(
        f"marge hebergee {margin} (plafond {hosted_cap} - "
        f"{hosted.queued} job(s) heberge(s) en file - {hosted.in_progress} "
        f"en cours)"
    )
    if cohort is not None:
        notes.append(
            f"charge rendue de la cohorte {cohort.charge} job(s) "
            f"({cohort.queued} en file + {cohort.in_progress} en cours)"
            + ("" if cohort.complete else f" [ILLISIBLE : {cohort.reason}]")
        )
    return hold(
        f"conditions non reunies : {hosted.old} job(s) heberge(s) en file "
        f"au-dela de {saturation_minutes:.0f} min (seuil {saturation_jobs}), "
        f"{local.free} slot(s) local(aux) libre(s) (seuil {min_free_slots})"
        + (" ; " + " ; ".join(notes) if notes else "")
        + (
            " ; liberation bloquee : " + " ; ".join(release_blockers)
            if release_blockers
            else ""
        ),
        None,
    )


def last_run_age_minutes_from_payload(
    payload: str,
    now: datetime,
    current_run_id: str | None = None,
) -> tuple[float | None, str]:
    """Age du dernier passage, lu dans un payload DÉJÀ REÇU.

    Le cœur pur de `last_run_age_minutes()` : le payload de l'API des runs du
    contrôleur et l'horloge sont reçus, l'écart est calculé. Aucun appel,
    aucune lecture, aucune écriture : le module ne parle à personne.

    Le run COURANT est exclu -- il est déjà dans la liste, et sans cette
    exclusion l'écart serait toujours nul et le déclencheur ne déclencherait
    jamais.

    Rend `(age, motif)`. `age` vaut `None` quand l'écart n'a pas pu être
    établi (payload illisible, aucun passage antérieur) : le garde-fou ne peut
    alors rien interdire, et l'absence d'interdiction est la direction qui
    laisse la soupape fonctionner.
    """
    try:
        data = json.loads(payload)
    except json.JSONDecodeError:
        return None, "reponse non-JSON"
    runs = data.get("workflow_runs") if isinstance(data, dict) else None
    if not isinstance(runs, list):
        return None, "reponse inattendue"
    for run in runs:
        if not isinstance(run, dict):
            continue
        rid = run.get("id")
        if current_run_id and str(rid) == str(current_run_id):
            continue
        created = run.get("created_at")
        if not isinstance(created, str):
            continue
        try:
            stamp = datetime.fromisoformat(created.replace("Z", "+00:00"))
        except ValueError:
            continue
        return (now - stamp).total_seconds() / 60.0, ""
    return None, "aucun passage anterieur du controleur"
