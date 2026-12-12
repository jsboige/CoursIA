#!/usr/bin/env python3
"""La COUPE DE DÉCISION de la famine des runners (#26364, tranche T7).

`scripts/ci/check_runner_starvation.py` MESURE : il lit l'inventaire des
runners, la file des runs, l'état du miroir et le journal, puis il rend un
verdict. Ce module porte ce qui se DÉCIDE, une fois les mesures reçues.

Il ne parle à PERSONNE : ni réseau, ni disque, ni horloge, ni journal, ni
code de sortie. Il reçoit des structures déjà lues et rend des structures --
un VERDICT, une liste de warnings, un couple (mesure, raison). C'est ce qui
permet de le tester hors ligne, sur des fixtures enregistrées, et de le
comparer à l'organe d'avant sur des scénarios rejouables.

Ce qui se DÉCIDE ici
---------------------
* le VERDICT du passage (`evaluate`) : EXTINCTION, LABEL INCONNU, perte
  partielle de capacité, STARVATION (rouge) ou STARVATION NON CONCLU
  (warning), LISTING INCOMPLET, LECTURE API INCOMPLETE, la note de
  profondeur VIVANTE, et la réponse au prédicat POOL LOSS / POOL ABSENT ;
* le prédicat par HÔTE (`evaluate_host_loss`) ;
* le verdict du MIROIR (`mirror_verdict`) ;
* la PORTE DE MESURE (`gate_measurement`).

Ce qui reste dans l'organe
--------------------------
* la MESURE : `gh api`, la lecture des compteurs et du journal du miroir,
  les compteurs d'appels ;
* le VOCABULAIRE des données mesurées (`RunnerInventory`, `Starvation`,
  `DeclaredHosts`, `MirrorState`, `JobRow`, `CallStats`), qui reste la
  compétence de l'organe ;
* les COMMANDES CLI et les CODES DE SORTIE.

Les formes mesurées sont décrites ici par STRUCTURE (`typing.Protocol`) :
le module n'importe pas l'organe (la flèche est à sens unique), il lit
seulement les attributs qu'il nomme. Les mêmes constantes qu'avant sont
RELUES, jamais recopiées : `DEFAULT_LABEL`,
`LIVE_DEPTH_SATURATION_THRESHOLD`, `MIRROR_WARN_MARKER` et
`DEFAULT_MIRROR_COUNTER_FRESH_S` vivent désormais ici, et l'organe les
RELIT depuis ce module.

Les quatre noms historiques restent des ALIAS dans l'organe : les
consommateurs existants (`rs.evaluate`, `mod.evaluate_host_loss`,
`rs.mirror_verdict`, `rs.gate_measurement`) les trouvent sans changer.
"""

from __future__ import annotations

import re
from collections import defaultdict
from dataclasses import dataclass, field
from typing import Protocol

# Le label mesuré par défaut : c'est le LABEL que la décision assume quand
# l'appelant n'en nomme pas. RELU par l'organe, qui s'en sert comme défaut
# de son option `--label`.
DEFAULT_LABEL = "coursia-linux"
# #26739 -- le seuil de saturation PARTAGÉ avec le balayeur de portes stale
# (même valeur que `QUEUE_SATURATED_N` dans son workflow) : en dessous, la
# mesure complète de la profondeur vivante ne peut pas changer le verdict de
# saturation, donc elle n'est pas payée (114 appels par invocation, sur un
# quota horaire partagé par tous les workflows du dépôt).
LIVE_DEPTH_SATURATION_THRESHOLD = 800
# Fraîcheur maximale du compteur pour qu'une panne soit dite ACTIVE : au
#-delà, la boucle de rafraîchissement est arrêtée (service désactivé, hôte
# éteint) -- c'est un constat DIFFÉRENT d'un miroir qui échoue, et le
# confondre produirait un rouge permanent sur un état figé depuis des
# semaines. La comparaison se fait sur la date de MODIFICATION du compteur,
# qui est réécrite à chaque échec ET à chaque succès.
DEFAULT_MIRROR_COUNTER_FRESH_S = 600.0
# Le marqueur que le superviseur écrit dans SON journal, et que la décision
# cite (verbatim) quand elle nomme la cause d'un miroir figé.
MIRROR_WARN_MARKER = "[WARN][mirror]"


# --- Les formes mesurées, décrites par STRUCTURE --------------------------
#
# Le module ne connaît pas les dataclasses de l'organe (il ne doit pas
# importer l'organe : la flèche est à sens unique). Il décrit donc la FORME
# dont il a besoin -- c'est un contrat structurel, vérifié par le typage et
# par les tests, pas une copie de la mesure.


class _JobRow(Protocol):
    """Une ligne de job, telle que la mesure la rend."""

    workflow: str
    run_number: int
    job_name: str
    age_min: float | None


class _CallStats(Protocol):
    """Le compteur d'appels `gh` d'un passage, échecs compris."""

    calls: int
    failures: list[tuple[str, int, str]]

    @property
    def failed(self) -> int:
        ...

    def summary(self) -> str:
        ...

    def examples(self, limit: int = 3) -> str:
        ...


class _Inventory(Protocol):
    """L'inventaire mesuré des runners du label."""

    online: list[str]
    offline: list[str]

    @property
    def available(self) -> bool:
        ...


class _Starvation(Protocol):
    """La faim mesurée : les jobs affamés, les jobs en cours, et surtout
    ce qui n'a PAS pu être lu (le silence n'est pas une absence)."""

    starved: list[_JobRow]
    in_progress: list[_JobRow]
    unexamined: dict[str, int]
    stats: _CallStats
    job_reads: int
    skipped_young: int
    budget_unread: list[tuple[str, int, float]]
    in_progress_unread: int
    in_progress_satisfied_exit: int
    in_progress_skipped_proven: int
    listing_failed: set[str]
    queued_runs_seen: int


class _DeclaredHosts(Protocol):
    """L'inventaire DÉCLARÉ des hôtes de pool."""

    hosts: dict[str, int]
    source: str
    error: str
    available: bool


class _MirrorState(Protocol):
    """L'état du miroir d'objets, tel que l'hôte qui le porte l'écrit."""

    available: bool
    reason: str
    fails: int | None
    counter_age_s: float | None
    ok_age_s: float | None
    warn_line: str
    fails_path: str
    threshold: int


@dataclass
class Verdict:
    status: str = "OK"  # OK | ERROR -- fixé par evaluate()
    errors: list[str] = field(default_factory=list)
    warnings: list[str] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)


_HOST_SUFFIX = re.compile(r"-\d+$")


def _host_of(runner_name: str) -> str:
    """Nom de l'hote extrait du nom de slot (suffixe '-N' jeté).

    Le format canonique sur la flotte est `<host>-<slot>` (ex :
    `myia-ai-01-wsl-1` -> host `myia-ai-01-wsl` ; `myia-po-2024-linux-docker-3`
    -> host `myia-po-2024-linux-docker`). Les noms qui ne portent pas ce
    suffixe (futur format) restent tels quels -- la détection par hôte est
    best-effort, le prédicat EXTINCTION global reste la borne dure.
    """
    return _HOST_SUFFIX.sub("", runner_name)


def _busy_slots(inv: object) -> list[str]:
    """Noms des runners DU LABEL occupés, lus sur l'inventaire (#28813).

    Un runner `busy` exécute un job qui exige ses labels : il prouve donc
    qu'un job du label est en cours, **sans payer une seule lecture de jobs**.
    C'est la même preuve que la passe 2 achète aujourd'hui jusqu'à 20 appels
    `jobs`, et l'inventaire est déjà payé un appel plus tôt dans le passage.

    Inventaire indisponible (droit admin absent, `RUNNERS_READ_PAT` muet) ou
    champ `busy` absent : liste VIDE. Fail-CLOSED, meme discipline que
    `fetch_inventory` -- une occupation non etablie n'est pas une preuve, et
    l'appelant garde alors le comportement d'avant.
    """
    return list(getattr(inv, "busy", []) or [])


def _count_in_progress(st: _Starvation) -> str:
    """Compte rendu des jobs en cours (#28552).

    La passe in_progress saute les runs plus jeunes que le seuil dès que la
    garde anti-faux-positif est satisfaite : le nombre lu n'est alors qu'une
    BORNE INFÉRIEURE, et le dire « au moins N » est exact. Un échantillon lu en
    entier rend le compte exact, comme avant.
    """
    if st.in_progress_satisfied_exit or st.in_progress_skipped_proven:
        return f"au moins {len(st.in_progress)}"
    return str(len(st.in_progress))


def _sample_only(st: _Starvation) -> str:
    """Portée du décompte d'affamés (review ai-01 du 25/11, #28552).

    Le décompte ne vaut que pour les runs LUS. Tant qu'il reste des runs non
    lus -- hors échantillon in_progress, ou faute de budget sur la passe
    queued -- un job queued au-delà du seuil peut s'y cacher : la conclusion
    « rien d'affame » se dit alors dans l'echantillon, jamais dans l'absolu.
    Rendre la chaîne vide quand tout est lu garde la formulation d'avant mot
    pour mot (aucun consommateur ne lit un nota bene qui n'existe pas).
    """
    unread = st.in_progress_unread + len(st.budget_unread)
    if not unread:
        return ""
    return (f" (decompte etabli dans l'echantillon seulement : {unread} run(s) "
            f"non lu(s) peuvent encore porter un job affame)")


def evaluate_host_loss(inv: _Inventory,
                       declared: _DeclaredHosts | None = None) -> list[str]:
    """Warnings de perte de pool par hôte (#20697 point 4).

    Constat fondateur (12:45Z) : le pool `myia-ai-01-wsl` est resté 0 online
    pendant ~2 jours alors que les 10 conteneurs tournaient (visible côté
    superviseur, invisible côté GitHub). Aucun signal n'a nommé cette
    disjonction -- l'organe EXTINCTION global ne rougit que si TOUS les
    online tombent (les 10 slots étaient OFFLINE côté GitHub, mais d'autres
    hôtes du label restaient online ; l'extinction globale n'a jamais tire).

    Le prédicat par hôte : `online == 0` ET `offline > 0` -- les conteneurs
    existent (slots listes, ne serait-ce qu'en OFFLINE) mais aucun n'a pu
    s'inscrire. C'est la disjonction superviseur mort / conteneurs vivants
    sur UN hôte, pas la famine globale.

    Un hôte avec `online > 0` et `offline > 0` n'est PAS une perte de pool :
    certains slots sont en cours de redémarrage et le pool rend des jobs.
    C'est la garde anti-FP, mesure du jour : `myia-po-2024-linux-docker-3`
    est OFFLINE pendant que `myia-po-2024-linux-docker-1` est ONLINE, et
    l'inventaire rend `online=1, offline=1` -- on NE DOIT PAS alerter.
    """
    if not inv.available:
        return []
    online = set(inv.online)
    offline = set(inv.offline)
    by_host: dict[str, dict[str, int]] = defaultdict(lambda: {"online": 0, "offline": 0})
    for name in online | offline:
        host = _host_of(name)
        bucket = by_host[host]
        if name in online:
            bucket["online"] += 1
        else:
            bucket["offline"] += 1
    out: list[str] = []
    for host, counts in sorted(by_host.items()):
        if counts["online"] == 0 and counts["offline"] > 0:
            out.append(
                f"POOL LOSS: host {host} a 0 runner online et {counts['offline']} offline -- "
                f"conteneurs listes mais aucun ne s'inscrit (superviseur mort ? #20697)"
            )

    # POOL ABSENT -- le residu du point 4 (#20697). L'hote DECLARE n'apparait
    # ni en online ni en offline : zero runner inscrit cote GitHub, alors que
    # ses conteneurs peuvent tourner. Le predicat ci-dessus exige `offline > 0`
    # et ne peut donc structurellement pas le voir : c'est le cas fondateur
    # (10 conteneurs vivants, 0 runner inscrit, ~2 jours sans signal).
    # Un hote declare qui apparait, meme offline, est deja couvert (ou non)
    # par le predicat precedent : on ne double pas le message.
    if declared is not None and declared.available:
        for host, slots in sorted(declared.hosts.items()):
            if host in by_host:
                continue
            attendu = (f"{slots} slot(s) attendu(s)" if slots
                       else "nombre de slots non chiffre")
            out.append(
                f"POOL ABSENT: host {host} declare ({attendu}) n'a AUCUN runner "
                f"dans l'inventaire du label -- ni online ni offline : le "
                f"superviseur ne s'inscrit plus (conteneurs peut-etre vivants, "
                f"invisibles cote GitHub). Declaration: {declared.source} ; "
                f"si l'hote est retire volontairement, mettre ce fichier a jour "
                f"(#20697)"
            )
    return out


def mirror_verdict(state: _MirrorState,
                   counter_fresh_s: float = DEFAULT_MIRROR_COUNTER_FRESH_S,
                   ) -> tuple[list[str], list[str], list[str]]:
    """(errors, warnings, notes) de l'état du miroir.

    La panne ACTIVE (compteur d'échecs >= seuil ET compteur fraîchement
    réécrit) est un ROUGE : la boucle tourne et le miroir échoue -- c'est
    exactement l'incident du 26/10, où le miroir était figé depuis 19 jours.
    Un compteur figé (vieux) est une NOTE : la boucle est arrêtée ou l'état
    est ancien, et la cause n'est pas la même -- un rouge permanent sur un
    état figé apprendrait à être ignoré (cf la discipline anti-FP de cet
    organe).
    """
    errors: list[str] = []
    warnings: list[str] = []
    notes: list[str] = []
    if not state.available:
        notes.append(f"miroir: etat non lisible ici ({state.reason}) -- "
                     f"ce passage ne conclut rien sur le miroir")
        return errors, warnings, notes

    fails = state.fails
    age = state.counter_age_s
    if fails is None:
        notes.append("miroir: compteur d'echecs illisible "
                     f"({state.fails_path}) -- l'etat du miroir n'est pas "
                     f"conclu")
    else:
        fresh = age is not None and age <= counter_fresh_s
        if fails >= state.threshold and fresh:
            line = state.warn_line or (f"{MIRROR_WARN_MARKER} refresh en echec "
                                       f"{fails} fois de suite")
            errors.append(
                f"MIROIR FIGE: {line} -- {fails} echec(s) consecutifs "
                f"(seuil {state.threshold}), compteur reecrit il y a "
                f"{age:.0f}s. La boucle de rafraichissement tourne et echoue : "
                f"chaque checkout retelecharge l'historique complet depuis le "
                f"serveur. Verifier la propriete du miroir (chown) et le reseau."
            )
        elif fails >= state.threshold:
            notes.append(
                f"miroir: {fails} echec(s) consecutifs recorded(s) (seuil "
                f"{state.threshold}) MAIS le compteur n'est plus reecrit "
                f"(dernier ecrit il y a {age:.0f}s) : la boucle de "
                f"rafraichissement est arretee ou l'etat est fige depuis "
                f"longtemps -- cause differente d'un miroir qui echoue, donc "
                f"pas un rouge."
                if age is not None else
                f"miroir: {fails} echec(s) consecutifs records (seuil "
                f"{state.threshold}), age du compteur inconnu -- pas un rouge."
            )
        else:
            notes.append(f"miroir: {fails} echec(s) consecutif(s) (seuil "
                         f"{state.threshold}) -- aucun gel constate")
    if state.ok_age_s is not None:
        notes.append(f"miroir: dernier rafraichissement reussi il y a "
                     f"{state.ok_age_s:.0f}s")
    return errors, warnings, notes


def gate_measurement(
    *,
    every_n: int,
    run_number: int | None,
    event_name: str,
) -> tuple[bool, str]:
    """Décide si CE passage paie la mesure complète (#22937).

    Le heartbeat `workflow_run` d'une advisory se déclenche sur CHAQUE fin
    d'ancre. Mesure sur 24 h (fenêtre `created=` côté serveur, sans
    troncature de pagination) : 418 fins « Secret Scan » (309 pull_request
    + 109 push) et 300 fins « Notebook outputs required » (238 + 62), soit
    718 fins d'ancre -- 29,92/h, 60,62 runs/h pour la paire d'advisories, ~8
    appels API par passage (compteur du script), donc ~479 appels/h sur le
    jeton de dépôt (budget 1000 req/h). Le 2026-10-28 22:04Z : « API rate
    limit exceeded for installation », puis 18 rouges sur `main` en 10 min.

    La porte borne la MESURE, pas le RUN : le run existe toujours, son
    rapport de cadence servie -- le devoir #15332 -- est émis à chaque
    passage, et c'est cette SURVIE de l'observateur qui est la garantie. Un passage sur
    `every_n` paie la lecture complète (inventaire + jobs des runs) ; les
    autres ne paient que la lecture de la cadence servie (1 appel).

    La jambe `schedule` n'est PAS concernée : elle est la cadence de
    RÉFÉRENCE de l'advisory, elle mesure toujours. Le gate ne s'applique
    qu'aux runs `workflow_run` -- jusqu'au #25510 (E1, 2026-11-12) cela
    laissait intact l'advisory `runner-starvation-advisory.yml`
    (coursia-ephemeral), le seul des trois sans heartbeat ; il en a reçu un
    depuis, avec la même porte que ses deux frères : la sonde observe le
    pool qui sert les jobs Lean, elle ne peut pas dépendre du seul
    scheduler (#15332).

    `every_n <= 1` désactive la porte : le defaut est volontairement
    inerte, pour qu'un appelant tiers ne change pas de comportement sans
    l'avoir demandé.
    """
    if every_n <= 1:
        return True, "porte inactive (every_n<=1) : mesure complete"
    if event_name != "workflow_run":
        return True, (
            f"jambe {event_name or 'inconnue'} : mesure complete "
            "(cadence de reference, jamais gatee)"
        )
    if run_number is None:
        return True, "numero de run inconnu : mesure complete"
    if run_number % every_n == 0:
        return True, f"run {run_number} : 1 sur {every_n} -> mesure complete"
    return False, (
        f"run {run_number} : mesure CADENCE SEULE (1 sur {every_n}) -- la "
        "lecture complete (inventaire + jobs des runs) n'est pas payee"
    )


def evaluate(inv: _Inventory, st: _Starvation, warn_floor: int,
             label: str = DEFAULT_LABEL,
             declared: _DeclaredHosts | None = None,
             live_depth: int | None = None,
             live_depth_bound: int | None = None,
             live_depth_error: str = "") -> Verdict:
    v = Verdict()

    if inv.available:
        if not inv.online and not inv.offline:
            # Aucun runner enregistre ne porte le label : c'est un LABEL
            # INCONNU, pas une extinction. Mesure du 2026-10-23 : la sonde
            # `coursia-lean` rougissait « superviseur(s) mort(s) ? (offline:
            # aucun) » a chaque passage depuis la veille alors que 40 runners
            # etaient online et qu'aucun workflow de `main` ne routait plus
            # vers ce label -- le pool a ete migre, la sonde est restee. Le
            # rouge permanent est exactement ce que la garde anti-FP du
            # predicat STARVATION interdit ailleurs : il apprend a etre
            # ignore. Le symptome reste mesure independamment (jobs queued
            # sans in_progress) : si un workflow route encore vers ce label,
            # STARVATION rougira pour la bonne raison.
            v.warnings.append(
                f"LABEL INCONNU: aucun runner enregistre ne porte le label "
                f"« {label} » -- label retire de la flotte, ou sonde obsolete ? "
                f"Si un workflow route encore vers lui, ses jobs ne demarreront "
                f"jamais ; sinon retirer cette sonde."
            )
        elif not inv.online:
            v.errors.append(
                f"EXTINCTION: aucun runner online ne porte le label -- superviseur(s) mort(s) ? "
                f"(offline: {', '.join(inv.offline) or 'aucun'})"
            )
        elif len(inv.online) < warn_floor:
            v.warnings.append(
                f"perte partielle de capacite: {len(inv.online)} runner(s) online "
                f"(< {warn_floor}) : {', '.join(inv.online)} ; offline: {', '.join(inv.offline) or 'aucun'}"
            )
        else:
            v.notes.append(f"{len(inv.online)} runner(s) online: {', '.join(inv.online)}")
    else:
        v.notes.append(f"inventaire non lisible ({getattr(inv, 'reason', '')}) -- garde sur le seul symptome")

    unq = st.unexamined.get("queued", 0)
    if unq:
        v.notes.append(
            f"{unq} run(s) queued plus vieux que la fenetre d'examen -- classe "
            f"ABANDONNEE (hygiene de file), pas extinction : hors predicat, "
            f"jamais un rouge. Cf pr-gate-stale-sweep / cancel-organs."
        )

    # #22215 : ce que la lecture a coute, et ce qu'elle n'a pas pu lire. Un
    # passage ou des appels ont echoue ne conclut NI `OK` NI `STARVATION` sur
    # le silence -- c'est exactement ainsi que le run 39976669812 a annonce
    # « AUCUN job in_progress » alors que 34 runs l'etaient.
    v.notes.append(
        f"lecture: {st.stats.summary()} ; {st.job_reads} run(s) inspecte(s), "
        f"{st.skipped_young} run(s) queued trop jeune(s) pour affamer "
        f"(aucun appel jobs)."
    )
    if st.in_progress_satisfied_exit:
        v.notes.append(
            f"{st.in_progress_satisfied_exit} run(s) in_progress plus jeune(s) "
            f"que le seuil, non lus apres la preuve qu'un job du label tourne "
            f"(#28552) -- un job n'est jamais plus vieux que son run, donc "
            f"aucun ne peut y porter un job affame. Le compte de jobs en cours "
            f"est une borne inferieure."
        )
    if st.in_progress_unread:
        v.notes.append(
            f"{st.in_progress_unread} run(s) in_progress hors echantillon -- "
            f"non lus : la preuve qu'un job du label tourne n'en depend pas, "
            f"mais un job queued au-dela du seuil peut s'y cacher, donc le "
            f"compte d'affames n'est etabli QUE dans l'echantillon."
        )
    if st.budget_unread:
        oldest_unread = max(a for _, _, a in st.budget_unread)
        v.warnings.append(
            f"BUDGET DE LECTURE: {len(st.budget_unread)} run(s) queued > seuil "
            f"non inspecte(s) au-dela du budget (plus vieux: "
            f"{oldest_unread:.0f} min). Un affame peut s'y cacher : "
            f"augmenter --job-read-budget si la file est durablement profonde."
        )
    if st.stats.failed:
        v.errors.append(
            f"LECTURE API INCOMPLETE: {st.stats.failed} appel(s) gh en echec "
            f"sur {st.stats.calls} -- le passage ne prouve ni file saine ni "
            f"famine. Exemples: {st.stats.examples()}"
        )
    if st.listing_failed:
        # #22234 (dossier adjoint c.6378853422) : un listing qui revient en
        # TABLEAU est du JSON valide -- `_gh_json` ne le compte pas comme un
        # echec d'appel, seul `listing_failed` le trace. Sans cette jambe, le
        # passage rendait OK sur une file jamais lue (fail-open).
        v.errors.append(
            f"LISTING INCOMPLET: listing(s) {sorted(st.listing_failed)} "
            f"illisible(s) (reponse non-dict) -- le passage ne prouve ni "
            f"file saine ni famine."
        )

    # Profondeur VIVANTE de la file (#26719) : la MEME mesure que
    # `scripts/ci/gh_queue_health.py --live-depth` (population queued MOINS
    # les classes de fantomes mesurees). La sonde, elle, compte des RUNS dans
    # sa fenetre d'examen : quand les deux chiffres divergent, on les NOMME
    # tous les deux -- un seul ferait croire a une file saine ou a une famine
    # selon qui le lit. Le predicat STARVATION reste au niveau des JOBS :
    # cette note informe, elle ne juge pas.
    if live_depth is not None:
        v.notes.append(
            f"profondeur VIVANTE de la file: {live_depth} run(s) (fantomes "
            f"exclus -- meme mesure que scripts/ci/gh_queue_health.py "
            f"--live-depth)"
        )
        if st.queued_runs_seen != live_depth:
            gap = st.queued_runs_seen - live_depth
            if gap > 0:
                cause = (
                    f"l'ecart est la classe de fantomes mesuree par "
                    f"scripts/ci/gh_queue_health.py (pre-cutoff, pr-closed, "
                    f"scheduled-orphan, no-job) et la part de file plus "
                    f"vieille que la fenetre d'examen de cette sonde"
                )
            else:
                cause = (
                    f"ecart NEGATIF : cette sonde voit MOINS de runs que la "
                    f"profondeur vivante -- restriction --workflow ou fenetre "
                    f"d'examen plus etroite de son cote, jamais un fantome "
                    f"supplementaire"
                )
            v.notes.append(
                f"profondeur de file divergente: {st.queued_runs_seen} run(s) "
                f"queued vu(s) par cette sonde vs {live_depth} run(s) de "
                f"profondeur VIVANTE -- ecart {gap:+d}, {cause}"
            )
    elif live_depth_bound is not None:
        # La mesure n'a pas ete payee : le brut de la file est sous le
        # seuil de saturation, ce qui PROUVE que la file n'est pas saturee.
        # Ce qui est annonce est un MAJORANT de la profondeur vivante (le
        # brut majore la vivante), jamais une profondeur -- et l'ecart avec
        # ce que la sonde voit n'est donc PAS affine : on ne l'affirme pas.
        v.notes.append(
            f"profondeur VIVANTE NON MESUREE: au plus {live_depth_bound} "
            f"run(s) vivants (majorant -- le brut de la file est sous le "
            f"seuil de saturation {LIVE_DEPTH_SATURATION_THRESHOLD} ; "
            f"mesure complete non payee)"
        )
    elif live_depth_error:
        # Mesure TENTEE et echouee : on le dit, et ca reste une WARNING --
        # un instrument indisponible ne rend ni la file saine ni la famine
        # prouvee. Sans raison fournie, l'appelant ne mesure pas la
        # profondeur (appelant historique) : silence, pas une affirmation.
        v.warnings.append(
            f"PROFONDEUR VIVANTE non mesuree ({live_depth_error}) -- le "
            f"verdict porte sur les jobs affames, pas sur la profondeur de "
            f"la file"
        )

    busy = _busy_slots(inv)
    if st.starved and not (st.in_progress or busy):
        oldest = max(r.age_min or 0 for r in st.starved)
        message = (
            f"STARVATION: {len(st.starved)} job(s) libelle queued > seuil (plus vieux: {oldest:.0f} min) "
            f"et AUCUN job in_progress -- la file ne drainne pas. Exemples: "
            + "; ".join(f"{r.workflow} #{r.run_number} ({r.job_name}, {r.age_min:.0f} min)" for r in st.starved[:5])
        )
        # L'absence d'in_progress n'est PROUVEE que par une lecture complete.
        # Trois angles morts la rendent NON ETABLIE : des appels en echec (run
        # 39976669812 : « AUCUN job in_progress » annonce sur 34 runs en
        # cours), des runs in_progress DELIBEREMENT non lus -- budget epuise
        # par la passe queued, dossier #22234 : 3 affames lus, 2 en cours
        # jamais regardes, evaluate lisait ce silence comme une absence -- et
        # un listing illisible. Un STARVATION en plus accuserait la file sur
        # un angle mort ; les erreurs LECTURE API INCOMPLETE / LISTING
        # INCOMPLET portent deja le constat de lecture.
        reasons = []
        if st.stats.failed:
            reasons.append("des appels ont echoue")
        if st.in_progress_unread:
            reasons.append(
                f"{st.in_progress_unread} run(s) in_progress hors echantillon, "
                f"non lus")
        if st.listing_failed:
            reasons.append(
                f"listing(s) {sorted(st.listing_failed)} illisible(s)")
        if reasons:
            v.warnings.append(
                f"{message} -- NON CONCLU : l'absence de job in_progress "
                f"n'est pas etablie ({' ; '.join(reasons)})."
            )
        else:
            v.errors.append(message)
    elif st.starved:
        # #28813 : quand la passe 2 n'a rien lu (preuve tenue par
        # l'inventaire), le compte de jobs en cours n'existe pas -- ce qui
        # est publie est alors l'occupation RELLE des slots du label, pas
        # « 0 job in_progress » qui se lirait comme une absence.
        capacity = (f"{_count_in_progress(st)} job(s) in_progress"
                    if st.in_progress
                    else f"{len(busy)} slot(s) du label occupes (inventaire)")
        v.notes.append(
            f"file profonde mais saine: {len(st.starved)} job(s) queued > seuil, "
            f"{capacity} -- capacite en train de drainer"
            f"{_sample_only(st)}"
        )
    elif st.in_progress or busy:
        tail = _sample_only(st)
        what = (f"{_count_in_progress(st)} job(s) in_progress" if st.in_progress
                else f"{len(busy)} slot(s) du label occupes (inventaire)")
        v.notes.append(
            f"{what}, "
            + (f"aucun job affame{tail}" if tail else "rien d'affame -- OK"))
    else:
        v.notes.append("ni queue affamee ni job en cours"
                       + (_sample_only(st) or " -- OK"))

    # Alertes de perte de pool par hote (#20697 point 4) -- disjointes de
    # EXTINCTION globale : un hote peut perdre tous ses online pendant que le
    # pool global reste vert (les autres hotes du label tournent). Cas
    # fondateur : myia-ai-01-wsl 0 online / 10 offline pendant ~2 jours,
    # EXTINCTION muette car d'autres hotes du label restaient online.
    # Inventaire vide = LABEL INCONNU, deja nomme ci-dessus : la perte par
    # hote n'a rien a comparer et dirait N fois la meme chose (un hote declare
    # serait « absent » par construction). On ne l'evalue que si le label a au
    # moins une entree mesuree.
    if inv.available and (inv.online or inv.offline):
        v.warnings.extend(evaluate_host_loss(inv, declared))
    if declared is not None and not declared.available and declared.error:
        # Un inventaire declare qu'on ne sait pas lire ne prouve pas qu'un
        # hote a disparu : note, jamais un rouge (meme discipline que
        # l'inventaire non lisible ci-dessus).
        v.notes.append(f"inventaire declare non lu ({declared.error}) -- "
                       f"predicat POOL ABSENT non evalue")

    v.status = "ERROR" if v.errors else "OK"
    return v
