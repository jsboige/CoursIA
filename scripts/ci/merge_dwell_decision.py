#!/usr/bin/env python3
"""La couche de DECISION du plancher de fusion (#26364, tranche T7).

`scripts/ci/merge_dwell.py` (l'organe) parle a `gh`, a `git` et au disque ;
ce module ne parle a PERSONNE. Il recoit des faits DEJA mesures (les runs
d'un workflow, les check-runs d'une tete, les racines shallow d'un depot) et
rend la FORME de la decision : le verdict du plancher, le motif d'un rouge,
la liste des racines mortes.

Ce que ce module decide
-----------------------
* le VERDICT du plancher (`evaluate`) ;
* la FORME du message « plancher non ecoule » et son inverse
  (`parse_pending_message`) ;
* le MOTIF d'un rouge sur la branche par defaut (`main_red_motif`) ;
* les ORGANES ROUGES qu'une PR repare (`red_organs`, `repair_motif`) ;
* la MORT d'une racine shallow (`prune_next_measure`, `prune_verdict`) ;
* le PARCOURS d'ascendance lisible (`ancestry_state`, `ancestry_step`,
  `ancestry_roots`, `ancestry_parents`).

Ce qui reste dans l'organe
---------------------------
Les EFFETS : les appels a `gh api`, les appels a `git`, la lecture et
l'ecriture de `.git/shallow`, le rendu et les codes de sortie.

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie et n'ecrit AUCUN fichier. La fleche est a sens unique : l'organe
importe ce module, ce module n'importe jamais l'organe.
"""

from __future__ import annotations

import re
from datetime import datetime, timedelta


#: Label qui leve le plancher sur une PR donnee.
WAIVER_LABEL = "merge-dwell-waived"

#: Minute du cron de `pr-gate-stale-sweep.yml` (l.102, `cron: '7 * * * *'`).
#: `lift` est arrondi a l'instant `:07` strictement posterieur au plancher :
#: c'est l'heure GARANTIE a laquelle un sweep nominal peut franchir, pas la
#: seule (le `push` heartbeat sert en pratique 89 fois / 100 -- #15770,
#: mediane 11 min), mais une heure a laquelle la lane qui revient au cron est
#: sure de trouver la jambe relevee. Si le cron bouge, la constante doit
#: bouger -- un commentaire en ce sens garde le lien casse si on l'oublie.
SWEEP_MINUTE = 7

#: Forme du message « plancher non ecoule », pour les consommateurs qui ne
#: peuvent pas reevaluer le plancher eux-memes. Le picker en est un : il ne
#: voit que le TEXTE du gate (ni date de committer ni labels sous la main),
#: et il a besoin de distinguer « ce rouge est un minuteur » de « ce rouge
#: est un defaut ». La forme vit ici, avec l'emetteur, parce qu'une copie
#: chez le lecteur deriverait en silence -- le lecteur cesserait de matcher
#: et le rouge DWELL redeviendrait un grain dit reparable sans qu'aucun test
#: ne rougisse.
_DWELL_PENDING_RE = re.compile(
    r"tete du (\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z)[^\n]*?"
    r"plancher (\d+) min[^\n]*?"
    r"reste (\d+) min[^\n]*?"
    r"ecoule a (\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z)"
)

#: Liste des workflows dont un rouge sur `main` peut legitimer la derogation
#: `merge-dwell-waived`. Chaque entree est le couple (yml_path, display_name) :
#: le `yml_path` est l'identifiant du fichier sous `.github/workflows/` (utilise
#: dans l'API `actions/workflows/{file}/runs`) ; le `display_name` est le nom
#: GitHub visible dans la liste des workflow-runs (celui qu'on retrouve dans la
#: reponse `workflow_runs[].name`). La liste reste explicite et documentee
#: pour qu'une derive silencieuse d'un nom GitHub ne fausse pas le verdict.
#:
#: Pourquoi cette liste : un workflow path-filtre `scripts/**` peut etre
#: rouge sur main sans rougir la PR candidate -- sauf a toucher les memes
#: paths, la PR ne declenche pas le workflow et ne voit donc jamais ce
#: rouge. C'est precisement le cas que la derogation vise : main est
#: reellement rouge, mais la PR n'a aucun moyen de le voir. A ce jour
#: (2026-10-04) le seul workflow repondant a ce critere est `Scripts &
#: Notebook-Tools Tests` (scripts-tests.yml : declencheurs push main ET
#: pull_request, tous deux filtres par la MEME liste de chemins -- les deux
#: incluent `tests/**`, `pytest.ini`, `.github/workflows/**` et une poignee
#: de sujets hors `scripts/` (registre d'attributions, `conway_lean/**`,
#: `prosody_lab/syllable-pitch.py`, `07-Orchestration-d-Agents/**`, ...). Une PR qui
#: ne touche AUCUN de ces chemins ne le declenche sur aucun des deux. #19069
#: corrige ici deux mentions erronees successives : « pas de trigger
#: pull_request » (version initiale) puis « une PR hors `scripts/**` », qui
#: ignorait `tests/**` et `.github/workflows/**` (releve Hermes).
MAIN_RED_WORKFLOWS = (
    # (yml_path, display_name)
    ("scripts-tests.yml", "Scripts & Notebook-Tools Tests"),
)

#: #19180 : conclusions qui portent un verdict ROUGE sur main. `timed_out`
#: (le workflow a epuise son temps) et `startup_failure` (il n'a pas pu
#: demarrer) sont des rouges reels : main n'a pas rendu de vert. Seules les
#: conclusions SANS verdict -- `cancelled`, `skipped`, et toute autre valeur
#: hors des deux tuples -- se sautent (#19069).
MAIN_RED_CONCLUSIONS = ("failure", "timed_out", "startup_failure")
MAIN_VERDICT_CONCLUSIONS = ("success",) + MAIN_RED_CONCLUSIONS

#: Les mesures que l'organe prend sur une racine shallow, dans l'ordre. Une
#: MESURE n'est jamais une decision : le module decide ce qu'il faut
#: mesurer apres coup, l'organe prend la mesure.
PRUNE_MESURES = (
    "refs",
    "reachable",
    "parents",
    "parent_present",
    "ancestry_readable",
)

#: Budget du parcours d'ascendance, en greffes traversees. Un `.git/shallow`
#: reel en porte quelques-unes (6 sur ai-01, 14 au pire mesure) : au-dela de
#: ce budget on ne conclut pas, et l'appelant GARDE la frontiere (fail-safe).
ANCESTRY_GRAFT_HOPS_MAX = 64


def _next_sweep_after(floor: datetime) -> datetime:
    """Le premier instant `SWEEP_MINUTE:00:00Z` strictement posterieur a `floor`.

    `floor` est la date-heure a laquelle le plancher est FRAICHEMENT ecoule.
    Le sweep `:07` qui suit peut et anterieur -- dans ce cas on prend le suivant.
    But : informer la lane de l'heure GARANTIE du balayage nominal, pas de
    l'heure du plancher brut (qui tait que le sweep est anterieur).
    """
    candidate = floor.replace(minute=SWEEP_MINUTE, second=0, microsecond=0)
    if candidate <= floor:
        candidate = candidate + timedelta(hours=1)
    return candidate


def evaluate(
    committed_at: datetime,
    now: datetime,
    dwell_min: float,
    waived: bool = False,
    waiver_motif: str = "",
) -> tuple[bool, float, str]:
    """Decide si le plancher est ecoule. Fonction PURE (testable sans reseau).

    Renvoie `(ok, minutes_restantes, message)`.

    Une horloge qui recule -- tete datee dans le futur, par decalage de machine
    ou date de committer forgee -- rend l'age negatif : le plancher n'est alors
    PAS ecoule, et le message le dit. Traiter le futur comme « tres vieux »
    serait la seule facon de transformer ce garde en passe-plat.

    `waiver_motif` (#18686) : quand la derogation est VERIFIEE, le motif releve
    (le check de `main` en echec) est rendu dans le message pour rester lisible
    dans le log du gate -- une derogation sans motif publie serait une ligne de
    label que rien ne justifie au moment de la relire.
    """
    if dwell_min <= 0:
        return True, 0.0, "dwell desactive (--dwell-min <= 0)"
    if waived:
        suffix = " -- {}".format(waiver_motif) if waiver_motif else ""
        return True, 0.0, (
            "dwell leve par le label `{}`{} "
            "(plancher {:.0f} min non applique)".format(
                WAIVER_LABEL, suffix, dwell_min
            )
        )

    age_min = (now - committed_at).total_seconds() / 60.0
    remaining = dwell_min - age_min
    stamp = committed_at.strftime("%Y-%m-%dT%H:%M:%SZ")
    if remaining <= 0:
        return True, 0.0, (
            "dwell ecoule: tete du {}, {:.0f} min "
            "(plancher {:.0f} min)".format(stamp, age_min, dwell_min)
        )
    # #15693 : l'heure de LEVEE absolue, pas seulement les minutes restantes.
    # « 101 min » oblige la lane a refaire le calcul et l'incite a agir ; un
    # re-push reactionnaire remet le plancher a zero depuis la nouvelle tete
    # (le defaut multiplie le temps d'attente au lieu de le mesurer).
    # #16092 : l'heure du plancher brut (tete + dwell_min) **tait** que le
    # sweep `:07` est anterieur d'une fraction d'heure sur la majorite des PRs.
    # On arrondit au premier `:07` STRICTEMENT postérieur -- c'est l'heure
    # GARANTIE du balayage nominal, pas l'heure du plancher.
    lift = _next_sweep_after(committed_at + timedelta(minutes=dwell_min)).strftime(
        "%Y-%m-%dT%H:%M:%SZ"
    )
    return False, remaining, (
        "tete du {}, {:.0f} min -- plancher {:.0f} min, reste {:.0f} min ; "
        "ecoule a {}. "
        "Rien a corriger dans le code : cette jambe est un minuteur. "
        "NE PAS ATTENDRE -- enchainer un autre grain ; c'est la candidate "
        "qui attend, pas la lane. Passe cette heure, la jambe se re-agrege "
        "au balayage suivant (pr-gate-stale-sweep.yml ; cadence MESUREE "
        "2 h 33 - 5 h 18 entre tirs, pas horaire malgre son cron "
        "'7 * * * *' -- #15197), ou tout de suite en la rejouant soi-meme "
        "(`gh run rerun <run_id> --job <job_id>`). "
        "Urgence (main rouge) : poser le label `{}` sur "
        "la PR.".format(stamp, age_min, dwell_min, remaining, lift, WAIVER_LABEL)
    )


def parse_pending_message(message: str) -> "dict | None":
    """Champs du plancher NON ecoule dans un message de `evaluate`, ou None.

    Inverse de la branche « plancher en cours » de `evaluate` : c'est ce que lit
    un consommateur qui n'a pas de quoi recalculer le plancher lui-meme (#15910).

    ``None`` couvre les DEUX autres verdicts du gate -- plancher ecoule et
    derogation par label -- et tout texte etranger. Les distinguer importe : un
    plancher ecoule est un rouge qui va tomber seul au prochain balayage, une
    derogation dit que le plancher ne mord pas du tout, et aucun des deux n'est
    « un plancher de 0 minute ».
    """
    match = _DWELL_PENDING_RE.search(message or "")
    if not match:
        return None
    return {"head_at": match.group(1), "dwell_min": int(match.group(2)),
            "remaining_min": int(match.group(3)), "lift_at": match.group(4)}


def main_red_motif(branch: str, workflow_runs: list) -> "str | None":
    """#18686 + #18790 + #18796 : motif de rouge observable sur la branche
    par defaut, ou None si vert.

    `workflow_runs` : la liste des mesures de l'organe, sous la forme
    `(display_name, entries)` -- les runs de chaque workflow de
    `MAIN_RED_WORKFLOWS`, dans l'ordre de cette liste. Un workflow dont les
    runs n'ont pas pu etre lus n'y figure pas : l'organe a tranche avant
    d'arriver ici.

    Pour chaque workflow, on saute cote client les runs sans verdict
    (`cancelled`, `skipped` : `status=completed` les inclut, et en passe de
    merge en rafale la concurrence du workflow annule les runs intermediaires
    -- le dernier run rendu masquait alors le rouge reel, #19069). Le premier
    run a verdict rendu -- `success`, ou un rouge de `MAIN_RED_CONCLUSIONS`
    (#19180 : `timed_out` et `startup_failure` en sont) -- est le verdict le
    plus frais de ce workflow sur main, **independamment de son anciennete**
    (limite de la fenetre globale du commit de tete : un merge non lie aux
    paths du workflow peut evict le run hors de la fenetre de 100 -- CR
    ai-01 2026-10-02 18:55Z sur #18796).

    Pli latest-wins par `created_at` parmi les workflows consideres : un seul
    verdict de rouge suffit, le plus frais gagne. La liste explicite reste
    documentee plus haut ; un nom GitHub derive rend `latest` vide, jamais un
    faux positif.

    Renvoie le motif releve (nom GitHub du workflow en echec + id du run)
    pour que le message de derogation reste justifiable a la relecture.

    Une couleur ILLISIBLE ne vaut PAS rouge : None, la derogation ne
    franchise jamais sur une absence de preuve -- fail-closed, comme
    l'exemption de rafraichissement de base.
    """
    latest = None
    for display_name, entries in workflow_runs:
        run = next(
            (
                r
                for r in entries
                if isinstance(r, dict)
                and r.get("conclusion") in MAIN_VERDICT_CONCLUSIONS
            ),
            None,
        )
        if run is None:
            continue
        # Garde-fou : le display_name GitHub doit matcher le display_name
        # canonique de l'entree. Un changement de nom cote GitHub ne fait
        # PAS evoluer silencieusement le verdict : on ignore le run.
        if run.get("name") != display_name:
            continue
        if run.get("conclusion") not in MAIN_RED_CONCLUSIONS:
            continue
        created = run.get("created_at") or ""
        if latest is None or created > (latest.get("created_at") or ""):
            latest = run
    if latest is None:
        return None
    conclusion = latest.get("conclusion")
    # Le motif nomme la conclusion quand ce n'est pas un `failure` ordinaire,
    # pour que la derogation reste justifiable a la relecture (#19180).
    qualifier = "" if conclusion == "failure" else " ({})".format(conclusion)
    return "main rouge: workflow `{}` en echec{} sur {} (run {})".format(
        latest.get("name") or "?",
        qualifier,
        branch,
        (latest.get("html_url") or "").rsplit("/", 1)[-1] or "?",
    )


def red_organs(branch: str, main_latest: dict, earlier_reds: dict) -> dict:
    """Les organes ROUGS que la PR pourrait repare : `{nom: (run, origine)}`.

    Deux sources de rouge, toutes deux reelles et fail-closed :

    1. les organes ROUGES a la tete de la branche par defaut, pli
       latest-wins -- mesure reelle pour les organes `push` (Pages, Quarto,
       CodeQL...) ;
    2. les organes rouges a des commits ANTERIEURS de cette PR
       (`earlier_reds`) -- mesure reelle pour les organes qui ne tournent
       que sur `pull_request` : jamais presents sur main, leur rouge ne se
       lit que sur les PRs.

    La tete de la branche par defaut l'emporte : un organe rouge a la fois
    sur la tete et sur un commit anterieur est Attributes a la tete.
    """
    reds: "dict[str, tuple[dict, str]]" = {}
    for name, run in main_latest.items():
        if run.get("conclusion") in MAIN_RED_CONCLUSIONS:
            reds[name] = (run, "tete de {}".format(branch))
    for name, run in earlier_reds.items():
        if name not in reds:
            reds[name] = (run, "commit anterieur de la PR")
    return reds


def repair_motif(reds: dict, head_latest: dict) -> "str | None":
    """#22085 : motif de derogation quand la PR REPARE un rouge.

    La derogation s'ouvre sur le premier organe que la PR rend `success` a
    sa tete, A CONDITION que ce vert soit POSTERIEUR au rouge (review,
    point 2 : un vert anterieur au rouge ne prouve aucune reparation --
    une PR sans rapport garde son plancher). Le label seul ne suffit donc
    jamais, et la preuve porte sur l'organe precis -- pas sur une couleur
    globale.

    Limite assumee : l'API ne dit pas quels organes sont BLOQUANTS. Un
    organe advisory rouge peut donc ouvrir la voie -- mais seulement pour
    une PR qui le fait passer au vert, ce qui reste une reparation reelle.
    """
    for name in sorted(reds):
        head_run = head_latest.get(name)
        if not (isinstance(head_run, dict)
                and head_run.get("conclusion") == "success"):
            continue
        red_run, where = reds[name]
        if (head_run.get("started_at") or "") <= (red_run.get("started_at") or ""):
            # Vert ANTERIEUR au rouge : la PR a verdi avant que le rouge
            # n'arrive -- ce n'est pas elle qui l'a repare.
            continue
        return (
            "organe `{}` en echec ({}, check-run {}) -- repare a la tete "
            "de la PR (check-run {} poste apres le rouge)".format(
                name,
                where,
                red_run.get("id") or "?",
                head_run.get("id") or "?",
            )
        )
    return None


def prune_next_measure(facts: dict) -> str:
    """La prochaine MESURE a prendre sur la racine, ou "" si tout est mesure.

    Les mesures sont prises dans l'ordre de `PRUNE_MESURES` : on ne mesure
    les parents d'une racine que si aucune ref ne la contient, on ne mesure
    l'ascendance que si le parent est present. Chaque mesure evite la
    suivante quand elle rend la racine VIVANTE -- une racine morte se prouve
    par l'absence de toute attache, pas par une lecture de plus.
    """
    for nom in PRUNE_MESURES:
        if nom not in facts:
            return nom
    return ""


def prune_verdict(facts: dict) -> "bool | None":
    """Verdict sur les faits MESURES d'une racine shallow.

    `True` : la racine est MORTE (elle peut etre retiree). `False` : elle est
    GARDEE. `None` : il manque une mesure pour conclure -- l'organe la prend
    et repasse ici.

    Les faits :
    * `refs` : une ref contient-elle la racine ? (`None` = lecture impossible) ;
    * `reachable` : HEAD, HEAD de worktree ou reflog l'atteignent-ils ?
    * `parents` : les parents BRUTS de la racine (`None` = illisible) ;
    * `parent_present` : le premier parent est-il present ? (`None` = illisible) ;
    * `ancestry_readable` : l'ascendance complete est-elle lisible ?

    Une lecture impossible ne vaut jamais un retrait : le doute GARDE la
    racine (fail-closed). Une racine dont le parent est absent ne masque
    rien -- elle est morte. Une racine dont le parent est PRESENT mais dont
    l'ascendance n'est pas lisible masque encore un historique tronque : elle
    est GARDEE.
    """
    if "refs" not in facts:
        return None
    refs = facts["refs"]
    if refs is None:
        return False  # lecture impossible : on garde la racine
    if refs:
        return False  # une ref contient cette racine : elle vit
    if "reachable" not in facts:
        return None
    if facts["reachable"]:
        return False  # HEAD, HEAD de worktree ou reflog l'atteint : elle vit
    if "parents" not in facts:
        return None
    if not facts["parents"]:
        return False  # racine d'histoire (ou objet illisible) : rien a retirer
    if "parent_present" not in facts:
        return None
    present = facts["parent_present"]
    if present is None:
        return False  # lecture impossible : on garde la racine
    if present:
        if "ancestry_readable" not in facts:
            return None
        if not facts["ancestry_readable"]:
            # Un parent est present, mais son ascendance ne l'est pas : la
            # frontiere masque encore un historique tronque, on la GARDE.
            return False
    return True  # morte : le graft ne masque rien


def ancestry_state(sha: str) -> dict:
    """Etat initial du parcours d'ascendance de `sha`.

    L'etat porte la pile des commits a etendre (`pending`), ceux deja etendus
    (`seen`), le budget deja depense (`hops`), le commit dont les racines
    sont en cours de mesure (`current`) et les racines dont les parents
    restent a mesurer (`roots`).
    """
    return {"pending": [sha], "seen": [], "hops": 0, "current": None, "roots": []}


def _etat(pending, seen, hops, current, roots) -> dict:
    """Un etat de parcours, avec ses champs normalises."""
    return {
        "pending": list(pending),
        "seen": sorted(seen),
        "hops": hops,
        "current": current,
        "roots": list(roots),
    }


def ancestry_step(state: dict) -> tuple:
    """REND `(verdict, mesure, etat suivant)`.

    `verdict` : `None` quand le parcours doit continuer, `True` quand
    l'ascendance est entierement lisible, `False` quand elle ne l'est pas.
    `mesure` : `("roots", commit)` -- mesurer les racines du commit -- ou
    `("parents", root)` -- mesurer les parents bruts d'une racine.

    Le parcours ne conclut que lorsque la pile est vide : une seule branche
    qui atteint une vraie racine ne suffit pas, car une frontiere de FUSION
    peut en avoir une complete et l'autre tronquee.
    """
    pending = list(state["pending"])
    seen = set(state["seen"])
    hops = state["hops"]
    roots = list(state["roots"])
    current = state["current"]
    if roots:
        # Les racines du commit courant sont connues : on mesure leurs
        # parents bruts, l'un apres l'autre.
        root = roots.pop(0)
        return None, ("parents", root), _etat(
            pending, seen, hops, current, roots
        )
    if current is not None:
        # Les racines du commit courant n'ont pas encore ete mesurees : on
        # redemande la meme mesure (le contrat : mesurer, puis rapporter).
        return None, ("roots", current), state
    while pending:
        current = pending.pop()
        if current in seen:
            continue  # deja detendu : ne depense pas le budget deux fois
        seen.add(current)
        if hops >= ANCESTRY_GRAFT_HOPS_MAX:
            return False, None, _etat(pending, seen, hops, current, roots)
        hops += 1
        return None, ("roots", current), _etat(pending, seen, hops, current, roots)
    return True, None, _etat(pending, seen, hops, None, roots)


def ancestry_roots(state: dict, ok: bool, roots: list) -> tuple:
    """Les RACINES du commit courant sont mesurees.

    `ok` False = lecture refusee ; `roots` vide = le commit n'a pas de
    racine. Dans les deux cas l'ascendance n'est pas lisible : le parcours
    s'arrete sur un `False` (le doute ne retire jamais rien).

    Une racine SANS parent brut est une vraie racine d'histoire : rien a
    detendre. Une racine qui porte encore un parent brut est une frontiere
    de graft, et son ascendance masquee doit etre parcourue comme les
    autres -- c'est ce que le parcours fait ensuite.
    """
    if not ok or not roots:
        return False, state
    return None, _etat(
        state["pending"], state["seen"], state["hops"], None, roots
    )


def ancestry_parents(state: dict, parents) -> tuple:
    """Les PARENTS bruts d'une racine sont mesures (`None` = illisible).

    Les parents s'ajoutent a la pile : c'est l'ascendance masquee par le
    graft qu'il reste a parcourir.
    """
    if parents is None:
        return False, state
    pending = list(state["pending"]) + list(parents)
    return None, _etat(
        pending, state["seen"], state["hops"], state["current"], state["roots"]
    )
