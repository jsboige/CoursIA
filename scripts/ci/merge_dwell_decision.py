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
* le MOTIF d'un rouge au grain du CHECK-RUN (`main_red_checkrun_motif`) et le
  nom DECLARE du job que ce motif nomme (`main_red_declared_check`) ;
* les ORGANES ROUGES qu'une PR repare (`red_organs`, `repair_motif`) ;
* la LIVRAISON GENEREE du catalogue, que le plancher ne retient pas
  (`is_delivery_branch`, `generated_delivery_motif`, #34401) ;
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
from fnmatch import fnmatchcase

from matrix_legs import leg_matches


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

#: Nom DECLARE du job qui porte le verdict du workflow de `MAIN_RED_WORKFLOWS`
#: (#32470). Un job en matrice rend ses check-runs sous un nom suffixe
#: (`Scripts Tests (CPU) (1)`, `(2)`, `(3)`) : la reconnaissance passe par
#: `matrix_legs.leg_matches`, jamais par un `startswith` recopie.
MAIN_RED_CHECK_NAMES = {
    "scripts-tests.yml": "Scripts Tests (CPU)",
}

#: Les noms DECLARES que la lecture au grain du check-run doit reconnaitre,
#: deduits de `MAIN_RED_WORKFLOWS` : un workflow ajoute n'est lu au grain du
#: check-run que si son nom de job est declare ici.
MAIN_RED_DECLARED_CHECKS = tuple(
    MAIN_RED_CHECK_NAMES[yml]
    for yml, _display in MAIN_RED_WORKFLOWS
    if yml in MAIN_RED_CHECK_NAMES
)

#: Borne de la remontee dans l'historique de la branche par defaut (#32470).
#: Plus courte que celle de la sentinelle (`merge_ready.MAIN_RED_HISTORY_LIMIT`,
#: 60) : l'organe du plancher lit les check-runs de TOUS les commits de la
#: fenetre, a chaque passage du PR gate, la sentinelle s'arrete au premier juge.
#: Au-dela, couleur illisible : pas de derogation, le plancher de 120 min reste.
MAIN_RED_HISTORY_LIMIT = 20

#: Branche longue de la livraison du catalogue (`catalog-cron.yml`,
#: `catalog-delivery-reroot.yml`). Sa tete est reecrite par l'automate chaque
#: jour et a chaque fusion qui touche `_quarto.yml` ou `docs/curriculum/` : un
#: delai compte depuis la tete n'y finit jamais (#34401 -- trois remises a zero
#: le 2026-12-24, un `main` en retard de quinze jours sur son catalogue).
DELIVERY_BRANCH = "chore/catalog-refresh-pending"

#: Ce que l'automate ecrit EN ENTIER. Meme perimetre que
#: `catalog_delivery_reroot.GENERATED_PATTERNS` ; un test compare les deux.
DELIVERY_GENERATED = (
    "COURSE_CATALOG.generated.json",
    "COURSE_CATALOG.generated.md",
    "CURRICULUM.generated.ttl",
    "_quarto.yml",
    "docs/archive/reference/HEALTH_DASHBOARD.md",
    "translations/translation_golden_set.json",
    "docs/curriculum/*",
)

#: Dans un README, l'automate n'ecrit que les champs du bloc `CATALOG-STATUS`
#: (`expand_catalog_markers.format_catalog_status_block`).
_STATUS_FIELD_RE = re.compile(
    r"^[+-](?:series|total|pedagogical_count|breakdown|maturity): "
)

#: Une page pleine de l'API ne prouve pas que la liste est complete.
DELIVERY_MAX_FILES = 100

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


def is_delivery_branch(repo: str, pr: dict) -> bool:
    """La PR part-elle de la branche de livraison, dans CE depot ?

    Une branche du meme nom dans un fork n'est pas la livraison.
    """
    head = pr.get("head") or {}
    return (
        head.get("ref") == DELIVERY_BRANCH
        and (head.get("repo") or {}).get("full_name") == repo
    )


def _only_status_fields(patch: "str | None") -> bool:
    """Un README dont le diff ne touche que les champs du bloc de statut."""
    changed = [
        line for line in (patch or "").splitlines() if line[:1] in ("+", "-")
    ]
    return bool(changed) and all(_STATUS_FIELD_RE.match(x) for x in changed)


def generated_delivery_motif(files: object) -> "str | None":
    """Motif d'exemption si TOUS les fichiers sont ecrits par l'automate (#34401).

    Le plancher laisse a la CI et a un relecteur le temps d'observer du contenu
    d'auteur. La livraison du catalogue n'en porte pas ; ses controles restent
    exiges, seul le minuteur tombe. Un fichier que l'automate n'ecrit pas, un
    README modifie hors de son bloc, une liste vide, pleine ou illisible :
    `None`, et le plancher s'applique.
    """
    if not isinstance(files, list) or not 0 < len(files) < DELIVERY_MAX_FILES:
        return None
    for entry in files:
        if not isinstance(entry, dict):
            return None
        name, status = entry.get("filename") or "", entry.get("status")
        generated = any(fnmatchcase(name, p) for p in DELIVERY_GENERATED)
        if generated and status in ("added", "modified", "removed"):
            continue
        if (status == "modified" and name.endswith("README.md")
                and _only_status_fields(entry.get("patch"))):
            continue
        return None
    return "{} fichiers, tous ecrits par l'automate".format(len(files))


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


def main_red_checkrun_motif(branch: str, commits: list) -> "str | None":
    """#32470 : rouge de main au GRAIN DU CHECK-RUN -- le grain de la
    sentinelle `main-red` (`merge_ready._scripts_tests_check`).

    Ce que le grain des runs ne voit pas
    -----------------------------------
    Un run n'est lisible que s'il est `completed`. Mesure du 2026-12-16
    (#32470) : a 10:16Z la sentinelle pose la retenue globale
    `0 main-red-sentinel sha=b0584ae3fcc` -- elle lit le check-run `Scripts
    Tests (CPU) (3)` en `failure`, un job TERMINE dans un run encore
    `queued` (saturation des runners). A 10:23Z, le rejeu de la porte DWELL
    repond « label present mais condition non remplie (main vert, rouge non
    repare par cette PR, ou couleur illisible) : plancher applique » : le
    grain des runs ne voyait que des runs `cancelled` (concurrence du
    workflow en passe de merge), donc aucune couleur, et la PR qui reparait
    `main` attendait son plancher de 120 min pendant que la sentinelle
    retenait le pool entier. Les deux organes se bloquaient mutuellement.

    Ce qui est juge, et comment (les memes bornes que la sentinelle)
    -----------------------------------------------------------------
    1. On remonte l'historique de la branche par defaut jusqu'au dernier
       commit qui porte un VERDICT TERMINE de `Scripts Tests (CPU)`, et on
       juge celui-la. Un commit dont la jambe est EN COURS n'est pas un
       refus : on remonte (#24828, decision ai-01 du 2026-12-06).
    2. Seul `failure` est un ROUGE. `cancelled`, `skipped`, `timed_out` et
       les conclusions sans verdict de code sont de l'INFRA (runner perdu,
       annulation en rafale) : le verdict remonte au commit precedent,
       comme dans la sentinelle.
    3. Une jambe VERTE sur le commit juge ferme la lecture : le verdict le
       plus frais l'emporte, `main` est vert au grain du check-run.
    4. Seule une jambe **TERMINEE** (`status == completed`) peut etre rouge :
       une lecture qui porterait `conclusion: failure` sur une jambe en
       cours n'est pas un verdict, c'est un etat transitoire -- le code se
       conformait a sa docstring (« le dernier commit qui porte un verdict
       TERMINE ») avant correction (reserve Hermes du 16/12, P3).
    5. Un commit dont la lecture est **IMPOSSIBLE** arrete la remontee : on
       ne remonte pas vers un commit plus ancien, sinon un vieux rouge
       ouvrirait la derogation sur une lecture perdue (reserve du
       coordinateur du 2026-12-17 07:32Z).

    Limite assumee : la porte du DWELL reste MOINS stricte que la
    sentinelle. Celle-ci ecarte une `failure` d'infrastructure (checkout
    rate, runner perdu en cours d'etape, mort de session pytest-xdist) en
    lisant les etapes et le log du job ; le DWELL ne lit que le verdict.
    L'exposition est la MEME qu'au grain des runs (un run dont le job a
    rate le checkout se conclut `failure` lui aussi) : la derogation leve
    un PLANCHER de 120 min sur une PR PORTEUR du label, elle ne retient
    pas le pool.

    Une couleur ILLISIBLE ne vaut PAS rouge : None. Fail-closed, comme le
    grain des runs : la derogation ne franchit jamais sur une absence de
    preuve.

    :param branch: la branche par defaut (celle dont la couleur est jugee).
    :param commits: les MESURES de l'organe -- la liste ordonnee des
        commits de la branche, du plus recent au plus ancien. Chaque
        element est le couple ``(sha, runs)`` ou ``runs`` est le dict des
        check-runs de ce commit (nom -> check-run), ou ``None`` quand la
        lecture de ce commit a ete IMPOSSIBLE.
    :returns: le motif du rouge (``main rouge: check `...` en echec sur ...``)
        ou None si `main` est verte au grain du check-run.
    """
    for sha, runs in commits:
        if runs is None:
            # Lecture IMPOSSIBLE de ce commit : sa couleur est ILLISIBLE.
            # Fail-closed : on NE remonte PAS vers un commit plus ancien --
            # un vieux rouge n'ouvre pas la derogation sur une lecture
            # perdue (reserve du coordinateur du 2026-12-17 07:32Z : « une
            # lecture API impossible sur le commit recent ne laisse pas un
            # vieux rouge ouvrir la derogation »).
            return None
        legs = [
            (name, run) for name, run in runs.items()
            if any(leg_matches(name, declared)
                   for declared in MAIN_RED_DECLARED_CHECKS)
        ]
        if not legs:
            # Ce commit ne porte pas le check (poussee hors paths) : pas de
            # signal, on remonte.
            continue
        red = [
            (name, run) for name, run in legs
            if str(run.get("status") or "").lower() == "completed"
            and str(run.get("conclusion") or "").lower() == "failure"
        ]
        if red:
            name = max(
                red, key=lambda item: str(item[1].get("started_at") or "")
            )[0]
            return (
                "main rouge: check `{}` en echec sur {} (commit {})".format(
                    name, branch, sha[:9]
                )
            )
        if any(str(run.get("status") or "").lower() != "completed"
               for _name, run in legs):
            # Une jambe EN COURS : le commit n'est pas juge, on remonte
            # (decision ai-01 du 2026-12-06, #24828).
            continue
        if any(str(run.get("conclusion") or "").lower() == "success"
               for _name, run in legs):
            # Verdict VERT sur le commit juge : le plus frais l'emporte.
            return None
        # Toutes les jambes sont terminees sans verdict de code
        # (`cancelled`, `skipped`) : c'est de l'INFRA, on remonte.
    return None


#: Le motif du grain du CHECK-RUN nomme le check qui a echec, entre accents
#: graves : « main rouge: check `Scripts Tests (CPU) (3)` en echec sur main
#: (commit …) ». Ce RECOGNAISSEUR permet a un consommateur (le picker) de
#: propager le rouge AU CHECK NOMME, sans recopier le format du motif :
#: l'organe en reste l'unique auteur du vocabulaire.
MAIN_RED_CHECKRUN_MOTIF_RE = re.compile(r"check\s+`([^`]+)`")


def main_red_declared_check(motif: "str | None") -> "str | None":
    """Le nom DECLARE du job que le motif du grain du check-run nomme.

    Pourquoi (reserve du coordinateur du 2026-12-17 07:32Z) : le motif du
    grain du check-run nomme le **check** (`Scripts Tests (CPU) (3)`), pas
    le `display_name` du workflow. Un consommateur qui filtrait le motif sur
    le `display_name` ne propageait donc **rien**, et la jambe rouge
    partait en `infra_rerun` -- c'est-a-dire « vert corrobore » sur un
    `main` qui etait rouge. Cette fonction rend le nom DECLARE du job, que
    l'appelant rapproche des jambes qu'il observe.

    :param motif: le motif rendu par `main_red_checkrun_motif`, ou None.
    :returns: le nom DECLARE du job (`Scripts Tests (CPU)`) quand le motif
        nomme une jambe de ce job ; None sinon (motif d'un autre grain,
        motif illisible, job non declare).
    """
    if not motif:
        return None
    match = MAIN_RED_CHECKRUN_MOTIF_RE.search(motif)
    if not match:
        return None
    name = match.group(1)
    for declared in MAIN_RED_DECLARED_CHECKS:
        if leg_matches(name, declared):
            return declared
    return None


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
