#!/usr/bin/env python3
"""Lecture et classification PURES des verdicts du `PR gate`.

Ce module est la **moitie pure** de `scripts/ci/classify_pr_gate_red.py` :
il ne parle ni au reseau, ni au disque, ni a l'horloge, ni au journal. Il
lit un **texte** (le verdict du gate, un journal pytest) et rend des
**donnees** (les checks que le gate nomme, la ligne de classement, le compte
par verdict). L'organe reste le seul qui parle a GitHub et qui rejoue.

Pourquoi la scission (mesure du 2026-12-16) : l'organe mesurait **960
lignes**, au-dela du plafond des scripts neufs (800 lignes,
`scripts/tests/test_script_size_ratchet.py`). La scission suit la direction
du depot -- la COUCHE de lecture sort en module pur (cf. #31841, #31842) --
et elle laisse les deux moities sous le plafond, sans epinglage : le module
(~390 lignes) et l'organe (~640 lignes).

Le module n'importe JAMAIS l'organe : la dependance va dans un seul sens.
"""
from __future__ import annotations

import re

RED = {"failure", "timed_out"}
GREEN = {"success", "neutral", "skipped"}

#: Identifiant de test dans un journal pytest : ``FAILED chemin/fichier.py::nom``.
FAILED_ID = re.compile(r"\b(?:FAILED|ERROR)\s+([^\s:]+\.py::[^\s]+)")
#: Run et job encodes dans l'URL d'un check-run : ``/actions/runs/<run>/job/<job>``.
RUN_JOB_URL = re.compile(r"/actions/runs/(\d+)(?:/job/(\d+))?")

#: Verdict d'un rouge qui n'est **pas** un echec de contenu.
#:
#: Mesure du 2026-12-16 sur le rouge reel de #32389 : le `PR gate` y a echoue
#: sur « checks that hit their declared timeout-minutes: Scripts Tests (CPU) (2)
#: (cancelled, 47m29s, declared timeout-minutes: 44) ». Aucun test en echec
#: n'y est nomme : la jambe est morte d'infra (mur de temps), pas de code. Un
#: organe limite aux identifiants pytest y reste **muet** -- c'est ce qui a ete
#: mesure avant correction (classification vide sur un rouge reel).
VERDICT_INFRA = "infra_pas_contenu"

#: Verdict d'un rouge qui n'est **pas** un defaut : le plancher de DWELL.
#:
#: Mesure du 2026-12-16 sur le rouge reel de #32390 (run 49700853648, job
#: 153110441702) : « DWELL -- tete du 2026-12-16T02:17:38Z, 42 min -- plancher
#: 120 min, reste 78 min ». C'est un **minuteur**, dit le gate lui-meme :
#: « rien a corriger dans le code ». Un organe qui ne lit que les clauses
#: `FAIL --` y reste muet.
VERDICT_DWELL = "dwell_minuteur"

#: Verdict d'un rouge porte par un **PAS** du workflow, pas par un test.
#:
#: Mesure du 2026-12-18 sur #32802 (tete `eeac7df639`) : les trois jambes
#: « Scripts Tests (CPU) » sont rouges au pas « Recensement des lectures hors
#: filtre (#31204) » -- un script qui sort en 1, pas un test pytest. L'organe
#: lisait le journal, ne trouvait ni identifiant de test ni clause de gate,
#: et rendait « aucun test ni check en echec releve sur les jambes rouges de
#: la PR » : le rouge **disparaitait du verdict**. Trois lanes ont alors
#: rediagnostique a la main le meme run le 18/12 (#32802, #32811, #32812).
#: Le pas se lit dans la charge utile du job (`steps[]`), sans lecture de
#: journal supplementaire.
VERDICT_ETAPE = "etape_de_jeu"

#: Conclusion d'un pas qui est un echec de contenu.
STEP_RED = {"failure", "timed_out", "startup_failure"}
#: Conclusion d'un pas qui n'est **pas** un echec de contenu : coupe.
#: `skipped` et `neutral` ne sont pas rouges -- ils ne sont pas rendus.
STEP_INFRA = {"cancelled"}

#: Le marqueur que le `PR gate` ecrit quand il s'annule **lui-meme**.
#:
#: Mesure du 2026-12-18 sur #32562 (run 50274126535, etape `Aggregate check
#: verdicts`) : « [pr-gate] STARVED -- constituents still pending, nothing
#: red ; cancelling own run <id> so the leg concludes CANCELLED, not
#: FAILURE ». La conclusion `cancelled` n'est **pas** dans le jeu `RED` de
#: l'organe : la jambe disparait de l'inventaire des rouges, et
#: `gh pr checks` rend pourtant `fail`. L'organe rendait alors « aucun test
#: ni check en echec releve » sur une PR dont la jambe de gate etait
#: annulee -- le meme silence que le rouge de pas (#32802).
STARVED_MARKER = "STARVED"

#: Le remede d'une jambe **ANNULEE** : ce n'est pas un defaut du code.
#:
#: Il ne faut surtout pas relancer le gate a la main : il relit le meme
#: check-run fige et ne rejoue rien (#15905). C'est l'enfant qui porte le
#: travail ; le gate se re-agregera quand l'enfant aura fini.
REMEDE_ANNULE = (
    "remede : rien a corriger dans le code -- la jambe est ANNULEE ; si son "
    "journal porte STARVED, le gate attend que ses constituants finissent et "
    "se re-agregera au balayage suivant (`pr-gate-stale-sweep.yml`) ; sinon "
    "relire le run (`gh run view <run_id> --log`) ; NE PAS relancer le gate a "
    "la main (il relit le meme check-run fige, #15905)"
)

#: Codes couleur ANSI : le journal du gate les porte autour de ses segments.
ANSI = re.compile(r"\x1b\[[0-9;]*m")

#: Sequences d'echappement **plus larges** que la couleur : les journaux CI
#: portent aussi des sequences CSI non-couleur et des sequences OSC (titre de
#: terminal). Elles peuvent se glisser entre « FAILED » et l'identifiant du
#: test, et le casser : on les retire toutes avant toute lecture.
ANSI_ANY = re.compile(r"\x1b(?:\[[0-9;?]*[ -/]*[@-~]|\][^\x07\x1b]*(?:\x07|\x1b\\)|[@-Z\\-_])")

#: Clauses du verdict du gate (forme emise par `scripts/ci/pr_gate_verdict.py`).
GATE_CLAUSE_FAILING = re.compile(r"failing checks:\s*(.+?)(?:;|$)", re.S)
GATE_CLAUSE_TIMEOUT = re.compile(
    r"checks that hit their declared timeout-minutes:\s*(.+?)\s*--\s*rerunning the gate",
    re.S,
)
GATE_CLAUSE_UNCONCLUDED = re.compile(
    r"checks that never concluded \(.*?\):\s*(.+?)(?:;|$)", re.S
)
#: Entree de check annotee par le gate : ``<nom> (<conclusion>, <duree>)`` --
#: la forme exacte est celle de `pr_gate_verdict.py` (``classify`` l'ecrit,
#: ``_UNCONCLUDED_ENTRY_RE`` la relit).
GATE_CHECK_ENTRY = re.compile(
    r"(?:^|;\s*|,\s*)(?P<name>[^,;]+?)\s*\("
    r"(?P<conclusion>cancelled|timed_out|stale|startup_failure|failure|action_required)"
    r"(?:,\s*(?P<duration>\d+m\d{2}s|\d+h\d{2}m))?"
    r"(?:,\s*declared timeout-minutes:\s*(?P<limit>\d+))?\)"
)
#: Clause de DWELL du gate : « DWELL -- tete du <horodatage>, <age> min --
#: plancher <plancher> min, reste <reste> min ».
#:
#: Depuis #35729, le gate pose l'ATTENTE en tete du detail
#: (`pr_gate_main.dwell_attente_detail`) : le message emis porte donc
#: « DWELL -- EN ATTENTE jusqu'a ... : tete du ... ». Le prefixe est
#: OPTIONNEL ici : un journal deja ecrit (l'ancien texte) doit rester
#: lisible, et un message qui presente l'attente ne doit pas devenir
#: illisible pour les outils qui expliquent un rouge.
GATE_CLAUSE_DWELL = re.compile(
    r"DWELL -- (?:EN ATTENTE.*? : )?tete du (?P<head>[^,]+), (?P<age>\d+) min -- "
    r"plancher (?P<floor>\d+) min, reste (?P<rest>\d+) min"
)


#: Le REMEDE par verdict : ce qu'il faut faire quand le gate est rouge.
#:
#: Le cas `herite_de_la_base` est le plus utile, et son remede n'est pas
#: evident : `scripts-tests.yml` checkout le commit de fusion calcule au
#: declenchement de l'evenement, donc un rerun seul rejoue le MEME commit et
#: resterait rouge (mesure du 2026-12-16, sur #32293 / #32367 / #32344 apres
#: le merge de #32372). Le remede est `gh pr update-branch` : la fusion de
#: base sans conflit ne rearme pas le DWELL et ne perime pas les approbations
#: (git-workflow §9).
REMEDES = {
    "herite_de_la_base": (
        "remede : `gh pr update-branch` -- le workflow checkout le commit de "
        "fusion calcule au declenchement de l'evenement ; un rerun seul rejoue "
        "le meme commit et resterait rouge (fusion de base sans conflit : le "
        "DWELL n'est pas rearme, git-workflow §9)"
    ),
    "candidat_introduit_par_la_pr": (
        "remede : corriger la cause dans la PR et rejouer -- le test echoue "
        "avec la PR et pas sans elle"
    ),
    "inconnu": (
        "remede : `--replay` (rejeu local sur la base) pour trancher ; "
        "`--strict` ne fait alors que changer le code de sortie"
    ),
    VERDICT_INFRA: (
        "remede : relancer la jambe ENFANT (`gh run rerun <run_id de l'enfant>`), "
        "jamais le gate -- le gate relit le meme check-run fige, il ne rejoue "
        "rien (#15905) ; le journal du gate nomme lui-meme ce remede"
    ),
    VERDICT_DWELL: (
        "remede : rien a corriger dans le code -- c'est un minuteur "
        "(plancher d'age de tete) ; la lane enchaîne un autre grain, la "
        "candidate attend ; le gate se re-agregera au balayage suivant "
        "(`pr-gate-stale-sweep.yml`), ou immediatement en relancant le job "
        "lui-meme (`gh run rerun <run_id> --job <job_id>`) ; urgence (main "
        "rouge) : poser le label `merge-dwell-waived` sur la PR"
    ),
    VERDICT_ETAPE: (
        "remede : lire le journal du pas (`gh run view --job <job_id> --log`) ; "
        "si la base est verte, mettre a jour la base (`gh pr update-branch`) "
        "avant de chercher un defaut dans le diff -- un pas de garde-fou peut "
        "etre vert sur une base a jour"
    ),
}

#: Le remede d'une jambe rouge dont le **journal** est illisible. Ce n'est pas
#: le remede du verdict `inconnu` (« rejouer sur la base ») : ici, la base
#: n'est pas en cause, c'est la lecture qui a echoue.
#:
#: Mesure du 2026-12-16 : la branche PR de l'organe avalait l'echec de lecture
#: (`log = ""`) et rendait « aucun test ni check en echec releve » -- un
#: **silence** presente comme une absence de rouge. La branche base, elle,
#: rendait « base ABSENT » : les deux branches ne disaient pas la meme chose
#: sur la meme situation. Un rouge dont on n'a pas pu lire le journal est
#: `inconnu`, jamais « rien ».
REMEDE_JOURNAL_ILLEGIBLE = (
    "remede : le journal de la jambe rouge n'a pas pu etre lu -- le classer "
    "n'est pas possible ; relire le journal a la main (`gh run view --job "
    "<job_id> --log`) ou rejouer la jambe ; NE PAS conclure « rien a corriger » "
    "sur une lecture qui a echoue"
)

#: Le remede d'une base **incomplete** : la base a rendu un verdict, mais une
#: lecture candidate a echoue. Le verdict ne couvre pas la lecture perdue, et
#: le silence de la base ne vaut pas absence d'echec.
REMEDE_BASE_INCOMPLETE = (
    "remede : une lecture de la base a echoue -- le silence de la base ne "
    "prouve pas que le test n'y echouait pas ; relire le run rouge le plus "
    "recent de la branche de base (`gh run view <run_id> --log`) et rejouer "
    "(`--replay`) pour trancher"
)

#: Le remede d'un inventaire de jambes **tronque** : ce n'est pas un defaut du
#: code, c'est une lecture incomplete.
REMEDE_TRONCATURE = (
    "remede : l'inventaire des jambes du run a depasse la borne de lecture -- "
    "des jambes non lues peuvent porter l'echec ; relire le run a la main "
    "(`gh run view <run_id> --json jobs`) ; NE PAS conclure « rien a corriger » "
    "sur un inventaire tronque"
)

#: Le remede d'une **population de check-runs tronquee** : meme nature que
#: l'inventaire tronque, autre population -- ici, ce sont des check-runs de
#: la tete qui n'ont pas ete lus.
REMEDE_POPULATION_TRONQUEE = (
    "remede : la population des check-runs de la tete a depasse la borne de "
    "lecture -- des check-runs non lus peuvent porter le rouge ; relire la "
    "population entiere (`gh api repos/<repo>/commits/<sha>/check-runs "
    "--paginate`) ; NE PAS conclure « rien a corriger » sur une population "
    "tronquee"
)


def base_incomplete_reason(base_read_errors: list[str]) -> str:
    """La raison d'une base incomplete : la liste des lectures perdues.

    Une base qui a rendu un verdict **et** perdu une lecture candidate ne
    couvre pas la lecture perdue : son silence ne prouve rien. C'est la
    raison de ne pas imputer un echec sur une base incomplete (revue du
    coordinateur sur #32409, 2026-12-17 : « le test nouvellement en echec
    est donc encore imputé au candidat sans signaler la lecture perdue »).
    """
    return (
        "une lecture de la base a echoue -- son silence ne vaut pas absence "
        "d'echec : " + " ; ".join(base_read_errors)
    )


# --------------------------------------------------------------------------
# Lecture pure (les tests n'ont besoin que d'elle)
# --------------------------------------------------------------------------
def parse_failing_tests(log: str) -> list[str]:
    """Identifiants de tests en echec dans un journal pytest.

    On lit la section `short test summary info`, mais on ne s'y limite pas :
    une ligne `FAILED chemin::test` est un fait dans n'importe quelle position
    du journal. Les doublons sont elimines, l'ordre du journal est conserve
    (l'ordre de sortie de pytest est l'ordre de decouverte).

    Les sequences d'echappement sont retirees **avant** la lecture : un
    journal CI colore peut glisser une sequence entre « FAILED » et
    l'identifiant, et l'identifiant lu serait alors un texte qui n'existe
    pas dans le depot (mesure du 2026-12-16 : 540 sequences d'echappement
    dans le seul journal d'un shard).
    """
    seen: dict[str, None] = {}
    for match in FAILED_ID.finditer(ANSI_ANY.sub("", log or "")):
        seen.setdefault(match.group(1), None)
    return list(seen)


def parse_gate_checks(log: str) -> dict:
    """Checks que le gate nomme dans son propre verdict.

    Le gate ne tient pas de tests en echec : il tient des **CHECKS** en echec.
    Les trois clauses qu'il emet (`scripts/ci/pr_gate_verdict.py`, ligne 553 et
    suivantes) sont relues ici :

    * ``failing checks: A, B`` -- des checks rouges de contenu ;
    * ``checks that hit their declared timeout-minutes: C (cancelled, 47m29s,
      declared timeout-minutes: 44)`` -- un check mort de son mur ;
    * ``checks that never concluded (...): D`` -- un check annule sans verdict.

    Les deux dernieres formes ne sont **pas** des echecs de contenu : aucun
    test n'a echoue, le code de la PR n'est pas mis en cause. Les separer est
    ce qui manquait a l'organe (mesure du 2026-12-16 sur #32389 : la
    classification etait vide sur un rouge reel).

    Rend ``{"failing": [...], "timed_out": [...], "unconcluded": [...]}`` ;
    chaque entree est ``{"name", "conclusion", "duration", "limit"}``.
    """
    text = ANSI_ANY.sub("", log or "")

    def entries(clause: re.Pattern[str]) -> list[dict]:
        match = clause.search(text)
        if not match:
            return []
        out: list[dict] = []
        for entry in GATE_CHECK_ENTRY.finditer(match.group(1)):
            out.append(
                {
                    "name": entry.group("name").strip(),
                    "conclusion": entry.group("conclusion"),
                    "duration": entry.group("duration") or "",
                    "limit": entry.group("limit") or "",
                }
            )
        return out

    return {
        "failing": entries(GATE_CLAUSE_FAILING),
        "timed_out": entries(GATE_CLAUSE_TIMEOUT),
        "unconcluded": entries(GATE_CLAUSE_UNCONCLUDED),
    }


def classify_checks(
    pr_checks: dict,
    base_checks: dict,
    base_verdict: bool,
    base_read_errors: list[str] | None = None,
) -> list[dict]:
    """Classe les CHECKS rouges que le gate nomme, quand il n'y a pas de test.

    Quatre cas, dans cet ordre :

    * le check est mort sans verdict (mur de temps, annulation) : le rouge
      n'est **pas** de contenu -- ``infra_pas_contenu``, et le remede est
      celui que le gate lui-meme ecrit ;
    * le meme check est rouge dans le run de la base : ``herite_de_la_base`` ;
    * sinon, si la base a rendu des clauses **comparables** :
      ``candidat_introduit_par_la_pr`` ;
    * sinon : ``inconnu``.

    La comparaison des checks exige que la base ait rendu des **clauses de
    gate** : un run de la base qui est un shard ne dit rien des checks
    (``base_verdict`` parle des **tests**, pas des checks). Sans clause
    comparable, la base ne peut pas dire si le check y etait rouge, et le
    verdict reste ``inconnu`` -- un « candidat » fonde sur une base muette
    enverrait une lane corriger un defaut qui lui appartient pas (mesure du
    2026-12-16 sur le rouge de #32384 : le test en echec est **herite** de
    la base, la clause de check, elle, n'a rien a comparer).

    ``base_read_errors`` porte les lectures de base **perdues** : une base
    qui a rendu un verdict mais perdu une lecture candidate ne couvre pas la
    lecture perdue -- l'imputation « candidat » y est suspendue, et le
    verdict porte la raison de la perte (revue du coordinateur sur #32409,
    2026-12-17).
    """
    base_names = {
        entry["name"]
        for key in ("failing", "timed_out", "unconcluded")
        for entry in base_checks.get(key, [])
    }
    base_rendered = any(
        base_checks.get(key) for key in ("failing", "timed_out", "unconcluded")
    )
    rows: list[dict] = []
    for key in ("timed_out", "unconcluded"):
        for entry in pr_checks.get(key, []):
            rows.append(
                {
                    "test": entry["name"],
                    "kind": "check",
                    "verdict": VERDICT_INFRA,
                    "raison": (
                        f"le gate nomme « {entry['name']} » ({entry['conclusion']}"
                        + (f", {entry['duration']}" if entry["duration"] else "")
                        + (f", timeout declare {entry['limit']} min"
                           if entry["limit"] else "")
                        + ") sans verdict de contenu : la jambe est morte "
                        "d'infra, aucun test n'a echoue"
                    ),
                    "remede": REMEDES[VERDICT_INFRA],
                    "cause": entry["conclusion"],
                }
            )
    for entry in pr_checks.get("failing", []):
        name = entry["name"]
        if name in base_names:
            verdict = "herite_de_la_base"
            reason = "le meme check est rouge dans le run de la base"
        elif base_verdict and base_rendered and not base_read_errors:
            verdict = "candidat_introduit_par_la_pr"
            reason = (
                "le check est rouge ici et ne l'est pas dans le run de la base ; "
                "la base a pu ne pas l'exercer -- le rejeu local tranche"
            )
        elif base_read_errors:
            verdict = "inconnu"
            reason = base_incomplete_reason(base_read_errors)
        elif not base_rendered:
            verdict = "inconnu"
            reason = (
                "la base n'a rendu aucune clause de gate comparable : elle ne "
                "peut pas dire si ce check y etait rouge"
            )
        else:
            verdict = "inconnu"
            reason = "la base n'a pas rendu de verdict exploitable sur ce check"
        remede = (
            REMEDE_BASE_INCOMPLETE
            if verdict == "inconnu" and base_read_errors
            else REMEDES[verdict]
        )
        rows.append(
            {
                "test": name,
                "kind": "check",
                "verdict": verdict,
                "raison": reason,
                "remede": remede,
                "cause": entry["conclusion"],
            }
        )
    return rows


def parse_dwell(log: str) -> dict | None:
    """Minuteur de DWELL annonce par le gate, ou None.

    Le gate emet une forme de verdict propre pour le plancher d'age de tete
    (le vocabulaire « PASS -- », « FAIL -- », « DWELL -- » est porte par
    `scripts/ci/pr_gate_main.py`). Un rouge de DWELL n'est pas un defaut :
    le gate l'ecrit « rien a corriger dans le code : cette jambe est un
    minuteur ».

    Rend ``{"head", "age", "floor", "rest"}`` (minutes en chiffres).
    """
    match = GATE_CLAUSE_DWELL.search(ANSI_ANY.sub("", log or ""))
    if not match:
        return None
    return {
        "head": match.group("head"),
        "age": int(match.group("age")),
        "floor": int(match.group("floor")),
        "rest": int(match.group("rest")),
    }


def classify_dwell(leg_name: str, dwell: dict) -> dict:
    """Ligne de classification d'un rouge de DWELL."""
    return {
        "test": leg_name,
        "kind": "dwell",
        "verdict": VERDICT_DWELL,
        "raison": (
            f"le gate annonce un plancher de DWELL : tete du {dwell['head']}, "
            f"age {dwell['age']} min, plancher {dwell['floor']} min, reste "
            f"{dwell['rest']} min -- ce n'est pas un defaut de code, c'est un "
            "minuteur d'age de tete"
        ),
        "remede": REMEDES[VERDICT_DWELL],
        "cause": "dwell",
    }


def classify_unreadable(leg_name: str, reason: str) -> dict:
    """Ligne de classification d'une jambe rouge dont le journal est illisible.

    Le verdict est ``inconnu`` : on ne sait pas ce que la jambe porte, donc
    on ne peut pas dire qu'elle est verte, ni qu'elle est un defaut de la PR.
    Ce qui compte ici est **l'absence de silence** : une lecture qui echoue
    ne doit pas se lire comme une absence de rouge (mesure du 2026-12-16 sur
    la revue Hermes de #32384 : l'organe rendait « aucun test ni check en
    echec releve » sur une PR qui portait deux jambes rouges).
    """
    return {
        "test": leg_name,
        "kind": "check",
        "verdict": "inconnu",
        "raison": (
            f"journal de la jambe rouge illisible : {reason} -- la lecture a "
            "echoue, donc ce qui echoue dans cette jambe reste inconnu"
        ),
        "remede": REMEDE_JOURNAL_ILLEGIBLE,
        "cause": "journal_illisible",
    }


def _named_checks(pr_checks: dict) -> list[str]:
    """Noms des checks que le gate nomme, tous formes confondues."""
    names: list[str] = []
    for key in ("failing", "timed_out", "unconcluded"):
        for entry in pr_checks.get(key, []):
            if entry["name"] not in names:
                names.append(entry["name"])
    return names


def parse_run_id(details_url: str) -> int | None:
    """Identifiant de run dans l'URL d'un check-run, ou None."""
    match = RUN_JOB_URL.search(details_url or "")
    if not match:
        return None
    return int(match.group(1))


def parse_job_id(details_url: str) -> int | None:
    """Identifiant de job dans l'URL d'un check-run, ou None."""
    match = RUN_JOB_URL.search(details_url or "")
    if not match or not match.group(2):
        return None
    return int(match.group(2))


def classify(
    pr_tests: list[str],
    base_tests: set[str],
    base_verdict: bool,
    base_read_errors: list[str] | None = None,
) -> list[dict]:
    """Classe chaque identifiant de test en echec de la PR.

    ``base_verdict`` dit si le run de la base a **rendu** un verdict (au moins
    une rouge lue, ou un run vert lu) : sans verdict de base, l'absence d'un
    test dans le jeu d'echecs ne prouve rien et le test reste ``inconnu``.

    ``base_read_errors`` porte les lectures de base **perdues**. Une base
    qui a rendu un verdict *et* perdu une lecture candidate ne couvre pas la
    lecture perdue : imputer « candidat » sur ce silence serait accuser la PR
    d'un echec que la base n'a pas pu montrer (revue du coordinateur sur
    #32409, 2026-12-17 : le chemin « rouge recent illisible + vert ancien
    lisible » imputait encore le test au candidat). Le verdict passe alors
    en ``inconnu``, avec la raison de la perte.
    """
    out: list[dict] = []
    for test_id in pr_tests:
        if test_id in base_tests:
            verdict = "herite_de_la_base"
            reason = "le meme test echoue dans le run de la base"
        elif base_verdict and not base_read_errors:
            verdict = "candidat_introduit_par_la_pr"
            reason = (
                "le test echoue ici et n'apparait pas dans les echecs de la base ; "
                "la base a pu ne pas exercer ce fichier -- le rejeu local tranche"
            )
        elif base_read_errors:
            verdict = "inconnu"
            reason = base_incomplete_reason(base_read_errors)
        else:
            verdict = "inconnu"
            reason = "la base n'a pas rendu de verdict exploitable sur ce test"
        remede = (
            REMEDE_BASE_INCOMPLETE
            if verdict == "inconnu" and base_read_errors
            else REMEDES[verdict]
        )
        out.append(
            {
                "test": test_id,
                "kind": "test",
                "verdict": verdict,
                "raison": reason,
                "remede": remede,
            }
        )
    return out


def failing_steps(job: dict) -> list[dict]:
    """Les pas rouges d'une jambe, lus dans la charge utile du job.

    `job` est la charge utile de `GET /repos/<o>/<r>/actions/jobs/<job_id>` :
    elle porte `steps[]`, chaque pas avec sa `conclusion`. Un pas `skipped`
    ou `neutral` n'est pas rouge : il n'est pas rendu. Un pas `cancelled`
    est rendu, mais comme une **coupe** -- ce n'est pas un echec de contenu.

    Rend une liste de `{"number", "name", "conclusion"}`.
    """
    out: list[dict] = []
    steps = (job or {}).get("steps") or []
    if not isinstance(steps, list):
        return out
    for step in steps:
        if not isinstance(step, dict):
            continue
        conclusion = str(step.get("conclusion") or "").lower()
        if conclusion in STEP_RED or conclusion in STEP_INFRA:
            out.append(
                {
                    "number": step.get("number"),
                    "name": str(step.get("name") or ""),
                    "conclusion": conclusion,
                }
            )
    return out


def classify_steps(pr_jobs: list[dict], base_green: bool) -> list[dict]:
    """Les lignes de classification des rouges portes par un **PAS**.

    Une jambe rouge peut porter son echec dans un pas du workflow : un script
    qui sort en 1, un garde-fou qui refuse. Aucun test n'y est nomme, donc
    le classement par test (herite / candidat) ne s'applique pas : la ligne
    rend `etape_de_jeu`, avec le nom du pas -- l'information que la lane
    cherche, et que l'organe rendait muette (mesure du 2026-12-18 sur
    #32802 : « aucun test ni check en echec releve sur les jambes rouges de
    la PR », sur trois jambes reellement rouges).

    `base_green` dit si la base a rendu un verdict **vert** : le remede
    change alors de nature (mettre a jour la base avant de chercher un
    defaut dans le diff).
    """
    rows: list[dict] = []
    for job in pr_jobs or []:
        name = job.get("name") or ""
        for step in job.get("steps") or []:
            conclusion = str(step.get("conclusion") or "")
            step_name = step.get("name") or ""
            label = f"pas {step.get('number')} « {step_name} »"
            if conclusion in STEP_INFRA:
                rows.append(
                    {
                        "test": f"{name} — {label}",
                        "kind": "etape",
                        "verdict": VERDICT_INFRA,
                        "raison": (
                            f"le pas « {step_name} » de la jambe « {name} » est "
                            f"COUPE ({conclusion}) : ce n'est pas un echec de "
                            "contenu"
                        ),
                        "remede": REMEDES[VERDICT_INFRA],
                        "cause": conclusion,
                    }
                )
                continue
            if conclusion not in STEP_RED:
                continue
            rows.append(
                {
                    "test": f"{name} — {label}",
                    "kind": "etape",
                    "verdict": VERDICT_ETAPE,
                    "raison": (
                        f"le rouge de la jambe « {name} » est porte par le pas "
                        f"« {step_name} » ({conclusion}), pas par un test : "
                        "l'organe ne l'attribue ni a la base ni a la PR"
                        + (
                            " ; la base est verte : verifier si la base a "
                            "avance depuis la tete (`gh pr update-branch`) -- "
                            "le pas peut etre vert sur une base a jour"
                            if base_green
                            else " ; la base n'a pas rendu de verdict "
                            "exploitable"
                        )
                    ),
                    "remede": REMEDES[VERDICT_ETAPE],
                    "cause": conclusion,
                }
            )
    return rows


def parse_starved(log: str) -> bool:
    """Le gate s'est-il annule lui-meme a la famine ?

    Le marqueur est ecrit par le gate lui-meme (#13510). Sans lui, une
    annulation reste une annulation : on ne lui prete pas une cause.
    """
    return STARVED_MARKER in ANSI_ANY.sub("", log or "")


def classify_cancelled(job_name: str, log: str) -> dict:
    """Ligne de classification d'une jambe **ANNULEE**.

    Une jambe annulee n'est pas un echec de contenu : aucun test n'a echoue.
    La ligne le dit, et distingue la **famine** (le gate s'annule lui-meme,
    marqueur `STARVED`) d'une coupe ou d'une annulation externe -- sans
    pretendre une cause que le journal ne dit pas.
    """
    if parse_starved(log):
        raison = (
            f"la jambe « {job_name} » a ete ANNULEE par le gate lui-meme "
            "(STARVED -- ses constituants sont encore en file, rien de rouge) "
            ": ce n'est pas un echec de contenu ; le gate se re-agregera au "
            "balayage suivant (`pr-gate-stale-sweep.yml`)"
        )
    else:
        raison = (
            f"la jambe « {job_name} » est ANNULEE (cancelled) : aucun test n'a "
            "echoue et le journal ne porte pas le marqueur de famine "
            "(STARVED) -- coupe ou annulation externe, pas un echec de code"
        )
    return {
        "test": job_name,
        "kind": "legende",
        "verdict": VERDICT_INFRA,
        "raison": raison,
        "remede": REMEDE_ANNULE,
        "cause": "cancelled",
    }


def classify_tronque(leg_name: str, raison: str) -> dict:
    """Ligne de classification d'un inventaire de jambes **tronque**.

    Le verdict est ``inconnu`` : les jambes non lues peuvent porter l'echec,
    donc l'inventaire lu ne prouve ni l'absence ni la presence d'un rouge.
    """
    return {
        "test": leg_name,
        "kind": "check",
        "verdict": "inconnu",
        "raison": (
            f"inventaire des jambes tronque a la borne de lecture : {raison} "
            "-- des jambes non lues peuvent porter l'echec"
        ),
        "remede": REMEDE_TRONCATURE,
        "cause": "inventaire_tronque",
    }


def classify_population_tronquee(raison: str) -> dict:
    """Ligne de classification d'une population de check-runs **tronquee**.

    Le verdict est ``inconnu`` : les check-runs non lus peuvent porter le
    rouge, donc la population lue ne prouve ni l'absence ni la presence
    d'un echec (revue du coordinateur sur #32409, 2026-12-17 : « retourne
    silencieusement les dix pages meme si total_count indique une suite »).
    """
    return {
        "test": "population des check-runs",
        "kind": "check",
        "verdict": "inconnu",
        "raison": (
            f"population des check-runs tronquee a la borne de lecture : "
            f"{raison} -- des check-runs non lus peuvent porter le rouge"
        ),
        "remede": REMEDE_POPULATION_TRONQUEE,
        "cause": "population_tronquee",
    }


def classify_legs(
    legs: list[dict],
    base_tests: set[str],
    base_verdict: bool,
    base_checks: dict,
    base_read_errors: list[str] | None = None,
) -> list[dict]:
    """Classe les jambes rouges a partir de leurs journaux, deja lus.

    Chaque jambe est ``{"name": str, "log": str}``. La fonction ne lit rien :
    elle ne fait que classer, avec le meme vocabulaire de verdicts que le
    mode PR. C'est le chemin unique du mode « run » : la question d'une
    issue de CI (« quels tests ont echoue dans ce shard, et la base les
    echoue-t-elle aussi ? ») se repond sans lire les journaux a la main.

    L'ordre de restitution est celui du mode PR : les tests, puis les checks
    du gate, puis le minuteur de DWELL en tete (il dit explicitement qu'il n'y
    a rien a corriger dans le code).

    ``base_read_errors`` est relaie au classement : une lecture de base
    perdue suspend l'imputation « candidat » (cf. `classify`).
    """
    tests: list[str] = []
    checks: dict[str, list[dict]] = {"failing": [], "timed_out": [], "unconcluded": []}
    dwells: list[tuple[str, dict]] = []
    for leg in legs:
        log = leg.get("log") or ""
        tests.extend(parse_failing_tests(log))
        parsed = parse_gate_checks(log)
        for key in checks:
            checks[key].extend(parsed[key])
        dwell = parse_dwell(log)
        if dwell:
            dwells.append((leg.get("name") or "", dwell))
    classification = classify(tests, base_tests, base_verdict, base_read_errors)
    classification += classify_checks(
        checks, base_checks, base_verdict, base_read_errors
    )
    for name, dwell in dwells:
        classification.insert(0, classify_dwell(name, dwell))
    return classification


def summarize(classification: list[dict]) -> dict:
    """Compte par verdict, dans un ordre stable."""
    counts = {
        "herite_de_la_base": 0,
        "candidat_introduit_par_la_pr": 0,
        "inconnu": 0,
        VERDICT_INFRA: 0,
        VERDICT_DWELL: 0,
        VERDICT_ETAPE: 0,
    }
    for row in classification:
        counts[row["verdict"]] = counts.get(row["verdict"], 0) + 1
    return counts
