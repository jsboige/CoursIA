#!/usr/bin/env python3
"""La couche de DECISION de la porte de fusion elle-meme (#26364, T7).

`scripts/pr_gate.py` parle au reseau (les lectures `gh api`), a l'horloge
(`time.sleep`), au disque (le resume d'etape) et au journal (`print`). Sa
fonction `main` melangeait deux choses : ce qui FAIT (lire les checks,
attendre, publier le verdict, annuler sa propre jambe) et ce qui DECIDE (le
code de sortie, la nature du verdict, le detail du message, le motif
d'auto-annulation, le niveau d'annotation, le contrat des arguments).

Ce module ne parle a PERSONNE : il calcule des DECISIONS a partir de
donnees recues en parametre et rend des objets que l'organe applique
ensuite. Aucun effet de bord : ni lecture, ni ecriture, ni horloge, ni
journal -- un test le verifie sur son ARBRE SYNTAXTIQUE.

Ce qui est decide ici
---------------------
* le VERDICT de chaque issue de la porte : le code de sortie, la NATURE du
  verdict (court-circuit de fork, etat illisible, quota epuise, plancher
  de merge) et le DETAIL du message ;
* le PLANCHER de merge : ce que dit un plancher ecoule, un plancher
  illisible, et la ligne a journaliser quand le module de plancher manque ;
* l'AUTO-ANNULATION : le verdict qui demande a la jambe de se conclure
  CANCELLED plutot que FAILURE (#13510, #27768), et le motif qu'elle
  affiche ;
* le NIVEAU de l'annotation d'organe : `warning` pour un INCONCLUSIVE (un
  etat inconnu n'est pas un defaut de la PR) et pour une ATTENTE de
  plancher (un minuteur n'est pas une panne -- #35729), `error` sinon ;
* le CONTRAT des arguments : les memes options, les memes types, les memes
  defauts, les memes aides, rendus comme DONNEES pures.

Le VOCABULAIRE des formes de verdict ("PASS -- ", "FAIL -- ", ...) reste
dans l'organe : c'est lui que le selecteur du balayage
(`.github/workflows/pr-gate-stale-sweep.yml`) relit dans son SOURCE, et
c'est lui qui parle. Ce module ne connait donc que des DETAILS : la
FORME, elle, est posee par l'organe qui rend le verdict.

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie a la ligne de commande et ne publie rien. `pr_gate.main` reste le
seul point d'entree, et le seul a parler au reseau, a l'horloge, au disque
et au journal.

Le contrat de la porte est inchange : memes arguments, memes codes de
sortie, memes sorties sur les memes entrees.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping

#: Le code de sortie de l'INCONCLUSIVE -- l'etat est INCONNU, pas faux.
#:
#: 1 est le FAIL (un verdict de contenu, regle 1), 3 est l'INCONCLUSIVE
#: (la reponse est inconnue, rejoue-moi) : la chaine lit le code pour
#: distinguer 'repare la PR' de 'rejoue la jambe'.
QUOTA_INCONCLUSIVE_CODE = 3

#: Le nom lisible d'un seau de quota epuise (#30383).
#:
#: Le `kind` machine disait deja `quota-user` ; la prose du verdict, du
#: resume et du motif d'auto-annulation disait 'installation' dans les
#: deux cas. Une seule table pour les trois emetteurs : le nom ne peut
#: plus deriver.
QUOTA_BUCKET_PROSE = {
    "installation": "quota d'installation GitHub App epuisee",
    "user": "quota utilisateur epuise (jeton du titulaire)",
}

#: Le motif d'auto-annulation par seau -- ce que la jambe affiche quand
#: elle se conclut CANCELLED au lieu de FAILURE.
QUOTA_CANCEL_REASON = {
    "installation": "installation quota exhausted, check state UNKNOWN -- ",
    "user": "user quota exhausted, check state UNKNOWN -- ",
}

#: Les natures de verdict que le module DECIDE. La FORME qui les rend
#: ("FAIL -- ", "DWELL -- ", ...) reste dans l'organe.
KIND_FORK = "out_of_scope"
KIND_FAIL = "fail"
KIND_INCONCLUSIVE = "inconclusive"
KIND_DWELL = "dwell"


@dataclass(frozen=True)
class Outcome:
    """Ce que la porte decide : un code, une nature de verdict, un detail.

    `code` est le code de sortie du verdict ; `kind` la nature du verdict
    (la forme qui le rend est une affaire d'organe) ; `detail` ce qui suit
    la forme -- le texte que l'operateur lit.
    """

    code: int
    kind: str = ""
    detail: str = ""


@dataclass(frozen=True)
class DwellDecision:
    """La decision du plancher de merge.

    `outcome` : le verdict rendu par le plancher (None = le verdict
    courant est conserve) ; `log` : la ligne a journaliser ("" = rien).
    """

    outcome: "Outcome | None" = None
    log: str = ""


@dataclass(frozen=True)
class SelfCancel:
    """L'auto-annulation que le verdict demande -- ou non.

    `kind` : "INCONCLUSIVE", "STARVED" ou "" (aucune auto-annulation) ;
    `reason` : le motif que la jambe affiche.
    """

    kind: str = ""
    reason: str = ""


@dataclass(frozen=True)
class Argument:
    """Une option de la commande : ses drapeaux et ses reglages.

    `kwargs` est ce que l'organe passe a `argparse.add_argument` : la
    description d'une option est DONNEE, pas un effet.
    """

    flags: "tuple[str, ...]"
    kwargs: "Mapping[str, Any]"


# --- les verdicts ------------------------------------------------------------


def quota_bucket_prose(family: str) -> str:
    """Le nom lisible d'un seau de quota epuise.

    Une famille inconnue garde les octets historiques de l'installation :
    un emetteur plus ancien, ou un appelant qui ne dit pas, ne doit
    jamais se lire comme un format nouveau.
    """
    return QUOTA_BUCKET_PROSE.get(family, QUOTA_BUCKET_PROSE["installation"])


def fork_outcome(
    skipped: "int | None" = None,
    total: "int | None" = None,
    scope: str = "",
) -> Outcome:
    """Le verdict du court-circuit de PR de fork (#10072).

    Le succes est un signal d'ADMISSION, pas une mesure : le verdict le
    dit sur les deux surfaces au lieu de rendre un PASS nu.

    #30481 (C1) : le message NOMBRE ce que la porte n'a pas execute.
    `skipped` est le nombre de workflows SAUTES, `total` le nombre de
    workflows CONCLUS, `scope` le PERIMETRE de ce compte ("of this fork"
    quand les runs sont attribuables au fork, "on this head" sinon).
    L'ancien message ("no workflows counted") se lisait comme une absence
    de mesure : il etait exact et muet -- le lecteur ne pouvait pas
    distinguer « rien n'a ete compte » de « tout a ete saute ». Un compte
    illisible (`None`) se dit comme tel : on ne fabrique pas un nombre.

    La porte ne change pas de politique : le code reste 0 (une PR de
    fork reste mergeable, #10072). Seule la LECTURE du message change.
    """
    if skipped is None or total is None:
        counted = "skipped-workflow count unreadable"
    else:
        counted = (
            f"{skipped} of {total} concluded workflows {scope} were skipped"
        )
    return Outcome(
        code=0,
        kind=KIND_FORK,
        detail=(
            "fork PR short-circuit (issue #10072); "
            f"CI not measured, {counted}."
        ),
    )


def quota_inconclusive_outcome(family: str, exc: BaseException) -> Outcome:
    """Le verdict REJOUABLE d'un seau de quota epuise.

    L'etat des checks est INCONNU, pas faux : la regle 1 interdit un
    PASS, elle n'interdit pas un verdict qui dit 'inconnu, rejoue-moi'.
    Le code distinct est le contrat que la chaine lit pour rejouer la
    jambe au lieu de traquer un defaut qui n'existe pas. Le texte nomme
    le seau que le `kind` machine nomme (#30383).
    """
    return Outcome(
        code=QUOTA_INCONCLUSIVE_CODE,
        kind=KIND_INCONCLUSIVE,
        detail=(
            "{} : l'etat des checks est INCONNU, pas faux. REJOUABLE : "
            "relancer la jambe (`gh run rerun <run_id> --job <job_id>`) "
            "apres le reset horaire, ou attendre le balayage "
            "`pr-gate-stale-sweep`. Source : {}"
        ).format(quota_bucket_prose(family), exc),
    )


def gate_error_outcome(exc: BaseException) -> Outcome:
    """Le verdict d'un etat de checks ILLISIBLE (regle 1).

    Un etat illisible est un echec, jamais un PASS. L'organe ne rend pas
    ici son code de sortie : il tombe dans la queue d'emission unique,
    pour que l'echec porte une cause dans l'UI (#15472).
    """
    return Outcome(
        code=1,
        kind=KIND_FAIL,
        detail=f"cannot establish check state: {exc}",
    )


# --- le plancher de merge ----------------------------------------------------


def dwell_attente_detail(dwell_msg: str, lift_at: str = "") -> str:
    """Le DETAIL d'un verdict d'ATTENTE (plancher de merge non ecoule).

    Ce que la porte refuse, ici, n'est pas un defaut de la PR : c'est un
    MINUTEUR. Le dire est une obligation d'affichage (#35729) -- sinon la
    liste des controles affiche « PR gate : echec » et rien ne distingue
    « j'attends jusqu'a 23:47 » de « quelque chose est casse ».

    L'attente est nommee EN PREMIER, avec l'heure de levee : c'est la
    premiere question du lecteur d'un rouge. Le message du plancher reste
    DERNIER, intact : c'est lui que les lecteurs machinaux re-parsent
    (`merge_dwell.parse_pending_message` lit la tete, le plancher, le
    reste et l'heure d'ecoulement) -- le prefixe ne le deplace donc pas.

    `lift_at` est l'heure de levee RELATIVE (le premier balayage
    nominal apres le plancher). Elle est lue par l'appelant dans le
    message du plancher ; une heure illisible ne degrade que l'affichage
    (le verdict reste un DWELL).
    """
    if lift_at:
        head = (
            "EN ATTENTE jusqu'a {} -- rien a corriger (minuteur de "
            "fusion) : ".format(lift_at)
        )
    else:
        head = (
            "EN ATTENTE (plancher de fusion non ecoule) -- rien a "
            "corriger : "
        )
    return head + dwell_msg


def dwell_decision(
    dwell_ok: bool, dwell_msg: str, lift_at: str = ""
) -> DwellDecision:
    """La decision du plancher de merge, une fois le verdict verte.

    Un plancher NON ecoule REFUSE la fusion : le code passe a 1 et le
    verdict devient DWELL. Un plancher respecte conserve le verdict
    courant. Dans les deux cas, la ligne du plancher est journalisee.

    Le detail du DWELL porte l'ATTENTE en tete (`dwell_attente_detail`) :
    le verdict reste un refus de fusionner, il se presente plus comme une
    panne du code (#35729).
    """
    if dwell_ok:
        return DwellDecision(log=f"[pr-gate] {dwell_msg}")
    return DwellDecision(
        outcome=Outcome(
            code=1,
            kind=KIND_DWELL,
            detail=dwell_attente_detail(dwell_msg, lift_at),
        ),
    )


def dwell_unreadable_decision(exc: BaseException) -> DwellDecision:
    """Le plancher de merge ILLISIBLE : l'age de la tete se lit en principe.

    Ne pas l'avoir lu est un etat inconnu : ici la regle 1 s'applique (elle
    ne s'applique PAS a une capacite absente -- voir
    `dwell_module_missing_log`).
    """
    return DwellDecision(
        outcome=Outcome(
            code=1,
            kind=KIND_FAIL,
            detail=f"plancher de merge illisible: {exc}",
        ),
    )


def dwell_module_missing_log() -> str:
    """La ligne du module de plancher ABSENT.

    La regle 1 ne s'applique pas a une capacite absente : le module
    manquant n'est pas un etat de PR inconnu, c'est un depot mal deploye.
    Le dire fort, et ne pas bloquer 100 % des PRs.
    """
    return (
        "[pr-gate] plancher de merge demande mais "
        "scripts/ci/merge_dwell.py est introuvable -- plancher NON "
        "applique (ceci est un defaut de deploiement, pas un vert)."
    )


# --- l'auto-annulation -------------------------------------------------------


def decide_self_cancel(
    code: int,
    message: str,
    quota_bucket: str,
    starved_prefix: str,
) -> SelfCancel:
    """L'auto-annulation que le verdict demande.

    Deux verdicts n'ont PAS de reponse : une starvation (rien de rouge,
    des constituants encore en attente) et le verdict INCONCLUSIVE de
    quota. La jambe doit alors se conclure CANCELLED, pas FAILURE : la PR
    reste BLOQUEE (un check annule n'est pas un succes), mais la jambe ne
    revendique pas un echec qui n'a pas eu lieu, et le balayage des portes
    muettes traite une jambe annulee comme une jambe a rejouer (#11862,
    #27768). Une jambe FAILED, elle, attend sa lane.

    `starved_prefix` est la FORME du verdict de starvation : elle appartient
    a l'organe (c'est son vocabulaire), le module la recoit et ne la
    possede pas.
    """
    if code == QUOTA_INCONCLUSIVE_CODE:
        reason = (
            QUOTA_CANCEL_REASON.get(
                quota_bucket, QUOTA_CANCEL_REASON["installation"]
            )
            + "not a defect of the PR"
        )
        return SelfCancel(kind="INCONCLUSIVE", reason=reason)
    if code == 1 and message.startswith(starved_prefix):
        return SelfCancel(
            kind="STARVED",
            reason="constituents still pending, nothing red",
        )
    return SelfCancel()


# --- les messages de l'organe ------------------------------------------------


def annotation_level(code: int, kind: str = "") -> str:
    """Le niveau de l'annotation d'organe.

    Un verdict INCONCLUSIVE n'est pas un defaut : il est rendu en WARNING
    pour que l'UI ne le lise pas comme un echec de contenu. La jambe sort
    quand meme non-zero : l'etat est inconnu (regle 1).

    Une ATTENTE (plancher de merge non ecoule, `KIND_DWELL`) n'est pas
    un defaut non plus : c'est un minuteur. L'annotation passe donc en
    WARNING elle aussi -- une annotation d'ERREUR sous un controle qui
    attend deux heures se lit comme une panne de code (#35729). Le code
    de sortie, lui, ne bouge pas : la fusion reste refusee.

    `kind` est la NATURE du verdict ; l'appelant la lit dans la FORME
    qu'il pose lui-meme (le vocabulaire des formes lui appartient).
    """
    if code == QUOTA_INCONCLUSIVE_CODE or kind == KIND_DWELL:
        return "warning"
    return "error"


def verdict_line(message: str) -> str:
    """La ligne de verdict que le journal rend."""
    return f"[pr-gate] {message}"


def self_cancel_log(kind: str, reason: str, run_id: str) -> str:
    """La ligne de l'auto-annulation, quand le run est identifiable."""
    return (
        f"[pr-gate] {kind} -- {reason}; cancelling own run {run_id} so the "
        "leg concludes CANCELLED, not FAILURE (#13510/#27768). The PR stays "
        "blocked; pr-gate-stale-sweep will re-aggregate."
    )


def self_cancel_no_run_log(kind: str) -> str:
    """La ligne de l'auto-annulation, quand aucun run n'est identifiable."""
    return (
        f"[pr-gate] {kind} but no run id resolvable (local run) -- "
        "non-zero exit per rule 1"
    )


# --- le contrat des arguments ------------------------------------------------


def _optional_int(raw: str) -> "int | None":
    """`--pr ""` vaut 'pas de PR', pas une erreur d'argparse.

    Le workflow passe `--pr "${{ github.event.pull_request.number }}"` sans
    condition ; sur un `workflow_dispatch` cette expression rend la chaine
    vide. Un `type=int` y leverait SystemExit et rendrait le gate rouge
    pour une raison qui n'a rien a voir avec la PR -- exactement la classe
    de defaut que l'ancien input `sha` de ce workflow avait deja produite.

    Le NOM est celui que `argparse` imprime dans son message d'erreur
    (`invalid _optional_int value: ...`) : il fait partie de la sortie de
    la commande, il ne se renomme pas.
    """
    text = (raw or "").strip()
    if not text:
        return None
    return int(text)


def argument_spec(
    *, self_name: str, workflows_dir: str
) -> "tuple[Argument, ...]":
    """Le contrat des arguments de la porte, en DONNEES.

    Les memes options, dans le meme ordre, avec les memes types, les memes
    defauts et les memes aides qu'avant : l'organe les applique a
    `argparse`, qui reste le seul a parler a la sortie d'erreur et a
    l'exit.

    `self_name` et `workflows_dir` sont recus en parametre : ils dependent
    du depot et de la machine, ce module ne les connait pas.
    """
    return (
        Argument(("--repo",), {"required": True, "help": "owner/name"}),
        Argument(
            ("--sha",), {"required": True, "help": "head SHA of the PR"}
        ),
        Argument(("--self-name",), {"default": self_name}),
        Argument(
            ("--timeout-min",), {"type": float, "default": 90.0}
        ),
        Argument(
            ("--poll-sec",), {"type": float, "default": 30.0}
        ),
        Argument(
            ("--settle-polls",), {"type": int, "default": 2}
        ),
        # #13363: early STARVED when every pending constituent sits queued
        # with no runner for this many consecutive polls (0 disables --
        # historical behaviour; pr-gate.yml passes an explicit value so the
        # behavior change is visible and revertable in one place).
        Argument(
            ("--all-queued-polls",), {"type": int, "default": 0}
        ),
        # Issue #10072 -- fork PRs short-circuit to PASS. Student PRs come
        # from a fork and have no internal convention to police;
        # `enforce_admins: true` on main's required checks would otherwise
        # deadlock their admin merge. This flag is the orchestrator's signal
        # that "this PR is a fork; do not judge its CI, only produce an
        # explicit out-of-scope verdict". The script still reports success so
        # GitHub can transition the check from pending to success (the
        # workflow's own invariant: "verdict on every PR").
        Argument(
            ("--is-fork",),
            {
                "action": "store_true",
                "help": (
                    "PR comes from a fork (student work). Short-circuit "
                    "without measuring CI."
                ),
            },
        ),
        Argument(
            ("--workflows-dir",),
            {
                "default": workflows_dir,
                "help": (
                    "Directory of GitHub workflow YAMLs for the rule-8 "
                    "delivery canary."
                ),
            },
        ),
        Argument(
            ("--no-canary",),
            {
                "action": "store_true",
                "help": (
                    "Disable the rule-8 delivery canary (escape hatch only)."
                ),
            },
        ),
        Argument(
            ("--post-check-run",),
            {
                "action": "store_true",
                "help": (
                    "POST the verdict as a completed check-run onto --sha via "
                    "the Checks API. Used by the workflow_run re-aggregation "
                    "job (#10433 item-1): that job's auto check-run lands on "
                    "the default-branch commit, not the PR head, so without "
                    "this POST the re-aggregated verdict is invisible to the "
                    "PR's mergeState."
                ),
            },
        ),
        Argument(
            ("--run-id",),
            {
                "default": None,
                "help": (
                    "Workflow run id used to self-cancel on starvation "
                    "(#13510) and to locate our own check-run for publication "
                    "(#15693); defaults to $GITHUB_RUN_ID when the script "
                    "runs inside Actions."
                ),
            },
        ),
        Argument(
            ("--no-check-run-output",),
            {
                "action": "store_true",
                "help": (
                    "Ne pas publier le verdict dans l'`output` de notre "
                    "propre check-run (#15693). Le resume du run (step "
                    "summary) reste ecrit. Utile si un leg doit rester muet "
                    "sur cette surface."
                ),
            },
        ),
        Argument(
            ("--pr",),
            {
                "type": _optional_int,
                "default": None,
                "help": (
                    "Numero de la PR agregee. Requis pour appliquer le "
                    "plancher de merge (--dwell-min) : sans lui le gate ne "
                    "tourne pas dans un contexte de PR et son verdict ne "
                    "peut pas bouger de mergeState."
                ),
            },
        ),
        Argument(
            ("--dwell-min",),
            {
                "type": float,
                "default": 0.0,
                "help": (
                    "Plancher, en minutes, entre le dernier commit de tete et "
                    "le merge (mandat user 2026-09-07 : 120). 0 = desactive. "
                    "Evalue APRES que les constituants ont conclu verts, "
                    "hors de la boucle d'attente : aucun runner n'est tenu a "
                    "dormir. Le rouge se leve seul au balayage periodique de "
                    "pr-gate-stale-sweep.yml (cadence mesuree 2 h 33 - 5 h "
                    "18, pas horaire -- #15197), ou en rejouant la jambe. "
                    "Une lane n'attend jamais ce balayage : elle enchaine un "
                    "autre grain (#15726). Voir scripts/ci/merge_dwell.py."
                ),
            },
        ),
        Argument(
            ("--no-self-cancel",),
            {
                "action": "store_true",
                "help": (
                    "On starvation or an INCONCLUSIVE quota verdict, exit "
                    "non-zero without cancelling the own run (escape hatch; "
                    "also the implicit behaviour when no run id is "
                    "resolvable, e.g. a local run)."
                ),
            },
        ),
    )
