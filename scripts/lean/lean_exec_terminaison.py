#!/usr/bin/env python3
"""La terminaison et la supervision d'un run de l'organe d'execution Lean,
en fonctions PURES.

`scripts/lean/lean_exec.py` garde ce qui parle au monde : le verrou
d'admission, le lease d'arbre, le registre des backends, les sondes de
ressources et de population, le spawn de l'enfant, l'horloge, le journal, la
lecture des tables de processus, la tuee de l'arborescence.
Ce module garde ce qui se DECIDE :

* QUAND un run se termine -- delai de run passe, budget de concurrence
  depasse, interruption de l'appelant ;
* COMMENT il se termine -- l'ordre des signaux, les delais de grace, le
  nombre de balayages d'orphelins, l'ordre de tuee des descendants ;
* QUEL verdict il rend -- le code de sortie, le statut du run, la forme du
  message de cleanup incomplet.

Aucune regle neuve, aucun texte reecrit : les messages sont ceux de
l'organe, au caractere pres, et les decisions sont celles de l'organe, dans
le meme ORDRE. Un run refuse avant son spawn garde le code de l'admission
(125) : ce module ne parle que des runs ADMIS.

Le module est PUR : ni reseau, ni disque, ni horloge, ni journal, ni import
de l'organe -- un test le verifie sur son ARBRE SYNTAXTIQUE.

Le module propose, il ne fait pas autorite : il ne lit AUCUN etat, ne tue
AUCUN processus et ne rend AUCUN code de sortie lui-meme.
`lean_exec._supervise_run` reste la seule a lire l'horloge, a attendre
l'enfant, a sonder la table de processus et a tuer l'arborescence.
"""

from __future__ import annotations

from dataclasses import dataclass


# ---------------------------------------------------------------------------
# Les codes de sortie d'un run ADMIS
# ---------------------------------------------------------------------------

#: Le run s'est termine normalement.
EXIT_OK = 0
#: L'enfant a rendu un code non nul.
EXIT_CHILD = 1
#: Le delai de run est passe, l'arbre a ete tue.
EXIT_TIMEOUT = 124
#: Le cleanup est incomplet : des descendants ont survecu.
EXIT_ORPHANS = 126
#: L'appelant a interrompu le run (SIGINT), l'arbre a ete tue.
EXIT_INTERRUPTED = 130


# ---------------------------------------------------------------------------
# Les statuts de run
# ---------------------------------------------------------------------------

#: Le run s'est termine normalement.
STATUT_OK = "ok"
#: Le delai de run est passe -- ou le budget de concurrence est depasse :
#: les deux rendent le meme statut, la cause nommee est dans
#: `budget_violation`.
STATUT_TIMEOUT = "timeout"
#: L'appelant a interrompu le run.
STATUT_INTERRUPTED = "interrupted"
#: L'enfant a rendu un code non nul.
STATUT_CHILD_FAILED = "child_failed"


# ---------------------------------------------------------------------------
# Ce que la supervision decide a un tour
# ---------------------------------------------------------------------------

#: L'enfant tourne encore : la supervision continue.
SUPERVISION_CONTINUE = "continue"
#: Le delai de run est passe : l'arborescence doit etre tuee.
SUPERVISION_DELAI = "delai"
#: Le budget de concurrence est depasse : l'arborescence doit etre tuee.
SUPERVISION_BUDGET = "budget"
#: L'appelant a interrompu le run : l'arborescence doit etre tuee.
SUPERVISION_INTERROMPUE = "interrompue"

#: Cadence des tours de supervision : le delai de run n'est donc controle
#: qu'au MULTIPLE de cette cadence pres.
INTERVALLE_SUPERVISION_S = 2.0


@dataclass(frozen=True)
class VerdictSupervision:
    """Ce que la supervision decide a un tour.

    `action` dit ce qu'on FAIT (continuer, ou tuer l'arborescence),
    `status` est le statut de run a poser, `reason` le motif nomme -- il
    n'y en a que pour la violation du budget.
    """

    action: str = SUPERVISION_CONTINUE
    status: str | None = None
    reason: str | None = None

    @property
    def tuer(self) -> bool:
        """L'arborescence doit-elle etre tuee ?"""
        return self.action != SUPERVISION_CONTINUE


def delai_depasse(timeout_s: float | None, ecoule_s: float) -> bool:
    """Le delai de run est-il passe ?

    La comparaison est STRICTE : un run dont la duree egale exactement le
    delai n'est pas encore en retard. Un delai absent (`None`) ne donne
    jamais d'expiration.

    Fonction **pure** : elle ne lit ni l'horloge ni l'etat du run.
    """
    return timeout_s is not None and ecoule_s > timeout_s


def budget_violation_reason(own: int, granted: int, budget: int) -> str | None:
    """Raison d'une violation du budget de concurrence, ou `None`.

    Le seuil est la **parallélisme accordee** (`granted`), qui est elle-meme
    bornee par les places reservees dans le cap machine (`budget`). Comparer
    au seul `budget` tuait les runs qui utilisaient exactement la
    parallélisme qu'on leur avait accordee (#26480) ; compter les processus
    du scheduler `lake` decalait le seuil d'une unite.

    Fonction **pure** : elle se teste sans Windows, sans Lake et sans
    toolchain -- le temoin du defaut.
    """
    if own <= granted:
        return None
    return (f"{own} compilations lean > parallélisme accordée {granted} "
            f"(places reservees {budget})")


def decider_supervision(
        *, expire: bool, workers: int | None = None,
        granted: int = 0, budget: int = 0) -> VerdictSupervision:
    """Ce que la supervision fait de ce tour.

    L'ORDRE est une REGLE : le delai de run passe l'emporte sur la
    violation du budget. Un run qui a depasse son delai ET son budget est
    un `timeout` avant d'etre une violation de budget -- sinon le meme
    run se dirait deux causes, et la plus grave serait la moins dite.

    `workers` est le nombre de compilations vivantes sous la racine,
    `None` quand le budget n'a pas ete sonde (la sonde est un effet, elle
    reste dans l'organe ; elle n'a lieu que sur un run confine sous
    Windows, et jamais apres un delai expire).

    Fonction **pure** : elle ne lit ni l'horloge ni la table de processus.
    """
    if expire:
        return VerdictSupervision(SUPERVISION_DELAI, STATUT_TIMEOUT)
    if workers is not None:
        raison = budget_violation_reason(workers, granted, budget)
        if raison is not None:
            return VerdictSupervision(
                SUPERVISION_BUDGET, STATUT_TIMEOUT, raison)
    return VerdictSupervision()


def decider_interruption() -> VerdictSupervision:
    """Le verdict d'une interruption de l'appelant (SIGINT).

    L'appelant interrompt : l'arborescence doit etre tuee et le run se
    rend `interrupted` (code 130). Aucun motif : l'interruption n'a pas
    de cause a nommer.

    Fonction **pure**.
    """
    return VerdictSupervision(SUPERVISION_INTERROMPUE, STATUT_INTERRUPTED)


# ---------------------------------------------------------------------------
# Comment l'arborescence est tuee
# ---------------------------------------------------------------------------

#: Fermer le job object Windows : le kernel tue toute la descendance
#: confinee (kill-on-close).
ACTION_JOB = "job"
#: Tuer le groupe de processus POSIX (`kill(-pgid, SIGKILL)`).
ACTION_KILLPG = "killpg"
#: Tuer les descendants un par un, du plus grand pid au plus petit.
ACTION_ARBRE = "arbre"

#: Delai de grace apres la fermeture du job object, avant la tuee des
#: descendants nommes : le kernel a le temps de tuer l'arborescence
#: confinee.
DELAI_JOB_S = 1.0
#: Nombre de balayages d'orphelins apres la tuee.
TOURS_BALAYAGE = 4
#: Delai entre deux balayages d'orphelins.
DELAI_BALAYAGE_S = 1.5


@dataclass(frozen=True)
class PlanTerminaison:
    """Le plan de tuee d'une arborescence.

    `actions` est la suite des couples (action, delai APRES l'action) : le
    delai est un delai de grace, il attend que l'effet precedent ait agi
    avant le signal suivant.

    `tours_balayage` et `delai_balayage_s` governent la postcondition :
    apres la tuee, on cherche les survivants, on les tue, on reboucle.
    """

    actions: tuple[tuple[str, float], ...] = ()
    tours_balayage: int = TOURS_BALAYAGE
    delai_balayage_s: float = DELAI_BALAYAGE_S


def plan_terminaison(*, windows: bool, confine: bool,
                     job_actif: bool) -> PlanTerminaison:
    """Le plan de tuee, pour l'OS et le confinement donnes.

    * **Windows confine, job object vivant** : le job d'abord -- il tue
      toute la descendance confinee -- puis un delai de grace, puis les
      descendants nommes un par un. Le job ne remplace pas la liste
      nominale : un descendant sorti du job doit mourir aussi.
    * **Windows sans job** (repli hors confinement) : les descendants
      nommes un par un, sans signal de groupe -- il n'y en a pas.
    * **POSIX** : le groupe de processus d'abord (`kill(-pgid, SIGKILL)`),
      puis les descendants nommes un par un. Le groupe peut avoir deja ete
      vide par le kernel ; la liste nominale rattrape ce qui en reste.

    `job_actif` dit si le job object existe et porte un handle : c'est un
    FAIT lu par l'organe, pas une decision.

    Fonction **pure** : ni processus, ni signal, ni horloge.
    """
    actions: list[tuple[str, float]] = []
    if windows:
        if confine and job_actif:
            actions.append((ACTION_JOB, DELAI_JOB_S))
    else:
        actions.append((ACTION_KILLPG, 0.0))
    actions.append((ACTION_ARBRE, 0.0))
    return PlanTerminaison(tuple(actions))


def ordre_descendance(pids: list[int]) -> list[int]:
    """L'ordre de tuee des descendants : du plus grand pid au plus petit.

    C'est l'ordre historique de l'organe -- `bottom-up`, comme l'attend
    `kill_pids` -- et il reste un CONTRAT : le changer sans mesure
    changerait l'ordre dans lequel les enfants meurent.

    Fonction **pure** : elle trie une liste, elle ne lit pas la table de
    processus.
    """
    return sorted(pids, reverse=True)


# ---------------------------------------------------------------------------
# La postcondition : zero descendant orphelin
# ---------------------------------------------------------------------------

#: Nombre de balayages d'orphelins quand le run s'est termine normalement.
TOURS_POSTCONDITION = 2
#: Delai entre deux balayages d'orphelins (run termine normalement).
DELAI_POSTCONDITION_S = 1.0
#: Delai du balayage final, apres la boucle.
DELAI_FINAL_S = 1.0
#: Delai de grace apres la tuee des derniers survivants, avant le
#: re-balayage.
DELAI_APRES_TUEE_S = 1.5


@dataclass(frozen=True)
class PlanPostcondition:
    """Le plan de verification de la postcondition " zero orphelin ".

    Un run termine normalement laisse parfois un descendant en vie : il
    faut le voir, le tuer, puis le re-verifier. Les delais sont des delais
    de grace -- ils donnent au systeme le temps de reaper ce qui vient de
    mourir.
    """

    tours: int = TOURS_POSTCONDITION
    delai_tour_s: float = DELAI_POSTCONDITION_S
    delai_final_s: float = DELAI_FINAL_S
    delai_apres_tuee_s: float = DELAI_APRES_TUEE_S


def plan_postcondition() -> PlanPostcondition:
    """Le plan de postcondition : un seul, le meme pour tous les runs.

    Fonction **pure**.
    """
    return PlanPostcondition()


# ---------------------------------------------------------------------------
# Le verdict de fin
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class VerdictFin:
    """Le verdict rendu a la fin d'un run admis et termine.

    `status` vaut `None` quand le statut courant du run reste le bon (un
    timeout reste un timeout) ; une chaine le remplace (un echec d'enfant
    devient `child_failed`). `reason` est le motif du cleanup incomplet.
    """

    exit_code: int = EXIT_OK
    status: str | None = None
    reason: str | None = None

    def maj_resultat(self) -> dict[str, object]:
        """Les cles que l'organe doit poser dans son resultat.

        La FORME est un CONTRAT : le resultat est rendu en JSON, et son
        ordre de cles est celui du JSON -- une cle absente ici ne bouge
        pas, une cle presente y entre a sa place.
        """
        maj: dict[str, object] = {"exit_code": self.exit_code}
        if self.status is not None:
            maj["status"] = self.status
        if self.reason is not None:
            maj["reason"] = self.reason
        return maj


def message_cleanup_incomplet(orphans: list[int]) -> str:
    """Le message d'un cleanup incomplet.

    Fonction **pure** : la forme du message est un CONTRAT -- c'est lui que
    lisent les runs echoues et leurs journaux.
    """
    return f"cleanup incomplete: survivors {orphans}"


def ligne_verdict(result: dict) -> str:
    """La ligne de resume d'un run, rendue sur stderr.

    Fonction **pure** : elle lit le resultat, elle n'ecrit rien. La FORME
    est un CONTRAT -- c'est elle que lisent les journaux des runs.
    """
    return (f"[lean_exec] {result['status']} exit={result['exit_code']} "
            f"duration={result.get('duration_s', 0):.1f}s "
            f"orphans={len(result.get('orphans', []))}")


def lignes_verdict(result: dict) -> list[str]:
    """Les lignes rendues sur stderr pour un run qui n'est pas en JSON.

    La ligne de resume d'abord, puis le detail des champs qui portent un
    sens : le code de l'enfant, la raison, la violation du budget. Un
    champ absent n'est pas rendu.

    Fonction **pure** : elle lit le resultat, elle n'ecrit rien.
    """
    lignes = [ligne_verdict(result)]
    for key in ("child_exit_code", "reason", "budget_violation"):
        if result.get(key) is not None:
            lignes.append(f"[lean_exec] {key}: {result[key]}")
    return lignes


def verdict_fin(*, status: str, child_exit: int | None,
                orphans: list[int]) -> VerdictFin:
    """Le verdict final d'un run admis, termine.

    L'ORDRE des paliers est une REGLE :

    1. un orphelin survivant d'abord -- la postcondition prime : un run
       qui laisse du monde en vie est un cleanup incomplet (126), meme si
       l'enfant a reussi ;
    2. le delai de run (124) ;
    3. l'interruption (130) ;
    4. l'echec de l'enfant (1), qui devient `child_failed` ;
    5. la reussite (0).

    Fonction **pure** : elle ne lit ni l'horloge ni l'etat.
    """
    if orphans:
        return VerdictFin(
            EXIT_ORPHANS, reason=message_cleanup_incomplet(orphans))
    if status == STATUT_TIMEOUT:
        return VerdictFin(EXIT_TIMEOUT)
    if status == STATUT_INTERRUPTED:
        return VerdictFin(EXIT_INTERRUPTED)
    if child_exit is not None and child_exit != 0:
        return VerdictFin(EXIT_CHILD, status=STATUT_CHILD_FAILED)
    return VerdictFin(EXIT_OK)
