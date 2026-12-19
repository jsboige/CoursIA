"""Décisions pures de l'organe de vérification de build après édition.

Ce module porte la *décision* de `TacticTools._build_check_or_revert` : la
survie du build échoué (quels diagnostics sont « non sorry », donc fatals),
le veto LOST_PROGRESS (quel contenu restaurer, quels instantanés prendre),
la signature d'erreur qui trahit une boucle, et la FORME des verdicts rendus
(`error`, `errors`, `reverted`, `restored_from`, `preserved_path`,
`entry_state_path`, `loop_detected`). Il ne fait **aucune** action : il ne
lit ni n'écrit de fichier, n'appelle pas l'organe de compilation, ne
journalise rien, ne consulte aucune horloge et n'ouvre aucune connexion.

Pourquoi un module à part
---------------------------
`tools.py` est un module épais : il mélange la décision (ce que le build
échoué permet de faire, et sous quelle forme il le dit) et l'exécution
(résolution du projet Lake, lecture et écriture de la cible, appel au
vérificateur, instantanés hors arbre, journalisation). Une décision pure
doit être testable seule, sans Lean 4, sans réseau et sans le harnais ;
c'est ce que permet ce module.

Il est **stdlib-only et sans aucun import relatif** : il se charge donc
aussi bien par chemin de fichier (comme `forensic_guards.py` et
`size_guard.py`, voir leur docstring) que par le paquet
`prover.build_check_policy`. Un test de pureté sur l'arbre syntaxique
vérifie cette promesse (voir `tests/test_prover_build_check_policy.py`).

Ce que le module ne fait pas
-----------------------------
Les *mesures* restent dans l'organe : résoudre le projet Lake
(`lean_utils.resolve_lake_module`), dériver le chemin relatif du fichier
cible, lire le contenu de la cible, compter les `sorry` du texte
(`lean_utils.count_real_sorries`) et de la sortie de build
(`tools._count_sorries_from_build_output`), analyser les diagnostics
(`tools._parse_lean_errors`) sont des lectures de l'état du monde, pas des
décisions. L'organe les effectue et passe les valeurs mesurées ici ; ce
module en tire le verdict.

Un module proposé, il ne fait pas autorité : ce module ne rend AUCUN verdict
à l'extérieur et n'écrit AUCUN fichier ; `tools.TacticTools._build_check_or_revert`
reste le seul point d'entrée, et le seul à parler au disque, au vérificateur
et au journal.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple

__all__ = [
    "BuildCheckPlan",
    "build_failed_payload",
    "build_fail_trace_content",
    "error_signature",
    "is_lost_progress_veto",
    "loop_detected_payload",
    "loop_trace_content",
    "next_signature_streak",
    "non_sorry_errors",
    "raw_output_of",
    "restore_plan",
    "verifier_crash_payload",
    "veto_payload",
    "veto_trace_content",
]


# Les diagnostics que le build check ne considère PAS comme fatals : ils
# disent tous que le fichier porte un `sorry` (donc ne compilera jamais
# tant que la preuve est ouverte) ou que le build s'est arrêté, sans dire
# que l'édition est invalide.
_SKIP_PATTERNS = (
    "declaration uses `sorry`",
    "uses `sorry`",
    "Some required targets logged failures",
    "Lean exited with code 1",
    "error: build failed",
    "compiled configuration is invalid",
)


@dataclass(frozen=True)
class BuildCheckPlan:
    """Ce que l'organe doit remettre dans la cible après un veto.

    `restore_content` est le contenu à réécrire : le dernier contenu vérifié
    (qui compile) quand on le connaît, l'état d'entrée sinon.
    `restored_from` nomme cette source ("last_build_ok" ou "entry_state") :
    le verdict rendu doit le dire à l'agent.
    `snapshot_entry_state` dit si l'état d'entrée non vérifié doit être
    conservé hors arbre : il ne manque que quand il diffère du contenu
    restauré.
    """

    restore_content: str
    restored_from: str
    snapshot_entry_state: bool


def raw_output_of(result: Mapping[str, Any]) -> Any:
    """Sortie de build retenue par l'organe de vérification.

    `raw_output` porte la sortie complète du build ; quand elle est vide,
    l'organe retombe sur `errors`. La valeur est rendue telle quelle (le
    vérificateur peut renvoyer autre chose qu'une chaîne) : la decision
    n'en change pas la nature.
    """
    return result.get("raw_output", "") or result.get("errors", "")


def non_sorry_errors(diagnostics: Iterable[Mapping[str, Any]]) -> List[Dict[str, Any]]:
    """Diagnostics fataux d'un build échoué : ceux qui ne sont pas des `sorry`.

    Un fichier qui porte un `sorry` ne compile jamais : le build échoue
    alors même que l'édition est valide. Ces diagnostics-là sont écartés ;
    il ne reste que ceux qui disent que l'édition est cassée (syntaxe,
    tactic, identifiant inconnu).
    """
    retenus: List[Dict[str, Any]] = []
    for err in diagnostics:
        msg = err["message"]
        if any(skip in msg for skip in _SKIP_PATTERNS):
            continue
        if "unsolved goals" in msg:
            continue
        retenus.append({"line": err["line"], "message": msg})
    return retenus


def is_lost_progress_veto(current_sorry_count: int, original_sorry_count: int,
                          fatal_errors: Sequence[Mapping[str, Any]]) -> bool:
    """Le veto LOST_PROGRESS est-il déclenché ?

    Oui quand l'édition a fait BAISSER le compte de `sorry` tout en
    cassant le build : la progression est réelle, le fichier cassé ne doit
    pas rester sur le disque.
    """
    return bool(current_sorry_count < original_sorry_count and fatal_errors)


def restore_plan(original_content: str,
                 last_build_ok_content: Optional[str]) -> BuildCheckPlan:
    """Ce qu'il faut remettre dans la cible après un veto.

    La cible repart du dernier contenu qui compile (`_last_build_ok_content`)
    quand on le connaît ; sinon de l'état d'entrée, qui est au moins le
    contenu d'origine de l'appel.
    """
    if last_build_ok_content is not None:
        return BuildCheckPlan(
            restore_content=last_build_ok_content,
            restored_from="last_build_ok",
            snapshot_entry_state=last_build_ok_content != original_content,
        )
    return BuildCheckPlan(
        restore_content=original_content,
        restored_from="entry_state",
        snapshot_entry_state=False,
    )


def verifier_crash_payload(operation: str, error: Any) -> Dict[str, Any]:
    """Verdict du crash du vérificateur : la cible est remise à l'état d'entrée."""
    return {
        "error": f"Verifier crashed during {operation} build-check: {error}. Reverted.",
        "reverted": True,
        "errors": [],
    }


def veto_payload(original_sorry_count: int, current_sorry_count: int,
                 fatal_errors: Sequence[Mapping[str, Any]], restored_from: str,
                 preserved_path: Any, entry_state_path: Any) -> Dict[str, Any]:
    """Verdict du veto LOST_PROGRESS.

    Le message dit à l'agent ce qu'il a gagné (le compte de `sorry` a
    baissé), ce qu'il a perdu (le fichier est revenu en arrière), et où
    retrouver son travail.
    """
    payload: Dict[str, Any] = {
        "error": (
            f"BUILD has {len(fatal_errors)} non-sorry errors, but sorry "
            f"count decreased {original_sorry_count}->{current_sorry_count}. "
            f"The file is back to its last compiling state "
            f"({restored_from}); your progress is saved at {preserved_path}."
            + (f" The unverified content this edit started from is "
               f"saved at {entry_state_path}."
               if entry_state_path is not None else "")
            + " Re-apply it in smaller steps that keep the build green."
        ),
        "reverted": True,
        "restored_from": restored_from,
        "sorry_progress": True,
        "preserved_path": str(preserved_path),
        "errors": list(fatal_errors)[:8],
    }
    if entry_state_path is not None:
        payload["entry_state_path"] = str(entry_state_path)
    return payload


def build_failed_payload(operation: str, errors: Sequence[Mapping[str, Any]],
                         raw_output: Any) -> Dict[str, Any]:
    """Verdict d'un build échoué sans progrès : la cible est remise à l'état d'entrée."""
    return {
        "error": (
            f"BUILD FAILED after {operation}: {len(errors)} compile errors. "
            f"File reverted to previous state. Fix the tactic and try again."
        ),
        "reverted": True,
        "errors": list(errors)[:8],
        "raw_output_preview": raw_output[:400],
    }


def error_signature(errors: Sequence[Mapping[str, Any]]) -> Optional[Tuple]:
    """Identité normalisée d'un échec de build : (ligne, début du message).

    Plafonnée aux quatre premiers diagnostics et aux soixante premiers
    caractères de chaque message : le bruit cosmétique (positions des
    indices, durées) ne doit pas masquer une répétition. `None` pour une
    liste vide : pas d'erreur, pas de signature.
    """
    if not errors:
        return None
    return tuple(
        (e.get("line"), str(e.get("message", ""))[:60]) for e in errors[:4]
    )


def next_signature_streak(previous_signature: Optional[Tuple],
                          previous_streak: int,
                          signature: Optional[Tuple]) -> Tuple[Optional[Tuple], int]:
    """Signature courante et longueur de série après un nouvel échec.

    La série ne repart à un que lorsque la signature CHANGE : une erreur
    qui revient après une compilation réussie est toujours la même boucle.
    """
    if signature == previous_signature:
        return signature, previous_streak + 1
    return signature, 1


def loop_detected_payload(streak: int, threshold: int,
                          errors: Sequence[Mapping[str, Any]]) -> Optional[Dict[str, Any]]:
    """Verdict de boucle : la même signature d'erreur revient trop souvent.

    `None` quand la série est trop courte ou qu'aucun diagnostic n'est
    disponible : la boucle n'est pas établie.
    """
    if not errors or streak < threshold:
        return None
    first = errors[0]
    return {
        "error": (
            f"LOOP_DETECTED: {streak} consecutive "
            f"build failures with the SAME compile error signature "
            f"(line {first.get('line')}: {str(first.get('message', ''))[:60]}). "
            f"Different edits keep hitting this same error — editing further "
            f"is the same pathology. CHANGE STRATEGY: decompose elsewhere, "
            f"use an alternative lemma, or submit your best tactic and yield."
        ),
        "reverted": True,
        "errors": list(errors)[:8],
        "loop_detected": True,
    }


def veto_trace_content(original_sorry_count: int, current_sorry_count: int,
                        fatal_error_count: int, preserved_path: Any,
                        restored_from: str, entry_state_path: Any) -> str:
    """Texte de la trace du veto LOST_PROGRESS."""
    return (
        f"LOST_PROGRESS VETO: sorry {original_sorry_count}->"
        f"{current_sorry_count} but {fatal_error_count} "
        f"non-sorry errors. Progress preserved at "
        f"{preserved_path}; file restored to {restored_from}."
        + (f" Unverified entry state preserved at "
           f"{entry_state_path}."
           if entry_state_path is not None else "")
    )


def build_fail_trace_content(operation: str, error_count: int) -> str:
    """Texte de la trace d'un build échoué."""
    return f"BUILD-FAIL after {operation}: {error_count} errors. Reverted."


def loop_trace_content(streak: int, operation: str) -> str:
    """Texte de la trace de la boucle (même signature d'erreur)."""
    return (f"LOOP_DETECTED: same compile error signature "
            f"{streak}x after {operation}.")
