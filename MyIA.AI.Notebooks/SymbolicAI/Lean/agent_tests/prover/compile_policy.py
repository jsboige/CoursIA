"""Décisions pures de l'organe de compilation du prover.

Ce module porte la *décision* de `TacticTools.compile` : le verdict de
vérification à trois niveaux (build réussi, delta du compte de `sorry`,
liste blanche d'axiomes), la forme du payload rendu, les messages de
stagnation (delta0, oscillation, build-fail) et le texte des traces. Il ne
fait **aucune** action : il ne lit ni n'écrit de fichier, n'appelle pas
l'organe de compilation, ne journalise rien, ne consulte aucune horloge et
n'ouvre aucune connexion.

Pourquoi un module à part
---------------------------
`tools.py` est un module épais : il mélange la décision (ce que la
compilation prouve, et sous quelle forme elle le dit) et l'exécution
(résolution du projet Lake, lecture du fichier, appel au vérificateur,
horloge, journalisation). Une décision pure doit être testable seule, sans
Lean 4, sans réseau et sans le harnais ; c'est ce que permet ce module.

Il est **stdlib-only et sans aucun import relatif** : il se charge donc
aussi bien par chemin de fichier (comme `forensic_guards.py` et
`size_guard.py`, voir leur docstring) que par le paquet
`prover.compile_policy`. Un test de pureté sur l'arbre syntaxique vérifie
cette promesse (voir `tests/test_prover_compile_policy.py`).

Ce que le module ne fait pas
----------------------------
Les *mesures* restent dans l'organe : résoudre le projet Lake
(`lean_utils.resolve_lake_module`), dériver le chemin relatif du fichier
cible, hacher ce fichier, appeler `verifier.verify_project_file` et
`verifier.check_axioms`, lire le contenu du fichier, compter les `sorry` du
texte (`lean_utils.count_real_sorries`) et de la sortie de build
(`tools._count_sorries_from_build_output`), analyser les diagnostics
(`tools._parse_lean_errors`) et détecter une épuisement de heartbeat
(`tools._is_heartbeat_timeout`) sont des lectures de l'état du monde, pas
des décisions. L'organe les effectue et passe les valeurs mesurées ici ; ce
module en tire le verdict.

Un module proposé, il ne fait pas autorité : ce module ne rend AUCUN verdict
à l'extérieur et n'écrit AUCUN fichier ; `tools.TacticTools.compile` reste
le seul point d'entrée, et le seul à parler au disque, au vérificateur, à
l'horloge et au journal.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from typing import Any, List, Optional, Tuple

__all__ = [
    "CompileVerdict",
    "buildfail_directive",
    "compile_payload",
    "compile_tags",
    "compile_trace_content",
    "content_unchanged",
    "forbidden_axioms_content",
    "is_buildfail_stagnation",
    "is_regression",
    "is_stagnation",
    "level_2_sorry",
    "module_name_of",
    "no_file_configured",
    "overall_verdict",
    "regression_directive",
    "regression_restore_content",
    "should_force_compile",
    "should_restore_best",
    "sorry_count_of",
    "implicit_sorry_count",
    "sorry_delta",
    "stagnation_directive",
]


@dataclass(frozen=True)
class CompileVerdict:
    """Verdict d'une compilation : les faits que l'organe a mesurés.

    L'organe mesure le monde (build, compteurs de `sorry`, axiomes,
    horloge) puis construit ce verdict ; le module de décision en tire le
    payload rendu et les messages de trace. Une structure de valeur
    *frozen* : aucune méthode, aucun état mutable.
    """

    level_1: Any
    level_2: bool
    level_3: Any
    sorry_count: int
    text_sorry_count: int
    implicit_sorry_count: int
    sorry_delta: int
    original_sorry_count: int
    consecutive_delta0: int
    stagnation: bool
    regression: bool
    consecutive_regressions: int
    consecutive_compile_fail: int
    buildfail_stagnation: bool
    directive: Optional[str]
    errors: List[Any]
    duration_s: float
    cached: Any
    raw_output: str
    wall_clock_timeout: bool
    timeout_s: Any
    organ_refused: bool
    organ_refused_reason: Any


def no_file_configured() -> str:
    """Refus quand aucun fichier cible n'est configuré."""
    return json.dumps({"error": "No file configured"})


def content_unchanged(target_sha: Optional[str], last_sha: Optional[str],
                      last_timed_out: bool) -> bool:
    """Le contenu de la cible est-il identique au dernier compile ?

    `target_sha` est le condensat du fichier cible, `last_sha` celui du
    dernier compile, `last_timed_out` le marqueur de timeout du dernier
    compile. Un timeout n'est **jamais** re-servi : un timeout dépend de la
    charge de la machine, pas du contenu.
    """
    return (target_sha is not None
            and last_sha == target_sha
            and not last_timed_out)


def should_force_compile(force: bool, unchanged: bool) -> bool:
    """Faut-il forcer la compilation malgré le cache de contenu ?

    La première compilation d'un contenu nouveau est toujours forcée ; les
    répétitions d'un contenu identique sont servies du cache, sauf si
    l'appelant le demande (`force`).
    """
    return force or not unchanged


def sorry_count_of(text_sorry_count: int, build_sorry_count: int) -> int:
    """Total de `sorry` retenu : le maximum des deux mesures.

    Les deux mesures (texte du fichier, sortie de build) sont conservatrices
    l'une et l'autre : le maximum est le total retenu.
    """
    return max(text_sorry_count, build_sorry_count)


def implicit_sorry_count(text_sorry_count: int, build_sorry_count: int,
                         success: Any) -> int:
    """Part implicite du compte de `sorry`.

    Elle compte les `sorry` que Lake signale (tactiques
    `apply?`/`exact?`/`solve_by_elim`) et que le scan du texte a manqués.
    Elle est nulle quand le build n'a pas abouti : sur un build échoué,
    Lake n'atteint jamais la passe d'avertissements, et la soustraction
    donnerait un compte négatif absurde.
    """
    if not success:
        return 0
    return max(0, build_sorry_count - text_sorry_count)


def sorry_delta(original_sorry_count: int, sorry_count: int) -> int:
    """Delta du compte de `sorry` depuis l'origine de la session."""
    return original_sorry_count - sorry_count


def level_2_sorry(delta: int) -> bool:
    """Niveau 2 : le compte de `sorry` n'a pas régressé."""
    return delta >= 0


def overall_verdict(level_1: Any, level_2: bool, level_3: Any) -> Any:
    """Verdict global : tous les niveaux mesurés doivent être bons.

    Le niveau 3 est optionnel : quand il n'a pas été mesuré (`None`), il ne
    pèse pas. L'expression conserve la sémantique de l'organe (`and`
    renvoie la dernière valeur, pas un booléen) : le payload rendu est
    identique au caractère près.
    """
    return level_1 and level_2 and (level_3 if level_3 is not None else True)


def is_stagnation(consecutive_delta0: int, threshold: int) -> bool:
    """Le compile a-t-il stagné (autant de delta0 que le seuil) ?"""
    return consecutive_delta0 >= threshold


def is_regression(consecutive_regressions: int, cap: int) -> bool:
    """Le compte de `sorry` oscille-t-il (autant de régressions que le cap) ?"""
    return consecutive_regressions >= cap


def is_buildfail_stagnation(consecutive_compile_fail: int,
                            threshold: int) -> bool:
    """Le build échoue-t-il à répétition (autant d'échecs que le seuil) ?"""
    return consecutive_compile_fail >= threshold


def should_restore_best(regression: bool, has_best_content: bool,
                        sorry_count: int, best_sorry_count: int) -> bool:
    """Faut-il restaurer le meilleur instantané connu ?

    La restauration n'a de sens que si l'organe garde une vue qui compile
    (`_best_content`) et si l'état courant est plus mauvais que cette vue.
    """
    return bool(regression and has_best_content
                and sorry_count > best_sorry_count)


def stagnation_directive(consecutive_delta0: int, sorry_count: int) -> str:
    """Directive de stagnation (delta0).

    Un build qui réussit sans atteindre un nouveau plus-bas du compte de
    `sorry` ne prouve rien : l'agent tourne en rond. La directive change
    de stratégie au lieu de brûler le budget d'itérations.
    """
    return (
        f"STAGNATION: {consecutive_delta0} consecutive successful "
        f"compiles without lowering sorry_count (still {sorry_count}). "
        f"Repeating the same class of edit will not progress. CHANGE "
        f"STRATEGY NOW: probe the goal state at the sorry "
        f"(compile_probe_goal), decompose the goal differently, search "
        f"reference_docs for a lemma, or request Director guidance. Do "
        f"NOT submit another minor variant."
    )


def regression_directive(sorry_count: int, min_compile_sorry_count: Any,
                         restored_sorry: int) -> str:
    """Directive d'oscillation (le compte de `sorry` remonte)."""
    return (
        f"REGRESSION: sorry oscillated to {sorry_count} (session min "
        f"{min_compile_sorry_count}). Auto-restored best snapshot "
        f"({restored_sorry} sorry). Do NOT re-introduce the regressed "
        f"edit — try a different decomposition or tactic."
    )


def buildfail_directive(consecutive_compile_fail: int,
                        fail_streak_threshold: int) -> str:
    """Directive de build-fail répété.

    Quand toutes les itérations cassent le build, le provider est bloqué
    (syntaxe ou tactique fautive), pas la preuve : la directive dit de
    laisser le fichier en l'état.
    """
    return (
        f"BUILD-FAIL STAGNATION: {consecutive_compile_fail} "
        f"consecutive compile() failures without a single successful "
        f"build (hardcap={fail_streak_threshold}). The provider "
        f"is stuck on edits that break the build — likely a syntax "
        f"or tactic misuse, not a proof gap. STOP editing the file, "
        f"revert to the last build-OK content if available, and "
        f"either request Director guidance or yield to free the "
        f"iteration budget."
    )


def regression_restore_content(sorry_count: int, restored_sorry: int,
                                regression_cap: int) -> str:
    """Trace de la restauration automatique après oscillation."""
    return (f"P3 REGRESSION auto-restore: {sorry_count} -> "
            f"{restored_sorry} sorry (cap={regression_cap})")


def forbidden_axioms_content(forbidden: Any) -> str:
    """Trace des axiomes interdits révélés par `#print axioms`."""
    return f"FORBIDDEN axioms: {forbidden}"


def module_name_of(relative_path: str) -> str:
    """Nom de module Lean du fichier visé.

    `Sub/Fichier.lean` devient `Sub.Fichier` : c'est le nom que
    `#print axioms` attend.
    """
    module_name = relative_path.replace("/", ".").replace("\\", ".")
    if module_name.endswith(".lean"):
        module_name = module_name[:-5]
    return module_name


def compile_tags(stagnation: bool, regression: bool,
                 consecutive_regressions: int, buildfail_stagnation: bool,
                 consecutive_compile_fail: int) -> str:
    """Étiquettes de la trace de compilation.

    Elles nomment les garde-fous qui se sont déclenchés ; un build-fail
    sous le seuil reste annoté (`failstreak=`), pour qu'une trace montre
    la dérive avant qu'elle ne franchisse le seuil.
    """
    tags: List[str] = []
    if stagnation:
        tags.append("STAGNATION")
    if regression:
        tags.append(f"REGRESSION({consecutive_regressions})")
    if buildfail_stagnation:
        tags.append(f"BUILD-FAIL-STAGNATION({consecutive_compile_fail})")
    elif consecutive_compile_fail > 0:
        tags.append(f"failstreak={consecutive_compile_fail}")
    return " ".join(tags)


def compile_trace_content(verdict: CompileVerdict, tags: str) -> str:
    """Texte de la trace de compilation.

    La trace porte les trois niveaux, les compteurs de `sorry`, la streak
    delta0, les étiquettes des garde-fous et la nature du compile (cache
    ou frais).
    """
    return (
        f"compile: L1={verdict.level_1} L2={verdict.level_2}(Δ{verdict.sorry_delta}) L3={verdict.level_3} "
        f"| {verdict.sorry_count} sorry (text={verdict.text_sorry_count},implicit={verdict.implicit_sorry_count}) "
        f"| Δ0streak={verdict.consecutive_delta0}"
        f"{' ' + tags if tags else ''} "
        f"| {'CACHED' if verdict.cached else 'fresh'}"
    )


def compile_payload(verdict: CompileVerdict) -> str:
    """Payload JSON rendu par `TacticTools.compile`.

    La forme est stable : mêmes clés, même ordre, mêmes valeurs. Le
    verdict global est calculé ici (niveau 3 optionnel).
    """
    overall = overall_verdict(verdict.level_1, verdict.level_2, verdict.level_3)
    return json.dumps({
        "success": overall,
        "level_1_build": verdict.level_1,
        "level_2_sorry": verdict.level_2,
        "level_3_axioms": verdict.level_3,
        "sorry_count": verdict.sorry_count,
        "text_sorry_count": verdict.text_sorry_count,
        "implicit_sorry_count": verdict.implicit_sorry_count,
        "sorry_delta": verdict.sorry_delta,
        "original_sorry_count": verdict.original_sorry_count,
        "consecutive_delta0": verdict.consecutive_delta0,
        "stagnation": verdict.stagnation,
        "regression": verdict.regression,
        "consecutive_regressions": verdict.consecutive_regressions,
        "consecutive_compile_fail": verdict.consecutive_compile_fail,
        "buildfail_stagnation": verdict.buildfail_stagnation,
        "directive": verdict.directive,
        "error_count": len(verdict.errors), "errors": verdict.errors[:10],
        "compile_time_s": round(verdict.duration_s, 1),
        "cached": verdict.cached,
        "raw_output_preview": verdict.raw_output[:500],
        # #18432: wall-clock exhaustion is the ABSENCE of a compile
        # verdict. ``success``/``level_1_build`` stay False, but the
        # parsed ``error_count`` is 0 — consumers MUST distinguish
        # "timed out, unknown" from "0 errors, clean" via this marker,
        # never via error_count alone.
        "wall_clock_timeout": verdict.wall_clock_timeout,
        "timeout_s": verdict.timeout_s,
        "organ_refused": bool(verdict.organ_refused),
        "organ_refused_reason": verdict.organ_refused_reason,
    }, ensure_ascii=False)
