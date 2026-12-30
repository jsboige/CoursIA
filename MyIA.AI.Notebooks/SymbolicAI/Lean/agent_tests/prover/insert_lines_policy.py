"""Décisions pures de l'organe d'insertion de lignes ``file_insert_lines``.

Ce module porte la *décision* de ``TacticTools.file_insert_lines`` : le refus
d'un point d'insertion situé dans un commentaire (garde de commentaire), la
sonde d'environnement qui accompagne le build (quels noms un ``#check`` doit
résoudre pour qu'un build qui passe compte comme un succès), la lecture des
diagnostics de ce build (propres à l'insertion ou propres à la sonde) et la
forme des verdicts rendus. Il ne fait **aucune** action : il ne lit ni
n'écrit de fichier, n'appelle pas l'organe de compilation, ne journalise
rien, ne consulte aucune horloge et n'ouvre aucune connexion.

Pourquoi un module à part (#1453, passe 37)
-------------------------------------------
Passe 37 : cinq insertions déclarées closes sont tombées à l'intérieur de la
docstring du théorème visé (frontière après la ligne 511 de
``RepeatedGames/Folk.lean`` ; docstring des lignes 482 à 513). Le build
passait, le compteur de ``sorry`` ne bougeait pas, les noms déclarés par ces
192 lignes n'ont jamais existé dans l'environnement. Deux gardes, l'une
avant l'écriture, l'autre après le build :

* **garde de commentaire** : la frontière d'insertion est-elle dans un
  commentaire de bloc ou une docstring ? Mesuré par
  ``lean_utils.line_starts_in_comment`` ; refusée ici, avec la ligne libre
  la plus proche ;
* **sonde d'environnement** : le fichier compilé porte, en tout dernier,
  un ``#check`` par nom déclaré par l'insertion. Un build sans erreur les
  a résolus tous : l'insertion est dans l'environnement. Un nom que le
  build annonce inconnu, et aucune erreur propre au fichier : l'insertion
  a été avalée (comment, chaîne, bloc refermé plus haut) ; le succès est
  refusé et le fichier restauré.

Les lignes de sonde vont en fin de fichier et non juste après le bloc
inséré : un point d'insertion avalé par un commentaire avalerait de la même
façon une sonde placée à sa suite, et la seconde garde échouerait ouverte
exactement là où la première a manqué. Un diagnostic se lit donc par sa
LIGNE : une erreur rendue sur une ligne de sonde parle du nom de son
``#check``, sans dépendre de la formulation du message.

Témoin : quand le fichier contient déjà une déclaration nommée, la sonde
vérifie aussi celle-ci. Elle est dans l'environnement dès que le fichier
compile ; si le build ne la résout pas, ou s'il se plaint sur une ligne de
sonde sans annoncer un nom inconnu, c'est la lecture des espaces de noms ou
la sonde elle-même qui est en cause, pas l'insertion : le verdict est
``inconclusive`` et l'organe tranche sur un build sans sonde (échec
ouvert : jamais un refus sur une sonde douteuse).

Il est **stdlib-only et sans aucun import relatif** : il se charge donc
aussi bien par chemin de fichier que par le paquet
``prover.insert_lines_policy``. Un test de pureté sur l'arbre syntaxique
vérifie cette promesse (voir ``tests/test_passe37_insert_lines_comment_guard.py``).

Ce que le module ne fait pas
-----------------------------
Les *mesures* restent dans l'organe : lire le fichier cible, suivre les
espaces de noms, extraire les noms déclarés par le bloc
(``lean_utils.block_declarations``), écrire le fichier, appeler le
vérificateur et analyser les diagnostics (``tools._parse_lean_errors``)
sont des lectures de l'état du monde, pas des décisions. L'organe les
effectue et passe les valeurs mesurées ici ; ce module en tire le verdict.
"""

from __future__ import annotations

import json
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

__all__ = [
    "augmented_content",
    "comment_guard_refusal",
    "environment_absent_payload",
    "environment_failure_payload",
    "environment_probe",
    "environment_verdict",
    "probe_names",
    "split_probe_errors",
    "success_environment_check",
]


# Verdicts de la sonde d'environnement.
PRESENT = "present"              # chaque nom demandé est dans l'environnement
ABSENT = "absent"                # au moins un nom manque, et rien d'autre à dire
BUILD_FAILED = "build_failed"    # le fichier a ses propres erreurs : sonde muette
INCONCLUSIVE = "inconclusive"    # la sonde ne prouve rien sur l'insertion
NOT_EVALUATED = "not_evaluated"  # aucun diagnostic lu (plantage, refus, délai)

# Une ligne de sonde : ``#check <nom qualifié>``.
_PROBE_PREFIX = "#check "

# Ce qu'un diagnostic annonce quand un nom n'est pas dans l'environnement.
# Mesuré sur Lean 4.33.0 : ``Unknown identifier `x``` pour ``#check x``,
# ``Unknown constant `x``` pour ``#print axioms x`` ; les autres noms de la
# famille sont tolérés. Le nom est lu sur la LIGNE du diagnostic (voir
# ``probe_target``), jamais dans le message : la lettre du message est à
# Lean 4, la ligne est à l'organe.
_UNKNOWN_DIAGNOSTIC_RE = re.compile(
    r"\bunknown\s+(?:identifier|constant|declaration|definition|variable|"
    r"universe)\b",
    re.IGNORECASE,
)


# --- Garde de commentaire ------------------------------------------------------


def comment_guard_refusal(starts_in_comment: Sequence[bool], after_line: int,
                          filename: str = "") -> Optional[str]:
    """Refus (JSON) d'une frontière d'insertion située dans un commentaire, sinon ``None``.

    ``starts_in_comment`` vient de ``lean_utils.line_starts_in_comment`` : sa
    valeur d'indice ``k`` dit si la frontière après la ligne ``k`` est dans un
    commentaire de bloc. ``after_line`` suit la convention de l'organe (une
    ligne de trop couvre la fin du fichier). Le message nomme le commentaire
    (ligne d'ouverture, ligne de fermeture) et la frontière libre la plus
    proche avant lui : ce que l'agent doit écrire à la place. Une liste
    vide ne refuse rien : sans ligne, aucune frontière n'est dans un
    commentaire.
    """
    if not starts_in_comment:
        return None
    index = min(max(after_line, 0), len(starts_in_comment) - 1)
    if not starts_in_comment[index]:
        return None
    opener = index
    while opener > 0 and starts_in_comment[opener - 1]:
        opener -= 1
    closer = None
    for following in range(index + 1, len(starts_in_comment)):
        if not starts_in_comment[following]:
            closer = following
            break
    free = index
    while free > 0 and starts_in_comment[free]:
        free -= 1
    span = (f"opened on line {opener}, closing on line {closer}"
            if closer is not None else f"opened on line {opener}, never closed")
    payload = {
        "error": (
            f"BLOCKED by comment guard: after_line {after_line} is inside a block "
            f"comment or doc string ({span}){' of ' + filename if filename else ''}. "
            f"Lines inserted there are never compiled and the build still passes. "
            f"Insert after line {free} instead: the nearest free line before "
            f"the comment."),
        "after_line": after_line,
        "refused": "comment_guard",
        "comment_opens_on_line": opener,
        "comment_closes_on_line": closer,
        "nearest_free_after_line": free,
    }
    return json.dumps(payload, ensure_ascii=False)


# --- Sonde d'environnement -----------------------------------------------------


def probe_names(declared: Sequence[Tuple[str, Sequence[str]]]) -> List[str]:
    """Noms qualifiés des déclarations d'un bloc : ``".".join([*espaces, nom])``.

    ``declared`` vient de ``lean_utils.block_declarations``. Un nom déjà
    qualifié dans le source (``theorem A.b``) est pris tel qu'écrit sous ses
    espaces. L'ordre du bloc est gardé et les doublons disparaissent.
    """
    names: List[str] = []
    for name, namespaces in declared:
        qualified = ".".join([*namespaces, name])
        if qualified not in names:
            names.append(qualified)
    return names


def environment_probe(declared: Sequence[Tuple[str, Sequence[str]]],
                      control: Optional[str]) -> Dict[str, Any]:
    """Ce que le build d'une insertion doit prouver.

    Rend ``candidates`` (les noms déclarés par l'insertion), ``control`` (le
    témoin, quand il y a des candidates et que le fichier en offre un) et
    ``lines`` (les commandes ``#check`` à compiler, le témoin en dernier).
    Sans candidate, ``lines`` est vide : rien à prouver, l'insertion est
    jugée par le seul build (un bloc de ``have`` ou de tactiques, par
    exemple).
    """
    candidates = probe_names(declared)
    lines = [f"{_PROBE_PREFIX}{name}" for name in candidates]
    if lines and control is not None and control not in candidates:
        lines.append(f"{_PROBE_PREFIX}{control}")
    return {
        "candidates": candidates,
        "control": control if len(lines) > len(candidates) else None,
        "lines": lines,
    }


def augmented_content(new_file_content: str,
                      probe_lines: Sequence[str]) -> Tuple[str, Optional[int]]:
    """Le fichier à compiler : l'insertion, puis la sonde en tout dernier.

    Rend le contenu et le numéro (à partir de 1) de la première ligne de
    sonde, ``None`` sans sonde. Le corps du fichier n'est pas modifié hors
    de ses sauts de ligne finals.
    """
    if not probe_lines:
        return new_file_content, None
    body = new_file_content.rstrip("\n")
    return "\n".join([body, *probe_lines]) + "\n", len(body.split("\n")) + 1


def _line_of(error: Mapping[str, Any]) -> Optional[int]:
    return error["line"] if "line" in error else None


def _message_of(error: Mapping[str, Any]) -> str:
    return str(error["message"]) if "message" in error else ""


def split_probe_errors(parsed_errors: Sequence[Mapping[str, Any]],
                       first_probe_line: Optional[int]) -> Tuple[List[Any], List[Any]]:
    """Sépare les diagnostics du fichier (les siens) de ceux des lignes de sonde.

    Les lignes de sonde sont les dernières du fichier compilé : un
    diagnostic rendu à partir de ``first_probe_line`` est le leur. Un
    diagnostic sans numéro de ligne est celui du fichier.
    """
    own: List[Any] = []
    on_probe: List[Any] = []
    for error in parsed_errors:
        line = _line_of(error)
        if first_probe_line is not None and line is not None and line >= first_probe_line:
            on_probe.append(error)
        else:
            own.append(error)
    return own, on_probe


def probe_target(error: Mapping[str, Any], first_probe_line: int,
                 probe: Mapping[str, Any]) -> Optional[str]:
    """Le nom que vérifie la ligne de sonde où ``error`` est rendu, ``None`` si elle n'existe pas."""
    lines = probe["lines"]
    position = _line_of(error) - first_probe_line
    if 0 <= position < len(lines):
        return lines[position][len(_PROBE_PREFIX):]
    return None


def environment_verdict(parsed_errors: Sequence[Mapping[str, Any]],
                        first_probe_line: int,
                        probe: Mapping[str, Any]) -> Dict[str, Any]:
    """Lit un build d'insertion ÉCHOUÉ à travers la sonde.

    Rend ``verdict`` (une des cinq constantes ci-dessus), ``own_errors``,
    ``probe_errors``, ``missing`` (les candidates que le build annonce
    inconnues), ``control_failed`` et ``retry_without_probe``.

    L'ordre de lecture : un build sans aucun diagnostic lu (plantage du
    vérificateur, refus de l'organe, délai) ne dit rien de l'environnement
    (``not_evaluated``) ; une erreur propre au fichier laisse la sonde muette
    sur les noms qui ont échoué à se déclarer (``build_failed``) ; un témoin
    inconnu, ou une erreur de sonde qui n'annonce pas un nom inconnu, dénonce
    la lecture des espaces de noms ou la sonde elle-même (``inconclusive``) ;
    une candidate inconnue est une insertion avalée (``absent``) ; sinon le
    build n'a échoué que par la sonde (``present``). Sur ``inconclusive`` et
    ``present``, ``retry_without_probe`` demande un build sans sonde : la
    décision reste au jugement du fichier seul.
    """
    if not parsed_errors:
        return {"verdict": NOT_EVALUATED, "own_errors": [], "probe_errors": [],
                "missing": [], "control_failed": False,
                "retry_without_probe": False}
    own, on_probe = split_probe_errors(parsed_errors, first_probe_line)
    missing: List[str] = []
    control_failed = False
    odd = False
    for error in on_probe:
        target = probe_target(error, first_probe_line, probe)
        if target is None or not _UNKNOWN_DIAGNOSTIC_RE.search(_message_of(error)):
            odd = True
            continue
        if target == probe["control"]:
            control_failed = True
        elif target not in missing:
            missing.append(target)
    if own:
        verdict = BUILD_FAILED
    elif odd or control_failed:
        verdict = INCONCLUSIVE
    elif missing:
        verdict = ABSENT
    else:
        verdict = PRESENT
    retry = verdict in (INCONCLUSIVE, PRESENT)
    return {"verdict": verdict, "own_errors": own, "probe_errors": on_probe,
            "missing": missing, "control_failed": control_failed,
            "retry_without_probe": retry}


def success_environment_check(probe: Mapping[str, Any]) -> Dict[str, Any]:
    """Bloc ``environment_check`` d'une insertion acceptée : tout est résolu."""
    return {"checked": list(probe["candidates"]), "result": PRESENT}


def environment_absent_payload(probe: Mapping[str, Any], info: Mapping[str, Any],
                               operation: str) -> Dict[str, Any]:
    """Verdict de l'insertion que le build a avalée sans la compiler."""
    missing = list(info["missing"])
    plural = "s" if len(missing) > 1 else ""
    names = ", ".join(missing)
    return {
        "error": (
            f"BLOCKED by environment check: after {operation} the file reports "
            f"no error of its own, but {len(missing)} declared name{plural} of "
            f"the inserted lines ({names}) {'are' if plural else 'is'} unknown "
            f"to the Lean environment: the #check probes at the end of the file "
            f"are the only errors. The inserted lines did not reach the "
            f"environment, most likely inside a comment, a doc string or a "
            f"string literal. File reverted to previous state. Insert the lines "
            f"at a position outside every comment and try again."),
        "reverted": True,
        "errors": [],
        "refused": "environment_check",
        "environment_check": {
            "checked": list(probe["candidates"]),
            "missing": missing,
            "result": ABSENT,
        },
    }


def environment_failure_payload(build_err: Mapping[str, Any],
                                probe: Mapping[str, Any],
                                info: Mapping[str, Any],
                                first_probe_line: int) -> Dict[str, Any]:
    """Un build d'insertion échoué, lu à travers la sonde.

    Sur ``absent`` : le verdict ``environment_absent_payload`` (les seules
    erreurs étaient celles de la sonde, que l'agent ne doit pas lire comme
    les siennes). Sinon le verdict du build reste le sien, enrichi du bloc
    ``environment_check`` et dépouillé des erreurs des lignes de sonde.
    """
    verdict = info["verdict"]
    if verdict == ABSENT:
        return environment_absent_payload(
            probe, info, _operation_of(build_err, "file_insert_lines"))
    payload = dict(build_err)
    errors = payload["errors"] if "errors" in payload else None
    if isinstance(errors, list):
        payload["errors"] = _without_probe_errors(errors, first_probe_line)
    environment_check: Dict[str, Any] = {
        "checked": list(probe["candidates"]),
        "result": verdict,
    }
    if info["missing"]:
        environment_check["missing"] = list(info["missing"])
    payload["environment_check"] = environment_check
    return payload


def _operation_of(build_err: Mapping[str, Any], default: str) -> str:
    """L'opération nommée dans le message d'un verdict de build échoué."""
    message = str(build_err["error"]) if "error" in build_err else ""
    prefix = "BUILD FAILED after "
    if message.startswith(prefix):
        return message[len(prefix):].split(":", 1)[0]
    return default


def _without_probe_errors(errors: Sequence[Any],
                          first_probe_line: int) -> List[Any]:
    """``errors`` sans les diagnostics des lignes de sonde : ce ne sont pas ceux de l'agent."""
    return [error for error in errors
            if not (first_probe_line is not None
                    and _line_of(error) is not None
                    and _line_of(error) >= first_probe_line)]
