#!/usr/bin/env python3
"""Analyse des gardes qui consomment le body d'une PR -- module NEUF et PUR (#26364, tranche T7).

La couche d'ANALYSE sort de l'organe `scripts/ci/body_consuming_guards.py`
vers ce module : tout ce qui DECIDE à partir de texte ou de structures déjà
lues -- les formes de canal reconnues, les prédicats de cablage, la
comparaison du dépôt à la table de référence, la table dérivée et son rendu --
vit ici, sans toucher au monde.

Le module est PUR : aucune lecture de fichier, aucun appel réseau, aucune
écriture, aucun code de sortie, aucune lecture de l'horloge, aucune
journalisation, aucun `print`. L'organe garde la MESURE (parcours des
scripts, lecture des workflows, découverte des consommateurs, CLI) et
reexporte les noms extraits dans son espace de noms : le comportement
observable de l'organe ne change pas. Une fonction impure de l'organe peut
confier son cœur pur à ce module : l'organe mesure, le module décide.
"""
from __future__ import annotations

import ast
import json
import re
from dataclasses import dataclass, field
from typing import Callable

# ---------------------------------------------------------------------------
# Formes de canal
# ---------------------------------------------------------------------------

CLI_FILE = "cli:--pr-body-file"
CLI_LITERAL = "cli:--pr-body"
ENV_PREFIX = "env:"
ENV_FILE_PREFIX = "env-file:"
API_GH = "api-gh"

#: Option argparse -> étiquette de canal. Deux options distinctes, deux canaux
#: distincts : un garde peut n'en lire qu'une.
CLI_OPTIONS = {"--pr-body-file": CLI_FILE, "--pr-body": CLI_LITERAL}

ENV_CHANNEL_PREFIXES = (ENV_PREFIX, ENV_FILE_PREFIX)

#: Nom de variable d'environnement portant un body de PR. Convention du dépôt :
#: un préfixe de famille optionnel en majuscules, puis `PR_BODY`, puis un
#: suffixe optionnel (`_FILE` pour un chemin de fichier). Le préfixe est
#: optionnel pour que `PR_BODY` et `PR_BODY_FILE` soient vus comme des canaux
#: (mesure : `check_kernel_drift.py` lit exactement `PR_BODY_FILE`).
#: Les commentaires ne sont pas des nœuds `ast.Constant`, donc les mentions en
#: prose ne sont pas comptées. Les docstrings sont des `ast.Constant`, mais un
#: nom d'environnement n'est relevé que dans trois positions précises (lecture
#: d'environnement, valeur par défaut d'une option, accès indexé), jamais dans
#: une chaîne quelconque : une docstring ne peut donc pas fabriquer un canal.
ENV_NAME_RE = re.compile(r"^(?:[A-Z][A-Z0-9_]*)?PR_BODY[A-Z0-9_]*$")

#: Endpoint REST d'**une seule** PR, sans sous-ressource ni liste : c'est la
#: forme sous laquelle `gh api ... --jq .body` rend le body de la PR.
#: `/pulls/<n>/reviews` et `/pulls?state=open` ne sont volontairement pas
#: couverts : ils portent des bodies de review ou une liste, pas le body de
#: la PR (#22467).
_API_GH_PR_ENDPOINT_RE = re.compile(
    r"^repos/[^/\s]+/[^/\s]+/pulls/(?:\d+|\{[^}]*\})$"
)


class Deviation:
    """Un écart entre le dépôt et la table de référence."""

    __slots__ = ("code", "detail", "path")

    def __init__(self, code: str, path: str, detail: str = "") -> None:
        self.code = code
        self.path = path
        self.detail = detail

    def __str__(self) -> str:
        suffix = f" -- {self.detail}" if self.detail else ""
        return f"{self.code} {self.path}{suffix}"


@dataclass
class Consumer:
    """Un script consommateur et les canaux par lesquels il lit le body."""

    path: str
    channels: dict[str, dict] = field(default_factory=dict)

    def add(self, channel: str, line: int, dynamic_name: bool = False) -> None:
        entry = self.channels.setdefault(
            channel, {"lines": [], "dynamic_name": False}
        )
        if line not in entry["lines"]:
            entry["lines"].append(line)
        entry["dynamic_name"] = entry["dynamic_name"] or dynamic_name

    def sorted_channels(self) -> list[str]:
        return sorted(self.channels)


def _is_env_name(value: object) -> bool:
    return isinstance(value, str) and bool(ENV_NAME_RE.match(value))


def _channel_for_env_name(name: str) -> str:
    if name.endswith("_FILE"):
        return ENV_FILE_PREFIX + name
    return ENV_PREFIX + name


def _const_str(node: ast.AST) -> str | None:
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    return None


def _string_template(node: ast.AST) -> str | None:
    """Valeur d'une chaîne : littéral, ou **gabarit** d'une f-string.

    Une f-string n'est pas une constante, mais elle porte la forme de la
    chaîne : `f"repos/{repo}/pulls/{pr}"` est un endpoint de PR. On rend donc
    `repos/{}/pulls/{}` -- le contenu des champs n'a pas besoin d'être connu,
    seule la **forme** l'est. C'est ce qui permet de reconnaître la forme
    REST sans exiger un endpoint entièrement littéral.
    """
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    if isinstance(node, ast.JoinedStr):
        parts: list[str] = []
        for value in node.values:
            if isinstance(value, ast.Constant) and isinstance(value.value, str):
                parts.append(value.value)
            elif isinstance(value, ast.FormattedValue):
                parts.append("{}")
            else:
                return None
        return "".join(parts)
    return None


def _strip_comment_lines(text: str) -> str:
    """Retire les lignes de commentaire YAML/shell.

    Un canal câblé est une affectation ou un argument ; sa mention dans un
    commentaire explicatif ne câble rien. Sans ce filtre, un commentaire qui
    documente un canal suffirait à faire croire le câblage présent -- c'est
    exactement le faux vert que l'organe doit empêcher.
    """
    return "\n".join(
        line for line in text.splitlines() if not line.lstrip().startswith("#")
    )


def _channel_present(text: str, channel: str) -> bool:
    """Vrai si le canal est réellement câblé dans le texte d'un workflow."""
    if channel == CLI_FILE:
        return re.search(r"--pr-body-file(?![A-Za-z0-9_-])", text) is not None
    if channel == CLI_LITERAL:
        # Ne doit pas matcher --pr-body-file : le tiret suivant est exclu.
        return re.search(r"--pr-body(?![A-Za-z0-9_-])", text) is not None
    if channel.startswith(ENV_CHANNEL_PREFIXES):
        name = channel.split(":", 1)[1]
        if not name or name.startswith("<"):
            return False
        pattern = (
            r"(?<![A-Za-z0-9_])"
            + re.escape(name)
            + r"(?![A-Za-z0-9_])"
            + r"\s*[:=]"
        )
        return re.search(pattern, text) is not None
    # Le script va chercher le body lui-même : aucun workflow ne le câble.
    return channel == API_GH


def _script_invoked(text: str, script: str, via_fast_lane: bool) -> bool:
    """Vrai si le workflow peut atteindre ce script.

    Deux voies, toutes deux constatées et non supposées : l'appel direct (le nom
    de base du script figure dans le workflow) et l'appel par le fast lane
    (`fast_lane.py`), qui ne nomme que le registre. Le fast lane ne compte que
    si le registre cite lui-même le script ; sans cette vérification, tout
    workflow lançant le fast lane serait crédité de câbler tous les gardes.
    """
    if script.rstrip("/").rsplit("/", 1)[-1] in text:
        return True
    return via_fast_lane and "fast_lane.py" in text


def _declared_reason(entry: dict) -> str | None:
    reason = entry.get("uncabled_reason")
    return reason if isinstance(reason, str) and reason.strip() else None


def compare_inventories(
    discovered: dict[str, Consumer],
    reference: dict[str, dict[str, dict]],
    workflow_text: Callable[[str], str | None],
    cabling: Callable[[str, str], list[str]],
) -> tuple[list[Deviation], list[Deviation]]:
    """Compare une découverte déjà faite à `reference`.

    Cœur PUR de `compare` : la lecture du dépôt est faite par l'organe, qui
    passe ici sa découverte et deux lectures (texte d'un workflow, câblages
    d'un script pour un canal). Rend ``(écarts_bloquants, observations)``.
    Les observations sont des faits à rapporter qui ne bloquent pas : un
    câblage **ajouté** ne casse rien, il informe. Un câblage **retiré** est
    bloquant -- c'est le défaut #21552.
    """
    ref = reference
    fatal: list[Deviation] = []
    notes: list[Deviation] = []

    for path in sorted(discovered):
        if path not in ref:
            for channel in discovered[path].sorted_channels():
                fatal.append(
                    Deviation(
                        "UNDECLARED",
                        path,
                        f"consommateur non declare, canal {channel}",
                    )
                )
            continue
        declared_channels = ref[path].get("channels", {})
        for channel in discovered[path].sorted_channels():
            if channel not in declared_channels:
                fatal.append(
                    Deviation(
                        "UNDECLARED_CHANNEL",
                        path,
                        f"canal {channel} consomme mais absent de la reference",
                    )
                )

    for path in sorted(ref):
        if path not in discovered:
            fatal.append(
                Deviation(
                    "VANISHED",
                    path,
                    "declare dans la reference, plus consomme par le code",
                )
            )
            continue
        for channel in sorted(ref[path].get("channels", {})):
            entry = ref[path]["channels"][channel]
            if channel not in discovered[path].channels:
                fatal.append(
                    Deviation(
                        "CHANNEL_DROPPED",
                        path,
                        f"canal {channel} declare mais plus detecte dans le code",
                    )
                )
                continue
            cabled_in = list(entry.get("cabled_in") or [])
            reason = _declared_reason(entry)
            if not cabled_in:
                if reason is None:
                    fatal.append(
                        Deviation(
                            "UNCABLED",
                            path,
                            f"canal {channel} sans cablage et sans motif "
                            "`uncabled_reason`",
                        )
                    )
                continue
            for wf in cabled_in:
                text = workflow_text(wf)
                if text is None:
                    fatal.append(
                        Deviation(
                            "WORKFLOW_MISSING",
                            path,
                            f"canal {channel} : workflow declare {wf} introuvable",
                        )
                    )
                    continue
                if not _channel_present(_strip_comment_lines(text), channel):
                    fatal.append(
                        Deviation(
                            "CABLING_MISSING",
                            path,
                            f"canal {channel} : {wf} ne le cable plus",
                        )
                    )
            added = sorted(set(cabling(path, channel)) - set(cabled_in))
            for wf in added:
                notes.append(
                    Deviation(
                        "CABLING_ADDED",
                        path,
                        f"canal {channel} : {wf} le cable desormais (a declarer)",
                    )
                )

    return fatal, notes


def reference_table(
    discovered: dict[str, Consumer],
    cabling: Callable[[str, str], list[str]],
) -> dict[str, dict[str, dict]]:
    """Dérive la table de référence à partir d'une découverte déjà faite."""
    derived: dict[str, dict[str, dict]] = {}
    for path, consumer in discovered.items():
        channels: dict[str, dict] = {}
        for channel in consumer.sorted_channels():
            channels[channel] = {"cabled_in": cabling(path, channel)}
        derived[path] = {"channels": channels}
    return derived


def render_table_rows(derived: dict[str, dict[str, dict]]) -> str:
    """Table lisible d'un inventaire déjà dérivé."""
    if not derived:
        return "Aucun consommateur de body de PR detecte."
    lines = [
        f"{'script':<58} {'canal':<40} {'cable dans'}",
        "-" * 58 + " " + "-" * 40 + " " + "-" * 11,
    ]
    for path in sorted(derived):
        for channel in sorted(derived[path]["channels"]):
            cabled = derived[path]["channels"][channel]["cabled_in"]
            target = ", ".join(cabled) if cabled else "(aucun)"
            lines.append(f"{path:<58} {channel:<40} {target}")
    return "\n".join(lines)


def reference_literal(derived: dict[str, dict[str, dict]]) -> str:
    """Bloc `REFERENCE` à coller, dérivé d'un inventaire déjà dérivé."""
    body = json.dumps(derived, indent=4, ensure_ascii=True, sort_keys=True)
    return "REFERENCE: dict[str, dict[str, dict]] = " + body
