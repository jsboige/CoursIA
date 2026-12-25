"""Contrat de capacite au catalogue (#30992) : schéma, validation, rattachement.

Un contrat de capacite est attache a la CAPACITE (pas au service ni au carnet) :
il declare, pour une capacite du corpus, ses preconditions et entrees typées,
son cout, ses effets (attendus et de bord), ses invariants garantis avec leurs
temoins, ses etats d'echec (code + message) et ses permissions / reprise /
idempotence. C'est ce qui permet a un agent de decider, depuis le catalogue
seul, si la capacite s'applique, ce qu'elle coute, ce qu'elle change et comment
elle echoue.

Le fichier de schéma est ``docs/curriculum/capability-contract.schema.json``
(JSON Schema draft 2020-12, ``additionalProperties: false``, tous les groupes
obligatoires). Ce module est le VALIDATEUR : il n'importe pas ``jsonschema``
(dependance absente de la ligne ``pip install`` du cron de catalogue), il
rejoue les regles du schéma en stdlib.

Deux politiques d'echec, deliberees :

* :func:`load_contracts` est FAIL-CLOSED — il leve ``ValueError`` des qu'une
  entree est incomplete. C'est la porte de validation (CLI ``--check``, tests,
  commande de couverture) : une entree incomplete est REFUSEE.
* :func:`load_contracts_lenient` est FAIL-OUVERTE — elle ne renvoie que les
  entrees VALIDES et saute les incomplettes (registre absent ou malforme ->
  liste vide). C'est la voie du generateur : le catalogue ne doit JAMAIS
  echouer sur le registre des contrats (meme convention que le registre des
  roles pedagogiques, ``registre absent ou malforme -> dict vide``).
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any

# Racine du depot : ce module vit dans scripts/notebook_tools/.
REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_CONTRACTS_PATH = REPO_ROOT / "docs" / "notebook-metadata" / "capability-contracts.json"

# Modeles, alignes sur le schéma.
ID_PATTERN = re.compile(r"^[a-z0-9]+([._-][a-z0-9]+)*$")
NB_PATH_PATTERN = re.compile(r"^[^/]+(/[^/]+)*\.ipynb$")

# Les six groupes de champs obligatoires (+ schema/id/capability/exposes).
# `exposes_ancien` est optionnel : les anciens chemins d'un carnet renomme,
# acceptes par la mesure de couverture jusqu'a la prochaine regeneration du
# catalogue genere (qui porte encore l'ancien nom).
REQUIRED_TOP_LEVEL = (
    "schema", "id", "capability", "exposes",
    "preconditions", "inputs", "cost", "effects", "invariants", "failures",
    "permissions",
)
OPTIONAL_TOP_LEVEL = ("exposes_ancien",)
INPUT_FIELDS = ("name", "type")
COST_DIMENSIONS = ("time_bound_seconds", "memory", "credits", "calls")

# Cles autorisees par niveau — portee des `additionalProperties: false` du
# schema : le validateur rejette tout champ hors de ces ensembles, comme
# jsonschema le ferait.
ROOT_KEYS = frozenset(REQUIRED_TOP_LEVEL) | frozenset(OPTIONAL_TOP_LEVEL)
COST_KEYS = frozenset(COST_DIMENSIONS)
EFFECT_KEYS = frozenset({"expected", "side_effects"})
INPUT_KEYS = frozenset({"name", "type", "required", "description", "bounds"})
PERMISSION_KEYS = frozenset({"idempotent", "recovery", "permissions"})


def validate_contract(contract: Any) -> list[str]:
    """Valide une entree de contrat. Renvoie la liste des manques (vide = valide).

    Rejoue en stdlib les regles du schéma : presence des groupes obligatoires,
    types minimaux, au moins une dimension de cout, et la forme des sous-objets
    (entree typée, invariant + temoin, etat d'echec code + message).
    """
    if not isinstance(contract, dict):
        return ["le contrat doit etre un objet JSON"]

    problems: list[str] = []
    unknown_top = [k for k in contract if k not in ROOT_KEYS]
    if unknown_top:
        problems.append("champs inconnus en racine : " + ", ".join(sorted(unknown_top)))
    if contract.get("schema") != 1:
        problems.append("schema doit valoir 1")

    cid = contract.get("id")
    if not isinstance(cid, str) or not ID_PATTERN.match(cid):
        problems.append("id absent ou hors format (minuscules, tirets/chamailles/points)")

    capability = contract.get("capability")
    if not isinstance(capability, str) or not capability.strip():
        problems.append("capability absent ou vide")

    exposes = contract.get("exposes")
    if not isinstance(exposes, list) or not exposes:
        problems.append("exposes absent ou vide (chemins de carnets qui l'exposent)")
    else:
        if not all(isinstance(p, str) and NB_PATH_PATTERN.match(p) for p in exposes):
            problems.append("exposes : chaque element doit etre un chemin de carnet du catalogue")
        if all(isinstance(p, str) for p in exposes) and len(set(exposes)) != len(exposes):
            problems.append("exposes : doublons (uniqueItems) — chaque chemin une fois")
    ancien = contract.get("exposes_ancien")
    if ancien is not None:
        if not isinstance(ancien, list) or not ancien:
            problems.append("exposes_ancien present mais vide (liste d'anciens chemins)")
        else:
            if not all(isinstance(p, str) and NB_PATH_PATTERN.match(p) for p in ancien):
                problems.append("exposes_ancien : chaque element doit etre un chemin de carnet")
            if all(isinstance(p, str) for p in ancien) and len(set(ancien)) != len(ancien):
                problems.append("exposes_ancien : doublons (uniqueItems)")
            if isinstance(exposes, list) and all(isinstance(p, str) for p in ancien):
                if set(ancien) & set(exposes):
                    problems.append("exposes_ancien : un ancien chemin ne doit pas etre aussi dans exposes")

    preconditions = contract.get("preconditions")
    if not isinstance(preconditions, list):
        problems.append("preconditions absent (liste de ce qui doit etre vrai avant)")

    inputs = contract.get("inputs")
    if not isinstance(inputs, list) or not inputs:
        problems.append("inputs absent ou vide (entrees typées)")
    else:
        for i, inp in enumerate(inputs):
            if not isinstance(inp, dict):
                problems.append(f"inputs[{i}] : objet attendu")
                continue
            unknown_inp = [k for k in inp if k not in INPUT_KEYS]
            if unknown_inp:
                problems.append(f"inputs[{i}] : champ(s) inconnu(s) : " + ", ".join(sorted(unknown_inp)))
            for field in INPUT_FIELDS:
                if not isinstance(inp.get(field), str) or not inp.get(field):
                    problems.append(f"inputs[{i}].{field} absent (chaine non vide)")
            if not isinstance(inp.get("required"), bool):
                problems.append(f"inputs[{i}].required absent (bool)")

    cost = contract.get("cost")
    if not isinstance(cost, dict):
        problems.append("cost absent (objet)")
    else:
        unknown_cost = [k for k in cost if k not in COST_KEYS]
        if unknown_cost:
            problems.append("cost : champ(s) inconnu(s) : " + ", ".join(sorted(unknown_cost)))
        if not any(dim in cost for dim in COST_DIMENSIONS):
            problems.append("cost : aucune dimension declaree (time_bound_seconds/memory/credits/calls)")

    effects = contract.get("effects")
    if not isinstance(effects, dict):
        problems.append("effects absent (objet expected + side_effects)")
    else:
        unknown_effects = [k for k in effects if k not in EFFECT_KEYS]
        if unknown_effects:
            problems.append("effects : champ(s) inconnu(s) : " + ", ".join(sorted(unknown_effects)))
        if not isinstance(effects.get("expected"), list) or not effects.get("expected"):
            problems.append("effects.expected absent ou vide")
        if not isinstance(effects.get("side_effects"), list):
            problems.append("effects.side_effects absent (liste, vide si aucun)")

    invariants = contract.get("invariants")
    if not isinstance(invariants, list) or not invariants:
        problems.append("invariants absent ou vide (invariant + temoin)")
    else:
        for i, inv in enumerate(invariants):
            ok = (
                isinstance(inv, dict)
                and isinstance(inv.get("statement"), str) and inv.get("statement")
                and isinstance(inv.get("witness"), str) and inv.get("witness")
            )
            if not ok:
                problems.append(f"invariants[{i}] : statement + witness requis")

    failures = contract.get("failures")
    if not isinstance(failures, list) or not failures:
        problems.append("failures absent ou vide (etat d'echec code + message)")
    else:
        for i, fail in enumerate(failures):
            ok = (
                isinstance(fail, dict)
                and ("code" in fail)
                and isinstance(fail.get("message"), str) and fail.get("message")
            )
            if not ok:
                problems.append(f"failures[{i}] : code + message requis")

    permissions = contract.get("permissions")
    if not isinstance(permissions, dict):
        problems.append("permissions absent (objet idempotent + recovery)")
    else:
        unknown_perm = [k for k in permissions if k not in PERMISSION_KEYS]
        if unknown_perm:
            problems.append("permissions : champ(s) inconnu(s) : " + ", ".join(sorted(unknown_perm)))
        if not isinstance(permissions.get("idempotent"), bool):
            problems.append("permissions.idempotent absent (bool)")
        if not isinstance(permissions.get("recovery"), str) or not permissions.get("recovery"):
            problems.append("permissions.recovery absent (modalite de reprise)")
        if "permissions" in permissions and not isinstance(permissions["permissions"], list):
            problems.append("permissions.permissions doit etre une liste de chaines")

    return problems


def load_contracts(registry_path: Path | str = DEFAULT_CONTRACTS_PATH) -> list[dict]:
    """Charge le registre et REFUSE toute entree incomplete (fail-close).

    Leve ``ValueError`` des qu'une entree est incomplete : c'est la porte de
    validation. Un registre absent est egalement une erreur.
    """
    path = Path(registry_path)
    if not path.is_file():
        raise ValueError(f"registre des contrats de capacite absent : {path}")
    doc = json.loads(path.read_text(encoding="utf-8"))
    contracts = doc.get("contracts", [])
    if not isinstance(contracts, list):
        raise ValueError("registre : le champ 'contracts' doit etre une liste")
    problems_all: list[str] = []
    for i, contract in enumerate(contracts):
        for problem in validate_contract(contract):
            problems_all.append(f"[{i}] {contract.get('id', '?') if isinstance(contract, dict) else '?'} : {problem}")
    if problems_all:
        raise ValueError("contrats de capacite incomplets :\n  " + "\n  ".join(problems_all))
    return contracts


# Cache du registre en voie fail-ouverte, cle (chemin, mtime). Le generateur
# appelle contracts_for_entry() pour CHAQUE entree du catalogue (~2252 par
# generation) : sans cache, le registre y serait relu, reparse et revalide a
# chaque entree. Le mtime comme cle rend le cache correct : un registre modifie
# entre deux appels est recharge, un registre stable ne l'est qu'une fois.
_LENIENT_CACHE: dict[str, tuple[float, list[dict]]] = {}


def load_contracts_lenient(registry_path: Path | str = DEFAULT_CONTRACTS_PATH) -> list[dict]:
    """Voie du generateur : renvoie les contrats VALIDES, saute les incomplettes.

    Registre absent ou malforme -> liste vide. Le catalogue ne doit jamais
    echouer sur le registre des contrats (meme convention que le registre des
    roles pedagogiques). Les entrees incomplettes sont deja refusees en amont
    par ``load_contracts`` (CLI ``--check``, tests, couverture).

    Le resultat est cache par (chemin, mtime) : le generateur appelle cette voie
    une fois par entree du catalogue, le registre n'est relu que s'il a change.
    """
    path = Path(registry_path)
    try:
        mtime = path.stat().st_mtime
    except OSError:
        return []  # registre absent -> liste vide (fail-ouvert)
    cached = _LENIENT_CACHE.get(str(path))
    if cached is not None and cached[0] == mtime:
        return cached[1]
    try:
        doc = json.loads(path.read_text(encoding="utf-8"))
        contracts = doc.get("contracts", [])
    except (OSError, json.JSONDecodeError):
        return []
    if not isinstance(contracts, list):
        return []
    result = [c for c in contracts if isinstance(c, dict) and not validate_contract(c)]
    _LENIENT_CACHE[str(path)] = (mtime, result)
    return result


def contracts_for_entry(rel_path: str) -> list[dict]:
    """Contrats (complets) qui exposent le carnet ``rel_path``.

    Consomme par ``analyze_notebook`` du generateur : une entree du catalogue
    porte la liste des contrats de capacite complets qui l'exposent (vide si
    aucune). Voie fail-ouverte.
    """
    norm = rel_path.replace("\\", "/")
    return [c for c in load_contracts_lenient() if norm in c.get("exposes", [])]


def main(argv: list[str] | None = None) -> int:
    """CLI : ``--check`` (valide toutes les entrees) ou ``--entry CHEMIN``."""
    parser = argparse.ArgumentParser(
        prog="capability_contract.py",
        description="Valide le registre des contrats de capacite ; une entree incomplete est refusee.",
    )
    parser.add_argument("--registry", default=str(DEFAULT_CONTRACTS_PATH),
                        help="chemin du registre des contrats (defaut : docs/notebook-metadata/capability-contracts.json)")
    parser.add_argument("--check", action="store_true",
                        help="valide toutes les entrees (defaut si ni --check ni --entry)")
    parser.add_argument("--entry", metavar="CHEMIN",
                        help="affiche les contrats complets qui exposent ce carnet")
    args = parser.parse_args(argv)

    if args.entry:
        found = contracts_for_entry(args.entry)
        print(json.dumps(found, ensure_ascii=False, indent=2))
        return 0

    try:
        contracts = load_contracts(args.registry)
    except ValueError as exc:
        lines = str(exc).splitlines()
        print("REFUSE : " + lines[0], file=sys.stderr)
        for line in lines[1:]:
            print("  " + line, file=sys.stderr)
        return 1
    print(f"OK : {len(contracts)} contrat(s) de capacite complet(s) sur {args.registry}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
