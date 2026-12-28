#!/usr/bin/env python3
"""Lire la cible Rust documentée de chaque bibliothèque du corpus (#32251, tranche 2).

Le registre ``rust_crate_map.d/`` porte un fichier YAML par bibliothèque. Il
reprend les lignes qualifiées de ``docs/reference/rust-ecosystem-map.md``
(#32250) sous une forme qu'un organe peut lire : cible, version, amorce, preuve.
Une bibliothèque sans fichier reste « à qualifier » : aucune crate n'est devinée.

    python scripts/notebook_tools/rust_crate_map.py --check      # forme des entrées
    python scripts/notebook_tools/rust_crate_map.py --preuves    # l'amorce est-elle dans la preuve citée ?
    python scripts/notebook_tools/rust_crate_map.py --coverage   # part du recensement couverte

``--check`` ne lit que le registre et ``docs/reference/`` : il marche dans un
clone clairsemé. ``--preuves`` et ``--coverage`` lisent ``MyIA.AI.Notebooks/``.
Codes de sortie : 0 conforme, 1 défaut ou corpus absent.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
REGISTRY = Path(__file__).with_name("rust_crate_map.d")
#: Cibles qui portent du code Rust, donc une preuve exécutée.
WITH_PROOF = {"crate", "pont", "réécriture"}
KINDS = WITH_PROOF | {"sans objet", "hors périmètre"}
#: Côté d'une bibliothèque -> champ du recensement qui la compte.
SIDES = {"python": "third_party", "csharp": "nuget"}
DOC = r"docs/reference/[A-Za-z0-9_.-]+\.md"
SOURCE = re.compile(rf"(?:https://github\.com/jsboige/CoursIA/issues/32250#issuecomment-\d+|{DOC}(?:#[A-Za-z0-9_-]+)?)\Z")
PROOF = re.compile(rf"(?:MyIA\.AI\.Notebooks/[^\s#]+-Rust\.ipynb|{DOC}#[A-Za-z0-9_-]+)\Z")
VERSION = re.compile(r"\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?\Z")
CRATE = re.compile(r"[A-Za-z0-9_-]+\Z")


class UniqueLoader(yaml.SafeLoader):
    """Chargeur YAML qui refuse une clé répétée au lieu de garder la dernière."""


def _mapping(loader, node, deep=False):
    result = {}
    for key_node, value_node in node.value:
        key = loader.construct_object(key_node, deep=deep)
        if not isinstance(key, str) or key in result:
            raise ValueError(f"clé YAML invalide ou répétée : {key!r}")
        result[key] = loader.construct_object(value_node, deep=deep)
    return result


UniqueLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, _mapping)


def _text(value):
    return isinstance(value, str) and bool(value.strip())


def _validate_target(target):
    if not isinstance(target, dict):
        return ["cible non objet"]
    kind = target.get("type")
    if not isinstance(kind, str) or kind not in KINDS:
        return [f"type de cible invalide : {kind!r}"]
    fields = {"type", "description", "amorce", "source"}
    if kind in WITH_PROOF:
        fields.add("preuve")
    if kind == "crate":
        fields |= {"crate", "version"}
    errors = [f"champ de cible inconnu : {name}" for name in sorted(set(target) - fields, key=str)]
    errors += [f"{name} vide ou absent" for name in sorted(fields) if not _text(target.get(name))]
    if errors:
        return errors
    for name, pattern in (("source", SOURCE), ("preuve", PROOF), ("version", VERSION), ("crate", CRATE)):
        if name in fields and not pattern.fullmatch(target[name]):
            errors.append(f"{name} invalide : {target[name]}")
    for name in ("source", "preuve"):
        value = target.get(name, "")
        if value.startswith("docs/") and not (ROOT / value.split("#")[0]).is_file():
            errors.append(f"document absent : {value}")
    return errors


def validate(entry):
    """Retourner les erreurs de forme d'une entrée, sans supposer ses types."""
    if not isinstance(entry, dict):
        return ["entrée non objet"]
    required = {"bibliotheque", "cote", "cibles"}
    errors = [f"champ inconnu : {name}" for name in sorted(set(entry) - required - {"note"}, key=str)]
    if not _text(entry.get("bibliotheque")):
        errors.append("bibliotheque vide ou absente")
    if entry.get("cote") not in tuple(SIDES):
        errors.append(f"cote invalide : {entry.get('cote')!r}")
    if "note" in entry and not _text(entry["note"]):
        errors.append("note vide")
    targets = entry.get("cibles")
    if not isinstance(targets, list) or not targets:
        return errors + ["cibles absentes"]
    for target in targets:
        errors += _validate_target(target)
    return errors


def load(directory=REGISTRY):
    """Charger toutes les entrées, ou lever ValueError au moindre défaut."""
    directory = Path(directory)
    if not (directory / "_schema.yaml").is_file():
        raise ValueError(f"registre ou schéma absent : {directory}")
    entries, findings = {}, []
    for path in sorted(p for p in directory.glob("*.yaml") if not p.name.startswith("_")):
        try:
            data = yaml.load(path.read_text(encoding="utf-8"), Loader=UniqueLoader)
        except (OSError, UnicodeError, yaml.YAMLError, ValueError, TypeError) as exc:
            findings.append(f"{path.name} : {exc}")
            continue
        errors = validate(data)
        if not errors and data["bibliotheque"] in entries:
            errors = [f"bibliothèque répétée : {data['bibliotheque']}"]
        if errors:
            findings += [f"{path.name} : {error}" for error in errors]
        else:
            entries[data["bibliotheque"]] = data
    if findings:
        raise ValueError("\n".join(findings))
    if not entries:
        raise ValueError(f"registre vide : {directory}")
    return entries


def _proof_lines(proof, root):
    """Lignes de code de la preuve : cellules sans erreur d'un carnet, ou section d'un document."""
    path, _, anchor = proof.partition("#")
    text = (root / path).read_text(encoding="utf-8")
    if anchor:
        section = re.search(rf"^## {re.escape(anchor)}\s*$(.*?)(?=^## |\Z)", text, re.M | re.S)
        if section is None:
            raise ValueError(f"section absente : {proof}")
        text = section.group(1)
    else:
        text = "\n".join("".join(cell["source"]) for cell in json.loads(text)["cells"]
                         if cell["cell_type"] == "code"
                         and not any(out.get("output_type") == "error" for out in cell["outputs"]))
    return {line.strip() for line in text.splitlines()}


def proof_errors(entries, root=ROOT):
    """Amorces dont une ligne ne figure pas, telle quelle, dans la preuve citée."""
    errors, cache = [], {}
    for name, entry in entries.items():
        for target in entry["cibles"]:
            proof = target.get("preuve")
            if proof is None:
                continue
            if proof not in cache:
                try:
                    cache[proof] = _proof_lines(proof, Path(root))
                except (OSError, ValueError, KeyError) as exc:
                    cache[proof] = None
                    errors.append(f"{name} : preuve illisible : {exc}")
            if cache[proof] is not None:
                errors += [f"{name} : amorce absente de {proof} : {line.strip()}"
                           for line in target["amorce"].splitlines() if line.strip() not in cache[proof]]
    return errors


def census_counts():
    """Nombre de carnets par (nom, côté), d'après ``rust_ecosystem_census.py``."""
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import rust_ecosystem_census as census

    if not census.NOTEBOOKS_ROOT.is_dir():
        raise ValueError("corpus MyIA.AI.Notebooks absent")
    counts = Counter()
    for stats in census.census(census.iter_notebooks()).values():
        for side, field in SIDES.items():
            for name, number in getattr(stats, field).items():
                counts[name, side] += number
    if not counts:
        raise ValueError("recensement vide")
    return counts


def coverage_lines(entries, counts):
    """Rapport de couverture : entrées connues, noms disparus, noms à qualifier."""
    keys = {(name, entry["cote"]) for name, entry in entries.items()}
    known = keys & set(counts)
    yield (f"Couverture : {len(known)}/{len(counts)} bibliothèques, "
           f"{sum(counts[key] for key in known)}/{sum(counts.values())} emplois")
    for name, side in sorted(keys - set(counts)):
        yield f"hors recensement : {name} ({side})"
    for name, side in sorted(set(counts) - keys, key=lambda key: (-counts[key], key)):
        yield f"à qualifier : {name} ({side}) : {counts[name, side]}"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true", help="contrôler la forme du registre")
    group.add_argument("--preuves", action="store_true", help="retrouver chaque amorce dans la preuve citée")
    group.add_argument("--coverage", action="store_true", help="comparer au recensement du corpus")
    args = parser.parse_args(argv)
    try:
        entries = load()
        if args.coverage:
            print(*coverage_lines(entries, census_counts()), sep="\n")
            return 0
        if args.preuves:
            errors = proof_errors(entries)
            if errors:
                raise ValueError("\n".join(errors))
        targets = sum(len(entry["cibles"]) for entry in entries.values())
        print(f"Registre valide : {len(entries)} bibliothèques, {targets} cibles"
              + (", chaque amorce retrouvée dans sa preuve" if args.preuves else ""))
        return 0
    except (ValueError, OSError) as exc:
        print(exc, file=sys.stderr)
        return 1


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(encoding="utf-8")
    sys.exit(main())
