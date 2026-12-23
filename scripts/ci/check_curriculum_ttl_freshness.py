#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Porte de derive de CURRICULUM.generated.ttl (issue #32111, section 2).

Le probleme
-----------
`CURRICULUM.generated.ttl` est un artefact derive : il est regenere quotidiennement
par `catalog-cron.yml` (step "Export the curriculum graph"), mais il est livre a
`main` par une PR longue duree (`chore/catalog-refresh-pending`). Quand cette PR
n'est pas mergee, le TTL committe sur `main` vierit pendant que le catalogue et
la taxonomie advances -- et un graphe perime repond faux sans le dire.

Aucun organe ne comparait le TTL committe a une generation fraiche. Cet organe
le fait : il regenere dans un fichier temporaire, compare les ensembles de
triplets, et rend STALE avec le nombre de triplets d'ecart.

Mesure fondatrice (2026-12-18, checkout local 54 commits sous origin/main) :
le TTL committe (8668e7b93b04, 11/12) portait 59 143 triplets ; une generation
fraiche depuis le meme catalogue+taxonomie en produit 61 642 -- 7 commits de
taxonomie fusiles depuis (renommages #31809, concepts Compression-06c, coverage
GameTheory SocialChoice). L'artefact committe etait donc deja perime, et rien
ne le signalait.

Champs volatils
---------------
Aucun. Le generateur (`scripts/notebook_tools/generate_curriculum_rdf.py`)
n'emmet que des champs derives du catalogue, de la taxonomie et de
l'inventaire d'interfaces partage avec le cron (#33679) : chemin, titre,
serie, sous-serie,requires_*, duree, statut, difficulte, recherche, prerequis,
concepts, interfaces agentiques. Pas d'horodatage, pas de champ git-derive.
La comparaison de triplets
est donc directe, sans exclusion. Si un champ volatil apparait un jour
(horodatage de validation, ref de commit), il faudra l'exclure ici -- le voir
passer dans le diff STALE est le signal.

Usage :

    python scripts/ci/check_curriculum_ttl_freshness.py
    python scripts/ci/check_curriculum_ttl_freshness.py --json

Code de sortie : 0 si le TTL committe est frais, 1 s'il est perime (STALE, avec
le nombre de triplets d'ecart), **2 si l'etat n'a pas pu etre mesure** (generateur
en echec, TTL absent, parse impossible) -- un refus de mesure n'est pas un vert.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TTL = os.path.join(REPO_ROOT, "CURRICULUM.generated.ttl")
GENERATOR = os.path.join(REPO_ROOT, "scripts", "notebook_tools", "generate_curriculum_rdf.py")
TAXONOMY_DIR = os.path.join(REPO_ROOT, "docs", "curriculum", "taxonomy")
# Meme inventaire d'interfaces que le cron (catalog-cron.yml, step "Export
# the curriculum graph") : la generation fraiche doit porter les memes
# entrees que celle livree, sinon le verdict STALE mesure un decalage
# d'option, pas une derive (#33679).
INTERFACES = os.path.join(
    REPO_ROOT, "scripts", "notebook_tools", "agent_interfaces.json"
)


def regenerate_ttl(temp_path: str) -> tuple[int, str]:
    """Lance le generateur dans `temp_path`. Retourne (exit_code, stderr).

    Le generateur valide le graphe par SHACL et refuse d'ecrire si la validation
    echoue (exit 1 + rapport sur stderr). Un tel echec est un refus de mesure,
    pas un TTL perime : on le remonte tel quel.
    """
    proc = subprocess.run(
        [
            sys.executable, GENERATOR,
            "--output", temp_path,
            "--taxonomy-dir", TAXONOMY_DIR,
            "--interfaces", INTERFACES,
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        cwd=REPO_ROOT,
        timeout=300,
    )
    return proc.returncode, proc.stderr


def parse_triplets(path: str) -> set:
    """Parse un TTL en ensemble de triplets rdflib. Leve sur parse impossible."""
    import rdflib
    g = rdflib.Graph()
    g.parse(path, format="turtle")
    return set(g)


def compare(committed_path: str, fresh_path: str) -> dict:
    """Compare les deux artefacts. Retourne un dict de verdict.

    Fast path : si les octets sont identiques, les triplets le sont aussi
    (serialisation rdflib deterministe) -- on evite le parse couteux.
    """
    with open(committed_path, "rb") as f:
        committed_bytes = f.read()
    with open(fresh_path, "rb") as f:
        fresh_bytes = f.read()

    byte_identical = committed_bytes == fresh_bytes
    result: dict = {"byte_identical": byte_identical}

    if byte_identical:
        result["verdict"] = "FRESH"
        return result

    # Octets differents : comparaison de triplets (autoritative).
    committed_set = parse_triplets(committed_path)
    fresh_set = parse_triplets(fresh_path)

    only_committed = committed_set - fresh_set
    only_fresh = fresh_set - committed_set
    intersection = committed_set & fresh_set

    result["verdict"] = "STALE" if (only_committed or only_fresh) else "FRESH"
    result["committed_triples"] = len(committed_set)
    result["fresh_triples"] = len(fresh_set)
    result["only_in_committed"] = len(only_committed)
    result["only_in_fresh"] = len(only_fresh)
    result["intersection"] = len(intersection)
    return result


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Porte de derive de CURRICULUM.generated.ttl (#32111 section 2)."
    )
    parser.add_argument("--json", action="store_true", help="Sortie JSON machine.")
    args = parser.parse_args()

    # Precondition : le TTL committe existe.
    if not os.path.isfile(TTL):
        msg = f"CURRICULUM.generated.ttl absent de {REPO_ROOT}"
        if args.json:
            print(json.dumps({"verdict": "UNMEASURABLE", "reason": msg}))
        else:
            print(f"ERREUR : {msg}", file=sys.stderr)
        return 2

    # Generation fraiche dans un fichier temporaire.
    fd, temp_path = tempfile.mkstemp(suffix=".ttl", prefix="curriculum_fresh_")
    os.close(fd)
    try:
        gen_rc, gen_stderr = regenerate_ttl(temp_path)
        if gen_rc != 0:
            msg = f"generateur en echec (exit {gen_rc}) : {gen_stderr.strip()[:500]}"
            if args.json:
                print(json.dumps({"verdict": "UNMEASURABLE", "reason": msg,
                                  "generator_exit": gen_rc}))
            else:
                print(f"ERREUR : {msg}", file=sys.stderr)
            return 2

        if not os.path.isfile(temp_path) or os.path.getsize(temp_path) == 0:
            msg = "generateur en exit 0 mais fichier temp absent ou vide"
            if args.json:
                print(json.dumps({"verdict": "UNMEASURABLE", "reason": msg}))
            else:
                print(f"ERREUR : {msg}", file=sys.stderr)
            return 2

        result = compare(TTL, temp_path)
        result["generator_exit"] = gen_rc

        if args.json:
            print(json.dumps(result, ensure_ascii=False))
        else:
            verdict = result["verdict"]
            if verdict == "FRESH":
                print("FRESH : le TTL committe est aligne sur une generation fraiche.")
            else:
                print(
                    f"STALE : le TTL committe ({result['committed_triples']} triplets) "
                    f"differre d'une generation fraiche ({result['fresh_triples']} triplets) : "
                    f"{result['only_in_committed']} triplets seulement dans le committe, "
                    f"{result['only_in_fresh']} seulement dans la generation fraiche."
                )
                print("Le catalogue ou la taxonomie a advances sans que le TTL soit regenere.")
                print("Remede : laisser catalog-cron.yml livrer le TTL via la PR permanente.")

        return 0 if result["verdict"] == "FRESH" else 1

    except Exception as exc:
        msg = f"mesure impossible : {exc}"
        if args.json:
            print(json.dumps({"verdict": "UNMEASURABLE", "reason": msg}))
        else:
            print(f"ERREUR : {msg}", file=sys.stderr)
        return 2
    finally:
        if os.path.exists(temp_path):
            os.unlink(temp_path)


if __name__ == "__main__":
    sys.exit(main())