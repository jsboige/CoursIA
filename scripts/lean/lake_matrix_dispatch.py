#!/usr/bin/env python3
"""Dispatch des lakes Lean vers la matrice CI (#13751, sous-item workflows).

Consomme le manifeste ``scripts/lean/ci_lakes.json`` et la liste des
fichiers changes d'un evenement push/pull_request, et rend l'ensemble
``include`` de la matrice a executer :

  - un fichier qui matche les ``paths`` d'un lake -> ce lake ;
  - un fichier de GATE_SELF_COVER (le workflow lui-meme, le reusable
    lean-build.yml, le composite, ce script, le manifeste) -> TOUS les
    lakes : un changement du gate doit lancer le gate (lecon #8712 --
    les workflows definissant la CI sont les seuls fichiers qu'elle ne
    verifiait jamais ; la forme matricielle herite de l'obligation),
    SAUF une jambe explicitement suspendue que le diff ne touche pas
    (cle ``ci-leg`` du manifeste, voir plus bas) ;
  - une cle ``lake-cache`` du manifeste qui ne vaut pas exactement la
    chaine ``"true"`` -> REFUS (sortie 2, avant toute matrice) : la
    politique de quota #27727 se lit sur une valeur exacte, jamais sur
    une approximation (voir plus bas).

Sortie : JSON ``{"any": bool, "include": [entrees de manifeste]}`` sur
stdout, ou ecriture directe du fichier outputs GitHub via
``--outputs-file`` (cles ``any`` et ``lake-set``). Pur et testable :
aucun acces reseau, aucun appel gh, fnmatch uniquement.
"""

from __future__ import annotations

import argparse
import fnmatch
import json
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_MANIFEST = REPO_ROOT / "scripts" / "lean" / "ci_lakes.json"

# Un changement du gate lance le gate pour TOUS les lakes du manifeste
# (self-cover, lecon #8712 : le dispatcher supprime `lean-<lake>.yml`
# de la liste -- c'est ce fichier qui le remplace).
GATE_SELF_COVER = [
    ".github/workflows/lean-ci-matrix.yml",
    ".github/workflows/lean-build.yml",
    ".github/actions/lean-build/action.yml",
    # Jambe B.3 matricielle (#17336) : le composite d'axiomes et le script
    # partage qu'il invoque sont des fichiers du gate -- un changement de la
    # regle d'axiomes doit relancer le gate (meme lecon #8712).
    ".github/actions/lean-axiom/action.yml",
    "scripts/lean/axiom_check_step.py",
    "scripts/lean/ci_lakes.json",
    "scripts/lean/lake_matrix_dispatch.py",
    # Le lecteur de fichiers modifies EST la detection : un changement
    # de la detection change la liste des lakes battus (#22065).
    "scripts/lean/lean_matrix_changed_files.py",
    "scripts/ci/check_lake_matrix_paths.py",
]


# --------------------------------------------------------------------------
# Suspension d'une jambe CI (#28095, tracker #29362)
# --------------------------------------------------------------------------
#
# Un lac dont la construction depend d'une dependance amont plus lourde
# que le plafond du runner peut suspendre SA JAMBE : la cle
# ``"ci-leg": "suspended-until-cached"`` sur son entree de manifeste
# declare que ce lac n'est pas declenche quand le gate se re-declenche
# lui-meme.
#
# PERIMETRE STRICT (decision du coordinateur, 29/11) : la suspension ne
# joue QUE dans le deploiement self-cover -- celui que declenchent les
# fichiers du gate (workflow, composite, ce script, manifeste). Une PR
# qui touche le lac (`differential_lean/**`, son lakefile) garde sa
# jambe : le red que le lac produit alors reste un red honnete, et la
# jambe suspendue n'est jamais remplacee par un `continue-on-error`.
#
# Le lac reste DECLARE au manifeste : `undeclared_lakes()` continue de le
# voir, et une PR qui touche sa racine n'est jamais signalee comme "lake
# non declare" -- ce serait un rouge de fausse cause.
#
# LA SUSPENSION NOMME SON TRACKER (fail-CLOSED) : la cle
# ``"ci-leg-tracker": "#29362"`` dit quelle issue porte la levee. Une
# suspension sans tracker est une jambe que plus personne ne reveillera :
# le dispatcher la REFUSE (sortie 2, avant toute matrice) plutot que de
# sauter un lac en silence -- ni jambe relancee a 300 min, ni trou muet.

SUSPENDED_LEG_KEY = "ci-leg"
SUSPENDED_LEG_VALUE = "suspended-until-cached"
SUSPENDED_LEG_TRACKER_KEY = "ci-leg-tracker"


def leg_suspended(entry: dict) -> bool:
    """La jambe CI de ce lac est-elle declaree suspendue au manifeste ?"""
    return str(entry.get(SUSPENDED_LEG_KEY) or "") == SUSPENDED_LEG_VALUE


def leg_tracker(entry: dict) -> str:
    """L'issue qui porte la levee de la suspension (vide si absente)."""
    return str(entry.get(SUSPENDED_LEG_TRACKER_KEY) or "").strip()


def untracked_suspensions(manifest: dict) -> list[str]:
    """Lacs dont la suspension ne nomme pas un tracker ``#<numero>``."""
    return [str(e.get("lake") or "?")
            for e in manifest.get("lakes") or []
            if leg_suspended(e)
            and not re.fullmatch(r"#\d+", leg_tracker(e))]


# --------------------------------------------------------------------------
# Politique de quota du cache Actions (#27727)
# --------------------------------------------------------------------------
#
# Le quota Actions (10 Go) est plus petit que l'ensemble de travail des
# lacs : a l'echelle du quota, la purge LRU de GitHub evicte des archives
# encore utilisees, et chaque eviction se paie en `Cache not found` puis
# en reconstruction a froid (mesure fondatrice sur l'issue #27727).
#
# La cle ``"lake-cache": "true"`` declare donc, lac par lac, quels lacs
# demandent leur archive ``.lake`` au cache Actions. Sans la cle, le lac
# ne la demande ni ne l'ecrit : la restauration est sautee dans le
# composite ``lean-build`` et la sauvegarde dans le job appelant. La cle
# passe telle quelle dans la matrice -- l'entree du manifeste est rendue
# entiere -- sous ``matrix.lake-cache``.
#
# LA VALEUR EST EXACTE (fail-CLOSED) : le composite ne restaure que sur
# la chaine ``"true"``. Une valeur approximative (``"True"``, un booleen,
# ``"yes"``, ``"false"``) serait un lac declare en cache puis jamais
# servi, sans qu'aucun rouge ne le signale. Le dispatcher la REFUSE
# (sortie 2, avant toute matrice) plutot que de lancer un run qui ne
# mesure pas ce qu'il pretend mesurer.

LAKE_CACHE_KEY = "lake-cache"
LAKE_CACHE_VALUE = "true"


def lake_cached(entry: dict) -> bool:
    """Ce lac demande-t-il son archive ``.lake`` au cache Actions ?"""
    return entry.get(LAKE_CACHE_KEY) == LAKE_CACHE_VALUE


def invalid_cache_flags(manifest: dict) -> list[str]:
    """Lacs dont la cle ``lake-cache`` ne vaut pas exactement ``"true"``."""
    return [str(e.get("lake") or "?")
            for e in manifest.get("lakes") or []
            if LAKE_CACHE_KEY in e and not lake_cached(e)]


def lake_touched(entry: dict, changed: list[str]) -> bool:
    """Le diff touche-t-il ce lac ? (un de ses ``paths`` matche un fichier)"""
    for pattern in entry.get("paths") or []:
        if any(fnmatch.fnmatch(f, pattern) for f in changed):
            return True
    return False


def changed_lakes(changed: list[str], manifest: dict) -> list[dict]:
    untracked = untracked_suspensions(manifest)
    if untracked:
        raise ValueError(
            "suspension de jambe sans tracker valide "
            f"({SUSPENDED_LEG_TRACKER_KEY} attendu, forme #<numero>) : "
            + ", ".join(untracked))
    bad_cache_flags = invalid_cache_flags(manifest)
    if bad_cache_flags:
        raise ValueError(
            f"cle {LAKE_CACHE_KEY} invalide "
            f"(valeur attendue : la chaine \"{LAKE_CACHE_VALUE}\") : "
            + ", ".join(bad_cache_flags))
    lakes = manifest["lakes"]
    if any(f in GATE_SELF_COVER for f in changed):
        # Self-cover : TOUS les lakes du manifeste -- SAUF une jambe
        # explicitement suspendue que le diff ne touche pas (#28095).
        return [e for e in lakes
                if not (leg_suspended(e) and not lake_touched(e, changed))]
    selected: dict[str, dict] = {}
    for entry in lakes:
        if lake_touched(entry, changed):
            selected[entry["lake"]] = entry
    # Ordre stable = ordre du manifeste (determinisme des check-runs).
    return [e for e in lakes if e["lake"] in selected]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST)
    ap.add_argument("--changed-file", type=Path, default=None,
                    help="fichier contenant un chemin change par ligne "
                         "(defaut : stdin)")
    ap.add_argument("--outputs-file", type=Path, default=None,
                    help="ecrire les outputs GitHub (any, lake-set) dans "
                         "ce fichier au lieu du JSON stdout")
    args = ap.parse_args(argv)

    manifest = json.loads(args.manifest.read_text(encoding="utf-8"))
    if args.changed_file is not None:
        changed = [l.strip() for l in
                   args.changed_file.read_text(encoding="utf-8").splitlines()
                   if l.strip()]
    else:
        changed = [l.strip() for l in sys.stdin if l.strip()]

    try:
        include = changed_lakes(changed, manifest)
    except ValueError as exc:
        print(f"lake-matrix REFUSE : {exc}", file=sys.stderr)
        return 2
    result = {"any": bool(include), "include": include}

    if args.outputs_file is not None:
        lines = [
            f"any={'true' if result['any'] else 'false'}",
            "lake-set=" + json.dumps({"include": include}, separators=(",", ":")),
        ]
        args.outputs_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
    else:
        json.dump(result, sys.stdout, indent=1, ensure_ascii=False)
        sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
