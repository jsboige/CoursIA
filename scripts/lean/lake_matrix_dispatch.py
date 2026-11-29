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
    (cle ``ci-leg`` du manifeste, voir plus bas).

Sortie : JSON ``{"any": bool, "include": [entrees de manifeste]}`` sur
stdout, ou ecriture directe du fichier outputs GitHub via
``--outputs-file`` (cles ``any`` et ``lake-set``). Pur et testable :
aucun acces reseau, aucun appel gh, fnmatch uniquement.
"""

from __future__ import annotations

import argparse
import fnmatch
import json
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

SUSPENDED_LEG_KEY = "ci-leg"
SUSPENDED_LEG_VALUE = "suspended-until-cached"


def leg_suspended(entry: dict) -> bool:
    """La jambe CI de ce lac est-elle suspendue au manifeste ?"""
    return str(entry.get(SUSPENDED_LEG_KEY) or "") == SUSPENDED_LEG_VALUE


def lake_touched(entry: dict, changed: list[str]) -> bool:
    """Le diff touche-t-il ce lac ? (un de ses ``paths`` matche un fichier)"""
    for pattern in entry.get("paths") or []:
        if any(fnmatch.fnmatch(f, pattern) for f in changed):
            return True
    return False


def changed_lakes(changed: list[str], manifest: dict) -> list[dict]:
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

    include = changed_lakes(changed, manifest)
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
