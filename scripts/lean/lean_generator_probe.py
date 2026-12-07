#!/usr/bin/env python3
"""Sonde d'un generateur de pages derivees : sait-il encore MESURER ? (#30869)

Un garde qui interroge un generateur en `--check` ne lit qu'un code de
retour : nul, la page suit l'arbre ; non nul, elle en derive -- ou le
generateur est casse, et les deux rendent le meme rc=1. La sonde tranche :
elle lance le generateur en `--json`, son mode machine, et regarde seulement
si un modele en sort. Elle ne juge jamais la page.

Le module est une bibliotheque, pas un organe : pas de `main`, pas de code de
retour propre. Son unique consommateur est `check_lean_derived_pages.py`. Il
vit sous `scripts/lean/lean_*.py` exprès : c'est le motif qui fait traiter
une PR qui le modifie comme une PR qui touche un generateur.

Usage (depuis un script ou un test) :

    from lean_generator_probe import GENERATOR_UNMEASURABLE_RC, sonde_mesure
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

# Code de sortie conventionnel d'un generateur qui n'a pas pu MESURER (il le
# dit lui-meme : ni `--write` ni `--check` n'ont ete executes, la page sur
# disque n'a pas ete touchee). Distinct de 1 (`divergente`) : la page peut
# etre parfaitement saine, c'est la machine qui n'a pas repondu a l'organe
# amont. Convention posee par `scripts/lean/lean_material_map.py`
# (`UNMEASURABLE_RC`).
GENERATOR_UNMEASURABLE_RC = 2


def sonde_mesure(generator: str, gen_path: Path, root: Path,
                 timeout: int) -> tuple[bool | None, str]:
    """Le generateur sait-il encore MESURER ? Sonde `--json` (#30869).

    Un `--check` non nul ne dit pas, a lui seul, si la page a derive ou si le
    generateur s'est casse : les deux rendent rc=1. Le discriminant est le
    mode machine du generateur -- il calcule son modele et le publie sans
    comparer la page. Un JSON parsable veut donc dire « la mesure est faite,
    il y a derive ou non » ; un traceback ou une sortie illisible veut dire
    « le generateur est casse ».

    Rend `(verdict, detail)` :

      * `(True, "")`  -- la mesure est faite : le rc de `--check` est un
        verdict de derive ;
      * `(False, x)`  -- le generateur est casse ; `x` nomme la derniere
        ligne de sa sortie (le message d'exception, quand il y en a un) ;
      * `(None, "")`  -- la sonde ne conclut pas : le generateur n'annonce
        pas `--json` (la capacite ne fait pas partie de son contrat), ou la
        sonde a expire. Un delai n'est pas une casse -- meme doctrine que
        `expiree` : on ne rougit pas une PR pour un runner lent.
    """
    try:
        aide = subprocess.run(
            [sys.executable, str(gen_path), "--help"],
            cwd=str(root), capture_output=True, text=True,
            encoding="utf-8", errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, ""
    if "--json" not in ((aide.stdout or "") + (aide.stderr or "")):
        return None, ""
    try:
        proc = subprocess.run(
            [sys.executable, str(gen_path), "--json"],
            cwd=str(root), capture_output=True, text=True,
            encoding="utf-8", errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, ""
    if proc.returncode == GENERATOR_UNMEASURABLE_RC:
        # Le generateur a TOURNE et a declare sa mesure impossible : ce n'est
        # pas une casse, c'est l'etat de la machine.
        return None, ""
    try:
        charge = json.loads(proc.stdout or "")
    except (json.JSONDecodeError, ValueError):
        charge = None
    if isinstance(charge, dict):
        return True, ""
    sortie = (proc.stderr or proc.stdout or "").strip()
    detail = sortie.splitlines()[-1] if sortie else (
        "le generateur a rendu rc=%d en mode --json sans sortie"
        % proc.returncode)
    return False, detail
