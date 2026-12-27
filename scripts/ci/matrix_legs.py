#!/usr/bin/env python3
"""Noms de jambes de matrice : resolution d'un nom observe vers son job declare.

Quand un job porte une `strategy.matrix`, GitHub rend le check-run sous la
forme `<nom du job> (<valeurs>)` : le job `Scripts Tests (CPU)` d'une matrice
`shard: [1, 2]` devient `Scripts Tests (CPU) (1)` et `Scripts Tests (CPU) (2)`.

Trois organes lisent le **plafond declare** d'un job par son NOM :

- `scripts/pr_gate.py` (`derive_declared_timeouts` -> `_split_timed_out`) :
  distingue « a atteint son plafond declare » de « n'a jamais conclu » ;
- `scripts/ci/measure_declared_ceiling.py` (`resolve_limit`) : compte les
  coupes au mur ;
- `scripts/ci/measure_scripts_tests_duration.py` : mesure la duree.

Et trois organes lisent le **nom declare** lui-meme :

- `scripts/pr_gate.py` (`platform_delivered`) : le canary de livraison
  compare le nom observe au nom declare ; sans tolerance, le job decoupe
  cesserait de compter comme livre ;
- `scripts/coordination/merge_ready.py` (`_scripts_tests_check`) : la
  sentinelle `main-red` cherche le check par son nom declare ; sans
  resolution elle ne retiendrait plus aucun rouge ;
- `scripts/pick_idle_grain.py` (`_WORKFLOW_YML_TO_CHECK_NAMES`) : la
  propagation « workflow rouge sur main » -> « check rouge » compare le nom
  declare au nom observe.

Sans resolution, une jambe qui heurte son mur est annoncee « check qui n'a
jamais conclu » au lieu de « a atteint son plafond declare », l'organe de
mesure devient aveugle aux jambes, la sentinelle `main-red` se tait, et le
picker designe une jambe qu'il ne voit pas.

**Le suffixe de matrice est strictement numerique.** GitHub rend un nom de
job unique par la concatenation de ses valeurs de matrice, qui peuvent etre
numeriques (`(1)`) ou textuelles (`(ubuntu-latest)`). On n'accepte ici que les
groupes ENTIEREMENT numeriques : `Scripts Tests (CPU)` garde son nom (le
`(CPU)` n'est pas numerique), `Scripts Tests (CPU) (1)` se resout vers
`Scripts Tests (CPU)`. Un nom declare qui se termine lui-meme par un groupe
non numerique n'est jamais traite comme une jambe.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Collection
from typing import Mapping

#: Suffixe de matrice GitHub accepte : ` (1)`, ` (1, 2)`.
_MATRIX_SUFFIX_RE = re.compile(r"\s*\(\s*\d+(?:\s*,\s*\d+)*\s*\)$")


def base_leg_name(name: str | None) -> str:
    """Nom du job declare, sans le suffixe de matrice.

    Renvoie la chaine inchangee quand le nom ne porte pas de suffixe de
    matrice numerique : le nom declare d'un job non matrice est sa propre
    base.
    """
    if not name:
        return ""
    match = _MATRIX_SUFFIX_RE.search(name)
    return name[: match.start()] if match else name


def leg_matches(observed: str | None, declared: str | None) -> bool:
    """L'observation correspond-elle au job declare ?

    Vrai si les noms sont identiques, ou si l'observation est une jambe de
    matrice du job declare (`Scripts Tests (CPU) (1)` pour
    `Scripts Tests (CPU)`).
    """
    if not observed or not declared:
        return False
    return observed == declared or base_leg_name(observed) == declared


def resolve_declared_limit(name: str | None, limits: Mapping[str, int]) -> int | None:
    """Plafond declare du job observe, ou None si aucun ne lui est attribuable.

    La resolution est fail-CLOSED : un nom observe qui ne correspond a aucun
    job declare ne recoit **aucun** plafond plutot qu'un plafond devine.
    """
    if not name:
        return None
    if name in limits:
        return limits[name]
    return limits.get(base_leg_name(name))


# --- jambes jugees par un lot (#25510) --------------------------------------------------

#: Statut de commit pose sur chaque tete testee dans un lot (organe du lot, #33539).
CONTEXTE_DU_LOT = "Lot (tests mutualises)"
#: Jobs de `scripts-tests.yml` qu'un lot joue a la place de la PR, sans leur suffixe.
JOBS_DU_LOT = frozenset({"Scripts Tests (CPU)", "qc-mcp-lite suite", "ADK runtime contracts"})
#: Login du COORDINATEUR : seul auteur admis a poser le statut du lot (#33864).
#: Source UNIQUE -- `scripts/ci/lot_reel.py` l'importe, il ne le recopie pas.
COORDINATEUR = "myia-ai-01"


def est_du_lot(nom: str | None) -> bool:
    """Le check-run est-il une jambe des tests mutualises ?"""
    return base_leg_name(nom) in JOBS_DU_LOT


def lot_credible(check: Mapping[str, object] | None) -> bool:
    """Ce check porte-t-il le verdict du lot pose par le COORDINATEUR ?

    Un statut de commit portant le contexte du lot peut etre pose par
    n'importe quel jeton du depot : c'est ce que la porte constatait (#33864,
    point 2). Seul le statut du COORDINATEUR fait foi -- c'est le meme controle
    que `lot_reel.statut_du_lot` applique deja.

    Fail-CLOSED : un check SANS auteur attribue (un check-run, un statut dont
    l'auteur n'a pas pu etre lu) n'est PAS cru. Les jambes annulees restent
    alors bloquantes, ce qui est le sens d'une porte.
    """
    if not check:
        return False
    if check.get("name") != CONTEXTE_DU_LOT:
        return False
    if str(check.get("conclusion") or "").lower() != "success":
        return False
    return check.get("auteur") == COORDINATEUR


def sans_jambes_jugees_par_le_lot(
    checks: list[dict], jamais_conclu: Collection[str], dire: Callable[[str], None] = print
) -> list[dict]:
    """Retire les jambes lourdes qui n'ont jamais conclu quand le lot est vert a cette tete.

    Une jambe annulee n'a rien mesure. Le lot a joue la meme suite sur `main` +
    cette tete : son verdict la remplace. Une jambe ROUGE a mesure quelque chose
    et reste bloquante. Sans statut de lot vert, rien ne change.

    Le statut n'est cru que s'il est pose par le COORDINATEUR (#33864, point
    2) : `lot_credible` porte ce controle, la porte ne fait que l'appeler.
    """
    if not any(lot_credible(c) for c in checks):
        return checks
    retirees = [c for c in checks
                if est_du_lot(c.get("name")) and (c.get("conclusion") or "").lower() in jamais_conclu]
    for check in retirees:
        dire(f"[pr-gate] jugee par le lot a cette tete : {check['name']} ({check['conclusion']})")
    return [c for c in checks if c not in retirees]
