#!/usr/bin/env python3
"""Le perimetre d'une livraison DECLARE **hors de la ligne du marqueur**.

`paths:` ecrit sur sa propre ligne n'est pas lu par la clause machine
(`_PATHS_CLAUSE_RE` est ancree sur la ligne du marqueur) : le redacteur
croit avoir scope, l'autorite lit « epic-wide », et le lint signale l'ecart
(`scope_declared_off_marker`) SANS requalifier la claim (#12072).

Ici, **l'autorite ne change pas** : le verrou qui bloque une autre lane
reste epic-wide, comme le veut #12072. Ce qui change, c'est la **PREUVE de
la livraison** : elle peut s'appuyer sur les fichiers que le redacteur a
nommes. Sans cela, une livraison reellement faite (PR fusionnee, diff qui
couvre le perimetre) ne laisse jamais l'issue -- elle reste dans la rotation
et la fleet la refait.

Trois garde-fous, tous fail-CLOSED :

1. le commentaire ne porte **qu'un seul** marqueur -- sinon la clause
   appartient a un marqueur inconnu ;
2. il n'y a **qu'une seule** ligne `paths:` hors marqueur ;
3. la clause est relue par le **parseur d'autorite** (memes globs, memes
   expansions de braces, meme suffix d'annotation) -- une seule lecture du
   format, celle de `check_lane_claim.py`.

Une lecture qui ne sait pas lire n'elargit rien : en cas de doute, la
livraison reste non verifiable, donc l'issue reste dans la rotation.

Usage : `from coordination.tapis_hors_marqueur import perimetre_hors_marqueur,
suffixe_perimetre`.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_lane_claim


def _ligne(ev) -> str:
    """La ligne du marqueur, comme `tapis_lisibles.ligne` la reconstruit."""
    return f"[{ev.marque}] {ev.reste}"


def perimetre_hors_marqueur(ev) -> list[str]:
    """Les fichiers que le commentaire nomme HORS de la ligne du marqueur.

    Vide quand la clause n'existe pas, quand elle est ambigue (plusieurs
    marqueurs, ou plusieurs lignes `paths:`), ou quand l'autorite ne la
    relit pas. La clause **du marqueur** prime : cette fonction ne sert
    que lorsque la ligne du marqueur n'en porte aucune.
    """
    if check_lane_claim._extract_paths_clause(_ligne(ev)):
        return []
    corps = ev.corps or ""
    if not corps:
        return []
    evenements = check_lane_claim._parse_claim_events({"body": corps})
    if len(evenements) != 1:
        return []
    lignes = evenements[0].scope_declared_off_marker
    if len(lignes) != 1:
        return []
    return check_lane_claim._extract_paths_clause(f"[{ev.marque}] {lignes[0]}") or []


def suffixe_perimetre(ev) -> str:
    """` -- paths: <clauses>` : le perimetre hors-ligne, porte par la ligne.

    Vide si le marqueur porte deja sa clause, ou si la lecture echoue. Le
    suffixe est lu par le **meme** parseur que la clause du marqueur : les
    deux lectures ne peuvent pas diverger.
    """
    perimetre = perimetre_hors_marqueur(ev)
    return f" -- paths: {', '.join(perimetre)}" if perimetre else ""
