#!/usr/bin/env python3
"""Les exclusions en DONNEES : les labels qui ecartent un grain (#28114).

L'invariant I5 du contrat du picker : « les exclusions dures sont des
**donnees**, pas de la memoire ». Un label pose sur l'issue voyage avec elle
et se voit dans GitHub ; il ecarte le grain la ou le grain se decide -- au
tirage (`tapis_rapide._decider`) comme au claim
(`tapis_qualification_fil.qualification_grain`).

Ce module porte les exclusions en donnees et les doublons derives des cibles ;
la DECISION reste dans l'organe de regles, qui donne le code et le motif.

Deux labels, deux sens :

- `candidate-delivered` : l'urne de cloture (coordinateur, adjoint) ;
- `pause` : une pause posee une fois ecarte le grain -- sans regex de titre
  ni souvenir d'agent (les pauses du 22/11 etaient filtreees a la main).
"""
from __future__ import annotations

import re
from datetime import datetime, timezone

import candidate_delivered_chemins as chemins

#: Le label de l'urne de cloture : le grain livre appartient au coordinateur.
LABEL_LIVRE = "candidate-delivered"

#: Le label de pause : la pause est une donnee, pas un souvenir.
LABEL_PAUSE = "pause"

#: label canonique (sans casse) -> motif de l'ecart.
MOTIFS: dict[str, str] = {
    LABEL_LIVRE: "label candidate-delivered : urne de cloture (coordinateur, adjoint)",
    LABEL_PAUSE: "label pause : pause posee en donnees",
}


def ecart_label(labels: list[str]) -> str | None:
    """Le motif d'ecart porte par un label d'exclusion, ou None.

    Les labels se comparent **sans casse** et sans espaces autour : le nom
    GitHub est libre, `Pause` et `pause` sont le meme label.
    """
    poses = {lab.strip().lower() for lab in labels}
    for label, motif in MOTIFS.items():
        if label in poses:
            return motif
    return None


def ecartees(metas: list[dict]) -> list[dict]:
    """Les issues ecartees par un label d'exclusion, avec leur motif.

    Le rapport **publie** l'exclusion : elle n'est jamais silencieuse. Les
    metadonnees suffisent -- le label voyage avec l'issue.
    """
    out: list[dict] = []
    for it in metas:
        motif = ecart_label([str(lab) for lab in (it.get("labels") or [])])
        if motif:
            out.append({"numero": int(it["number"]), "motif": motif})
    return out


_CIBLE_CSHARP_RE = re.compile(r"^\s*[-*]\s*Cible\s+C#\s*:\s*(.*)$", re.IGNORECASE)


def _cible_csharp(issue: dict) -> str | None:
    """Cible .ipynb de la ligne `Cible C#`, sans confondre la source Python."""
    chemins_cibles: set[str] = set()
    for ligne in (issue.get("body") or "").splitlines():
        match = _CIBLE_CSHARP_RE.match(ligne)
        if match:
            chemins_cibles.update(
                chemin for chemin in chemins.nommes(match.group(1))
                if chemin.lower().endswith(".ipynb")
            )
    return next(iter(chemins_cibles)) if len(chemins_cibles) == 1 else None


def _ordre_creation(issue: dict) -> tuple[datetime, int] | None:
    """Cle chronologique UTC ; sans date fiable, l'issue n'est pas dedoublonnee."""
    date = chemins.instant(issue.get("created_at"))
    if date is None:
        return None
    if date.tzinfo is None:
        date = date.replace(tzinfo=timezone.utc)
    else:
        date = date.astimezone(timezone.utc)
    return date, int(issue["number"])


def ecarts_doublons(metas: list[dict]) -> dict[int, str]:
    """Ecarte les issues recentes visant exactement le meme carnet C#.

    L'issue la plus ancienne reste candidate. Un groupe dont une date manque,
    ou dont une issue nomme plusieurs cibles C#, reste intact (fail-open).
    """
    groupes: dict[str, list[dict]] = {}
    for issue in metas:
        cible = _cible_csharp(issue)
        if cible:
            groupes.setdefault(cible, []).append(issue)

    ecarts: dict[int, str] = {}
    for cible, groupe in groupes.items():
        if len(groupe) < 2 or any(_ordre_creation(it) is None for it in groupe):
            continue
        conservee = min(groupe, key=_ordre_creation)
        for issue in groupe:
            if issue is conservee:
                continue
            ecarts[int(issue["number"])] = (
                f"doublon de cible C# {cible} ; issue la plus ancienne #{conservee['number']}"
            )
    return ecarts
