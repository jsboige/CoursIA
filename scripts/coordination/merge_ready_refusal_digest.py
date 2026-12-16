#!/usr/bin/env python3
"""Condense quotidien des **refus** de ``merge_ready``, groupees par motif.

Pourquoi cet organe existe
--------------------------
Le journal de ``merge_ready`` est **local a la machine qui porte le harnais**
(``%LOCALAPPDATA%/CoursIA/merge_ready/journal.jsonl``) : 202 463 686 octets au
2026-12-16 13:16Z, 887 256 lignes. Les autres machines de la flotte ne le
voient pas -- et le secretaire (``myia-po-2028:CoursIA-3``) ne peut donc pas
repondre de ce que le harnais a refuse.

Cet organe lit le journal et rend un **condense quotidien** : pour un jour
UTC, le compte des refus par motif, avec le total et la part de chaque motif.
C'est la matiere du rapport quotidien au secretaire.

Ce que compte un refus
----------------------
Une ligne du journal porte un **verdict** et une **raison** (le motif). Un
refus est une ligne dont la PR **n'a pas ete fusionnee** et dont le verdict
n'est pas ``unevaluated`` : ``unevaluated`` signifie « la passe s'est
arretee sur son budget de duree, la PR n'a pas ete evaluee » — ce n'est pas un
refus de la PR, c'est un arret de la passe (motif ``pass-budget-exceeded``),
et le melanger aux refus ferait dire a une PR qu'elle a ete refusee alors
qu'elle n'a pas ete vue.

Usage
-----
    python scripts/coordination/merge_ready_refusal_digest.py
    python scripts/coordination/merge_ready_refusal_digest.py --day 2026-12-15
    python scripts/coordination/merge_ready_refusal_digest.py --include-today
    python scripts/coordination/merge_ready_refusal_digest.py --json

Le journal se lit **par pieces** (#32481) : les archives comprimees puis le
fichier courant. Un journal tourne rend le meme condense qu'avant.

Codes de sortie : 0 = condense rendu · 2 = source illisible ou argument
invalide.
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter
from datetime import datetime, timedelta, timezone
from pathlib import Path

try:  # le module voisin est dans le meme dossier (#32481)
    from merge_ready_journal import default_journal_path, iter_journal_lines
except ImportError:  # pragma: no cover -- chemin de secours, meme dossier
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from merge_ready_journal import default_journal_path, iter_journal_lines

#: Verdict qui **n'est pas** un refus : la passe s'est arretee sur son budget
#: de duree, la PR n'a pas ete evaluee (#28009).
VERDICT_NON_REFUS = "unevaluated"

#: Le motif du verdict ci-dessus, quand il apparait tel quel.
MOTIF_BUDGET = "pass-budget-exceeded"


def _parse_ts(brut: object) -> datetime | None:
    """L'horodatage d'une ligne de journal, en UTC (``None`` si illisible)."""
    if not isinstance(brut, str):
        return None
    try:
        return datetime.strptime(brut, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
    except ValueError:
        return None


def famille(motif: str) -> str:
    """La **famille** d'un motif : le motif sans ses parametres.

    Les motifs du journal sont des chaines libres qui portent des
    parametres (``hold:main-red-sentinel sha=85aa... check=... test=...``) :
    les compter tels quels produirait une famille par **evenement** et le
    condense ne dirait rien. La famille ne garde que les tetes de libelles
    (les tokens qui ne portent pas de ``=``), donc ``hold:main-red-sentinel``
    regroupe tous les main-red d'une journee, et
    ``scope:.github:.github/workflows/scripts-tests.yml`` reste distinct
    (le chemin **est** l'information).

    Mesure du 2026-12-16 : sur le 2026-12-15, les 12 motifs les plus
    frequents portaient 5636 refus, dont 209 lignes de la meme famille
    ``hold:main-red-sentinel`` (un motif par ``sha``/``test`` different).
    """
    if not motif:
        return "(sans motif)"
    tetes = []
    for token in motif.split():
        if "=" in token:
            break
        tetes.append(token)
    return " ".join(tetes) if tetes else motif.split()[0]


def lire_journal(
    chemin: Path, debut: datetime, fin: datetime
) -> tuple[Counter, Counter, Counter, int]:
    """Compte les refus par motif sur la fenetre ``[debut, fin)``.

    Rend ``(motifs, verdicts, motifs_merges, lignes_lues)`` :
    - ``motifs`` : les motifs des **refus** ;
    - ``verdicts`` : le compte par verdict (tous) ;
    - ``motifs_merges`` : les motifs rencontres sur une PR fusionnee (pour
      distinguer « refuse » de « passe par un motif puis fusionne ») ;
    - ``lignes_lues`` : le nombre de lignes de la fenetre.
    """
    motifs: Counter = Counter()
    verdicts: Counter = Counter()
    motifs_merges: Counter = Counter()
    lignes = 0
    for ligne in iter_journal_lines(chemin):
        texte = ligne.strip()
        if not texte:
            continue
        try:
            charge = json.loads(texte)
        except json.JSONDecodeError:
            continue
        if not isinstance(charge, dict):
            continue
        moment = _parse_ts(charge.get("ts"))
        if moment is None or not (debut <= moment < fin):
            continue
        lignes += 1
        verdict = str(charge.get("verdict") or "")
        motif = str(charge.get("reason") or "") or "(sans motif)"
        verdicts[verdict] += 1
        if charge.get("merged") is True:
            motifs_merges[famille(motif)] += 1
            continue
        if verdict == VERDICT_NON_REFUS:
            continue
        motifs[famille(motif)] += 1
    return motifs, verdicts, motifs_merges, lignes


def condenser(
    chemin: Path, debut: datetime, fin: datetime, top: int = 12
) -> dict:
    """Le condense d'une fenetre : totaux, motifs par compte, part de chacun."""
    motifs, verdicts, motifs_merges, lignes = lire_journal(chemin, debut, fin)
    total = sum(motifs.values())
    fusionnees = verdicts.get("merged", 0)
    return {
        "journal": str(chemin),
        "debut": debut.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "fin": fin.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "lignes_lues": lignes,
        "refus": total,
        "fusionnees": fusionnees,
        "verdicts": dict(verdicts.most_common()),
        "motifs": [
            {
                "motif": motif,
                "refus": compte,
                "part_pct": round(100.0 * compte / total, 1) if total else 0.0,
            }
            for motif, compte in motifs.most_common(top)
        ],
        "motifs_fusionnees": dict(motifs_merges.most_common(5)),
        "hors_top": total - sum(c for _, c in motifs.most_common(top)),
    }


def rendre(condense: dict) -> str:
    """Le rendu humain du condense."""
    lignes = [
        f"condense des refus — {condense['debut']} -> {condense['fin']}",
        f"lignes lues : {condense['lignes_lues']} · refus : {condense['refus']} "
        f"· fusionnees : {condense['fusionnees']}",
    ]
    if not condense["motifs"]:
        lignes.append("aucun refus sur la fenetre")
        return "\n".join(lignes)
    largeur = max(len(m["motif"]) for m in condense["motifs"])
    for motif in condense["motifs"]:
        lignes.append(
            f"  {motif['motif']:<{largeur}}  {motif['refus']:>7}  {motif['part_pct']:>5} %"
        )
    if condense["hors_top"]:
        lignes.append(f"  (+ {condense['hors_top']} refus hors du top)")
    return "\n".join(lignes)


def main(argv: list[str] | None = None) -> int:
    analyseur = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    analyseur.add_argument("--journal", default=None, help="chemin du journal JSONL")
    analyseur.add_argument("--day", default=None, help="jour UTC (YYYY-MM-DD)")
    analyseur.add_argument(
        "--include-today",
        action="store_true",
        help="inclut le jour en cours (jusqu'a maintenant) dans la fenetre",
    )
    analyseur.add_argument("--top", type=int, default=12)
    analyseur.add_argument("--json", action="store_true")
    args = analyseur.parse_args(argv)

    chemin = Path(args.journal) if args.journal else default_journal_path()
    if not chemin.exists() and not list(chemin.parent.glob("journal-*.jsonl.gz")):
        print(f"journal introuvable : {chemin}", file=sys.stderr)
        return 2
    if args.day:
        try:
            jour = datetime.strptime(args.day, "%Y-%m-%d").replace(tzinfo=timezone.utc)
        except ValueError:
            print(f"jour invalide : {args.day}", file=sys.stderr)
            return 2
        debut = jour
        fin = debut + timedelta(days=1)
    else:
        aujourdhui = datetime.now(timezone.utc).date()
        jour = aujourdhui - timedelta(days=1)
        debut = datetime.combine(jour, datetime.min.time(), tzinfo=timezone.utc)
        fin = (
            datetime.combine(aujourdhui, datetime.min.time(), tzinfo=timezone.utc)
            if args.include_today
            else debut + timedelta(days=1)
        )
    condense = condenser(chemin, debut, fin, top=args.top)
    if args.json:
        print(json.dumps(condense, ensure_ascii=False, indent=2))
    else:
        print(rendre(condense))
    return 0


if __name__ == "__main__":
    sys.exit(main())
