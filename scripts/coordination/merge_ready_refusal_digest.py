#!/usr/bin/env python3
"""Condense quotidien des **refus** de ``merge_ready``, groupees par motif.

Pourquoi cet organe existe
--------------------------
Le journal de ``merge_ready`` est **local a la machine qui porte le harnais**
(``%LOCALAPPDATA%/CoursIA/merge_ready/journal.jsonl`` : 205 723 280 octets au
2026-12-18 01:04Z). Les autres machines de la flotte ne le voient pas -- et le
secretaire (``myia-po-2028:CoursIA-3``) ne peut donc pas repondre de ce que le
harnais a refuse.

Cet organe lit le journal et rend un **condense quotidien** : pour un jour
UTC, le compte des refus par famille de motif, avec le total, la part de
chaque famille et le nombre de **PR distinctes** touchees. C'est la matiere
du rapport quotidien au secretaire.

Ce qui est un refus
--------------------
Le redacteur du journal (``merge_ready.py``) ecrit un **verdict** par PR
evaluee. La source dit mot pour mot : « une PR ``skipped`` a ete EVALUEE puis
refusee ; une PR ``unevaluated`` n'a pas ete regardee ». Un refus est donc une
ligne **evaluee** et **refusee** -- ni une PR passee, ni une PR jamais
regardee, ni un incident du harnais :

===============  ===========================================================
Classe           Ce que c'est
===============  ===========================================================
``refus``        la PR a ete evaluee et refusee (motifs : ``hold:...``,
                 ``no-coordinator-approval``, ``coordinator-changes-requested``,
                 ``draft``, ``scope:...``)
``succes``       ``merged``, ``would-merge``, ``replay-ok``
``non_juge``     ``unevaluated`` (arret de passe, budget de duree),
                 ``timeout:...`` (delai depasse), ``base-modified-race``
                 (course de base, motif rejouable)
``incident``     ``run-error`` : l'evaluation a leve, la PR n'a pas ete jugee
===============  ===========================================================

Les trois classes hors refus sont **comptees a part** : compter les incidents
comme des refus ferait dire a une PR qu'elle a ete refusee alors que le
harnais avait echoue -- et un incident par PR donnerait une famille par
**evenement**, ce que la normalisation des familles doit empecher.

La **famille** retire les parametres du motif (``sha=``, ``check=``,
``test=``) et le numero de PR (``sur la PR 32500``) : compter les motifs
bruts produirait une famille par evenement et le condense ne dirait rien. Un
chemin de ``scope:`` reste distinct -- le chemin **est** l'information.

Usage
-----
    python scripts/coordination/merge_ready_refusal_digest.py
    python scripts/coordination/merge_ready_refusal_digest.py --day 2026-12-15
    python scripts/coordination/merge_ready_refusal_digest.py --include-today
    python scripts/coordination/merge_ready_refusal_digest.py --json

Le journal se lit **par pieces** (#32481) : les archives comprimees puis le
fichier courant. Un journal tourne rend le meme condense qu'avant. La lecture
d'un jour parcourt le journal **entier** (887 256 lignes, 202 Mo) : c'est un
cout connu, acceptable en quotidien.

Codes de sortie : 0 = condense rendu · 2 = source illisible ou argument
invalide · 3 = fenetre **sans aucune ligne lue** (journal vide, illisible, ou
fenetre hors des lignes existantes). Le 3 existe parce qu'un « zero » muet se
lit comme une journee sans refus, alors que rien n'a ete lu.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter, defaultdict
from datetime import datetime, timedelta, timezone
from pathlib import Path

try:  # le module voisin est dans le meme dossier (#32481)
    from merge_ready_journal import default_journal_path, iter_journal_lines
except ImportError:  # pragma: no cover -- chemin de secours, meme dossier
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from merge_ready_journal import default_journal_path, iter_journal_lines

#: Verdict d'une PR **refusee apres evaluation** : c'est ce que le redacteur
#: ecrit pour un refus (« une PR ``skipped`` a ete EVALUEE puis refusee »).
VERDICT_REFUS = "skipped"

#: Verdict d'une PR **non regardee** : la passe s'est arretee sur son budget
#: de duree, la PR n'a pas ete evaluee (#28009).
VERDICT_NON_REFUS = "unevaluated"

#: Verdict d'un **incident du harnais** : l'evaluation a leve, la PR n'a pas
#: ete jugee.
VERDICT_INCIDENT = "run-error"

#: Verdicts de **succes** : la PR est passee (ou aurait merge).
VERDICT_SUCCES = ("merged", "would-merge", "replay-ok")

#: Motif d'un **arret de passe** (budget de duree epuise).
MOTIF_BUDGET = "pass-budget-exceeded"

#: Prefixe du motif d'une evaluation **interrompue** (delai depasse).
PREFIXE_DELAI = "timeout:"

#: Motif d'une **course de base** : le motif est rejouable pour la PR.
MOTIF_COURSE_BASE = "base-modified-race"

#: Numero de PR cite dans un motif libre : ``sur la PR 32500``.
_CITE_PR = re.compile(r"\bPR\s+\d+")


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

    Le numero de PR cite dans un motif libre est retire aussi
    (``sur la PR 32500`` -> ``sur la PR``) : deux incidents de meme cause
    sur deux PR sont **un** incident, pas deux.

    Mesure du 2026-12-18 : sur le 2026-12-15, les 12 familles les plus
    frequentes portaient 5 180 refus sur 5 634.
    """
    if not motif:
        return "(sans motif)"
    sans_numero = _CITE_PR.sub("PR", motif)
    tetes = [token for token in sans_numero.split() if "=" not in token]
    return " ".join(tetes) if tetes else sans_numero.split()[0]


def classer(verdict: str, motif: str, merged: bool) -> str:
    """La classe d'une ligne de journal : ``refus``, ``succes``, ``non_juge``
    ou ``incident``.

    La regle suit le redacteur du journal, pas une intuition : une PR
    ``skipped`` a ete **evaluee** puis refusee ; une PR ``unevaluated`` n'a
    pas ete regardee ; un ``run-error`` est un incident du harnais ; un
    ``timeout:`` interrompt une evaluation ; un ``base-modified-race`` est un
    motif rejouable.

    Un verdict inconnu n'est **jamais** compte comme un refus : dire qu'une
    PR a ete refusee est une affirmation forte, et un verdict qu'on ne sait
    pas lire ne la soutient pas. Il reste visible dans le compte par verdict.
    """
    if merged or verdict in VERDICT_SUCCES:
        return "succes"
    if verdict == VERDICT_NON_REFUS or motif == MOTIF_BUDGET:
        return "non_juge"
    if verdict == VERDICT_INCIDENT:
        return "incident"
    if verdict == VERDICT_REFUS:
        if motif.startswith(PREFIXE_DELAI) or motif == MOTIF_COURSE_BASE:
            return "non_juge"
        return "refus"
    return "non_juge"


def lire_journal(chemin: Path, debut: datetime, fin: datetime) -> dict:
    """Compte les refus par famille sur la fenetre ``[debut, fin)``.

    Rend un dictionnaire : ``motifs`` (familles des refus), ``prs`` (PR
    distinctes par famille), ``verdicts`` (compte par verdict), ``classes``
    (compte par classe) et ``lignes`` (lignes de la fenetre).
    """
    motifs: Counter = Counter()
    prs: dict[str, set[int]] = defaultdict(set)
    verdicts: Counter = Counter()
    classes: Counter = Counter()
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
        fusionnee = charge.get("merged") is True
        verdicts[verdict] += 1
        classe = classer(verdict, motif, fusionnee)
        classes[classe] += 1
        if classe == "refus":
            nom = famille(motif)
            motifs[nom] += 1
            numero = charge.get("pr")
            if isinstance(numero, int):
                prs[nom].add(numero)
        elif fusionnee:
            motifs_merges[famille(motif)] += 1
    return {
        "motifs": motifs,
        "prs": prs,
        "verdicts": verdicts,
        "classes": classes,
        "motifs_merges": motifs_merges,
        "lignes": lignes,
    }


def condenser(chemin: Path, debut: datetime, fin: datetime, top: int = 12) -> dict:
    """Le condense d'une fenetre : totaux, motifs par compte, part de chacun."""
    lu = lire_journal(chemin, debut, fin)
    motifs: Counter = lu["motifs"]
    prs: dict[str, set[int]] = lu["prs"]
    classes: Counter = lu["classes"]
    total = sum(motifs.values())
    return {
        "journal": str(chemin),
        "debut": debut.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "fin": fin.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "lignes_lues": lu["lignes"],
        "refus": total,
        "prs_refuses": len({numero for numeros in prs.values() for numero in numeros}),
        "succes": classes.get("succes", 0),
        "fusionnees": lu["verdicts"].get("merged", 0),
        "non_jugees": classes.get("non_juge", 0),
        "incidents": classes.get("incident", 0),
        "verdicts": dict(lu["verdicts"].most_common()),
        "motifs": [
            {
                "motif": motif,
                "refus": compte,
                "prs": len(prs.get(motif, ())),
                "part_pct": round(100.0 * compte / total, 1) if total else 0.0,
            }
            for motif, compte in motifs.most_common(top)
        ],
        "motifs_fusionnees": dict(lu["motifs_merges"].most_common(5)),
        "hors_top": total - sum(c for _, c in motifs.most_common(top)),
        "fenetre_vide": lu["lignes"] == 0,
    }


def rendre(condense: dict) -> str:
    """Le rendu humain du condense."""
    lignes = [
        f"condense des refus — {condense['debut']} -> {condense['fin']}",
        f"lignes lues : {condense['lignes_lues']} · refus : {condense['refus']} "
        f"({condense['prs_refuses']} PR) · non jugees : {condense['non_jugees']} "
        f"· incidents : {condense['incidents']} · succes : {condense['succes']} "
        f"({condense['fusionnees']} fusionnees)",
    ]
    if condense["fenetre_vide"]:
        lignes.append(
            "aucune ligne lue sur la fenetre : le journal est vide, illisible, "
            "ou la fenetre ne couvre aucune ligne"
        )
        return "\n".join(lignes)
    if not condense["motifs"]:
        lignes.append("aucun refus sur la fenetre")
        return "\n".join(lignes)
    largeur = max(len(m["motif"]) for m in condense["motifs"])
    for motif in condense["motifs"]:
        lignes.append(
            f"  {motif['motif']:<{largeur}}  {motif['refus']:>7}  {motif['part_pct']:>5} %"
            f"  ({motif['prs']} PR)"
        )
    if condense["hors_top"]:
        lignes.append(f"  (+ {condense['hors_top']} refus hors du top)")
    return "\n".join(lignes)


def _fenetre(aujourdhui, include_today: bool, maintenant: datetime) -> tuple[datetime, datetime]:
    """La fenetre ``[debut, fin)`` du condense, en UTC.

    Sans ``--include-today`` : la journee d'hier, de minuit a minuit. Avec :
    la journee d'hier **et** le jour courant, jusqu'a l'instant present.

    La borne haute suit le drapeau ; avant, elle valait le minuit du jour
    courant dans les deux cas -- le jour en cours n'entrait jamais et le
    drapeau ne changeait rien (reserve de la revue NanoClaw).
    """
    debut = datetime.combine(
        aujourdhui - timedelta(days=1), datetime.min.time(), tzinfo=timezone.utc
    )
    fin = maintenant if include_today else debut + timedelta(days=1)
    return debut, fin


def _reconfigurer_sortie() -> None:
    """Force une sortie UTF-8, insensible a la page de code (Windows).

    Un motif qui sort de la page de code (cp1252) faisait echouer
    l'affichage : ``UnicodeEncodeError``, traceback, **0 octet emis** -- le
    rapport quotidien disparaissait au lieu d'etre tronque. On force l'UTF-8
    avec remplacement : le caractere indescriptible devient ``?``, le
    rapport reste complet.
    """
    for flux in (sys.stdout, sys.stderr):
        reconfigurer = getattr(flux, "reconfigure", None)
        if reconfigurer is None:
            continue
        try:
            reconfigurer(encoding="utf-8", errors="replace")
        except (ValueError, OSError):  # pragma: no cover -- flux non reconfigurable
            pass


def main(argv: list[str] | None = None) -> int:
    _reconfigurer_sortie()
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
        maintenant = datetime.now(timezone.utc)
        debut, fin = _fenetre(maintenant.date(), args.include_today, maintenant)
    condense = condenser(chemin, debut, fin, top=args.top)
    if args.json:
        print(json.dumps(condense, ensure_ascii=False, indent=2))
    else:
        print(rendre(condense))
    if condense["fenetre_vide"]:
        print(
            "ATTENTION : aucune ligne lue sur la fenetre -- le condense ne dit "
            "rien de la journee",
            file=sys.stderr,
        )
        return 3
    return 0


if __name__ == "__main__":
    sys.exit(main())
