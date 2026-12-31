#!/usr/bin/env python3
"""Agregat de la montee des runners (warm-up) depuis une analyse de demande.

Ce module est PUR : il ne touche ni le reseau ni l'horloge. Il lit le JSON
produit par `scripts/ci/measure_runner_demand.py` et en extrait la table de
la **montee** -- le delai entre la creation d'un job et son demarrage
effectif (`queue_wait_minutes` de l'analyse) -- par runner.

POURQUOI UN AGREGAT SEPE
------------------------
L'analyse de demande est complete mais large : tous les runners, toute la
fenetre, tous les blocs (co-residence, inventaire, workflows). Un arbitrage
sur le jeu reserve (`coursia-main`) demande, lui, une table courte et
citable : pour chaque runner, combien de jobs ont ete mesures, quelle montee
mediane, quelle montee au pire, quelle occupation -- et le **denominateur**
a cote de chaque ligne. Un pourcentage lu sans son effectif n'est pas une
mesure : un p50 tire de trois jobs n'est pas un p50.

CE QUE CE MODULE NE FAIT PAS
----------------------------
- Il ne RECALCULE aucun pourcentage : il les recopie depuis l'analyse, telle
  qu'elle. Un tiers qui rejoue l'agregat depuis le meme JSON obtient la meme
  table -- l'agregat est donc falsifiable a partir de l'artefact d'origine.
- Il ne note aucun runner « libre » ou « occupe » : l'occupation d'un slot
  se decide sur la **marge** restante, pas sur un pourcentage plat.
- Il ne complete pas une mesure manquante par un zero : une montee absente
  reste absente (`None`), et le nombre de jobs mesures reste affiche.

Usage :
  python scripts/ci/runner_warmup_agregat.py \
      --analyse D:/tmp/demande-runners.json \
      --motif coursia-main \
      --out scripts/results/runner_warmup_2026-12-31.json
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

#: Les percentiles recopies depuis l'analyse. La liste est close : un
#: percentile ajoute ici doit exister dans l'analyse, sinon la ligne
#: porterait un `None` silencieux.
MONTEES = ("p50", "p90", "max")

SCHEMA = "runner-warmup-1"

LECTURE = (
    "Montee = delai entre la creation d'un job et son demarrage effectif "
    "(queue_wait de l'analyse de demande). `jobs_mesures` est le "
    "denominateur : un percentile lu sans son effectif n'est pas une mesure. "
    "L'agregat RECOPIE les percentiles de l'analyse, il ne les recalcule "
    "pas."
)


class AgregatIncomplet(ValueError):
    """L'analyse ne porte pas les champs necessaires a l'agregat.

    Un artefact incomplet ne doit pas produire une table vide -- une table
    vide se lit comme « aucune montee », ce qui est une affirmation fausse.
    """


def sous_analyse(document: Any) -> Any:
    """L'analyse de demande contenue dans un document produit par l'organe.

    `scripts/ci/measure_runner_demand.py --output` ecrit un document qui
    porte DEUX parties : `analysis` (le rendu) et `snapshot` (la collecte
    brute). Cette fonction rend l'analyse : le document tel quel s'il ne
    porte que l'analyse, la partie `analysis` sinon.
    """
    if isinstance(document, dict) and isinstance(document.get("analysis"), dict):
        return document["analysis"]
    return document


def _ligne(row: dict[str, Any]) -> dict[str, Any]:
    """La ligne d'agregat d'un runner, denominateurs compris."""
    montee = row.get("queue_wait_minutes") or {}
    occupation = row.get("runtime_minutes") or {}
    return {
        "runner": row.get("runner_name"),
        "jobs": row.get("jobs"),
        "jobs_mesures": row.get("timed_jobs"),
        "couverture": row.get("timing_coverage"),
        "montee_minutes": {p: montee.get(p) for p in MONTEES},
        "occupation_minutes": {p: occupation.get(p) for p in MONTEES},
    }


def extraire(analyse: Any, motif: str | None = None) -> dict[str, Any]:
    """La table de montee des runners, extraite de l'analyse de demande.

    `motif` filtre les runners par sous-chaine du nom (le jeu reserve se
    filtre sur `coursia-main`). Sans motif, tous les runners sont rendus.

    Leve `AgregatIncomplet` si l'analyse ne porte pas `window`,
    `denominateurs` ou `by_runner` : mieux vaut une erreur qu'une table vide.
    """
    if not isinstance(analyse, dict):
        raise AgregatIncomplet("l'analyse n'est pas un objet JSON")
    for cle in ("window", "denominators", "by_runner"):
        if cle not in analyse:
            raise AgregatIncomplet(f"l'analyse ne porte pas `{cle}`")
    if not isinstance(analyse["by_runner"], list):
        raise AgregatIncomplet("`by_runner` n'est pas une liste")
    lignes = []
    for row in analyse["by_runner"]:
        if not isinstance(row, dict):
            raise AgregatIncomplet("`by_runner` porte un element qui n'est pas un objet")
        nom = str(row.get("runner_name") or "")
        if motif and motif not in nom:
            continue
        lignes.append(_ligne(row))
    lignes.sort(key=lambda ligne: (-(ligne["jobs_mesures"] or 0), str(ligne["runner"])))
    return {
        "schema": SCHEMA,
        "fenetre": analyse["window"],
        "denominators": analyse["denominators"],
        "motif": motif,
        "runners": lignes,
        "lecture": LECTURE,
    }


def ecrire(agregat: dict[str, Any], chemin: Path) -> None:
    """Ecrit l'agregat en JSON, UTF-8, sans BOM."""
    chemin.parent.mkdir(parents=True, exist_ok=True)
    texte = json.dumps(agregat, ensure_ascii=False, indent=2, sort_keys=False)
    chemin.write_text(texte + "\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Table de montee des runners depuis une analyse de demande.")
    parser.add_argument("--analyse", required=True, type=Path,
                        help="JSON produit par scripts/ci/measure_runner_demand.py")
    parser.add_argument("--motif", default=None,
                        help="filtre les runners par sous-chaine du nom")
    parser.add_argument("--out", type=Path, default=None,
                        help="fichier de sortie ; stdout si absent")
    args = parser.parse_args(argv)
    try:
        document = json.loads(args.analyse.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as erreur:
        print(f"analyse illisible : {erreur}", file=sys.stderr)
        return 2
    try:
        agregat = extraire(sous_analyse(document), args.motif)
    except AgregatIncomplet as erreur:
        print(f"analyse incomplete : {erreur}", file=sys.stderr)
        return 2
    if args.out:
        ecrire(agregat, args.out)
        print(f"agregat ecrit : {args.out}")
    else:
        print(json.dumps(agregat, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
