#!/usr/bin/env python3
"""Inventaire des charges de CI encore autonomes (tranche 62, #22209).

**Le probleme.** La file CI ne se vide plus (#22209) : chaque push de PR
lance une trentaine de workflows, et chacun paie son clone et son slot.
La voie rapide (`fast_lane.py`, #11835) absorbe les gardes legeres dans un
checkout partage, et son registre (`scripts/ci/fast_lane_registry.d/`) dit
quelles gardes elle porte. Ce qui reste **hors** du registre, et qui reagit
encore a un `pull_request` ou a un `push`, paie sa propre place dans la
file : c'est l'inventaire de la tranche 62.

**Ce que fait cet organe.** Il croise deux sources du depot :

- le **registre** de la voie rapide : les noms de check-run des gardes
  absorbees (et leur workflow d'origine) ;
- les **workflows** : leurs declencheurs (`pull_request`, `push`), leurs
  jobs, et le nom de check-run que chaque job rend (la convention du
  depot : `job.name` si declare, sinon la cle du job).

Un job d'un workflow qui reagit a un `pull_request` ou a un `push` est une
**charge autonome** si son nom de check-run n'est dans AUCUN registre :
personne ne l'a absorbee, il occupe donc un slot a chaque PR. Un job qui
appelle la voie rapide (`fast_lane.py`) est au contraire le **hote** : il
est la voie rapide, pas une cible.

Le rendu distingue les **gardes** (un organe) des **suites** (une suite de
tests) : une suite n'est pas un garde, elle ne s'absorbe pas de la meme
facon -- elle a ses propres contraintes de memoire et de duree.

Lecture seule : cet organe n'ecrit rien. Sortie 0 : l'inventaire est un
outil de lecture, pas un verdict.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import yaml

#: Le registre de la voie rapide : un fichier YAML par tranche, chacun
#: portant une liste `guards:`.
REGISTRE_RELPATH = "scripts/ci/fast_lane_registry.d"

#: Le dossier des workflows du depot.
WORKFLOWS_RELPATH = ".github/workflows"

#: Les declencheurs qui paient une place dans la file a chaque PR (ou a
#: chaque push sur `main`). Un workflow qui ne reagit qu'a
#: `workflow_dispatch` ou a `schedule` ne coute rien a une PR.
DECLENCHEURS_DE_FILE = ("pull_request", "push")

#: Les scripts dont l'appel fait de ce job un HOTE de la voie rapide : ce
#: n'est pas une charge autonome, c'est la voie rapide elle-meme.
HOTE_VOIE_RAPIDE = ("scripts/ci/fast_lane.py", "scripts/ci/fast_lane_scope.py")


def _racine_par_defaut() -> Path:
    """La racine du depot : deux niveaux au-dessus de `scripts/ci/`."""
    return Path(__file__).resolve().parents[2]


def noms_absorbes(racine: Path, relpath: str = REGISTRE_RELPATH) -> dict[str, str]:
    """Les noms de check-run absorbes par la voie rapide.

    Renvoie `nom de check-run -> workflow d'origine`. Un registre illisible
    ne fait pas echouer l'organe : il rend un registre vide, et l'inventaire
    montre alors tout le monde comme autonome (c'est visible).
    """
    absorbes: dict[str, str] = {}
    dossier = racine / relpath
    if not dossier.is_dir():
        return absorbes
    for fichier in sorted(dossier.glob("*.yaml")):
        try:
            donnees = yaml.safe_load(fichier.read_text(encoding="utf-8"))
        except (OSError, yaml.YAMLError):
            continue
        if not isinstance(donnees, dict):
            continue
        for garde in donnees.get("guards") or []:
            if not isinstance(garde, dict):
                continue
            nom = garde.get("name")
            if isinstance(nom, str) and nom:
                absorbes[nom] = str(garde.get("source") or "")
    return absorbes


def _declencheurs(workflow: dict) -> list[str]:
    """Les declencheurs qui paient la file, pour un workflow lu."""
    on = workflow.get("on")
    if on is None:
        on = workflow.get(True)  # `on:` est le booleain `True` en YAML 1.1
    if not isinstance(on, dict):
        return []
    return [declencheur for declencheur in DECLENCHEURS_DE_FILE if declencheur in on]


def _nom_de_check_run(job: dict, cle: str) -> str:
    """Le nom de check-run rendu par un job : `job.name` sinon la cle."""
    nom = job.get("name")
    return nom if isinstance(nom, str) and nom else cle


def _texte_steps(job: dict) -> str:
    """Le texte des etapes d'un job (le `run:` de chaque etape)."""
    morceaux = []
    for etape in job.get("steps") or []:
        if isinstance(etape, dict):
            morceaux.append(str(etape.get("run") or ""))
    return "\n".join(morceaux)


def _est_hote(job: dict) -> bool:
    """Ce job appelle-t-il la voie rapide (donc : est-il son hote) ?"""
    texte = _texte_steps(job)
    return any(script in texte for script in HOTE_VOIE_RAPIDE)


def _est_suite(job: dict) -> bool:
    """Ce job lance-t-il une suite de tests plutot qu'un garde ?"""
    return "pytest" in _texte_steps(job)


def inventaire(racine: Path) -> list[dict]:
    """Les charges autonomes : une ligne par job autonome.

    Chaque ligne porte le workflow, le job, le nom de check-run rendu, le
    genre (`garde` ou `suite`), les declencheurs qui paient la file, et le
    motif (`job hote` ne figure pas ici : c'est la voie rapide).
    """
    absorbes = noms_absorbes(racine)
    dossier = racine / WORKFLOWS_RELPATH
    lignes: list[dict] = []
    if not dossier.is_dir():
        return lignes
    for fichier in sorted(dossier.glob("*.yml")):
        try:
            workflow = yaml.safe_load(fichier.read_text(encoding="utf-8"))
        except (OSError, yaml.YAMLError):
            continue
        if not isinstance(workflow, dict):
            continue
        declencheurs = _declencheurs(workflow)
        if not declencheurs:
            continue
        for cle, job in (workflow.get("jobs") or {}).items():
            if not isinstance(job, dict):
                continue
            nom = _nom_de_check_run(job, cle)
            if nom in absorbes:
                continue
            if _est_hote(job):
                continue
            lignes.append(
                {
                    "workflow": fichier.name,
                    "job": cle,
                    "check_run": nom,
                    "genre": "suite" if _est_suite(job) else "garde",
                    "declencheurs": declencheurs,
                    "absorbable_par": absorbes.get(nom, ""),
                }
            )
    lignes.sort(key=lambda ligne: (ligne["genre"], ligne["workflow"], ligne["job"]))
    return lignes


def rendre(lignes: list[dict]) -> str:
    """Le tableau de l'inventaire, en markdown."""
    if not lignes:
        return "Aucune charge autonome : tout ce qui reagit a une PR est dans le registre."
    lignes_table = ["| workflow | job | genre | declencheurs |", "|---|---|---|---|"]
    for ligne in lignes:
        declencheurs = ", ".join(ligne["declencheurs"])
        lignes_table.append(
            f"| `{ligne['workflow']}` | `{ligne['job']}` | {ligne['genre']} | {declencheurs} |"
        )
    gardes = sum(1 for ligne in lignes if ligne["genre"] == "garde")
    suites = sum(1 for ligne in lignes if ligne["genre"] == "suite")
    lignes_table.append("")
    lignes_table.append(f"{len(lignes)} charge(s) autonome(s) : {gardes} garde(s), {suites} suite(s).")
    return "\n".join(lignes_table)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", default="", help="Racine du depot (defaut : la racine du module)")
    parser.add_argument("--json", action="store_true", help="Sortie JSON (pour un usage par un autre organe)")
    args = parser.parse_args(argv)

    racine = Path(args.repo_root).resolve() if args.repo_root else _racine_par_defaut()
    lignes = inventaire(racine)
    if args.json:
        print(json.dumps(lignes, ensure_ascii=False, indent=2))
    else:
        print(rendre(lignes))
    return 0


if __name__ == "__main__":
    sys.exit(main())
