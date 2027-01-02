#!/usr/bin/env python3
"""Recense les sites de checkout a historique complet et signale ceux qui n'ont pas de filtre.

Classe de defaut (issue #26383) : une etape `actions/checkout` avec
`fetch-depth: 0` **sans** `filter:` telecharge tous les blobs de
l'historique. Sur un hote dont le lien est facture a l'octet, chaque job se
paie ; sur l'hote `myia-ai-01`, le clone de travail est lui-meme en
`blob:none` (mesure du 02/01) et le depot pese 15,23 Gio en 429 packs.

Pourquoi un parsing YAML et non une fenetre de lignes
------------------------------------------------------
Le decompte historique du dossier (13/11) comptait les sites `fetch-depth: 0`
« visibles dans une fenetre de +/- 4 lignes » : 95 avec filtre, 25 sans.
Cette fenetre est une heuristique, et l'issue le signale elle-meme
(« chaque site doit etre confirme a la main »). Elle compte deux choses
qui ne sont pas des sites :

- une ligne **commentee** (`# fetch-depth: 0` dans un bloc d'explication) ;
- un site dont le `filter: blob:none` est pose plus de 4 lignes plus bas,
  sous un bloc de justification.

Les deux se produisent dans ce depot : sur 207 workflows, le decompte par
fenetre donne 25 « sans filtre » la ou le parsing YAML en donne **1**. Un
organe qui reproduirait la fenetre reproduirait l'erreur ; celui-ci parse le
YAML et ne compte que des etapes reelles.

La justification ecrite : un marqueur explicite
-------------------------------------------------
Le critere de fermeture de l'issue admet trois sorties pour un site a
historique complet : `fetch-depth: 1`, `filter: blob:none`, ou **garder
l'historique complet avec une justification ecrite dans le workflow**. Les
deux premieres se voient dans le YAML ; la troisieme est une decision
humaine, commentee. Elle se reconnait a un marqueur explicite :

    # CHECKOUT-FULL-HISTORY-JUSTIFIED: <raison en une ligne>

place dans le bloc de commentaires de l'etape (fenetre de +/- 12 lignes
autour du `uses:` du checkout). Le marqueur doit porter une raison non
vide : une ligne vide ne justifie rien et le site reste signale. Un site
sans marqueur est signale (fail-CLOSED) : l'absence de justification se
voit, elle ne se suppose pas.

Ce que l'organe ne fait pas
---------------------------
Il ne mesure pas les octets : c'est le role de `measure_checkout_volume.py`
(le contrat « sans reseau » y est explicite). Ici, la question est
binaire et verifiable : **ce site a-t-il un filtre, ou une justification
ecrite ?**

Sortie
------
- `--json` : un objet `{census, findings}` ; `findings` vide = aucun site a
  historique complet sans filtre ni justification.
- sortie standard : le census, puis un site par ligne.
- code de sortie : 0 si aucun site signale et aucun workflow illisible,
  1 sinon.

Usage :

    python scripts/ci/check_checkout_filter.py
    python scripts/ci/check_checkout_filter.py --json
    python scripts/ci/check_checkout_filter.py --workflows-dir <repertoire>
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any

import yaml

# Racine du depot : ce fichier est dans `scripts/ci/`.
RACINE = Path(__file__).resolve().parents[2]
WORKFLOWS_DEFAUT = RACINE / ".github" / "workflows"

PREFIXE_CHECKOUT = "actions/checkout@"
MARQUEUR_JUSTIFICATION = "CHECKOUT-FULL-HISTORY-JUSTIFIED"
FENETRE_JUSTIFICATION = 12

RE_UTILISE_CHECKOUT = re.compile(r"^\s*(?:-\s+)?uses\s*:\s*[\"']?actions/checkout@")
RE_COMMENTAIRE = re.compile(r"^\s*#")


def _fichiers_workflows(repertoire: Path) -> list[Path]:
    """Les fichiers de workflow d'un repertoire, tries par nom (ordre stable)."""
    return sorted(repertoire.glob("*.yml")) + sorted(repertoire.glob("*.yaml"))


def _est_profondeur_complet(valeur: Any) -> bool:
    """`fetch-depth` vaut 0 -- entier ou chaine.

    Une chaine « 0 » compte : YAML la laisse telle quelle quand elle est
    quotee, et un `fetch-depth: "0"` telecharge autant qu'un `fetch-depth: 0`.
    """
    if isinstance(valeur, bool):
        return False
    if isinstance(valeur, int):
        return valeur == 0
    if isinstance(valeur, str):
        return valeur.strip() == "0"
    return False


def _filtre_present(valeur: Any) -> bool:
    """Un `filter:` vide ne filtre rien : il compte comme absent."""
    if valeur is None:
        return False
    if isinstance(valeur, str):
        return bool(valeur.strip())
    return True


def _lignes_utilise_checkout(lignes: list[str]) -> list[int]:
    """Indices (0-based) des lignes `uses: actions/checkout@` reellement actives.

    Les lignes commentees sont exclues : c'est exactement ce que la fenetre
    de lignes du 13/11 comptait comme des sites.
    """
    return [
        numero
        for numero, ligne in enumerate(lignes)
        if RE_UTILISE_CHECKOUT.match(ligne) and not RE_COMMENTAIRE.match(ligne)
    ]


def _justification_proche(lignes: list[str], centre: int) -> str | None:
    """La raison portee par le marqueur de justification, ou None.

    Le marqueur est cherche dans une fenetre de +/- 12 lignes autour du
    `uses:` du checkout ; la fenetre ne sert qu'a **localiser un marqueur
    explicite**, elle n'infere rien. La raison doit suivre le marqueur sur
    la meme ligne et etre non vide.
    """
    debut = max(0, centre - FENETRE_JUSTIFICATION)
    fin = min(len(lignes), centre + FENETRE_JUSTIFICATION + 1)
    for numero in range(debut, fin):
        ligne = lignes[numero]
        if not RE_COMMENTAIRE.match(ligne):
            continue
        position = ligne.find(MARQUEUR_JUSTIFICATION)
        if position < 0:
            continue
        raison = ligne[position + len(MARQUEUR_JUSTIFICATION) :].lstrip(" :-\t")
        if raison.strip():
            return raison.strip()
    return None


def scanner_fichier(chemin: Path) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Scanne un workflow.

    Renvoie `(sites, census)` ou le fichier est illisible ; dans ce cas,
    `sites` contient une entree de type `parse_error` et `census` est vide.
    """
    texte = chemin.read_text(encoding="utf-8", errors="replace")
    lignes = texte.split("\n")
    try:
        document = yaml.safe_load(texte)
    except yaml.YAMLError as exc:
        return (
            [
                {
                    "type": "parse_error",
                    "workflow": chemin.name,
                    "job": None,
                    "step": None,
                    "uses": None,
                    "fetch_depth": None,
                    "detail": str(exc).split("\n")[0],
                }
            ],
            {},
        )

    if not isinstance(document, dict):
        return (
            [
                {
                    "type": "parse_error",
                    "workflow": chemin.name,
                    "job": None,
                    "step": None,
                    "uses": None,
                    "fetch_depth": None,
                    "detail": "la racine du workflow n'est pas un objet",
                }
            ],
            {},
        )

    jobs = document.get("jobs")
    if not isinstance(jobs, dict):
        return [], {}

    census: dict[str, Any] = {
        "workflow": chemin.name,
        "jobs": len(jobs),
        "etapes_checkout": 0,
        "sites_historique_complet": 0,
        "avec_filtre": 0,
        "sans_filtre_justifie": 0,
        "sans_filtre_signale": 0,
    }
    sites: list[dict[str, Any]] = []

    # Les lignes actives `uses: actions/checkout@` et les etapes checkout
    # vues par le parseur se correspondent dans l'ordre du document.
    lignes_checkout = _lignes_utilise_checkout(lignes)
    index_ligne = 0

    for nom_job, job in jobs.items():
        if not isinstance(job, dict):
            continue
        etapes = job.get("steps")
        if not isinstance(etapes, list):
            continue
        for index, etape in enumerate(etapes):
            if not isinstance(etape, dict):
                continue
            uses = etape.get("uses")
            if not isinstance(uses, str) or not uses.startswith(PREFIXE_CHECKOUT):
                continue
            census["etapes_checkout"] += 1
            numero_ligne = (
                lignes_checkout[index_ligne] if index_ligne < len(lignes_checkout) else None
            )
            index_ligne += 1
            # Le pairage doit etre coherent : si la ligne brute ne porte pas
            # la meme action que l'etape lue par le parseur, on renonce a
            # chercher une justification (fail-CLOSED).
            if numero_ligne is not None and uses.split("@", 1)[-1] not in lignes[numero_ligne]:
                numero_ligne = None
            with_ = etape.get("with")
            if not isinstance(with_, dict):
                continue
            profondeur = with_.get("fetch-depth")
            if not _est_profondeur_complet(profondeur):
                continue
            census["sites_historique_complet"] += 1
            if _filtre_present(with_.get("filter")):
                census["avec_filtre"] += 1
                continue
            justification = (
                _justification_proche(lignes, numero_ligne) if numero_ligne is not None else None
            )
            if justification:
                census["sans_filtre_justifie"] += 1
                sites.append(
                    {
                        "type": "site_sans_filtre_justifie",
                        "workflow": chemin.name,
                        "job": str(nom_job),
                        "step": index,
                        "uses": uses,
                        "fetch_depth": profondeur,
                        "detail": justification,
                    }
                )
                continue
            census["sans_filtre_signale"] += 1
            sites.append(
                {
                    "type": "site_sans_filtre",
                    "workflow": chemin.name,
                    "job": str(nom_job),
                    "step": index,
                    "uses": uses,
                    "fetch_depth": profondeur,
                    "detail": "fetch-depth: 0 sans filter: et sans justification ecrite",
                }
            )

    return sites, census


def scanner(repertoire: Path) -> dict[str, Any]:
    """Scanne tous les workflows d'un repertoire.

    Renvoie `{census, findings, justifies}` : `census` agrege les compteurs
    par workflow, `findings` liste les sites a historique complet sans
    filtre ni justification (et les workflows illisibles), `justifies`
    liste les sites qui portent une justification ecrite.
    """
    fichiers = _fichiers_workflows(repertoire)
    findings: list[dict[str, Any]] = []
    justifies: list[dict[str, Any]] = []
    totaux = {
        "workflows": len(fichiers),
        "jobs": 0,
        "etapes_checkout": 0,
        "sites_historique_complet": 0,
        "avec_filtre": 0,
        "sans_filtre_justifie": 0,
        "sans_filtre_signale": 0,
    }
    par_workflow: list[dict[str, Any]] = []

    for chemin in fichiers:
        sites, census = scanner_fichier(chemin)
        findings.extend(site for site in sites if site["type"] != "site_sans_filtre_justifie")
        justifies.extend(site for site in sites if site["type"] == "site_sans_filtre_justifie")
        if not census:
            continue
        par_workflow.append(census)
        for cle in (
            "jobs",
            "etapes_checkout",
            "sites_historique_complet",
            "avec_filtre",
            "sans_filtre_justifie",
            "sans_filtre_signale",
        ):
            totaux[cle] += census[cle]

    return {
        "repertoire": str(repertoire),
        "census": totaux,
        "census_par_workflow": par_workflow,
        "findings": findings,
        "justifies": justifies,
    }


def _formater(rapport: dict[str, Any]) -> str:
    """Rend le rapport en texte lisible."""
    census = rapport["census"]
    lignes = [
        "Census des sites de checkout (parsing YAML, pas de fenetre de lignes)",
        f"  workflows lus                     : {census['workflows']}",
        f"  etapes actions/checkout           : {census['etapes_checkout']}",
        f"  sites a historique complet        : {census['sites_historique_complet']}"
        "   (fetch-depth: 0)",
        f"  ... dont pourvus d'un filter:      : {census['avec_filtre']}",
        f"  ... sans filtre MAIS justifies    : {census['sans_filtre_justifie']}",
        f"  ... sans filtre NI justification  : {census['sans_filtre_signale']}",
    ]
    findings = rapport["findings"]
    if findings:
        lignes.append("")
        lignes.append("Sites a corriger :")
        for finding in findings:
            if finding["type"] == "parse_error":
                lignes.append(f"  [workflow illisible] {finding['workflow']} : {finding['detail']}")
            else:
                lignes.append(
                    f"  {finding['workflow']} job {finding['job']} etape {finding['step']}"
                    f" : {finding['uses']} avec fetch-depth: 0 sans filter:"
                    f" ({finding['detail']})"
                )
    justifies = rapport.get("justifies", [])
    if justifies:
        lignes.append("")
        lignes.append("Sites sans filtre mais justifies (ecrit dans le workflow) :")
        for site in justifies:
            lignes.append(
                f"  {site['workflow']} job {site['job']} etape {site['step']}"
                f" : {site['detail']}"
            )
    return "\n".join(lignes)


def main(argv: list[str] | None = None) -> int:
    """Point d'entree ; renvoie le code de sortie (0 = aucun site signale)."""
    analyseur = argparse.ArgumentParser(
        description=(
            "Recense les sites `actions/checkout` a historique complet (`fetch-depth: 0`) "
            "et signale ceux qui n'ont ni `filter:` ni justification ecrite. Le comptage "
            "se fait par parsing YAML : une ligne commentee n'est pas un site."
        )
    )
    analyseur.add_argument(
        "--workflows-dir",
        type=Path,
        default=WORKFLOWS_DEFAUT,
        help=f"repertoire des workflows (defaut : {WORKFLOWS_DEFAUT})",
    )
    analyseur.add_argument(
        "--json",
        action="store_true",
        help="sortie JSON (census + findings) au lieu du texte",
    )
    arguments = analyseur.parse_args(argv)

    repertoire = arguments.workflows_dir
    if not repertoire.is_dir():
        print(f"ERREUR : repertoire de workflows introuvable : {repertoire}", file=sys.stderr)
        return 2

    rapport = scanner(repertoire)
    if arguments.json:
        print(json.dumps(rapport, ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print(_formater(rapport))
    return 1 if rapport["findings"] else 0


if __name__ == "__main__":
    sys.exit(main())
