#!/usr/bin/env python3
"""Repare les orphelines de la chaine de navigation -- deterministe, par serie.

Pourquoi cet outil existe
-------------------------
`check_notebook_nav_chain.py` REPORTE les orphelines : un carnet d'une serie
qui n'a **aucun lien entrant** intra-serie, dans une serie qui en a plus d'un.
Le constat est juste, mais il ne repare rien : la classe est restee vivante sur
66 carnets / 12 series (#29329).

Reparer une orpheline, ce n'est pas l'ecrire dans le carnet orphelin : c'est
**ecrire le lien chez le carnet qui precede**. Le lecteur suit la navigation
depuis l'entree de la serie ; si rien ne nomme l'orpheline, elle reste
invisible -- que tous les liens resolvent ou non.

L'organe natif existe deja : c'est `check_notebook_nav_chain.py`. Ce fixer
**reutilise ses primitives** (`nav_edges`, `build_graph`, `analyse`) au lieu de
reimplementer la reconnaissance des aretes : si les deux divergent, le fixer
repare une serie que l'organe ne voit pas.

La regle du donneur, par ordre de preuve decroissante
-----------------------------------------------------
1. **Jumeau** -- un membre de la meme serie porte la **meme cle de notion**
   (le nom sans le suffixe de noyau final : `Search-01-StateSpace-Python` et
   `Search-01-StateSpace-CSharp` partagent `Search-01-StateSpace-Python` ; le
   suffixe de langue `_en` compte aussi : `01-1-OpenAI-DALL-E-3` et
   `01-1-OpenAI-DALL-E-3_en` partagent la meme notion). Le lien qui manque
   est alors le lien de VARIANTE, celui que le depot ecrit deja partout sous
   la forme `Version C#` / `Version Rust` / `English →` : le lien APPARTIENT
   au carnet de reference, c'est sa place.

   La LETTRE d'accretion de l'ordinal ne fait pas partie de la notion :
   `SL-01-LogicalLearning` (Python) et `SL-01b-LogicalLearning-Lean` (Lean)
   sont la meme notion dans deux runtimes -- le second se declare lui-meme
   « jumeau natif » du premier (cellule 0, lue le 2026-11-29). La cle de
   notion ne les voit pas (`01` et `01b` different) : c'est `topic_key`
   (sujet + ordinal, lettre ignoree) qui les rapproche, et le lien ecrit
   est alors `Version Lean` -- un lien de VARIANTE. Ecrit `Suivant >>`, il
   mentirait sur la direction : `SL-01` porte deja son cran d'aval (`SL-02`).
   Mesure de l'effet sur le plan complet du 2026-11-29 : **une seule**
   proposition change sur 34 (celle-la).
2. **Reciproque** -- l'orpheline pointe deja vers un membre de sa serie, et ce
   membre ne pointe pas vers elle. L'arete existante PROUVE l'intention : il
   manque l'arete retour. C'est le cas ou le jumeau n'existe pas ou ne peut
   pas porter le lien (son carnet n'a pas de cellule de navigation).
3. **Chaine** -- aucun jumeau, aucune arete reciproque : on rattache l'orpheline
   a son **predecesseur immediat** dans la serie. Le lien ecrit est alors un
   lien de chaine : `Suivant >>`.

   Ce tier est le plus expose : mesure du 2026-11-29 sur `origin/main`, ses
   **16 propositions etaient toutes fausses**. Les quatre conditions qu'il
   exige aujourd'hui sont donc mesurees, pas supposees :

   - l'orpheline **et** le donneur portent un **ordinal de serie** ;
   - le donneur est le membre d'ordinal **strictement inferieur** le plus
     proche (un membre s'intercalant, comme `Actuariat-04` entre `03` et `05`,
     rend le lien faux) ;
   - si ce predecesseur est lui-meme orpheline, il a ete **repaire dans ce
     plan** (sinon le lien partirait d'un carnet inatteignable) ;
   - le donneur ne porte **pas deja** un lien de chaine vers l'aval.

Ce qui n'est **pas** repare par cet outil
-----------------------------------------
- une orpheline dont le donneur n'a **pas** de ligne de navigation : le lien
  serait invente dans une forme qui n'est pas celle du depot ;
- une orpheline dont le donneur porte sa navigation sous forme de **tableau** :
  l'insertion d'un lien dans une rangee de tableau n'est pas mecanique ;
- une orpheline dont le carnet donneur n'est pas **canonique** (la
  re-serialisation ne redonne pas le fichier octet pour octet) : le fixer
  refuse plutot que de reecrire un carnet pour y glisser du churn ;
- une orpheline **generee** (`Notebook-Generated`, `Notebook-Template`,
  `Workbook-Template`, `...-output`) : un artefact n'a pas de place dans un
  fil pedagogique.

Ce refus n'est pas un echec silencieux : il est **publie** (`non_reparable`),
comme le `not_judged` de l'organe.

Portee et garantie
------------------
- Seules des **cellules markdown** sont touchees : aucune cellule de code,
  aucune sortie, aucun `execution_count`. Une edition markdown-only ne rend
  donc **pas** de re-execution C.2 due.
- L'ecriture est **chirurgicale** : le carnet est re-serialise a l'identique
  (`json.dumps(..., indent=1, ensure_ascii=False)` + le saut de ligne final
  d'origine) et **seule** la cellule de navigation change.
- L'ecriture se fait en `write_bytes` : `pathlib.write_text` injecte des CRLF
  sous Windows et deplacerait chaque ligne du carnet.

Modules
-------
Ce point d'entree ne fait que **ecrire** et **compter**. La logique est
repartie dans deux modules voisins, pour rester sous le plafond des 800 lignes
d'un script neuf (`scripts/ci/script_size_ceilings.d/`) :

- `nav_chain_keys.py` -- primitives de cle et d'ancre (notion, ordinal,
  sujet, ancre de navigation, conditions d'ecriture) ;
- `nav_chain_plan.py` -- simulation des aretes et choix du donneur
  (jumeau / reciproque / chaine), verification contre l'organe.

Usage
-----
    # voir le plan sans ecrire (defaut)
    python scripts/notebook_tools/reparation/fix_nav_chain_orphans.py
    # une serie seulement
    python scripts/notebook_tools/reparation/fix_nav_chain_orphans.py --series Search/Part1-Foundations
    # ecrire
    python scripts/notebook_tools/reparation/fix_nav_chain_orphans.py --apply --series Search/Part1-Foundations
    # sortie machine
    python scripts/notebook_tools/reparation/fix_nav_chain_orphans.py --json

Codes de sortie
---------------
    0 -- plan etendu (ou applique) sans refus
    2 -- erreur d'usage ou carnet illisible
    3 -- `--apply` : au moins une ecriture a ete refusee (carnet non canonique,
        forme non geree), OU la garde globale laisse un **residu** de findings
        neufs -- dans ce dernier cas **aucune ecriture** n'est faite. Le refus
        est toujours **publie** dans la sortie.

Voir aussi
----------
- `check_notebook_nav_chain.py` -- l'organe qui REPORTE les orphelines
- `check_notebook_navlinks.py` -- les primitives de liens partagees
- Issue #29329 -- nav-chain : le plan de reparation (fixer, puis fournée par serie)
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import check_notebook_nav_chain as cnc  # noqa: E402
from check_notebook_navlinks import (  # noqa: E402
    _iter_notebooks,
)
from nav_chain_keys import (  # noqa: E402
    _split_source,
    _trailing_newline,
    cell_text,
)
from nav_chain_plan import build_plan  # noqa: E402


def _insert(entry: dict) -> bool:
    """Ecrit le lien chez le donneur. Renvoie True si le carnet a ete ecrit."""
    donor = cnc.REPO_ROOT / entry["donor"]
    raw = donor.read_bytes()
    nb = json.loads(raw.decode("utf-8"))
    cell = nb["cells"][entry["cell"]]
    text = cell_text(cell)
    lines = text.splitlines(keepends=True)
    idx = entry["line"]
    line = lines[idx]
    stripped = line.rstrip("\n")
    newline = line[len(stripped):]
    link = f"[{entry['label']}]({entry['href']})"
    if stripped.rstrip().endswith("|"):
        stripped = stripped.rstrip() + " " + link
    else:
        stripped = stripped.rstrip() + " | " + link
    lines[idx] = stripped + newline
    cell["source"] = _split_source("".join(lines))
    payload = json.dumps(nb, ensure_ascii=False, indent=1) + _trailing_newline(raw)
    donor.write_bytes(payload.encode("utf-8"))
    return True


def _verify(notebooks, series_filter=None) -> dict:
    """Recompte les orphelines apres ecriture (mesure de l'effet reellement obtenu)."""
    # Meme perimetre que le controle : les artefacts generes ne comptent pas
    # comme des crans de chaine (#33215).
    notebooks = cnc.split_artifacts(notebooks)[0]
    inbound, outbound, series = cnc.build_graph(notebooks)
    report = cnc.analyse(inbound, outbound, series)
    orphans = [f["notebook"] for f in report["findings"] if f["kind"] == "orphan_entry"]
    if series_filter:
        orphans = [o for o in orphans
                   if o.rsplit("/", 1)[0] == series_filter
                   or o.rsplit("/", 1)[0].endswith("/" + series_filter)]
    return {"orphans_after": len(orphans), "orphan_list_after": sorted(orphans)}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Repare les orphelines de la chaine de navigation (deterministe).")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--scan", action="store_true",
                      help="affiche le plan sans ecrire (defaut)")
    mode.add_argument("--apply", action="store_true",
                      help="ecrit les liens proposes")
    parser.add_argument("--series", default=None,
                        help="restreint a une serie (chemin repo-relative du dossier)")
    parser.add_argument("--json", action="store_true", help="sortie machine")
    args = parser.parse_args(argv)

    if args.series:
        series_filter = args.series.strip("/").replace("\\", "/")
    else:
        series_filter = None

    notebooks = list(_iter_notebooks(None, tracked_only=True))
    if not notebooks:
        print("error: aucun notebook trouve sous MyIA.AI.Notebooks/", file=sys.stderr)
        return 2

    plan = build_plan(notebooks, series_filter=series_filter)

    if args.apply:
        residual = plan.get("residual") or []
        if residual:
            # La garde globale n'a pas su faire disparaitre le plan : le
            # residu est PUBLIE et l'ecriture est refusee (reserve Hermes du
            # 2026-11-29). Un plan qui laisse des findings neufs ne doit pas
            # pouvoir etre applique par epuisement du compteur de tours.
            print("refus : la garde globale laisse des findings neufs "
                  f"({'; '.join(residual)}) -- aucune ecriture",
                  file=sys.stderr)
            after = None
            rc = 3
        else:
            for entry in plan["repairs"]:
                _insert(entry)
            after = _verify(notebooks, series_filter=series_filter)
            rc = 3 if plan["non_reparable"] else 0
    else:
        after = None
        rc = 0

    if args.json:
        payload = dict(plan)
        if after:
            payload["after"] = after
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    else:
        for entry in plan["repairs"]:
            print(f"[{entry['tier']:>10}] {entry['donor']}")
            print(f"             + [{entry['label']}]({entry['href']})"
                  f"  ->  {entry['target']}  (cellule {entry['cell']}, ligne {entry['line']})")
        for entry in plan["non_reparable"]:
            print(f"[NON REPARABLE] {entry.get('orphan', entry.get('target', '?'))}"
                  f" -- {entry.get('reason', entry.get('refused', ''))}")
        for entry in plan["survivors"]:
            print(f"[SURVIVANTE] {entry['series']}"
                  f" -- {entry['survivor']} (couverture {entry['coverage']},"
                  f" orphelines restantes {entry['orphans_after']})")
        for residue in plan.get("residual") or []:
            print(f"[RESIDU] {residue} -- finding NEUF que le plan laisse derriere lui")
        print()
        print(f"reparations proposees : {len(plan['repairs'])}")
        print(f"orphelines vues       : {len(plan['orphans'])}")
        print(f"non reparables        : {len(plan['non_reparable'])}")
        print(f"residu de la garde    : {len(plan.get('residual') or [])}")
        if after:
            print(f"orphelines apres      : {after['orphans_after']}")

    return rc


if __name__ == "__main__":
    sys.exit(main())
