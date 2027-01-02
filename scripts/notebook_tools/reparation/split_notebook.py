#!/usr/bin/env python
"""Ventiler un carnet en accrétions depuis un plan (#29160, #29185).

Un découpage de behemoth se fait jusqu'ici cellule par cellule a la main :
trois carnets neufs, leurs images et leurs sorties passes par des appels
d'edition, sans preuve que rien ne se soit perdu. Les organes existants
verifient un decoupage deja fait (navlinks, creneaux, forme du README) ;
aucun ne le fait.

Cet organe execute un PLAN. Il ne compose rien : chaque cellule de sortie
est, a l'octet pres, une cellule de la source, ou une cellule markdown
declaree par le plan. Les sorties ne sont jamais lues, reformatees ni
regenerees.

    python scripts/notebook_tools/reparation/split_notebook.py plan.yaml            # dry-run
    python scripts/notebook_tools/reparation/split_notebook.py plan.yaml --apply

Plan (YAML) :

    source: chemin/carnet.ipynb
    outputs:
      - path: chemin/carnet-b.ipynb
        cells:
          - from: [14, 26]          # bornes incluses, indices base 0 de la source
          - markdown: |
              # Titre
    dropped: [53, 54]                # retirees de toute plage ; --allow-drop MOTIF
    rewritten:                       # texte de remplacement d'une cellule MARKDOWN source
      2: |
        ## Plan                      # l'original reste dans l'historique git

Garanties, toutes fail-closed (rc 2, rien ecrit) :

1. CONSERVATION -- toute cellule de la source est placee exactement une fois,
   ou declaree abandonnee (retiree de toute plage). Une cellule oubliee ou
   placee deux fois arrete.
2. IDENTITE -- le JSON de la source doit survivre a une lecture-ecriture a
   l'octet pres, **a un unique saut de ligne final pres** : `NotebookHelper.save()`
   en ajoute un, et 1694 des 2367 carnets du depot le portent (mesure du
   2026-12-03). Sans cette tolerance, l'organe refusait la majorite du corpus,
   y compris les carnets qu'il a lui-meme produits puis sauves par l'outil
   d'edition. La convention d'EOF de la source est conservee a l'ecriture.
   Sinon l'organe refuse, car il ne saurait pas ecrire sans reformater. La
   preuve se rejoue apres ecriture : chaque cellule de sortie venant de la
   source est comparee a son original.
3. PAS DE CODE NEUF -- une cellule declaree par le plan est markdown. Une
   cellule de code non executee ne se commite pas (H.3) ; le code vient de
   la source et la re-execution reste due a la cellule modifiee (C.2).
4. METADONNEES -- chaque sortie herite des metadonnees et de la version
   nbformat de la source ; `papermill` et `language_info.name` ne sont pas
   retouches. Un identifiant est donne aux cellules markdown nouvelles, et
   seulement a elles ; l'unicite des identifiants est verifiee par fichier.
   Une source nbformat < 4.5 n'a pas d'identifiants de cellule : ses
   cellules nouvelles n'en recoivent pas, et un `id` explicite du plan est
   refuse (il rendrait la sortie invalide pour sa version).
5. CHEMINS -- deux sorties au meme chemin sont refusees ; une sortie egale
   au carnet source exige `--allow-in-place MOTIF` (c'est le cas du capstone
   qui garde le nom d'origine) ; une sortie qui remplace un fichier existant
   exige `--overwrite MOTIF`. Le dry-run annonce chaque remplacement par
   `ECRASE`, y compris celui du carnet source : ces deux motifs se donnent
   aussi en dry-run, ou ils ne declenchent aucune ecriture.
6. TOUT OU RIEN -- `--apply` ecrit chaque sortie dans un fichier d'attente
   voisin (`.split-tmp`), relit ces fichiers et rejoue la preuve d'identite
   sur eux. Les cibles ne sont remplacees qu'une fois toutes les preuves
   tenues, le carnet source en dernier ; un echec retire les fichiers
   d'attente et laisse les cibles intactes.

Perimetre volontaire : l'organe ne reecrit ni les titres, ni les liens, ni
les sommaires des cellules deplacees, et ne met pas a jour le README. Ces
reecritures sont du contenu : elles se font ensuite par l'outil dedie, puis
`check_notebook_navlinks.py`, `check_slot_reservation.py` et
`check_readme_series_form.py` jugent le resultat.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
from pathlib import Path
from typing import Any

RC_OK = 0
RC_FINDINGS = 2
ID_RE = re.compile(r"^[a-zA-Z0-9-_]+$")


class PlanError(Exception):
    """Le plan ou la source ne satisfait pas une garantie."""


def load_plan(path: Path) -> dict[str, Any]:
    text = path.read_text(encoding="utf-8")
    if path.suffix.lower() in (".yaml", ".yml"):
        try:
            import yaml  # import local : l'organe reste importable sans PyYAML
        except ImportError as exc:  # pragma: no cover - dependance absente
            raise PlanError(f"PyYAML requis pour un plan {path.suffix}: {exc}") from exc
        plan = yaml.safe_load(text)
    else:
        plan = json.loads(text)
    if not isinstance(plan, dict) or not isinstance(plan.get("outputs"), list) or not plan["outputs"]:
        raise PlanError("le plan doit porter `source` et une liste `outputs` non vide")
    # Un plan YAML lit `rewritten: 2: |` comme une cle ENTIERE ; les indices de
    # cellule se comparant en texte, la reecriture etait alors ignoree en silence.
    if isinstance(plan.get("rewritten"), dict):
        plan["rewritten"] = {str(k): v for k, v in plan["rewritten"].items()}
    return plan


def read_source(path: Path) -> tuple[str, dict[str, Any], bool]:
    """Lit la source. Retourne (brut, notebook, saut_de_ligne_final).

    Un unique saut de ligne final est tolere et rappele a l'appelant, qui le
    reproduit a l'ecriture : c'est la convention de `NotebookHelper.save()`.
    Tout autre ecart (indentation, ordre des cles, double saut) est refuse.
    """
    raw = path.read_bytes().decode("utf-8")
    nb = json.loads(raw)
    final_newline = raw.endswith("\n")
    body = raw[:-1] if final_newline else raw
    if _serialize(nb) != body.encode("utf-8"):
        raise PlanError(
            "identite JSON non verifiee : la source ne survit pas a une "
            "lecture-ecriture indent=1 ; ecrire la reformaterait"
        )
    return raw, nb, final_newline


def _digest(cell: dict[str, Any]) -> str:
    return hashlib.sha256(json.dumps(cell, ensure_ascii=False, sort_keys=True).encode()).hexdigest()


def _serialize(nb: dict[str, Any]) -> bytes:
    return json.dumps(nb, indent=1, ensure_ascii=False).encode("utf-8")


def _has_cell_ids(nb: dict[str, Any]) -> bool:
    """Les identifiants de cellule existent a partir de nbformat 4.5."""
    return (int(nb.get("nbformat", 4)), int(nb.get("nbformat_minor", 0))) >= (4, 5)


def build(plan: dict[str, Any], nb: dict[str, Any], plan_dir: Path, source_path: Path,
          in_place: bool = False, overwrite: bool = False) -> list[dict[str, Any]]:
    """Retourne les sorties construites, avant toute ecriture.

    Refuse : deux sorties au meme chemin ; une sortie egale au carnet source
    sans `in_place` ; une sortie qui ecrase un fichier existant sans `overwrite`.
    """
    total = len(nb["cells"])
    placed: dict[int, list[str]] = {}
    dropped = [int(i) for i in plan.get("dropped", []) or []]
    for i in dropped:
        if not 0 <= i < total:
            raise PlanError(f"dropped: indice {i} hors du carnet (0..{total - 1})")
        placed.setdefault(i, []).append("dropped")

    outputs: list[dict[str, Any]] = []
    targets: dict[Path, str] = {}
    for out in plan["outputs"]:
        rel = out.get("path")
        if not rel:
            raise PlanError("une sortie sans `path`")
        target = (plan_dir / rel).resolve()
        if target in targets:
            raise PlanError(f"chemin de sortie en double : {rel} et {targets[target]}")
        targets[target] = str(rel)
        if target == source_path:
            if not in_place:
                raise PlanError(
                    f"{rel} est le carnet source : l'ecrire en place tronquerait l'original ; "
                    "--allow-in-place MOTIF pour l'autoriser"
                )
        elif target.exists() and not overwrite:
            raise PlanError(f"{rel} existe deja : --overwrite MOTIF pour le remplacer")
        cells: list[dict[str, Any]] = []
        provenance: list[int | None] = []
        rewritten = plan.get("rewritten") or {}
        for key in rewritten:
            i = int(key)
            if not 0 <= i < total:
                raise PlanError(f"rewritten: indice {i} hors du carnet (0..{total - 1})")
            if nb["cells"][i]["cell_type"] != "markdown":
                raise PlanError(f"rewritten: la cellule {i} est de code, seules les cellules markdown se reecrivent")
            if not str(rewritten[key]).strip():
                raise PlanError(f"rewritten: texte de remplacement vide pour la cellule {i}")
        for item in out.get("cells") or []:
            if "from" in item:
                lo, hi = (int(x) for x in item["from"])
                if not (0 <= lo <= hi < total):
                    raise PlanError(f"{rel}: bornes [{lo}, {hi}] hors du carnet (0..{total - 1})")
                for i in range(lo, hi + 1):
                    if i in dropped:
                        continue
                    placed.setdefault(i, []).append(rel)
                    provenance.append(i)
                    if str(i) in rewritten:
                        cells.append({**nb["cells"][i], "metadata": {}, "source": [str(rewritten[str(i)]).strip("\n")]})
                    else:
                        cells.append(nb["cells"][i])
            elif "markdown" in item:
                text = str(item["markdown"]).strip("\n")
                if not text.strip():
                    raise PlanError(f"{rel}: cellule markdown vide declaree")
                if not _has_cell_ids(nb):
                    if item.get("id"):
                        raise PlanError(
                            f"{rel}: identifiant {item['id']!r} declare, mais la source est en nbformat "
                            f"{nb.get('nbformat')}.{nb.get('nbformat_minor')} (identifiants a partir de 4.5)"
                        )
                    cells.append({"cell_type": "markdown", "metadata": {}, "source": [text]})
                    provenance.append(None)
                    continue
                ident = item.get("id") or "split-" + hashlib.sha256(text.encode()).hexdigest()[:12]
                if not ID_RE.match(ident):
                    raise PlanError(f"{rel}: identifiant {ident!r} non conforme nbformat")
                cells.append({"cell_type": "markdown", "id": ident, "metadata": {}, "source": [text]})
                provenance.append(None)
            else:
                raise PlanError(f"{rel}: entree de plan sans `from` ni `markdown` (le code neuf est refuse)")

        seen: set[str] = set()
        for c in cells:
            ident = c.get("id")
            if ident is None:  # nbformat < 4.5 : pas d'identifiant, rien a comparer
                continue
            if ident in seen:
                raise PlanError(f"{rel}: identifiant {ident!r} en double")
            seen.add(ident)
        if not cells:
            raise PlanError(f"{rel}: sortie vide")
        new_nb = {k: (v if k != "cells" else cells) for k, v in nb.items()}
        outputs.append({"path": target, "nb": new_nb, "provenance": provenance,
                        "replaces": target == source_path or target.exists()})
    return outputs


def check_conservation(total: int, placed: dict[int, list[str]], dropped: list[int]) -> list[str]:
    findings = []
    for i in range(total):
        owners = [o for o in placed.get(i, []) if o != "dropped"]
        gone = i in dropped
        if len(owners) > 1:
            findings.append(f"cellule {i} placee {len(owners)} fois : {', '.join(owners)}")
        elif not owners and not gone:
            findings.append(f"cellule {i} sans destination")
    stray = sorted(set(placed) - set(range(total)))
    if stray:
        findings.append(f"indices hors carnet : {stray}")
    return findings


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("plan", type=Path)
    ap.add_argument("--apply", action="store_true", help="ecrire les sorties (defaut : dry-run)")
    ap.add_argument("--allow-drop", metavar="MOTIF", help="motif obligatoire pour `dropped`")
    ap.add_argument("--allow-in-place", metavar="MOTIF", dest="in_place",
                    help="motif obligatoire pour une sortie egale au carnet source "
                         "(avec --apply ; annoncee par le dry-run)")
    ap.add_argument("--overwrite", metavar="MOTIF", dest="overwrite",
                    help="motif obligatoire pour le remplacement d'un fichier existant "
                         "(avec --apply ; annonce par le dry-run)")
    args = ap.parse_args(argv)

    try:
        plan = load_plan(args.plan)
        plan_dir = args.plan.resolve().parent
        source_path = (plan_dir / plan["source"]).resolve()
        _, nb, final_newline = read_source(source_path)
        dropped = [int(i) for i in plan.get("dropped", []) or []]
        if dropped and not args.allow_drop:
            raise PlanError(f"{len(dropped)} cellule(s) abandonnee(s) sans --allow-drop MOTIF")
        outputs = build(plan, nb, plan_dir, source_path, bool(args.in_place),
                        bool(args.overwrite) or not args.apply)
    except (PlanError, OSError, ValueError) as exc:
        print(f"split_notebook: REFUSE -- {exc}")
        return RC_FINDINGS

    placed: dict[int, list[str]] = {}
    for out in outputs:
        for i in out["provenance"]:
            if i is not None:
                placed.setdefault(i, []).append(str(out["path"]))
    findings = check_conservation(len(nb["cells"]), placed, dropped)
    for f in findings:
        print(f"split_notebook: CONSERVATION -- {f}")
    if findings:
        return RC_FINDINGS

    for out in outputs:
        moved = sum(i is not None for i in out["provenance"])
        print(f"{out['path'].name}: {len(out['nb']['cells'])} cellules "
              f"({moved} de la source, {len(out['nb']['cells']) - moved} markdown du plan)")
        if out["replaces"]:
            print(f"  ECRASE {'le carnet source' if out['path'] == source_path.resolve() else 'un fichier existant'}"
                  f" : {out['path']}")
    if not args.apply:
        print("dry-run : rien ecrit")
        return RC_OK

    # Garantie 6 : toutes les sorties passent par un fichier d'attente relu
    # avant qu'une seule cible soit remplacee. Le carnet source, s'il est
    # une sortie, est remplace en dernier.
    rewritten_keys = set(plan.get("rewritten") or {})
    ordered = sorted(outputs, key=lambda o: o["path"] == source_path)
    staged: list[tuple[Path, Path]] = []
    try:
        for out in ordered:
            stage = out["path"].with_name(out["path"].name + ".split-tmp")
            out["path"].parent.mkdir(parents=True, exist_ok=True)
            stage.write_bytes(_serialize(out["nb"]) + (b"\n" if final_newline else b""))
            staged.append((stage, out["path"]))
            reread = json.loads(stage.read_bytes().decode("utf-8"))
            for cell, i in zip(reread["cells"], out["provenance"]):
                if i is None or str(i) in rewritten_keys:
                    continue
                if _digest(cell) != _digest(nb["cells"][i]):
                    raise PlanError(f"IDENTITE -- {out['path'].name}: cellule d'origine {i} alteree")
    except (PlanError, OSError, ValueError) as exc:
        for stage, _ in staged:
            stage.unlink(missing_ok=True)
        print(f"split_notebook: {exc} ; aucune cible remplacee")
        return RC_FINDINGS
    for stage, target in staged:
        os.replace(stage, target)
    print("aplique")
    return RC_OK


if __name__ == "__main__":
    sys.exit(main())
