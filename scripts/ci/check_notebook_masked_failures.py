#!/usr/bin/env python3
"""Detecte les ECHECS MASQUES d'un carnet : un verdict d'echec rendu en TEXTE
alors que le carnet rapporte un succes.

Le trou que cet organe ferme est mesurable : le carnet
`MyIA.AI.Notebooks/ML/OrchestrationAgents/Day5-DS-Star/OA-11-Planner-Coder-Loop-Python.ipynb`
renvoie `'Max iterations atteint'` comme un VERDICT (une valeur), l'affiche
dans une sortie `stream`, et le rejeu se termine avec `rc=0` : la CI voit du
vert, la leg pedagogique a echoue. L'echec etait dans la sortie, personne ne
le regardait.

Deux regles :

- **R1 (bloquante)** : une sortie du carnet porte un MARQUEUR d'echec (un
  verdict d'echec rendu en texte) alors que le carnet ne contient AUCUNE
  sortie de type `error` : l'echec a ete MASQUE. C'est l'etat qui doit
  rendre la CI rouge.
- **R2 (diagnostique)** : une cellule de code RENVOIE un verdict d'echec
  comme une valeur (`return {'success': False, ...}`) sans le lever : le
  carnet PEUT masquer un echec. Ce n'est pas bloquant par defaut (le carnet
  peut reussir) ; `--strict` le rend bloquant.

Le marqueur est un SIGNE, pas une exception : un carnet qui leve son echec
produit une sortie `error`, qui n'est jamais un masque.

Sorties : 0 = aucun constat bloquant, 1 = constats bloquants, 2 = panne
d'instrument (carnet illisible ou invalide).
"""

from __future__ import annotations

import argparse
import ast
import json
import sys
import warnings
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Sequence

# Les marqueurs d'un echec MASQUE : un verdict d'echec rendu en TEXTE. Le
# second est generique (une traceback imprimée est une exception masquee) ;
# le premier est celui mesure sur OA-11 (leg DS-STAR, boucle epuisee).
MARQUEURS_DEFAUT: tuple[str, ...] = (
    "Max iterations atteint",
    "Traceback (most recent call last)",
)


@dataclass(frozen=True)
class Constat:
    """Un constat porte par un carnet."""

    carnet: str
    regle: str
    cellule: int | None
    detail: str

    def en_ligne(self) -> str:
        cellule = "?" if self.cellule is None else str(self.cellule)
        return f"{self.carnet} [{self.regle}] cellule {cellule} : {self.detail}"


class PanneInstrument(Exception):
    """Le carnet ne peut pas etre lu : l'organe s'arrete (rc=2)."""


def _sorties(chemin: Path) -> list[tuple[int, dict]]:
    """Les sorties d'un carnet, avec l'index de leur cellule.

    L'index est ce qui rend le constat actionnable : un masque nomme la
    cellule (et donc la ligne a lire), pas seulement le carnet.
    """
    try:
        texte = chemin.read_text(encoding="utf-8")
    except OSError as exc:
        raise PanneInstrument(f"{chemin} : illisible ({exc})") from exc
    try:
        carnet = json.loads(texte)
    except json.JSONDecodeError as exc:
        raise PanneInstrument(f"{chemin} : JSON invalide ({exc})") from exc
    if not isinstance(carnet, dict) or not isinstance(carnet.get("cells"), list):
        raise PanneInstrument(f"{chemin} : structure de carnet invalide")
    sorties: list[tuple[int, dict]] = []
    for index, cellule in enumerate(carnet["cells"]):
        if not isinstance(cellule, dict):
            continue
        for sortie in cellule.get("outputs") or []:
            if isinstance(sortie, dict):
                sorties.append((index, sortie))
    return sorties


def _texte_sortie(sortie: dict) -> str:
    """Le texte porte par une sortie (stream, display_data, error)."""
    morceaux: list[str] = []
    texte = sortie.get("text")
    if isinstance(texte, list):
        morceaux.extend(str(morceau) for morceau in texte)
    elif isinstance(texte, str):
        morceaux.append(texte)
    data = sortie.get("data")
    if isinstance(data, dict):
        for cle in ("text/plain", "text/markdown"):
            valeur = data.get(cle)
            if isinstance(valeur, list):
                morceaux.extend(str(morceau) for morceau in valeur)
            elif isinstance(valeur, str):
                morceaux.append(valeur)
    traceback = sortie.get("traceback")
    if isinstance(traceback, list):
        morceaux.extend(str(ligne) for ligne in traceback)
    return "\n".join(morceaux)


def _a_une_sortie_d_erreur(sorties: Sequence[tuple[int, dict]]) -> bool:
    return any(sortie.get("output_type") == "error" for _, sortie in sorties)


def constats_masques(
    chemin: Path,
    marqueurs: Sequence[str] = MARQUEURS_DEFAUT,
) -> list[Constat]:
    """R1 : les echecs masques par les sorties d'un carnet."""
    constats: list[Constat] = []
    chemin = Path(chemin)
    sorties = _sorties(chemin)
    if _a_une_sortie_d_erreur(sorties):
        # Le carnet a leve son echec : rien n'est masque.
        return constats
    for index, sortie in sorties:
        if sortie.get("output_type") == "error":
            continue
        texte = _texte_sortie(sortie)
        for marqueur in marqueurs:
            if marqueur in texte:
                constats.append(Constat(
                    carnet=str(chemin),
                    regle="R1-MASQUE",
                    cellule=index,
                    detail=(
                        f"la sortie porte le marqueur d'echec {marqueur!r} "
                        "alors que le carnet ne contient aucune sortie "
                        "'error' : l'echec est masque (rc=0)"
                    ),
                ))
                break
    return constats


def _retourne_un_verdict_d_echec(source: str) -> str | None:
    """Le detail d'un `return` qui rend un verdict d'echec, ou None.

    Regle AST etroite : le `return` rend un DICTIONNAIRE litteral dont une
    cle 'success' a pour valeur `False`. C'est la forme mesuree sur OA-11
    (`return {'success': False, 'error': 'Max iterations atteint', ...}`).
    Un carnet qui leve (`raise`) ne la remplit pas.
    """
    try:
        with warnings.catch_warnings():
            # Les sources de carnet contiennent des fragments non-Python
            # (magic de cellule, f-strings de trace) : leurs SyntaxWarning
            # ne disent rien du carnet et polluent la sortie de l'organe.
            warnings.simplefilter("ignore")
            arbre = ast.parse(source)
    except SyntaxError:
        return None
    except ValueError:
        return None
    for noeud in ast.walk(arbre):
        if not isinstance(noeud, ast.Return) or noeud.value is None:
            continue
        valeur = noeud.value
        if not isinstance(valeur, ast.Dict):
            continue
        for cle, item in zip(valeur.keys, valeur.values):
            if not isinstance(cle, ast.Constant) or cle.value != "success":
                continue
            if isinstance(item, ast.Constant) and item.value is False:
                return "return {'success': False, ...} : le verdict d'echec est rendu en VALEUR"
    return None


def constats_diagnostiques(chemin: Path) -> list[Constat]:
    """R2 : les cellules qui rendent un verdict d'echec en valeur."""
    constats: list[Constat] = []
    chemin = Path(chemin)
    try:
        texte = chemin.read_text(encoding="utf-8")
    except OSError as exc:
        raise PanneInstrument(f"{chemin} : illisible ({exc})") from exc
    try:
        carnet = json.loads(texte)
    except json.JSONDecodeError as exc:
        raise PanneInstrument(f"{chemin} : JSON invalide ({exc})") from exc
    if not isinstance(carnet, dict) or not isinstance(carnet.get("cells"), list):
        raise PanneInstrument(f"{chemin} : structure de carnet invalide")
    for index, cellule in enumerate(carnet["cells"]):
        if not isinstance(cellule, dict) or cellule.get("cell_type") != "code":
            continue
        source = "".join(cellule.get("source") or [])
        detail = _retourne_un_verdict_d_echec(source)
        if detail is None:
            continue
        constats.append(Constat(
            carnet=str(chemin),
            regle="R2-VERDICT-EN-VALEUR",
            cellule=index,
            detail=detail,
        ))
    return constats


def _carnets(cibles: Iterable[Path]) -> list[Path]:
    """Les carnets vises, dedupliques, dans un ordre stable."""
    vus: dict[str, Path] = {}
    for cible in cibles:
        if cible.is_dir():
            for carnet in sorted(cible.rglob("*.ipynb")):
                vus.setdefault(str(carnet), carnet)
        else:
            vus.setdefault(str(cible), cible)
    return list(vus.values())


def _relatif(chemin: str | Path, racine: Path) -> str:
    try:
        return Path(chemin).relative_to(racine).as_posix()
    except ValueError:
        return str(chemin)


def main(argv: Sequence[str] | None = None) -> int:
    parseur = argparse.ArgumentParser(
        description=(
            "Detecte les echecs masques d'un carnet : un verdict d'echec "
            "rendu en texte alors que le carnet rapporte un succes."
        )
    )
    parseur.add_argument("cibles", nargs="+", type=Path,
                         help="carnets ou dossiers de carnets")
    parseur.add_argument("--marker", action="append", default=None,
                         help="marqueur d'echec masque (repetable)")
    parseur.add_argument("--strict", action="store_true",
                         help="rend R2 (verdict rendu en valeur) bloquant")
    parseur.add_argument("--json", action="store_true",
                         help="sortie JSON")
    args = parseur.parse_args(argv)

    marqueurs = tuple(args.marker) if args.marker else MARQUEURS_DEFAUT
    racine = Path(__file__).resolve().parents[2]

    bloquants: list[Constat] = []
    diagnostiques: list[Constat] = []
    try:
        for carnet in _carnets(args.cibles):
            for constat in constats_masques(carnet, marqueurs):
                bloquants.append(Constat(
                    carnet=_relatif(constat.carnet, racine),
                    regle=constat.regle,
                    cellule=constat.cellule,
                    detail=constat.detail,
                ))
            for constat in constats_diagnostiques(carnet):
                diagnostiques.append(Constat(
                    carnet=_relatif(constat.carnet, racine),
                    regle=constat.regle,
                    cellule=constat.cellule,
                    detail=constat.detail,
                ))
    except PanneInstrument as exc:
        print(f"[ERREUR] {exc}", file=sys.stderr)
        return 2

    if args.strict:
        bloquants.extend(diagnostiques)
        diagnostiques = []

    if args.json:
        print(json.dumps({
            "bloquants": [
                {"carnet": c.carnet, "regle": c.regle, "cellule": c.cellule,
                 "detail": c.detail}
                for c in bloquants
            ],
            "diagnostiques": [
                {"carnet": c.carnet, "regle": c.regle, "cellule": c.cellule,
                 "detail": c.detail}
                for c in diagnostiques
            ],
        }, ensure_ascii=False, indent=2))
    else:
        for constat in bloquants:
            print(f"[BLOQUANT] {constat.en_ligne()}")
        for constat in diagnostiques:
            print(f"[DIAGNOSTIC] {constat.en_ligne()}")
        if not bloquants and not diagnostiques:
            print("Aucun echec masque, aucun verdict rendu en valeur.")

    return 1 if bloquants else 0


if __name__ == "__main__":
    raise SystemExit(main())
