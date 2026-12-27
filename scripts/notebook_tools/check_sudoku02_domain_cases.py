#!/usr/bin/env python3
"""Rejoue les cas de domaine du carnet Sudoku-02-DancingLinks-Python.

Le carnet `Sudoku-02-DancingLinks-Python.ipynb` valide l'entree du solveur
(forme, domaine 1..9, conflits) et convertit les valeurs en entiers Python
avant de calculer les quatre indices de colonne de la couverture exacte.
L'attestation de parite du triplet (0033) annoncait « 13 cas de domaine,
dont numpy int8, uint8 et int64 » sans artefact de rejeu : la revue ne
pouvait pas les rejouer, et lisait par ailleurs que l'indice de colonne de
bloc atteint 323 -- au-dela des domaines `int8` (127) et `uint8` (255).

Cet organe rend ces cas REJOUABLES par n'importe qui : il charge les
cellules de code qui definissent les classes directement depuis le carnet
commite, rejoue les cas, et MESURE le debordement d'index que la conversion
`int(cell_value)` evite.

Ce que la mesure etablit :

  - l'indice de colonne de bloc vaut au plus 243 + 8*9 + 8 = **323** ;
  - `int8` (max 127) et `uint8` (max 255) ne le portent pas ;
  - sur des operandes in-domaines, NumPy ecrase silencieusement : 243 + 72 + 8
    donne **67** en `uint8` (donc une AUTRE colonne) et **-56** en `int8` ;
  - la construction d'un scalaire hors domaine est refusee en NumPy 2.x
    (`OverflowError`), elle n'ecrase pas.

Usage :
    python scripts/notebook_tools/check_sudoku02_domain_cases.py
    python scripts/notebook_tools/check_sudoku02_domain_cases.py --json

Sortie : un rapport par cas (nom, attendu, obtenu, verdict) et la mesure du
debordement. Code de sortie 1 si une verification echoue, 2 si le carnet ou
NumPy sont illisibles (fail-CLOSED : rien n'est affirme qui n'ait ete
mesure).
"""
from __future__ import annotations

import argparse
import json
import pathlib
import sys
from typing import Any

RACINE = pathlib.Path(__file__).resolve().parents[2]
CARNET = RACINE / "MyIA.AI.Notebooks" / "Sudoku" / "Sudoku-02-DancingLinks-Python.ipynb"

# Les cellules de code qui definissent les classes du carnet. Elles sont
# selectionnees par leur CONTENU (presence de `class `), pas par un rang :
# un rang casse des la premiere cellule inseree dans le carnet.
MARQUEURS_CLASSES = ("DancingLinksNode", "DancingLinks", "SudokuGrid", "DLXSudokuSolver")


def charger_classes(carnet: pathlib.Path) -> dict[str, Any]:
    """Charge, depuis le carnet, les cellules de code qui definissent les classes.

    Le carnet est execute cellule par cellule, dans l'ordre du fichier, et
    uniquement pour les cellules de code : le benchmark et les cellules de
    puzzle ne sont pas joues (ils sont lents et sans rapport avec le domaine).
    """
    brut = carnet.read_bytes()
    donnees = json.loads(brut.decode("utf-8"))
    espace: dict[str, Any] = {}
    jouees: list[int] = []
    for rang, cellule in enumerate(donnees.get("cells", [])):
        if cellule.get("cell_type") != "code":
            continue
        source = "".join(cellule.get("source", []))
        if "class " not in source:
            continue
        exec(compile(source, f"{carnet.name} cellule {rang}", "exec"), espace)
        jouees.append(rang)
    manquants = [nom for nom in MARQUEURS_CLASSES if nom not in espace]
    if manquants:
        raise RuntimeError(
            f"classes absentes du carnet {carnet.name} : {', '.join(manquants)} "
            f"(cellules de code jouees : {jouees})"
        )
    return espace


def grille_complete() -> list[list[int]]:
    """Une grille 9x9 valide et complete (solution de reference)."""
    return [[(3 * r + r // 3 + c) % 9 + 1 for c in range(9)] for r in range(9)]


class Journal:
    """Collecte les verifications et leur verdict."""

    def __init__(self) -> None:
        self.cas: list[dict[str, str]] = []

    def verifier(self, nom: str, attendu: Any, obtenu: Any) -> None:
        self.cas.append({
            "cas": nom,
            "attendu": str(attendu),
            "obtenu": str(obtenu),
            "verdict": "OK" if str(attendu) == str(obtenu) else "ECHEC",
        })

    @property
    def echecs(self) -> list[dict[str, str]]:
        return [cas for cas in self.cas if cas["verdict"] != "OK"]


def rejouer(espace: dict[str, Any], journal: Journal) -> dict[str, Any]:
    """Rejoue les 13 cas de domaine et mesure le debordement d'index."""
    SudokuGrid = espace["SudokuGrid"]
    DLXSudokuSolver = espace["DLXSudokuSolver"]
    solveur = DLXSudokuSolver()
    complete = grille_complete()

    def refusee(grille: Any) -> bool:
        """Une grille refusee : ni coherente, ni soluble."""
        g = SudokuGrid(grille)
        return (not g.is_consistent()) and solveur.solve(g) is None

    # 1-2 : grille complete valide
    g = SudokuGrid(complete)
    journal.verifier("1. grille complete : is_consistent", True, g.is_consistent())
    journal.verifier("2. grille complete : is_valid", True, g.is_valid())
    resolue = solveur.solve(g)
    journal.verifier("2b. grille complete : solve() retrouve la solution", True,
                     resolue is not None and resolue.cells == complete)

    # 3-4 : valeurs hors domaine
    for valeur in (10, -1):
        hors = [[valeur if v == 9 else v for v in ligne] for ligne in complete]
        journal.verifier(f"3. valeur {valeur} : refusee (ni coherente ni soluble)",
                         True, refusee(hors))

    # 5 : grille partielle (un zero) -> resolue
    partielle = [ligne[:] for ligne in complete]
    partielle[8][8] = 0
    gp = SudokuGrid(partielle)
    journal.verifier("5. grille partielle : is_consistent", True, gp.is_consistent())
    journal.verifier("5b. grille partielle : is_valid (complete ?)", False, gp.is_valid())
    rep = solveur.solve(gp)
    journal.verifier("5c. grille partielle : solve() complete la grille", True,
                     rep is not None and rep.is_valid() and rep.cells == complete)

    # 6 : dimensions incorrectes
    court = [ligne[:] for ligne in complete]
    court[0] = court[0][:8]
    journal.verifier("6. ligne de 8 cases : refusee", True, refusee(court))

    # 7-9 : conflits ligne / colonne / bloc
    conflit_ligne = [ligne[:] for ligne in complete]
    conflit_ligne[1][0] = conflit_ligne[1][1]
    conflit_colonne = [ligne[:] for ligne in complete]
    conflit_colonne[1][0] = conflit_colonne[2][0]
    conflit_bloc = [ligne[:] for ligne in complete]
    conflit_bloc[0][0] = conflit_bloc[1][1]
    journal.verifier("7. conflit dans une ligne : refusee", True, refusee(conflit_ligne))
    journal.verifier("8. conflit dans une colonne : refusee", True, refusee(conflit_colonne))
    journal.verifier("9. conflit dans un bloc : refusee", True, refusee(conflit_bloc))

    # 10-12 : grilles NumPy (int8, uint8, int64)
    try:
        import numpy as np
    except ImportError as exc:  # pragma: no cover - dependance de l'environnement
        raise RuntimeError(f"NumPy est requis pour les cas de domaine : {exc}") from exc

    for dtype in (np.int8, np.uint8, np.int64):
        tableau = np.array(complete, dtype=dtype)
        gs = SudokuGrid(tableau.tolist())
        journal.verifier(f"10. numpy {dtype.__name__} : is_consistent", True,
                         gs.is_consistent())
        r = solveur.solve(gs)
        journal.verifier(f"11. numpy {dtype.__name__} : solve() retrouve la solution",
                         True, r is not None and r.cells == complete)

    # 13 : numpy int8, valeur hors domaine
    tableau = np.array(complete, dtype=np.int8)
    tableau[0, 0] = 10
    g13 = SudokuGrid(tableau.tolist())
    journal.verifier("13. numpy int8, valeur 10 : refusee", True,
                     (not g13.is_consistent()) and solveur.solve(g13) is None)

    return mesurer_debordement(solveur, np)


def mesurer_debordement(solveur: Any, np: Any) -> dict[str, Any]:
    """Mesure l'ecrasement que la conversion `int(cell_value)` evite."""
    box, valeur = 8, 9
    indices = solveur._get_columns(8, 8, valeur)
    attendu = 243 + box * 9 + (valeur - 1)

    def construction(dtype: Any) -> str:
        try:
            return str(int(dtype(243 + box * 9) + (dtype(valeur) - 1)))
        except OverflowError as exc:
            return f"OverflowError: {exc}"

    # L'ecrasement SILENCIEUX se voit sur des operandes in-domaines : numpy 2.x
    # refuse la construction hors domaine, mais l'arithmetique deborde.
    with np.errstate(over="ignore"):
        ecrasement_uint8 = int(np.uint8(243) + np.uint8(72) + np.uint8(8))
        somme_int8 = int(np.int8(100) + np.int8(100))

    return {
        "indice_max_de_colonne": max(indices),
        "cols_cellule_8_8_valeur_9": indices,
        "indice_attendu_avec_arithmetique_python": attendu,
        "construction_int8_hors_domaine": construction(np.int8),
        "construction_uint8_hors_domaine": construction(np.uint8),
        "ecrasement_uint8_sur_operandes_in_domaines": ecrasement_uint8,
        "somme_int8_100_plus_100": somme_int8,
        "uint8_pointe_sur_une_autre_colonne": ecrasement_uint8 != attendu,
        "int8_porte_le_max": max(indices) <= 127,
        "uint8_porte_le_max": max(indices) <= 255,
    }


def main(argv: list[str] | None = None) -> int:
    analyseur = argparse.ArgumentParser(description=__doc__)
    analyseur.add_argument("--json", action="store_true",
                           help="sortie machine (JSON) au lieu du rapport lisible")
    analyseur.add_argument("--notebook", type=pathlib.Path, default=CARNET,
                           help="chemin du carnet (defaut : le carnet du depot)")
    args = analyseur.parse_args(argv)

    try:
        espace = charger_classes(args.notebook)
    except (OSError, json.JSONDecodeError, RuntimeError) as exc:
        print(f"ERREUR : carnet illisible -- {exc}", file=sys.stderr)
        return 2

    journal = Journal()
    try:
        mesure = rejouer(espace, journal)
    except RuntimeError as exc:
        print(f"ERREUR : {exc}", file=sys.stderr)
        return 2

    rapport = {"cas": journal.cas, "mesure": mesure}
    if args.json:
        print(json.dumps(rapport, ensure_ascii=False, indent=1))
    else:
        print("=== 13 cas de domaine ===")
        for cas in journal.cas:
            print(f"[{cas['verdict']:<5}] {cas['cas']:<62} "
                  f"attendu={cas['attendu']} | obtenu={cas['obtenu']}")
        print(f"\n{len(journal.cas)} verifications, {len(journal.echecs)} echec(s)")
        print("\n=== mesure du debordement d'index ===")
        for cle, valeur in mesure.items():
            print(f"  {cle}: {valeur}")

    return 1 if journal.echecs else 0


if __name__ == "__main__":
    sys.exit(main())
