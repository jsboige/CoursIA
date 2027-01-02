"""Témoin 9×9 non dégénéré de T7 étape 2 (#29197) — certification Python.

`Sudoku/StalledUnique.lean` formalise un état d'arrêt 9×9 (23 cases vides,
48 candidats) dont les prémisses des deux singles sont réfutées par le noyau
Lean. Ce script certifie le reste de la transcription, qui n'est pas prouvé
en Lean :

1. la solution témoin est une solution des 27 portées et concorde avec l'état ;
2. l'état a **exactement une** solution (comptage borné à 2) — l'unicité est
   donc certifiée ici, pas dans le lake ;
3. chaque case libre a au moins deux candidats ;
4. aucun naked single ni hidden single : aucune case libre n'a un candidat
   unique, aucune valeur n'a une seule place candidate dans une portée.

Usage : `python scripts/stalled_unique_witness.py` (exit 0 si tout est vérifié).
"""

from __future__ import annotations

from pathlib import Path

ETAT = "807693004432870009609020837583107902764952381921308005105036098206780153308010406"
PUZZLE = "807090004430870009000000830000000000060002001920308000000006090200700103308010400"
SOLUTION = "857693214432871569619425837583167942764952381921348675145236798296784153378519426"

LATTICE = Path(__file__).resolve().parents[1] / "sudoku_lean" / "Sudoku" / "StalledUnique.lean"


def voisins(idx: int) -> set[int]:
    r, c = divmod(idx, 9)
    s: set[int] = set()
    for k in range(9):
        s.add(r * 9 + k)
        s.add(k * 9 + c)
    br, bc = 3 * (r // 3), 3 * (c // 3)
    for dr in range(3):
        for dc in range(3):
            s.add((br + dr) * 9 + bc + dc)
    s.discard(idx)
    return s


def compter_solutions(grille: str, borne: int = 2) -> list[str]:
    g = [int(ch) for ch in grille]
    vides = [i for i, v in enumerate(g) if v == 0]
    trouves: list[str] = []

    def rec(k: int) -> None:
        if len(trouves) >= borne:
            return
        if k == len(vides):
            trouves.append("".join(str(v) for v in g))
            return
        i = vides[k]
        interdits = {g[j] for j in voisins(i) if g[j] != 0}
        for v in range(1, 10):
            if v not in interdits:
                g[i] = v
                rec(k + 1)
                g[i] = 0
                if len(trouves) >= borne:
                    return

    rec(0)
    return trouves


def portees() -> list[set[int]]:
    res: list[set[int]] = []
    for r in range(9):
        res.append({r * 9 + k for k in range(9)})
    for c in range(9):
        res.append({k * 9 + c for k in range(9)})
    for b in range(9):
        br, bc = 3 * (b // 3), 3 * (b % 3)
        res.append({(br + dr) * 9 + bc + dc for dr in range(3) for dc in range(3)})
    return res


def candidats(grille: str) -> dict[int, list[int]]:
    g = [int(ch) for ch in grille]
    res: dict[int, list[int]] = {}
    for i in range(81):
        if g[i] == 0:
            interdits = {g[j] for j in voisins(i) if g[j] != 0}
            res[i] = [v for v in range(1, 10) if v not in interdits]
    return res


def main() -> None:
    assert len(ETAT) == 81 and ETAT.count("0") == 23
    assert len(SOLUTION) == 81 and "0" not in SOLUTION

    # (1) solution et accord avec l'état.
    for i, ch in enumerate(ETAT):
        if ch != "0":
            assert SOLUTION[i] == ch, f"case {i} : solution {SOLUTION[i]} != etat {ch}"
    for s in portees():
        assert len({SOLUTION[i] for i in s}) == 9, "portée non tous-distincte"

    # (2) unicité, comptage borné à 2.
    sols = compter_solutions(ETAT)
    assert len(sols) == 1, f"unicité non certifiée : {len(sols)} solutions"
    assert sols[0] == SOLUTION, "la solution comptée diffère de la solution témoin"

    # (3)+(4) candidats.
    cands = candidats(ETAT)
    assert len(cands) == 23
    assert sum(len(v) for v in cands.values()) == 48
    assert all(len(v) >= 2 for v in cands.values()), "une case libre à candidat unique"
    for s in portees():
        for v in range(1, 10):
            places = [i for i in s if v in cands.get(i, [])]
            assert len(places) != 1, f"hidden single : valeur {v} unique en {s}"

    # Le puzzle d'origine se complete en l'état d'arrêt.
    for i, ch in enumerate(PUZZLE):
        if ch != "0":
            assert ETAT[i] == ch, f"case {i} : etat {ETAT[i]} != puzzle {ch}"

    # Le fichier Lean porte bien ces deux grilles (transcription constatée).
    if LATTICE.exists():
        texte = LATTICE.read_text(encoding="utf-8")
        assert ETAT in texte and SOLUTION in texte, "grille absente du module Lean"

    print(f"etat      : {ETAT}")
    print(f"solution  : {SOLUTION} (unique, comptage borne a 2)")
    print("cases vides : 23 ; candidats totaux : 48 ; aucun naked ni hidden single")


if __name__ == "__main__":
    main()
