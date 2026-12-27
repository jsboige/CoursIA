#!/usr/bin/env python3
"""Reference NumPy du temoin `fnp-*` (FrankenNumPy).

Calcule, sur les memes entrees que le temoin Rust (`src/main.rs`), les valeurs
de reference de la bibliotheque source. Le format de sortie est celui du cote
Rust, pour que le comparateur (`run_witness.py`) les lise de la meme facon :

    CAS <cas> <metrique> numpy OK <valeurs...>
    CAS <cas> <metrique> numpy ERR:<NomDeLErreur>

Usage :

    python -I reference_numpy.py [entrees.txt]
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

#: Taille d'un element `f64` en octets, pour les strides compares en octets.
TAILLE_F64 = 8


class Cas:
    """Un cas du fichier d'entrees : une matrice, un vecteur, un identifiant."""

    def __init__(self, identifiant: str) -> None:
        self.id = identifiant
        self.lignes = 0
        self.colonnes = 0
        self.matrice: list[float] = []
        self.vecteur: list[float] = []

    def matrice_numpy(self) -> np.ndarray:
        """La matrice du cas, en `numpy` (rangee par rangee)."""
        return np.array(self.matrice, dtype=float).reshape(self.lignes, self.colonnes)


def analyser(texte: str) -> list[Cas]:
    """Lit le fichier d'entrees ; meme grammaire que le lecteur Rust."""
    cas: list[Cas] = []
    courant: Cas | None = None
    section = 0
    for ligne in texte.splitlines():
        ligne = ligne.strip()
        if not ligne or ligne.startswith("#"):
            continue
        mots = ligne.split()
        if mots[0] == "CAS":
            courant = Cas(mots[1] if len(mots) > 1 else "")
            section = 0
        elif mots[0] == "M":
            courant.lignes = int(mots[1])
            courant.colonnes = int(mots[2])
            section = 1
        elif mots[0] == "V":
            section = 2
        elif mots[0] == "END":
            if courant is not None:
                cas.append(courant)
            courant = None
            section = 0
        else:
            valeurs = [float(v) for v in mots]
            if courant is None:
                continue
            if section == 1:
                courant.matrice.extend(valeurs)
            elif section == 2:
                courant.vecteur.extend(valeurs)
    return cas


def emettre(cas: str, metrique: str, resultat) -> None:
    """Ecrit une mesure au format lu par le comparateur."""
    if isinstance(resultat, Exception):
        print(f"CAS {cas} {metrique} numpy ERR:{type(resultat).__name__}")
        return
    valeurs = [f"{float(v):.17e}" for v in np.atleast_1d(np.asarray(resultat, dtype=float)).ravel()]
    print(f"CAS {cas} {metrique} numpy OK {' '.join(valeurs)}")


def calculer(cas: Cas) -> None:
    """Calcule les references NumPy du cas, metrique par metrique."""
    identifiant = cas.id
    if identifiant == "solve4":
        matrice = cas.matrice_numpy()
        emettre(identifiant, "solve", _protege(np.linalg.solve, matrice, np.array(cas.vecteur)))
        emettre(identifiant, "det", _protege(np.linalg.det, matrice))
    elif identifiant == "sym4":
        matrice = cas.matrice_numpy()
        emettre(identifiant, "eigvalsh", _protege(np.linalg.eigvalsh, matrice))
        emettre(identifiant, "cholesky", _protege(np.linalg.cholesky, matrice))
        emettre(
            identifiant,
            "norme_fro",
            _protege(np.linalg.norm, matrice, "fro"),
        )
    elif identifiant == "rect53":
        matrice = cas.matrice_numpy()
        emettre(
            identifiant,
            "lstsq",
            _protege(lambda a, b: np.linalg.lstsq(a, b, rcond=None)[0], matrice, np.array(cas.vecteur)),
        )
    elif identifiant == "svd43":
        matrice = cas.matrice_numpy()
        emettre(
            identifiant,
            "valeurs_singulieres",
            _protege(lambda a: np.linalg.svd(a, compute_uv=False), matrice),
        )
    elif identifiant == "sing2":
        matrice = cas.matrice_numpy()
        emettre(
            identifiant,
            "solve",
            _protege(np.linalg.solve, matrice, np.array(cas.vecteur)),
        )
    elif identifiant == "nonspd2":
        emettre(identifiant, "cholesky", _protege(np.linalg.cholesky, cas.matrice_numpy()))
    elif identifiant == "badsolve":
        emettre(
            identifiant,
            "solve",
            _protege(np.linalg.solve, cas.matrice_numpy(), np.array(cas.vecteur)),
        )
    elif identifiant == "nonsym3":
        matrice = cas.matrice_numpy()
        emettre(identifiant, "eigvalsh", _protege(np.linalg.eigvalsh, matrice))
        # La meme matrice symetrisee par son triangle inferieur : c'est la
        # reference du cas limite annonce.
        symetrisee = np.tril(matrice) + np.tril(matrice, -1).T
        emettre(identifiant, "eigvalsh_symmetrise", _protege(np.linalg.eigvalsh, symetrisee))
    elif identifiant == "layout":
        emettre(
            identifiant,
            "broadcast_shape_ok",
            _protege(np.broadcast_shapes, (3, 1), (1, 4)),
        )
        emettre(
            identifiant,
            "broadcast_shape_ko",
            _protege(np.broadcast_shapes, (3,), (4,)),
        )
        emettre(
            identifiant,
            "strides_c",
            _protege(lambda: np.empty((3, 4), dtype=float).strides),
        )
        emettre(
            identifiant,
            "strides_f",
            _protege(lambda: np.empty((3, 4), dtype=float, order="F").strides),
        )
        emettre(
            identifiant,
            "broadcast_strides",
            _protege(lambda: np.broadcast_to(np.zeros((3, 1), dtype=float), (3, 4)).strides),
        )


def _protege(fonction, *arguments):
    """Execute un calcul NumPy et rend l'exception au lieu de la propager."""
    try:
        return fonction(*arguments)
    except Exception as erreur:  # noqa: BLE001 - le code d'echec est la mesure
        return erreur


def main(argv: list[str] | None = None) -> int:
    """Point d'entree : rend les references NumPy sur stdout."""
    arguments = list(sys.argv[1:] if argv is None else argv)
    chemin = Path(arguments[0]) if arguments else Path(__file__).with_name("entrees.txt")
    for cas in analyser(chemin.read_text(encoding="utf-8")):
        calculer(cas)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
