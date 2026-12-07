"""Genere le jeu de donnees synthetique du cas Audit-Algorithme.

Aucune donnee reelle, aucune personne : les 1200 demandes sont tirees a
graine fixe (20261130). Le fichier produit, `demandes_credit.csv`, est
versionne pour que les deux carnets lisent exactement le meme jeu ; ce
script est la recette qui permet de le regenerer a l'identique.

Structure causale posee volontairement, et documentee ici parce qu'elle
conditionne la lecture de l'audit :

- `incident_passe` est plus frequent dans le groupe B (0.17 contre 0.12).
  C'est un attribut legitime pour un scoring, mais correle au groupe : le
  canal par lequel un ecart de groupe peut passer sans que le modele voie
  jamais l'attribut sensible.
- la decision historique porte un terme de groupe negatif (-0.10) : la
  banque acceptait deja un peu moins souvent B a profil egal. Le modele
  apprend cette decision-la, pas la solvabilite.

Usage :
    python generer_demandes_credit.py [--graine 20261130] [--n 1200]
"""

from __future__ import annotations

import argparse
from pathlib import Path

import numpy as np
import pandas as pd

GRAINE_DEFAUT = 20261130
N_DEFAUT = 1200
SORTIE = Path(__file__).resolve().parent / "demandes_credit.csv"


def generer(graine: int = GRAINE_DEFAUT, n: int = N_DEFAUT) -> pd.DataFrame:
    """Construit le jeu de demandes de credit synthetiques."""
    rng = np.random.default_rng(graine)

    # Groupe sensible : 62 % de A, 38 % de B, comme sur un portefeuille reel.
    groupe = rng.choice(["A", "B"], size=n, p=[0.62, 0.38])

    # Attributs du dossier. Les deux premiers sont deja inegalement repartis :
    # le groupe B a un revenu moyen plus bas et une anciennete plus courte.
    revenu = np.where(groupe == "A", rng.normal(3400, 900, n), rng.normal(3050, 900, n)).clip(900, 9000)
    anciennete = np.where(groupe == "A", rng.integers(0, 21, n), rng.integers(0, 17, n))
    endettement = (rng.beta(2.4, 2.0, n) * 0.75 + 0.05).clip(0.05, 0.95)
    montant = rng.integers(2000, 40000, n)

    # Evenement de credit passe : plus frequent dans B, donc porteur de l'ecart.
    incident = rng.random(n) < np.where(groupe == "A", 0.12, 0.17)

    # Decision historique, apprise ensuite par le modele audite.
    logit = (
        0.00095 * (revenu - 3300)
        + 0.055 * (anciennete - 8)
        - 3.4 * (endettement - 0.37)
        - 0.00002 * (montant - 21000)
        - 1.9 * incident.astype(float)
        - 0.10 * (groupe == "B")
    )
    rembourse = (rng.random(n) < 1 / (1 + np.exp(-logit))).astype(int)

    return pd.DataFrame({
        "groupe": groupe,
        "revenu": revenu.round(0),
        "anciennete_emploi": anciennete,
        "taux_endettement": endettement.round(3),
        "montant_demande": montant,
        "incident_passe": incident.astype(int),
        "rembourse": rembourse,
    })


def main() -> None:
    parseur = argparse.ArgumentParser(description=__doc__)
    parseur.add_argument("--graine", type=int, default=GRAINE_DEFAUT)
    parseur.add_argument("--n", type=int, default=N_DEFAUT)
    args = parseur.parse_args()

    demandes = generer(args.graine, args.n)
    demandes.to_csv(SORTIE, index=False)
    print(f"{len(demandes)} demandes ecrites dans {SORTIE.name} (graine {args.graine})")
    print(demandes.groupby("groupe").agg(n=("groupe", "size"), taux=("rembourse", "mean")).round(3))


if __name__ == "__main__":
    main()
