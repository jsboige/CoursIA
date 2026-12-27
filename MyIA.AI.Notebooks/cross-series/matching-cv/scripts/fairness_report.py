"""Rapport d'equite du matching consultants / fiches de poste.

Execute le matcher deterministe du projet (mots-cles, sans cle d'API) sur le jeu
du depot, puis mesure ce qu'il retient par sous-groupe :

  - seniorite : libelles bruts, puis libelles normalises (le jeu porte
    "Confirme" ET "Confirmee", deux graphies du meme groupe) ;
  - localisation : Paris contre le reste.

Usage, depuis la racine du projet matching-cv :

    python scripts/fairness_report.py
    python scripts/fairness_report.py --consultants data/consultants.csv --jobs data/fiches_de_poste.csv
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

import pandas as pd

PROJECT_DIR = Path(__file__).resolve().parent.parent
if str(PROJECT_DIR) not in sys.path:
    sys.path.insert(0, str(PROJECT_DIR))

from app.fairness import (  # noqa: E402  (import apres ajustement du sys.path)
    DEFAULT_DISPARATE_IMPACT_THRESHOLD,
    DEFAULT_MIN_GROUP_SIZE,
    normalize_location,
    normalize_seniority,
    render_markdown,
    selection_flags,
    selection_rates,
)
from app.simple_matching import run_simple_matching  # noqa: E402


def build_report(
    consultants_path: Path,
    jobs_path: Path,
    min_group_size: int = DEFAULT_MIN_GROUP_SIZE,
    threshold: float = DEFAULT_DISPARATE_IMPACT_THRESHOLD,
) -> str:
    consultants = pd.read_csv(consultants_path)
    jobs = pd.read_csv(jobs_path)
    matches = run_simple_matching(consultants, jobs)
    if matches.empty:
        raise SystemExit("Le matcher n'a retenu aucune paire : rapport impossible.")

    flagged = selection_flags(matches, consultants)
    retained = int(flagged["selected"].sum())
    total = len(flagged)

    parts = [
        "# Audit d'equite du matching consultants / fiches de poste",
        "",
        f"- Consultants dans le jeu : **{total}**",
        f"- Postes dans le jeu : **{len(jobs)}**",
        f"- Consultants retenus par le matcher deterministe : **{retained}** ({retained / total:.1%})",
        f"- Seuil d'audit par groupe : effectif >= {min_group_size}",
        "",
    ]

    parts.append(
        render_markdown(
            selection_rates(
                flagged["Séniorité"],
                flagged["selected"],
                min_group_size=min_group_size,
            ),
            "Seniorite — libelles bruts (ce que dit la colonne)",
            threshold=threshold,
        )
    )
    parts.append("")
    parts.append(
        render_markdown(
            selection_rates(
                flagged["Séniorité"],
                flagged["selected"],
                normalize=normalize_seniority,
                min_group_size=min_group_size,
            ),
            "Seniorite — libelles normalises (Confirme / Confirmee regroupes)",
            threshold=threshold,
        )
    )
    parts.append("")
    parts.append(
        render_markdown(
            selection_rates(
                flagged["Localisation"],
                flagged["selected"],
                normalize=normalize_location,
                min_group_size=min_group_size,
            ),
            "Localisation — Paris contre le reste",
            threshold=threshold,
        )
    )
    parts.append("")
    parts.append(
        "> Lecture : un rapport de disparite inferieur a 0.8 est un signal d'alerte, "
        "pas une preuve de discrimination. Les intervalles se recouvrent souvent sur "
        "55 profils ; c'est l'effectif qui borne la conclusion, pas le taux."
    )
    return "\n".join(parts)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--consultants",
        type=Path,
        default=PROJECT_DIR / "data" / "consultants.csv",
        help="CSV des consultants (defaut : data/consultants.csv)",
    )
    parser.add_argument(
        "--jobs",
        type=Path,
        default=PROJECT_DIR / "data" / "fiches_de_poste.csv",
        help="CSV des fiches de poste (defaut : data/fiches_de_poste.csv)",
    )
    parser.add_argument(
        "--min-group-size",
        type=int,
        default=DEFAULT_MIN_GROUP_SIZE,
        help="effectif minimal pour auditer un groupe",
    )
    args = parser.parse_args(argv)
    print(build_report(args.consultants, args.jobs, min_group_size=args.min_group_size))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
