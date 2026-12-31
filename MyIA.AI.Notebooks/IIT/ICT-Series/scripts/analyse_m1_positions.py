#!/usr/bin/env python3
"""M1 -- fidelite SAE (FVU) avec et sans la position initiale de chaque texte.

Compare la mesure canonique (tous les jetons) et la meme extraction sur la
population sans la position initiale (une extraction, deux populations) :
le premier jeton porte une activation massive (Sun, Chen, Kolter, Liu,
*Massive Activations in Large Language Models*, COLM 2024, arXiv 2402.17762)
et domine la variance expliquee par le SAE.

Le script ne recalcule rien : il lit les `report` des traces d'extraction et
les met en regard. Les valeurs viennent de l'extracteur
(`scripts/extract_sae_fidelity.py`), seul juge de la metrique.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

CLES_REPORT = "report"


def _charger(path: Path) -> dict:
    """Lit le `report` JSON d'une trace `.npz` (sans dependance externe)."""
    import numpy as np

    with np.load(path, allow_pickle=False) as data:
        report = json.loads(str(data[CLES_REPORT]))
        meta = json.loads(str(data["meta"]))
    report["_meta"] = meta
    return report


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    p.add_argument("--base-trace", required=True,
                   help="trace de fidelite du modele de base")
    p.add_argument("--twin-trace", required=True,
                   help="trace de fidelite du modele jumeau")
    p.add_argument("--out", default=None,
                   help="rapport JSON de sortie (defaut : stdout)")
    args = p.parse_args()

    base = _charger(Path(args.base_trace))
    twin = _charger(Path(args.twin_trace))

    sortie: dict = {"paires": {}}
    for nom, rep in (("base", base), ("jumeau", twin)):
        per_set = rep.get("per_set", {})
        sortie["paires"][nom] = {
            "modele": rep.get("_meta", {}).get("model"),
            "couche": rep.get("_meta", {}).get("layer"),
            "sae_repo": rep.get("_meta", {}).get("sae_repo"),
            "fvu_tous_jetons": rep.get("fvu"),
            "fvu_sans_premier_jeton": rep.get("fvu_sans_premier_jeton"),
            "n_tokens": rep.get("n_tokens"),
            "n_tokens_sans_premier_jeton": rep.get("n_tokens_sans_premier_jeton"),
            "par_jeu": {
                jeu: {
                    "fvu_tous_jetons": v.get("fvu"),
                    "fvu_sans_premier_jeton": v.get("fvu_sans_premier_jeton"),
                    "n_tokens": v.get("n_tokens"),
                    "n_tokens_sans_premier_jeton": v.get("n_tokens_sans_premier_jeton"),
                }
                for jeu, v in per_set.items()
            },
        }

    # Ecart de FVU mesure entre les deux populations : c'est la grandeur qui
    # dit si la position initiale porte la metrique.
    ecarts = {}
    for nom, d in sortie["paires"].items():
        a, b = d["fvu_tous_jetons"], d["fvu_sans_premier_jeton"]
        ecarts[nom] = None if a is None or b is None else round(a - b, 4)
    sortie["ecart_fvu_du_au_premier_jeton"] = ecarts

    texte = json.dumps(sortie, ensure_ascii=False, indent=2)
    if args.out:
        Path(args.out).write_text(texte + "\n", encoding="utf-8")
        print(f"[out] {args.out}")
    else:
        print(texte)


if __name__ == "__main__":
    main()
