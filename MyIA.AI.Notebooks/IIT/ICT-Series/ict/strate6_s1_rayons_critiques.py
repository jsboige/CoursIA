"""Les deux rayons critiques du banc S1, publiés côte à côte (#35086).

L'analyse pré-enregistrée publie ``r*`` : le **premier** rayon dont la mesure
est strictement sous 50 % (``ict.strate6_s1_adoption._r_star``, appelé par
:func:`ict.strate6_s1_trois_mesures.analyze`). Sur une courbe qui n'est pas
décroissante, ``r*`` se lit comme un effondrement alors que la zone est
encore occupée plus loin sur la grille : c'est le cas de la graine 13 du bras
k = 1, où ``r*`` vaut 0,05 alors que la courbe vaut encore 85 % au rayon
0,15.

Ce module publie donc, **à côté** de ``r*``, le **dernier** rayon dont la
mesure n'est pas strictement sous 50 % (noté ``r+``) : les deux seuils
partagent la même frontière, ``r*`` la coupe par le bas, ``r+`` par le haut.
Il publie aussi le compte des courbes où les deux seuils ne se suivent pas
(``r+ >= r*`` : la courbe recoupe 50 %) et la courbe entière de chacune
d'elles, ainsi que le compte des courbes où ``r*`` diffère entre occupation
finale et premier passage.

``r*`` n'est pas réimplémenté ici : c'est l'organe
(:func:`ict.strate6_s1_trois_mesures.analyze`, qui appelle
``ict.strate6_s1_adoption.analyze_sweep``) qui le calcule ; ce module ne
calcule que ``r+``, qui n'a pas d'organe.

Aucune trajectoire n'est rejouée et aucune prédiction pré-enregistrée n'est
réécrite : l'analyse porte sur les lignes déjà versées
(``scripts/results/strate6_s1_trois_mesures.jsonl``).

Usage, depuis ``MyIA.AI.Notebooks/IIT/ICT-Series`` ::

    python -m ict.strate6_s1_rayons_critiques LIGNES.jsonl SORTIE.json
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

from ict.strate6_s1_trois_mesures import (
    MESURES,
    ZONE_PUBLIEE,
    analyze,
    read_records,
)

#: Frontière de lecture des rayons critiques (50 %).
SEUIL = 0.50

#: Nom de la mesure publiée dans les lignes (``B``) et des deux autres.
_CLE_COURBE = {
    "occupation_finale": "B",
    "premier_passage": "B_premier_passage",
    "maintien": "B_maintien",
}

_Cle = Tuple[str, int, int]


def r_dernier_au_dessus(
    radii: Sequence[float], courbe: Sequence[float]
) -> Optional[float]:
    """Dernier rayon dont la mesure n'est pas strictement sous 50 %.

    Complément de ``r*`` (premier rayon strictement sous 50 %) : les deux
    seuils partagent la même frontière. ``None`` quand la mesure reste
    strictement sous 50 % sur toute la grille.
    """
    dernier: Optional[float] = None
    for r, valeur in zip(radii, courbe):
        if valeur >= SEUIL:
            dernier = float(r)
    return dernier


def _courbe(record: dict, mesure: str) -> List[float]:
    """La courbe de la mesure demandée sur une ligne du banc."""
    return [float(v) for v in record[_CLE_COURBE[mesure]]]


def _par_bras(stats: dict, k: int) -> dict:
    """Les statistiques d'un bras, que ses clefs soient entieres ou texte."""
    for clef in (k, str(k)):
        if clef in stats:
            return stats[clef]
    raise KeyError(f"bras {k} absent des statistiques")


def _r_star_par_courbe(
    records: Sequence[dict], mesures: Dict[str, dict]
) -> Dict[_Cle, Optional[float]]:
    """``r*`` par courbe, lu dans l'organe (analyse pré-enregistrée).

    L'organe range les seuils par bras, dans l'ordre des lignes du banc ;
    l'ordre des graines est vérifié ici plutôt que supposé.
    """
    par_bras: Dict[int, List[dict]] = {}
    for record in records:
        par_bras.setdefault(int(record["k"]), []).append(record)

    r_star: Dict[_Cle, Optional[float]] = {}
    for mesure in MESURES:
        stats = mesures[mesure]["arm_stats"]
        for k, lignes in par_bras.items():
            graines = [int(l["seed"]) for l in lignes]
            if graines != sorted(graines):
                raise ValueError(f"bras {k} : graines hors ordre, seuils illisibles")
            seuils = list(_par_bras(stats, k)["r_star_per_seed"])
            if len(seuils) != len(lignes):
                raise ValueError(
                    f"bras {k} : {len(seuils)} seuils pour {len(lignes)} lignes"
                )
            for ligne, seuil in zip(lignes, seuils):
                r_star[(mesure, int(ligne["k"]), int(ligne["seed"]))] = seuil
    return r_star


def rayons_critiques(jsonl_path: str, *, source: Optional[str] = None) -> Dict[str, object]:
    """Les deux rayons critiques par courbe, et leur cohérence.

    Renvoie un dictionnaire JSON-sérialisable : pour chaque mesure, les seuils
    par bras et par graine, le compte des courbes qui recoupent 50 %, la
    courbe entière de chacune d'elles, et les courbes où ``r*`` diffère entre
    occupation finale et premier passage.
    """
    records = read_records(jsonl_path)
    radii = [float(r) for r in records[0]["radii"]]
    mesures = analyze(jsonl_path)["mesures"]
    r_star = _r_star_par_courbe(records, mesures)

    par_mesure: Dict[str, object] = {}
    for mesure in MESURES:
        stats = mesures[mesure]["arm_stats"]
        par_bras: Dict[str, object] = {}
        for k in sorted({int(r["k"]) for r in records}):
            lignes = [r for r in records if int(r["k"]) == k]
            mediane = list(_par_bras(stats, k)["B_median_curve"])
            par_bras[str(k)] = {
                "n_graines": len(lignes),
                "r_star_par_graine": [
                    r_star[(mesure, k, int(l["seed"]))] for l in lignes
                ],
                "r_dernier_au_dessus_par_graine": [
                    r_dernier_au_dessus(radii, _courbe(l, mesure)) for l in lignes
                ],
                "r_star_courbe_mediane": _par_bras(stats, k)["r_star_median_curve"],
                "r_dernier_au_dessus_courbe_mediane": r_dernier_au_dessus(
                    radii, mediane
                ),
            }

        recoupantes = []
        for ligne in records:
            k, graine = int(ligne["k"]), int(ligne["seed"])
            seuil = r_star[(mesure, k, graine)]
            plus = r_dernier_au_dessus(radii, _courbe(ligne, mesure))
            if seuil is None or plus is None or plus < seuil:
                continue
            recoupantes.append(
                {
                    "k": k,
                    "graine": graine,
                    "r_star": seuil,
                    "r_dernier_au_dessus": plus,
                    "rayons": radii,
                    "courbes": {
                        nom: _courbe(ligne, nom) for nom in MESURES
                    },
                }
            )

        par_mesure[mesure] = {
            "par_bras": par_bras,
            "n_courbes_recoupant_le_seuil": len(recoupantes),
            "courbes_recoupant_le_seuil": recoupantes,
        }

    divergentes = []
    for ligne in records:
        k, graine = int(ligne["k"]), int(ligne["seed"])
        seuil_occupation = r_star[("occupation_finale", k, graine)]
        seuil_passage = r_star[("premier_passage", k, graine)]
        if seuil_occupation == seuil_passage:
            continue
        divergentes.append(
            {
                "k": k,
                "graine": graine,
                "r_star_occupation_finale": seuil_occupation,
                "r_star_premier_passage": seuil_passage,
            }
        )

    return {
        "source": source if source is not None else str(jsonl_path),
        "organe_r_star": (
            "ict.strate6_s1_trois_mesures.analyze"
            " -> ict.strate6_s1_adoption.analyze_sweep"
        ),
        "zone_pre_enregistree": ZONE_PUBLIEE,
        "seuil": SEUIL,
        "radii": radii,
        "mesures": par_mesure,
        "seuils_divergents_occupation_finale_vers_premier_passage": {
            "n_courbes": len(divergentes),
            "couples": divergentes,
        },
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("lignes", help="JSONL des trois mesures")
    parser.add_argument("sortie", help="agrégat des rayons critiques")
    parser.add_argument("--source", help="chemin de la source à inscrire")
    args = parser.parse_args(argv)

    resultat = rayons_critiques(args.lignes, source=args.source)
    Path(args.sortie).write_text(
        json.dumps(resultat, ensure_ascii=False, indent=1) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    print(f"agrégat écrit : {args.sortie}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
