"""Banc S1 (strate 6) : trois mesures de retour sur les mêmes trajectoires.

#35086, lot 4 de #35129. La courbe ``B`` publiée par
:mod:`ict.strate6_s1_adoption` est une **occupation finale** : fraction des
trajectoires dont l'état, après exactement ``tau`` fenêtres, est dans la zone
de consigne. Ce module rejoue le banc avec les mêmes graines et le même ordre
d'appel, garde les trajectoires, et y lit trois mesures
(:func:`ict.first_passage.measure_returns`) :

- **occupation finale** : dans la zone à l'instant ``tau`` (la courbe publiée) ;
- **premier passage** : entré au moins une fois en ``<= tau`` fenêtres ;
- **maintien** : entré et jamais ressorti jusqu'à ``tau``.

Les entrées sont comptées à partir de la première fenêtre (le point perturbé
demandé, à t=0, ne compte pas comme un retour). La part des trajectoires dont
le départ est déjà dans la zone est publiée à part.

Aucune prédiction pré-enregistrée n'est modifiée, et les fichiers du sweep
d'origine restent inchangés : ``B`` recalculé doit leur être égal
(:func:`check_against_sweep`).

Usage, depuis ``MyIA.AI.Notebooks/IIT/ICT-Series`` ::

    python -m ict.strate6_s1_trois_mesures run SORTIE.jsonl --processes 8
    python -m ict.strate6_s1_trois_mesures check SORTIE.jsonl SWEEP.jsonl
    python -m ict.strate6_s1_trois_mesures analyze SORTIE.jsonl AGREGAT.json
"""

from __future__ import annotations

import argparse
import json
import multiprocessing
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Sequence

import numpy as np

from ict.first_passage import measure_returns
from ict.reversibility_budget import state_space_trajectories
from ict.strate6_s1_adoption import (
    RADII,
    PolyAdoptionGame,
    analyze_sweep,
    anchor_state,
    effective_alterity,
)

MESURES = ("occupation_finale", "premier_passage", "maintien")
ZONE_PUBLIEE = 0.10
#: Zones de consigne lues sur les mêmes trajectoires (0.10 = pré-enregistrée).
AUTRES_ZONES = (0.05, 0.20)


def _measures_on_zone(
    trajectories: Sequence[np.ndarray], anchor: np.ndarray, zone: float
) -> Dict[str, List[float]]:
    """Les trois mesures à l'horizon, rayon par rayon, pour une zone donnée."""
    out: Dict[str, List[float]] = {name: [] for name in MESURES + ("depart_dans_zone",)}
    for traj in trajectories:
        m = measure_returns(traj, anchor, zone, include_initial=False)
        out["occupation_finale"].append(float(m.occupancy[-1]))
        out["premier_passage"].append(float(m.first_passage[-1]))
        out["maintien"].append(float(m.maintained[-1]))
        out["depart_dans_zone"].append(float(m.occupancy[0]))
    return out


def seed_record(
    k: int,
    seed: int,
    *,
    radii: Sequence[float] = RADII,
    n_rounds: int = 4000,
    anneal_to: float = 0.1,
    window: int = 50,
    tau: int = 15,
    n_samples: int = 40,
) -> Dict[str, object]:
    """Un (bras k, graine) : trajectoires du banc S1 et leurs trois mesures.

    Même construction que
    :func:`ict.strate6_s1_adoption.s1_seed_curve` (graines, adaptateur neuf par
    rayon, ordre d'appel), de sorte que ``B`` (occupation finale, zone 0.10)
    reproduit la ligne du sweep d'origine.
    """
    game = PolyAdoptionGame(k, rng=np.random.default_rng(seed))
    anchor, assign = anchor_state(game, n_rounds=n_rounds, anneal_to=anneal_to)
    alter = effective_alterity(anchor)
    trajectories = []
    for r in radii:
        step = game.make_step_fn(assign, window=window)
        trajectories.append(
            state_space_trajectories(
                step,
                anchor,
                radius=float(r),
                tau=tau,
                n_samples=n_samples,
                rng=np.random.default_rng(10_000 + seed),
                bounds=(0.0, 1.0),
            )
        )
    published = _measures_on_zone(trajectories, anchor, ZONE_PUBLIEE)
    return {
        "k": int(k),
        "seed": int(seed),
        "anchor": [float(a) for a in anchor],
        "A_expH": alter["A_expH"],
        "basins": int(alter["basins"]),
        "radii": [float(r) for r in radii],
        "B": published["occupation_finale"],
        "B_premier_passage": published["premier_passage"],
        "B_maintien": published["maintien"],
        "depart_dans_zone": published["depart_dans_zone"],
        "autres_zones": {
            f"{zone:.2f}": _measures_on_zone(trajectories, anchor, zone)
            for zone in AUTRES_ZONES
        },
        "params": {
            "n_rounds": n_rounds,
            "window": window,
            "tau": tau,
            "n_samples": n_samples,
            "consigne_radius": ZONE_PUBLIEE,
        },
    }


def read_records(path: str) -> List[Dict[str, object]]:
    """Lire un JSONL de mesures (lignes vides ignorées)."""
    text = Path(path).read_text(encoding="utf-8")
    return [json.loads(line) for line in text.splitlines() if line.strip()]


def _record_for(task: tuple) -> Dict[str, object]:
    return seed_record(*task)


def run(
    out_path: str,
    *,
    processes: int = 1,
    arms: Sequence[int] = (1, 2, 4, 8),
    seeds: Sequence[int] = tuple(range(20)),
) -> int:
    """Calculer les lignes manquantes (reprenable), puis trier par (k, graine).

    Retourne le nombre de lignes du fichier.
    """
    out = Path(out_path)
    out.parent.mkdir(parents=True, exist_ok=True)
    done = {(r["k"], r["seed"]) for r in read_records(out_path)} if out.exists() else set()
    tasks = [(k, s) for k in arms for s in seeds if (k, s) not in done]
    with out.open("a", encoding="utf-8", newline="\n") as fh:
        with multiprocessing.Pool(processes) as pool:
            for rec in pool.imap_unordered(_record_for, tasks):
                fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
                fh.flush()
                print(f"k={rec['k']} graine={rec['seed']} : ligne écrite", flush=True)
    records = sorted(read_records(out_path), key=lambda r: (r["k"], r["seed"]))
    out.write_text(
        "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in records),
        encoding="utf-8",
        newline="\n",
    )
    return len(records)


def check_against_sweep(records: Sequence[dict], sweep_path: str) -> List[str]:
    """Comparer ``anchor``, ``A_expH`` et ``B`` au sweep d'origine, à l'identique.

    Le sweep peut porter plusieurs zones de consigne (scan) : la mesure
    comparée est alors l'occupation finale de la même zone. Retourne la liste
    des écarts ; une liste vide veut dire que chaque ligne du sweep a une ligne
    égale dans ``records``.
    """
    by_key = {(r["k"], r["seed"]): r for r in records}
    mismatches: List[str] = []
    for ref in read_records(sweep_path):
        key = (ref["k"], ref["seed"])
        zone = ref["params"]["consigne_radius"]
        rec = by_key.get(key)
        if rec is None:
            mismatches.append(f"k={key[0]} graine={key[1]} : ligne absente")
            continue
        if zone == ZONE_PUBLIEE:
            curve = rec["B"]
        else:
            curve = rec["autres_zones"][f"{zone:.2f}"]["occupation_finale"]
        for name, got, want in (
            ("anchor", rec["anchor"], ref["anchor"]),
            ("A_expH", rec["A_expH"], ref["A_expH"]),
            ("B", curve, ref["B"]),
        ):
            if got != want:
                mismatches.append(
                    f"k={key[0]} graine={key[1]} zone={zone} : {name} diffère"
                )
    return mismatches


def _as_sweep(records: Sequence[dict], measure: str, zone: float) -> List[dict]:
    """Réécrire les lignes au format du sweep avec ``B`` = la mesure choisie."""
    rows = []
    for rec in records:
        if zone == ZONE_PUBLIEE:
            key = "B" if measure == "occupation_finale" else f"B_{measure}"
            curve = rec[key]
        else:
            curve = rec["autres_zones"][f"{zone:.2f}"][measure]
        rows.append(
            {
                "k": rec["k"],
                "seed": rec["seed"],
                "A_expH": rec["A_expH"],
                "radii": rec["radii"],
                "B": curve,
                "params": {**rec["params"], "consigne_radius": zone},
            }
        )
    return rows


def _analyze_measure(records: Sequence[dict], measure: str, zone: float) -> dict:
    """Appliquer l'analyse pré-enregistrée à une mesure et une zone."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "sweep.jsonl"
        path.write_text(
            "".join(json.dumps(r) + "\n" for r in _as_sweep(records, measure, zone)),
            encoding="utf-8",
        )
        result = analyze_sweep(str(path), consigne_radius=zone)
    del result["source"]
    return result


def analyze(jsonl_path: str, *, source: Optional[str] = None) -> Dict[str, object]:
    """Les trois mesures passées dans l'analyse pré-enregistrée.

    À la zone pré-enregistrée (0.10), l'analyse complète est rendue pour chaque
    mesure. Aux autres zones, seuls les courbes médianes et les rayons
    critiques le sont : les bandes pré-enregistrées ne s'y appliquent pas.
    """
    records = read_records(jsonl_path)
    autres = {}
    for zone in AUTRES_ZONES:
        autres[f"{zone:.2f}"] = {}
        for measure in MESURES:
            arms = _analyze_measure(records, measure, zone)["arm_stats"]
            autres[f"{zone:.2f}"][measure] = {
                k: {
                    "B_median_curve": stats["B_median_curve"],
                    "r_star_median_curve": stats["r_star_median_curve"],
                }
                for k, stats in arms.items()
            }
    return {
        "source": source if source is not None else str(jsonl_path),
        "zone_pre_enregistree": ZONE_PUBLIEE,
        "radii": records[0]["radii"],
        "mesures": {
            measure: _analyze_measure(records, measure, ZONE_PUBLIEE)
            for measure in MESURES
        },
        "autres_zones": autres,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="command", required=True)
    p_run = sub.add_parser("run", help="calculer les lignes manquantes")
    p_run.add_argument("out")
    p_run.add_argument("--processes", type=int, default=1)
    p_check = sub.add_parser("check", help="comparer au sweep d'origine")
    p_check.add_argument("records")
    p_check.add_argument("sweep")
    p_an = sub.add_parser("analyze", help="écrire l'agrégat des trois mesures")
    p_an.add_argument("records")
    p_an.add_argument("out")
    p_an.add_argument("--source", help="chemin de la source à inscrire dans l'agrégat")
    args = parser.parse_args(argv)

    if args.command == "run":
        print(f"{run(args.out, processes=args.processes)} lignes dans {args.out}")
        return 0
    if args.command == "check":
        mismatches = check_against_sweep(read_records(args.records), args.sweep)
        for line in mismatches:
            print(line)
        print(f"{len(mismatches)} écart(s)")
        return 1 if mismatches else 0
    result = analyze(args.records, source=args.source)
    Path(args.out).write_text(
        json.dumps(result, ensure_ascii=False, indent=1) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    print(f"agrégat écrit : {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
