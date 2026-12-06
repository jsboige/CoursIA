"""Mesure de l'obstruction native du substrat 15k -- protocole de l'etape D.

Objet : rendre verifiable, depuis le depot, la phrase du bras Solidite
(`docs/ict/strates-as-adjunctions-prototype.md`, PR #29387) selon laquelle un
reciblage du bras sur le substrat 15k ne serait pas un reglage mais un nouveau
protocole. Le carnet `ICT-15k-RecollementMacroCells-Python.ipynb` mesure, sur
un recouvrement en macrocells 4x4, si une cle qui oublie la frontiere produit
des transports faux ; l'obstruction qui en resulte est *native* : elle vient du
recollement lui-meme, pas d'une cochaine postiche.

Ce script ne rejoue pas le carnet. Il en transcrit le moteur
(`ict/recollement_15k.py`, verifie contre les sorties committees du carnet par
`ict/tests/test_recollement_15k.py`) et lui applique une batterie de mesures
d'absorption : une action locale sur une macrocell retire-t-elle l'obstruction ?

Protocole, identique aux graines du bras Solidite
(`ict/adjonction_triade_solidite.py`) pour que les deux mesures soient
comparables :

- graines `0, 1, 7, 42, 99, 100, 200, 300, 400` ;
- substrat : soupe 64x64, densite 0.35, `m = 4`, `T = 30` pas, marge 0 (le
  recollement casse, celui qui porte l'obstruction) ;
- temoin sain : meme substrat, marge 1 (zero divergence attendu) ;
- oracle : les `dose` macrocells les plus divergentes (divergence cumulee sur
  la course), remplacees par leur valeur exacte (recollement marge 1), doses
  `1, 8, 32, 64, 128, 256` ;
- controle adverse : une macrocell tiree au hasard (`default_rng(seed*131+17)`),
  qui porte la capacite d'action sans le placement ;
- niveau fibre : les 256 cles les plus fautives, toutes occurrences amendees ;
- tranche statique : un etat, un pas, memo vide -- la part des divergences que
  chaque ouvert porte, et ce qu'il en reste apres avoir rendu exacts le
  meilleur ouvert puis tout le support.

Sortie : un agregat JSON (`ict/results/ict15k_native_aggregate.json`, sous
512 Ko) portant les champs discrets et les medianes, plus un bloc `verdict`
calcule depuis l'agregat -- de sorte que chaque phrase du document se re-mesure
au champ. `--out-raw` ajoute les resultats par graine complets (hors depot si
volumineux : la regle `results-artifact-policy` bloque au-dela de 512 Ko).

Usage :
    python ict/measure_15k_native.py
    python ict/measure_15k_native.py --seeds 7 --out-txt /tmp/15k.txt
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence

import numpy as np

M = 4
SEEDS = (0, 1, 7, 42, 99, 100, 200, 300, 400)
DOSES = (1, 8, 32, 64, 128, 256)
SLICE_FIELDS = (
    "divergence",
    "support",
    "best_open",
    "best_open_share",
    "after_top1",
    "after_full_support",
)
T_STEPS = 30
SIZE = 64
DENSITY = 0.35

HERE = Path(__file__).resolve().parent
DEFAULT_AGGREGATE = HERE / "results" / "ict15k_native_aggregate.json"
ENGINE = HERE / "recollement_15k.py"


def load_engine(path: Path = ENGINE):
    """Charge le moteur transcrit depuis le carnet (fichier voisin).

    Trois voies, dans cet ordre : package `ict` (test, `python -m`) ; module
    voisin importable (script lance par son chemin) ; chargement par chemin.
    Le test et le script partagent ainsi le meme module, donc les memes globals.
    """
    if str(HERE) not in sys.path:
        sys.path.insert(0, str(HERE))
    for module_name in ("ict.recollement_15k", "recollement_15k"):
        try:
            return importlib.import_module(module_name)
        except ImportError:
            continue
    spec = importlib.util.spec_from_file_location("ict_recollement_15k", path)
    if spec is None or spec.loader is None:  # pragma: no cover - garde
        raise ImportError(f"moteur introuvable : {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _med(values: Sequence[float]) -> float:
    return float(np.median(np.asarray(values, dtype=float)))


def run_seed(
    engine: Any,
    seed: int,
    m: int = M,
    steps: int = T_STEPS,
    doses: Sequence[int] = DOSES,
    size: int = SIZE,
    density: float = DENSITY,
) -> Dict[str, Any]:
    """Le protocole complet sur une graine -- identique a `stepD_native.py`."""
    g0 = engine.soupe(seed, n=size, d=density)

    # Reference : recollement casse (marge 0), trace par ouvert et par cle.
    st_plain, pr_plain = engine.experience(g0, m, 0, steps)
    st, pr, cumdiv, bad_keys, key_div, key_faux, _trace = engine.experience_trace(g0, m, steps)
    d_total, f_total = st["divergences"], st["transports_faux"]
    support = int((cumdiv > 0).sum())

    # Temoin sain : marge 1.
    st_s, pr_s = engine.experience(g0, m, 1, steps)

    # Oracle : les `dose` ouverts les plus divergents, rendus exacts.
    flat = cumdiv.flatten()
    order = np.argsort(-flat, kind="stable")
    oracle: Dict[str, Any] = {}
    for dose in doses:
        amended = {engine.open_of_index(int(k), m=m, n_per_row=size // m) for k in order[:dose]}
        st_a, pr_a, resid = engine.experience_amend(g0, m, steps, amended)
        st_w, pr_w, _ = engine.experience_amend(g0, m, steps, amended, write_through=True)
        oracle[str(dose)] = {
            "D": st_a["divergences"],
            "F": st_a["transports_faux"],
            "P": pr_a,
            "resid_on_amended": resid,
            "part_removed": (d_total - st_a["divergences"]) / d_total if d_total else 0.0,
            "trivial": st_a["divergences"] == 0,
            "write_through": {"D": st_w["divergences"], "F": st_w["transports_faux"], "P": pr_w},
        }

    # Controle adverse : une macrocell tiree au hasard.
    rng = np.random.default_rng(seed * 131 + 17)
    idx = int(rng.integers(0, (size // m) ** 2))
    st_c, pr_c, resid_c = engine.experience_amend(
        g0, m, steps, {engine.open_of_index(idx, m=m, n_per_row=size // m)}
    )
    const = {
        "index": idx,
        "D": st_c["divergences"],
        "P": pr_c,
        "resid": resid_c,
        "part_removed": (d_total - st_c["divergences"]) / d_total if d_total else 0.0,
    }

    # Niveau fibre : les 256 cles les plus fautives, toutes occurrences.
    keys_by_div = sorted(key_div.items(), key=lambda kv: (-kv[1], kv[0].hex()))
    top_div = {k for k, _ in keys_by_div[:256]}
    st_f, pr_f = engine.experience_amend_keys(g0, m, steps, top_div)
    keys_by_faux = sorted(key_faux.items(), key=lambda kv: (-kv[1], kv[0].hex()))
    top_faux = {k for k, _ in keys_by_faux[:256]}
    st_ff, pr_ff = engine.experience_amend_keys(g0, m, steps, top_faux)
    fibre = {
        "n_distinct_keys_with_divergence": len(key_div),
        "by_divergence": {
            "D": st_f["divergences"],
            "F": st_f["transports_faux"],
            "P": pr_f,
            "part_removed": (d_total - st_f["divergences"]) / d_total if d_total else 0.0,
        },
        "by_false_transport": {
            "D": st_ff["divergences"],
            "F": st_ff["transports_faux"],
            "P": pr_ff,
            "part_removed": (d_total - st_ff["divergences"]) / d_total if d_total else 0.0,
        },
    }

    # Tranche statique : un etat, un pas, memo vide.
    g = g0.copy()
    states = [g.copy()]
    for _ in range(steps):
        g = engine.pas_suivant(g)
        states.append(g.copy())
    slices: Dict[str, Any] = {}
    for label, g_state in (("state_29_predict_30", states[29]), ("state_30_predict_31", states[30])):
        total, per_open = engine.slice_step(g_state, m)
        support_set = {
            (bi * m, bj * m)
            for bi in range(size // m)
            for bj in range(size // m)
            if per_open[bi, bj] > 0
        }
        best = int(per_open.max())
        top1 = {(int(np.argmax(per_open)) // (size // m) * m, int(np.argmax(per_open)) % (size // m) * m)}
        after_top1, _ = engine.slice_step(g_state, m, top1)
        after_full, _ = engine.slice_step(g_state, m, support_set)
        slices[label] = {
            "divergence": total,
            "support": len(support_set),
            "best_open": best,
            "best_open_share": best / total if total else 0.0,
            "after_top1": after_top1,
            "after_full_support": after_full,
        }

    return {
        "seed": seed,
        "D": d_total,
        "F": f_total,
        "P": pr,
        "transports": st["transports"],
        "cles": st["cles"],
        "premiere_divergence": st["premiere_divergence"],
        "etapes_fausses": st["etapes_fausses"],
        "trace_equals_plain_run": bool(
            st["divergences"] == st_plain["divergences"] and pr == pr_plain
        ),
        "support": support,
        "bad_keys": len(bad_keys),
        "keys_with_divergence": len(key_div),
        "healthy": {
            "D": st_s["divergences"],
            "F": st_s["transports_faux"],
            "P": pr_s,
            "cles": st_s["cles"],
        },
        "oracle": oracle,
        "const_dose1": const,
        "fibre": fibre,
        "slice": slices,
        "top10_cumdiv": [int(x) for x in flat[order[:10]]],
    }


def _agg(per_seed: List[Dict[str, Any]], *path: str) -> Dict[str, Any]:
    values: List[float] = []
    for row in per_seed:
        value: Any = row
        for key in path:
            value = value[key]
        values.append(value)
    return {"median": _med(values), "min": min(values), "max": max(values), "values": values}


def aggregate(
    per_seed: List[Dict[str, Any]], elapsed_s: float, doses: Sequence[int] = DOSES
) -> Dict[str, Any]:
    """L'agregat committe : medianes, bornes, champs discrets, par graine."""
    summary: Dict[str, Any] = {
        "protocol": {
            "source_of_truth": "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-15-IntegratedComplexity/"
            "ICT-15k-RecollementMacroCells-Python.ipynb (cellules 4, 7, 10)",
            "engine": "ict/recollement_15k.py (transcription, verifiee par "
            "ict/tests/test_recollement_15k.py)",
            "seeds": [row["seed"] for row in per_seed],
            "m": M,
            "T": T_STEPS,
            "grid": f"{SIZE}x{SIZE}",
            "density": DENSITY,
            "doses": list(doses),
            "reference": "marge 0 (recollement casse) ; la grille avance sur la verite a chaque pas",
        },
        "reference": {
            "D": _agg(per_seed, "D"),
            "F": _agg(per_seed, "F"),
            "P": _agg(per_seed, "P"),
            "premiere_divergence_step1": sum(row["premiere_divergence"] == 1 for row in per_seed),
            "cles": _agg(per_seed, "cles"),
        },
        "support": _agg(per_seed, "support"),
        "bad_keys": _agg(per_seed, "bad_keys"),
        "healthy": {
            "D": _agg(per_seed, "healthy", "D"),
            "F": _agg(per_seed, "healthy", "F"),
            "P": _agg(per_seed, "healthy", "P"),
        },
        "oracle": {
            str(dose): {
                "part_removed": _agg(per_seed, "oracle", str(dose), "part_removed"),
                "D": _agg(per_seed, "oracle", str(dose), "D"),
                "F": _agg(per_seed, "oracle", str(dose), "F"),
                "P": _agg(per_seed, "oracle", str(dose), "P"),
                "F_write_through": _agg(per_seed, "oracle", str(dose), "write_through", "F"),
                "P_write_through": _agg(per_seed, "oracle", str(dose), "write_through", "P"),
                "n_trivial": sum(row["oracle"][str(dose)]["trivial"] for row in per_seed),
                "n_resid_zero": sum(
                    row["oracle"][str(dose)]["resid_on_amended"] == 0 for row in per_seed
                ),
            }
            for dose in doses
        },
        "const_dose1": {"part_removed": _agg(per_seed, "const_dose1", "part_removed")},
        "fibre_by_divergence": {"part_removed": _agg(per_seed, "fibre", "by_divergence", "part_removed")},
        "fibre_by_false_transport": {
            "part_removed": _agg(per_seed, "fibre", "by_false_transport", "part_removed")
        },
        "slice_state_29": {
            key: _agg(per_seed, "slice", "state_29_predict_30", key)
            for key in SLICE_FIELDS
        },
        "slice_state_30": {
            key: _agg(per_seed, "slice", "state_30_predict_31", key)
            for key in SLICE_FIELDS
        },
        "elapsed_s": elapsed_s,
        "per_seed": per_seed,
    }
    summary["verdict"] = compute_verdict(summary, len(per_seed), doses)
    return summary


def compute_verdict(agg: Dict[str, Any], n_seeds: int, doses: Sequence[int] = DOSES) -> Dict[str, Any]:
    """Les phrases du document, ramenees a des champs -- aucune prose ici."""
    oracle = agg["oracle"]
    support_median = agg["support"]["median"]
    closure_dose: Optional[int] = None
    for dose in sorted(doses):
        block = oracle[str(dose)]
        if block["n_trivial"] == n_seeds and block["part_removed"]["median"] >= 1.0:
            closure_dose = dose
            break
    return {
        "n_seeds": n_seeds,
        "obstruction_native_D_median": agg["reference"]["D"]["median"],
        "support_median": support_median,
        "doses_that_trivialize_the_class": {
            str(dose): oracle[str(dose)]["n_trivial"] for dose in doses
        },
        "closure_dose": closure_dose,
        "closure_requires_whole_support": closure_dose is not None and closure_dose >= support_median,
        "oracle_dose1_part_removed_median": oracle["1"]["part_removed"]["median"],
        "const_dose1_part_removed_median": agg["const_dose1"]["part_removed"]["median"],
        "random_pick_share_of_oracle": (
            agg["const_dose1"]["part_removed"]["median"] / oracle["1"]["part_removed"]["median"]
            if oracle["1"]["part_removed"]["median"]
            else None
        ),
        "best_open_share_median": agg["slice_state_29"]["best_open_share"]["median"],
        "static_slice_closes_after_whole_support": agg["slice_state_29"]["after_full_support"]["max"] == 0,
    }


def format_report(agg: Dict[str, Any]) -> str:
    def row(name: str, block: Dict[str, Any]) -> str:
        return f"{name:34s} median={block['median']:.6g}  min={block['min']}  max={block['max']}"

    lines = [
        f"elapsed_s={agg['elapsed_s']:.1f}",
        "== REFERENCE (marge 0, T=30) ==",
        row("D divergentes", agg["reference"]["D"]),
        row("F transports faux", agg["reference"]["F"]),
        row("P profit", agg["reference"]["P"]),
        row("cles", agg["reference"]["cles"]),
        f"premiere divergence au pas 1 : "
        f"{agg['reference']['premiere_divergence_step1']}/{agg['verdict']['n_seeds']}",
        "== SUPPORT ==",
        row("support (ouverts divergents)", agg["support"]),
        row("cles fautives", agg["bad_keys"]),
        "== TEMOIN SAIN (marge 1) ==",
        row("D", agg["healthy"]["D"]),
        row("F", agg["healthy"]["F"]),
        "== ORACLE ==",
    ]
    for dose, block in agg["oracle"].items():
        lines.append(
            f"dose {dose:>3s}: " + row("part retiree", block["part_removed"])
            + f" | trivial {block['n_trivial']}/{agg['verdict']['n_seeds']}"
            + f" | resid=0 {block['n_resid_zero']}/{agg['verdict']['n_seeds']}"
        )
    lines += [
        "== CONST DOSE 1 ==",
        row("part retiree", agg["const_dose1"]["part_removed"]),
        "== VERDICT ==",
    ]
    verdict = agg["verdict"]
    lines.append(f"fermeture : dose {verdict['closure_dose']} (support median {verdict['support_median']})")
    lines.append(f"oracle dose 1 : {verdict['oracle_dose1_part_removed_median']:.4%}  "
                 f"const dose 1 : {verdict['const_dose1_part_removed_median']:.4%}")
    lines.append("== PAR GRAINE ==")
    for row_seed in agg["per_seed"]:
        lines.append(
            f"seed {row_seed['seed']:3d}: D={row_seed['D']} F={row_seed['F']} "
            f"support={row_seed['support']} bad_keys={row_seed['bad_keys']} "
            f"oracle1={row_seed['oracle']['1']['part_removed']:.4%} "
            f"const1={row_seed['const_dose1']['part_removed']:.4%}"
        )
    return "\n".join(lines) + "\n"


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--seeds", default=",".join(str(s) for s in SEEDS))
    parser.add_argument("--out-aggregate", default=str(DEFAULT_AGGREGATE))
    parser.add_argument("--out-raw", default=None, help="resultats par graine complets (hors depot si gros)")
    parser.add_argument("--out-txt", default=None)
    parser.add_argument("--m", type=int, default=M)
    parser.add_argument("--T", type=int, default=T_STEPS)
    parser.add_argument("--n", type=int, default=SIZE)
    parser.add_argument("--density", type=float, default=DENSITY)
    args = parser.parse_args(argv)

    engine = load_engine()
    seeds = [int(s) for s in args.seeds.split(",") if s.strip()]
    started = time.time()
    per_seed = [
        run_seed(engine, seed, m=args.m, steps=args.T, size=args.n, density=args.density)
        for seed in seeds
    ]
    summary = aggregate(per_seed, time.time() - started)

    out = Path(args.out_aggregate)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")

    if args.out_raw:
        raw = Path(args.out_raw)
        raw.parent.mkdir(parents=True, exist_ok=True)
        raw.write_text(
            json.dumps({"seeds": seeds, "per_seed": per_seed}, indent=2, ensure_ascii=False),
            encoding="utf-8",
        )

    report = format_report(summary)
    if args.out_txt:
        Path(args.out_txt).write_text(report, encoding="utf-8")
    sys.stdout.write(report)
    return 0


if __name__ == "__main__":
    sys.exit(main())
