"""PT-23 : test de Diebold-Mariano apparie par decision, instrument partage.

PT-18 a defini la mesure (carnet PT_18, cellule 6) : la perte d'une decision est la
MSE de la distribution rapportee par le modele, mesuree aux temperatures ajustees
(`pt18_eval.py` ecrit `predictions.jsonl`, une ligne par decision, meme index pour
toutes les executions) ; la serie testee est d_t = L_a(t) - L_b(t), et la statistique
est DM = mean(d) / sqrt(var(d) / T), p-value bilaterale Student(T-1).

Ce fichier ne redefinit pas la mesure : il ne fait que la calculer depuis les
`predictions.jsonl` que `pt18_eval.py` produit deja, et il se valide contre
l'agregat committe de PT-18 (`pt18_dm_paired.jsonl`) via `--validate-pt18`, qui
rejoue la paire rl_ce - ce depuis `pt18_dm_exercise_losses.jsonl`.

Usage :
  python pt23_dm.py --runs-root <RUNS_ROOT> --model ml-base \
      --a rl_ce_seed0-sub1200 --b rl_ce_seed0-sub4800 --out dm.jsonl
  python pt23_dm.py --validate-pt18          # controle de l'instrument, sans GPU
"""
import argparse
import json
import os

import numpy as np
from scipy import stats

from pt23_common import RUNS_ROOT


def dm_test(loss_a, loss_b):
    """Statistique DM et p-value bilaterale pour la paire appariee (a, b).

    Signe : d = L_a - L_b ; dm < 0 signifie que a perd MOINS que b.
    """
    a = np.asarray(loss_a, dtype=np.float64)
    b = np.asarray(loss_b, dtype=np.float64)
    if a.shape != b.shape:
        raise ValueError(f"series non appariees : {a.shape} vs {b.shape}")
    d = a - b
    t = len(d)
    if t < 2:
        raise ValueError("au moins deux decisions appariées sont necessaires")
    var = float(np.var(d, ddof=1))
    if var <= 0.0:
        raise ValueError("variance nulle : la statistique DM n'est pas definie")
    dm = float(np.mean(d) / np.sqrt(var / t))
    p = float(2.0 * stats.t.sf(abs(dm), df=t - 1))
    return {"dm": round(dm, 4), "p": round(p, 4), "n": t, "mean_d": float(np.mean(d))}


def load_predictions(run_dir):
    path = os.path.join(run_dir, "predictions.jsonl")
    rows = {}
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if line:
                r = json.loads(line)
                rows[int(r["idx"])] = float(r["loss_mse"])
    return rows


def paired(run_a, run_b):
    pa, pb = load_predictions(run_a), load_predictions(run_b)
    common = sorted(set(pa) & set(pb))
    if len(common) != len(pa) or len(common) != len(pb):
        raise ValueError(
            f"appariement incomplet : a={len(pa)} b={len(pb)} communs={len(common)}"
        )
    return [pa[i] for i in common], [pb[i] for i in common]


def validate_pt18(measurements_dir):
    """Rejoue la paire rl_ce - ce de PT-18 et compare a l'agregat committe.

    L'oracle est `pt18_dm_paired.jsonl` : si l'instrument est fidele, la
    statistique recalculee tombe sur une des quatre lignes commitees pour la
    paire rl_ce - ce (les pertes par decision du fichier d'exercice
    correspondent a une seule graine, inconnue du fichier).
    """
    losses_path = os.path.join(measurements_dir, "pt18_dm_exercise_losses.jsonl")
    dm_path = os.path.join(measurements_dir, "pt18_dm_paired.jsonl")
    a, b = [], []
    with open(losses_path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if line:
                r = json.loads(line)
                a.append(float(r["loss_rl_ce"]))
                b.append(float(r["loss_ce"]))
    got = dm_test(a, b)
    committed = [
        json.loads(line)
        for line in open(dm_path, encoding="utf-8")
        if line.strip()
    ]
    cands = [c for c in committed if c["paire"] == "rl_ce - ce"]
    match = [
        c for c in cands
        if abs(c["dm"] - got["dm"]) <= 0.01 and abs(c["p"] - got["p"]) <= 0.01
    ]
    print(f"recalcule : dm={got['dm']} p={got['p']} n={got['n']}")
    for c in cands:
        print(f"  committe seed {c['seed']:>2} : dm={c['dm']} p={c['p']}")
    if not match:
        raise SystemExit("ECHEC : aucune ligne commitee ne correspond -- instrument non valide")
    print(f"OK : correspond a la graine {match[0]['seed']} de l'agregat committe")
    return True


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs-root", default=RUNS_ROOT)
    ap.add_argument("--model", help="cle de modele (sous-dossier de --runs-root)")
    ap.add_argument("--a", help="nom du dossier d'execution du bras a")
    ap.add_argument("--b", help="nom du dossier d'execution du bras b")
    ap.add_argument("--out", help="fichier jsonl de sortie (une ligne par paire)")
    ap.add_argument("--validate-pt18", action="store_true")
    args = ap.parse_args()

    if args.validate_pt18:
        validate_pt18(here)
        return
    if not (args.model and args.a and args.b):
        raise SystemExit("donner --model --a --b, ou --validate-pt18")

    base = os.path.join(args.runs_root, args.model)
    loss_a, loss_b = paired(os.path.join(base, args.a), os.path.join(base, args.b))
    res = dm_test(loss_a, loss_b)
    row = {"paire": f"{args.a} - {args.b}", "model": args.model, **res}
    print(json.dumps(row, ensure_ascii=False))
    if args.out:
        with open(args.out, "a", encoding="utf-8") as f:
            f.write(json.dumps(row, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main()
