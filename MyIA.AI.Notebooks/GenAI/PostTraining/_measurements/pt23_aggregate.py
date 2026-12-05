"""PT-23 volet B : agregat du plan factoriel (taille d'encodeur x volume x graine).

Ce pilote ne redefinit **aucune** mesure :
  * les agregats par execution viennent des `metrics.json` que `pt18_train.py` ecrit ;
  * l'appariement par decision et la statistique viennent de `pt23_dm.py`
    (`paired`, `dm_test`), eux-memes valides contre l'agregat committe de PT-18
    par `pt23_dm.py --validate-pt18`.

Il ne fait qu'assembler le plan, agreger les graines et ecrire deux artefacts
JSONL relisibles sans GPU.

Usage :
  python pt23_aggregate.py --runs-root D:/dev/pt23_runs --validate
  python pt23_aggregate.py --runs-root D:/dev/pt23_runs --write

`--validate` rejoue le controle de l'instrument PT-18 avant toute lecture ;
`--write` ecrit `pt23_per_run_metrics.jsonl` et `pt23_dm_pairs.jsonl` a cote de
ce fichier, puis imprime le tableau et les verdicts.
"""
import argparse
import json
import os
import statistics
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import pt23_dm  # noqa: E402

ARMS = ("rl_ce",)
VOLUMES = ("sub1400", "sub2800")


def volume_of(tag):
    return int(tag.replace("sub", ""))


def load_run(runs_root, model, tag, seed, arm):
    name = f"{arm}_seed{seed}" + (f"-{tag}" if tag else "")
    path = os.path.join(runs_root, model, name)
    metrics = os.path.join(path, "metrics.json")
    if not os.path.isfile(metrics):
        return None
    with open(metrics, encoding="utf-8") as f:
        m = json.load(f)
    return {
        "model": model,
        "arm": arm,
        "seed": seed,
        "volume": volume_of(tag) if tag else m["n_train"],
        "run_dir": name,
        "dir": path,
        "n_train": m["n_train"],
        "n_eval": m["n_eval"],
        "epochs": m["epochs"],
        "optimizer_steps": m["optimizer_steps"],
        "train_time_s": m["train_time_s"],
        "temperatures": m["temperatures"],
        # les agregats utilises ici sont ceux du pool d'evaluation complet
        # (`pooled`) ; les tranches `qt0/qt1/qt2` restent dans metrics.json.
        "before_T1": m["before_T1"]["pooled"],
        "after_T1": m["after_T1"]["pooled"],
    }


def write_jsonl(path, rows):
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
    return os.path.getsize(path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs-root", default="D:/dev/pt23_runs")
    ap.add_argument("--models", nargs="+", default=["ml-base", "mb-large"])
    ap.add_argument("--seeds", nargs="+", type=int, default=[0, 1, 7, 42])
    ap.add_argument("--volumes", nargs="+", default=list(VOLUMES))
    ap.add_argument("--validate", action="store_true",
                    help="rejoue --validate-pt18 avant de lire le plan")
    ap.add_argument("--write", action="store_true",
                    help="ecrit les deux JSONL a cote de ce fichier")
    args = ap.parse_args()

    if args.validate:
        pt23_dm.validate_pt18(HERE)

    runs = []
    for model in args.models:
        for tag in args.volumes:
            for arm in ARMS:
                for seed in args.seeds:
                    r = load_run(args.runs_root, model, tag, seed, arm)
                    if r:
                        runs.append(r)
    if not runs:
        raise SystemExit(f"aucune execution lisible sous {args.runs_root}")
    print(f"executions retenues : {len(runs)}")

    # --- agregats inter-graines ------------------------------------------------
    groups = {}
    for r in runs:
        groups.setdefault((r["model"], r["volume"]), []).append(r)
    print("\n=== agregats (moyenne +- ecart-type inter-graines)")
    summary = {}
    for (model, vol), rs in sorted(groups.items()):
        acc = [x["after_T1"]["acc"] for x in rs]
        ece = [x["after_T1"]["ece"] for x in rs]
        nll = [x["after_T1"]["nll"] for x in rs]
        row = {
            "model": model, "volume": vol, "n_seeds": len(rs),
            "acc": statistics.fmean(acc), "acc_sd": statistics.stdev(acc) if len(acc) > 1 else None,
            "ece": statistics.fmean(ece), "ece_sd": statistics.stdev(ece) if len(ece) > 1 else None,
            "nll": statistics.fmean(nll), "nll_sd": statistics.stdev(nll) if len(nll) > 1 else None,
        }
        summary[f"{model}|{vol}"] = row
        print(f"  {model:9s} vol {vol:5d} (n={len(rs)})  "
              f"acc {row['acc']:.4f} +- {row['acc_sd']:.4f}   "
              f"ece {row['ece']:.4f} +- {row['ece_sd']:.4f}")

    # --- Diebold-Mariano -------------------------------------------------------
    index = {(r["model"], r["volume"], r["seed"]): r for r in runs}
    pairs = []

    def pair(axe, model, seed, a, b, label):
        ka, kb = (model, volume_of(a), seed), (model, volume_of(b), seed)
        if ka not in index or kb not in index:
            return None
        la, lb = pt23_dm.paired(index[ka]["dir"], index[kb]["dir"])
        res = pt23_dm.dm_test(la, lb)
        res.update({"axe": axe, "paire": label, "model": model, "seed": seed,
                    "a": a, "b": b})
        pairs.append(res)
        return res

    print("\n=== axe VOLUME (d = L_sub1400 - L_sub2800 ; dm > 0 => le gros volume perd moins)")
    vol_rows = []
    for model in args.models:
        for seed in args.seeds:
            r = pair("volume", model, seed, "sub1400", "sub2800",
                     f"{model} graine {seed} : sub1400 - sub2800")
            if r:
                vol_rows.append(r)
                print(f"  {model:9s} graine {seed:<3d} dm={r['dm']:>8.4f} p={r['p']:.4f} n={r['n']}")

    print("\n=== axe MODELE (d = L_ml-base - L_mb-large ; dm > 0 => mb-large perd moins)")
    mod_rows = []
    for vol in args.volumes:
        for seed in args.seeds:
            ka = ("ml-base", volume_of(vol), seed)
            kb = ("mb-large", volume_of(vol), seed)
            if ka not in index or kb not in index:
                continue
            la, lb = pt23_dm.paired(index[ka]["dir"], index[kb]["dir"])
            res = pt23_dm.dm_test(la, lb)
            res.update({"axe": "modele", "paire": f"{vol} graine {seed} : ml-base - mb-large",
                        "model": None, "seed": seed, "a": vol, "b": vol})
            pairs.append(res)
            mod_rows.append(res)
            print(f"  {vol:8s} graine {seed:<3d} dm={res['dm']:>8.4f} p={res['p']:.4f} n={res['n']}")

    # --- verdicts : dispersion inter-graines des statistiques DM ---------------
    print("\n=== verdict par axe (dispersion inter-graines des statistiques)")
    verdicts = {}
    for axe, rows in (("volume", vol_rows), ("modele", mod_rows)):
        if not rows:
            continue
        vals = [r["dm"] for r in rows]
        mean_dm = statistics.fmean(vals)
        sd = statistics.stdev(vals) if len(vals) > 1 else float("nan")
        expected = sum(1 for r in rows if r["dm"] > 0 and r["p"] < 0.05)
        opposite = sum(1 for r in rows if r["dm"] < 0 and r["p"] < 0.05)
        verdicts[axe] = {
            "n": len(rows),
            "mean_dm": mean_dm,
            "sd_dm": sd,
            "sigma": (mean_dm / sd) if sd and sd > 0 else None,
            "significant_positive": expected,
            "significant_negative": opposite,
            "median_p": statistics.median([r["p"] for r in rows]),
        }
        v = verdicts[axe]
        sig = f"{v['sigma']:+.2f}" if v["sigma"] is not None else "n/a"
        print(f"  {axe:7s} n={v['n']}  dm moyen {mean_dm:+.4f} (ecart-type {sd:.4f}) = {sig} sigma ; "
              f"significatifs positifs {expected}/{v['n']}, negatifs {opposite}/{v['n']}, "
              f"p median {v['median_p']:.4f}")

    if args.write:
        per_run = []
        for r in runs:
            per_run.append({k: r[k] for k in
                            ("model", "arm", "seed", "volume", "run_dir", "n_train",
                             "n_eval", "epochs", "optimizer_steps", "train_time_s",
                             "temperatures", "before_T1", "after_T1")})
        p1 = os.path.join(HERE, "pt23_per_run_metrics.jsonl")
        p2 = os.path.join(HERE, "pt23_dm_pairs.jsonl")
        s1 = write_jsonl(p1, per_run)
        s2 = write_jsonl(p2, pairs)
        print(f"\necrit {p1} ({s1} octets, {len(per_run)} lignes)")
        print(f"ecrit {p2} ({s2} octets, {len(pairs)} lignes)")


if __name__ == "__main__":
    main()
