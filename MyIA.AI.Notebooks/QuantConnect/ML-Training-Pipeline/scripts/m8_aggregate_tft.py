"""Aggregate M8 TFT results (the 6 successful combos) into a verdict."""
from __future__ import annotations
import json
import os
from pathlib import Path

ROOT_BRUT = os.environ.get("M8_RESULTS_ROOT")
if not ROOT_BRUT:
    raise SystemExit(
        "M8_RESULTS_ROOT n'est pas définie : indiquez le dossier "
        "results/m8_sota_overnight à agréger."
    )
ROOT = Path(ROOT_BRUT)
out = []
for d in sorted(ROOT.glob("tft_*")):
    if not d.is_dir():
        continue
    metas = sorted(d.glob("*/metadata.json"))
    if not metas:
        continue
    m = json.loads(metas[0].read_text(encoding="utf-8"))
    h = m["hyperparams"]
    met = m["metrics"]
    out.append({
        "name": d.name,
        "symbols": h["symbols"],
        "pred_len": h["pred_len"],
        "seeds": h["seeds"],
        "mse": met["mse"],
        "mae": met["mae"],
        "dir_acc_step1": met["direction_accuracy_step1"],
        "majority_baseline": met["majority_class_baseline"]["majority_class_accuracy"],
        "edge_over_majority": met["edge_over_majority"],
    })

print(json.dumps(out, indent=2))

# Verdict per combo: edge >= 0 = beats baseline, edge < 0 = fails
print("\n=== TFT vs Majority Baseline (DirAcc) ===")
for r in out:
    verdict = "BEATS" if r["edge_over_majority"] >= 0.005 else ("NO BEATS" if r["edge_over_majority"] <= -0.005 else "INCONCLUSIVE")
    print(f"  {r['name']:30s} edge={r['edge_over_majority']:+.4f}  ({verdict})")
